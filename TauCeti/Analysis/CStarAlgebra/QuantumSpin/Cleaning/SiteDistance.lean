/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.InformationTheory.Coding.Quantum.Bipartite
public import TauCeti.InformationTheory.Coding.Quantum.LocalOperator
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Site-weight distance and erasure correctability for quantum spin codes

For a finite region `Λ` of qudit sites with local basis `S` and a quantum code
`Q : Submodule ℂ ((Λ → S) → ℂ)`, a subregion `A ⊆ Λ` is *erasure-correctable* when `Q` corrects
the family `TauCeti.QuantumSpin.inclusion hA` of all observables supported on `A`. By the
Knill–Laflamme theorem (`Submodule.isCorrectable_iff_isDetectable`) and the fact that
`inclusion hA` is a `⋆`-algebra homomorphism, this holds if and only if every observable
supported on `A` is detectable by `Q` (`TauCeti.QuantumSpin.isCorrectable_inclusion_iff`).

The *site-weight distance* `TauCeti.QuantumSpin.siteDistance Q : ℕ∞` is the least cardinality of a
subregion `A ⊆ Λ` that is not erasure-correctable, and `⊤` when every subregion is
erasure-correctable (in particular whenever `finrank ℂ Q ≤ 1`). When `2 ≤ finrank ℂ Q`, the
bipartite no-cloning theorem (`Submodule.finrank_le_one_of_isDetectable_kronecker`) shows that a
region and its complement cannot both be erasure-correctable, so `siteDistance Q ≤ Λ.card`.

For qubit registers with single-qubit sites (`S = ZMod 2`), the site-weight distance agrees
exactly with the Pauli-weight distance `Submodule.DetectsUpTo`
(`TauCeti.QuantumSpin.le_siteDistance_iff_detectsUpTo`). When `k = card κ` qubits are coarse-grained
into each composite site `S = κ → ZMod 2`, Pauli-weight detection up to `t` guarantees site-weight
distance at least `t / k + 1` (`TauCeti.QuantumSpin.div_add_one_le_siteDistance_of_detectsUpTo`),
while site-weight distance at least `t + 1` implies Pauli-weight detection up to `t`
(`TauCeti.QuantumSpin.detectsUpTo_of_le_siteDistance`). The factor `k` cannot be dropped:
`TauCeti.QuantumSpin.coarseGrained_siteDistance_lt_pauli` exhibits a two-dimensional code on two
two-qubit sites with `DetectsUpTo 1` (Pauli distance at least `2`) but `siteDistance = 1`.

## Main definitions

* `TauCeti.QuantumSpin.siteDistance`: least size of a non-correctable site region (or `⊤`).
* `TauCeti.QuantumSpin.coarseConfigEquiv`: identification of `(Λ → (κ → ZMod 2))` with
  `(Λ × κ → ZMod 2)`.

## Main results

* `TauCeti.QuantumSpin.isCorrectable_inclusion_iff`
* `TauCeti.QuantumSpin.finrank_le_one_of_isCorrectable_inclusion_compl`
* `TauCeti.QuantumSpin.le_siteDistance_iff_detectsUpTo`
* `TauCeti.QuantumSpin.div_add_one_le_siteDistance_of_detectsUpTo`
* `TauCeti.QuantumSpin.detectsUpTo_of_le_siteDistance`
* `TauCeti.QuantumSpin.coarseGrained_siteDistance_lt_pauli`

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, J. Math. Phys. 51 (2010), 093512; arXiv:1001.0344v1, §2.3.
* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, §2.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.QuantumSpin

section Erasure

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ A B : Finset L}

/-- A region `A ⊆ Λ` is erasure-correctable for `Q` if and only if every observable supported on
`A` is detectable by `Q`. -/
theorem isCorrectable_inclusion_iff (Q : Submodule ℂ ((Λ → S) → ℂ)) (hA : A ⊆ Λ) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) ↔
      ∀ O : Matrix (A → S) (A → S) ℂ, Q.IsDetectable (inclusion hA O) := by
  rw [Submodule.isCorrectable_iff_isDetectable]
  constructor
  · intro h O
    simpa [← map_mul, ← map_star, star_eq_conjTranspose] using h 1 O
  · intro h O₁ O₂
    have hmul : (inclusion hA O₁)ᴴ * inclusion hA O₂ = inclusion hA (O₁ᴴ * O₂) := by
      simp [← star_eq_conjTranspose, map_mul, map_star]
    rw [hmul]
    exact h _

/-- The empty region is always erasure-correctable. -/
theorem isCorrectable_inclusion_empty (Q : Submodule ℂ ((Λ → S) → ℂ)) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.empty_subset Λ)) := by
  rw [isCorrectable_inclusion_iff]
  intro O
  let e0 : (∅ : Finset L) → S := fun x => (Finset.notMem_empty _ x.property).elim
  have hO : O = O e0 e0 • (1 : Matrix ((∅ : Finset L) → S) _ ℂ) := by
    ext σ τ
    have hσ : σ = e0 := funext fun x => (Finset.notMem_empty _ x.property).elim
    have hτ : τ = e0 := funext fun x => (Finset.notMem_empty _ x.property).elim
    subst hσ hτ; simp
  rw [show inclusion (Finset.empty_subset Λ) O = O e0 e0 • 1 by
    conv_lhs => rw [hO]
    simp [map_smul]]
  exact (Submodule.isDetectable_one (Q := Q)).smul _

/-- Erasure correctability passes to subregions. -/
theorem isCorrectable_inclusion_mono {Q : Submodule ℂ ((Λ → S) → ℂ)} (hAB : A ⊆ B) (hB : B ⊆ Λ)
    (hcorr : Q.IsCorrectable (inclusion (S := S) (R := ℂ) hB)) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) (hAB.trans hB)) := by
  rw [isCorrectable_inclusion_iff] at hcorr ⊢
  intro O
  rw [← inclusion_inclusion hAB hB]
  exact hcorr _

/-- A code of dimension at most `1` corrects every subregion. -/
theorem isCorrectable_inclusion_of_finrank_le_one {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hQ : Module.finrank ℂ Q ≤ 1) (hA : A ⊆ Λ) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) :=
  Submodule.isCorrectable_of_finrank_le_one hQ _

/-- Reindexing along `configurationEquiv` preserves `Submodule.IsDetectable`. -/
private theorem isDetectable_submatrix_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Q : Submodule ℂ (α → ℂ)) (E : Matrix α α ℂ) :
    (Q.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap).IsDetectable
      (E.submatrix e.symm e.symm) ↔ Q.IsDetectable E := by
  have hdot (ψ φ : α → ℂ) :
      star (ψ ∘ e.symm) ⬝ᵥ ((E.submatrix e.symm e.symm) *ᵥ (φ ∘ e.symm)) =
        star ψ ⬝ᵥ (E *ᵥ φ) := by
    simp only [dotProduct, mulVec, Function.comp_apply, submatrix_apply, Pi.star_apply]
    refine (e.symm.sum_comp fun x => star (ψ x) * ∑ y, E x y * φ y).trans rfl |> Eq.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (star (ψ (e.symm x)) * ·) (e.symm.sum_comp fun y => E (e.symm x) y * φ y)
  have hdot₀ (ψ φ : α → ℂ) : star (ψ ∘ e.symm) ⬝ᵥ (φ ∘ e.symm) = star ψ ⬝ᵥ φ :=
    e.symm.sum_comp fun x => star (ψ x) * φ x
  simp only [Submodule.isDetectable_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun ψ hψ φ hφ => by
      have := hc (ψ ∘ e.symm) ⟨ψ, hψ, rfl⟩ (φ ∘ e.symm) ⟨φ, hφ, rfl⟩
      rwa [hdot, hdot₀] at this⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
    change star (ψ ∘ e.symm) ⬝ᵥ ((E.submatrix e.symm e.symm) *ᵥ (φ ∘ e.symm)) =
      c * (star (ψ ∘ e.symm) ⬝ᵥ (φ ∘ e.symm))
    rw [hdot, hdot₀]
    exact hc ψ hψ φ hφ

/-- A region `A ⊆ Λ` and its complement `Λ \ A` cannot both be erasure-correctable for a code of
dimension at least `2`. -/
theorem finrank_le_one_of_isCorrectable_inclusion_compl {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hA : A ⊆ Λ) (hcorrA : Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrAc : Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.sdiff_subset : Λ \ A ⊆ Λ))) :
    Module.finrank ℂ Q ≤ 1 := by
  rw [isCorrectable_inclusion_iff] at hcorrA hcorrAc
  let e := configurationEquiv (S := S) hA
  let Q' := Q.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap
  have hdim : Module.finrank ℂ Q' = Module.finrank ℂ Q :=
    (LinearEquiv.funCongrLeft ℂ ℂ e.symm).finrank_map_eq Q
  rw [← hdim]
  refine Submodule.finrank_le_one_of_isDetectable_kronecker (Q := Q') ?_ ?_
  · intro O
    rw [← submatrix_inclusion hA O]
    exact (isDetectable_submatrix_iff e Q (inclusion hA O)).2 (hcorrA O)
  · intro O
    let eC : {i : Λ // (i : L) ∉ A} ≃ ↥(Λ \ A) :=
      { toFun := fun i => ⟨i.val.val, Finset.mem_sdiff.2 ⟨i.val.property, i.property⟩⟩
        invFun := fun i =>
          ⟨⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩, (Finset.mem_sdiff.1 i.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let O' : Matrix (↥(Λ \ A) → S) (↥(Λ \ A) → S) ℂ :=
      O.submatrix (fun f => f ∘ eC) (fun f => f ∘ eC)
    have hsub : (inclusion (Finset.sdiff_subset : Λ \ A ⊆ Λ) O').submatrix e.symm e.symm =
        (1 : Matrix (A → S) (A → S) ℂ) ⊗ₖ O := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have hagree : (∀ i : Λ, (i : L) ∉ Λ \ A → e.symm (a₁, b₁) i = e.symm (a₂, b₂) i) ↔
          a₁ = a₂ := by
        constructor
        · intro H; funext i
          have h := H ⟨i.val, hA i.property⟩ (by simp [i.property])
          rw [configurationEquiv_symm_apply_of_mem hA (a₁, b₁) i.property,
              configurationEquiv_symm_apply_of_mem hA (a₂, b₂) i.property] at h
          exact h
        · rintro rfl i hi
          have hiA : (i : L) ∈ A := by
            by_contra hnot; exact hi (Finset.mem_sdiff.2 ⟨i.property, hnot⟩)
          simp [e, configurationEquiv_symm_apply_of_mem hA _ hiA]
      have hres (a : A → S) (b : {i : Λ // (i : L) ∉ A} → S) :
          (Finset.restrict₂ (π := fun _ => S) (Finset.sdiff_subset : Λ \ A ⊆ Λ)
            (e.symm (a, b))) ∘ eC = b := by
        funext i
        exact configurationEquiv_symm_apply_of_notMem hA (a, b) i.property
      simp only [submatrix_apply, inclusion_apply, hagree, kroneckerMap_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, O', hres]
    rw [← hsub]
    exact (isDetectable_submatrix_iff e Q _).2 (hcorrAc O')

end Erasure

section SiteDistance

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ A : Finset L}

/-- The **site-weight distance** of a quantum code `Q` on sites `Λ` with local basis `S`: the
least cardinality of a subregion `A ⊆ Λ` that is not erasure-correctable, and `⊤` if every
subregion is erasure-correctable. -/
noncomputable def siteDistance (Q : Submodule ℂ ((Λ → S) → ℂ)) : ℕ∞ :=
  ⨅ (A : Finset L) (_ : A ⊆ Λ) (_ : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) ‹_›)),
    (A.card : ℕ∞)

/-- `d ≤ siteDistance Q` iff every subregion of size strictly less than `d` is correctable. -/
theorem le_siteDistance_iff {Q : Submodule ℂ ((Λ → S) → ℂ)} {d : ℕ∞} :
    d ≤ siteDistance Q ↔
      ∀ (A : Finset L) (hA : A ⊆ Λ), (A.card : ℕ∞) < d →
        Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) := by
  simp only [siteDistance, le_iInf_iff]
  constructor
  · intro h A hA hlt
    by_contra hnc
    exact (not_le_of_gt hlt) (h A hA hnc)
  · intro h A hA hnc
    by_contra hlt
    exact hnc (h A hA (lt_of_not_ge hlt))

/-- Every subregion of cardinality strictly below `siteDistance Q` is erasure-correctable. -/
theorem isCorrectable_inclusion_of_card_lt_siteDistance {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hA : A ⊆ Λ) (hcard : (A.card : ℕ∞) < siteDistance Q) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) :=
  le_siteDistance_iff.1 le_rfl A hA hcard

/-- If `A ⊆ Λ` is not erasure-correctable for `Q`, then `siteDistance Q ≤ A.card`. -/
theorem siteDistance_le_of_not_isCorrectable {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hA : A ⊆ Λ) (hnc : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA)) :
    siteDistance Q ≤ (A.card : ℕ∞) :=
  iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le hnc le_rfl))

/-- `siteDistance Q = ⊤` iff every subregion `A ⊆ Λ` is erasure-correctable. -/
theorem siteDistance_eq_top_iff {Q : Submodule ℂ ((Λ → S) → ℂ)} :
    siteDistance Q = ⊤ ↔
      ∀ (A : Finset L) (hA : A ⊆ Λ), Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) := by
  rw [← top_le_iff, le_siteDistance_iff]
  simp only [ENat.natCast_lt_top, forall_const]

/-- The site-weight distance of any code is at least `1`, since the empty region is correctable. -/
theorem one_le_siteDistance (Q : Submodule ℂ ((Λ → S) → ℂ)) : 1 ≤ siteDistance Q := by
  rw [le_siteDistance_iff]
  intro A hA hlt
  have h0 : A = ∅ := Finset.card_eq_zero.1 (by
    have : A.card < 1 := by exact_mod_cast hlt
    omega)
  subst h0
  exact isCorrectable_inclusion_empty Q

/-- A code of dimension at most `1` has site-weight distance `⊤`. -/
theorem siteDistance_eq_top_of_finrank_le_one {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hQ : Module.finrank ℂ Q ≤ 1) : siteDistance Q = ⊤ :=
  siteDistance_eq_top_iff.2 fun _ hA => isCorrectable_inclusion_of_finrank_le_one hQ hA

/-- A code of dimension at least `2` has site-weight distance at most `Λ.card`. -/
theorem siteDistance_le_card_of_two_le_finrank {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hQ : 2 ≤ Module.finrank ℂ Q) : siteDistance Q ≤ (Λ.card : ℕ∞) := by
  have hnc : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.Subset.refl Λ)) := by
    intro hcorr
    have hcompl : Q.IsCorrectable
        (inclusion (S := S) (R := ℂ) (Finset.sdiff_subset : Λ \ Λ ⊆ Λ)) := by
      rw [isCorrectable_inclusion_iff]; intro O
      have hne : ↥(Λ \ Λ) → False := fun x =>
        (Finset.mem_sdiff.1 x.property).2 (Finset.mem_sdiff.1 x.property).1
      let e0 : (↥(Λ \ Λ) → S) := fun x => (hne x).elim
      have hO : O = O e0 e0 • (1 : Matrix (↥(Λ \ Λ) → S) _ ℂ) := by
        ext σ τ
        have hσ : σ = e0 := funext fun x => (hne x).elim
        have hτ : τ = e0 := funext fun x => (hne x).elim
        subst hσ hτ; simp
      rw [show inclusion (Finset.sdiff_subset : Λ \ Λ ⊆ Λ) O = O e0 e0 • 1 by
        conv_lhs => rw [hO]
        simp [map_smul]]
      exact (Submodule.isDetectable_one (Q := Q)).smul _
    have := finrank_le_one_of_isCorrectable_inclusion_compl (Finset.Subset.refl Λ) hcorr hcompl
    omega
  exact iInf_le_of_le Λ (iInf_le_of_le (Finset.Subset.refl Λ) (iInf_le_of_le hnc le_rfl))

/-- If `siteDistance Q < ⊤`, it is attained by a non-correctable subregion `A ⊆ Λ`. -/
theorem exists_not_isCorrectable_of_siteDistance_lt_top {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hlt : siteDistance Q < ⊤) :
    ∃ (A : Finset L) (hA : A ⊆ Λ),
      (A.card : ℕ∞) = siteDistance Q ∧ ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) := by
  by_contra hnone
  push Not at hnone
  have hge : siteDistance Q + 1 ≤ siteDistance Q := by
    rw [le_siteDistance_iff]
    intro A hA hcard
    by_contra hnc
    have hle : siteDistance Q ≤ (A.card : ℕ∞) :=
      iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le hnc le_rfl))
    have heq : (A.card : ℕ∞) = siteDistance Q := by
      cases hd : siteDistance Q with
      | top => simp [hd] at hlt
      | coe d =>
        rw [hd] at hcard hle
        have h1 : A.card < d + 1 := by exact_mod_cast hcard
        have h2 : d ≤ A.card := by exact_mod_cast hle
        exact_mod_cast (by omega : A.card = d)
    exact hnc (hnone A hA heq)
  cases hd : siteDistance Q with
  | top => simp [hd] at hlt
  | coe d =>
    rw [hd] at hge
    have : d + 1 ≤ d := by exact_mod_cast hge
    omega

end SiteDistance

section PauliComparison

/-- Reindexing between configurations of composite `κ`-qubit sites on `Λ` and configurations of
the qubit register `Λ × κ`. -/
def coarseConfigEquiv (Λ : Finset L) (κ : Type*) : (↥Λ → κ → ZMod 2) ≃ (↥Λ × κ → ZMod 2) :=
  (Equiv.curry ↥Λ κ (ZMod 2)).symm

/-- Reindexing between configurations on `Finset.univ` and configurations on `ι`. -/
def univSpinEquiv (ι : Type*) [Fintype ι] : (↥(Finset.univ : Finset ι) → ZMod 2) ≃ (ι → ZMod 2) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl _)

/-- Under `univSpinEquiv`, `inclusion` agrees with `Finset.localOp`. -/
private theorem submatrix_localOp_eq_inclusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (O : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    (A.localOp O).submatrix (univSpinEquiv ι) (univSpinEquiv ι) =
      inclusion (Finset.subset_univ A) O := by
  ext σ τ
  simp only [submatrix_apply, Finset.localOp_apply, inclusion_apply, univSpinEquiv]
  refine if_congr ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, Finset.mem_univ i⟩ hi⟩ rfl rfl

/-- **Single-qubit site-weight distance equals Pauli-weight distance**: for single-qubit sites
`S = ZMod 2` on a finite register `ι`, `t + 1 ≤ siteDistance Q` if and only if `Q` detects every
Pauli operator of weight at most `t`. -/
theorem le_siteDistance_iff_detectsUpTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Submodule ℂ ((ι → ZMod 2) → ℂ)) (t : ℕ) :
    ((t + 1 : ℕ) : ℕ∞) ≤
        siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (univSpinEquiv ι)).toLinearMap) ↔
      Q.DetectsUpTo t := by
  let e := univSpinEquiv ι
  let Q' := Q.map (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap
  have hdet (A : Finset ι) (O : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
      Q'.IsDetectable (inclusion (Finset.subset_univ A) O) ↔ Q.IsDetectable (A.localOp O) := by
    rw [← submatrix_localOp_eq_inclusion A O]
    have hmap : Q' = Q.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm.symm).toLinearMap := rfl
    rw [hmap]
    exact isDetectable_submatrix_iff e.symm Q (A.localOp O)
  rw [le_siteDistance_iff, Submodule.detectsUpTo_iff]
  constructor
  · intro h a b hab
    let A : Finset ι := Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0
    have hAcard : (A.card : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by
      have : A.card ≤ t := by
        simpa [A, TauCeti.pauliWeight_def] using hab
      exact_mod_cast Nat.lt_succ_of_le this
    have hcorr := (isCorrectable_inclusion_iff Q' (Finset.subset_univ A)).1
      (h A (Finset.subset_univ A) hAcard)
    have hpauli := (hdet A (TauCeti.pauliOp (A.restrict a) (A.restrict b))).1 (hcorr _)
    rwa [Finset.localOp_pauliOp
      (fun i hi => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hi
        exact hi.1)
      (fun i hi => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hi
        exact hi.2)] at hpauli
  · intro h A _ hcard
    have hA : A.card ≤ t := by
      have : A.card < t + 1 := by exact_mod_cast hcard
      omega
    rw [isCorrectable_inclusion_iff]
    intro O
    exact (hdet A O).2 (Submodule.DetectsUpTo.isDetectable_localOp
      (Submodule.detectsUpTo_iff.2 h) hA O)

/-- Embedding a local operator on composite `κ`-qubit sites `A ⊆ Λ` into `Λ × κ`. -/
private theorem submatrix_localOp_coarse_eq_inclusion {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ A : Finset L} (hA : A ⊆ Λ)
    (O : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ) :
    let eA : (↥(A.attach.image (fun x => (⟨x.val, hA x.property⟩ : ↥Λ)) ×ˢ
        (Finset.univ : Finset κ)) →
        ZMod 2) ≃ (↥A → κ → ZMod 2) :=
      { toFun := fun f a k => f ⟨(⟨a.val, hA a.property⟩, k),
            Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨a, Finset.mem_attach A a, rfl⟩,
              Finset.mem_univ k⟩⟩
        invFun := fun g p =>
          g ⟨p.val.fst.val, by
            have hp := (Finset.mem_product.1 p.property).1
            obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hp
            exact (congrArg Subtype.val ha) ▸ a.property⟩ p.val.snd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let B : Finset (↥Λ × κ) :=
      A.attach.image (fun x => (⟨x.val, hA x.property⟩ : ↥Λ)) ×ˢ (Finset.univ : Finset κ)
    (B.localOp (O.submatrix eA eA)).submatrix (coarseConfigEquiv Λ κ) (coarseConfigEquiv Λ κ) =
      inclusion hA O := by
  intro eA B
  ext σ τ
  simp only [submatrix_apply, Finset.localOp_apply, inclusion_apply, coarseConfigEquiv]
  have hcond : (∀ p : ↥Λ × κ, p ∉ B → σ p.1 p.2 = τ p.1 p.2) ↔
      ∀ i : ↥Λ, (i : L) ∉ A → σ i = τ i := by
    constructor
    · intro H i hi; funext k
      exact H (i, k) fun hm => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (Finset.mem_product.1 hm).1
        exact hi ((congrArg Subtype.val ha) ▸ a.property)
    · intro H ⟨i, k⟩ hp
      have hi : (i : L) ∉ A := fun hiA =>
        hp (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨⟨i, hiA⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_univ k⟩)
      exact congrFun (H i hi) k
  exact if_congr hcond rfl rfl

/-- On composite `κ`-qubit sites, Pauli-weight detection up to `t` guarantees erasure
correctability of every site region `A` with `card κ * A.card ≤ t`. -/
theorem isCorrectable_inclusion_of_detectsUpTo_mul {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ A : Finset L} (hA : A ⊆ Λ)
    {Q : Submodule ℂ ((↥Λ × κ → ZMod 2) → ℂ)} {t : ℕ}
    (hQ : Q.DetectsUpTo t) (hcard : Fintype.card κ * A.card ≤ t) :
    (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (coarseConfigEquiv Λ κ)).toLinearMap).IsCorrectable
      (inclusion (S := κ → ZMod 2) (R := ℂ) hA) := by
  rw [isCorrectable_inclusion_iff]
  intro O
  rw [← submatrix_localOp_coarse_eq_inclusion hA O]
  refine (isDetectable_submatrix_iff (coarseConfigEquiv Λ κ).symm Q _).2 ?_
  have hBcard : (A.attach.image (fun x => (⟨x.val, hA x.property⟩ : ↥Λ)) ×ˢ
      (Finset.univ : Finset κ)).card ≤ t := by
    rw [Finset.card_product, Finset.card_univ]
    calc (A.attach.image _).card * Fintype.card κ
        ≤ A.attach.card * Fintype.card κ := Nat.mul_le_mul_right _ Finset.card_image_le
      _ = Fintype.card κ * A.card := by rw [Finset.card_attach, mul_comm]
      _ ≤ t := hcard
  exact Submodule.DetectsUpTo.isDetectable_localOp hQ hBcard _

/-- **Coarse-grained lower bound**: if each site holds `k = card κ` qubits and the code
detects every Pauli operator of weight at most `t`, then its site-weight distance is at least
`t / k + 1` (with `t / 0 = 0` giving the trivial lower bound `1`). -/
theorem div_add_one_le_siteDistance_of_detectsUpTo {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ : Finset L}
    {Q : Submodule ℂ ((↥Λ × κ → ZMod 2) → ℂ)} {t : ℕ} (hQ : Q.DetectsUpTo t) :
    ((t / Fintype.card κ + 1 : ℕ) : ℕ∞) ≤
      siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (coarseConfigEquiv Λ κ)).toLinearMap) := by
  rw [le_siteDistance_iff]
  intro A hA hcard
  have hlt : A.card ≤ t / Fintype.card κ := by
    have : A.card < t / Fintype.card κ + 1 := by exact_mod_cast hcard
    omega
  refine isCorrectable_inclusion_of_detectsUpTo_mul hA hQ ?_
  calc Fintype.card κ * A.card ≤ Fintype.card κ * (t / Fintype.card κ) := Nat.mul_le_mul_left _ hlt
    _ ≤ t := Nat.mul_div_le t _

/-- A Pauli operator supported on `S_q` lifts under `coarseConfigEquiv` to a site-local operator
on the image `A` of `S_q` in `Λ`. -/
private theorem exists_inclusion_eq_pauliOp_submatrix {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ A : Finset L} (hAsub : A ⊆ Λ)
    (a b : ↥Λ × κ → ZMod 2)
    (hS : ∀ p : ↥Λ × κ, a p ≠ 0 ∨ b p ≠ 0 → p.1.val ∈ A) :
    ∃ O_site : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ,
      inclusion hAsub O_site =
        (TauCeti.pauliOp a b).submatrix (coarseConfigEquiv Λ κ) (coarseConfigEquiv Λ κ) := by
  let S_q : Finset (↥Λ × κ) := Finset.univ.filter fun p => a p ≠ 0 ∨ b p ≠ 0
  let O_q := TauCeti.pauliOp (S_q.restrict a) (S_q.restrict b)
  let O_site : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ := fun σ τ =>
    if ∀ (p : ↥Λ × κ) (hpA : p.1.val ∈ A), p ∉ S_q →
        σ ⟨p.1.val, hpA⟩ p.2 = τ ⟨p.1.val, hpA⟩ p.2
    then O_q (fun p => σ ⟨p.val.1.val, hS p.val (Finset.mem_filter.1 p.property).2⟩ p.val.2)
             (fun p => τ ⟨p.val.1.val, hS p.val (Finset.mem_filter.1 p.property).2⟩ p.val.2)
    else 0
  refine ⟨O_site, ?_⟩
  rw [← Finset.localOp_pauliOp (A := S_q)
    (fun p hp => by
      simp only [S_q, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hp
      exact hp.1)
    (fun p hp => by
      simp only [S_q, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hp
      exact hp.2)]
  ext σ τ
  rw [inclusion_apply, submatrix_apply, Finset.localOp_apply]
  simp only [O_site, O_q, coarseConfigEquiv]
  have hcond : ((∀ i : ↥Λ, (i : L) ∉ A → σ i = τ i) ∧
      ∀ (p : ↥Λ × κ), p.1.val ∈ A → p ∉ S_q → σ p.1 p.2 = τ p.1 p.2) ↔
      ∀ p : ↥Λ × κ, p ∉ S_q → σ p.1 p.2 = τ p.1 p.2 := by
    constructor
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpA : p.1.val ∈ A
      · exact h2 p hpA hp
      · exact congrFun (h1 p.1 hpA) p.2
    · intro H
      exact ⟨fun i hi => funext fun k =>
        H (i, k) fun hm => hi (hS (i, k) (Finset.mem_filter.1 hm).2),
        fun p _ hp => H p hp⟩
  rw [← ite_and]
  exact if_congr hcond rfl rfl

/-- **Coarse-grained upper bound**: if the composite-site code has site-weight distance at least
`t + 1`, then the underlying qubit code detects every Pauli operator of weight at most `t`. -/
theorem detectsUpTo_of_le_siteDistance {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ : Finset L}
    {Q : Submodule ℂ ((↥Λ × κ → ZMod 2) → ℂ)} {t : ℕ}
    (h : ((t + 1 : ℕ) : ℕ∞) ≤
      siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (coarseConfigEquiv Λ κ)).toLinearMap)) :
    Q.DetectsUpTo t := by
  rw [le_siteDistance_iff] at h
  rw [Submodule.detectsUpTo_iff]
  intro a b hab
  let S_q : Finset (↥Λ × κ) := Finset.univ.filter fun p => a p ≠ 0 ∨ b p ≠ 0
  let A : Finset L := S_q.image fun p => p.1.val
  have hAsub : A ⊆ Λ := fun x hx => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx; exact p.1.property
  have hAcard : (A.card : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by
    have : A.card ≤ t :=
      Finset.card_image_le.trans (by simpa [S_q, TauCeti.pauliWeight_def] using hab)
    exact_mod_cast Nat.lt_succ_of_le this
  have hcorr := (isCorrectable_inclusion_iff _ hAsub).1 (h A hAsub hAcard)
  obtain ⟨O_site, hmatch⟩ := exists_inclusion_eq_pauliOp_submatrix hAsub a b fun p hp =>
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩
  refine (isDetectable_submatrix_iff (coarseConfigEquiv Λ κ).symm Q (TauCeti.pauliOp a b)).1 ?_
  change (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (coarseConfigEquiv Λ κ)).toLinearMap).IsDetectable _
  rw [show (TauCeti.pauliOp a b).submatrix (coarseConfigEquiv Λ κ).symm.symm
      (coarseConfigEquiv Λ κ).symm.symm = inclusion hAsub O_site by
        simpa [Equiv.symm_symm] using hmatch.symm]
  exact hcorr O_site

/-- Helper: on a subspace spanned by a set `S`, `E` acts as `c` if `⟨u, E w⟩ = c ⟨u, w⟩` for all
`u, w ∈ S`. -/
private theorem isDetectable_span_of_forall {α : Type*} [Fintype α] {S : Set (α → ℂ)}
    {E : Matrix α α ℂ} {c : ℂ}
    (h : ∀ u ∈ S, ∀ w ∈ S, star u ⬝ᵥ (E *ᵥ w) = c * (star u ⬝ᵥ w)) :
    (Submodule.span ℂ S).IsDetectable E := by
  refine Submodule.isDetectable_iff.2 ⟨c, fun ψ hψ φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun ψ _ => ∀ φ ∈ Submodule.span ℂ S,
      star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ)) ?_ ?_ ?_ ?_ hψ φ hφ
  · intro u hu φ hφ
    refine Submodule.span_induction (p := fun φ _ => star u ⬝ᵥ (E *ᵥ φ) = c * (star u ⬝ᵥ φ))
      (fun w hw => h u hu w hw) (by simp)
      (fun x y _ _ hx hy => by rw [mulVec_add, dotProduct_add, dotProduct_add, hx, hy, mul_add])
      (fun r x _ hx => by
        rw [mulVec_smul, dotProduct_smul, dotProduct_smul, hx, smul_eq_mul, smul_eq_mul]; ring)
      hφ
  · intro _ _; simp
  · intro x y _ _ hx hy φ hφ
    rw [star_add, add_dotProduct, add_dotProduct, hx φ hφ, hy φ hφ, mul_add]
  · intro r x _ hx φ hφ
    rw [star_smul, smul_dotProduct, smul_dotProduct, hx φ hφ, smul_eq_mul, smul_eq_mul]; ring

/-- For a diagonal matrix `diagonal d` and a pair indicator `1_{s = u ∨ s = w}` with `u ≠ w`,
the expectation value is `d u + d w`. -/
private theorem dotProduct_diagonal_pair {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) {u w : α} (huw : u ≠ w) :
    let v : α → ℂ := fun s => if s = u ∨ s = w then 1 else 0
    star v ⬝ᵥ (diagonal d *ᵥ v) = d u + d w := by
  intro v
  have hf : (Finset.univ.filter fun s => s = u ∨ s = w) = {u, w} := by ext s; simp
  calc star v ⬝ᵥ (diagonal d *ᵥ v)
      = ∑ s, if s = u ∨ s = w then d s else 0 := by
          simp only [dotProduct, mulVec_diagonal, Pi.star_apply, v]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs : s = u ∨ s = w <;> simp [hs]
    _ = ∑ s ∈ ({u, w} : Finset α), d s := by rw [← Finset.sum_filter, hf]
    _ = d u + d w := Finset.sum_pair huw

/-- Helper: a weight-`1` Pauli vector pair `(a, b)` is supported on a single qubit `p`. -/
private theorem pauliWeight_le_one_cases {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α → ZMod 2} (hab : TauCeti.pauliWeight a b ≤ 1) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ∃ p : α, (a = 0 ∨ a = Pi.single p 1) ∧ (b = 0 ∨ b = Pi.single p 1) := by
  have hz1 {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
    fin_cases z
    · exact (hz rfl).elim
    · rfl
  obtain ⟨p, hp⟩ : ∃ p, a p ≠ 0 ∨ b p ≠ 0 := by
    by_contra hall; push Not at hall
    exact h0 ⟨funext fun p => (hall p).1, funext fun p => (hall p).2⟩
  have honly (q : α) (hq : q ≠ p) : a q = 0 ∧ b q = 0 := by
    by_contra h
    have hq' : a q ≠ 0 ∨ b q ≠ 0 := by
      by_cases haq : a q = 0
      · exact Or.inr fun hbq => h ⟨haq, hbq⟩
      · exact Or.inl haq
    have hcard : 2 ≤ TauCeti.pauliWeight a b := by
      rw [TauCeti.pauliWeight_def]
      refine le_trans (by simp [Finset.card_pair hq.symm] : 2 ≤ ({p, q} : Finset _).card)
        (Finset.card_le_card fun x hx => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    omega
  refine ⟨p, ?_, ?_⟩
  · by_cases hap : a p = 0
    · left; funext q; by_cases hqp : q = p <;> [exact hqp ▸ hap; exact (honly q hqp).1]
    · right; funext q; by_cases hqp : q = p
      · subst hqp; simpa using hz1 hap
      · simp [hqp, (honly q hqp).1]
  · by_cases hbp : b p = 0
    · left; funext q; by_cases hqp : q = p <;> [exact hqp ▸ hbp; exact (honly q hqp).2]
    · right; funext q; by_cases hqp : q = p
      · subst hqp; simpa using hz1 hbp
      · simp [hqp, (honly q hqp).2]

/-- Single-qubit `X` does not connect any two of the four basis strings of the separation code. -/
private theorem coarseGrained_no_single_flip
    (p : ↥(Finset.univ : Finset (Fin 2)) × Fin 2)
    (s t : ↥(Finset.univ : Finset (Fin 2)) × Fin 2 → ZMod 2)
    (hs : s = (fun _ => 0) ∨ s = (fun _ => 1) ∨
      s = (fun p => if p.2 = 0 then 0 else 1) ∨ s = (fun p => if p.2 = 0 then 1 else 0))
    (ht : t = (fun _ => 0) ∨ t = (fun _ => 1) ∨
      t = (fun p => if p.2 = 0 then 0 else 1) ∨ t = (fun p => if p.2 = 0 then 1 else 0)) :
    s ≠ t + Pi.single p 1 := by
  intro hst
  let q : ↥(Finset.univ : Finset (Fin 2)) × Fin 2 := (⟨1 - p.1.val, Finset.mem_univ _⟩, p.2)
  have hqp : q ≠ p := fun h => by
    have hv : (1 - p.1.val : Fin 2) = p.1.val := congrArg (fun x => x.1.val) h
    rcases p with ⟨⟨i, hi⟩, k⟩; fin_cases i <;> simp at hv
  have h1 := congrFun hst p
  have h2 := congrFun hst q
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqp] at h1 h2
  have hsq (x : ↥(Finset.univ : Finset (Fin 2)) × Fin 2 → ZMod 2)
      (hx : x = (fun _ => 0) ∨ x = (fun _ => 1) ∨
        x = (fun p => if p.2 = 0 then 0 else 1) ∨ x = (fun p => if p.2 = 0 then 1 else 0)) :
      x q = x p := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
  rw [hsq s hs, hsq t ht] at h2; rw [h2, add_zero] at h1
  exact absurd (add_left_cancel (show t p + 0 = t p + 1 by rw [add_zero]; exact h1)) (by decide)

/-- Helper: single-qubit `Z` at `p` is orthogonal/traceless on `{v₁, v₂}`. -/
private theorem coarseGrained_pair_Z_zero (p : ↥(Finset.univ : Finset (Fin 2)) × Fin 2) :
    let Λ : Finset (Fin 2) := Finset.univ
    let c0 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 0
    let c1 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 1
    let c2 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 0 else 1
    let c3 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 1 else 0
    let v₁ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c0 ∨ s = c1 then 1 else 0
    let v₂ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c2 ∨ s = c3 then 1 else 0
    ∀ u ∈ ({v₁, v₂} : Set _), ∀ w ∈ ({v₁, v₂} : Set _),
      star u ⬝ᵥ (TauCeti.pauliOp 0 (Pi.single p 1) *ᵥ w) = 0 := by
  intro Λ c0 c1 c2 c3 v₁ v₂ u hu w hw
  have hne01 : c0 ≠ c1 := fun h => by simpa [c0, c1] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)
  have hne23 : c2 ≠ c3 := fun h => by simpa [c2, c3] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)
  have hdisj (s : ↥Λ × Fin 2 → ZMod 2) : ¬ ((s = c0 ∨ s = c1) ∧ (s = c2 ∨ s = c3)) := by
    rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      have h0 := congrFun h (⟨0, Finset.mem_univ _⟩, 0) <;>
      have h1 := congrFun h (⟨0, Finset.mem_univ _⟩, 1) <;> simp [c0, c1, c2, c3] at h0 h1
  have hdiag : TauCeti.pauliOp 0 (Pi.single p 1) = diagonal fun s => (-1 : ℂ) ^ (s p).val := by
    ext s t; by_cases hst : s = t <;> simp [TauCeti.pauliOp_apply, hst]
  rw [hdiag]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · rw [dotProduct_diagonal_pair _ hne01]; simp [c0, c1, ZMod.val_one]
  · exact Finset.sum_eq_zero fun s _ => by
      simp only [mulVec_diagonal, Pi.star_apply, v₁, v₂]
      by_cases h1 : s = c0 ∨ s = c1 <;> by_cases h2 : s = c2 ∨ s = c3
      · exact (hdisj s ⟨h1, h2⟩).elim
      all_goals simp [h1, h2]
  · exact Finset.sum_eq_zero fun s _ => by
      simp only [mulVec_diagonal, Pi.star_apply, v₁, v₂]
      by_cases h1 : s = c0 ∨ s = c1 <;> by_cases h2 : s = c2 ∨ s = c3
      · exact (hdisj s ⟨h1, h2⟩).elim
      all_goals simp [h1, h2]
  · rw [dotProduct_diagonal_pair _ hne23]
    by_cases hp2 : p.2 = 0 <;> simp [c2, c3, hp2, ZMod.val_one]

/-- The separation code `span {v₁, v₂}` detects every weight-`1` Pauli operator. -/
private theorem coarseGrained_detectsUpTo_one :
    let Λ : Finset (Fin 2) := Finset.univ
    let c0 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 0
    let c1 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 1
    let c2 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 0 else 1
    let c3 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 1 else 0
    let v₁ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c0 ∨ s = c1 then 1 else 0
    let v₂ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c2 ∨ s = c3 then 1 else 0
    (Submodule.span ℂ {v₁, v₂}).DetectsUpTo 1 := by
  intro Λ c0 c1 c2 c3 v₁ v₂
  rw [Submodule.detectsUpTo_iff]
  intro a b hab
  by_cases hab0 : a = 0 ∧ b = 0
  · rcases hab0 with ⟨rfl, rfl⟩; simp [TauCeti.pauliOp_zero_zero]
  obtain ⟨p, ha_eq, hb_eq⟩ := pauliWeight_le_one_cases hab hab0
  refine isDetectable_span_of_forall (c := 0) fun u hu w hw => ?_
  rw [zero_mul]
  rcases ha_eq with rfl | rfl
  · rcases hb_eq with rfl | rfl
    · exact (hab0 ⟨rfl, rfl⟩).elim
    · exact coarseGrained_pair_Z_zero p u hu w hw
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hmem {z : (↥Λ × Fin 2 → ZMod 2) → ℂ} (hz : z ∈ ({v₁, v₂} : Set _)) (x) :
        z x = 0 ∨ x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · by_cases h : x = c0 ∨ x = c1 <;> [exact Or.inr (h.imp id Or.inl); simp [v₁, h]]
      · by_cases h : x = c2 ∨ x = c3 <;> [exact Or.inr (Or.inr (Or.inr h)); simp [v₂, h]]
    rcases hmem hu s with hs0 | hs4
    · simp [hs0]
    · refine mul_eq_zero_of_right _ (by
        rw [mulVec]
        exact Finset.sum_eq_zero fun t _ => by
          rcases hmem hw t with ht0 | ht4
          · simp [ht0]
          · simp [TauCeti.pauliOp_apply, coarseGrained_no_single_flip p s t hs4 ht4])

/-- Helper: `Z_{(0,0)} Z_{(0,1)}` on composite site `{0}` matches the global diagonal matrix. -/
private theorem coarseGrained_site_zero_diag_eq :
    let Λ : Finset (Fin 2) := Finset.univ
    let A₀ : Finset (Fin 2) := {0}
    let O_Z : Matrix (↥A₀ → Fin 2 → ZMod 2) (↥A₀ → Fin 2 → ZMod 2) ℂ :=
      diagonal fun σ => (-1 : ℂ) ^ (σ ⟨0, Finset.mem_singleton_self 0⟩ 0 +
        σ ⟨0, Finset.mem_singleton_self 0⟩ 1).val
    let d : (↥Λ × Fin 2 → ZMod 2) → ℂ :=
      fun s => (-1 : ℂ) ^ (s (⟨0, Finset.mem_univ _⟩, 0) + s (⟨0, Finset.mem_univ _⟩, 1)).val
    (inclusion (Finset.subset_univ A₀) O_Z).submatrix
      (coarseConfigEquiv Λ (Fin 2)).symm (coarseConfigEquiv Λ (Fin 2)).symm = diagonal d := by
  intro Λ A₀ O_Z d; ext s t
  simp only [submatrix_apply, inclusion_apply, O_Z, diagonal_apply, coarseConfigEquiv, d,
    Equiv.symm_symm, Equiv.curry_apply]
  by_cases hst : s = t
  · subst hst; simp
  · rw [ite_eq_right hst]
    by_cases hoff : ∀ i : ↥Λ, (i : Fin 2) ∉ A₀ → Function.curry s i = Function.curry t i
    · rw [ite_eq_left hoff]
      exact ite_eq_right fun heq => hst (funext fun ⟨i, k⟩ => by
        by_cases hi : i.val ∈ A₀
        · exact congrFun (congrFun heq ⟨i.val, hi⟩) k
        · exact congrFun (hoff i hi) k)
    · exact ite_eq_right hoff

/-- The composite site `{0}` is not erasure-correctable for the separation code because
`Z_{(0,0)} Z_{(0,1)}` acts as `+1` on `v₁` and `-1` on `v₂`. -/
private theorem coarseGrained_not_correctable_zero :
    let Λ : Finset (Fin 2) := Finset.univ
    let c0 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 0
    let c1 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 1
    let c2 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 0 else 1
    let c3 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 1 else 0
    let v₁ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c0 ∨ s = c1 then 1 else 0
    let v₂ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c2 ∨ s = c3 then 1 else 0
    let Q : Submodule ℂ ((↥Λ × Fin 2 → ZMod 2) → ℂ) := Submodule.span ℂ {v₁, v₂}
    ¬ (Q.map (LinearEquiv.funCongrLeft ℂ ℂ (coarseConfigEquiv Λ (Fin 2))).toLinearMap).IsCorrectable
      (inclusion (S := Fin 2 → ZMod 2) (R := ℂ) (Finset.subset_univ ({0} : Finset (Fin 2)))) := by
  intro Λ c0 c1 c2 c3 v₁ v₂ Q hcorr
  have hne01 : c0 ≠ c1 := fun h => by simpa [c0, c1] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)
  have hne23 : c2 ≠ c3 := fun h => by simpa [c2, c3] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)
  let d : (↥Λ × Fin 2 → ZMod 2) → ℂ :=
    fun s => (-1 : ℂ) ^ (s (⟨0, Finset.mem_univ _⟩, 0) + s (⟨0, Finset.mem_univ _⟩, 1)).val
  have hdet' : Q.IsDetectable (diagonal d) := by
    rw [← coarseGrained_site_zero_diag_eq]
    exact (isDetectable_submatrix_iff (coarseConfigEquiv Λ (Fin 2)).symm Q _).1
      ((isCorrectable_inclusion_iff _ (Finset.subset_univ ({0} : Finset (Fin 2)))).1 hcorr _)
  obtain ⟨c, hc⟩ := Submodule.isDetectable_iff.1 hdet'
  have hv1_m : v₁ ∈ Q := Submodule.subset_span (Set.mem_insert _ _)
  have hv2_m : v₂ ∈ Q := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h1 := hc v₁ hv1_m v₁ hv1_m; have h2 := hc v₂ hv2_m v₂ hv2_m
  have hv1_n : star v₁ ⬝ᵥ v₁ = 2 := by
    simpa only [diagonal_one, one_mulVec] using
      (dotProduct_diagonal_pair (fun _ : ↥Λ × Fin 2 → ZMod 2 => (1 : ℂ)) hne01).trans (by norm_num)
  have hv2_n : star v₂ ⬝ᵥ v₂ = 2 := by
    simpa only [diagonal_one, one_mulVec] using
      (dotProduct_diagonal_pair (fun _ : ↥Λ × Fin 2 → ZMod 2 => (1 : ℂ)) hne23).trans (by norm_num)
  have hv1_a : star v₁ ⬝ᵥ (diagonal d *ᵥ v₁) = 2 := by
    rw [dotProduct_diagonal_pair d hne01]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simp [d, c0, c1, h11]; norm_num
  have hv2_a : star v₂ ⬝ᵥ (diagonal d *ᵥ v₂) = -2 := by
    rw [dotProduct_diagonal_pair d hne23]; simp [d, c2, c3, ZMod.val_one]; norm_num
  rw [hv1_a, hv1_n] at h1; rw [hv2_a, hv2_n] at h2
  have : (2 : ℂ) = -2 := h1.trans h2.symm; norm_num at this

/-- **Separation witness between site-weight and Pauli-weight distance**: on two composite
two-qubit sites (`Λ = Finset.univ : Finset (Fin 2)`, `κ = Fin 2`), the two-dimensional code
spanned by `|0000⟩ + |1111⟩` and `|0101⟩ + |1010⟩` detects every weight-`1` Pauli operator
(`DetectsUpTo 1`), yet has composite `siteDistance = 1` because `Z_{(0,0)} Z_{(0,1)}` acts on
site `0` alone and distinguishes the two basis codewords. -/
theorem coarseGrained_siteDistance_lt_pauli :
    let Λ : Finset (Fin 2) := Finset.univ
    let c0 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 0
    let c1 : ↥Λ × Fin 2 → ZMod 2 := fun _ => 1
    let c2 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 0 else 1
    let c3 : ↥Λ × Fin 2 → ZMod 2 := fun p => if p.2 = 0 then 1 else 0
    let v₁ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c0 ∨ s = c1 then 1 else 0
    let v₂ : (↥Λ × Fin 2 → ZMod 2) → ℂ := fun s => if s = c2 ∨ s = c3 then 1 else 0
    let Q : Submodule ℂ ((↥Λ × Fin 2 → ZMod 2) → ℂ) := Submodule.span ℂ {v₁, v₂}
    Q.DetectsUpTo 1 ∧
      siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ
        (coarseConfigEquiv Λ (Fin 2))).toLinearMap) = 1 :=
  ⟨coarseGrained_detectsUpTo_one, le_antisymm
    (iInf_le_of_le {0} (iInf_le_of_le (Finset.subset_univ _)
      (iInf_le_of_le coarseGrained_not_correctable_zero (by simp))))
    (one_le_siteDistance _)⟩

end PauliComparison

end TauCeti.QuantumSpin
