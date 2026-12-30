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
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Matrix.DotProduct
import TauCeti.InformationTheory.Hamming
import TauCeti.LinearAlgebra.Matrix.DotProduct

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

/-- Reindexing along an equivalence preserves `Submodule.IsDetectable`. -/
private theorem isDetectable_submatrix_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Q : Submodule ℂ (α → ℂ)) (E : Matrix α α ℂ) :
    (Q.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap).IsDetectable
      (E.submatrix e.symm e.symm) ↔ Q.IsDetectable E := by
  have hdot (ψ φ : α → ℂ) :
      star (ψ ∘ e.symm) ⬝ᵥ ((E.submatrix e.symm e.symm) *ᵥ (φ ∘ e.symm)) =
        star ψ ⬝ᵥ (E *ᵥ φ) :=
    Matrix.comp_equiv_symm_dotProduct_reindex_mulVec e e E (star ψ) φ
  have hdot₀ (ψ φ : α → ℂ) : star (ψ ∘ e.symm) ⬝ᵥ (φ ∘ e.symm) = star ψ ⬝ᵥ φ :=
    comp_equiv_dotProduct_comp_equiv (star ψ) φ e.symm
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
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Λ) (· ∉ A)).trans
        (Equiv.subtypeEquivRight fun _ => Finset.mem_sdiff.symm)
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
  siteDistance_eq_top_iff.2 fun _ _ => Submodule.isCorrectable_of_finrank_le_one hQ _

/-- A code of dimension at least `2` has site-weight distance at most `Λ.card`. -/
theorem siteDistance_le_card_of_two_le_finrank {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hQ : 2 ≤ Module.finrank ℂ Q) : siteDistance Q ≤ (Λ.card : ℕ∞) := by
  have hnc : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.Subset.refl Λ)) := by
    intro hcorr
    have hcompl : Q.IsCorrectable
        (inclusion (S := S) (R := ℂ) (Finset.sdiff_subset : Λ \ Λ ⊆ Λ)) :=
      isCorrectable_inclusion_mono (by rw [Finset.sdiff_self]) (Finset.empty_subset Λ)
        (isCorrectable_inclusion_empty Q)
    have := finrank_le_one_of_isCorrectable_inclusion_compl (Finset.Subset.refl Λ) hcorr hcompl
    omega
  exact siteDistance_le_of_not_isCorrectable (Finset.Subset.refl Λ) hnc

/-- If `siteDistance Q < ⊤`, it is attained by a non-correctable subregion `A ⊆ Λ`. -/
theorem exists_not_isCorrectable_of_siteDistance_lt_top {Q : Submodule ℂ ((Λ → S) → ℂ)}
    (hlt : siteDistance Q < ⊤) :
    ∃ (A : Finset L) (hA : A ⊆ Λ),
      (A.card : ℕ∞) = siteDistance Q ∧ ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) hA) := by
  have : Nonempty (Finset L) := ⟨∅⟩
  obtain ⟨A, hAeq⟩ := ENat.exists_eq_iInf fun A : Finset L =>
    ⨅ (_ : A ⊆ Λ) (_ : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) ‹_›)), (A.card : ℕ∞)
  have hAlt : (⨅ (_ : A ⊆ Λ) (_ : ¬ Q.IsCorrectable (inclusion (S := S) (R := ℂ) ‹_›)),
      (A.card : ℕ∞)) < ⊤ := by rwa [hAeq]
  obtain ⟨hA, hnc_lt⟩ := iInf_lt_iff.1 hAlt
  obtain ⟨hnc, _⟩ := iInf_lt_iff.1 hnc_lt
  exact ⟨A, hA, by simpa [hA, hnc, siteDistance] using hAeq, hnc⟩

end SiteDistance

section PauliComparison

/-- Reindexing between configurations of composite `κ`-qubit sites on `Λ` and configurations of
the qubit register `Λ × κ`. -/
def coarseConfigEquiv (Λ : Finset L) (κ : Type*) : (↥Λ → κ → ZMod 2) ≃ (↥Λ × κ → ZMod 2) :=
  (Equiv.curry ↥Λ κ (ZMod 2)).symm

/-- **Single-qubit site-weight distance equals Pauli-weight distance**: for single-qubit sites
`S = ZMod 2` on a finite register `ι`, `t + 1 ≤ siteDistance Q` if and only if `Q` detects every
Pauli operator of weight at most `t`. -/
theorem le_siteDistance_iff_detectsUpTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Submodule ℂ ((ι → ZMod 2) → ℂ)) (t : ℕ) :
    ((t + 1 : ℕ) : ℕ∞) ≤
        siteDistance (Q.map
          (LinearEquiv.funCongrLeft ℂ ℂ (TauCeti.univConfigEquiv (ι := ι))).toLinearMap) ↔
      Q.DetectsUpTo t := by
  let e := TauCeti.univConfigEquiv (ι := ι)
  let Q' := Q.map (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap
  have hdet (A : Finset ι) (O : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
      Q'.IsDetectable (inclusion (Finset.subset_univ A) O) ↔ Q.IsDetectable (A.localOp O) := by
    rw [← Finset.submatrix_localOp_univConfigEquiv A O]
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

/-- The qubit subregion of `↥Λ × κ` corresponding to composite sites `A ⊆ Λ`. -/
private def coarseSubregion {L κ : Type*} [DecidableEq L] [Fintype κ]
    (Λ A : Finset L) : Finset (↥Λ × κ) :=
  A.subtype (· ∈ Λ) ×ˢ (Finset.univ : Finset κ)

/-- Equivalence identifying qubit configurations on `coarseSubregion Λ A` with composite-site
configurations on `A`. -/
private def coarseSubregionEquiv {L κ : Type*} [DecidableEq L] [Fintype κ]
    {Λ A : Finset L} (hA : A ⊆ Λ) :
    (↥(coarseSubregion Λ A (κ := κ)) → ZMod 2) ≃ (↥A → κ → ZMod 2) :=
  let e1 : ↥(coarseSubregion Λ A (κ := κ)) ≃ {p : ↥Λ × κ // p.1 ∈ A.subtype (· ∈ Λ)} :=
    Equiv.subtypeEquivRight fun _ => by simp [coarseSubregion]
  let e2 : {p : ↥Λ × κ // p.1 ∈ A.subtype (· ∈ Λ)} ≃ {i : ↥Λ // i ∈ A.subtype (· ∈ Λ)} × κ :=
    Equiv.prodSubtypeFstEquivSubtypeProd
  let e3 : {i : ↥Λ // i ∈ A.subtype (· ∈ Λ)} ≃ ↥A :=
    (Equiv.subtypeEquivRight fun (_ : ↥Λ) => Finset.mem_subtype).trans
      (Equiv.subtypeSubtypeEquivSubtype fun {x : L} (hx : x ∈ A) => hA hx)
  let eIdx : ↥(coarseSubregion Λ A (κ := κ)) ≃ ↥A × κ :=
    (e1.trans e2).trans (e3.prodCongr (.refl κ))
  (eIdx.arrowCongr (.refl (ZMod 2))).trans (Equiv.curry ↥A κ (ZMod 2))

/-- Embedding a local operator on composite `κ`-qubit sites `A ⊆ Λ` into `Λ × κ`. -/
private theorem submatrix_localOp_coarse_eq_inclusion {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ A : Finset L} (hA : A ⊆ Λ)
    (O : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ) :
    ((coarseSubregion Λ A (κ := κ)).localOp
      (O.submatrix (coarseSubregionEquiv hA) (coarseSubregionEquiv hA))).submatrix
      (coarseConfigEquiv Λ κ) (coarseConfigEquiv Λ κ) = inclusion hA O := by
  ext σ τ
  simp only [submatrix_apply, Finset.localOp_apply, inclusion_apply, coarseConfigEquiv]
  have hcond : (∀ p : ↥Λ × κ, p ∉ coarseSubregion Λ A → σ p.1 p.2 = τ p.1 p.2) ↔
      ∀ i : ↥Λ, (i : L) ∉ A → σ i = τ i := by
    constructor
    · intro H i hi; funext k
      exact H (i, k) fun hm => by simp [coarseSubregion, hi] at hm
    · intro H ⟨i, k⟩ hp
      have hi : (i : L) ∉ A := fun hiA => hp (by simp [coarseSubregion, hiA])
      exact congrFun (H i hi) k
  have hres (ξ : ↥Λ → κ → ZMod 2) :
      coarseSubregionEquiv hA ((coarseSubregion Λ A).restrict
        ((Equiv.curry ↥Λ κ (ZMod 2)).symm ξ)) =
      Finset.restrict₂ (π := fun _ => κ → ZMod 2) hA ξ := by
    funext a k
    simp [coarseSubregionEquiv]; rfl
  refine if_congr hcond ?_ rfl
  rw [hres, hres]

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
  have hBcard : (coarseSubregion Λ A (κ := κ)).card ≤ t := by
    rw [coarseSubregion, Finset.card_product, Finset.card_univ, Finset.card_subtype]
    calc (A.filter (· ∈ Λ)).card * Fintype.card κ
        ≤ A.card * Fintype.card κ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = Fintype.card κ * A.card := mul_comm _ _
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

/-- A Pauli operator whose support projects into `A ⊆ Λ` lifts under `coarseConfigEquiv` to a
site-local operator on `A`. -/
private theorem exists_inclusion_eq_pauliOp_submatrix {L κ : Type*} [DecidableEq L]
    [Fintype κ] [DecidableEq κ] {Λ A : Finset L} (hAsub : A ⊆ Λ)
    (a b : ↥Λ × κ → ZMod 2)
    (hS : ∀ p : ↥Λ × κ, a p ≠ 0 ∨ b p ≠ 0 → p.1.val ∈ A) :
    ∃ O_site : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ,
      inclusion hAsub O_site =
        (TauCeti.pauliOp a b).submatrix (coarseConfigEquiv Λ κ) (coarseConfigEquiv Λ κ) := by
  let B := coarseSubregion Λ A (κ := κ)
  let eA := coarseSubregionEquiv hAsub (κ := κ)
  let O_site := (TauCeti.pauliOp (B.restrict a) (B.restrict b)).submatrix eA.symm eA.symm
  refine ⟨O_site, ?_⟩
  rw [← submatrix_localOp_coarse_eq_inclusion hAsub O_site]
  have hsub : O_site.submatrix eA eA = TauCeti.pauliOp (B.restrict a) (B.restrict b) := by
    ext σ τ; simp [O_site]
  rw [hsub, Finset.localOp_pauliOp
    (fun p hp => by_contra fun ha => hp (by simp [coarseSubregion, hS p (Or.inl ha)]))
    (fun p hp => by_contra fun hb => hp (by simp [coarseSubregion, hS p (Or.inr hb)]))]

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
  classical
  let J : Matrix α α ℂ := E - c • 1
  refine Submodule.isDetectable_iff.2 ⟨c, fun ψ hψ φ hφ => ?_⟩
  have h0 : star ψ ⬝ᵥ (J *ᵥ φ) = 0 :=
    Matrix.star_dotProduct_eq_zero_of_mem_span (fun u hu =>
      Matrix.dotProduct_mulVec_eq_zero_of_mem_span (fun w hw => by
        simp [J, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, h u hu w hw]) hφ) hψ
  simpa [J, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_eq_zero] using h0

/-- Helper: a weight-`1` Pauli vector pair `(a, b)` is supported on a single qubit `p`. -/
private theorem pauliWeight_le_one_cases {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α → ZMod 2} (hab : TauCeti.pauliWeight a b ≤ 1) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ∃ p : α, (a = 0 ∨ a = Pi.single p 1) ∧ (b = 0 ∨ b = Pi.single p 1) := by
  have hne0 : TauCeti.pauliWeight a b ≠ 0 := mt TauCeti.pauliWeight_eq_zero_iff.mp h0
  have hw1 : TauCeti.pauliWeight a b = 1 := by omega
  rw [TauCeti.pauliWeight_eq_hammingNorm, TauCeti.hammingNorm_eq_one_iff_exists_eq_single] at hw1
  obtain ⟨p, ⟨x, y⟩, -, hxy⟩ := hw1
  refine ⟨p, ?_, ?_⟩
  · have ha : a = Pi.single p x := funext fun q => by
      have := congrArg Prod.fst (congrFun hxy q)
      by_cases hq : q = p
      · subst hq; simpa using this
      · simpa [hq] using this
    fin_cases x
    · exact Or.inl (by rw [ha]; exact Pi.single_zero p)
    · exact Or.inr ha
  · have hb : b = Pi.single p y := funext fun q => by
      have := congrArg Prod.snd (congrFun hxy q)
      by_cases hq : q = p
      · subst hq; simpa using this
      · simpa [hq] using this
    fin_cases y
    · exact Or.inl (by rw [hb]; exact Pi.single_zero p)
    · exact Or.inr hb

private abbrev witnessΛ : Finset (Fin 2) := Finset.univ
private abbrev WitnessCfg := ↥witnessΛ × Fin 2 → ZMod 2
private def witnessC0 : WitnessCfg := fun _ => 0
private def witnessC1 : WitnessCfg := fun _ => 1
private def witnessC2 : WitnessCfg := fun p => if p.2 = 0 then 0 else 1
private def witnessC3 : WitnessCfg := fun p => if p.2 = 0 then 1 else 0
private def witnessS₁ : Finset WitnessCfg := {witnessC0, witnessC1}
private def witnessS₂ : Finset WitnessCfg := {witnessC2, witnessC3}
private noncomputable def witnessV₁ : WitnessCfg → ℂ := (witnessS₁ : Set WitnessCfg).indicator 1
private noncomputable def witnessV₂ : WitnessCfg → ℂ := (witnessS₂ : Set WitnessCfg).indicator 1

private theorem witnessC0_ne_witnessC1 : witnessC0 ≠ witnessC1 := fun h => by
  simpa [witnessC0, witnessC1] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)

private theorem witnessC2_ne_witnessC3 : witnessC2 ≠ witnessC3 := fun h => by
  simpa [witnessC2, witnessC3] using congrFun h (⟨0, Finset.mem_univ _⟩, 0)

private theorem disjoint_witnessS₁_witnessS₂ : Disjoint witnessS₁ witnessS₂ := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  simp only [witnessS₁, witnessS₂, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with h | h <;>
    have h0 := congrFun h (⟨0, Finset.mem_univ _⟩, 0) <;>
    have h1 := congrFun h (⟨0, Finset.mem_univ _⟩, 1) <;>
    simp [witnessC0, witnessC1, witnessC2, witnessC3] at h0 h1

private theorem star_indicator_one {α : Type*} (s : Finset α) :
    star ((s : Set α).indicator (1 : α → ℂ)) = (s : Set α).indicator 1 := by
  funext x; by_cases hx : x ∈ s <;> simp [hx]

private theorem star_indicator_one_dotProduct_diagonal_mulVec_of_disjoint
    {α : Type*} [Fintype α] [DecidableEq α] {s t : Finset α} (hd : Disjoint s t) (d : α → ℂ) :
    star ((s : Set α).indicator (1 : α → ℂ)) ⬝ᵥ
      (diagonal d *ᵥ (t : Set α).indicator 1) = 0 := by
  rw [star_indicator_one, Matrix.indicator_one_dotProduct]
  exact Finset.sum_eq_zero fun x hx => by
    simp [mulVec_diagonal, Finset.disjoint_left.1 hd hx]

/-- Single-qubit `X` does not connect any two of the four basis strings of the separation code. -/
private theorem coarseGrained_no_single_flip (p : ↥witnessΛ × Fin 2) (s t : WitnessCfg)
    (hs : s ∈ witnessS₁ ∪ witnessS₂) (ht : t ∈ witnessS₁ ∪ witnessS₂) :
    s ≠ t + Pi.single p 1 := by
  intro hst
  let q : ↥witnessΛ × Fin 2 := (⟨1 - p.1.val, Finset.mem_univ _⟩, p.2)
  have hqp : q ≠ p := fun h => by
    have hv : (1 - p.1.val : Fin 2) = p.1.val := congrArg (fun x => x.1.val) h
    rcases p with ⟨⟨i, hi⟩, k⟩; fin_cases i <;> simp at hv
  have h1 := congrFun hst p
  have h2 := congrFun hst q
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqp] at h1 h2
  have hsq (x : WitnessCfg) (hx : x ∈ witnessS₁ ∪ witnessS₂) : x q = x p := by
    simp only [witnessS₁, witnessS₂, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> rfl
  rw [hsq s hs, hsq t ht] at h2; rw [h2, add_zero] at h1
  exact absurd (add_left_cancel (show t p + 0 = t p + 1 by rw [add_zero]; exact h1)) (by decide)

/-- Helper: single-qubit `Z` at `p` is orthogonal/traceless on `{witnessV₁, witnessV₂}`. -/
private theorem coarseGrained_pair_Z_zero (p : ↥witnessΛ × Fin 2) :
    ∀ u ∈ ({witnessV₁, witnessV₂} : Set _), ∀ w ∈ ({witnessV₁, witnessV₂} : Set _),
      star u ⬝ᵥ (TauCeti.pauliOp 0 (Pi.single p 1) *ᵥ w) = 0 := by
  intro u hu w hw
  have hdiag : TauCeti.pauliOp 0 (Pi.single p 1) = diagonal fun s => (-1 : ℂ) ^ (s p).val := by
    ext s t; by_cases hst : s = t <;> simp [TauCeti.pauliOp_apply, hst]
  rw [hdiag]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · rw [witnessV₁, star_indicator_one, Matrix.indicator_one_dotProduct, witnessS₁,
      Finset.sum_pair witnessC0_ne_witnessC1]
    simp [mulVec_diagonal, witnessC0, witnessC1, ZMod.val_one]
  · exact star_indicator_one_dotProduct_diagonal_mulVec_of_disjoint disjoint_witnessS₁_witnessS₂ _
  · exact star_indicator_one_dotProduct_diagonal_mulVec_of_disjoint
      disjoint_witnessS₁_witnessS₂.symm _
  · rw [witnessV₂, star_indicator_one, Matrix.indicator_one_dotProduct, witnessS₂,
      Finset.sum_pair witnessC2_ne_witnessC3]
    by_cases hp2 : p.2 = 0 <;> simp [mulVec_diagonal, witnessC2, witnessC3, hp2, ZMod.val_one]

/-- The separation code `span {witnessV₁, witnessV₂}` detects every weight-`1` Pauli operator. -/
private theorem coarseGrained_detectsUpTo_one :
    (Submodule.span ℂ {witnessV₁, witnessV₂}).DetectsUpTo 1 := by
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
  · have hmem {z : WitnessCfg → ℂ} (hz : z ∈ ({witnessV₁, witnessV₂} : Set _)) (x : WitnessCfg) :
        z x = 0 ∨ x ∈ witnessS₁ ∪ witnessS₂ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · by_cases h : x ∈ witnessS₁
        · exact Or.inr (Finset.mem_union_left _ h)
        · exact Or.inl (by simp [witnessV₁, h])
      · by_cases h : x ∈ witnessS₂
        · exact Or.inr (Finset.mem_union_right _ h)
        · exact Or.inl (by simp [witnessV₂, h])
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases hmem hu s with hs0 | hs4
    · simp [hs0]
    · rw [TauCeti.pauliOp_mulVec_apply]
      rcases hmem hw (s + Pi.single p 1) with ht0 | ht4
      · simp [ht0]
      · exact (coarseGrained_no_single_flip p (s + Pi.single p 1) s ht4 hs4 rfl).elim

/-- Helper: `Z_{(0,0)} Z_{(0,1)}` on composite site `{0}` matches the global diagonal matrix. -/
private theorem coarseGrained_site_zero_diag_eq :
    let A₀ : Finset (Fin 2) := {0}
    let O_Z : Matrix (↥A₀ → Fin 2 → ZMod 2) (↥A₀ → Fin 2 → ZMod 2) ℂ :=
      diagonal fun σ => (-1 : ℂ) ^ (σ ⟨0, Finset.mem_singleton_self 0⟩ 0 +
        σ ⟨0, Finset.mem_singleton_self 0⟩ 1).val
    let d : WitnessCfg → ℂ :=
      fun s => (-1 : ℂ) ^ (s (⟨0, Finset.mem_univ _⟩, 0) + s (⟨0, Finset.mem_univ _⟩, 1)).val
    (inclusion (Finset.subset_univ A₀) O_Z).submatrix
      (coarseConfigEquiv witnessΛ (Fin 2)).symm (coarseConfigEquiv witnessΛ (Fin 2)).symm =
      diagonal d := by
  intro A₀ O_Z d
  have hinc : inclusion (Finset.subset_univ A₀) O_Z =
      (O_Z ⊗ₖ (1 : Matrix ({i : ↥witnessΛ // (i : Fin 2) ∉ A₀} → Fin 2 → ZMod 2) _ ℂ)).submatrix
        (configurationEquiv (Finset.subset_univ A₀))
        (configurationEquiv (Finset.subset_univ A₀)) := by
    ext σ τ
    simpa only [submatrix_apply, Equiv.symm_apply_apply] using
      congrFun (congrFun (submatrix_inclusion (Finset.subset_univ A₀) O_Z)
        (configurationEquiv (Finset.subset_univ A₀) σ))
        (configurationEquiv (Finset.subset_univ A₀) τ)
  rw [hinc, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.submatrix_diagonal_equiv, Matrix.submatrix_diagonal_equiv]
  congr 1; funext s
  simp [d, coarseConfigEquiv, configurationEquiv_apply_fst]

/-- The composite site `{0}` is not erasure-correctable for the separation code because
`Z_{(0,0)} Z_{(0,1)}` acts as `+1` on `witnessV₁` and `-1` on `witnessV₂`. -/
private theorem coarseGrained_not_correctable_zero :
    let Q : Submodule ℂ (WitnessCfg → ℂ) := Submodule.span ℂ {witnessV₁, witnessV₂}
    ¬ (Q.map (LinearEquiv.funCongrLeft ℂ ℂ
        (coarseConfigEquiv witnessΛ (Fin 2))).toLinearMap).IsCorrectable
      (inclusion (S := Fin 2 → ZMod 2) (R := ℂ) (Finset.subset_univ ({0} : Finset (Fin 2)))) := by
  intro Q hcorr
  let d : WitnessCfg → ℂ :=
    fun s => (-1 : ℂ) ^ (s (⟨0, Finset.mem_univ _⟩, 0) + s (⟨0, Finset.mem_univ _⟩, 1)).val
  have hdet' : Q.IsDetectable (diagonal d) := by
    rw [← coarseGrained_site_zero_diag_eq]
    exact (isDetectable_submatrix_iff (coarseConfigEquiv witnessΛ (Fin 2)).symm Q _).1
      ((isCorrectable_inclusion_iff _ (Finset.subset_univ ({0} : Finset (Fin 2)))).1 hcorr _)
  obtain ⟨c, hc⟩ := Submodule.isDetectable_iff.1 hdet'
  have hv1_m : witnessV₁ ∈ Q := Submodule.subset_span (Set.mem_insert _ _)
  have hv2_m : witnessV₂ ∈ Q := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h1 := hc witnessV₁ hv1_m witnessV₁ hv1_m
  have h2 := hc witnessV₂ hv2_m witnessV₂ hv2_m
  have hv1_n : star witnessV₁ ⬝ᵥ witnessV₁ = 2 := by
    rw [witnessV₁, star_indicator_one, Matrix.indicator_one_dotProduct_self, witnessS₁,
      Finset.card_pair witnessC0_ne_witnessC1]; norm_num
  have hv2_n : star witnessV₂ ⬝ᵥ witnessV₂ = 2 := by
    rw [witnessV₂, star_indicator_one, Matrix.indicator_one_dotProduct_self, witnessS₂,
      Finset.card_pair witnessC2_ne_witnessC3]; norm_num
  have hv1_a : star witnessV₁ ⬝ᵥ (diagonal d *ᵥ witnessV₁) = 2 := by
    rw [witnessV₁, star_indicator_one, Matrix.indicator_one_dotProduct, witnessS₁,
      Finset.sum_pair witnessC0_ne_witnessC1]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    simp [mulVec_diagonal, d, witnessC0, witnessC1, h11]; norm_num
  have hv2_a : star witnessV₂ ⬝ᵥ (diagonal d *ᵥ witnessV₂) = -2 := by
    rw [witnessV₂, star_indicator_one, Matrix.indicator_one_dotProduct, witnessS₂,
      Finset.sum_pair witnessC2_ne_witnessC3]
    simp [mulVec_diagonal, d, witnessC2, witnessC3, ZMod.val_one]; norm_num
  rw [hv1_a, hv1_n] at h1; rw [hv2_a, hv2_n] at h2
  have : (2 : ℂ) = -2 := h1.trans h2.symm; norm_num at this

/-- **Separation witness between site-weight and Pauli-weight distance**: on two composite
two-qubit sites (`Λ = Finset.univ : Finset (Fin 2)`, `κ = Fin 2`), there exists a
two-dimensional code (spanned by `|0000⟩ + |1111⟩` and `|0101⟩ + |1010⟩`) that detects every
weight-`1` Pauli operator (`DetectsUpTo 1`), yet has composite `siteDistance = 1` because
`Z_{(0,0)} Z_{(0,1)}` acts on site `0` alone and distinguishes the two basis codewords. -/
theorem coarseGrained_siteDistance_lt_pauli :
    ∃ Q : Submodule ℂ ((↥(Finset.univ : Finset (Fin 2)) × Fin 2 → ZMod 2) → ℂ),
      Module.finrank ℂ Q = 2 ∧ Q.DetectsUpTo 1 ∧
        siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ
          (coarseConfigEquiv Finset.univ (Fin 2))).toLinearMap) = 1 := by
  let Q : Submodule ℂ (WitnessCfg → ℂ) := Submodule.span ℂ {witnessV₁, witnessV₂}
  have hli : LinearIndependent ℂ ![witnessV₁, witnessV₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hv1_n : star witnessV₁ ⬝ᵥ witnessV₁ = 2 := by
      rw [witnessV₁, star_indicator_one, Matrix.indicator_one_dotProduct_self, witnessS₁,
        Finset.card_pair witnessC0_ne_witnessC1]; norm_num
    have hv2_n : star witnessV₂ ⬝ᵥ witnessV₂ = 2 := by
      rw [witnessV₂, star_indicator_one, Matrix.indicator_one_dotProduct_self, witnessS₂,
        Finset.card_pair witnessC2_ne_witnessC3]; norm_num
    have h12 : star witnessV₁ ⬝ᵥ witnessV₂ = 0 := by
      rw [witnessV₁, witnessV₂, star_indicator_one,
        Matrix.indicator_one_dotProduct_indicator_one,
        Finset.disjoint_iff_inter_eq_empty.1 disjoint_witnessS₁_witnessS₂]; simp
    have h21 : star witnessV₂ ⬝ᵥ witnessV₁ = 0 := by
      rw [witnessV₁, witnessV₂, star_indicator_one,
        Matrix.indicator_one_dotProduct_indicator_one,
        Finset.disjoint_iff_inter_eq_empty.1 disjoint_witnessS₁_witnessS₂.symm]; simp
    rw [Fin.sum_univ_two] at hg
    fin_cases i
    · have h := congrArg (star witnessV₁ ⬝ᵥ ·) hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, hv1_n, h12,
        mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (by norm_num)
    · have h := congrArg (star witnessV₂ ⬝ᵥ ·) hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, hv2_n, h21,
        mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right (by norm_num)
  have hrange : Set.range ![witnessV₁, witnessV₂] = {witnessV₁, witnessV₂} := by
    ext x; simp [or_comm]
  have hdim : Module.finrank ℂ Q = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ {witnessV₁, witnessV₂}) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hle : siteDistance (Q.map (LinearEquiv.funCongrLeft ℂ ℂ
      (coarseConfigEquiv witnessΛ (Fin 2))).toLinearMap) ≤ 1 := by
    simpa using siteDistance_le_of_not_isCorrectable
      (Finset.subset_univ ({0} : Finset (Fin 2))) coarseGrained_not_correctable_zero
  exact ⟨Q, hdim, coarseGrained_detectsUpTo_one, le_antisymm hle (one_le_siteDistance _)⟩

end PauliComparison

end TauCeti.QuantumSpin
