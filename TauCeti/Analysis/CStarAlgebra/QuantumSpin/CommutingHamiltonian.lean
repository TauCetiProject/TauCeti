/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.Eigenvalues.CommonKernel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Commuting positive local Hamiltonians and ground projectors

This file constructs the finite-volume Hamiltonian `H_B = ∑_{supp i ⊆ B} ι(G_i)` and the local
and global ground-space projectors `P_B = ∏_{supp i ⊆ B} ι(P_i)` and `P = ∏_i ι(P_i)` of a
pairwise commuting family of positive semidefinite local quantum-spin terms `G_i`
(`TauCeti.QuantumSpin.CommutingLocalFamily`), where `P_i = cfc ({0}.indicator 1) G_i` is the
kernel projector of `G_i` and `Q_i = 1 - P_i` is its excited-state projector. Local terms are
not assumed idempotent: a uniform lower bound `G_i² ≥ γ G_i` suffices to give `H_B ≥ γ ∑ Q_i`,
`H_B ≥ γ (1 - P_B)`, and `spec H_B ⊆ {0} ∪ [γ, ∞)` (and similarly for the full Hamiltonian `H`).
When the terms are star projections, `P_i = 1 - G_i`, `Q_i = G_i`, and the spectrum consists of
natural numbers bounded by the number of terms.

It also provides the compatibility of `TauCeti.QuantumSpin.inclusion` with the Hermitian
functional calculus, positive semidefiniteness, and commutation, as well as site coarse-graining
along any block embedding `site : M × F ↪ L`, which preserves Hamiltonians, ground projectors,
spectra, and local gaps.

## Main definitions

* `TauCeti.QuantumSpin.CommutingLocalFamily`: a family of positive semidefinite local operators
  supported on subregions of a finite region `Λ` whose inclusions into `A_Λ` pairwise commute.
* `TauCeti.QuantumSpin.CommutingLocalFamily.regionHamiltonian` and `hamiltonian`: the local
  Hamiltonian of a subregion `B ⊆ Λ` and the full Hamiltonian on `Λ`.
* `TauCeti.QuantumSpin.CommutingLocalFamily.regionGroundProj`, `fullRegionGroundProj`, and
  `groundProj`: the products of kernel projectors of terms inside `B` or in all of `Λ`.
* `TauCeti.QuantumSpin.coarseRegion`, `coarseConfigEquiv`, `coarseGrainStarAlgEquiv`, and
  `CommutingLocalFamily.coarseGrain`: blocking elementary sites into super-sites along an
  injective map `M × F ↪ L`.

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Function Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace TauCeti.QuantumSpin

section InclusionCompat

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

/-- The inclusion of local algebras commutes with the real continuous functional calculus. -/
theorem cfc_inclusion {𝕜 : Type*} [RCLike 𝕜] (h : Λ ⊆ Λ') (f : ℝ → ℝ)
    (x : Matrix (Λ → S) (Λ → S) 𝕜) :
    cfc f (inclusion h x) = inclusion h (cfc f x) := by
  by_cases hS : Nonempty S
  · have hSA_iff : IsSelfAdjoint (inclusion h x) ↔ IsSelfAdjoint x := by
      rw [IsSelfAdjoint, IsSelfAdjoint, ← map_star (inclusion h)]
      exact (inclusion_injective h).eq_iff
    by_cases hx : IsSelfAdjoint x
    · exact (StarAlgHom.map_cfc (inclusion h) f x
        (x.finite_real_spectrum.continuousOn f) (continuous_inclusion h) hx
        (hSA_iff.2 hx)).symm
    · rw [cfc_apply_of_not_predicate _ hx, cfc_apply_of_not_predicate _ (mt hSA_iff.1 hx),
        map_zero]
  · have : IsEmpty S := not_nonempty_iff.1 hS
    by_cases hΛ : Λ.Nonempty
    · obtain ⟨a, ha⟩ := hΛ
      have : IsEmpty (Λ → S) := ⟨fun σ => isEmptyElim (σ ⟨a, ha⟩)⟩
      have : IsEmpty (Λ' → S) := ⟨fun σ => isEmptyElim (σ ⟨a, h ha⟩)⟩
      exact Subsingleton.elim _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
      subst hΛ
      by_cases hΛ' : Λ'.Nonempty
      · obtain ⟨a, ha⟩ := hΛ'
        have : IsEmpty (Λ' → S) := ⟨fun σ => isEmptyElim (σ ⟨a, ha⟩)⟩
        exact Subsingleton.elim _ _
      · rw [Finset.not_nonempty_iff_eq_empty] at hΛ'
        subst hΛ'
        simp

/-- The inclusion of a positive semidefinite local observable is positive semidefinite. -/
theorem posSemidef_inclusion {𝕜 : Type*} [RCLike 𝕜] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) 𝕜} (hx : x.PosSemidef) :
    (inclusion h x).PosSemidef := by
  have heq : inclusion h x =
      (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ 𝕜)).submatrix
        (configurationEquiv h) (configurationEquiv h) := by
    ext σ τ
    rw [submatrix_apply, ← submatrix_inclusion h x, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  rw [heq]
  exact (hx.kronecker PosSemidef.one).submatrix _

/-- When there is at least one basis state, the inclusion reflects positive semidefiniteness. -/
@[simp]
theorem posSemidef_inclusion_iff {𝕜 : Type*} [RCLike 𝕜] [Nonempty S] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) 𝕜} :
    (inclusion h x).PosSemidef ↔ x.PosSemidef := by
  refine ⟨fun hx => ?_, posSemidef_inclusion h⟩
  have hE := hx.quantumSpinPartialTrace h
  rw [partialTrace_inclusion] at hE
  have hc : (0 : ℝ) < (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have : x = ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : ℝ)⁻¹ : ℝ) •
      ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : 𝕜) • x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
    simp
  rw [this]
  exact hE.smul (inv_nonneg.2 hc.le)

/-- The inclusion of local algebras reflects commutation. -/
theorem commute_of_commute_inclusion [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x y : Matrix (Λ → S) (Λ → S) R} (hc : Commute (inclusion h x) (inclusion h y)) :
    Commute x y := by
  by_cases hS : Nonempty S
  · exact inclusion_injective h (by simpa [Commute, SemiconjBy] using hc.eq)
  · have : IsEmpty S := not_nonempty_iff.1 hS
    by_cases hΛ : Λ.Nonempty
    · obtain ⟨a, ha⟩ := hΛ
      have h1 : IsEmpty (Λ → S) := ⟨fun σ => isEmptyElim (σ ⟨a, ha⟩)⟩
      exact Subsingleton.elim _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
      subst hΛ
      have : Unique (({} : Finset L) → S) := inferInstance
      ext σ τ
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_eq_single σ (fun a ha => absurd (Subsingleton.elim a σ) ha),
        Fintype.sum_eq_single σ (fun a ha => absurd (Subsingleton.elim a σ) ha)]
      simp [Subsingleton.elim τ σ, mul_comm]

end InclusionCompat

section CommutingLocalFamily

variable {L S 𝕜 ι : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]

/-- A family of positive semidefinite local operators supported on subregions `supp i ⊆ Λ`
whose inclusions into the local algebra of `Λ` pairwise commute. -/
@[ext]
structure CommutingLocalFamily (𝕜 : Type*) [RCLike 𝕜] {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ : Finset L} {ι : Type*} (supp : ι → Finset L) (hsupp : ∀ i, supp i ⊆ Λ) where
  /-- The local positive semidefinite term on `supp i`. -/
  term : (i : ι) → Matrix (supp i → S) (supp i → S) 𝕜
  /-- Each local term is positive semidefinite. -/
  posSemidef : ∀ i, (term i).PosSemidef
  /-- The inclusions of all terms into `Λ` pairwise commute. -/
  commute : ∀ i j, Commute (inclusion (hsupp i) (term i)) (inclusion (hsupp j) (term j))

namespace CommutingLocalFamily

variable {Λ : Finset L} {supp : ι → Finset L} {hsupp : ∀ i, supp i ⊆ Λ}
variable (F : CommutingLocalFamily 𝕜 (S := S) supp hsupp)

/-- The `i`-th local term included into the full region `Λ`. -/
def fullTerm (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (hsupp i) (F.term i)

theorem fullTerm_def (i : ι) : F.fullTerm i = inclusion (hsupp i) (F.term i) :=
  (rfl)

/-- The local kernel projector `P_i = cfc ({0}.indicator 1) G_i` on `supp i`. -/
def localKernelProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.term i)

theorem localKernelProj_def (i : ι) :
    F.localKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.term i) :=
  (rfl)

/-- The local excited-state projector `Q_i = 1 - P_i` on `supp i`. -/
def localExcitedProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  1 - F.localKernelProj i

theorem localExcitedProj_def (i : ι) : F.localExcitedProj i = 1 - F.localKernelProj i :=
  (rfl)

/-- The kernel projector of the `i`-th term included into the full region `Λ`. -/
def fullKernelProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (hsupp i) (F.localKernelProj i)

theorem fullKernelProj_def (i : ι) :
    F.fullKernelProj i = inclusion (hsupp i) (F.localKernelProj i) :=
  (rfl)

/-- The excited-state projector of the `i`-th term included into the full region `Λ`. -/
def fullExcitedProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (hsupp i) (F.localExcitedProj i)

theorem fullExcitedProj_def (i : ι) :
    F.fullExcitedProj i = inclusion (hsupp i) (F.localExcitedProj i) :=
  (rfl)

theorem fullTerm_posSemidef (i : ι) : (F.fullTerm i).PosSemidef :=
  posSemidef_inclusion (hsupp i) (F.posSemidef i)

theorem fullTerm_commute (i j : ι) : Commute (F.fullTerm i) (F.fullTerm j) :=
  F.commute i j

theorem isStarProjection_localKernelProj (i : ι) : IsStarProjection (F.localKernelProj i) :=
  TauCeti.isStarProjection_cfc_indicator (F.term i) _

theorem isStarProjection_localExcitedProj (i : ι) : IsStarProjection (F.localExcitedProj i) :=
  (F.isStarProjection_localKernelProj i).one_sub

theorem isStarProjection_fullKernelProj (i : ι) : IsStarProjection (F.fullKernelProj i) :=
  (F.isStarProjection_localKernelProj i).map (inclusion (hsupp i))

theorem isStarProjection_fullExcitedProj (i : ι) : IsStarProjection (F.fullExcitedProj i) :=
  (F.isStarProjection_localExcitedProj i).map (inclusion (hsupp i))

/-- The included kernel projector is the zero-eigenspace projector of the included term. -/
theorem fullKernelProj_eq_cfc (i : ι) :
    F.fullKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullTerm i) := by
  rw [fullKernelProj_def, localKernelProj_def, fullTerm_def, cfc_inclusion]

/-- The included excited-state projector is `1 - P_i`. -/
@[simp]
theorem fullExcitedProj_eq_one_sub (i : ι) :
    F.fullExcitedProj i = 1 - F.fullKernelProj i := by
  rw [fullExcitedProj_def, localExcitedProj_def, map_sub, map_one, fullKernelProj_def]

@[simp]
theorem fullTerm_mul_fullKernelProj (i : ι) :
    F.fullTerm i * F.fullKernelProj i = 0 := by
  rw [fullKernelProj_eq_cfc, (F.fullTerm_posSemidef i).1.mul_cfc_indicator_zero]

@[simp]
theorem fullKernelProj_mul_fullTerm (i : ι) :
    F.fullKernelProj i * F.fullTerm i = 0 := by
  rw [fullKernelProj_eq_cfc, (F.fullTerm_posSemidef i).1.cfc_indicator_zero_mul]

theorem fullKernelProj_commute (i j : ι) :
    Commute (F.fullKernelProj i) (F.fullKernelProj j) := by
  rw [fullKernelProj_eq_cfc, fullKernelProj_eq_cfc]
  exact (((F.fullTerm_commute i j).cfc_real _).symm.cfc_real _).symm

theorem fullKernelProj_commute_fullTerm (i j : ι) :
    Commute (F.fullKernelProj i) (F.fullTerm j) := by
  rw [fullKernelProj_eq_cfc]
  exact (F.fullTerm_commute i j).cfc_real _

theorem fullKernelProj_mulVec_eq_self_iff (i : ι) (v : (Λ → S) → 𝕜) :
    F.fullKernelProj i *ᵥ v = v ↔ F.fullTerm i *ᵥ v = 0 := by
  rw [fullKernelProj_eq_cfc]
  exact (F.fullTerm_posSemidef i).1.mulVec_cfc_indicator_zero_eq_self_iff v

/-- Simultaneous orthonormal eigenbasis with real eigenvalues for all included terms. -/
theorem exists_orthonormalBasis_fullTerm_apply_eq_smul :
    ∃ (e : OrthonormalBasis (Λ → S) 𝕜 (EuclideanSpace 𝕜 (Λ → S)))
      (lam : ι → (Λ → S) → ℝ),
      ∀ i j, toEuclideanLin (F.fullTerm i) (e j) = (lam i j : 𝕜) • e j :=
  IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
    (fun i => (F.fullTerm_posSemidef i).1)
    (fun i j _ => F.fullTerm_commute i j)

section ProjectorSpecialization

/-- For an idempotent local term (a star projection), its kernel projector is `1 - G_i`. -/
theorem localKernelProj_eq_one_sub_of_isStarProjection {i : ι}
    (hproj : IsStarProjection (F.term i)) :
    F.localKernelProj i = 1 - F.term i :=
  hproj.cfc_indicator_zero_eq_one_sub

/-- For an idempotent local term (a star projection), its excited-state projector is `G_i`. -/
theorem localExcitedProj_eq_term_of_isStarProjection {i : ι}
    (hproj : IsStarProjection (F.term i)) :
    F.localExcitedProj i = F.term i := by
  rw [localExcitedProj_def, F.localKernelProj_eq_one_sub_of_isStarProjection hproj, sub_sub_cancel]

end ProjectorSpecialization

section FiniteFamily

/-- The indices of terms whose support lies inside a region `B`. -/
def termsIn [Fintype ι] (supp : ι → Finset L) (B : Finset L) : Finset ι :=
  Finset.univ.filter fun i => supp i ⊆ B

@[simp]
theorem mem_termsIn [Fintype ι] {supp : ι → Finset L} {B : Finset L} {i : ι} :
    i ∈ termsIn supp B ↔ supp i ⊆ B := by
  simp [termsIn]

theorem termsIn_mono [Fintype ι] {supp : ι → Finset L} {B B' : Finset L} (h : B ⊆ B') :
    termsIn supp B ⊆ termsIn supp B' := fun _ hi =>
  mem_termsIn.2 ((mem_termsIn.1 hi).trans h)

theorem termsIn_eq_univ [Fintype ι] {supp : ι → Finset L} (hsupp : ∀ i, supp i ⊆ Λ) :
    termsIn supp Λ = Finset.univ :=
  Finset.filter_eq_self.2 fun i _ => hsupp i

variable [Fintype ι]

/-- The local Hamiltonian `H_B = ∑_{supp i ⊆ B} ι(G_i)` inside a region `B`. -/
def regionHamiltonian (B : Finset L) : Matrix (B → S) (B → S) 𝕜 :=
  ∑ i ∈ (termsIn supp B).attach, inclusion (mem_termsIn.1 i.property) (F.term i.val)

theorem regionHamiltonian_def (B : Finset L) :
    F.regionHamiltonian B =
      ∑ i ∈ (termsIn supp B).attach, inclusion (mem_termsIn.1 i.property) (F.term i.val) :=
  (rfl)

/-- The Hamiltonian `H_B` included into the full region `Λ`. -/
def fullRegionHamiltonian (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i ∈ termsIn supp B, F.fullTerm i

theorem fullRegionHamiltonian_def (B : Finset L) :
    F.fullRegionHamiltonian B = ∑ i ∈ termsIn supp B, F.fullTerm i :=
  (rfl)

/-- The global Hamiltonian `H = ∑_i ι(G_i)` on `Λ`. -/
def hamiltonian : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i : ι, F.fullTerm i

theorem hamiltonian_def : F.hamiltonian = ∑ i : ι, F.fullTerm i :=
  (rfl)

@[simp]
theorem inclusion_regionHamiltonian {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (F.regionHamiltonian B) = F.fullRegionHamiltonian B := by
  rw [regionHamiltonian_def, map_sum, fullRegionHamiltonian_def,
    ← Finset.sum_attach (termsIn supp B) F.fullTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inclusion_inclusion, fullTerm_def]

@[simp]
theorem fullRegionHamiltonian_self : F.fullRegionHamiltonian Λ = F.hamiltonian := by
  rw [fullRegionHamiltonian_def, termsIn_eq_univ hsupp, hamiltonian_def]

theorem fullRegionHamiltonian_posSemidef (B : Finset L) :
    (F.fullRegionHamiltonian B).PosSemidef :=
  posSemidef_sum _ fun i _ => F.fullTerm_posSemidef i

theorem hamiltonian_posSemidef : F.hamiltonian.PosSemidef :=
  posSemidef_sum _ fun i _ => F.fullTerm_posSemidef i

/-- The local ground-space projector `P_B = ∏_{supp i ⊆ B} ι(P_i)` defined inside `B`. -/
def regionGroundProj (B : Finset L) (hB : B ⊆ Λ) : Matrix (B → S) (B → S) 𝕜 :=
  (termsIn supp B).attach.noncommProd
    (fun i => inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val))
    (fun i _ j _ _ => commute_of_commute_inclusion hB (by
      rw [inclusion_inclusion, inclusion_inclusion]
      exact F.fullKernelProj_commute i.val j.val))

theorem regionGroundProj_def (B : Finset L) (hB : B ⊆ Λ) :
    F.regionGroundProj B hB =
      (termsIn supp B).attach.noncommProd
        (fun i => inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val))
        (fun i _ j _ _ => commute_of_commute_inclusion hB (by
          rw [inclusion_inclusion, inclusion_inclusion]
          exact F.fullKernelProj_commute i.val j.val)) :=
  (rfl)

/-- The local ground-space projector `P_B` included into the full region `Λ`. -/
def fullRegionGroundProj (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  (termsIn supp B).noncommProd F.fullKernelProj (fun i _ j _ _ => F.fullKernelProj_commute i j)

theorem fullRegionGroundProj_def (B : Finset L) :
    F.fullRegionGroundProj B =
      (termsIn supp B).noncommProd F.fullKernelProj
        (fun i _ j _ _ => F.fullKernelProj_commute i j) :=
  (rfl)

/-- The global ground-space projector `P = ∏_i ι(P_i)` on `Λ`. -/
def groundProj : Matrix (Λ → S) (Λ → S) 𝕜 :=
  Finset.univ.noncommProd F.fullKernelProj (fun i _ j _ _ => F.fullKernelProj_commute i j)

theorem groundProj_def :
    F.groundProj =
      Finset.univ.noncommProd F.fullKernelProj (fun i _ j _ _ => F.fullKernelProj_commute i j) :=
  (rfl)

@[simp]
theorem inclusion_regionGroundProj {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (F.regionGroundProj B hB) = F.fullRegionGroundProj B := by
  rw [regionGroundProj_def, fullRegionGroundProj_def]
  rw [Finset.map_noncommProd (termsIn supp B).attach
    (fun i : {i // i ∈ termsIn supp B} =>
      inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val))
    (fun i _ j _ _ => commute_of_commute_inclusion hB (by
      rw [inclusion_inclusion, inclusion_inclusion]
      exact F.fullKernelProj_commute i.val j.val))
    (inclusion hB)]
  refine (Finset.noncommProd_congr (g := fun i => F.fullKernelProj i.val) rfl (fun i _ => ?_)
    (fun i _ j _ _ => by
      rw [onFun, inclusion_inclusion, inclusion_inclusion]
      exact F.fullKernelProj_commute i.val j.val)).trans ?_
  · rw [inclusion_inclusion, fullKernelProj_def]
  · simp only [Finset.noncommProd]
    congr 1
    rw [Finset.attach_val]
    conv_rhs => rw [← Multiset.attach_map_val (termsIn supp B).val]
    rw [Multiset.map_map]
    rfl

@[simp]
theorem fullRegionGroundProj_self : F.fullRegionGroundProj Λ = F.groundProj := by
  rw [fullRegionGroundProj_def, groundProj_def]
  exact Finset.noncommProd_congr (termsIn_eq_univ hsupp) (fun _ _ => rfl) _

theorem isStarProjection_regionGroundProj {B : Finset L} (hB : B ⊆ Λ) :
    IsStarProjection (F.regionGroundProj B hB) :=
  isStarProjection_noncommProd _ _
    (fun i _ => (F.isStarProjection_localKernelProj i.val).map (inclusion _)) _

theorem isStarProjection_fullRegionGroundProj (B : Finset L) :
    IsStarProjection (F.fullRegionGroundProj B) :=
  isStarProjection_noncommProd _ _ (fun i _ => F.isStarProjection_fullKernelProj i) _

theorem isStarProjection_groundProj : IsStarProjection F.groundProj :=
  isStarProjection_noncommProd _ _ (fun i _ => F.isStarProjection_fullKernelProj i) _

/-- Any observable supported in a region disjoint from `B` commutes with `P_B`. -/
theorem commute_fullRegionGroundProj_inclusion_of_disjoint {B C : Finset L}
    (hB : B ⊆ Λ) (hC : C ⊆ Λ) (hd : Disjoint B C) (O : Matrix (C → S) (C → S) 𝕜) :
    Commute (F.fullRegionGroundProj B) (inclusion hC O) := by
  rw [← F.inclusion_regionGroundProj hB]
  exact commute_inclusion_inclusion hB hC hd _ O

/-- The local ground-space projector `P_B` is the zero-eigenspace projector of `H_B`. -/
theorem fullRegionGroundProj_eq_cfc (B : Finset L) :
    F.fullRegionGroundProj B =
      cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullRegionHamiltonian B) := by
  rw [fullRegionHamiltonian_def,
    cfc_indicator_zero_sum_eq_noncommProd (termsIn supp B)
      (fun i _ => F.fullTerm_posSemidef i) (fun i _ j _ _ => F.fullTerm_commute i j),
    fullRegionGroundProj_def]
  exact Finset.noncommProd_congr rfl (fun i _ => F.fullKernelProj_eq_cfc i) _

/-- The region ground-space projector on `B` is the zero-eigenspace projector of `H_B`. -/
theorem regionGroundProj_eq_cfc {B : Finset L} (hB : B ⊆ Λ) :
    F.regionGroundProj B hB =
      cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.regionHamiltonian B) := by
  have hcomm_in : ((termsIn supp B).attach : Set _).Pairwise
      (Commute on fun i : {i // i ∈ termsIn supp B} =>
        inclusion (mem_termsIn.1 i.property) (F.term i.val)) :=
    fun i _ j _ _ => commute_of_commute_inclusion hB (by
      rw [inclusion_inclusion, inclusion_inclusion]
      exact F.fullTerm_commute i.val j.val)
  rw [regionHamiltonian_def,
    cfc_indicator_zero_sum_eq_noncommProd (termsIn supp B).attach
      (fun i _ => posSemidef_inclusion _ (F.posSemidef i.val)) hcomm_in,
    regionGroundProj_def]
  refine Finset.noncommProd_congr rfl (fun (i : {i // i ∈ termsIn supp B}) _ => ?_) _
  rw [localKernelProj_def, cfc_inclusion]

/-- The global ground-space projector `P` is the zero-eigenspace projector of `H`. -/
theorem groundProj_eq_cfc :
    F.groundProj = cfc (Set.indicator {0} (1 : ℝ → ℝ)) F.hamiltonian := by
  rw [← F.fullRegionGroundProj_self, ← F.fullRegionHamiltonian_self,
    F.fullRegionGroundProj_eq_cfc]

/-- A vector is fixed by `P_B` iff it lies in the common kernel of all terms inside `B`. -/
theorem fullRegionGroundProj_mulVec_eq_self_iff (B : Finset L) (v : (Λ → S) → 𝕜) :
    F.fullRegionGroundProj B *ᵥ v = v ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0 := by
  have hC : ((termsIn supp B : Set ι)).Pairwise (Commute on F.fullKernelProj) :=
    fun i _ j _ _ => F.fullKernelProj_commute i j
  have hmul : F.fullRegionGroundProj B *ᵥ v = v ↔
      ∀ i ∈ termsIn supp B, F.fullKernelProj i *ᵥ v = v :=
    noncommProd_mulVec_eq_self_iff (termsIn supp B) F.fullKernelProj
      (fun i _ => F.isStarProjection_fullKernelProj i) hC v
  rw [hmul]
  simp only [mem_termsIn, F.fullKernelProj_mulVec_eq_self_iff]

/-- The range of `P_B` is the common kernel of all terms inside `B`. -/
theorem exists_fullRegionGroundProj_mulVec_eq_iff (B : Finset L) (v : (Λ → S) → 𝕜) :
    (∃ w, F.fullRegionGroundProj B *ᵥ w = v) ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0 := by
  rw [← (F.isStarProjection_fullRegionGroundProj B).isIdempotentElem
    |>.mulVec_eq_self_iff_exists_mulVec, F.fullRegionGroundProj_mulVec_eq_self_iff]

/-- Uniqueness of `P_B` as the Hermitian idempotent onto the common kernel of terms inside `B`. -/
theorem eq_fullRegionGroundProj_of_isHermitian_of_mul_self (B : Finset L)
    {Q : Matrix (Λ → S) (Λ → S) 𝕜} (hH : Q.IsHermitian) (hidem : Q * Q = Q)
    (hrange : ∀ v, (∃ w, Q *ᵥ w = v) ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0) :
    Q = F.fullRegionGroundProj B := by
  have hQ : IsStarProjection Q := ⟨hidem, hH.isSelfAdjoint⟩
  refine eq_of_isStarProjection_of_forall_mulVec_eq_self_iff hQ
    (F.isStarProjection_fullRegionGroundProj B) fun v => ?_
  rw [hQ.isIdempotentElem.mulVec_eq_self_iff_exists_mulVec, hrange,
    ← F.fullRegionGroundProj_mulVec_eq_self_iff]

/-- A vector is fixed by `P` iff it lies in the common kernel of all terms. -/
theorem groundProj_mulVec_eq_self_iff (v : (Λ → S) → 𝕜) :
    F.groundProj *ᵥ v = v ↔ ∀ i, F.fullTerm i *ᵥ v = 0 := by
  rw [← F.fullRegionGroundProj_self, F.fullRegionGroundProj_mulVec_eq_self_iff]
  exact forall_congr' fun i => by simp [hsupp i]

/-- The range of `P` is the common kernel of all terms. -/
theorem exists_groundProj_mulVec_eq_iff (v : (Λ → S) → 𝕜) :
    (∃ w, F.groundProj *ᵥ w = v) ↔ ∀ i, F.fullTerm i *ᵥ v = 0 := by
  rw [← F.isStarProjection_groundProj.isIdempotentElem.mulVec_eq_self_iff_exists_mulVec,
    F.groundProj_mulVec_eq_self_iff]

theorem fullRegionGroundProj_mul_of_subset {B B' : Finset L} (h : B ⊆ B') :
    F.fullRegionGroundProj B' * F.fullRegionGroundProj B = F.fullRegionGroundProj B' :=
  noncommProd_mul_noncommProd_of_subset (termsIn_mono h) F.fullKernelProj
    (fun i _ => F.isStarProjection_fullKernelProj i)
    (fun i _ j _ _ => F.fullKernelProj_commute i j)

theorem fullRegionGroundProj_le_of_subset {B B' : Finset L} (h : B ⊆ B') :
    F.fullRegionGroundProj B' ≤ F.fullRegionGroundProj B :=
  noncommProd_le_noncommProd_of_subset (termsIn_mono h) F.fullKernelProj
    (fun i _ => F.isStarProjection_fullKernelProj i)
    (fun i _ j _ _ => F.fullKernelProj_commute i j)

@[simp]
theorem groundProj_mul_fullRegionGroundProj {B : Finset L} (hB : B ⊆ Λ) :
    F.groundProj * F.fullRegionGroundProj B = F.groundProj := by
  rw [← F.fullRegionGroundProj_self]
  exact F.fullRegionGroundProj_mul_of_subset hB

theorem groundProj_le_fullRegionGroundProj {B : Finset L} (hB : B ⊆ Λ) :
    F.groundProj ≤ F.fullRegionGroundProj B := by
  rw [← F.fullRegionGroundProj_self]
  exact F.fullRegionGroundProj_le_of_subset hB

theorem commute_fullRegionGroundProj (B B' : Finset L) :
    Commute (F.fullRegionGroundProj B) (F.fullRegionGroundProj B') :=
  (Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (Finset.noncommProd_commute _ _ _ _ fun j _ =>
      F.fullKernelProj_commute i j).symm).symm

theorem commute_fullRegionGroundProj_fullTerm (B : Finset L) (i : ι) :
    Commute (F.fullRegionGroundProj B) (F.fullTerm i) :=
  (Finset.noncommProd_commute _ _ _ _ fun j _ =>
    (F.fullKernelProj_commute_fullTerm j i).symm).symm

theorem commute_fullRegionGroundProj_hamiltonian (B : Finset L) :
    Commute (F.fullRegionGroundProj B) F.hamiltonian :=
  Commute.sum_right _ _ _ fun i _ => F.commute_fullRegionGroundProj_fullTerm B i

theorem commute_groundProj_fullRegionGroundProj (B : Finset L) :
    Commute F.groundProj (F.fullRegionGroundProj B) := by
  rw [← F.fullRegionGroundProj_self]
  exact F.commute_fullRegionGroundProj Λ B

theorem fullRegionHamiltonian_mul_fullRegionGroundProj (B : Finset L) :
    F.fullRegionHamiltonian B * F.fullRegionGroundProj B = 0 := by
  rw [F.fullRegionGroundProj_eq_cfc B,
    (F.fullRegionHamiltonian_posSemidef B).1.mul_cfc_indicator_zero]

@[simp]
theorem hamiltonian_mul_groundProj : F.hamiltonian * F.groundProj = 0 := by
  rw [← F.fullRegionHamiltonian_self, ← F.fullRegionGroundProj_self]
  exact F.fullRegionHamiltonian_mul_fullRegionGroundProj Λ

/-- Frustration-freeness: `P ≠ 0` iff `0` lies in the real spectrum of `H`. -/
theorem groundProj_ne_zero_iff_zero_mem_spectrum :
    F.groundProj ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ F.hamiltonian := by
  rw [F.groundProj_eq_cfc]
  exact F.hamiltonian_posSemidef.1.cfc_indicator_zero_ne_zero_iff_zero_mem_spectrum

/-- Frustration-freeness: `P ≠ 0` iff the global common kernel contains a nonzero vector. -/
theorem groundProj_ne_zero_iff_exists_ne_zero_mulVec_eq_zero :
    F.groundProj ≠ 0 ↔ ∃ v : (Λ → S) → 𝕜, v ≠ 0 ∧ ∀ i, F.fullTerm i *ᵥ v = 0 := by
  refine ⟨fun hne => ?_, fun ⟨v, hv, hall⟩ h0 => ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w, F.groundProj *ᵥ w ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext a b
      have := congrFun (h (Pi.single b 1)) a
      simpa [mulVec_single] using this
    refine ⟨F.groundProj *ᵥ w, hw, ?_⟩
    exact (F.groundProj_mulVec_eq_self_iff _).1
      (by rw [mulVec_mulVec, F.isStarProjection_groundProj.isIdempotentElem.eq])
  · have := (F.groundProj_mulVec_eq_self_iff v).2 hall
    rw [h0, zero_mulVec] at this
    exact hv this.symm

section GapBounds

variable {γ : ℝ} (hgap : ∀ i, (F.term i * F.term i - γ • F.term i).PosSemidef)
include hgap

omit [Fintype ι] in
private theorem fullTerm_gap (i : ι) :
    (F.fullTerm i * F.fullTerm i - γ • F.fullTerm i).PosSemidef := by
  have heq : F.fullTerm i * F.fullTerm i - γ • F.fullTerm i =
      inclusion (hsupp i) (F.term i * F.term i - γ • F.term i) := by
    rw [fullTerm_def, map_sub, map_mul, map_real_smul _ (continuous_inclusion _)]
  rw [heq]
  exact posSemidef_inclusion (hsupp i) (hgap i)

/-- Operator lower bound `γ • ∑_{supp i ⊆ B} Q_i ≤ H_B`. -/
theorem smul_sum_fullExcitedProj_le_fullRegionHamiltonian (B : Finset L) :
    γ • ∑ i ∈ termsIn supp B, F.fullExcitedProj i ≤ F.fullRegionHamiltonian B := by
  have heq : ∑ i ∈ termsIn supp B, F.fullExcitedProj i =
      ∑ i ∈ termsIn supp B, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullTerm i)) :=
    Finset.sum_congr rfl fun i _ => by rw [F.fullExcitedProj_eq_one_sub, F.fullKernelProj_eq_cfc]
  rw [heq, fullRegionHamiltonian_def]
  exact smul_sum_one_sub_cfc_indicator_zero_le_sum _
    (fun i _ => F.fullTerm_posSemidef i) (fun i _ => F.fullTerm_gap hgap i)

/-- Operator lower bound `γ • (1 - P_B) ≤ H_B`. -/
theorem smul_one_sub_fullRegionGroundProj_le_fullRegionHamiltonian (B : Finset L) :
    γ • (1 - F.fullRegionGroundProj B) ≤ F.fullRegionHamiltonian B := by
  have h := smul_one_sub_noncommProd_cfc_indicator_zero_le_sum (termsIn supp B)
    (fun i _ => F.fullTerm_posSemidef i)
    (fun i _ j _ _ => F.fullTerm_commute i j)
    (fun i _ => F.fullTerm_gap hgap i)
  rw [← cfc_indicator_zero_sum_eq_noncommProd (termsIn supp B)
    (fun i _ => F.fullTerm_posSemidef i) (fun i _ j _ _ => F.fullTerm_commute i j),
    ← fullRegionHamiltonian_def, ← F.fullRegionGroundProj_eq_cfc B] at h
  exact h

/-- Spectral gap of the region Hamiltonian `H_B`: `spec H_B ⊆ {0} ∪ [γ, ∞)`. -/
theorem spectrum_fullRegionHamiltonian_subset (B : Finset L) :
    spectrum ℝ (F.fullRegionHamiltonian B) ⊆ {0} ∪ Set.Ici γ :=
  spectrum_sum_subset_zero_union_Ici _
    (fun i _ => F.fullTerm_posSemidef i)
    (fun i _ j _ _ => F.fullTerm_commute i j)
    (fun i _ => F.fullTerm_gap hgap i)

/-- Spectral gap of the local Hamiltonian `H_B` in the local algebra of `B`. -/
theorem spectrum_regionHamiltonian_subset {B : Finset L} (hB : B ⊆ Λ) :
    spectrum ℝ (F.regionHamiltonian B) ⊆ {0} ∪ Set.Ici γ := by
  have hcomm_in : ((termsIn supp B).attach : Set _).Pairwise
      (Commute on fun i : {i // i ∈ termsIn supp B} =>
        inclusion (mem_termsIn.1 i.property) (F.term i.val)) :=
    fun i _ j _ _ => commute_of_commute_inclusion hB (by
      rw [inclusion_inclusion, inclusion_inclusion]
      exact F.fullTerm_commute i.val j.val)
  refine spectrum_sum_subset_zero_union_Ici (termsIn supp B).attach
    (fun i _ => posSemidef_inclusion _ (F.posSemidef i.val)) hcomm_in fun i _ => ?_
  rw [← map_mul, ← map_real_smul _ (continuous_inclusion _), ← map_sub]
  exact posSemidef_inclusion _ (hgap i.val)

/-- Operator lower bound `γ • ∑_i Q_i ≤ H`. -/
theorem smul_sum_fullExcitedProj_le_hamiltonian :
    γ • ∑ i : ι, F.fullExcitedProj i ≤ F.hamiltonian := by
  rw [← F.fullRegionHamiltonian_self, ← termsIn_eq_univ hsupp]
  exact F.smul_sum_fullExcitedProj_le_fullRegionHamiltonian hgap Λ

/-- Operator lower bound `γ • (1 - P) ≤ H`. -/
theorem smul_one_sub_groundProj_le_hamiltonian :
    γ • (1 - F.groundProj) ≤ F.hamiltonian := by
  rw [← F.fullRegionHamiltonian_self, ← F.fullRegionGroundProj_self]
  exact F.smul_one_sub_fullRegionGroundProj_le_fullRegionHamiltonian hgap Λ

/-- Spectral gap of the global Hamiltonian `H`: `spec H ⊆ {0} ∪ [γ, ∞)`. -/
theorem spectrum_hamiltonian_subset :
    spectrum ℝ F.hamiltonian ⊆ {0} ∪ Set.Ici γ := by
  rw [← F.fullRegionHamiltonian_self]
  exact F.spectrum_fullRegionHamiltonian_subset hgap Λ

end GapBounds

section ProjectorSpectrum

variable (hproj : ∀ i, IsStarProjection (F.term i))
include hproj

/-- For commuting star-projection terms, the spectrum of `H_B` consists of natural numbers at most
the number of terms inside `B`. -/
theorem spectrum_fullRegionHamiltonian_subset_natCast (B : Finset L) :
    ∀ lam ∈ spectrum ℝ (F.fullRegionHamiltonian B),
      ∃ k : ℕ, k ≤ (termsIn supp B).card ∧ lam = k :=
  spectrum_sum_subset_natCast_of_isStarProjection (termsIn supp B)
    (fun i _ => (hproj i).map (inclusion (hsupp i)))
    (fun i _ j _ _ => F.fullTerm_commute i j)

/-- For commuting star-projection terms, the spectrum of `H` consists of natural numbers at most
the total number of terms. -/
theorem spectrum_hamiltonian_subset_natCast :
    ∀ lam ∈ spectrum ℝ F.hamiltonian, ∃ k : ℕ, k ≤ Fintype.card ι ∧ lam = k := by
  rw [← F.fullRegionHamiltonian_self]
  intro lam hlam
  obtain ⟨k, hk, rfl⟩ := F.spectrum_fullRegionHamiltonian_subset_natCast hproj Λ lam hlam
  exact ⟨k, hk.trans_eq (by simp [termsIn_eq_univ hsupp]), rfl⟩

end ProjectorSpectrum

end FiniteFamily

end CommutingLocalFamily

end CommutingLocalFamily

section CoarseGraining

variable {M F L S R : Type*} [Fintype F]

/-- The region of elementary sites belonging to the blocks indexed by `B`. -/
def coarseRegion (site : M × F ↪ L) (B : Finset M) : Finset L :=
  (B ×ˢ Finset.univ).map site

@[simp]
theorem mem_coarseRegion (site : M × F ↪ L) (B : Finset M) (x : L) :
    x ∈ coarseRegion site B ↔ ∃ m ∈ B, ∃ f : F, site (m, f) = x := by
  simp [coarseRegion]

theorem coarseRegion_mono (site : M × F ↪ L) {B B' : Finset M}
    (h : B ⊆ B') : coarseRegion site B ⊆ coarseRegion site B' :=
  Finset.map_subset_map.2 (Finset.product_subset_product h (Finset.Subset.refl _))

@[simp]
theorem card_coarseRegion (site : M × F ↪ L) (B : Finset M) :
    (coarseRegion site B).card = B.card * Fintype.card F := by
  simp [coarseRegion]

/-- Configurations on the coarse-grained region `coarseRegion site B` identify with
configurations on the super-sites `B` with local basis `F → S`. -/
def coarseConfigEquiv (site : M × F ↪ L) (B : Finset M) :
    (coarseRegion site B → S) ≃ (B → (F → S)) where
  toFun σ m f := σ ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩
  invFun τ x :=
    let p := (Finset.mem_map.1 x.property).choose
    have hp : p ∈ B ×ˢ Finset.univ ∧ site p = x.val := (Finset.mem_map.1 x.property).choose_spec
    τ ⟨p.1, (Finset.mem_product.1 hp.1).1⟩ p.2
  left_inv σ := by
    ext x
    have hp := (Finset.mem_map.1 x.property).choose_spec
    dsimp only
    congr 1
    exact Subtype.ext hp.2
  right_inv τ := by
    ext m f
    have hmem : site (m.val, f) ∈ coarseRegion site B := by simp [coarseRegion, m.property]
    let p := (Finset.mem_map.1 hmem).choose
    have hp : p ∈ B ×ˢ Finset.univ ∧ site p = site (m.val, f) :=
      (Finset.mem_map.1 hmem).choose_spec
    have heq : p = (m.val, f) := site.injective hp.2
    have h1 : p.1 = m.val := congrArg Prod.fst heq
    have h2 : p.2 = f := congrArg Prod.snd heq
    change τ ⟨p.1, (Finset.mem_product.1 hp.1).1⟩ p.2 = τ m f
    have hm : (⟨p.1, (Finset.mem_product.1 hp.1).1⟩ : B) = m := Subtype.ext h1
    exact congrArg₂ (fun a b => τ a b) hm h2

@[simp]
theorem coarseConfigEquiv_apply (site : M × F ↪ L) (B : Finset M)
    (σ : coarseRegion site B → S) (m : B) (f : F) :
    coarseConfigEquiv site B σ m f = σ ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩ :=
  (rfl)

/-- Reindexing ⋆-algebra equivalence between the local algebra of `coarseRegion site B` with
basis `S` and the local algebra of `B` with coarse-grained basis `F → S`. -/
def coarseGrainStarAlgEquiv [DecidableEq M] [DecidableEq L] [DecidableEq F] [Fintype S]
    [CommSemiring R] [StarRing R] (site : M × F ↪ L) (B : Finset M) :
    Matrix (coarseRegion site B → S) (coarseRegion site B → S) R ≃⋆ₐ[R]
      Matrix (B → (F → S)) (B → (F → S)) R :=
  Matrix.reindexStarAlgEquiv R R (coarseConfigEquiv site B)

/-- Coarse-graining commutes with local-algebra inclusions. -/
theorem coarseGrainStarAlgEquiv_inclusion [DecidableEq M] [DecidableEq L] [DecidableEq F]
    [Fintype S] [DecidableEq S] [CommSemiring R] [StarRing R] (site : M × F ↪ L) {B B' : Finset M}
    (h : B ⊆ B') (x : Matrix (coarseRegion site B → S) (coarseRegion site B → S) R) :
    coarseGrainStarAlgEquiv site B' (inclusion (coarseRegion_mono site h) x) =
      inclusion h (coarseGrainStarAlgEquiv site B x) := by
  ext σ τ
  simp only [coarseGrainStarAlgEquiv, coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply,
    inclusion_apply]
  have hagree :
      (∀ i : coarseRegion site B', (i : L) ∉ coarseRegion site B →
        (coarseConfigEquiv site B').symm σ i = (coarseConfigEquiv site B').symm τ i) ↔
      (∀ m : B', (m : M) ∉ B → σ m = τ m) := by
    refine ⟨fun H m hm => funext fun f => ?_, fun H i hi => ?_⟩
    · have hnot : site (m.val, f) ∉ coarseRegion site B := by
        rintro hmem
        obtain ⟨m', hm', f', heq⟩ := (mem_coarseRegion site B _).1 hmem
        exact hm ((Prod.mk.inj (site.injective heq)).1 ▸ hm')
      have := H ⟨site (m.val, f), by simp [coarseRegion, m.property]⟩ hnot
      simpa [← coarseConfigEquiv_apply] using this
    · obtain ⟨m, hm, f, hmf⟩ := (mem_coarseRegion site B' i.val).1 i.property
      have hnot : m ∉ B := fun hmB => hi ((mem_coarseRegion site B i.val).2 ⟨m, hmB, f, hmf⟩)
      have heq : i = ⟨site (m, f), by simp [coarseRegion, hm]⟩ := Subtype.ext hmf.symm
      subst heq
      rw [← coarseConfigEquiv_apply site B' ((coarseConfigEquiv site B').symm σ) ⟨m, hm⟩ f,
        ← coarseConfigEquiv_apply site B' ((coarseConfigEquiv site B').symm τ) ⟨m, hm⟩ f,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrFun (H ⟨m, hm⟩ hnot) f
  have harg (ρ : B' → (F → S)) :
      Finset.restrict₂ (π := fun _ => S) (coarseRegion_mono site h)
        ((coarseConfigEquiv site B').symm ρ) =
      (coarseConfigEquiv site B).symm (Finset.restrict₂ (π := fun _ => F → S) h ρ) := by
    apply (coarseConfigEquiv site B).injective
    funext m f
    rw [Equiv.apply_symm_apply, coarseConfigEquiv_apply]
    change (coarseConfigEquiv site B').symm ρ
        ⟨site (m.val, f), by simp [coarseRegion, h m.property]⟩ =
      ρ ⟨m.val, h m.property⟩ f
    rw [← coarseConfigEquiv_apply site B' ((coarseConfigEquiv site B').symm ρ)
      ⟨m.val, h m.property⟩ f, Equiv.apply_symm_apply]
  refine if_congr hagree ?_ rfl
  rw [harg σ, harg τ]

/-- Coarse-grain a `CommutingLocalFamily` along a block embedding `site : M × F ↪ L`. -/
def CommutingLocalFamily.coarseGrain {𝕜 : Type*} [RCLike 𝕜] [Fintype S] [DecidableEq S]
    {ι : Type*} [DecidableEq M] [DecidableEq L] [DecidableEq F] {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) :
    CommutingLocalFamily 𝕜 (S := F → S) coarseSupp hcoarse where
  term i := coarseGrainStarAlgEquiv site (coarseSupp i) (G.term i)
  posSemidef i := (G.posSemidef i).submatrix _
  commute i j := by
    rw [← coarseGrainStarAlgEquiv_inclusion site (hcoarse i),
      ← coarseGrainStarAlgEquiv_inclusion site (hcoarse j)]
    exact (G.commute i j).map (coarseGrainStarAlgEquiv site Λ)

theorem CommutingLocalFamily.coarseGrain_fullTerm {𝕜 : Type*} [RCLike 𝕜] [Fintype S] [DecidableEq S]
    {ι : Type*} [DecidableEq M] [DecidableEq L] [DecidableEq F] {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) (i : ι) :
    (G.coarseGrain site hcoarse).fullTerm i =
      coarseGrainStarAlgEquiv site Λ (G.fullTerm i) := by
  rw [fullTerm_def, fullTerm_def, coarseGrain, ← coarseGrainStarAlgEquiv_inclusion]

theorem CommutingLocalFamily.coarseGrain_hamiltonian {𝕜 : Type*} [RCLike 𝕜] [Fintype S]
    [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq M] [DecidableEq L] [DecidableEq F]
    {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) :
    (G.coarseGrain site hcoarse).hamiltonian =
      coarseGrainStarAlgEquiv site Λ G.hamiltonian := by
  simp only [hamiltonian_def, map_sum, coarseGrain_fullTerm]

theorem CommutingLocalFamily.coarseGrain_groundProj {𝕜 : Type*} [RCLike 𝕜] [Fintype S]
    [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq M] [DecidableEq L] [DecidableEq F]
    {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) :
    (G.coarseGrain site hcoarse).groundProj =
      coarseGrainStarAlgEquiv site Λ G.groundProj := by
  rw [groundProj_def, groundProj_def,
    Finset.map_noncommProd Finset.univ G.fullKernelProj
      (fun i _ j _ _ => G.fullKernelProj_commute i j) (coarseGrainStarAlgEquiv site Λ)]
  refine Finset.noncommProd_congr rfl (fun (i : ι) _ => ?_) _
  rw [fullKernelProj_eq_cfc, fullKernelProj_eq_cfc, coarseGrain_fullTerm,
    coarseGrainStarAlgEquiv, coe_reindexStarAlgEquiv, cfc_reindex]

theorem CommutingLocalFamily.spectrum_coarseGrain_hamiltonian {𝕜 : Type*} [RCLike 𝕜] [Fintype S]
    [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq M] [DecidableEq L] [DecidableEq F]
    {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) :
    spectrum ℝ (G.coarseGrain site hcoarse).hamiltonian = spectrum ℝ G.hamiltonian := by
  rw [coarseGrain_hamiltonian, coarseGrainStarAlgEquiv, coe_reindexStarAlgEquiv]
  simpa [coe_reindexAlgEquiv] using
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ 𝕜 (coarseConfigEquiv site Λ)) G.hamiltonian

theorem CommutingLocalFamily.coarseGrain_term {𝕜 : Type*} [RCLike 𝕜] [Fintype S] [DecidableEq S]
    {ι : Type*} [DecidableEq M] [DecidableEq L] [DecidableEq F] {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) (i : ι) :
    (G.coarseGrain site hcoarse).term i =
      coarseGrainStarAlgEquiv site (coarseSupp i) (G.term i) :=
  (rfl)

theorem CommutingLocalFamily.coarseGrain_gap {𝕜 : Type*} [RCLike 𝕜] [Fintype S] [DecidableEq S]
    {ι : Type*} [DecidableEq M] [DecidableEq L] [DecidableEq F] {Λ : Finset M} (site : M × F ↪ L)
    {coarseSupp : ι → Finset M} (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
    (G : CommutingLocalFamily 𝕜 (S := S) (fun i => coarseRegion site (coarseSupp i))
      (fun i => coarseRegion_mono site (hcoarse i))) {γ : ℝ}
    (hgap : ∀ i, (G.term i * G.term i - γ • G.term i).PosSemidef) (i : ι) :
    ((G.coarseGrain site hcoarse).term i * (G.coarseGrain site hcoarse).term i -
      γ • (G.coarseGrain site hcoarse).term i).PosSemidef := by
  rw [coarseGrain_term, ← map_mul, ← map_real_smul (coarseGrainStarAlgEquiv site (coarseSupp i))
      (continuous_id.matrix_reindex _ _), ← map_sub]
  exact (hgap i).submatrix _

end CoarseGraining

section Witnesses

/-- Single-site diagonal positive semidefinite matrix `c • diag(0, 1)` on `{i}`. -/
private def witnessTerm (i : Fin 2) (c : ℝ) :
    Matrix (({i} : Finset (Fin 2)) → Fin 2) (({i} : Finset (Fin 2)) → Fin 2) ℂ :=
  Matrix.diagonal fun σ => if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0 else (c : ℂ)

private theorem witnessTerm_posSemidef (i : Fin 2) {c : ℝ} (hc : 0 ≤ c) :
    (witnessTerm i c).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.2 fun σ => by
    by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0
    · simp [h]
    · simp [h, hc]

private theorem witnessTerm_gap (i : Fin 2) {c : ℝ} (hc : 1 ≤ c) :
    (witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c).PosSemidef := by
  have heq : witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c =
      Matrix.diagonal (fun σ : (({i} : Finset (Fin 2)) → Fin 2) =>
        if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then (0 : ℂ) else ((c * c - c : ℝ) : ℂ)) := by
    rw [witnessTerm, diagonal_mul_diagonal, one_smul]
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ
      by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0 <;> simp [h]
    · simp [hστ]
  rw [heq]
  refine Matrix.posSemidef_diagonal_iff.2 fun σ => ?_
  by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact RCLike.ofReal_nonneg.2 (show (0 : ℝ) ≤ c * c - c by nlinarith)

/-- Concrete two-site family with non-idempotent commuting positive terms (`2 P` and `3 Q`),
both satisfying `G_i² ≥ G_i` and sharing a nonzero common ground vector. -/
def nonIdempotentWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) where
  term i := witnessTerm i (if i = 0 then 2 else 3)
  posSemidef i := witnessTerm_posSemidef i (by split_ifs <;> norm_num)
  commute i j := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_inclusion_inclusion _ _ (Finset.disjoint_singleton.2 hij) _ _

/-- The first term of `nonIdempotentWitness` is not idempotent, demonstrating that the theory
does not collapse to projector Hamiltonians. -/
theorem nonIdempotentWitness_term_zero_mul_self_ne :
    nonIdempotentWitness.term 0 * nonIdempotentWitness.term 0 ≠ nonIdempotentWitness.term 0 := by
  intro h
  let σ : (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2) := fun _ => 1
  have := congrFun (congrFun h σ) σ
  simp [nonIdempotentWitness, witnessTerm, σ] at this

/-- `nonIdempotentWitness` is frustration-free and has spectral gap at least `1`. -/
theorem nonIdempotentWitness_groundProj_ne_zero_and_gap :
    nonIdempotentWitness.groundProj ≠ 0 ∧
      spectrum ℝ nonIdempotentWitness.hamiltonian ⊆ {0} ∪ Set.Ici 1 := by
  refine ⟨nonIdempotentWitness.groundProj_ne_zero_iff_exists_ne_zero_mulVec_eq_zero.2 ?_,
    nonIdempotentWitness.spectrum_hamiltonian_subset fun i =>
      witnessTerm_gap i (by split_ifs <;> norm_num)⟩
  let v : (↥(Finset.univ : Finset (Fin 2)) → Fin 2) → ℂ :=
    Pi.single (fun _ => 0) 1
  refine ⟨v, ?_, fun i => ?_⟩
  · intro hv
    have := congrFun hv (fun _ => 0)
    simp [v] at this
  · ext σ
    rw [CommutingLocalFamily.fullTerm_def, mulVec_single]
    simp only [Pi.smul_apply, Pi.zero_apply, col_apply, smul_eq_mul,
      op_smul_eq_smul, one_mul, inclusion_apply, nonIdempotentWitness, witnessTerm]
    by_cases h1 : ∀ j : ↥(Finset.univ : Finset (Fin 2)), (j : Fin 2) ∉ ({i} : Finset (Fin 2)) →
        σ j = 0
    · rw [ite_eq_left h1]
      by_cases h2 : Finset.restrict₂ (π := fun _ => Fin 2) (Finset.subset_univ {i}) σ =
          Finset.restrict₂ (π := fun _ => Fin 2) (Finset.subset_univ {i}) (fun _ => 0)
      · rw [h2]; simp
      · exact Matrix.diagonal_apply_ne _ h2
    · rw [ite_eq_right h1]

/-- Concrete two-site commuting projector family (`diag(0, 1)` on each site). -/
def projectorWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) where
  term i := witnessTerm i 1
  posSemidef i := witnessTerm_posSemidef i zero_le_one
  commute i j := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_inclusion_inclusion _ _ (Finset.disjoint_singleton.2 hij) _ _

/-- The terms of `projectorWitness` are star projections, so the Hamiltonian has spectrum
contained in `{0, 1, 2}`. -/
theorem projectorWitness_spectrum_subset_natCast :
    ∀ lam ∈ spectrum ℝ projectorWitness.hamiltonian, ∃ k : ℕ, k ≤ 2 ∧ lam = k := by
  refine projectorWitness.spectrum_hamiltonian_subset_natCast fun i => ?_
  refine Matrix.isStarProjection_diagonal_iff.2 fun σ => ?_
  by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0
  · simp [h, IsStarProjection.zero]
  · simp [h, IsStarProjection.one]

end Witnesses

end TauCeti.QuantumSpin
