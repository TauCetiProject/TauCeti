/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.CoarseGraining
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Eigenvalues.CommonKernel
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Idempotent.RightRange
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Range

/-!
# Commuting positive local Hamiltonians and zero-energy projectors

This file constructs the finite-volume Hamiltonian `H_B = ∑_{supp i ⊆ B} ι(G_i)` and the local
and global zero-energy (common-kernel) projectors `P_B = ∏_{supp i ⊆ B} ι(P_i)` and
`P = ∏_i ι(P_i)` of a pairwise commuting family of positive semidefinite local quantum-spin terms
`G_i` (`TauCeti.QuantumSpin.CommutingLocalFamily`), where `P_i = cfc ({0}.indicator 1) G_i` is the
kernel projector of `G_i` and `Q_i = 1 - P_i` is its complementary projector onto the orthogonal
complement of the kernel (equivalently, the direct sum of all nonzero-eigenvalue eigenspaces of
`G_i`). A model is frustration-free when the global common kernel is nonzero
(`P ≠ 0`), in which case `P_B` and `P` are the ground-space projectors of `H_B` and `H`.

Local terms are not assumed idempotent: a lower bound `G_i² ≥ γ G_i` on the terms inside `B`
suffices to give `H_B ≥ γ ∑ Q_i`, `H_B ≥ γ (1 - P_B)`, and `spec H_B ⊆ {0} ∪ [γ, ∞)` (and
similarly for the full Hamiltonian `H`). These bounds give a spectral gap above zero; when the
system is frustration-free (`0 ∈ spec H`) and `γ > 0`, they give a ground-state spectral gap of
at least `γ`. For any commuting family (without assuming the terms are projections), the sum of
complementary projectors `∑ Q_i` has spectrum consisting of natural numbers at most the number of
summands (`spectrum_sum_termsIn_fullPositiveEnergyProj_subset_natCast`,
`spectrum_sum_fullPositiveEnergyProj_subset_natCast`). When the terms themselves are idempotent
(hence star projections by positivity), `P_i = 1 - G_i`, `Q_i = G_i`, and the spectrum of `H_B`
(or `H`) consists of natural numbers bounded by the number of terms.

It also provides site coarse-graining (`CommutingLocalFamily.coarseGrain`) along any block
embedding `site : M × F ↪ L`, allowing fine supports contained in unions of blocks
(`supp i ⊆ coarseRegion site (coarseSupp i)`), and proves preservation of the global Hamiltonian,
the global zero-energy projector, and the global Hamiltonian spectrum, as well as preservation of
the per-term quadratic local-gap bound.

## Main definitions

* `TauCeti.QuantumSpin.CommutingLocalFamily`: a family of positive semidefinite local operators
  supported on subregions of a finite region `Λ` whose inclusions into `A_Λ` pairwise commute.
* `TauCeti.QuantumSpin.CommutingLocalFamily.regionHamiltonian` and `hamiltonian`: the local
  Hamiltonian of a subregion `B` and the full Hamiltonian on `Λ`.
* `TauCeti.QuantumSpin.CommutingLocalFamily.regionKernelProj`, `fullRegionKernelProj`, and
  `commonKernelProj`: the products of kernel projectors of terms supported in `B` or in all of `Λ`
  (which are ground-state projectors when the common kernel is nonzero).
* `TauCeti.QuantumSpin.CommutingLocalFamily.coarseGrain`: blocking elementary sites into
  super-sites along an injective map `M × F ↪ L`.

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Function Matrix
open scoped ComplexOrder MatrixOrder

namespace TauCeti.QuantumSpin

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

/-- Unfolding lemma for `fullTerm`. -/
theorem fullTerm_def (i : ι) : F.fullTerm i = inclusion (hsupp i) (F.term i) :=
  (rfl)

/-- The local kernel projector `P_i = cfc ({0}.indicator 1) G_i` onto the zero eigenspace of
`F.term i` on `supp i`. -/
def localKernelProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.term i)

/-- Unfolding lemma for `localKernelProj`. -/
theorem localKernelProj_def (i : ι) :
    F.localKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.term i) :=
  (rfl)

/-- The complementary local projector `Q_i = 1 - P_i` onto the orthogonal complement of the kernel
of `F.term i` on `supp i` (equivalently, the direct sum of all nonzero-eigenvalue eigenspaces). -/
def localPositiveEnergyProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  1 - F.localKernelProj i

/-- Unfolding lemma for `localPositiveEnergyProj`. -/
theorem localPositiveEnergyProj_def (i : ι) :
    F.localPositiveEnergyProj i = 1 - F.localKernelProj i :=
  (rfl)

/-- The kernel projector of the `i`-th term included into the full region `Λ`. -/
def fullKernelProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (hsupp i) (F.localKernelProj i)

/-- Unfolding lemma for `fullKernelProj`. -/
theorem fullKernelProj_def (i : ι) :
    F.fullKernelProj i = inclusion (hsupp i) (F.localKernelProj i) :=
  (rfl)

/-- The complementary projector `Q_i = 1 - P_i` of the `i`-th term included into the full region
`Λ` (the excited-state projector when `0` lies in the spectrum). -/
def fullPositiveEnergyProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (hsupp i) (F.localPositiveEnergyProj i)

/-- Unfolding lemma for `fullPositiveEnergyProj`. -/
theorem fullPositiveEnergyProj_def (i : ι) :
    F.fullPositiveEnergyProj i = inclusion (hsupp i) (F.localPositiveEnergyProj i) :=
  (rfl)

/-- Each included local term is positive semidefinite. -/
theorem posSemidef_fullTerm (i : ι) : (F.fullTerm i).PosSemidef :=
  posSemidef_inclusion (hsupp i) (F.posSemidef i)

/-- Any two included local terms commute. -/
theorem commute_fullTerm (i j : ι) : Commute (F.fullTerm i) (F.fullTerm j) :=
  F.commute i j

/-- Each local kernel projector is a star projection. -/
theorem isStarProjection_localKernelProj (i : ι) : IsStarProjection (F.localKernelProj i) :=
  TauCeti.isStarProjection_cfc_indicator (F.term i) _

/-- Each complementary local projector is a star projection. -/
theorem isStarProjection_localPositiveEnergyProj (i : ι) :
    IsStarProjection (F.localPositiveEnergyProj i) :=
  (F.isStarProjection_localKernelProj i).one_sub

/-- Each included kernel projector is a star projection. -/
theorem isStarProjection_fullKernelProj (i : ι) : IsStarProjection (F.fullKernelProj i) :=
  (F.isStarProjection_localKernelProj i).map (inclusion (hsupp i))

/-- Each included complementary projector is a star projection. -/
theorem isStarProjection_fullPositiveEnergyProj (i : ι) :
    IsStarProjection (F.fullPositiveEnergyProj i) :=
  (F.isStarProjection_localPositiveEnergyProj i).map (inclusion (hsupp i))

/-- A vector on `supp i` is fixed by the local kernel projector iff it lies in the kernel of
`F.term i`. -/
theorem localKernelProj_mulVec_eq_self_iff (i : ι) (v : (supp i → S) → 𝕜) :
    F.localKernelProj i *ᵥ v = v ↔ F.term i *ᵥ v = 0 := by
  rw [localKernelProj_def]
  exact (F.posSemidef i).1.mulVec_cfc_indicator_zero_eq_self_iff v

/-- The included kernel projector is the zero-eigenspace projector of the included term. -/
theorem fullKernelProj_eq_cfc (i : ι) :
    F.fullKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullTerm i) := by
  rw [fullKernelProj_def, localKernelProj_def, fullTerm_def, cfc_inclusion]

/-- The included complementary projector is `1 - P_i`. -/
@[simp]
theorem fullPositiveEnergyProj_eq_one_sub (i : ι) :
    F.fullPositiveEnergyProj i = 1 - F.fullKernelProj i := by
  rw [fullPositiveEnergyProj_def, localPositiveEnergyProj_def, map_sub, map_one, fullKernelProj_def]

/-- Annihilation identity `G_i P_i = 0` for an included term and its kernel projector. -/
@[simp]
theorem fullTerm_mul_fullKernelProj (i : ι) :
    F.fullTerm i * F.fullKernelProj i = 0 := by
  rw [fullKernelProj_eq_cfc, (F.posSemidef_fullTerm i).1.mul_cfc_indicator_zero]

/-- Annihilation identity `P_i G_i = 0` for an included term and its kernel projector. -/
@[simp]
theorem fullKernelProj_mul_fullTerm (i : ι) :
    F.fullKernelProj i * F.fullTerm i = 0 := by
  rw [fullKernelProj_eq_cfc, (F.posSemidef_fullTerm i).1.cfc_indicator_zero_mul]

/-- Any two included kernel projectors commute. -/
theorem commute_fullKernelProj (i j : ι) :
    Commute (F.fullKernelProj i) (F.fullKernelProj j) := by
  rw [fullKernelProj_eq_cfc, fullKernelProj_eq_cfc]
  exact (F.commute_fullTerm i j).cfc_real_cfc_real _ _

/-- Any two included complementary projectors `Q_i = 1 - P_i` commute. -/
theorem commute_fullPositiveEnergyProj (i j : ι) :
    Commute (F.fullPositiveEnergyProj i) (F.fullPositiveEnergyProj j) := by
  rw [fullPositiveEnergyProj_eq_one_sub, fullPositiveEnergyProj_eq_one_sub]
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (F.commute_fullKernelProj i j))

/-- Every included kernel projector commutes with every included local term. -/
theorem commute_fullKernelProj_fullTerm (i j : ι) :
    Commute (F.fullKernelProj i) (F.fullTerm j) := by
  rw [fullKernelProj_eq_cfc]
  exact (F.commute_fullTerm i j).cfc_real _

/-- A vector on `Λ` is fixed by the included kernel projector iff it lies in the kernel of the
included term. -/
theorem fullKernelProj_mulVec_eq_self_iff (i : ι) (v : (Λ → S) → 𝕜) :
    F.fullKernelProj i *ᵥ v = v ↔ F.fullTerm i *ᵥ v = 0 := by
  rw [fullKernelProj_eq_cfc]
  exact (F.posSemidef_fullTerm i).1.mulVec_cfc_indicator_zero_eq_self_iff v

/-- Simultaneous orthonormal eigenbasis with real eigenvalues for all included terms. -/
theorem exists_orthonormalBasis_fullTerm_apply_eq_smul :
    ∃ (e : OrthonormalBasis (Λ → S) 𝕜 (EuclideanSpace 𝕜 (Λ → S)))
      (lam : ι → (Λ → S) → ℝ),
      ∀ i j, toEuclideanLin (F.fullTerm i) (e j) = (lam i j : 𝕜) • e j :=
  IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
    (fun i => (F.posSemidef_fullTerm i).1)
    (fun i j _ => F.commute_fullTerm i j)

section ProjectorSpecialization

/-- For an idempotent local term (hence a star projection by positivity), its kernel projector is
`1 - G_i`. -/
theorem localKernelProj_eq_one_sub_of_isIdempotentElem {i : ι}
    (hidem : IsIdempotentElem (F.term i)) :
    F.localKernelProj i = 1 - F.term i :=
  IsStarProjection.cfc_indicator_zero_eq_one_sub ⟨hidem, (F.posSemidef i).1.isSelfAdjoint⟩

/-- For an idempotent local term (hence a star projection by positivity), its complementary
projector is `G_i`. -/
theorem localPositiveEnergyProj_eq_term_of_isIdempotentElem {i : ι}
    (hidem : IsIdempotentElem (F.term i)) :
    F.localPositiveEnergyProj i = F.term i := by
  rw [localPositiveEnergyProj_def, F.localKernelProj_eq_one_sub_of_isIdempotentElem hidem,
    sub_sub_cancel]

end ProjectorSpecialization

section FiniteFamily

/-- The indices of terms whose support lies inside a region `B`. -/
def termsIn [Fintype ι] (supp : ι → Finset L) (B : Finset L) : Finset ι :=
  Finset.univ.filter fun i => supp i ⊆ B

/-- An index belongs to `termsIn supp B` iff its support is contained in `B`. -/
@[simp]
theorem mem_termsIn [Fintype ι] {supp : ι → Finset L} {B : Finset L} {i : ι} :
    i ∈ termsIn supp B ↔ supp i ⊆ B := by
  simp [termsIn]

/-- `termsIn` is monotone in the region. -/
theorem termsIn_mono [Fintype ι] {supp : ι → Finset L} {B B' : Finset L} (h : B ⊆ B') :
    termsIn supp B ⊆ termsIn supp B' := fun _ hi =>
  mem_termsIn.2 ((mem_termsIn.1 hi).trans h)

/-- Every term lies in `termsIn supp Λ`. -/
theorem termsIn_eq_univ [Fintype ι] {supp : ι → Finset L} (hsupp : ∀ i, supp i ⊆ Λ) :
    termsIn supp Λ = Finset.univ :=
  Finset.filter_eq_self.2 fun i _ => hsupp i

variable [Fintype ι]

/-- The local Hamiltonian `H_B = ∑_{supp i ⊆ B} ι(G_i)` inside a region `B`. -/
def regionHamiltonian (B : Finset L) : Matrix (B → S) (B → S) 𝕜 :=
  ∑ i ∈ (termsIn supp B).attach, inclusion (mem_termsIn.1 i.property) (F.term i.val)

/-- Unfolding lemma for `regionHamiltonian`. -/
theorem regionHamiltonian_def (B : Finset L) :
    F.regionHamiltonian B =
      ∑ i ∈ (termsIn supp B).attach, inclusion (mem_termsIn.1 i.property) (F.term i.val) :=
  (rfl)

/-- The sum in `Λ` over terms supported in `B`. When `B ⊆ Λ`, this equals the inclusion of
`F.regionHamiltonian B` (`inclusion_regionHamiltonian`). -/
def fullRegionHamiltonian (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i ∈ termsIn supp B, F.fullTerm i

/-- Unfolding lemma for `fullRegionHamiltonian`. -/
theorem fullRegionHamiltonian_def (B : Finset L) :
    F.fullRegionHamiltonian B = ∑ i ∈ termsIn supp B, F.fullTerm i :=
  (rfl)

/-- The global Hamiltonian `H = ∑_i ι(G_i)` on `Λ`. -/
def hamiltonian : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i : ι, F.fullTerm i

/-- Unfolding lemma for `hamiltonian`. -/
theorem hamiltonian_def : F.hamiltonian = ∑ i : ι, F.fullTerm i :=
  (rfl)

/-- Including the intrinsic region Hamiltonian `H_B` into `Λ` yields `fullRegionHamiltonian B`. -/
@[simp]
theorem inclusion_regionHamiltonian {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (F.regionHamiltonian B) = F.fullRegionHamiltonian B := by
  rw [regionHamiltonian_def, map_sum, fullRegionHamiltonian_def,
    ← Finset.sum_attach (termsIn supp B) F.fullTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inclusion_inclusion, fullTerm_def]

/-- The full-region Hamiltonian on `Λ` equals the global Hamiltonian `H`. -/
@[simp]
theorem fullRegionHamiltonian_self : F.fullRegionHamiltonian Λ = F.hamiltonian := by
  rw [fullRegionHamiltonian_def, termsIn_eq_univ hsupp, hamiltonian_def]

/-- The intrinsic region Hamiltonian on `Λ` equals the global Hamiltonian `H`. -/
@[simp]
theorem regionHamiltonian_self : F.regionHamiltonian Λ = F.hamiltonian := by
  simpa only [inclusion_self, StarAlgHom.coe_id, id_eq, fullRegionHamiltonian_self] using
    F.inclusion_regionHamiltonian (Finset.Subset.refl Λ)

/-- The intrinsic region Hamiltonian `H_B` is positive semidefinite. -/
theorem posSemidef_regionHamiltonian (B : Finset L) : (F.regionHamiltonian B).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_inclusion (mem_termsIn.1 i.property) (F.posSemidef i.val)

/-- The sum in `Λ` over terms supported in `B` is positive semidefinite. -/
theorem posSemidef_fullRegionHamiltonian (B : Finset L) :
    (F.fullRegionHamiltonian B).PosSemidef :=
  posSemidef_sum _ fun i _ => F.posSemidef_fullTerm i

/-- The global Hamiltonian `H` on `Λ` is positive semidefinite. -/
theorem posSemidef_hamiltonian : F.hamiltonian.PosSemidef :=
  posSemidef_sum _ fun i _ => F.posSemidef_fullTerm i

/-- Local terms supported inside an arbitrary region `B` pairwise commute after inclusion into
`B`. -/
theorem pairwise_commute_inclusion_term (B : Finset L) :
    ((termsIn supp B).attach : Set _).Pairwise
      (Commute on fun i : {i // i ∈ termsIn supp B} =>
        inclusion (mem_termsIn.1 i.property) (F.term i.val)) :=
  fun i _ j _ _ => commute_of_commute_inclusion (Finset.subset_union_left (s₂ := Λ)) (by
    rw [inclusion_inclusion, inclusion_inclusion]
    have hcomm := (F.commute_fullTerm i.val j.val).map
      (inclusion (Finset.subset_union_right (s₁ := B) (s₂ := Λ)))
    simpa only [fullTerm_def, inclusion_inclusion] using hcomm)

/-- Local kernel projectors of terms supported inside an arbitrary region `B` pairwise commute
after inclusion into `B`. -/
theorem pairwise_commute_inclusion_localKernelProj (B : Finset L) :
    ((termsIn supp B).attach : Set _).Pairwise
      (Commute on fun i : {i // i ∈ termsIn supp B} =>
        inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val)) := by
  simpa only [localKernelProj_def, ← cfc_inclusion] using
    (F.pairwise_commute_inclusion_term B).commute_cfc_real
      (fun _ => Set.indicator {0} (1 : ℝ → ℝ))

/-- The local zero-energy (common-kernel) projector `P_B = ∏_{supp i ⊆ B} ι(P_i)` defined
intrinsically inside `B`. It is a local ground-space projector when the common kernel is
nonzero. -/
def regionKernelProj (B : Finset L) : Matrix (B → S) (B → S) 𝕜 :=
  (termsIn supp B).attach.noncommProd
    (fun i => inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val))
    (F.pairwise_commute_inclusion_localKernelProj B)

/-- Unfolding lemma for `regionKernelProj`. -/
theorem regionKernelProj_def (B : Finset L) :
    F.regionKernelProj B =
      (termsIn supp B).attach.noncommProd
        (fun i => inclusion (mem_termsIn.1 i.property) (F.localKernelProj i.val))
        (F.pairwise_commute_inclusion_localKernelProj B) :=
  (rfl)

/-- The product in `Λ` of the kernel projectors of terms supported in `B`. When `B ⊆ Λ`, this
equals the inclusion of `F.regionKernelProj B` (`inclusion_regionKernelProj`). It is a local
ground-space projector when the common kernel is nonzero. -/
def fullRegionKernelProj (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  (termsIn supp B).noncommProd F.fullKernelProj (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- Unfolding lemma for `fullRegionKernelProj`. -/
theorem fullRegionKernelProj_def (B : Finset L) :
    F.fullRegionKernelProj B =
      (termsIn supp B).noncommProd F.fullKernelProj
        (fun i _ j _ _ => F.commute_fullKernelProj i j) :=
  (rfl)

/-- The global zero-energy (common-kernel) projector `P = ∏_i ι(P_i)` on `Λ`. When the system is
frustration-free (`P ≠ 0`), `P` is the ground-space projector of `H`. -/
def commonKernelProj : Matrix (Λ → S) (Λ → S) 𝕜 :=
  Finset.univ.noncommProd F.fullKernelProj (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- Unfolding lemma for `commonKernelProj`. -/
theorem commonKernelProj_def :
    F.commonKernelProj =
      Finset.univ.noncommProd F.fullKernelProj (fun i _ j _ _ => F.commute_fullKernelProj i j) :=
  (rfl)

/-- The product in `Λ` of kernel projectors of terms supported in `B` is the zero-eigenspace
projector of `fullRegionHamiltonian B`. -/
theorem fullRegionKernelProj_eq_cfc (B : Finset L) :
    F.fullRegionKernelProj B =
      cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullRegionHamiltonian B) := by
  have hC : ((termsIn supp B : Set ι)).Pairwise (Commute on F.fullTerm) :=
    fun i _ j _ _ => F.commute_fullTerm i j
  rw [fullRegionHamiltonian_def,
    cfc_indicator_zero_sum_eq_noncommProd (termsIn supp B)
      (fun i _ => F.posSemidef_fullTerm i) (hC.commute_cfc_real _),
    fullRegionKernelProj_def]
  exact Finset.noncommProd_congr rfl (fun i _ => F.fullKernelProj_eq_cfc i) _

/-- The intrinsic region common-kernel projector on `B` is the zero-eigenspace projector of
`H_B`. -/
theorem regionKernelProj_eq_cfc (B : Finset L) :
    F.regionKernelProj B =
      cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.regionHamiltonian B) := by
  rw [regionHamiltonian_def,
    cfc_indicator_zero_sum_eq_noncommProd (termsIn supp B).attach
      (fun i _ => posSemidef_inclusion _ (F.posSemidef i.val))
      ((F.pairwise_commute_inclusion_term B).commute_cfc_real _),
    regionKernelProj_def]
  refine Finset.noncommProd_congr rfl (fun (i : {i // i ∈ termsIn supp B}) _ => ?_) _
  rw [localKernelProj_def, cfc_inclusion]

/-- Including the intrinsic region common-kernel projector `P_B` into `Λ` yields
`fullRegionKernelProj B`. -/
@[simp]
theorem inclusion_regionKernelProj {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (F.regionKernelProj B) = F.fullRegionKernelProj B := by
  rw [F.regionKernelProj_eq_cfc B, F.fullRegionKernelProj_eq_cfc, ← cfc_inclusion,
    F.inclusion_regionHamiltonian hB]

/-- The full-region common-kernel projector on `Λ` equals `commonKernelProj`. -/
@[simp]
theorem fullRegionKernelProj_self : F.fullRegionKernelProj Λ = F.commonKernelProj := by
  rw [fullRegionKernelProj_def, commonKernelProj_def]
  exact Finset.noncommProd_congr (termsIn_eq_univ hsupp) (fun _ _ => rfl) _

/-- The intrinsic region common-kernel projector on `Λ` equals `commonKernelProj`. -/
@[simp]
theorem regionKernelProj_self : F.regionKernelProj Λ = F.commonKernelProj := by
  simpa only [inclusion_self, StarAlgHom.coe_id, id_eq, fullRegionKernelProj_self] using
    F.inclusion_regionKernelProj (Finset.Subset.refl Λ)

/-- The intrinsic region common-kernel projector `P_B` is a star projection. -/
theorem isStarProjection_regionKernelProj (B : Finset L) :
    IsStarProjection (F.regionKernelProj B) :=
  Finset.isStarProjection_noncommProd _ _
    (fun i _ => (F.isStarProjection_localKernelProj i.val).map (inclusion _)) _

/-- The product in `Λ` of kernel projectors of terms supported in `B` is a star projection. -/
theorem isStarProjection_fullRegionKernelProj (B : Finset L) :
    IsStarProjection (F.fullRegionKernelProj B) :=
  Finset.isStarProjection_noncommProd _ _ (fun i _ => F.isStarProjection_fullKernelProj i) _

/-- The global common-kernel projector `P` is a star projection. -/
theorem isStarProjection_commonKernelProj : IsStarProjection F.commonKernelProj :=
  Finset.isStarProjection_noncommProd _ _ (fun i _ => F.isStarProjection_fullKernelProj i) _

/-- Any observable supported in a region `C ⊆ Λ` disjoint from `B` commutes with `P_B`. -/
theorem commute_fullRegionKernelProj_inclusion_of_disjoint {B C : Finset L}
    (hC : C ⊆ Λ) (hd : Disjoint B C) (O : Matrix (C → S) (C → S) 𝕜) :
    Commute (F.fullRegionKernelProj B) (inclusion hC O) := by
  rw [fullRegionKernelProj_def]
  refine (Finset.noncommProd_commute _ _ _ (inclusion hC O) fun i hi => ?_).symm
  rw [fullKernelProj_def]
  exact (commute_inclusion_inclusion (hsupp i) hC
    (Finset.disjoint_of_subset_left (mem_termsIn.1 hi) hd) (F.localKernelProj i) O).symm

/-- The global common-kernel projector `P` is the zero-eigenspace projector of `H`. -/
theorem commonKernelProj_eq_cfc :
    F.commonKernelProj = cfc (Set.indicator {0} (1 : ℝ → ℝ)) F.hamiltonian := by
  rw [← F.fullRegionKernelProj_self, ← F.fullRegionHamiltonian_self,
    F.fullRegionKernelProj_eq_cfc]

/-- A vector on `B` is fixed by the intrinsic projector `P_B` iff it lies in the common kernel of
all terms supported inside `B`. -/
theorem regionKernelProj_mulVec_eq_self_iff (B : Finset L) (v : (B → S) → 𝕜) :
    F.regionKernelProj B *ᵥ v = v ↔
      ∀ i (hi : supp i ⊆ B), inclusion hi (F.term i) *ᵥ v = 0 := by
  rw [F.regionKernelProj_eq_cfc B, (F.posSemidef_regionHamiltonian B).1
    |>.mulVec_cfc_indicator_zero_eq_self_iff v, regionHamiltonian_def,
    sum_mulVec_eq_zero_iff_of_posSemidef _ fun i _ =>
      posSemidef_inclusion (mem_termsIn.1 i.property) (F.posSemidef i.val)]
  exact ⟨fun h i hi => h ⟨i, mem_termsIn.2 hi⟩ (Finset.mem_attach _ _),
    fun h i _ => h i.val (mem_termsIn.1 i.property)⟩

/-- The range of the intrinsic projector `P_B` is the common kernel of all terms supported inside
`B`. -/
theorem exists_regionKernelProj_mulVec_eq_iff (B : Finset L) (v : (B → S) → 𝕜) :
    (∃ w, F.regionKernelProj B *ᵥ w = v) ↔
      ∀ i (hi : supp i ⊆ B), inclusion hi (F.term i) *ᵥ v = 0 :=
  (LinearMap.mem_range (f := (F.regionKernelProj B).mulVecBilin 𝕜 𝕜)).symm.trans <|
    (F.isStarProjection_regionKernelProj B).isIdempotentElem.mem_range_mulVecBilin_iff.trans
      (F.regionKernelProj_mulVec_eq_self_iff B v)

/-- A vector on `Λ` is fixed by `P_B` iff it lies in the common kernel of all terms inside `B`. -/
theorem fullRegionKernelProj_mulVec_eq_self_iff (B : Finset L) (v : (Λ → S) → 𝕜) :
    F.fullRegionKernelProj B *ᵥ v = v ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0 := by
  have hC : ((termsIn supp B : Set ι)).Pairwise (Commute on F.fullKernelProj) :=
    fun i _ j _ _ => F.commute_fullKernelProj i j
  have hmul : F.fullRegionKernelProj B *ᵥ v = v ↔
      ∀ i ∈ termsIn supp B, F.fullKernelProj i *ᵥ v = v :=
    noncommProd_mulVec_eq_self_iff (termsIn supp B) F.fullKernelProj
      (fun i _ => (F.isStarProjection_fullKernelProj i).isIdempotentElem) hC v
  rw [hmul]
  simp only [mem_termsIn, F.fullKernelProj_mulVec_eq_self_iff]

/-- The range of `P_B` is the common kernel of all terms inside `B`. -/
theorem exists_fullRegionKernelProj_mulVec_eq_iff (B : Finset L) (v : (Λ → S) → 𝕜) :
    (∃ w, F.fullRegionKernelProj B *ᵥ w = v) ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0 :=
  (LinearMap.mem_range (f := (F.fullRegionKernelProj B).mulVecBilin 𝕜 𝕜)).symm.trans <|
    (F.isStarProjection_fullRegionKernelProj B).isIdempotentElem.mem_range_mulVecBilin_iff.trans
      (F.fullRegionKernelProj_mulVec_eq_self_iff B v)

/-- Uniqueness of `P_B` as the Hermitian idempotent onto the common kernel of terms inside `B`. -/
theorem eq_fullRegionKernelProj_of_isHermitian_of_mul_self (B : Finset L)
    {Q : Matrix (Λ → S) (Λ → S) 𝕜} (hH : Q.IsHermitian) (hidem : Q * Q = Q)
    (hrange : ∀ v, (∃ w, Q *ᵥ w = v) ↔ ∀ i, supp i ⊆ B → F.fullTerm i *ᵥ v = 0) :
    Q = F.fullRegionKernelProj B :=
  IsStarProjection.eq_of_range_mulVecLin_eq ⟨hidem, hH.isSelfAdjoint⟩
    (F.isStarProjection_fullRegionKernelProj B) <|
    SetLike.ext fun v => by
      simp only [LinearMap.mem_range, mulVecLin_apply, hrange,
        F.exists_fullRegionKernelProj_mulVec_eq_iff]

/-- A vector on `Λ` is fixed by `P` iff it lies in the common kernel of all terms. -/
theorem commonKernelProj_mulVec_eq_self_iff (v : (Λ → S) → 𝕜) :
    F.commonKernelProj *ᵥ v = v ↔ ∀ i, F.fullTerm i *ᵥ v = 0 := by
  rw [← F.fullRegionKernelProj_self, F.fullRegionKernelProj_mulVec_eq_self_iff]
  exact forall_congr' fun i => by simp [hsupp i]

/-- The range of `P` is the common kernel of all terms. -/
theorem exists_commonKernelProj_mulVec_eq_iff (v : (Λ → S) → 𝕜) :
    (∃ w, F.commonKernelProj *ᵥ w = v) ↔ ∀ i, F.fullTerm i *ᵥ v = 0 :=
  (LinearMap.mem_range (f := F.commonKernelProj.mulVecBilin 𝕜 𝕜)).symm.trans <|
    F.isStarProjection_commonKernelProj.isIdempotentElem.mem_range_mulVecBilin_iff.trans
      (F.commonKernelProj_mulVec_eq_self_iff v)

/-- Enlarging the region shrinks the common kernel, so `P_{B'} P_B = P_{B'}` for `B ⊆ B'`. -/
theorem fullRegionKernelProj_mul_of_subset {B B' : Finset L} (h : B ⊆ B') :
    F.fullRegionKernelProj B' * F.fullRegionKernelProj B = F.fullRegionKernelProj B' :=
  Finset.noncommProd_mul_noncommProd_of_subset (termsIn_mono h) F.fullKernelProj
    (fun i _ => (F.isStarProjection_fullKernelProj i).isIdempotentElem)
    (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- Enlarging the region decreases the common-kernel projector in the Loewner order:
`P_{B'} ≤ P_B` for `B ⊆ B'`. -/
theorem fullRegionKernelProj_le_of_subset {B B' : Finset L} (h : B ⊆ B') :
    F.fullRegionKernelProj B' ≤ F.fullRegionKernelProj B :=
  Finset.noncommProd_le_noncommProd_of_subset (termsIn_mono h) F.fullKernelProj
    (fun i _ => F.isStarProjection_fullKernelProj i)
    (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- The global common-kernel projector absorbs every local projector: `P P_B = P`. -/
@[simp]
theorem commonKernelProj_mul_fullRegionKernelProj (B : Finset L) :
    F.commonKernelProj * F.fullRegionKernelProj B = F.commonKernelProj :=
  Finset.noncommProd_mul_noncommProd_of_subset (Finset.subset_univ (termsIn supp B))
    F.fullKernelProj (fun i _ => (F.isStarProjection_fullKernelProj i).isIdempotentElem)
    (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- The global common-kernel projector lies below every local projector in the Loewner order:
`P ≤ P_B`. -/
theorem commonKernelProj_le_fullRegionKernelProj (B : Finset L) :
    F.commonKernelProj ≤ F.fullRegionKernelProj B :=
  Finset.noncommProd_le_noncommProd_of_subset (Finset.subset_univ (termsIn supp B))
    F.fullKernelProj (fun i _ => F.isStarProjection_fullKernelProj i)
    (fun i _ j _ _ => F.commute_fullKernelProj i j)

/-- Any two region common-kernel projectors `P_B` and `P_{B'}` commute. -/
theorem commute_fullRegionKernelProj (B B' : Finset L) :
    Commute (F.fullRegionKernelProj B) (F.fullRegionKernelProj B') :=
  (Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (Finset.noncommProd_commute _ _ _ _ fun j _ =>
      F.commute_fullKernelProj i j).symm).symm

/-- Every region common-kernel projector `P_B` commutes with every included local term. -/
theorem commute_fullRegionKernelProj_fullTerm (B : Finset L) (i : ι) :
    Commute (F.fullRegionKernelProj B) (F.fullTerm i) :=
  (Finset.noncommProd_commute _ _ _ _ fun j _ =>
    (F.commute_fullKernelProj_fullTerm j i).symm).symm

/-- Every region common-kernel projector `P_B` commutes with the global Hamiltonian `H`. -/
theorem commute_fullRegionKernelProj_hamiltonian (B : Finset L) :
    Commute (F.fullRegionKernelProj B) F.hamiltonian :=
  Commute.sum_right _ _ _ fun i _ => F.commute_fullRegionKernelProj_fullTerm B i

/-- The global common-kernel projector `P` commutes with every region projector `P_B`. -/
theorem commute_commonKernelProj_fullRegionKernelProj (B : Finset L) :
    Commute F.commonKernelProj (F.fullRegionKernelProj B) := by
  rw [← F.fullRegionKernelProj_self]
  exact F.commute_fullRegionKernelProj Λ B

/-- Annihilation identity `H_B P_B = 0` for `fullRegionHamiltonian B` and
`fullRegionKernelProj B`. -/
@[simp]
theorem fullRegionHamiltonian_mul_fullRegionKernelProj (B : Finset L) :
    F.fullRegionHamiltonian B * F.fullRegionKernelProj B = 0 := by
  rw [F.fullRegionKernelProj_eq_cfc B,
    (F.posSemidef_fullRegionHamiltonian B).1.mul_cfc_indicator_zero]

/-- Annihilation identity `H P = 0` for the global Hamiltonian and its common-kernel projector. -/
@[simp]
theorem hamiltonian_mul_commonKernelProj : F.hamiltonian * F.commonKernelProj = 0 := by
  rw [← F.fullRegionHamiltonian_self, ← F.fullRegionKernelProj_self]
  exact F.fullRegionHamiltonian_mul_fullRegionKernelProj Λ

/-- Frustration-freeness: `P ≠ 0` iff `0` lies in the real spectrum of `H`. -/
theorem commonKernelProj_ne_zero_iff_zero_mem_spectrum :
    F.commonKernelProj ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ F.hamiltonian := by
  rw [F.commonKernelProj_eq_cfc]
  exact F.posSemidef_hamiltonian.1.cfc_indicator_zero_ne_zero_iff_zero_mem_spectrum

/-- Frustration-freeness: `P ≠ 0` iff the global common kernel contains a nonzero vector. -/
theorem commonKernelProj_ne_zero_iff_exists_ne_zero_mulVec_eq_zero :
    F.commonKernelProj ≠ 0 ↔ ∃ v : (Λ → S) → 𝕜, v ≠ 0 ∧ ∀ i, F.fullTerm i *ᵥ v = 0 := by
  rw [F.commonKernelProj_ne_zero_iff_zero_mem_spectrum, ← spectrum.algebraMap_mem_iff 𝕜, map_zero,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  simp only [zero_smul, hamiltonian_def,
    sum_mulVec_eq_zero_iff_of_posSemidef Finset.univ (fun i _ => F.posSemidef_fullTerm i),
    Finset.mem_univ, forall_true_left]

section GapBounds

variable {γ : ℝ}

omit [Fintype ι] in
/-- The inclusion of a local term into `Λ` preserves the quadratic gap condition
`G_i² ≥ γ G_i`. -/
theorem fullTerm_gap {i : ι} (hgap : (F.term i * F.term i - γ • F.term i).PosSemidef) :
    (F.fullTerm i * F.fullTerm i - γ • F.fullTerm i).PosSemidef :=
  hgap.map_mul_self_sub_smul (inclusion (hsupp i))

/-- Operator lower bound `γ • ∑_{supp i ⊆ B} Q_i ≤ H_B` assuming `G_i² ≥ γ G_i` for terms in
`B`. -/
theorem smul_sum_fullPositiveEnergyProj_le_fullRegionHamiltonian (B : Finset L)
    (hgap : ∀ i ∈ termsIn supp B, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    γ • ∑ i ∈ termsIn supp B, F.fullPositiveEnergyProj i ≤ F.fullRegionHamiltonian B := by
  have heq : ∑ i ∈ termsIn supp B, F.fullPositiveEnergyProj i =
      ∑ i ∈ termsIn supp B, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (F.fullTerm i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [F.fullPositiveEnergyProj_eq_one_sub, F.fullKernelProj_eq_cfc]
  rw [heq, fullRegionHamiltonian_def]
  exact smul_sum_one_sub_cfc_indicator_zero_le_sum _
    (fun i _ => F.posSemidef_fullTerm i) (fun i hi => F.fullTerm_gap (hgap i hi))

/-- Operator lower bound `γ • (1 - P_B) ≤ H_B` assuming `G_i² ≥ γ G_i` for terms in `B`. -/
theorem smul_one_sub_fullRegionKernelProj_le_fullRegionHamiltonian (B : Finset L)
    (hgap : ∀ i ∈ termsIn supp B, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    γ • (1 - F.fullRegionKernelProj B) ≤ F.fullRegionHamiltonian B := by
  have hC : ((termsIn supp B : Set ι)).Pairwise (Commute on F.fullTerm) :=
    fun i _ j _ _ => F.commute_fullTerm i j
  rw [F.fullRegionKernelProj_eq_cfc B,
    ← (F.posSemidef_fullRegionHamiltonian B).posSemidef_mul_self_sub_smul_iff_smul_one_sub_le γ,
    fullRegionHamiltonian_def]
  exact posSemidef_sum_mul_self_sub_smul (termsIn supp B)
    (fun i _ => F.posSemidef_fullTerm i)
    (hC.commute_cfc_real _)
    (fun i hi => F.fullTerm_gap (hgap i hi))

/-- Spectral gap above zero for `H_B`: `spec H_B ⊆ {0} ∪ [γ, ∞)` assuming `G_i² ≥ γ G_i` for terms
in `B`. When `0 ∈ spec H_B` and `γ > 0`, this is a ground-state gap bound. -/
theorem spectrum_fullRegionHamiltonian_subset (B : Finset L)
    (hgap : ∀ i ∈ termsIn supp B, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    spectrum ℝ (F.fullRegionHamiltonian B) ⊆ {0} ∪ Set.Ici γ :=
  have hC : ((termsIn supp B : Set ι)).Pairwise (Commute on F.fullTerm) :=
    fun i _ j _ _ => F.commute_fullTerm i j
  spectrum_sum_subset_zero_union_Ici _
    (fun i _ => F.posSemidef_fullTerm i)
    (hC.commute_cfc_real _)
    (fun i hi => F.fullTerm_gap (hgap i hi))

/-- Spectral gap above zero for the intrinsic region Hamiltonian `H_B`:
`spec H_B ⊆ {0} ∪ [γ, ∞)` assuming `G_i² ≥ γ G_i` for terms in `B`. When `0 ∈ spec H_B` and
`γ > 0`, this is a ground-state gap bound. -/
theorem spectrum_regionHamiltonian_subset (B : Finset L)
    (hgap : ∀ i ∈ termsIn supp B, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    spectrum ℝ (F.regionHamiltonian B) ⊆ {0} ∪ Set.Ici γ :=
  spectrum_sum_subset_zero_union_Ici (termsIn supp B).attach
    (fun i _ => posSemidef_inclusion _ (F.posSemidef i.val))
    ((F.pairwise_commute_inclusion_term B).commute_cfc_real _)
    (fun i _ => (hgap i.val i.property).map_mul_self_sub_smul (inclusion _))

/-- Operator lower bound `γ • ∑_i Q_i ≤ H` assuming `G_i² ≥ γ G_i` for all terms. -/
theorem smul_sum_fullPositiveEnergyProj_le_hamiltonian
    (hgap : ∀ i, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    γ • ∑ i : ι, F.fullPositiveEnergyProj i ≤ F.hamiltonian := by
  rw [← F.fullRegionHamiltonian_self, ← termsIn_eq_univ hsupp]
  exact F.smul_sum_fullPositiveEnergyProj_le_fullRegionHamiltonian Λ fun i _ => hgap i

/-- Operator lower bound `γ • (1 - P) ≤ H` assuming `G_i² ≥ γ G_i` for all terms. -/
theorem smul_one_sub_commonKernelProj_le_hamiltonian
    (hgap : ∀ i, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    γ • (1 - F.commonKernelProj) ≤ F.hamiltonian := by
  rw [← F.fullRegionHamiltonian_self, ← F.fullRegionKernelProj_self]
  exact F.smul_one_sub_fullRegionKernelProj_le_fullRegionHamiltonian Λ fun i _ => hgap i

/-- Spectral gap above zero for the global Hamiltonian `H`: `spec H ⊆ {0} ∪ [γ, ∞)` assuming
`G_i² ≥ γ G_i` for all terms. When frustration-free (`P ≠ 0`) and `γ > 0`, this is a
ground-state spectral gap of at least `γ`. -/
theorem spectrum_hamiltonian_subset
    (hgap : ∀ i, (F.term i * F.term i - γ • F.term i).PosSemidef) :
    spectrum ℝ F.hamiltonian ⊆ {0} ∪ Set.Ici γ := by
  rw [← F.fullRegionHamiltonian_self]
  exact F.spectrum_fullRegionHamiltonian_subset Λ fun i _ => hgap i

end GapBounds

section ProjectorSpectrum

/-- For any commuting positive family (not assumed idempotent), the spectrum of the regional sum
of complementary projectors `∑_{supp i ⊆ B} Q_i` consists of natural numbers at most the number of
terms inside `B`. -/
theorem spectrum_sum_termsIn_fullPositiveEnergyProj_subset_natCast (B : Finset L) :
    ∀ lam ∈ spectrum ℝ (∑ i ∈ termsIn supp B, F.fullPositiveEnergyProj i),
      ∃ k : ℕ, k ≤ (termsIn supp B).card ∧ lam = k :=
  Finset.spectrum_sum_subset_natCast_of_isIdempotentElem (termsIn supp B)
    (fun i _ => (F.isStarProjection_fullPositiveEnergyProj i).isIdempotentElem)
    (fun i _ j _ _ => F.commute_fullPositiveEnergyProj i j)

/-- For any commuting positive family (not assumed idempotent), the spectrum of the global sum of
complementary projectors `∑_i Q_i` consists of natural numbers at most the total number of terms. -/
theorem spectrum_sum_fullPositiveEnergyProj_subset_natCast :
    ∀ lam ∈ spectrum ℝ (∑ i : ι, F.fullPositiveEnergyProj i),
      ∃ k : ℕ, k ≤ Fintype.card ι ∧ lam = k := by
  simpa only [termsIn_eq_univ hsupp, Finset.card_univ] using
    F.spectrum_sum_termsIn_fullPositiveEnergyProj_subset_natCast Λ

/-- When the terms supported inside `B` are idempotent (hence star projections by positivity), the
spectrum of `H_B` consists of natural numbers at most the number of terms inside `B`. -/
theorem spectrum_fullRegionHamiltonian_subset_natCast (B : Finset L)
    (hidem : ∀ i ∈ termsIn supp B, IsIdempotentElem (F.term i)) :
    ∀ lam ∈ spectrum ℝ (F.fullRegionHamiltonian B),
      ∃ k : ℕ, k ≤ (termsIn supp B).card ∧ lam = k :=
  Finset.spectrum_sum_subset_natCast_of_isIdempotentElem (termsIn supp B)
    (fun i hi => (hidem i hi).map (inclusion (hsupp i)))
    (fun i _ j _ _ => F.commute_fullTerm i j)

/-- When all local terms are idempotent (hence star projections by positivity), the spectrum of
`H` consists of natural numbers at most the total number of terms. -/
theorem spectrum_hamiltonian_subset_natCast (hidem : ∀ i, IsIdempotentElem (F.term i)) :
    ∀ lam ∈ spectrum ℝ F.hamiltonian, ∃ k : ℕ, k ≤ Fintype.card ι ∧ lam = k := by
  rw [← F.fullRegionHamiltonian_self]
  simpa only [termsIn_eq_univ hsupp, Finset.card_univ] using
    F.spectrum_fullRegionHamiltonian_subset_natCast Λ (fun i _ => hidem i)

end ProjectorSpectrum

end FiniteFamily

end CommutingLocalFamily

end CommutingLocalFamily

section CoarseGraining

variable {M F L S 𝕜 ι : Type*} [Fintype F] [DecidableEq M] [DecidableEq L] [DecidableEq F]
  [Fintype S] [DecidableEq S] [RCLike 𝕜] {Λ : Finset M} (site : M × F ↪ L)
  {supp : ι → Finset L} {coarseSupp : ι → Finset M}
  (hsub : ∀ i, supp i ⊆ coarseRegion site (coarseSupp i))
  (hcoarse : ∀ i, coarseSupp i ⊆ Λ)
  (G : CommutingLocalFamily 𝕜 (S := S) supp
    (fun i => (hsub i).trans (coarseRegion_mono site (hcoarse i))))

/-- Coarse-grain a `CommutingLocalFamily` along a block embedding `site : M × F ↪ L`. Each fine
support `supp i` need only be contained in the block union `coarseRegion site (coarseSupp i)`; the
term is included into that block union before reindexing to the super-site local algebra. -/
def CommutingLocalFamily.coarseGrain :
    CommutingLocalFamily 𝕜 (S := F → S) coarseSupp hcoarse where
  term i := coarseGrainStarAlgEquiv 𝕜 𝕜 site (coarseSupp i) (inclusion (hsub i) (G.term i))
  posSemidef i :=
    nonneg_iff_posSemidef.mp
      (map_nonneg (coarseGrainStarAlgEquiv 𝕜 𝕜 site (coarseSupp i))
        (posSemidef_inclusion (hsub i) (G.posSemidef i)).nonneg)
  commute i j := by
    rw [← coarseGrainStarAlgEquiv_inclusion 𝕜 site (hcoarse i),
      ← coarseGrainStarAlgEquiv_inclusion 𝕜 site (hcoarse j),
      inclusion_inclusion, inclusion_inclusion]
    exact (G.commute i j).map (coarseGrainStarAlgEquiv 𝕜 𝕜 site Λ)

/-- Defining formula for the `i`-th coarse-grained local term. -/
theorem CommutingLocalFamily.coarseGrain_term (i : ι) :
    (G.coarseGrain site hsub hcoarse).term i =
      coarseGrainStarAlgEquiv 𝕜 𝕜 site (coarseSupp i) (inclusion (hsub i) (G.term i)) :=
  (rfl)

/-- Each included coarse-grained term is the image of the included fine term under
`coarseGrainStarAlgEquiv`. -/
theorem CommutingLocalFamily.coarseGrain_fullTerm (i : ι) :
    (G.coarseGrain site hsub hcoarse).fullTerm i =
      coarseGrainStarAlgEquiv 𝕜 𝕜 site Λ (G.fullTerm i) := by
  rw [fullTerm_def, fullTerm_def, coarseGrain_term,
    ← coarseGrainStarAlgEquiv_inclusion 𝕜 site (hcoarse i), inclusion_inclusion]

/-- Coarse-graining preserves the global Hamiltonian via `coarseGrainStarAlgEquiv`. -/
theorem CommutingLocalFamily.coarseGrain_hamiltonian [Fintype ι] :
    (G.coarseGrain site hsub hcoarse).hamiltonian =
      coarseGrainStarAlgEquiv 𝕜 𝕜 site Λ G.hamiltonian := by
  simp only [hamiltonian_def, map_sum, coarseGrain_fullTerm]

/-- Coarse-graining preserves the global common-kernel projector via `coarseGrainStarAlgEquiv`. -/
theorem CommutingLocalFamily.coarseGrain_commonKernelProj [Fintype ι] :
    (G.coarseGrain site hsub hcoarse).commonKernelProj =
      coarseGrainStarAlgEquiv 𝕜 𝕜 site Λ G.commonKernelProj := by
  rw [commonKernelProj_eq_cfc, commonKernelProj_eq_cfc, coarseGrain_hamiltonian,
    coarseGrainStarAlgEquiv_def, coe_reindexStarAlgEquiv, cfc_reindex]

/-- Coarse-graining preserves the real spectrum of the global Hamiltonian. -/
theorem CommutingLocalFamily.spectrum_coarseGrain_hamiltonian [Fintype ι] :
    spectrum ℝ (G.coarseGrain site hsub hcoarse).hamiltonian = spectrum ℝ G.hamiltonian := by
  rw [coarseGrain_hamiltonian, coarseGrainStarAlgEquiv_def, coe_reindexStarAlgEquiv]
  simpa [coe_reindexAlgEquiv] using
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ 𝕜 (coarseConfigEquiv site Λ)) G.hamiltonian

/-- Coarse-graining preserves the quadratic local-gap condition `G_i² ≥ γ G_i` for each individual
term `i`. -/
theorem CommutingLocalFamily.coarseGrain_gap {γ : ℝ} {i : ι}
    (hgap : (G.term i * G.term i - γ • G.term i).PosSemidef) :
    ((G.coarseGrain site hsub hcoarse).term i * (G.coarseGrain site hsub hcoarse).term i -
      γ • (G.coarseGrain site hsub hcoarse).term i).PosSemidef := by
  rw [coarseGrain_term]
  exact (hgap.map_mul_self_sub_smul (inclusion (hsub i))).map_mul_self_sub_smul
    (coarseGrainStarAlgEquiv (S := S) 𝕜 𝕜 site (coarseSupp i))

end CoarseGraining

section Witnesses

/-- Single-site coordinate projector `diag(0, 1)` on `{i}`. -/
private def witnessProj (i : Fin 2) :
    Matrix (({i} : Finset (Fin 2)) → Fin 2) (({i} : Finset (Fin 2)) → Fin 2) ℂ :=
  Matrix.diagonal
    (({σ : (({i} : Finset (Fin 2)) → Fin 2) | σ ⟨i, Finset.mem_singleton_self i⟩ ≠ 0} :
      Set _).indicator 1)

private theorem isStarProjection_witnessProj (i : Fin 2) :
    IsStarProjection (witnessProj i) :=
  Matrix.isStarProjection_diagonal_indicator_one _

/-- Single-site diagonal matrix `c • diag(0, 1)` on `{i}`; positive semidefinite for `0 ≤ c`. -/
private def witnessTerm (i : Fin 2) (c : ℝ) :
    Matrix (({i} : Finset (Fin 2)) → Fin 2) (({i} : Finset (Fin 2)) → Fin 2) ℂ :=
  c • witnessProj i

private theorem witnessTerm_posSemidef (i : Fin 2) {c : ℝ} (hc : 0 ≤ c) :
    (witnessTerm i c).PosSemidef :=
  nonneg_iff_posSemidef.mp (smul_nonneg hc (isStarProjection_witnessProj i).nonneg)

private theorem witnessTerm_gap (i : Fin 2) {c : ℝ} (hc : 1 ≤ c) :
    (witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c).PosSemidef := by
  have heq : witnessTerm i c * witnessTerm i c - (1 : ℝ) • witnessTerm i c =
      witnessTerm i (c * c - c) := by
    simp only [witnessTerm, one_smul, smul_mul_smul_comm,
      (isStarProjection_witnessProj i).isIdempotentElem.eq, sub_smul]
  rw [heq]
  exact witnessTerm_posSemidef i (by nlinarith)

/-- Two-site family of commuting single-site diagonal matrices `c i • diag(0, 1)`. -/
private def twoSiteDiagonalFamily (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) where
  term i := witnessTerm i (c i)
  posSemidef i := witnessTerm_posSemidef i (hc i)
  commute i j := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_inclusion_inclusion _ _ (Finset.disjoint_singleton.2 hij) _ _

/-- Concrete two-site family with non-idempotent commuting positive terms (`2 P` and `3 Q`),
both satisfying `G_i² ≥ G_i` and sharing a nonzero common zero-energy vector. -/
def nonIdempotentWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) :=
  twoSiteDiagonalFamily (fun i => if i = 0 then 2 else 3) (fun _ => by split_ifs <;> norm_num)

/-- Explicit diagonal formula for the `i`-th term of `nonIdempotentWitness`. -/
theorem nonIdempotentWitness_term (i : Fin 2) :
    nonIdempotentWitness.term i =
      Matrix.diagonal fun σ =>
        if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0
        else ((if i = 0 then 2 else 3 : ℝ) : ℂ) := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    by_cases hi : i = 0
    · subst hi
      by_cases h : σ ⟨0, Finset.mem_singleton_self 0⟩ = 0 <;>
        simp [nonIdempotentWitness, twoSiteDiagonalFamily, witnessTerm, witnessProj, h,
          Complex.real_smul]
    · by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0 <;>
        simp [nonIdempotentWitness, twoSiteDiagonalFamily, witnessTerm, witnessProj, h, hi,
          Complex.real_smul]
  · by_cases hi : i = 0 <;>
      simp [nonIdempotentWitness, twoSiteDiagonalFamily, witnessTerm, witnessProj, hστ, hi]

/-- Each term of `nonIdempotentWitness` satisfies the quadratic gap bound `G_i² ≥ G_i`. -/
theorem nonIdempotentWitness_term_gap (i : Fin 2) :
    (nonIdempotentWitness.term i * nonIdempotentWitness.term i -
      (1 : ℝ) • nonIdempotentWitness.term i).PosSemidef :=
  witnessTerm_gap i (by dsimp only; split_ifs <;> norm_num)

/-- The first term of `nonIdempotentWitness` is not idempotent, demonstrating that the theory
does not collapse to projector Hamiltonians. -/
theorem nonIdempotentWitness_term_zero_mul_self_ne :
    nonIdempotentWitness.term 0 * nonIdempotentWitness.term 0 ≠ nonIdempotentWitness.term 0 := by
  intro h
  let σ : (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2) := fun _ => 1
  have := congrFun (congrFun h σ) σ
  simp [nonIdempotentWitness_term, σ] at this

/-- `nonIdempotentWitness` is frustration-free and has spectral gap above zero at least `1`. -/
theorem nonIdempotentWitness_commonKernelProj_ne_zero_and_gap :
    nonIdempotentWitness.commonKernelProj ≠ 0 ∧
      spectrum ℝ nonIdempotentWitness.hamiltonian ⊆ {0} ∪ Set.Ici 1 := by
  refine ⟨nonIdempotentWitness.commonKernelProj_ne_zero_iff_exists_ne_zero_mulVec_eq_zero.2 ?_,
    nonIdempotentWitness.spectrum_hamiltonian_subset nonIdempotentWitness_term_gap⟩
  let σ₀ : ↥(Finset.univ : Finset (Fin 2)) → Fin 2 := fun _ => 0
  let v : (↥(Finset.univ : Finset (Fin 2)) → Fin 2) → ℂ := Pi.single σ₀ 1
  refine ⟨v, fun hv => by simpa [v] using congrFun hv σ₀, fun i => ?_⟩
  refine (nonIdempotentWitness.posSemidef_fullTerm i).dotProduct_mulVec_zero_iff.1 ?_
  simp [v, Pi.star_single, single_dotProduct,
    CommutingLocalFamily.fullTerm_def, inclusion_apply, nonIdempotentWitness_term, σ₀]

/-- Concrete two-site commuting projector family (`diag(0, 1)` on each site). -/
def projectorWitness :
    CommutingLocalFamily ℂ (S := Fin 2) (Λ := (Finset.univ : Finset (Fin 2)))
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ => Finset.subset_univ _) :=
  twoSiteDiagonalFamily (fun _ => 1) (fun _ => zero_le_one)

/-- Explicit diagonal formula for the `i`-th term of `projectorWitness`. -/
theorem projectorWitness_term (i : Fin 2) :
    projectorWitness.term i =
      Matrix.diagonal fun σ => if σ ⟨i, Finset.mem_singleton_self i⟩ = 0 then 0 else (1 : ℂ) := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    by_cases h : σ ⟨i, Finset.mem_singleton_self i⟩ = 0 <;>
      simp [projectorWitness, twoSiteDiagonalFamily, witnessTerm, witnessProj, h]
  · simp [projectorWitness, twoSiteDiagonalFamily, witnessTerm, witnessProj, hστ]

/-- Every term of `projectorWitness` is a star projection. -/
theorem isStarProjection_projectorWitness_term (i : Fin 2) :
    IsStarProjection (projectorWitness.term i) := by
  simpa only [projectorWitness, twoSiteDiagonalFamily, witnessTerm, one_smul] using
    isStarProjection_witnessProj i

/-- The terms of `projectorWitness` are star projections, so the Hamiltonian has spectrum
contained in `{0, 1, 2}`. -/
theorem projectorWitness_spectrum_subset_natCast :
    ∀ lam ∈ spectrum ℝ projectorWitness.hamiltonian, ∃ k : ℕ, k ≤ 2 ∧ lam = k := by
  simpa only [Fintype.card_fin] using
    projectorWitness.spectrum_hamiltonian_subset_natCast fun i =>
      (isStarProjection_projectorWitness_term i).isIdempotentElem

end Witnesses

end TauCeti.QuantumSpin
