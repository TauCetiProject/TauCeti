/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Partition functions and Boltzmann measures of lozenge tilings

Let `w : TriEdge → ℝ` be an edge weight. A tiling `M` of a region `R` has the weight
`∏_{e ∈ M} w(e)`, and the partition function `Z_R(w)` of `R` is the sum of the weights of its
tilings. A finite region has finitely many tilings, each a finite set of edges, so these are finite
sums and products; they are written with `finsum` and `finprod` so that `partitionFunction` is
defined for every region. The Boltzmann measure of a finite region is the measure on configurations
`TriEdge → Bool` giving each tiling, read as its indicator configuration, the mass
`ENNReal.ofReal (∏_{e ∈ M} w(e) / Z_R(w))`. When `w` is nonnegative and `Z_R(w)` is positive, this
mass is `∏_{e ∈ M} w(e) / Z_R(w)` and the Boltzmann measure is a probability measure. With unit
weights it is the uniform measure on the tilings of `R`. It is an instance of the finite Boltzmann
measure `TauCeti.finiteBoltzmannMeasure` of a finite set of configurations, with masses
proportional to a weight on configurations, which also underlies the Boltzmann measures of torus
tilings.

The Kasteleyn matrix of `TauCeti.Combinatorics.Tiling.Lozenge.Kasteleyn` computes `Z_R(w)`.

## Main definitions

* `TauCeti.partitionFunction`: the partition function `Z_R(w) = Σ_{M tiling of R} ∏_{e ∈ M} w(e)`.
* `TauCeti.finiteBoltzmannMeasure`: the measure on `TriEdge → Bool` with masses proportional to a
  weight on a finite set of configurations.
* `TauCeti.boltzmannMeasure`: the Boltzmann measure of a finite region on `TriEdge → Bool`.

## Main statements

* `TauCeti.finite_setOf_isTiling`: a finite region has finitely many tilings.
* `TauCeti.partitionFunction_pos`: for a positive weight, a finite tileable region has positive
  partition function.
* `TauCeti.partitionFunction_vadd`, `TauCeti.partitionFunction_rot`: translations and the rotation
  `ρ` preserve the partition function, with translated or rotated weights.
* `TauCeti.finsum_mem_setOf_eq_sum_setOf_eq_true`: a sum over finitely many edge sets as a sum over
  their configurations.
* `TauCeti.isProbabilityMeasure_finiteBoltzmannMeasure`: for a weight nonnegative on the set, with
  positive sum, the finite Boltzmann measure is a probability measure.
* `TauCeti.boltzmannMeasure_singleton`, `TauCeti.boltzmannMeasure_setOf_not_isTiling`: the
  Boltzmann measure gives a tiling the mass `ENNReal.ofReal (∏_{e ∈ M} w(e) / Z_R(w))` and is
  carried by tilings.
* `TauCeti.isProbabilityMeasure_boltzmannMeasure`: for a nonnegative weight with positive partition
  function, it is a probability measure.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Lecture 3.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Sections 3.1 and 3.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Pointwise

namespace TauCeti

/-! ### The partition function -/

/-- The partition function `Z_R(w)` of a region `R` for an edge weight `w`: the sum, over the
tilings `M` of `R`, of the weights `∏_{e ∈ M} w(e)`. For a finite region these are finite sums of
finite products (`TauCeti.finite_setOf_isTiling`, `TauCeti.IsTiling.finite`). -/
def partitionFunction (R : Set TriFace) (w : TriEdge → ℝ) : ℝ :=
  ∑ᶠ M ∈ {M | IsTiling R M}, ∏ᶠ e ∈ M, w e

theorem partitionFunction_def (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction R w = ∑ᶠ M ∈ {M | IsTiling R M}, ∏ᶠ e ∈ M, w e :=
  (rfl)

/-- A finite region has finitely many tilings: they are sets of edges of the region. -/
theorem finite_setOf_isTiling (R : Finset TriFace) : {M | IsTiling (R : Set TriFace) M}.Finite :=
  (finite_regionEdges R).finite_subsets.subset fun _ hM => hM.isFreeTiling.subset_regionEdges

/-- The empty region has exactly one tiling, the empty one, of weight `1`. -/
@[simp] theorem partitionFunction_empty (w : TriEdge → ℝ) : partitionFunction ∅ w = 1 := by
  have h : {M : Set TriEdge | IsTiling ∅ M} = {∅} := by
    ext M
    simp
  rw [partitionFunction_def, h, finsum_mem_singleton, finprod_mem_empty]

/-- A region without tilings has partition function `0`. -/
theorem partitionFunction_eq_zero (R : Set TriFace) (w : TriEdge → ℝ)
    (h : ∀ M, ¬IsTiling R M) : partitionFunction R w = 0 := by
  rw [partitionFunction_def, finsum_mem_eq_zero_of_forall_eq_zero]
  exact fun M hM => (h M hM).elim

theorem partitionFunction_nonneg (R : Set TriFace) {w : TriEdge → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ partitionFunction R w :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => finprod_nonneg fun _ => finprod_nonneg fun _ =>
    hw _

/-- For a positive weight, a finite tileable region has positive partition function. -/
theorem partitionFunction_pos (R : Finset TriFace) {w : TriEdge → ℝ} (hw : ∀ e, 0 < w e)
    {M : Set TriEdge} (hM : IsTiling (R : Set TriFace) M) : 0 < partitionFunction R w := by
  rw [partitionFunction_def, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isTiling R)]
  refine Finset.sum_pos (fun M' _ => ?_) ⟨M, (finite_setOf_isTiling R).mem_toFinset.2 hM⟩
  exact finprod_mem_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun _ _ => hw _

/-! ### Symmetries -/

/-- Transport of the partition function along a permutation `ψ` of the edges mapping the tilings
of `R` exactly onto those of `R'`. -/
private theorem partitionFunction_image (ψ : Equiv.Perm TriEdge) {R R' : Set TriFace}
    (h : ∀ M, IsTiling R' (ψ '' M) ↔ IsTiling R M) (w : TriEdge → ℝ) :
    partitionFunction R' w = partitionFunction R (fun e => w (ψ e)) := by
  refine (finsum_mem_eq_of_bijOn (fun M => ψ '' M) ⟨fun M hM => (h M).2 hM,
    (Set.image_injective.2 ψ.injective).injOn, fun M' hM' => ⟨ψ.symm '' M', ?_, ?_⟩⟩
    fun M _ => (finprod_mem_image ψ.injective.injOn).symm).symm
  · rw [Set.mem_ofPred_eq, ← h, ψ.image_symm_image]
    exact hM'
  · exact ψ.image_symm_image M'

/-- Translating a region and the weight together preserves the partition function. -/
theorem partitionFunction_vadd (u : ℤ × ℤ) (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction (u +ᵥ R) w = partitionFunction R (fun e => w (u +ᵥ e)) :=
  partitionFunction_image (AddAction.toPerm u) (fun _ => isTiling_vadd_iff u) w

/-- Rotating a region by `ρ` and the weight together preserves the partition function. -/
theorem partitionFunction_rot (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction (TriFace.rot '' R) w = partitionFunction R (fun e => w (TriEdge.rot e)) :=
  partitionFunction_image TriEdge.rot (fun _ => isTiling_rot_iff) w

/-! ### Finite Boltzmann measures -/

/-- If finitely many edge sets satisfy `P`, then finitely many configurations `ω : TriEdge → Bool`
have an edge set `{e | ω e = true}` satisfying `P`. -/
theorem finite_setOf_setOf_eq_true {P : Set TriEdge → Prop} (h : {M | P M}.Finite) :
    {ω : TriEdge → Bool | P {e | ω e = true}}.Finite :=
  h.preimage setOf_eq_true_injective.injOn

/-- A sum over the finitely many edge sets satisfying `P`, as a sum over the configurations whose
edge sets satisfy `P`. -/
theorem finsum_mem_setOf_eq_sum_setOf_eq_true {β : Type*} [AddCommMonoid β]
    {P : Set TriEdge → Prop} (h : {M | P M}.Finite) (g : Set TriEdge → β) :
    ∑ᶠ M ∈ {M | P M}, g M =
      ∑ ω ∈ (finite_setOf_setOf_eq_true h).toFinset, g {e | ω e = true} := by
  classical
  rw [← finsum_mem_eq_finite_toFinset_sum]
  refine (finsum_mem_eq_of_bijOn (fun ω : TriEdge → Bool => {e | ω e = true})
    ⟨fun ω hω => hω, setOf_eq_true_injective.injOn,
      fun M hM => ⟨fun e => decide (e ∈ M), ?_, setOf_decide_mem_eq M⟩⟩ fun _ _ => rfl).symm
  rw [Set.mem_ofPred_eq, setOf_decide_mem_eq]
  exact hM

/-- The finite Boltzmann measure of a finite set `S` of configurations for a weight
`f : (TriEdge → Bool) → ℝ`: the measure giving each `ω ∈ S` the mass
`ENNReal.ofReal (f ω / Σ_{ω' ∈ S} f ω')`, which truncates a negative ratio to `0`. When `f` is
nonnegative on `S` with positive sum, it is a probability measure
(`TauCeti.isProbabilityMeasure_finiteBoltzmannMeasure`). -/
def finiteBoltzmannMeasure {S : Set (TriEdge → Bool)} (hS : S.Finite)
    (f : (TriEdge → Bool) → ℝ) : Measure (TriEdge → Bool) :=
  ∑ ω ∈ hS.toFinset, ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') • Measure.dirac ω

theorem finiteBoltzmannMeasure_def {S : Set (TriEdge → Bool)} (hS : S.Finite)
    (f : (TriEdge → Bool) → ℝ) :
    finiteBoltzmannMeasure hS f =
      ∑ ω ∈ hS.toFinset, ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') • Measure.dirac ω :=
  (rfl)

/-- The mass of a set `A` under the finite Boltzmann measure is the sum of the masses of the
configurations of `S` in `A`. -/
theorem finiteBoltzmannMeasure_apply {S : Set (TriEdge → Bool)} (hS : S.Finite)
    (f : (TriEdge → Bool) → ℝ) (A : Set (TriEdge → Bool)) :
    finiteBoltzmannMeasure hS f A = ∑ ω ∈ hS.toFinset,
      A.indicator (fun ω => ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω')) ω := by
  rw [finiteBoltzmannMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- The finite Boltzmann measure gives `ω ∈ S` the mass `ENNReal.ofReal (f ω / Σ_{ω' ∈ S} f ω')`. -/
theorem finiteBoltzmannMeasure_singleton {S : Set (TriEdge → Bool)} (hS : S.Finite)
    (f : (TriEdge → Bool) → ℝ) {ω : TriEdge → Bool} (hω : ω ∈ S) :
    finiteBoltzmannMeasure hS f {ω} = ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') := by
  rw [finiteBoltzmannMeasure_apply, Finset.sum_eq_single_of_mem ω (hS.mem_toFinset.2 hω)
    fun ω' _ hne => Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne) _]
  exact Set.indicator_of_mem rfl _

/-- The finite Boltzmann measure of `S` is carried by `S`. -/
theorem finiteBoltzmannMeasure_compl {S : Set (TriEdge → Bool)} (hS : S.Finite)
    (f : (TriEdge → Bool) → ℝ) : finiteBoltzmannMeasure hS f Sᶜ = 0 := by
  rw [finiteBoltzmannMeasure_apply]
  exact Finset.sum_eq_zero fun ω hω =>
    Set.indicator_of_notMem (not_not_intro (hS.mem_toFinset.1 hω)) _

/-- For a weight nonnegative on `S` with positive sum over `S`, the finite Boltzmann measure is a
probability measure. -/
theorem isProbabilityMeasure_finiteBoltzmannMeasure {S : Set (TriEdge → Bool)} (hS : S.Finite)
    {f : (TriEdge → Bool) → ℝ} (hf : ∀ ω ∈ S, 0 ≤ f ω) (hZ : 0 < ∑ ω ∈ hS.toFinset, f ω) :
    IsProbabilityMeasure (finiteBoltzmannMeasure hS f) := by
  refine ⟨?_⟩
  simp only [finiteBoltzmannMeasure_apply, Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω hω => div_nonneg (hf ω (hS.mem_toFinset.1 hω)) hZ.le,
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-! ### The Boltzmann measure -/

/-- The configurations `ω : TriEdge → Bool` whose edge sets `{e | ω e = true}` tile a finite
region form a finite set. -/
theorem finite_setOf_isTiling_setOf_eq_true (R : Finset TriFace) :
    {ω : TriEdge → Bool | IsTiling (R : Set TriFace) {e | ω e = true}}.Finite :=
  finite_setOf_setOf_eq_true (finite_setOf_isTiling R)

/-- The partition function of a finite region, as a sum over the configurations of its
tilings. -/
private theorem partitionFunction_eq_sum_setOf_eq_true (R : Finset TriFace) (w : TriEdge → ℝ) :
    partitionFunction R w = ∑ ω ∈ (finite_setOf_isTiling_setOf_eq_true R).toFinset,
      ∏ᶠ e ∈ {e | ω e = true}, w e :=
  finsum_mem_setOf_eq_sum_setOf_eq_true (finite_setOf_isTiling R) _

/-- The Boltzmann measure of a finite region `R` for an edge weight `w`: the measure on
configurations giving the indicator configuration of each tiling `M` of `R` the mass
`ENNReal.ofReal (∏_{e ∈ M} w(e) / Z_R(w))`, which truncates a negative ratio to `0`. When `w` is
nonnegative and `Z_R(w) > 0`, this mass is `∏_{e ∈ M} w(e) / Z_R(w)` and the measure is a
probability measure (`TauCeti.isProbabilityMeasure_boltzmannMeasure`); for `w ≡ 1` it is the uniform
measure on the tilings of `R`. -/
def boltzmannMeasure (R : Finset TriFace) (w : TriEdge → ℝ) : Measure (TriEdge → Bool) :=
  finiteBoltzmannMeasure (finite_setOf_isTiling_setOf_eq_true R) fun ω =>
    ∏ᶠ e ∈ {e | ω e = true}, w e

theorem boltzmannMeasure_def (R : Finset TriFace) (w : TriEdge → ℝ) :
    boltzmannMeasure R w = finiteBoltzmannMeasure (finite_setOf_isTiling_setOf_eq_true R)
      fun ω => ∏ᶠ e ∈ {e | ω e = true}, w e :=
  (rfl)

/-- The mass of a set `A` of configurations under the Boltzmann measure is the sum, over the
tilings `M` in `A`, of `ENNReal.ofReal (∏_{e ∈ M} w(e) / Z_R(w))`. -/
theorem boltzmannMeasure_apply (R : Finset TriFace) (w : TriEdge → ℝ) (A : Set (TriEdge → Bool)) :
    boltzmannMeasure R w A = ∑ ω ∈ (finite_setOf_isTiling_setOf_eq_true R).toFinset,
      A.indicator (fun ω =>
        ENNReal.ofReal ((∏ᶠ e ∈ {e | ω e = true}, w e) / partitionFunction R w)) ω := by
  rw [boltzmannMeasure_def, finiteBoltzmannMeasure_apply, partitionFunction_eq_sum_setOf_eq_true]

/-- The Boltzmann measure gives a tiling `M` of `R`, read as the configuration `ω` with
`{e | ω e = true} = M`, the mass `ENNReal.ofReal (∏_{e ∈ M} w(e) / Z_R(w))`. -/
theorem boltzmannMeasure_singleton (R : Finset TriFace) (w : TriEdge → ℝ) {ω : TriEdge → Bool}
    (hω : IsTiling (R : Set TriFace) {e | ω e = true}) :
    boltzmannMeasure R w {ω} =
      ENNReal.ofReal ((∏ᶠ e ∈ {e | ω e = true}, w e) / partitionFunction R w) := by
  rw [boltzmannMeasure_def, finiteBoltzmannMeasure_singleton _ _ hω,
    partitionFunction_eq_sum_setOf_eq_true]

/-- The Boltzmann measure is carried by the tilings of `R`. -/
theorem boltzmannMeasure_setOf_not_isTiling (R : Finset TriFace) (w : TriEdge → ℝ) :
    boltzmannMeasure R w {ω | ¬IsTiling (R : Set TriFace) {e | ω e = true}} = 0 :=
  finiteBoltzmannMeasure_compl _ _

/-- For a nonnegative weight with positive partition function, the Boltzmann measure is a
probability measure. -/
theorem isProbabilityMeasure_boltzmannMeasure (R : Finset TriFace) {w : TriEdge → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hZ : 0 < partitionFunction R w) :
    IsProbabilityMeasure (boltzmannMeasure R w) := by
  rw [partitionFunction_eq_sum_setOf_eq_true] at hZ
  exact isProbabilityMeasure_finiteBoltzmannMeasure _
    (fun _ _ => finprod_nonneg fun _ => finprod_nonneg fun _ => hw _) hZ

end TauCeti
