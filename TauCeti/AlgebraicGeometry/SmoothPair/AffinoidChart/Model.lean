/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SmoothPair.AffinoidChart.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.PuncturedDisc
import TauCeti.RingTheory.Huber.Restricted.Coordinate
import TauCeti.RingTheory.Huber.Restricted.Gauss.Polydisc

/-!
# The coordinate boundary on a closed polydisc

The first `r` coordinate hyperplanes give an affinoid normal crossings chart on the
closed unit polydisc. Their product defines a reduced effective Cartier divisor.
Every affinoid chart has boundary ideal extended from this model.

The comparison with restricted series identifies the complement on classical points
by evaluation of the individual coordinates. For the origin divisor on the disc the
complement is the punctured disc, so even this model complement need not be quasi-compact.
-/

public section

namespace TauCeti.SmoothPair

open Huber ValuationSpectrum

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (n r : ℕ) (hr : r ≤ n)

/-- The ideal of the first `r` coordinate hyperplanes of the closed unit polydisc. -/
noncomputable def modelBoundaryIdeal : Ideal (restrictedMvPowerSeriesCompletion n K) :=
  Ideal.span {∏ i : Fin r, Pair.polydiscVar n K (Fin.castLE hr i)}

/-- The model boundary is defined by the coordinate product, including the empty product. -/
theorem modelBoundaryIdeal_def :
    modelBoundaryIdeal K n r hr =
      Ideal.span {∏ i : Fin r, Pair.polydiscVar n K (Fin.castLE hr i)} := (rfl)

/-- The coordinate chart on the polydisc with its coordinate hyperplane boundary. -/
-- The dimensions must compute for users to supply series in n variables and indices in Fin r.
@[expose] noncomputable def modelAffinoidChart :
    AffinoidChart K (Pair.powerBounded (restrictedMvPowerSeriesCompletion n K))
      (modelBoundaryIdeal K n r hr) where
  n := n
  r := r
  le := hr
  coord := Pair.Hom.id _
  scalars := by simp
  finiteType := (Pair.Hom.isTopologicallyFiniteType_id _).isTopologicallyFiniteType_toRingHom
  etale := Pair.Hom.isFormallyEtale_id _
  ideal_eq := by simp [modelBoundaryIdeal_def]

/-- The model has the given polydisc dimension. -/
@[simp] theorem modelAffinoidChart_n : (modelAffinoidChart K n r hr).n = n := (rfl)

/-- The model has the given number of boundary coordinates. -/
@[simp] theorem modelAffinoidChart_r : (modelAffinoidChart K n r hr).r = r := (rfl)

/-- The coordinate map of the model is the identity of the Huber pair. -/
@[simp] theorem modelAffinoidChart_coord :
    (modelAffinoidChart K n r hr).coord =
      Pair.Hom.id (Pair.powerBounded (restrictedMvPowerSeriesCompletion n K)) := (rfl)

/-- Boundary coordinates of the model are the indicated Tate variables. -/
@[simp] theorem modelAffinoidChart_boundaryCoord (i : Fin (modelAffinoidChart K n r hr).r) :
    (modelAffinoidChart K n r hr).boundaryCoord i = Pair.polydiscVar n K (Fin.castLE hr i) := by
  rw [AffinoidChart.boundaryCoord_def, modelAffinoidChart_coord, Pair.Hom.toRingHom_id]
  exact RingHom.id_apply _

/-- The local equation of the model is the coordinate product. -/
@[simp] theorem modelAffinoidChart_generator :
    (modelAffinoidChart K n r hr).generator =
      ∏ i : Fin r, Pair.polydiscVar n K (Fin.castLE hr i) := by
  rw [AffinoidChart.generator_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ modelAffinoidChart_boundaryCoord K n r hr i

/-- The model with no boundary coordinates has unit ideal in every dimension. -/
@[simp] theorem modelBoundaryIdeal_zero : modelBoundaryIdeal K n 0 (Nat.zero_le n) = ⊤ :=
  (modelAffinoidChart K n 0 _).ideal_eq_top_of_r_eq_zero rfl

variable {K n r hr}

section Chart

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
  {S : Pair A} {I : Ideal A}

/-- The ideal in any chart is extended from the coordinate boundary. -/
@[simp] theorem AffinoidChart.modelBoundaryIdeal_map_coord (c : AffinoidChart K S I) :
    (modelBoundaryIdeal K c.n c.r c.le).map c.coord.toRingHom = I := by
  rw [modelBoundaryIdeal_def, Ideal.map_span, Set.image_singleton]
  exact c.ideal_eq.symm

end Chart

variable [CompleteSpace K]

/-- The model equation is a non-zero-divisor. -/
theorem modelAffinoidChart_generator_mem_nonZeroDivisors :
    (modelAffinoidChart K n r hr).generator ∈
      nonZeroDivisors (restrictedMvPowerSeriesCompletion n K) := by
  rw [modelAffinoidChart_generator, mem_nonZeroDivisors_iff_ne_zero]
  exact (Pair.squarefree_prod_polydiscVar_of_injective (Fin.castLE_injective hr)
    Finset.univ).ne_zero

/-- The coordinate hyperplane boundary is reduced in every characteristic. -/
theorem isRadical_modelBoundaryIdeal : (modelBoundaryIdeal K n r hr).IsRadical := by
  rw [modelBoundaryIdeal_def, ← isRadical_iff_span_singleton]
  exact (Pair.squarefree_prod_polydiscVar_of_injective (Fin.castLE_injective hr)
    Finset.univ).isRadical

/-- On the closed polydisc the complement is where each of the first `r` variables is
outside the support of the valuation. -/
theorem mem_compl_spaZeroLocus_modelBoundaryIdeal_iff (x : closedPolydisc n K) :
    (Pair.polydisc.closedPolydiscHomeomorph (K := K) n).symm x ∈
        (spaZeroLocus _ (modelBoundaryIdeal K n r hr))ᶜ ↔
      ∀ i : Fin r, weightedX _ isWeightFamily_one_weight (Fin.castLE hr i) ∉ x.val.supp := by
  rw [Set.mem_compl_iff, mem_spaZeroLocus, (modelAffinoidChart K n r hr).mem_complement_iff]
  simp only [modelAffinoidChart_boundaryCoord,
    Pair.polydisc.coe_closedPolydiscHomeomorph_symm_apply,
    supp_comap, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Pair.polydiscVar, restrictedMvPowerSeriesCompletionEquiv_coe]
  -- The remaining index types agree by modelAffinoidChart_r.
  rfl

/-- A classical point is off the model boundary iff all its boundary entries are nonzero. -/
-- Apply before membership in a complement simplifies to nonmembership.
@[simp↓]
theorem normClassicalPoint_mem_compl_spaZeroLocus_modelBoundaryIdeal_iff
    (a : Fin n → powerBoundedSubring K) :
    (Pair.polydisc.closedPolydiscHomeomorph (K := K) n).symm (normClassicalPoint a) ∈
        (spaZeroLocus _ (modelBoundaryIdeal K n r hr))ᶜ ↔
      ∀ i : Fin r, a (Fin.castLE hr i) ≠ 0 := by
  rw [mem_compl_spaZeroLocus_modelBoundaryIdeal_iff]
  simp only [mem_supp_iff, normClassicalPoint_vle, evalAtPowerBoundedHom_weightedX, map_zero,
    norm_zero, norm_le_zero_iff, ZeroMemClass.coe_eq_zero]

/-- The model complement for the origin in the closed disc is the punctured disc. -/
theorem preimage_compl_spaZeroLocus_modelBoundaryIdeal_eq_puncturedDisc :
    (Pair.polydisc.closedPolydiscHomeomorph (K := K) 1).symm ⁻¹'
      (spaZeroLocus _ (modelBoundaryIdeal K 1 1 le_rfl))ᶜ = puncturedDisc K := by
  ext x
  simp only [Set.mem_preimage, mem_compl_spaZeroLocus_modelBoundaryIdeal_iff,
    Fin.forall_fin_one, Fin.castLE_rfl, id_eq, mem_puncturedDisc, mem_supp_iff]

/-- The complement of the origin divisor in the completed model is not quasi-compact. -/
theorem not_isCompact_compl_spaZeroLocus_modelBoundaryIdeal :
    ¬ IsCompact (spaZeroLocus (Pair.powerBounded (restrictedMvPowerSeriesCompletion 1 K)).plus
      (modelBoundaryIdeal K 1 1 le_rfl))ᶜ := by
  rw [Pair.powerBounded_plus, ← Pair.polydiscPlus_powerBounded,
    ← (Pair.polydisc.closedPolydiscHomeomorph (K := K) 1).symm.isCompact_preimage,
    preimage_compl_spaZeroLocus_modelBoundaryIdeal_eq_puncturedDisc]
  exact not_isCompact_puncturedDisc

end TauCeti.SmoothPair
