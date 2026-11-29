/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
public import TauCeti.Algebra.Module.ZLattice.Quotient.Haar
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice

/-!
# Lattice flat tori as hard-sphere position spaces

The normed Euclidean lattice quotient uses the lattice Haar measure with Euclidean
normalization. Its injectivity radius is half the first successive minimum in
positive dimension, and infinity in dimension zero.
-/

public noncomputable section

open Bundle Metric Module Set MeasureTheory TauCeti
open scoped ENNReal Pointwise Manifold ContDiff InnerProductSpace

namespace TauCeti.HardSphere

variable {d : ℕ}

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable (L : Submodule ℤ E[d]) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The additive quotient of Euclidean space by a full lattice. -/
abbrev LatticeTorus := E[d] ⧸ L.toAddSubgroup

namespace LatticeTorus

local notation "Q[" n "," K "]" => E[n] ⧸ (Submodule.toAddSubgroup K)

private instance closedLattice : IsClosed (L.toAddSubgroup : Set E[d]) :=
  AddSubgroup.isClosed_of_discreteTopology

instance : NormedAddCommGroup (LatticeTorus L) :=
  inferInstanceAs (NormedAddCommGroup Q[d,L])

instance : CompactSpace (LatticeTorus L) :=
  inferInstanceAs (CompactSpace Q[d,L])

instance : ProperSpace (LatticeTorus L) :=
  inferInstanceAs (ProperSpace Q[d,L])

instance : MeasureSpace (LatticeTorus L) where
  toMeasurableSpace := inferInstanceAs (MeasurableSpace Q[d,L])
  volume := ZLattice.quotientHaar L volume

instance : BorelSpace (LatticeTorus L) :=
  inferInstanceAs (BorelSpace Q[d,L])

/-- The Euclidean covering homomorphism of the lattice torus. -/
def mk : E[d] →+ LatticeTorus L := QuotientAddGroup.mk' L.toAddSubgroup

/-- The torus measure has total mass equal to the lattice covolume. -/
theorem volume_univ : volume (univ : Set (LatticeTorus L)) =
    ENNReal.ofReal (ZLattice.covolume L (volume : Measure E[d])) :=
  ZLattice.quotientHaar_univ L volume

private def unitBody (d : ℕ) : ConvexBody E[d] where
  carrier := closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, mem_closedBall_self zero_le_one⟩

private theorem zero_mem_interior_unitBody :
    (0 : E[d]) ∈ interior ((unitBody d) : Set E[d]) :=
  ball_subset_interior_closedBall (mem_ball_self zero_lt_one)

/-- Half of the first lattice minimum, or infinity in dimension zero. -/
def injectivityRadius : ℝ≥0∞ :=
  if h : 0 < finrank ℝ E[d] then
    ENNReal.ofReal (ZLattice.successiveMin L (unitBody d) ⟨0, h⟩ / 2)
  else ∞

/-- The injectivity radius is positive in every dimension. -/
theorem injectivityRadius_pos : 0 < injectivityRadius L := by
  unfold injectivityRadius
  split
  · exact ENNReal.ofReal_pos.mpr
      (half_pos (ZLattice.successiveMin_pos L zero_mem_interior_unitBody _))
  · exact ENNReal.zero_lt_top

private theorem firstMinimum_le_norm (hd : 0 < finrank ℝ E[d]) {a : E[d]} (ha : a ∈ L)
    (ha0 : a ≠ 0) :
    ZLattice.successiveMin L (unitBody d) ⟨0, hd⟩ ≤ ‖a‖ := by
  refine (ZLattice.successiveMin_zero_le_iff L zero_mem_interior_unitBody hd (norm_nonneg _)).mpr
    ⟨a, ha, ha0, ?_⟩
  change a ∈ ‖a‖ • closedBall (0 : E[d]) 1
  rw [smul_closedBall' (norm_ne_zero_iff.mpr ha0), smul_zero, Real.norm_of_nonneg (norm_nonneg _),
    mul_one, mem_closedBall, dist_zero_right]

/-- The covering homomorphism is injective inside the injectivity ball. -/
theorem injOn_torusMk (L : Submodule ℤ E[d]) [DiscreteTopology L] [IsZLattice ℝ L] :
    InjOn (mk L) {a | ENNReal.ofReal ‖a‖ < injectivityRadius L} := by
  by_cases hd : 0 < finrank ℝ E[d]
  · let r := ZLattice.successiveMin L (unitBody d) ⟨0, hd⟩ / 2
    have hr : injectivityRadius L = ENNReal.ofReal r := dite_eq_left hd
    have hsep (a : E[d]) (ha : a ∈ L.toAddSubgroup) (ha0 : a ≠ 0) : 2 * r ≤ ‖a‖ := by
      simpa only [r, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using
        firstMinimum_le_norm L hd ha ha0
    intro a ha b hb hab
    have hball {z : E[d]} (hz : ENNReal.ofReal ‖z‖ < injectivityRadius L) :
        z ∈ ball 0 r := by
      rw [hr] at hz
      exact mem_ball_zero_iff.2 (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)|>.mp hz)
    exact QuotientAddGroup.injOn_mk_ball_zero hsep (hball ha) (hball hb) hab
  · have hs : Subsingleton E[d] := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    exact fun _ _ _ _ _ ↦ Subsingleton.elim _ _

private def riemannianHomeomorph :
    L.FlatQuotient ≃ₜ LatticeTorus L :=
  (TauCeti.WithMetric.homeomorph (L.orbitRelQuotientMetric)).trans
    L.orbitRelQuotientContinuousAddEquiv.toHomeomorph

omit [IsZLattice ℝ L] in
private theorem riemannianHomeomorph_comp_mk :
    (riemannianHomeomorph L : L.FlatQuotient → LatticeTorus L) ∘ L.flatQuotientMk = mk L := by
  funext x
  rw [Function.comp_apply, riemannianHomeomorph]
  refine (Homeomorph.trans_apply (WithMetric.homeomorph (L.orbitRelQuotientMetric))
    L.orbitRelQuotientContinuousAddEquiv.toHomeomorph (L.flatQuotientMk x)).trans ?_
  rw [WithMetric.coe_homeomorph, L.ofWithMetric_flatQuotientMk]
  exact L.orbitRelQuotientContinuousAddEquiv_mk x

private theorem map_riemannianVolume :
    (TauCeti.riemannianVolume 𝓘(ℝ, E[d]) L.FlatQuotient).map (riemannianHomeomorph L) =
      (volume : Measure (LatticeTorus L)) := by
  let b := Free.chooseBasis ℤ L
  have hm := L.measurePreserving_flatQuotientMk b
  rw [← hm.map_eq, Measure.map_map (riemannianHomeomorph L).continuous.measurable hm.measurable,
    riemannianHomeomorph_comp_mk]
  exact ((ZLattice.isAddFundamentalDomain_op b volume).addProjection_respects_measure
    (μ := ZLattice.quotientHaar L volume)).symm

/-- Injective measurable parts of the Euclidean cover retain their volume on the torus. -/
theorem volume_image_mk {A : Set E[d]} (hA : MeasurableSet A) (h : InjOn (mk L) A) :
    volume (mk L '' A) = volume A := by
  have hi := L.isLocalRiemannianIsometry_flatQuotientMk
  have hp : InjOn (L.flatQuotientMk) A := by
    intro x hx y hy heq
    apply h hx hy
    rw [← riemannianHomeomorph_comp_mk L, Function.comp_apply, Function.comp_apply, heq]
  have : IsContinuousRiemannianBundle E[d] (fun x : E[d] ↦ TangentSpace 𝓘(ℝ, E[d]) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E[d])) (n := ∞)
  have hv := TauCeti.riemannianVolume_image_of_inner_mfderiv hA hp
    (fun x _ ↦ hi.inner_mfderiv x) rfl
  rw [TauCeti.riemannianVolume_eq_volume] at hv
  have he : riemannianHomeomorph L '' (L.flatQuotientMk '' A) = mk L '' A := by
    rw [← Set.image_comp, riemannianHomeomorph_comp_mk]
  rw [← he, ← map_riemannianVolume L, (riemannianHomeomorph L).measurableEmbedding.map_apply,
    preimage_image_eq _ (riemannianHomeomorph L).injective, hv]

instance : FlatPositionSpace d (LatticeTorus L) where
  cover := mk L
  radius := injectivityRadius L
  radius_pos := injectivityRadius_pos L
  surjective_cover := by
    unfold mk
    exact QuotientAddGroup.mk'_surjective L.toAddSubgroup
  norm_cover_le a := by
    unfold mk
    exact QuotientAddGroup.norm_mk_le_norm (S := L.toAddSubgroup) (m := a)
  exists_lift x _ := by
    exact QuotientAddGroup.exists_mk_eq_norm_eq (S := L.toAddSubgroup) x
  injOn_cover := injOn_torusMk L
  isAddLeftInvariant_volume := inferInstanceAs (ZLattice.quotientHaar L volume).IsAddLeftInvariant
  volume_image_cover A hA hs := volume_image_mk L hA ((injOn_torusMk L).mono hs)

/-- The position-space radius of a lattice torus is its lattice injectivity radius. -/
@[simp]
theorem radius_eq : FlatPositionSpace.radius d (LatticeTorus L) = injectivityRadius L := by
  rfl

/-- The position-space cover is the additive quotient projection. -/
@[simp]
theorem cover_eq : FlatPositionSpace.cover (d := d) (X := LatticeTorus L) = mk L := by
  rfl

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The torus radius is infinite precisely in dimension zero. -/
@[simp]
theorem injectivityRadius_eq_top_iff : injectivityRadius L = ⊤ ↔ d = 0 := by
  rw [injectivityRadius]
  split
  · rename_i hd
    simp only [ENNReal.ofReal_ne_top, false_iff]
    exact fun h ↦ (Nat.ne_of_gt hd) (by simp [h])
  · rename_i hd
    simp only [true_iff]
    simpa using (Nat.eq_zero_of_not_pos hd)

end LatticeTorus
end TauCeti.HardSphere
