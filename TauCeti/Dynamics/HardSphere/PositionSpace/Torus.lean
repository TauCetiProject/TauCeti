/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
public import TauCeti.Algebra.Module.ZLattice.Quotient.Haar
import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Haar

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

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The covering homomorphism is the quotient map. -/
theorem coe_mk : ⇑(mk L) = ((↑) : E[d] → E[d] ⧸ L.toAddSubgroup) := by
  unfold mk
  exact QuotientAddGroup.coe_mk' _

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The function induced on a lattice torus by an `L`-periodic function `g` on `ℝ^d` takes the
value `g a` at the class `mk L a`. -/
@[simp]
theorem liftPeriodic_mk {α : Type*} (g : E[d] → α)
    (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (a : E[d]) :
    QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg (mk L a) = g a := by
  rw [coe_mk]
  exact QuotientAddGroup.liftPeriodic_mk _ _ _ a

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Two torus positions are equal exactly when the difference of their lifts is a lattice vector. -/
theorem mk_eq_mk_iff {a b : E[d]} : mk L a = mk L b ↔ a - b ∈ L := by
  exact QuotientAddGroup.eq_iff_sub_mem

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A vector projects to the origin of the torus exactly when it lies in the lattice. -/
@[simp]
theorem mk_eq_zero_iff {a : E[d]} : mk L a = 0 ↔ a ∈ L := by
  rw [← (mk L).map_zero, mk_eq_mk_iff, sub_zero]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The covering homomorphism is continuous. -/
@[fun_prop]
theorem continuous_mk : Continuous (mk L) := by
  rw [coe_mk]
  exact continuous_quotient_mk'

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The covering homomorphism is an open map. -/
theorem isOpenMap_mk : IsOpenMap (mk L) := by
  rw [coe_mk]
  exact QuotientAddGroup.isOpenMap_coe

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The image of Lebesgue measure restricted to a set `s` under the covering homomorphism has
total mass the volume of `s`. -/
theorem map_restrict_apply_univ (s : Set E[d]) :
    (volume.restrict s).map (mk L) univ = volume s := by
  rw [Measure.map_apply (by rw [coe_mk]; exact measurable_quotient_mk'') MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- The torus measure has total mass equal to the lattice covolume. -/
theorem volume_univ : volume (univ : Set (LatticeTorus L)) =
    ENNReal.ofReal (ZLattice.covolume L (volume : Measure E[d])) :=
  ZLattice.quotientHaar_univ L volume

/-- Half of the first lattice minimum, or infinity in dimension zero. -/
def injectivityRadius : ℝ≥0∞ :=
  if h : 0 < finrank ℝ E[d] then
    ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2)
  else ∞

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The defining formula for the lattice torus injectivity radius. -/
theorem injectivityRadius_def : injectivityRadius L =
    if h : 0 < finrank ℝ E[d] then
      ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2)
    else ∞ := by
  unfold injectivityRadius
  rfl

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In positive dimension the injectivity radius is half of the first lattice minimum. -/
theorem injectivityRadius_eq_of_finrank_pos (h : 0 < finrank ℝ E[d]) :
    injectivityRadius L =
      ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2) := by
  rw [injectivityRadius_def, dite_eq_left h]

/-- The injectivity radius is positive in every dimension. -/
theorem injectivityRadius_pos : 0 < injectivityRadius L := by
  unfold injectivityRadius
  split
  · exact ENNReal.ofReal_pos.mpr
      (half_pos (ZLattice.successiveMin_pos L
        (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _))
  · exact ENNReal.zero_lt_top

/-- The covering homomorphism is injective inside the injectivity ball. -/
theorem injOn_mk (L : Submodule ℤ E[d]) :
    InjOn (mk L) {a | ENNReal.ofReal ‖a‖ < injectivityRadius L} := by
  by_cases hd : 0 < finrank ℝ E[d]
  · let r := ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, hd⟩ / 2
    have hr : injectivityRadius L = ENNReal.ofReal r := injectivityRadius_eq_of_finrank_pos L hd
    have hsep (a : E[d]) (ha : a ∈ L.toAddSubgroup) (ha0 : a ≠ 0) : 2 * r ≤ ‖a‖ := by
      simpa only [r, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using
        ZLattice.firstMinimum_le_norm L hd ha ha0
    intro a ha b hb hab
    have hball {z : E[d]} (hz : ENNReal.ofReal ‖z‖ < injectivityRadius L) :
        z ∈ ball 0 r := by
      rw [hr] at hz
      exact mem_ball_zero_iff.2 (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)|>.mp hz)
    exact QuotientAddGroup.injOn_mk_ball_zero hsep (hball ha) (hball hb) hab
  · have hs : Subsingleton E[d] := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    exact fun _ _ _ _ _ ↦ Subsingleton.elim _ _

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The covering homomorphism is injective on every ball about the origin whose radius is at most
the injectivity radius. -/
theorem injOn_mk_ball {r : ℝ} (hr : ENNReal.ofReal r ≤ injectivityRadius L) :
    InjOn (mk L) (ball (0 : E[d]) r) :=
  (injOn_mk L).mono fun z hz ↦ by
    have hz' := mem_ball_zero_iff.1 hz
    exact ((ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg z).trans_lt hz')).2 hz').trans_le hr

/-- Injective measurable parts of the Euclidean cover retain their volume on the torus. -/
theorem volume_image_mk {A : Set E[d]} (hA : MeasurableSet A) (h : InjOn (mk L) A) :
    volume (mk L '' A) = volume A :=
  L.quotientHaar_image_mk hA h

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
  injOn_cover := injOn_mk L
  isAddLeftInvariant_volume := inferInstanceAs (ZLattice.quotientHaar L volume).IsAddLeftInvariant
  volume_image_cover A hA hs := volume_image_mk L hA ((injOn_mk L).mono hs)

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
