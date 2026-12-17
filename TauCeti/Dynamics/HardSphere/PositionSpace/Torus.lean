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

For any integer submodule `L` of Euclidean space, the quotient projection is injective on
the open ball about zero of radius `LatticeTorus.injectivityRadius L`. This radius is half
the first successive minimum in positive dimension and infinity in dimension zero.

For a discrete full lattice the radius is positive and the quotient is a compact flat
position space. Its Haar measure has total mass equal to the covolume of `L`.
-/

public noncomputable section

open Metric Module Set MeasureTheory
open scoped ENNReal

namespace TauCeti.HardSphere

variable {d : ℕ}

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable (L : Submodule ℤ E[d])

/-- The additive quotient of Euclidean space by `L`, a flat torus when `L` is a full lattice. -/
abbrev LatticeTorus := E[d] ⧸ L.toAddSubgroup

namespace LatticeTorus

/-! ### Quotient projection -/

/-- The additive quotient projection, the Euclidean covering map when `L` is discrete. -/
def mk : E[d] →+ LatticeTorus L := QuotientAddGroup.mk' L.toAddSubgroup

/-- The underlying function of `mk L` is the quotient map. -/
theorem coe_mk : ⇑(mk L) = ((↑) : E[d] → E[d] ⧸ L.toAddSubgroup) :=
  QuotientAddGroup.coe_mk' L.toAddSubgroup

/-- The function induced on a lattice torus by an `L`-periodic function `g` on `ℝ^d` takes the
value `g a` at the class `mk L a`. -/
@[simp]
theorem liftPeriodic_mk {α : Type*} (g : E[d] → α)
    (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (a : E[d]) :
    QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg (mk L a) = g a := by
  rw [coe_mk]
  exact QuotientAddGroup.liftPeriodic_mk _ _ _ a

/-- Two vectors represent the same class exactly when their difference lies in `L`. -/
theorem mk_eq_mk_iff {a b : E[d]} : mk L a = mk L b ↔ a - b ∈ L := by
  rw [coe_mk]
  exact QuotientAddGroup.eq_iff_sub_mem

/-- A vector projects to zero exactly when it lies in `L`. -/
@[simp]
theorem mk_eq_zero_iff {a : E[d]} : mk L a = 0 ↔ a ∈ L := by
  rw [coe_mk]
  exact QuotientAddGroup.eq_zero_iff a

/-- The quotient projection is continuous. -/
@[fun_prop]
theorem continuous_mk : Continuous (mk L) := by
  rw [coe_mk]
  exact QuotientAddGroup.continuous_mk

/-- The quotient projection is an open map. -/
theorem isOpenMap_mk : IsOpenMap (mk L) := by
  rw [coe_mk]
  exact QuotientAddGroup.isOpenMap_coe

/-- Pushing the restriction of `μ` to `s` through the projection gives total mass `μ s`. -/
theorem map_restrict_apply_univ {μ : Measure E[d]} (s : Set E[d]) :
    (μ.restrict s).map (mk L) univ = μ s := by
  rw [coe_mk, Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

/-! ### Injectivity radius -/

/-- Half the first successive minimum, or infinity in dimension zero. For a general submodule
this may vanish, for example for the zero submodule in positive dimension. -/
def injectivityRadius : ℝ≥0∞ :=
  if h : 0 < finrank ℝ E[d] then
    ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2)
  else ∞

/-- The defining formula for the lattice torus injectivity radius. -/
theorem injectivityRadius_def : injectivityRadius L =
    if h : 0 < finrank ℝ E[d] then
      ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2)
    else ∞ := by
  -- Expose the defining branches without exposing the definition across the module boundary.
  rfl

/-- In positive dimension the injectivity radius is half of the first lattice minimum. -/
theorem injectivityRadius_eq_of_finrank_pos (h : 0 < finrank ℝ E[d]) :
    injectivityRadius L =
      ENNReal.ofReal (ZLattice.successiveMin L (ConvexBody.closedUnitBall E[d]) ⟨0, h⟩ / 2) := by
  rw [injectivityRadius_def, dite_eq_left h]

/-- The torus radius is infinite precisely in dimension zero. -/
@[simp]
theorem injectivityRadius_eq_top_iff : injectivityRadius L = ⊤ ↔ d = 0 := by
  cases d <;> simp [injectivityRadius_def]

/-- The quotient projection is injective inside the injectivity ball. -/
theorem injOn_mk :
    InjOn (mk L) {a | ENNReal.ofReal ‖a‖ < injectivityRadius L} := by
  by_cases hd : 0 < finrank ℝ E[d]
  · rw [coe_mk, injectivityRadius_eq_of_finrank_pos L hd]
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _), ← mem_ball_zero_iff,
      ofPred_mem_eq]
    apply QuotientAddGroup.injOn_mk_ball_zero
    intro a ha ha0
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact ZLattice.firstMinimum_le_norm L hd ha ha0
  · have : Subsingleton E[d] := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    exact injOn_of_subsingleton _ _

/-- The quotient projection is injective on every ball about the origin whose radius is at most
the injectivity radius. -/
theorem injOn_mk_ball {r : ℝ} (hr : ENNReal.ofReal r ≤ injectivityRadius L) :
    InjOn (mk L) (ball (0 : E[d]) r) :=
  (injOn_mk L).mono fun z hz ↦ by
    have hz' := mem_ball_zero_iff.1 hz
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).2 hz').trans_le hr

/-! ### Metric and measure structures -/

/-- The quotient pseudometric is proper for every integer submodule. -/
instance : ProperSpace (LatticeTorus L) := by
  refine ProperSpace.of_seq_closedBall (x := 0) Filter.tendsto_id ?_
  refine Filter.Eventually.of_forall fun r ↦ ?_
  -- Every point of the closed ball has a lift in the ball of radius r + 1.
  refine ((isCompact_closedBall 0 (r + 1)).image (continuous_mk L)).of_isClosed_subset
    isClosed_closedBall ?_
  rw [coe_mk]
  intro x hx
  obtain ⟨a, ha, hnorm⟩ := QuotientAddGroup.exists_norm_mk_lt (S := L.toAddSubgroup) x one_pos
  exact ⟨a, mem_closedBall_zero_iff.mpr (hnorm.le.trans
    (add_le_add_left (mem_closedBall_zero_iff.mp hx) _)), ha⟩

variable [DiscreteTopology L]

private instance closedLattice : IsClosed (L.toAddSubgroup : Set E[d]) :=
  AddSubgroup.isClosed_of_discreteTopology

instance : NormedAddCommGroup (LatticeTorus L) :=
  inferInstanceAs (NormedAddCommGroup (E[d] ⧸ L.toAddSubgroup))

instance : BorelSpace (LatticeTorus L) :=
  inferInstanceAs (BorelSpace (E[d] ⧸ L.toAddSubgroup))

variable [IsZLattice ℝ L]

instance : CompactSpace (LatticeTorus L) :=
  inferInstanceAs (CompactSpace (E[d] ⧸ L.toAddSubgroup))

instance : MeasureSpace (LatticeTorus L) where
  toMeasurableSpace := inferInstanceAs (MeasurableSpace (E[d] ⧸ L.toAddSubgroup))
  volume := ZLattice.quotientHaar L volume

/-- The torus measure has total mass equal to the lattice covolume. -/
theorem volume_univ : volume (univ : Set (LatticeTorus L)) =
    ENNReal.ofReal (ZLattice.covolume L (volume : Measure E[d])) :=
  ZLattice.quotientHaar_univ L volume

/-- Injective measurable parts of the Euclidean cover retain their volume on the torus. -/
theorem volume_image_mk {A : Set E[d]} (hA : MeasurableSet A) (h : InjOn (mk L) A) :
    volume (mk L '' A) = volume A :=
  L.quotientHaar_image_mk hA h

/-! ### Flat position space -/

/-- The injectivity radius is positive in every dimension. -/
theorem injectivityRadius_pos : 0 < injectivityRadius L := by
  rw [injectivityRadius_def]
  split
  · exact ENNReal.ofReal_pos.mpr
      (half_pos (ZLattice.successiveMin_pos L
        (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _))
  · exact ENNReal.zero_lt_top

instance : FlatPositionSpace d (LatticeTorus L) where
  cover := mk L
  radius := injectivityRadius L
  radius_pos := injectivityRadius_pos L
  surjective_cover := by
    rw [coe_mk]
    exact QuotientAddGroup.mk_surjective
  norm_cover_le a := by
    rw [coe_mk]
    exact QuotientAddGroup.norm_mk_le_norm
  exists_lift x _ := by
    rw [coe_mk]
    exact QuotientAddGroup.exists_mk_eq_norm_eq x
  injOn_cover := injOn_mk L
  isAddLeftInvariant_volume := inferInstanceAs (ZLattice.quotientHaar L volume).IsAddLeftInvariant
  volume_image_cover A hA hs := volume_image_mk L hA ((injOn_mk L).mono hs)

-- Both projection lemmas reduce to the fields of the instance above.
/-- The position-space radius of a lattice torus is its lattice injectivity radius. -/
@[simp]
theorem radius_eq : FlatPositionSpace.radius d (LatticeTorus L) = injectivityRadius L := by
  rfl

/-- The position-space cover is the additive quotient projection. -/
@[simp]
theorem cover_eq : FlatPositionSpace.cover (d := d) (X := LatticeTorus L) = mk L := by
  rfl

end LatticeTorus
end TauCeti.HardSphere
