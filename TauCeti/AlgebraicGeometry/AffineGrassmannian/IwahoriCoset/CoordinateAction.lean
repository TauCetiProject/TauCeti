/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.SemidirectProduct
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.ChangeLevel
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Reduction

/-!
# Changes of formal coordinate on loop flags

A pointed substitution preserves the reduction of every arc. Thus the inverse substitution
action of `LoopGroup.CoordinateAction.Loop` preserves the inverse image of any closed subgroup
at zero. For a Borel this gives the action on Iwahori cosets, and for a finite parabolic it
gives the compatible action on the corresponding partial flags. We work on actual cosets
over arbitrary coefficient algebras, before sheafification.

The semidirect product of loops and coordinates acts on flags by
`(a, φ) • [g] = [a ρ_φ(g)]`. Over a fixed Grassmannian coset the resulting action on the
finite flag fibre is given by reduction of the arc `g⁻¹ a ρ_φ(g)` at zero.
-/

public section

open CategoryTheory Opposite WithConv
open scoped PowerSeries

universe u

noncomputable section

-- Use the coefficientwise algebra structure of the loop functor.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{u} k) (J : HopfIdeal k H)
  (R : CommAlgCat.{u} k)

/-- Formal coordinate changes stabilize the level subgroup inside the full loop group. -/
@[simp]
theorem smul_mem_iwahoriLoopSubgroup_iff (φ : FormalCoordinate R)
    {g : (loopGroup k H).obj R} :
    φ • g ∈ iwahoriLoopSubgroup H J R ↔ g ∈ iwahoriLoopSubgroup H J R := by
  have stable (ψ : FormalCoordinate R) {x : (loopGroup k H).obj R}
      (hx : x ∈ iwahoriLoopSubgroup H J R) : ψ • x ∈ iwahoriLoopSubgroup H J R := by
    obtain ⟨a, ha, rfl⟩ := (mem_iwahoriLoopSubgroup_iff H J R x).mp hx
    rw [smul_positiveLoopToLoop]
    exact (positiveLoopToLoop_mem_iwahoriLoopSubgroup H J R _).mpr
      ((smul_mem_positiveLoopPreimage_iff ψ).mpr ha)
  exact ⟨fun h ↦ by simpa using stable φ⁻¹ h, stable φ⟩

/-- The coordinate action descends to the left cosets at every level. -/
instance instQuotientActionIwahoriLoopSubgroup :
    MulAction.QuotientAction (FormalCoordinate R) (iwahoriLoopSubgroup H J R) :=
  MulAction.quotientAction_of_smul_mem fun φ _ ↦ (smul_mem_iwahoriLoopSubgroup_iff H J R φ).mpr

@[simp]
theorem iwahoriCosetProjection_coordinate_smul (φ : FormalCoordinate R)
    (q : IwahoriCoset H J R) :
    iwahoriCosetProjection H J R (φ • q) = φ • iwahoriCosetProjection H J R q := by
  induction q using Quotient.inductionOn with | _ g =>
    simp only [MulAction.Quotient.smul_mk, iwahoriCosetProjection_mk]

@[simp]
theorem iwahoriCosetMap_app_coordinate_smul {I : HopfIdeal k H} (h : I ≤ J)
    (φ : FormalCoordinate R)
    (q : IwahoriCoset H J R) :
    (iwahoriCosetMap H h).app (op (op R)) (φ • q) =
      HSMul.hSMul (β := IwahoriCoset H I R) φ ((iwahoriCosetMap H h).app (op (op R)) q) := by
  induction q using Quotient.inductionOn with | _ g =>
    rw [MulAction.Quotient.smul_mk, iwahoriCosetMap_app_mk, iwahoriCosetMap_app_mk,
      MulAction.Quotient.smul_mk]

@[simp]
theorem iwahoriCosetPresheaf_map_coordinate_smul {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (φ : FormalCoordinate R)
    (q : IwahoriCoset H J R) :
    (iwahoriCosetPresheaf H J).map f.op.op (φ • q) =
      HSMul.hSMul (β := IwahoriCoset H J S) (FormalCoordinate.map (f.hom : R →+* S) φ)
        ((iwahoriCosetPresheaf H J).map f.op.op q) := by
  induction q using Quotient.inductionOn with | _ g =>
    rw [MulAction.Quotient.smul_mk, iwahoriCosetPresheaf_map_mk, iwahoriCosetPresheaf_map_mk,
      MulAction.Quotient.smul_mk]
    exact congrArg QuotientGroup.mk (LaurentSeries.mapValue_mapAlgHom_smul f.hom φ g)

/-- Coordinates fix the finite flag fibre over the base Grassmannian point pointwise. -/
@[simp]
theorem smul_constantIwahoriCoset (φ : FormalCoordinate R)
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    φ • constantIwahoriCoset H J R q = constantIwahoriCoset H J R q := by
  induction q using Quotient.inductionOn with | _ a =>
    rw [constantIwahoriCoset_mk, MulAction.Quotient.smul_mk, smul_positiveLoopToLoop,
      ← constantIwahoriCoset_mk_positiveLoopEvalZero, positiveLoopEvalZero_smul,
      positiveLoopEvalZero_constantPositiveLoop, constantIwahoriCoset_mk]

/-- The extended loop group acts by inverse substitution followed by left translation. -/
instance instMulActionLoopSemidirectProductIwahoriCoset :
    MulAction ((loopGroup k H).obj R ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R)
      (IwahoriCoset H J R) where
  smul x q := x.left • x.right • q
  one_smul q :=
    (congrArg (fun y : IwahoriCoset H J R ↦ (1 : (loopGroup k H).obj R) • y)
      (one_smul (FormalCoordinate R) q)).trans (one_smul _ q)
  mul_smul x y q :=
    (mul_smul x.left (x.right • y.left) ((x.right * y.right) • q)).trans <| by
      rw [mul_smul, ← smul_distrib_smul x.right y.left]
      rfl

/-- The two factors of the extended action, in order of application from right to left. -/
theorem loopSemidirectProduct_smul_iwahoriCoset
    (x : (loopGroup k H).obj R ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R)
    (q : IwahoriCoset H J R) :
    x • q = x.left • x.right • q := (rfl)

/-- Base change intertwines the extended action with the coefficient map on
`LG ⋊ Aut(O)`. -/
@[simp]
theorem iwahoriCosetPresheaf_map_loopSemidirectProduct_smul
    {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (loopGroup k H).obj R ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R)
    (q : IwahoriCoset H J R) :
    (iwahoriCosetPresheaf H J).map f.op.op (x • q) =
      HSMul.hSMul (α := (loopGroup k H).obj S ⋊[MulDistribMulAction.toMulAut _ _]
        FormalCoordinate S) (β := IwahoriCoset H J S)
        ((loopSemidirectProduct k H).map f x) ((iwahoriCosetPresheaf H J).map f.op.op q) := by
  rw [loopSemidirectProduct_smul_iwahoriCoset, iwahoriCosetPresheaf_map_smul,
    iwahoriCosetPresheaf_map_coordinate_smul]
  -- Both projections of the semidirect product map are coefficient maps.
  rfl

/-- A loop flag is fixed exactly when the displacement of its representative lies in
the level subgroup. -/
theorem loopSemidirectProduct_smul_mk_eq_iff
    (x : (loopGroup k H).obj R ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R)
    (g : (loopGroup k H).obj R) :
    x • (QuotientGroup.mk g : IwahoriCoset H J R) = QuotientGroup.mk g ↔
      g⁻¹ * (x.left * (x.right • g)) ∈ iwahoriLoopSubgroup H J R := by
  rw [loopSemidirectProduct_smul_iwahoriCoset, MulAction.Quotient.smul_mk,
    MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq]

/-- An arc acts on the finite flag fibre through its value at zero. -/
@[simp]
theorem positiveLoopToLoop_smul_constantIwahoriCoset (b : WithConv (H →ₐ[k] R⟦X⟧))
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    dsimp% ((positiveLoopToLoop k H).app R).hom b • constantIwahoriCoset H J R q =
      constantIwahoriCoset H J R (positiveLoopEvalZero k H R b • q) := by
  induction q using Quotient.inductionOn with | _ a =>
    rw [← positiveLoopEvalZero_constantPositiveLoop a,
      constantIwahoriCoset_mk_positiveLoopEvalZero]
    -- On representatives the left action multiplies the two included arcs.
    refine (congrArg QuotientGroup.mk
      (map_mul ((positiveLoopToLoop k H).app R).hom b (constantPositiveLoop k H R a)).symm).trans ?_
    refine (constantIwahoriCoset_mk_positiveLoopEvalZero H J R
      (b * constantPositiveLoop k H R a)).symm.trans ?_
    rw [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- A flag over the loop coset of `g` is fixed precisely when the displacement of `g`
is an arc whose reduction fixes the finite flag. This separates the condition on the
Grassmannian point from the fixed point problem on its fibre. -/
theorem loopSemidirectProduct_smul_smul_constantIwahoriCoset_eq_iff
    (x : (loopGroup k H).obj R ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R)
    (g : (loopGroup k H).obj R)
    (q : WithConv (H →ₐ[k] R) ⧸ CommHopfAlgCat.quotientPointsSubgroup H J R) :
    x • g • constantIwahoriCoset H J R q = g • constantIwahoriCoset H J R q ↔
      ∃ b : WithConv (H →ₐ[k] R⟦X⟧),
        ((positiveLoopToLoop k H).app R).hom b = g⁻¹ * (x.left * (x.right • g)) ∧
          positiveLoopEvalZero k H R b • q = q := by
  rw [loopSemidirectProduct_smul_iwahoriCoset, smul_distrib_smul x.right,
    smul_constantIwahoriCoset, ← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
  constructor
  · intro h
    have hp := congrArg (iwahoriCosetProjection H J R) h
    rw [iwahoriCosetProjection_smul, iwahoriCosetProjection_constantIwahoriCoset,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.mk_eq_one_iff] at hp
    obtain ⟨b, hb⟩ := hp
    refine ⟨b, hb, constantIwahoriCoset_injective H J R ?_⟩
    refine (positiveLoopToLoop_smul_constantIwahoriCoset H J R b q).symm.trans ?_
    exact (congrArg (· • constantIwahoriCoset H J R q) hb).trans h
  · rintro ⟨b, hb, hq⟩
    rw [← hb, positiveLoopToLoop_smul_constantIwahoriCoset, hq]

end TauCeti.AffineGrassmannian
