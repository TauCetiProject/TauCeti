/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.CoordinateChange
-- The transport proofs use the definitions of incoming and outgoing walls.
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic

/-!
# Affine transport of directed walls

Compatible integral affine equivalences and algebraic coordinate changes transport directed affine
walls: supports move by `e`, normals by `m ∘ T_Λ⁻¹`, primitive rays by `T_Γ`, and labels by the
induced completed BCH group isomorphism. Signed velocities transform by the linear part.
The equivalence preserves and reflects both incoming and outgoing walls.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/AffineTransport.lean` at Mei commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0), following T. Mandel
([arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), §2) and Leung–Ma–Young
([arXiv:2208.05750](https://arxiv.org/abs/2208.05750), §1).
-/

public section
noncomputable section
open Set
namespace TauCeti

/-- Compatible coordinate changes pull real normals back along the inverse linear map. -/
theorem DirectedWallSpaces.CoordinateChange.realCharacter_comp_tangentEquiv_symm
    {Γ Γ' Λ Λ' R V V' L L' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ'] [AddCommGroup Λ]
    [AddCommGroup Λ'] [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
    {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'} {d : PositiveDegrees Γ}
    {d' : PositiveDegrees Γ'} {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i}
    {h' : Toric.IsIntegralLattice i'} {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (e : Toric.IntegralAffineEquiv h h')
    (hE : E.tangentEquiv = e.latticeEquiv) (m : Λ →+ ℤ) :
    h'.realCharacter (m.comp E.tangentEquiv.symm) =
      (h.realCharacter m).comp e.toAffineEquiv.linear.symm.toLinearMap := by
  rw [hE]
  simpa only [Toric.IntegralAffineEquiv.symm_latticeEquiv,
    Toric.IntegralAffineEquiv.symm_toAffineEquiv, AffineEquiv.linear_symm] using
    h'.realCharacter_comp h e.symm.latticeEquiv
      e.symm.toAffineEquiv.linear.toLinearMap e.symm.map_lattice m

namespace DirectedWall
variable {Γ Γ' Λ Λ' R V V' L L' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [DecidableEq Γ] [DecidableEq Γ'] [AddCommGroup Λ] [AddCommGroup Λ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'}
  {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  (W : DirectedWall (d := d) h H) (e : Toric.IntegralAffineEquiv h h')
  (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv)

/-- Transport a directed wall through compatible spatial and algebraic coordinate changes. -/
def image : DirectedWall (d := d') h' H' where
  normal := W.normal.comp E.tangentEquiv.symm
  normal_ne_zero hz := W.normal_ne_zero <| AddMonoidHom.ext fun n => by
    simpa using DFunLike.congr_fun hz (E.tangentEquiv n)
  ray := E.rayEquiv W.ray
  normal_direction := by simp [E.rayEquiv_generator, ← E.map_direction, W.normal_direction]
  support := e.toContinuousAffineEquiv '' W.support
  support_nonempty := W.support_nonempty.image _
  rational_support := by
    simpa only [Toric.IntegralAffineEquiv.coe_toContinuousAffineEquiv] using
      W.rational_support.image e
  direction_support := by
    have hd : (affineSpan ℝ (e.toContinuousAffineEquiv '' W.support)).direction =
        (affineSpan ℝ W.support).direction.map e.toAffineEquiv.linear.toLinearMap := by
      have himg : e.toAffineEquiv.toAffineMap '' W.support =
          e.toContinuousAffineEquiv '' W.support := by
        rw [AffineEquiv.coe_toAffineMap, Toric.IntegralAffineEquiv.coe_toContinuousAffineEquiv]
      rw [← himg, ← AffineSubspace.map_span, AffineSubspace.map_direction,
        AffineEquiv.linear_toAffineMap]
    rw [hd, W.direction_support, E.realCharacter_comp_tangentEquiv_symm e hE,
      LinearMap.ker_comp, Submodule.map_equiv_eq_comap_symm]
  label := (E.restrictScalars ℚ).completedEquiv W.label
  label_mem := by
    simpa only [DirectedWallSpaces.CoordinateChange.completedEquiv_apply,
      DirectedWallSpaces.CoordinateChange.restrictScalars_rayEquiv,
      DirectedWallSpaces.CoordinateChange.restrictScalars_tangentEquiv] using
      ((E.restrictScalars ℚ).completedMap_mem_wallGroup_iff W.ray W.normal W.label).mpr W.label_mem

@[simp] theorem image_normal :
    (W.image e E hE).normal = W.normal.comp (E.tangentEquiv.symm : Λ' →+ Λ) := (rfl)
@[simp] theorem image_ray : (W.image e E hE).ray = E.rayEquiv W.ray := (rfl)
@[simp] theorem image_support : (W.image e E hE).support = e '' W.support := by
  simp only [image, Toric.IntegralAffineEquiv.coe_toContinuousAffineEquiv]
@[simp] theorem image_label :
    (W.image e E hE).label = (E.restrictScalars ℚ).completedEquiv W.label := (rfl)

/-- Evaluating the transported real normal on a transported vector preserves its value. -/
theorem realCharacter_image_normal (v : V) :
    h'.realCharacter (W.image e E hE).normal (e.toAffineEquiv.linear v) =
      h.realCharacter W.normal v := by simp [E.realCharacter_comp_tangentEquiv_symm e hE]

/-- A full affine hyperplane stays full under coordinate change, with shifted offset. -/
theorem image_support_eq_hyperplane {a : ℝ}
    (ha : W.support = {x | h.realCharacter W.normal x = a}) :
    (W.image e E hE).support = {y | h'.realCharacter (W.image e E hE).normal y =
        a + h'.realCharacter (W.image e E hE).normal (e 0)} := by
  have hval (x : V) : h'.realCharacter (W.image e E hE).normal (e x) =
      h.realCharacter W.normal x + h'.realCharacter (W.image e E hE).normal (e 0) := by
    have hx := e.toAffineEquiv.map_vadd (0 : V) x
    simp only [vadd_eq_add, add_zero] at hx; rw [hx, map_add, W.realCharacter_image_normal e E hE]
  rw [image_support, ha]; ext y
  refine ⟨fun ⟨x, hx, hy⟩ => hy ▸ (hval x).trans (congrArg (· + _) hx), fun hy =>
    ⟨e.toAffineEquiv.symm y, ?_, e.toAffineEquiv.apply_symm_apply y⟩⟩
  have hv := hval (e.toAffineEquiv.symm y); simp only [AffineEquiv.apply_symm_apply] at hv
  simp only [Set.mem_ofPred_eq] at hy ⊢; linarith

/-- The geometric degree direction transforms by the linear part, including when zero. -/
theorem geometricDirection_image :
    i' (ρ' (W.image e E hE).ray.generator) = e.toAffineEquiv.linear (i (ρ W.ray.generator)) := by
  rw [image_ray, E.rayEquiv_generator, ← E.map_direction, hE, e.map_lattice]
/-- The linear part of the affine equivalence transports the signed wall velocity. -/
@[simp] theorem direction_image :
    (W.image e E hE).direction = e.toAffineEquiv.linear W.direction := by
  rw [direction_def, geometricDirection_image, direction_def, map_neg]
/-- Affine transport preserves and reflects incoming walls. -/
@[simp] theorem incoming_image_iff : (W.image e E hE).Incoming ↔ W.Incoming := by
  simp only [Incoming, image_support, geometricDirection_image]
  exact e.toAffineEquiv.linear_mem_recessionCone_image W.support (i (ρ W.ray.generator))
/-- Affine transport preserves and reflects outgoing walls. -/
@[simp] theorem outgoing_image_iff : (W.image e E hE).Outgoing ↔ W.Outgoing := by
  simp only [Outgoing, incoming_image_iff]
@[simp] theorem image_refl :
    W.image (Toric.IntegralAffineEquiv.refl h) (DirectedWallSpaces.CoordinateChange.refl d H)
      (by simp) = W := by
  apply DirectedWall.ext <;> simp [Toric.IntegralAffineEquiv.refl_toAffineEquiv]

/-- Successive coordinate changes compose on directed walls. -/
theorem image_image {Γ'' Λ'' V'' L'' : Type*} [AddCommGroup Γ''] [DecidableEq Γ'']
    [AddCommGroup Λ''] [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
    [NormedAddCommGroup V''] [NormedSpace ℝ V''] {ρ'' : Γ'' →+ Λ''} {ℋ : Γ'' → Submodule R L''}
    {d'' : PositiveDegrees Γ''} [GradedLieAlgebra ℋ] [IsPositiveGrading d'' ℋ]
    {i'' : Λ'' →+ V''} {h'' : Toric.IsIntegralLattice i''} {H'' : DirectedWallSpaces ρ'' ℋ}
    (f : Toric.IntegralAffineEquiv h' h'') (F : DirectedWallSpaces.CoordinateChange d' d'' H' H'')
    (hF : F.tangentEquiv = f.latticeEquiv) :
    (W.image e E hE).image f F hF = W.image (e.trans f) (E.trans F) (by simp [hE, hF]) := by
  apply DirectedWall.ext <;>
    simp [AddMonoidHom.ext_iff, Set.image_image, Toric.IntegralAffineEquiv.trans_toAffineEquiv]
@[simp] theorem image_symm_image : (W.image e E hE).image e.symm E.symm (by simp [hE]) = W := by
  rw [image_image]; simp

/-- Transporting a wall back to its original coordinates and forward again recovers it. -/
@[simp] theorem image_image_symm (W' : DirectedWall (d := d') h' H') :
    (W'.image e.symm E.symm (by simp [hE])).image e E hE = W' := by
  simpa using W'.image_symm_image e.symm E.symm (by simp [hE])

variable {W} in
/-- Affine transport preserves full hyperplanes. -/
theorem IsFullHyperplane.image (hW : W.IsFullHyperplane) : (W.image e E hE).IsFullHyperplane :=
  let ⟨_, hb⟩ := W.isFullHyperplane_iff.mp hW
  (isFullHyperplane_iff _).mpr ⟨_, W.image_support_eq_hyperplane e E hE hb⟩
/-- Affine transport preserves and reflects full hyperplanes. -/
@[simp] theorem isFullHyperplane_image_iff :
    (W.image e E hE).IsFullHyperplane ↔ W.IsFullHyperplane :=
  ⟨fun hW => by simpa only [image_symm_image] using hW.image e.symm E.symm (by simp [hE]),
    fun hW => hW.image e E hE⟩

end DirectedWall
end TauCeti
