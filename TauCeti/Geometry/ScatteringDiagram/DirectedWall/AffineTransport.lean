/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Toric.Algebraic.IntegralAffine.PlaneSwap
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.CoordinateChange

/-!
# Affine transport of directed walls

Compatible integral affine equivalences and algebraic coordinate changes transport directed affine
walls: supports move by `e`, normals by `m ∘ T_Λ⁻¹`, primitive rays by `T_Γ`, and labels by the
induced completed BCH group isomorphism. Signed velocities transform by the linear part.
The equivalence preserves and reflects both incoming and outgoing walls.

In `swap_ofAffineHyperplane_fst`, the plane coordinate swap carries the hyperplane `{x = 0}`
with normal `e₁*` to `{y = 0}` with normal `e₂*`, preserving the ray and label.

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
        rw [Toric.IntegralAffineEquiv.coe_toContinuousAffineEquiv]; rfl
      rw [← himg, ← AffineSubspace.map_span, AffineSubspace.map_direction]; rfl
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
  rw [incoming_iff, incoming_iff, image_support, geometricDirection_image, ← mem_recessionCone,
    ← mem_recessionCone]
  exact e.toAffineEquiv.linear_mem_recessionCone_image W.support (i (ρ W.ray.generator))
/-- Affine transport preserves and reflects outgoing walls. -/
@[simp] theorem outgoing_image_iff : (W.image e E hE).Outgoing ↔ W.Outgoing := by
  have hnot (W' : DirectedWall (d := d') h' H') : W'.Outgoing ↔ ¬ W'.Incoming := by
    rw [outgoing_iff, incoming_iff]; push Not; rfl
  have hnot₀ : W.Outgoing ↔ ¬ W.Incoming := by rw [outgoing_iff, incoming_iff]; push Not; rfl
  rw [hnot, hnot₀, incoming_image_iff]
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

end DirectedWall

namespace DirectedWall
variable {Γ R L : Type*} [AddCommGroup Γ] [DecidableEq Γ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {ρ : Γ →+ ℤ × ℤ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {H : DirectedWallSpaces ρ ℒ}
open Toric
local notation "h₂" => isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom

/-- The determinant `-1` swap carries `{x = 0}` with normal `e₁*` to `{y = 0}` with normal `e₂*`,
preserving its ray and label without inversion. -/
theorem swap_ofAffineHyperplane_fst (w : SupportedRay d)
    (hw : AddMonoidHom.fst ℤ ℤ (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w (AddMonoidHom.fst ℤ ℤ)) :
    let W := (DirectedWall.ofAffineHyperplane h₂ H (AddMonoidHom.fst ℤ ℤ)
      (by intro hz; exact one_ne_zero (DFunLike.congr_fun hz (1, 0) : (1 : ℤ) = 0)) 0 w hw g).image
      planeSwapEquiv (DirectedWallSpaces.CoordinateChange.ofTangentEquiv d H AddEquiv.prodComm)
      (by simp)
    W.normal = AddMonoidHom.snd ℤ ℤ ∧ W.support = {x | x.2 = 0} ∧ W.ray = w ∧ W.label = g := by
  refine ⟨by ext x; simp, ?_, by apply SupportedRay.ext; simp, by simp⟩
  ext x
  simp only [DirectedWall.image_support, DirectedWall.ofAffineHyperplane_support,
    (h₂).realCharacter_fst, LinearMap.fst_apply,
    Set.mem_image, Set.mem_ofPred_eq, planeSwapEquiv_apply]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx => ⟨x.swap, hx, Prod.swap_swap x⟩⟩

end DirectedWall
end TauCeti
