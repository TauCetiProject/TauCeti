/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic

/-!
# Comparing finite-order transport after mapping admissible paths

Paths in the target can be compared on the image of the source after shifting their
endpoints by paths with trivial product.
-/

public section

open CategoryTheory TauCeti.WallComplement

namespace TauCeti.DirectedDiagram

variable {Γ Γ' Λ Λ' R V V' L L' ι κ : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [DecidableEq Γ] [DecidableEq Γ'] [AddCommGroup Λ] [AddCommGroup Λ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'}
  {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}

/-- Two consistent targets have equal transport if simultaneous shifts of matched endpoints
into the images of two path maps preserve the products, and the mapped products agree. -/
theorem levelTransportEquiv_of_mapPath {D : DirectedDiagram (d := d) h H ι}
    {F : DirectedDiagram (d := d) h H κ} {a k : ℕ}
    {D' : DirectedDiagram (d := d') h' H' ι} {F' : DirectedDiagram (d := d') h' H' κ}
    (P : WallComplement (D.levelSupport a) ⥤q WallComplement (D'.levelSupport k))
    (Q : WallComplement (F.levelSupport a) ⥤q WallComplement (F'.levelSupport k))
    (hD : D'.IsLevelConsistent k) (hF : F'.IsLevelConsistent k)
    (shift : ∀ (x : WallComplement (D'.levelSupport k)) (x' : WallComplement (F'.levelSupport k)),
      x.val = x'.val → ∃ (u : WallComplement (D.levelSupport a))
        (v : WallComplement (F.levelSupport a)) (p : AdmissiblePLPath x (P.obj u))
        (q : AdmissiblePLPath x' (Q.obj v)), u.val = v.val ∧ D'.levelPathProduct k p = 1 ∧
          F'.levelPathProduct k q = 1)
    (agree : ∀ ⦃u v : WallComplement (D.levelSupport a)⦄
      ⦃u' v' : WallComplement (F.levelSupport a)⦄ (p : AdmissiblePLPath u v)
      (q : AdmissiblePLPath u' v'), u.val = u'.val → v.val = v'.val →
        D'.levelPathProduct k (P.mapPath p) = F'.levelPathProduct k (Q.mapPath q)) :
    D'.LevelTransportEquiv F' k := by
  refine (D'.levelTransportEquiv_iff F' k).mpr fun x y x' y' p q hx hy => ?_
  obtain ⟨ux, vx, px, qx, huvx, hpx, hqx⟩ := shift x x' hx
  obtain ⟨uy, vy, py, qy, huvy, hpy, hqy⟩ := shift y y' hy
  obtain ⟨rD⟩ := D.exists_levelPath a ux uy
  obtain ⟨rF⟩ := F.exists_levelPath a vx vy
  have h1 := hD.levelPathProduct_eq ((px.reverse.comp p).comp py) (P.mapPath rD)
  have h2 := hF.levelPathProduct_eq ((qx.reverse.comp q).comp qy) (Q.mapPath rF)
  simpa only [levelPathProduct_comp, levelPathProduct_reverse, hpx, hpy, hqx, hqy,
    inv_one, mul_one, one_mul] using h1.trans ((agree rD rF huvx huvy).trans h2.symm)

end TauCeti.DirectedDiagram
