/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude Code
-/
module

public import TauCeti.Geometry.Toric.Algebraic.IntegralAffine
public import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# The integral coordinate swap on the plane

Swapping the two integral coordinates reverses orientation. This gives a test of how
affine transport acts on wall normals, labels and path products.

Adapted from Mei at commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
See `DirectedDiagram/AffineTransport.lean` for the source paths.
-/

public noncomputable section
namespace TauCeti.Toric

local notation "h₂" => isIntegralLattice_castAddHom.prod isIntegralLattice_castAddHom

/-- The coordinate swap `(x, y) ↦ (y, x)` on `ℤ² ⊆ ℝ²` as an integral affine equivalence. -/
def planeSwapEquiv :
    IntegralAffineEquiv h₂ h₂ :=
  Toric.IntegralAffineEquiv.ofLatticeEquiv h₂ h₂ AddEquiv.prodComm
@[simp] theorem planeSwapEquiv_apply (x : ℝ × ℝ) : planeSwapEquiv x = x.swap := by
  have hext : (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ) =
      (h₂).extend ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))
        AddEquiv.prodComm.toAddMonoidHom :=
    (h₂).eq_extend (g := (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)) fun _ => Prod.ext rfl rfl
  simpa [planeSwapEquiv, Prod.swap] using
    (congrArg (fun g : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ => g x) hext).symm
@[simp] theorem planeSwapEquiv_latticeEquiv : planeSwapEquiv.latticeEquiv = AddEquiv.prodComm :=
  by simp [planeSwapEquiv]

/-- The linear part of the plane coordinate swap exchanges the two coordinates. -/
@[simp] theorem planeSwapEquiv_linear_apply (x : ℝ × ℝ) :
    planeSwapEquiv.toAffineEquiv.linear x = x.swap := by
  simpa using (planeSwapEquiv.toAffineEquiv.map_vadd 0 x).symm.trans (planeSwapEquiv_apply _)

/-- The plane coordinate swap reverses orientation: its linear part has determinant `-1`. -/
theorem det_planeSwapEquiv :
    LinearMap.det (planeSwapEquiv.toAffineEquiv.linear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -1 := by
  rw [LinearMap.det_finTwoProd]
  simp

end TauCeti.Toric
