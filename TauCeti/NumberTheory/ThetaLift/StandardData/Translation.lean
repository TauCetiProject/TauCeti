/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix
import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
import TauCeti.RepresentationTheory.Smooth.CompactSupport.MatrixReading

/-!
# Left translates of the standard row datum

Let `O` be an open compact subring of a topological ring `A`, `χ` a locally constant character of
`O`, and `Φ_s` the standard row datum of a `b × n` matrix `s` over `O`
(`Subring.standardRowSchwartzBruhat`): `Φ_s(x) = χ(det (s; x))⁻¹` on integral `a × n` matrices `x`,
and `0` on the others. The group `GL_a(O)` acts on such functions by translation on the left, and
`Φ_s` is an eigenfunction: `Φ_s(g⁻¹ x) = χ(det g) Φ_s(x)`.

## Main results

* `Subring.compactlySupportedRep_kroneckerHom_standardRowSchwartzBruhat`: the translation formula,
  with `g` acting on the entries of the matrices as `g ⊗ 1`.

## References

Adapted from the proof of `New.Exchange.pairWeil_stdRowDatum_eq_self` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the
subring is a product of local rings of integers; here it is any open compact subring.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Subring

variable {A C b a n : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Semifield C]
  [Fintype b] [Fintype a] [Fintype n] [DecidableEq b] [DecidableEq a] [DecidableEq n]
  (O : Subring A) (hO : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A)) (χ : MulChar O C)
  (hχ : IsLocallyConstant χ) (σ : b ⊕ a ≃ n) (s : Matrix b n O)

/-- **Left translates of the standard row datum.** For `g ∈ GL_a(O)`, the translate
`x ↦ Φ_s(g⁻¹ x)` of the standard row datum `Φ_s` of `s` is `χ(det g) Φ_s`. -/
theorem compactlySupportedRep_kroneckerHom_standardRowSchwartzBruhat (g : GL a O) :
    TauCeti.compactlySupportedRep C (GL (a × n) A) (a × n → A) C
        (kroneckerHom (GeneralLinearGroup.map O.subtype g, 1))
        (O.standardRowSchwartzBruhat hO hOc χ hχ σ s) =
      χ (g : Matrix a a O).det • O.standardRowSchwartzBruhat hO hOc χ hχ σ s := by
  refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
  -- on matrices, the inverse of `g ⊗ 1` is multiplication by `g⁻¹` on the left
  have hact : (Matrix.of fun i j ↦
      ((kroneckerHom (GeneralLinearGroup.map O.subtype g, (1 : GL n A)))⁻¹ • x) (i, σ j)) =
        ((g⁻¹ : GL a O) : Matrix a a O).map Subtype.val * Matrix.of fun i j ↦ x (i, σ j) := by
    have h := TauCeti.kroneckerHom_smul_matrixReadingHomeomorph (.refl a) σ
      (GeneralLinearGroup.map O.subtype g⁻¹) 1
      ((TauCeti.matrixReadingHomeomorph (.refl a) σ).symm x)
    rw [Homeomorph.apply_symm_apply, ← Homeomorph.symm_apply_eq,
      TauCeti.matrixReadingHomeomorph_symm_apply, TauCeti.matrixReadingHomeomorph_symm_apply] at h
    rw [← map_inv, Prod.inv_mk, inv_one, ← map_inv]
    simpa only [map_one, Units.val_one, transpose_one, Matrix.mul_one, Equiv.refl_apply,
      Equiv.refl_symm, GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply,
      GeneralLinearGroup.val_map_apply, Subring.coe_subtype] using h
  have hdet : χ ((g⁻¹ : GL a O) : Matrix a a O).det = (χ (g : Matrix a a O).det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, map_one]
  have hframe := O.standardRowDatum_mul_mul χ (s.submatrix id σ) (P := 1) (P' := 1) (mul_one 1)
    (G := ((g⁻¹ : GL a O) : Matrix a a O)) (G' := g) (by simp) (by simp)
    (Matrix.of fun i j ↦ x (i, σ j))
  simp only [Matrix.mul_one, Matrix.map_one (Subtype.val : O → A) rfl rfl, det_fromBlocks_zero₂₁,
    det_one, one_mul, hdet, inv_inv] at hframe
  rw [TauCeti.compactlySupportedRep_apply_coe, standardRowSchwartzBruhat_apply, hact, hframe]
  exact congrArg _ (O.standardRowSchwartzBruhat_apply hO hOc χ hχ σ s x).symm

end Subring
