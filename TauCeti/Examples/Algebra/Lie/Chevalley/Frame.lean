/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Frame.Components
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
import TauCeti.LinearAlgebra.RootSystem.RankTwo
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation

/-!
# Checks for the comparison with a numbered Chevalley frame

In type B₂ the two off-diagonal brackets distinguish the root-row convention from
the convention in the Serre presentation. An integral coordinate check exercises the first
cocharacter of `GL₂`, and a rational check shows that the full frame of a root-free datum lies
entirely in its central coordinate.
-/

namespace TauCeti.Examples

open DynkinType RootPairing.ChevalleyLieAlgebra
open scoped TensorProduct

noncomputable section

private abbrev t : DynkinType := B 2

-- The H-row Serre matrix of B₂ puts the off-diagonal entries in the order −1, −2.
example :
    ((B 2).cartanMatrix).transpose = !![(2 : ℤ), -1; -2, 2] := by
  rw [DynkinType.cartanMatrix_B_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

section Brackets

open _root_.LieAlgebra
open IsChevalleySystem

private theorem validB₂ : t.Valid := by decide

local notation "P" => t.simplyConnectedRootDatum validB₂
local notation "e" => t.rootEquiv validB₂
local notation "h" => t.pairingIn_rootEquiv validB₂
local notation "hx" => t.isChevalleySystem_chevalleySystem validB₂
local notation "C" => IsChevalleySystem.chevalleyConstants hx P e h
local notation "L" => t.lieAlgebra validB₂

open Classical in
private def b : (IsKilling.rootSystem (t.cartanSubalgebra validB₂)).Base :=
  (t.rationalBase validB₂).map (t.rationalRootSystemEquiv validB₂)

private def projectBracket (i j : Fin t.rank) : L :=
  (IsChevalleySystem.fullFrameEquiv hx P e h b
    ⁅(1 : ℚ) ⊗ₜ[ℤ] cartan C (RootPairing.coroot P (t.simpleIndex validB₂ j)),
      (1 : ℚ) ⊗ₜ[ℤ] root C (t.simpleIndex validB₂ i)⁆).2

private theorem projectBracket_eq (i j : Fin t.rank) :
    projectBracket i j = t.cartanMatrix i j • (t.lieBasis validB₂).e i := by
  rw [projectBracket, LieEquiv.map_lie]
  simp only [fullFrameEquiv_tmul_cartan_coroot, fullFrameEquiv_tmul_root, one_smul,
    LieAlgebra.Prod.bracket_apply, extendRootFamily_rootEquiv, chevalleySystem_simpleIndex]
  rw [rootEquiv_simpleIndex, (t.lieBasis validB₂).coroot_eq_h']
  exact t.lie_lieBasis_h_e validB₂ i j

-- Reading the projected bracket back in the Serre presentation preserves the raising number.
example (i j : Fin t.rank) :
    (t.serreLiftEquiv validB₂).symm (projectBracket i j) =
      t.cartanMatrix i j • serreE ℚ t.cartanMatrix.transpose i := by
  rw [projectBracket_eq, map_zsmul, serreLiftEquiv_symm_lieBasis_e]

private def long : Fin t.rank := ⟨0, by decide⟩
private def short : Fin t.rank := ⟨1, by decide⟩

example : projectBracket long short = (-2 : ℤ) • (t.lieBasis validB₂).e long := by
  rw [projectBracket_eq, DynkinType.cartanMatrix_B_two_eq]
  rfl

example : projectBracket short long = (-1 : ℤ) • (t.lieBasis validB₂).e short := by
  rw [projectBracket_eq, DynkinType.cartanMatrix_B_two_eq]
  rfl

end Brackets

/-- The inverse integral coordinates retain the first cocharacter of GL₂. -/
public theorem glTwo_frameBasis_repr_firstCocharacter :
    let b := GeneralLinear.diagonalRootBase.{0} 1
    let c := b.chevalleyConstants
    (frameBasis c b.geckFrameEquiv (Pi.basisFun ℤ (ULift (Fin 2)))).repr
      (frameLatticeEquiv c b.geckFrameEquiv (cartan c (Pi.single (ULift.up 0) 1)))
      (.inl (ULift.up 0)) = 1 := by
  simp

-- A root-free datum retains its whole toral algebra in the central coordinate.
example {P : RootPairing Empty ℤ ℤ ℤ} [P.IsReduced] (b : P.Base)
    (x : ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra b.chevalleyConstants) :
    b.geckFrameEquiv.symm ((b.geckFrameEquiv x).1, 0) = x := by
  have h : (b.geckFrameEquiv x).2 = 0 := funext fun i ↦ isEmptyElim i
  have hp : ((b.geckFrameEquiv x).1, 0) = b.geckFrameEquiv x := Prod.ext rfl h.symm
  rw [hp, LieEquiv.symm_apply_apply]

end

end TauCeti.Examples
