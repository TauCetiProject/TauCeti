/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Divisibility
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Quadratic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# Symmetric translates of a nondegenerate class on an abelian variety

Let `A` be an abelian variety over an algebraically closed field `K` and `c` a line-bundle class on
`A` for which the group `K(c)(K)` of the `K`-points `a` with `t_a^* c = c` is finite, for instance
an ample class (`TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`). This file proves
that some translate `t_b^* c` of `c` by a `K`-point `b` is symmetric, `[-1]^* t_b^* c = t_b^* c`
(`AbelianVariety.exists_pullback_inv_pullback_mulLeft_eq_of_finite_pairingKernel`).
Hence statements about ample line bundles which are insensitive to translation, such as the
vanishing of cohomology, reduce to symmetric ones.

By the theorem of the cube, `[-1]^* c` and `c` have the same Mumford class, so `[-1]^* c · c⁻¹` is
translation-invariant and, as `K(c)(K)` is finite, equal to `t_a^* c · c⁻¹` for some `K`-point `a`.
Then `[-1]^* t_b^* c = t_{a - b}^* c`, which is `t_b^* c` when `2 b = a`.

## References

* D. Mumford, *Abelian Varieties*, §6 and §8.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **A nondegenerate class on an abelian variety has a symmetric translate.** Let `c` be a
line-bundle class on an abelian variety over an algebraically closed field `K` such that only
finitely many `K`-points `a` satisfy `t_a^* c = c`, for instance an ample class. Then
`[-1]^* t_b^* c = t_b^* c` for some `K`-point `b`. -/
theorem exists_pullback_inv_pullback_mulLeft_eq_of_finite_pairingKernel (A : AbelianVariety K)
    (c : LineBundleClass A.toScheme)
    [Finite (pairingKernel (G := A.toOver) c (𝟙_ (Over (Spec (.of K)))))] :
    ∃ b : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      pullback ι[A.toOver].left (pullback (TauCeti.MonObj.mulLeft b).left c) =
        pullback (TauCeti.MonObj.mulLeft b).left c := by
  -- By the theorem of the cube, `[-1]^* c` and `c` have the same Mumford class.
  have hker : pullback ι[A.toOver].left c / c ∈ (GroupScheme.mumfordClass A.toOver).ker := by
    rw [← GroupScheme.MumfordQuotient.mk_eq_mk_iff_div_mem]
    simpa [Hom.inv_def] using GroupScheme.MumfordQuotient.pullback_zsmul_mk_of_cubeClass_eq_one
      (G := CommGrp.mk A.toOver) (cubeClass_eq_one c) (𝟙 _) (-1)
  -- So `[-1]^* c` is a translate `t_a^* c`, and `a` is the square of a point `b`.
  obtain ⟨a, ha⟩ := GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass c hker
  rw [pairing_toUnit_comp_id_of_subsingleton, leftTranslation_hom, div_eq_mul_inv] at ha
  obtain ⟨b, rfl⟩ := A.exists_pow_eq_of_ne_zero two_ne_zero a
  refine ⟨b, ?_⟩
  -- The inversion turns the translation by `b` into the translation by `b⁻¹`.
  have hι : ι[A.toOver] ≫ TauCeti.MonObj.mulLeft b =
      TauCeti.MonObj.mulLeft b⁻¹ ≫ ι[A.toOver] := by
    rw [TauCeti.MonObj.mulLeft_comp, ← Hom.inv_def, inv_inv]
  have hcomm : pullback ι[A.toOver].left (pullback (TauCeti.MonObj.mulLeft b).left c) =
      pullback (TauCeti.MonObj.mulLeft b⁻¹).left (pullback ι[A.toOver].left c) := by
    simp only [pullback_comp, ← Over.comp_left, hι]
  rw [hcomm, ← mul_right_cancel ha, pullback_comp, ← Over.comp_left,
    TauCeti.MonObj.mulLeft_comp_mulLeft]
  simp [pow_two]

end TauCeti.AlgebraicGeometry.AbelianVariety
