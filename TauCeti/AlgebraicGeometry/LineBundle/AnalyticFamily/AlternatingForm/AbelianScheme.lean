/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Tensor

/-!
# The forms of line bundles on a complex abelian scheme

For an abelian scheme `A` over `Spec ℂ` with period lattice `Λ`, this file states the properties of
the integral form `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm` of a line bundle on `A`:
it is additive in tensor products, it is compatible with pull-back along homomorphisms, the
inversion of `A` does not change it, and for an ample line bundle it is a Riemann form for the
complex torus `ℂᵍ / Λ`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_tensorObj`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_dual`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_tensorPow`: additivity.
* `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_pullback`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_pullback_inv`: pull-backs.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isRiemannForm_lineBundleForm`: positivity;
  `TauCeti.AlgebraicGeometry.AbelianScheme.lineBundleForm_ne_zero`: the form of an ample line bundle
  is not zero in positive relative dimension.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §§1–3.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable (A : AbelianScheme (Spec (.of ℂ)))

/-- The form of a tensor product of line bundles on a complex abelian scheme is the sum of their
forms. -/
@[simp]
theorem lineBundleForm_tensorObj (M N : A.toOver.left.Modules)
    [SheafOfModules.isInvertible A.toOver.left M] [SheafOfModules.isInvertible A.toOver.left N] :
    A.lineBundleForm (M ⊗ N) = A.lineBundleForm M + A.lineBundleForm N := by
  simp only [lineBundleForm_def]
  exact A.isUniformization_uniformization.lineBundleForm_tensorObj _ M N

/-- The form of a tensor power of a line bundle on a complex abelian scheme is the multiple of its
form. -/
@[simp]
theorem lineBundleForm_tensorPow (M : A.toOver.left.Modules)
    [SheafOfModules.isInvertible A.toOver.left M] (n : ℕ) :
    A.lineBundleForm (TauCeti.tensorPow M n) = n • A.lineBundleForm M := by
  simp only [lineBundleForm_def]
  exact A.isUniformization_uniformization.lineBundleForm_tensorPow _ M n

/-- The form of the dual of a line bundle on a complex abelian scheme is the negative of its
form. -/
@[simp]
theorem lineBundleForm_dual (M : A.toOver.left.Modules)
    [SheafOfModules.isInvertible A.toOver.left M] :
    haveI : SheafOfModules.isInvertible A.toOver.left (_root_.SheafOfModules.dual M) :=
      SheafOfModules.IsInvertible.dual M
    A.lineBundleForm (_root_.SheafOfModules.dual M) = -A.lineBundleForm M :=
  haveI : SheafOfModules.isInvertible A.toOver.left (_root_.SheafOfModules.dual M) :=
    SheafOfModules.IsInvertible.dual M
  (A.lineBundleForm_def _).trans <|
    (A.isUniformization_uniformization.lineBundleForm_dual _ M).trans
      (congrArg Neg.neg (A.lineBundleForm_def M).symm)

variable {A} in
/-- **The form of the pull-back of a line bundle** along a homomorphism of complex abelian schemes
is the pull-back of its form along the map of period lattices. -/
theorem lineBundleForm_pullback {B : AbelianScheme (Spec (.of ℂ))} (f : A ⟶ B)
    (N : B.toOver.left.Modules) [SheafOfModules.isInvertible B.toOver.left N] :
    A.lineBundleForm ((Scheme.Modules.pullback (toOverHom f).left).obj N) =
      (B.lineBundleForm N).compl₁₂ (periodLatticeMap f) (periodLatticeMap f) := by
  simp only [lineBundleForm_def]
  exact A.isUniformization_uniformization.lineBundleForm_pullback B.isUniformization_uniformization
    _ _ (toOverHom f) N (coe_periodLatticeMap_apply f)

/-- The pull-back of a line bundle along the inversion of a complex abelian scheme has the same
form. -/
@[simp]
theorem lineBundleForm_pullback_inv (N : A.toOver.left.Modules)
    [SheafOfModules.isInvertible A.toOver.left N] :
    A.lineBundleForm ((Scheme.Modules.pullback ι[A.toOver].left).obj N) = A.lineBundleForm N := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  simp only [lineBundleForm_def]
  exact A.isUniformization_uniformization.lineBundleForm_pullback_inv _ N

/-- **The form of an ample line bundle on a complex abelian scheme is a Riemann form** for the
complex torus `ℂᵍ / Λ`, where `Λ` is the period lattice. -/
theorem isRiemannForm_lineBundleForm {N : InvertibleSheaf A.toOver.left}
    (hN : (LineBundleClass.mk N).IsAmple) :
    (ComplexTorus.almostComplexStructure A.periodLattice).IsRiemannForm
      (A.lineBundleForm N.obj) := by
  have : IsProper A.toOver.hom := A.toAbelianVariety.isProper
  have : GeometricallyIntegral A.toOver.hom := A.toAbelianVariety.geometricallyIntegral
  rw [lineBundleForm_def]
  exact A.isUniformization_uniformization.isRiemannForm_lineBundleForm_of_isAmple _ hN

/-- In positive relative dimension, the form of an ample line bundle is not zero. In particular the
structure sheaf, whose form is zero, is not ample. -/
theorem lineBundleForm_ne_zero {N : InvertibleSheaf A.toOver.left}
    (hN : (LineBundleClass.mk N).IsAmple)
    (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) ≠ 0) : A.lineBundleForm N.obj ≠ 0 := by
  refine fun h0 ↦ hA (A.periodLattice_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_))
  have hinj := (A.isRiemannForm_lineBundleForm hN).injective_neg
  rw [h0] at hinj
  exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := 0) (by simp))

end TauCeti.AlgebraicGeometry.AbelianScheme
