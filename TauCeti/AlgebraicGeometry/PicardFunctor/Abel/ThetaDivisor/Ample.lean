/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor.OfClass
import TauCeti.AlgebraicGeometry.AbelianVariety.EffectiveDivisor
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus.Stabilizer

/-!
# The theta divisor is ample

Let `X` be a smooth proper geometrically connected curve of genus `g > 0` over a field `k`. Every
translate to the Jacobian of the divisor `W_{g-1} ⊆ Pic^{g-1}_{X/k}` of effective classes is ample
(`TauCeti.AlgebraicGeometry.isAmple_effectivePicardLocusTranslate`). In particular the theta divisor
of a pointed curve is ample (`TauCeti.AlgebraicGeometry.isAmple_thetaDivisor`), and so is the theta
divisor of a class of degree one (`TauCeti.AlgebraicGeometry.isAmple_thetaDivisorOfClass`).

An effective divisor on an abelian variety is ample as soon as only finitely many geometric points
translate it to itself. For a translate of `W_d` with `d < g` only the unit point does
(`TauCeti.AlgebraicGeometry.translationStabilizer_effectivePicardLocusTranslate_eq_bot`).

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 6, Theorem 6.6.
* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] {d : ℕ}

/-- **Every translate of `W_{g-1}` to the Jacobian is ample**, for a smooth proper geometrically
connected curve of genus `g > 0` over a field. The translation is by an arbitrary section `x` of
`Pic^{g-1}_{X/k}`; no rational point of the curve is assumed. -/
theorem isAmple_effectivePicardLocusTranslate (hd : d + 1 = X.genus k)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d) :
    (LineBundleClass.mk (isEffectiveCartier_effectivePicardLocusTranslate hd x
      (jacobianRepresentableBy (X ↘ Spec (.of k)))).toInvertibleSheaf.dual).IsAmple := by
  rw [(jacobian (X ↘ Spec (.of k))).isAmple_iff_finite_translationStabilizer_baseChange
      (AlgebraicClosure k),
    translationStabilizer_effectivePicardLocusTranslate_eq_bot (by omega)]
  infer_instance

/-- **The theta divisor is ample** on the Jacobian of a pointed curve of positive genus. -/
theorem isAmple_thetaDivisor {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ X ↘ Spec (.of k) = 𝟙 _)
    (hg : 0 < X.genus k) :
    (LineBundleClass.mk
      (isEffectiveCartier_thetaDivisor k X hx₀ hg).toInvertibleSheaf.dual).IsAmple := by
  simpa only [thetaDivisor_def] using
    isAmple_effectivePicardLocusTranslate (d := X.genus k - 1) (by omega) _

/-- **The theta divisor of a class of degree one is ample** on the Jacobian of a curve of positive
genus. The class `α` need not be the class of a rational point, nor of a divisor on the curve. -/
theorem isAmple_thetaDivisorOfClass (hg : 0 < X.genus k)
    (α : (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) 1).toFunctor.obj
      (op (Over.mk (𝟙 (Spec (.of k)))))) :
    (LineBundleClass.mk
      (isEffectiveCartier_thetaDivisorOfClass k X α hg).toInvertibleSheaf.dual).IsAmple := by
  simpa only [thetaDivisorOfClass_def] using
    isAmple_effectivePicardLocusTranslate (d := X.genus k - 1) (by omega) _

end

end TauCeti.AlgebraicGeometry
