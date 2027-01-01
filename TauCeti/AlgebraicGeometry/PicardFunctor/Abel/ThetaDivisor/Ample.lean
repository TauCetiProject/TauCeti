/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Translation.Stabilizer
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor.OfClass
import TauCeti.AlgebraicGeometry.AbelianVariety.EffectiveDivisor
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus.Stabilizer
import TauCeti.AlgebraicGeometry.RationalPoint.Image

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

open _root_.AlgebraicGeometry GroupScheme

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] {d : ℕ}

/-- **Translates of `W_d` have trivial stabilizer.** Let `X` be a curve of genus `g` over `k`, let
`d < g`, and let `K` be an algebraically closed extension of `k`. Only the unit point of the
Jacobian over `K` translates the locus `W_d - x` to itself. -/
theorem translationStabilizer_effectivePicardLocusTranslate_eq_bot (hd : d < X.genus k)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    translationStabilizer (G := ((jacobian (X ↘ Spec (.of k))).baseChange K).toOver)
      ((effectivePicardLocusTranslate x (jacobianRepresentableBy (X ↘ Spec (.of k)))).comap
        ((jacobian (X ↘ Spec (.of k))).baseChangeπ K)).support = ⊥ := by
  let A := jacobian (X ↘ Spec (.of k))
  let I := effectivePicardLocusTranslate x (jacobianRepresentableBy (X ↘ Spec (.of k)))
  let e := A.baseChangePointMulEquiv K (𝟙_ (Over (Spec (.of K))))
  have hmem (y : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange K).toOver) :
      (∃ p : Spec (.of K) ⟶ I.subscheme, p ≫ I.subschemeι = (e y).left) ↔
        Over.pointValue y ∈ (I.comap (A.baseChangeπ K)).support := by
    have hy : (e y).left = y.left ≫ A.baseChangeπ K := Over.homMulEquivOfIsPullback_apply_left ..
    refine (iff_of_eq (congrArg (fun q : Spec (.of K) ⟶ A.toScheme ↦
      ∃ p : Spec (.of K) ⟶ I.subscheme, p ≫ I.subschemeι = q) hy)).trans
        ((I.subschemeι.exists_comp_eq_iff_mem_range _).trans ?_)
    rw [I.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact Iff.rfl
  refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha ↦ ?_
  have ha' := (mem_translationStabilizer_iff_forall_pointValue
    (I.comap (A.baseChangeπ K)).support.isClosed).mp ha
  refine e.map_eq_one_iff.mp
    (eq_one_of_forall_exists_comp_subschemeι_effectivePicardLocusTranslate x _
      (jacobianRepresentableBy_homEquiv_mul _) hd (e a) fun b hb ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [← map_mul]
  exact (hmem _).mpr ((ha' y).mpr ((hmem y).mp hb))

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
