/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-!
# Cartier image ideals and fibres of the Abel map

The dual of an effective Cartier ideal sheaf has the same relative Picard class as `L`
exactly when the ideal is cut out by a map into `L` from a line bundle pulled back from the
base. For a relative effective Cartier divisor, this characterizes the fibre of the Abel
map over the class of `L`.

## References

* A. Delaval, J. Xu and S. Xu,
  [Jacobian Challenge: Recovering normalized Picard classes][ZeroScheme].

[ZeroScheme]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ZeroScheme.lean
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} {f : X ⟶ S} {T : Over S}

/-- The dual of an effective Cartier ideal `I` has the same relative Picard class as `L`
exactly when a map into `L` from a line bundle pulled back from the base cuts out `I`. -/
theorem relativePicardPresheaf_mk_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq
    (L : InvertibleSheaf (pullback T.hom f))
    {I : (pullback T.hom f).IdealSheafData} (hI : I.IsEffectiveCartier) :
    (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) =
      QuotientGroup.mk (LineBundleClass.mk hI.toInvertibleSheaf.dual) ↔
    ∃ (N : InvertibleSheaf T.left)
      (ψ : ((InvertibleSheaf.pullback (pullback.fst T.hom f)).obj N).obj ⟶ L.obj),
      (InvertibleSheaf.twistedToUnit _ L ψ).imageIdealSheaf = I := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := QuotientGroup.eq_iff_div_mem.mp h
    obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective a
    have hc : LineBundleClass.mk
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback (pullback.fst T.hom f)).obj N)
          L.dual) = LineBundleClass.mk hI.toInvertibleSheaf := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullbackHom_apply, ha]
      simpa only [← LineBundleClass.inv_mk, div_inv_eq_mul] using
        mul_inv_cancel_comm (LineBundleClass.mk L) (LineBundleClass.mk hI.toInvertibleSheaf)
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hc
    exact ⟨N, InvertibleSheaf.exists_imageIdealSheaf_twistedToUnit_eq_of_iso _ _
      (e ≪≫ eqToIso hI.toInvertibleSheaf_obj)⟩
  · rintro ⟨N, ψ, h⟩
    have e := InvertibleSheaf.isoTensorProductDualOfImageIdealSheaf ψ hI h
    have hclass := LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩
    rw [hclass, LineBundleClass.mk_tensorProduct, QuotientGroup.mk_mul,
      relativePicardPresheaf_mk_pullback_obj_eq_one f (op T), one_mul]

/-- The Abel image of `D` is the relative class of `L` exactly when a map into `L` from a
line bundle pulled back from the base cuts out `D`. -/
theorem abelMap_app_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq
    (L : InvertibleSheaf (pullback T.hom f))
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    (abelMap f).app (op T) (ULift.up D) =
      (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) ↔
    ∃ (N : InvertibleSheaf T.left)
      (ψ : ((InvertibleSheaf.pullback (pullback.fst T.hom f)).obj N).obj ⟶ L.obj),
      (InvertibleSheaf.twistedToUnit _ L ψ).imageIdealSheaf = D.val := by
  rw [abelMap_app_apply, divisorBundleClass_def, LineBundleClass.inv_mk]
  exact eq_comm.trans (relativePicardPresheaf_mk_eq_mk_iff_exists_imageIdealSheaf_twistedToUnit_eq L
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property).isEffectiveCartier)

end

end TauCeti.AlgebraicGeometry
