/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.RationalEndomorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.Degree

/-!
# Endomorphisms of projective Weierstrass models over the rationals

The abelian variety of an elliptic Weierstrass curve over `ℚ` has endomorphism ring `ℤ`.
A nonzero endomorphism is dominant and fixes the origin, so it corresponds to a native
isogeny. The comparison with multiplication on the projective model carries the integer
description of the isogeny to the endomorphism of the abelian variety.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AbelianVariety.Hom

namespace WeierstrassCurve

open AbelianVariety in
/-- Transporting multiplication on the abelian variety of a Weierstrass curve to the underlying
projective model gives multiplication on that model. -/
theorem toOverHom_mulBy_toAbelianVariety {K : Type*} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℤ) :
    (eqToHom W.toAbelianVariety_toOver.symm ≫ Hom.toOverHom (W.toAbelianVariety.mulBy n) ≫
      eqToHom W.toAbelianVariety_toOver).left = W.projModelMulBy n := by
  rw [← Category.assoc, comp_toOverHom_mulBy, GrpObj.zpow_comp, eqToHom_trans, eqToHom_refl]
  simpa only [Over.id_left, Category.id_comp] using
    (W.comp_projModelMulBy (𝟙 (Over.mk W.projModelOver)) n).symm

open AbelianVariety TauCeti.Isogeny in
/-- Every endomorphism of the abelian variety of an elliptic Weierstrass curve over `ℚ` is
multiplication by a unique integer. -/
theorem intCast_bijective_end_toAbelianVariety (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Function.Bijective (Int.castRingHom W.toAbelianVariety.End) := by
  have hdim := W.dim_toAbelianVariety
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, fun f => ?_⟩
  · intro n hn
    by_contra hne
    apply mulBy_ne_one (A := W.toAbelianVariety) (by rw [hdim]; decide) (Int.cast_ne_zero.mpr hne)
    simpa only [Int.coe_castRingHom, AbelianVariety.End.toHom_intCast,
      AbelianVariety.End.toHom_zero, ← mulBy_eq_zpow] using congrArg AbelianVariety.End.toHom hn
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, map_zero _⟩
  -- A nonzero endomorphism gives a dominant pointed map of projective models.
  have : Surjective (AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom f)).left :=
    (isSimple_of_dim_eq_one hdim).surjective_of_ne_one (fun h => hf
      (AbelianVariety.End.toHom_injective (h.trans AbelianVariety.End.toHom_zero.symm)))
  let e := eqToIso W.toAbelianVariety_toOver
  let g := e.inv ≫ AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom f) ≫ e.hom
  have : IsDominant g.left := by
    dsimp only [g, Over.comp_left]
    infer_instance
  have : g.left.IsOver (Spec (.of ℚ)) := ⟨g.w⟩
  let g' : W.projModelCurve ⟶ W.projModelCurve := ⟨g.left⟩
  have hzero : W.projModelZero ≫ g'.hom = W.projModelZero := by
    have : IsMonHom g := by
      simp only [g, e, eqToIso.hom, eqToIso.inv]
      infer_instance
    have h := IsMonHom.one_hom g
    simpa only [g', one_projModelOver_left, Over.comp_left] using congrArg Over.Hom.left h
  let φ := equivProjModelHom.symm ⟨g', hzero⟩
  have hφ : φ.toProjModelHom = g' := by
    rw [← coe_equivProjModelHom_apply, Equiv.apply_symm_apply]
  -- Read off the integer on the native isogeny and transport multiplication back.
  obtain ⟨n, hn⟩ :=
    (TauCeti.Isogeny.Hom.intCast_bijective_rat W.toAffine).surjective (Hom.ofIsogeny φ)
  have hn0 : n ≠ 0 := by rintro rfl; exact Hom.ofIsogeny_ne_zero φ (hn.symm.trans (map_zero _))
  have hφn : mulByIntIsogenyOfNeZero W.toAffine hn0 = φ := by
    apply Hom.ofIsogeny_injective
    rw [ofIsogeny_mulByIntIsogeny, ← TauCeti.Isogeny.Hom.one_def, zsmul_one]
    exact hn
  have hg : g.left = W.projModelMulBy n := by
    calc
      g.left = φ.toProjModelHom.hom := congrArg (·.hom) hφ.symm
      _ = W.projModelMulBy n := hφn ▸ toProjModelHom_mulByIntIsogenyOfNeZero hn0
  refine ⟨n, AbelianVariety.End.toHom_injective (AbelianVariety.Hom.toOverHom_injective ?_)⟩
  rw [Int.coe_castRingHom, AbelianVariety.End.toHom_intCast, ← mulBy_eq_zpow]
  have htransport : e.inv ≫ AbelianVariety.Hom.toOverHom (W.toAbelianVariety.mulBy n) ≫ e.hom = g :=
    Over.OverMorphism.ext ((W.toOverHom_mulBy_toAbelianVariety n).trans hg.symm)
  simpa [g, Category.assoc] using congrArg (fun u => e.hom ≫ u ≫ e.inv) htransport

end WeierstrassCurve
