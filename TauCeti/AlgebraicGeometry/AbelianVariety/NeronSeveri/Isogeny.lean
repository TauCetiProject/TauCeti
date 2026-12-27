/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Quadratic
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# Isogeny pullback and the Néron–Severi group

A line bundle on an abelian variety whose pullback along an isogeny is trivial lies
in `Pic⁰`. The factorization of multiplication by the isogeny degree and torsion freeness
of the Néron–Severi group give the criterion used to test Picard-zero membership on fibres.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj TauCeti.GroupScheme

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-- A line-bundle class killed by pullback along an isogeny lies in `Pic⁰`. -/
theorem mem_picZero_of_isIsogeny_of_pullback_eq_one {K : Type u} [Field K]
    {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f) {c : LineBundleClass B.toScheme}
    (hc : LineBundleClass.pullback (Hom.toSchemeHom f) c = 1) : c ∈ B.picZero := by
  obtain ⟨g, -, hgf⟩ := hf.exists_comp_eq_mulBy_deg
  let n : ℤ := deg f
  have hn : n ≠ 0 := Int.natCast_ne_zero.mpr (deg_pos hf).ne'
  have hmul : LineBundleClass.pullback (Hom.toSchemeHom (mulBy B n)) c = 1 := by
    rw [← hgf, Hom.toSchemeHom_comp, ← LineBundleClass.pullback_comp, hc,
      LineBundleClass.pullback_one]
  let C := CommGrp.mk B.toOver
  have he : (n • 𝟙 C).hom.hom.hom = Hom.toOverHom (mulBy B n) := by
    rw [CommGrp.zsmul_hom_hom_hom, CommGrp.id_hom, Grp.id_hom_hom,
      ← comp_toOverHom_mulBy (𝟙 B.toOver) n, Category.id_comp]
  have hpow := MumfordQuotient.pullback_zsmul_mk_of_cubeClass_eq_one
    (LineBundleClass.cubeClass_eq_one c) (𝟙 C) n
  rw [MumfordQuotient.pullback_mk, he, hmul, map_one] at hpow
  -- Identify the quotient map on classes with the native Néron–Severi representative.
  change (1 : B.NeronSeveri) =
    MumfordQuotient.pullback (𝟙 B.toOver) (MumfordQuotient.mk c) ^ (n ^ 2) at hpow
  rw [MumfordQuotient.pullback_id, MonoidHom.id_apply] at hpow
  -- Apply torsion freeness to the power of the original quotient class.
  change (1 : B.NeronSeveri) = (MumfordQuotient.mk c) ^ (n ^ 2) at hpow
  exact MumfordQuotient.mk_eq_one_iff.mp
    ((IsMulTorsionFree.zpow_eq_one_iff_left (pow_ne_zero 2 hn)).mp hpow.symm)

end TauCeti.AlgebraicGeometry.AbelianVariety
