/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Basic
public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow

/-!
# Isomorphism classes of roots of a line bundle

For any line bundle `L` on a scheme `X` and natural number `n`, an `n`-th root is a pair
`(M, φ : M^{⊗n} ≅ L)`. Its Picard class lies over the class of `L` under the power map.
Rescaling `φ` by a global unit gives every isomorphism class in the same Picard fibre.
Two rescalings agree up to isomorphism exactly when their ratio is an `n`-th power.

`exists_equiv_skeleton` gives a choice of root over each such Picard class and a bijection
sending a class and a unit modulo powers to the corresponding rescaling of the chosen root.
For the tensor unit, `exists_equiv_skeleton_tensorUnit` gives a bijection from
`Pic(X)[n] × Γ(X, 𝒪_X)ˣ/(Γ(X, 𝒪_X)ˣ)^n` to isomorphism classes of pairs
`(M, φ : M^{⊗n} ≅ 𝒪_X)`.
This includes `n = 0`, when the two factors are the whole Picard group and all global units.

## References

* Stacks Project, Lemma 59.28.5 (040Q), for the description of Kummer classes by pairs
  with a trivialized power for positive `n`. Here we classify the pairs themselves.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {L : InvertibleSheaf X} {n : ℕ}

/-- Postcompose the power isomorphism of a root with multiplication by a global unit. -/
abbrev rescale (R : Root L n) (u : Γ(X, ⊤)ˣ) : Root L n :=
  (mapIso (L.unitsGlobalSectionsMulEquivCoreAut u).asIso.hom.iso n).functor.obj R

@[simp]
lemma lineBundle_rescale (R : Root L n) (u : Γ(X, ⊤)ˣ) :
    (R.rescale u).lineBundle = R.lineBundle :=
  mapIso_lineBundle _ n R

lemma powerIso_rescale (R : Root L n) (u : Γ(X, ⊤)ˣ) :
    (R.rescale u).powerIso = R.powerIso ≪≫ (L.unitsGlobalSectionsMulEquivCoreAut u).asIso.hom.iso :=
  mapIso_powerIso _ n R

@[simp]
lemma rescale_one (R : Root L n) : R.rescale 1 = R := by
  simp only [rescale, map_one, Aut.one_asIso, Iso.refl_hom]
  exact CostructuredArrow.map_id

/-- Successive rescalings compose by multiplication, with the last scalar on the left. -/
@[simp]
lemma rescale_rescale (R : Root L n) (u v : Γ(X, ⊤)ˣ) :
    (R.rescale u).rescale v = R.rescale (v * u) := by
  simp only [rescale, map_mul, Aut.mul_asIso, Iso.trans_hom]
  exact CostructuredArrow.map_comp.symm

/-- Rescaling isomorphic roots by the same global unit gives isomorphic roots. -/
lemma toSkeleton_rescale_congr {R S : Root L n} (h : toSkeleton R = toSkeleton S)
    (v : Γ(X, ⊤)ˣ) : toSkeleton (R.rescale v) = toSkeleton (S.rescale v) := by
  obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  exact congr_toSkeleton_of_iso
    ((mapIso (L.unitsGlobalSectionsMulEquivCoreAut v).asIso.hom.iso n).functor.mapIso f)

/-- Rescaling a power isomorphism preserves the Picard class of the root. -/
@[simp]
lemma picardClass_rescale (R : Root L n) (u : Γ(X, ⊤)ˣ) :
    (R.rescale u).picardClass = R.picardClass :=
  Subtype.ext (by simp only [coe_picardClass, lineBundle_rescale])

private lemma tensorPowMapIso_trans_powerIso_eq_iff (R : Root L n) (u v w : Γ(X, ⊤)ˣ) :
    tensorPowMapIso (R.lineBundle.unitsGlobalSectionsMulEquivCoreAut w).asIso.hom.iso n ≪≫
      (R.rescale v).powerIso = (R.rescale u).powerIso ↔ u = v * w ^ n := by
  have hw : tensorPowMapIso (R.lineBundle.unitsGlobalSectionsMulEquivCoreAut w).asIso.hom.iso n ≪≫
      R.powerIso = R.powerIso ≪≫ (L.unitsGlobalSectionsMulEquivCoreAut (w ^ n)).asIso.hom.iso := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom, tensorPowMapIso_hom,
      InvertibleSheaf.tensorPowMap_hom_eq_globalSectionsSmul
        (InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom R.lineBundle w) n,
      Units.val_pow_eq_pow_val]
    exact Scheme.Modules.globalSectionsSmul_naturality _ _
  rw [powerIso_rescale, powerIso_rescale, ← Iso.trans_assoc, hw, Iso.trans_assoc]
  -- Multiplication in Aut composes the right factor first.
  conv_rhs =>
    rw [← L.unitsGlobalSectionsMulEquivCoreAut.injective.eq_iff, map_mul]
    simp only [Aut.ext_iff, Aut.mul_asIso, Iso.ext_iff, Iso.trans_hom]
    rw [CoreHom.ext_iff, coreCategory_comp_iso]
  simp only [Iso.ext_iff, Iso.trans_hom, Iso.cancel_iso_hom_left]
  exact eq_comm

/-- Two rescalings are isomorphic exactly when the units agree modulo powers. -/
theorem toSkeleton_rescale_eq_iff (R : Root L n) (u v : Γ(X, ⊤)ˣ) :
    toSkeleton (R.rescale u) = toSkeleton (R.rescale v) ↔
      (u : Units.ModPow Γ(X, ⊤) n) = v := by
  rw [toSkeleton_eq_toSkeleton_iff, Units.ModPow.mk_eq_mk_iff]
  constructor
  · rintro ⟨f⟩
    -- Both rescalings have source R.left by definition.
    obtain ⟨w, hw⟩ := R.lineBundle.unitsGlobalSectionsMulEquivCoreAut.surjective
      (Aut.of (asIso f.hom.left))
    refine ⟨w, (tensorPowMapIso_trans_powerIso_eq_iff R u v w).mp ?_⟩
    rw [hw, asIso_hom]
    exact arrow_w f.hom
  · rintro ⟨w, hw⟩
    exact ⟨isoMk (R.lineBundle.unitsGlobalSectionsMulEquivCoreAut w).asIso.hom.iso
      ((tensorPowMapIso_trans_powerIso_eq_iff R u v w).mpr hw)⟩

/-- Every root with the same underlying Picard class is isomorphic to a rescaling. -/
theorem exists_toSkeleton_rescale_eq (R S : Root L n)
    (h : LineBundleClass.mk R.lineBundle = LineBundleClass.mk S.lineBundle) :
    ∃ u, toSkeleton (R.rescale u) = toSkeleton S := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  let f : R.lineBundle ≅ S.lineBundle := ObjectProperty.isoMk _ e
  let a := R.powerIso.symm ≪≫ tensorPowMapIso f n ≪≫ S.powerIso
  obtain ⟨u, hu⟩ := L.unitsGlobalSectionsMulEquivCoreAut.surjective (Aut.of (Core.isoMk a))
  refine ⟨u, congr_toSkeleton_of_iso (isoMk f ?_)⟩
  rw [powerIso_rescale, hu, Core.isoMk_hom_iso]
  exact (Iso.self_symm_id_assoc R.powerIso (tensorPowMapIso f n ≪≫ S.powerIso)).symm

/-- Isomorphic roots have the same Picard class. -/
lemma picardClass_eq_of_toSkeleton_eq {R S : Root L n} (h : toSkeleton R = toSkeleton S) :
    R.picardClass = S.picardClass := by
  obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  apply Subtype.ext
  rw [coe_picardClass, coe_picardClass, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso f.hom.left.iso⟩

local notation "F" => {a : LineBundleClass X // a ^ n = LineBundleClass.mk L}

/-- There is a choice of root over each Picard class whose `n`-th power is the class of `L`.
Rescaling these roots by units modulo `n`-th powers gives a bijection onto isomorphism
classes of roots, with first coordinate the underlying Picard class. -/
theorem exists_equiv_skeleton :
    ∃ (r : F → Root L n) (e : (F × Units.ModPow Γ(X, ⊤) n) ≃ Skeleton (Root L n)),
      (∀ x, LineBundleClass.mk (r x).lineBundle = x.val) ∧
      (∀ x (u : Γ(X, ⊤)ˣ), e (x, u) = toSkeleton ((r x).rescale u)) ∧
      ∀ z (R : Root L n), e z = toSkeleton R → LineBundleClass.mk R.lineBundle = z.1.val := by
  choose r hr using (picardClass_surjective (L := L) (n := n))
  have hr' (x : F) : LineBundleClass.mk (r x).lineBundle = x.val := by
    simpa only [coe_picardClass] using congrArg Subtype.val (hr x)
  let f (z : F × Units.ModPow Γ(X, ⊤) n) := toSkeleton ((r z.1).rescale z.2.out)
  have hf (x : F) (u : Γ(X, ⊤)ˣ) : f (x, u) = toSkeleton ((r x).rescale u) :=
    (toSkeleton_rescale_eq_iff _ _ _).mpr (QuotientGroup.out_eq' _)
  have hclass (x : F) (u : Γ(X, ⊤)ˣ) : ((r x).rescale u).picardClass = x :=
    (picardClass_rescale _ _).trans (hr x)
  have hi : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, w⟩ h
    have hxy : x = y := (hclass x u.out).symm.trans
      ((picardClass_eq_of_toSkeleton_eq h).trans (hclass y w.out))
    subst y
    have he := (toSkeleton_rescale_eq_iff (r x) u.out w.out).mp h
    exact Prod.ext rfl (by simpa only [QuotientGroup.out_eq'] using he)
  have ht : Function.Surjective f := by
    intro y
    let R := (fromSkeleton (Root L n)).obj y
    obtain ⟨a, ha⟩ := exists_toSkeleton_rescale_eq (r R.picardClass) R
      ((hr' _).trans R.coe_picardClass)
    exact ⟨(R.picardClass, a), (hf _ a).trans (ha.trans (toSkeleton_fromSkeleton_obj y))⟩
  have hbij : Function.Bijective f := ⟨hi, ht⟩
  refine ⟨r, Equiv.ofBijective f hbij, hr', ?_, ?_⟩
  · intro x u
    rw [Equiv.ofBijective_apply, hf]
  · intro z R h
    rw [Equiv.ofBijective_apply] at h
    rw [← coe_picardClass, picardClass_eq_of_toSkeleton_eq h.symm, hclass]

local notation "O" => 𝟙_ (InvertibleSheaf X)
local notation "T" => MonoidHom.ker (powMonoidHom (α := LineBundleClass X) n)

/-- For the tensor unit the classification is by a Picard class whose `n`-th power is trivial and
a unit modulo `n`-th powers. The unit rescales the chosen trivialization over that class. -/
theorem exists_equiv_skeleton_tensorUnit :
    ∃ (r : T → Root O n) (e : (T × Units.ModPow Γ(X, ⊤) n) ≃ Skeleton (Root O n)),
      (∀ x, LineBundleClass.mk (r x).lineBundle = x.val) ∧
      (∀ x (u : Γ(X, ⊤)ˣ), e (x, u) = toSkeleton ((r x).rescale u)) ∧
      ∀ z (R : Root O n), e z = toSkeleton R → LineBundleClass.mk R.lineBundle = z.1.val := by
  have h := exists_equiv_skeleton (L := O) (n := n)
  have hker : (fun a : LineBundleClass X ↦ a ^ n = LineBundleClass.mk O) =
      (fun a ↦ a ∈ T) := by
    funext a
    simp [MonoidHom.mem_ker]
  rw [hker] at h
  exact h

end TauCeti.AlgebraicGeometry.LineBundle.Root
