/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Basic
public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow

/-!
# Isomorphism classes of roots of the tensor unit

The groupoid of roots of the tensor unit has objects `(L, φ : L^n ≅ 𝒪)`.
Over each Picard class killed by `n`, the trivializations modulo isomorphism
are parametrized, after choosing an origin, by units modulo `n`-th powers.
The resulting set equivalence `exists_equiv_skeleton` applies to every natural
exponent, including zero.

See Stacks Project, Lemma 59.28.5 (040Q).
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

variable {X : Scheme.{u}} {n : ℕ}

local notation "O" => 𝟙_ (InvertibleSheaf X)
local notation "P" => Root O n
local notation "T" => MonoidHom.ker (powMonoidHom (α := LineBundleClass X) n)

/-- The underlying Picard class of a root of the tensor unit is killed by the exponent. -/
def torsionClass (R : P) : T :=
  ⟨LineBundleClass.mk R.lineBundle, R.lineBundle.mk_mem_ker_powMonoidHom_iff.mpr ⟨R.powerIso⟩⟩

@[simp]
lemma coe_torsionClass (R : P) : (torsionClass R : LineBundleClass X) =
    LineBundleClass.mk R.lineBundle := (rfl)

/-- Every Picard class killed by `n` has a representative with trivialized `n`-th power. -/
theorem torsionClass_surjective : Function.Surjective (torsionClass (X := X) (n := n)) := by
  rintro ⟨a, ha⟩
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨e⟩ := M.mk_mem_ker_powMonoidHom_iff.mp ha
  exact ⟨mk M e, rfl⟩

local notation "unitAut(" M ")" =>
  MulEquiv.trans (InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut M)
    (Core.autMulEquiv (Core.mk M))

local notation "rescale(" R ", " u ")" =>
  Functor.obj (Equivalence.functor (mapIso (Aut.asIso (unitAut(O) u)) n)) R

/-- Rescaling the trivialization preserves the underlying Picard torsion class. -/
@[simp↓]
lemma torsionClass_mapIso_obj (R : P) (u : Γ(X, ⊤)ˣ) :
    torsionClass rescale(R, u) = torsionClass R :=
  Subtype.ext (by simp only [coe_torsionClass, mapIso_lineBundle])

private lemma tensorPowMapIso_trans_powerIso_eq_iff (R : P) (u v w : Γ(X, ⊤)ˣ) :
    tensorPowMapIso (unitAut(R.lineBundle) w).asIso n ≪≫
      (R.powerIso ≪≫ (unitAut(O) v).asIso) = R.powerIso ≪≫ (unitAut(O) u).asIso ↔
        u = v * w ^ n := by
  have hw : tensorPowMapIso (unitAut(R.lineBundle) w).asIso n ≪≫ R.powerIso =
      R.powerIso ≪≫ (unitAut(O) (w ^ n)).asIso := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    rw [MulEquiv.trans_apply, Core.autMulEquiv_apply_asIso, MulEquiv.trans_apply,
      Core.autMulEquiv_apply_asIso]
    simp only [Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, tensorPowMapIso_hom,
      InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom, Units.val_pow_eq_pow_val]
    rw [InvertibleSheaf.tensorPowMap_hom_eq_globalSectionsSmul
      (InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom R.lineBundle w),
      Scheme.Modules.globalSectionsSmul_naturality]
  rw [← Iso.trans_assoc, hw, Iso.trans_assoc]
  constructor
  · intro h
    apply unitAut(O).injective
    rw [map_mul]
    apply Aut.ext
    apply Iso.ext
    rw [← cancel_epi R.powerIso.hom]
    simpa only [Aut.mul_asIso, Iso.trans_hom] using (congrArg Iso.hom h).symm
  · rintro rfl
    rw [map_mul, Aut.mul_asIso]

/-- Two rescalings are isomorphic exactly when the units agree modulo powers. -/
theorem toSkeleton_mapIso_obj_eq_iff (R : P) (u v : Γ(X, ⊤)ˣ) :
    toSkeleton rescale(R, u) = toSkeleton rescale(R, v) ↔
      (u : Units.ModPow Γ(X, ⊤) n) = v := by
  rw [toSkeleton_eq_toSkeleton_iff, Units.ModPow.mk_eq_mk_iff]
  constructor
  · rintro ⟨f⟩
    obtain ⟨w, hw⟩ := unitAut(R.lineBundle).surjective (Aut.of f.hom.left.iso)
    refine ⟨w, (tensorPowMapIso_trans_powerIso_eq_iff R u v w).mp ?_⟩
    have h := arrow_w f.hom
    rw [mapIso_powerIso, mapIso_powerIso] at h
    rw [hw]
    exact h
  · rintro ⟨w, hw⟩
    refine ⟨isoMk (unitAut(R.lineBundle) w).asIso ?_⟩
    rw [mapIso_powerIso, mapIso_powerIso]
    exact (tensorPowMapIso_trans_powerIso_eq_iff R u v w).mpr hw

/-- All roots with the same Picard class arise by rescaling the trivialization. -/
theorem exists_toSkeleton_mapIso_obj_eq (R S : P) (h : torsionClass R = torsionClass S) :
    ∃ u, toSkeleton rescale(R, u) = toSkeleton S := by
  have hmk := congrArg Subtype.val h
  rw [coe_torsionClass, coe_torsionClass] at hmk
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let f : R.lineBundle ≅ S.lineBundle := ObjectProperty.isoMk _ e
  let a := R.powerIso.symm ≪≫ tensorPowMapIso f n ≪≫ S.powerIso
  obtain ⟨u, hu⟩ := unitAut(O).surjective (Aut.of a)
  refine ⟨u, congr_toSkeleton_of_iso (isoMk f ?_)⟩
  rw [mapIso_powerIso, hu]
  exact (Iso.self_symm_id_assoc R.powerIso (tensorPowMapIso f n ≪≫ S.powerIso)).symm

/-- Isomorphic roots have the same underlying torsion class. -/
lemma torsionClass_eq_of_toSkeleton_eq {R S : P} (h : toSkeleton R = toSkeleton S) :
    torsionClass R = torsionClass S := by
  obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  apply Subtype.ext
  rw [coe_torsionClass, coe_torsionClass, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso f.hom.left.iso⟩

/-- Choosing a root in each fibre identifies isomorphism classes of roots of the tensor
unit with pairs of a Picard torsion class and a unit modulo powers. The first coordinate
recovers the underlying Picard class. -/
theorem exists_equiv_skeleton :
    ∃ e : (T × Units.ModPow Γ(X, ⊤) n) ≃ Skeleton P,
      ∀ z (R : P), e z = toSkeleton R → torsionClass R = z.1 := by
  choose r hr using (torsionClass_surjective (X := X) (n := n))
  let f (z : T × Units.ModPow Γ(X, ⊤) n) := toSkeleton rescale(r z.1, z.2.out)
  have hproj (z) (R : P) (h : f z = toSkeleton R) : torsionClass R = z.1 :=
    (torsionClass_eq_of_toSkeleton_eq h.symm).trans ((torsionClass_mapIso_obj _ _).trans (hr _))
  have hi : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, w⟩ h
    have hxy : x = y := by
      exact ((torsionClass_mapIso_obj (r x) u.out).trans (hr x)).symm.trans
        (hproj (y, w) rescale(r x, u.out) h.symm)
    subst y
    have he := (toSkeleton_mapIso_obj_eq_iff (r x) u.out w.out).mp h
    have hw := (QuotientGroup.out_eq' u).symm.trans (he.trans (QuotientGroup.out_eq' w))
    subst w
    rfl
  have ht : Function.Surjective f := by
    intro y
    let R := (fromSkeleton P).obj y
    obtain ⟨a, ha⟩ := exists_toSkeleton_mapIso_obj_eq (r (torsionClass R)) R (hr _)
    exact ⟨(torsionClass R, a),
      ((toSkeleton_mapIso_obj_eq_iff _ _ a).mpr (QuotientGroup.out_eq' _)).trans
      (ha.trans (toSkeleton_fromSkeleton_obj y))⟩
  exact ⟨Equiv.ofBijective f ⟨hi, ht⟩, hproj⟩

end TauCeti.AlgebraicGeometry.LineBundle.Root
