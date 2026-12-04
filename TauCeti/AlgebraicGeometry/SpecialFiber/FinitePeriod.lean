/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Filtration.FinitePeriod

/-!
# Invariance of sections under finite-order endomorphisms

Over a Noetherian local ring, an endomorphism that fixes the special fibre and has invertible
finite period fixes every section. At the closed point of a section, the endomorphism acts on
the stalk as the identity modulo the maximal ideal of the base. Its finite period then forces
evaluation along the section to be invariant, by the ideal-adic filtration argument.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

variable {X Y : Scheme.{u}}

private noncomputable def fixedStalkMap (t : X ⟶ X) (x : X) (ht : t x = x) :
    X.presheaf.stalk x ⟶ X.presheaf.stalk x :=
  X.presheaf.stalkSpecializes (specializes_of_eq ht) ≫ t.stalkMap x

@[reassoc]
private theorem specMap_fixedStalkMap {t : X ⟶ X} {x : X} (ht : t x = x) :
    Spec.map (fixedStalkMap t x ht) ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ t := by
  rw [fixedStalkMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

private theorem fixedStalkMap_eq_of_comp {t : X ⟶ X} {x : X}
    (a b : X.presheaf.stalk x ⟶ X.presheaf.stalk x)
    (ha : Spec.map a ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ t)
    (hb : Spec.map b ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ t) :
    a = b :=
  Spec.map_injective ((cancel_mono (X.fromSpecStalk x)).mp (ha.trans hb.symm))

private theorem fixedStalkMap_identity {x : X} :
    fixedStalkMap (𝟙 X) x rfl = 𝟙 _ :=
  fixedStalkMap_eq_of_comp _ _ (specMap_fixedStalkMap rfl) (by simp)

private theorem fixedStalkMap_comp {s t : X ⟶ X} {x : X} (hs : s x = x) (ht : t x = x) :
    fixedStalkMap (s ≫ t) x (by change t (s x) = x; rw [hs, ht]) =
      fixedStalkMap t x ht ≫ fixedStalkMap s x hs := by
  apply fixedStalkMap_eq_of_comp _ _ (specMap_fixedStalkMap _)
  rw [Spec.map_comp, Category.assoc, specMap_fixedStalkMap, ← Category.assoc,
    specMap_fixedStalkMap, Category.assoc]

private theorem stalkMap_fixedStalkMap {t : X ⟶ X} (i : Y ⟶ X) (z : Y) (hi : i ≫ t = i) :
    fixedStalkMap t (i z) (by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun f : Y ⟶ X ↦ f z) hi) ≫
        i.stalkMap z = i.stalkMap z := by
  apply Spec.map_injective
  apply (cancel_mono (X.fromSpecStalk (i z))).mp
  rw [Spec.map_comp, Category.assoc, specMap_fixedStalkMap,
    Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hi, Scheme.SpecMap_stalkMap_fromSpecStalk]

variable {R : Type u} [CommRing R] [IsLocalRing R]

private theorem ker_specialFiberι_stalkMap (f : X ⟶ Spec (.of R))
    (z : (TauCeti.specialFiber R f).left) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    RingHom.ker ((specialFiberι R f).stalkMap z).hom =
      (IsLocalRing.maximalIdeal R).map
        (algebraMap R (X.presheaf.stalk (specialFiberι R f z))) := by
  have := isClosedImmersion_specialFiberι R f
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := specialFiberι R f z) (U := ⊤) trivial
  rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, ker_specialFiberι,
    Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ _ hxU,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  simp only [Scheme.algebraMap_stalk_eq_baseRingToStalk, Ideal.map_map]
  congr 1
  ext r
  rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  simp only [RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) _ hxU _

section OverBase

variable (f : X ⟶ Spec (.of R))

private noncomputable def fixedStalkAlgHom (t : X ⟶ X) (x : X) (ht : t x = x)
    (hbase : t ≫ f = f) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk x →ₐ[R] X.presheaf.stalk x := by
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  refine { (fixedStalkMap t x ht).hom with commutes' := fun r ↦ ?_ }
  have he := Scheme.fromSpecStalk_comp_over R X x
  change X.fromSpecStalk x ≫ f = _ at he
  have h := calc
    Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x)) ≫ fixedStalkMap t x ht) =
        Spec.map (fixedStalkMap t x ht) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (X.presheaf.stalk x))) := Spec.map_comp _ _
    _ = X.fromSpecStalk x ≫ f := by
      exact (congrArg (Spec.map (fixedStalkMap t x ht) ≫ ·) he.symm).trans
        (by rw [specMap_fixedStalkMap_assoc, hbase])
    _ = _ := he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

private noncomputable def sectionStalkAlgHom (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk (p (IsLocalRing.closedPoint R)) →ₐ[R] R := by
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  refine { (Scheme.stalkClosedPointTo p).hom with commutes' := fun r ↦ ?_ }
  have he := Scheme.fromSpecStalk_comp_over R X (p (IsLocalRing.closedPoint R))
  change _ ≫ f = _ at he
  have h := calc
    Spec.map (CommRingCat.ofHom (algebraMap R
        (X.presheaf.stalk (p (IsLocalRing.closedPoint R)))) ≫ Scheme.stalkClosedPointTo p) =
        Spec.map (Scheme.stalkClosedPointTo p) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap R (X.presheaf.stalk (p (IsLocalRing.closedPoint R))))) := Spec.map_comp _ _
    _ = 𝟙 _ := by
      exact (congrArg (Spec.map (Scheme.stalkClosedPointTo p) ≫ ·) he.symm).trans
        (by rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc, hp])
    _ = Spec.map (𝟙 (CommRingCat.of R)) := (Spec.map_id _).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

private theorem fixed_pow (t : End X) (x : X) (ht : t.asHom x = x) (n : ℕ) :
    (t ^ n).asHom x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, End.mul_asHom]
    change (t ^ n).asHom (t.asHom x) = x
    rw [ht, ih]

private theorem fixedStalkMap_pow (t : End X) (x : X) (ht : t.asHom x = x) (n : ℕ) :
    fixedStalkMap (t ^ n).asHom x (fixed_pow t x ht n) =
      ((End.of (fixedStalkMap t.asHom x ht)) ^ n).asHom := by
  induction n with
  | zero => exact fixedStalkMap_identity
  | succ n ih =>
    have h := fixedStalkMap_comp (s := t.asHom) (t := (t ^ n).asHom) ht (fixed_pow t x ht n)
    rw [ih] at h
    convert h using 1
    · simp [pow_succ, End.mul_asHom]
    · simp [pow_succ', End.mul_asHom]

omit [IsLocalRing R] in
private theorem fixedStalkAlgHom_periodic (t : End X) (x : X) (ht : t.asHom x = x)
    (hbase : t.asHom ≫ f = f) (n : ℕ) (hn : t ^ n = 1) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    (fixedStalkAlgHom f t.asHom x ht hbase).toLinearMap ^ n = 1 := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have he : fixedStalkMap (t ^ n).asHom x (fixed_pow t x ht n) = 𝟙 _ := by
    apply fixedStalkMap_eq_of_comp _ _ (specMap_fixedStalkMap _)
    rw [hn]
    simp
  rw [fixedStalkMap_pow t x ht] at he
  have hi (k : ℕ) (y : X.presheaf.stalk x) :
      ((fixedStalkAlgHom f t.asHom x ht hbase).toLinearMap ^ k) y =
        (((End.of (fixedStalkMap t.asHom x ht)) ^ k).asHom) y := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, CommRingCat.comp_apply]
      change ((fixedStalkAlgHom f t.asHom x ht hbase).toLinearMap ^ k) _ = _
      exact ih _
  ext y
  rw [hi, he]
  rfl

private theorem fixedStalkAlgHom_congruent (t : X ⟶ X) (hbase : t ≫ f = f)
    (ht : specialFiberι R f ≫ t = specialFiberι R f) (z : (specialFiber R f).left) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    ∀ a, fixedStalkAlgHom f t (specialFiberι R f z)
        (by simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun g : (specialFiber R f).left ⟶ X ↦ g z) ht) hbase a - a ∈
      IsLocalRing.maximalIdeal R •
        (⊤ : Submodule R (X.presheaf.stalk (specialFiberι R f z))) := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  intro a
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← ker_specialFiberι_stalkMap]
  apply RingHom.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (stalkMap_fixedStalkMap (specialFiberι R f) z ht)) a

private theorem section_comp_eq_of_stalk (t : X ⟶ X) (hbase : t ≫ f = f)
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _)
    (ht : t (p (IsLocalRing.closedPoint R)) = p (IsLocalRing.closedPoint R))
    (hEval : letI : X.Over (Spec (.of R)) := ⟨f⟩
      (sectionStalkAlgHom f p hp).toLinearMap.comp
        (fixedStalkAlgHom f t _ ht hbase).toLinearMap =
      (sectionStalkAlgHom f p hp).toLinearMap) : p ≫ t = p := by
  let a := Scheme.stalkClosedPointTo p
  let x := p (IsLocalRing.closedPoint R)
  have he : fixedStalkMap t x ht ≫ a = a := by
    ext y
    exact DFunLike.congr_fun hEval y
  calc
    p ≫ t = Spec.map a ≫ X.fromSpecStalk x ≫ t :=
      (congrArg (· ≫ t) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk p).symm).trans
        (Category.assoc _ _ _)
    _ = Spec.map a ≫ Spec.map (fixedStalkMap t x ht) ≫ X.fromSpecStalk x := by
      rw [specMap_fixedStalkMap ht]
    _ = p := by
      rw [← Category.assoc, ← Spec.map_comp, he]
      exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk p

end OverBase

private theorem section_closedPoint_in_specialFiber (f : X ⟶ Spec (.of R))
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    ∃ z : (specialFiber R f).left, specialFiberι R f z = p (IsLocalRing.closedPoint R) := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))
  let s := pullback.lift (f := f) (g := r) (r ≫ p) (𝟙 _) (by simp [hp])
  refine ⟨s default, ?_⟩
  have hs : s ≫ specialFiberι R f = r ≫ p := pullback.lift_fst ..
  change (s ≫ specialFiberι R f) default = _
  rw [hs, Scheme.Hom.comp_apply]
  exact congrArg p (IsLocalRing.PrimeSpectrum.comap_residue _ _)

/-- If an endomorphism over `Spec R` fixes the special fibre and its period `n` is a unit in the
Noetherian local ring `R`, the endomorphism fixes every section over `R`. -/
theorem section_comp_eq_of_pow_eq_one_of_specialFiber [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) (t : End X) (hbase : t.asHom ≫ f = f)
    {n : ℕ} (hn : IsUnit (n : R)) (hperiod : t ^ n = 1)
    (hfib : specialFiberι R f ≫ t.asHom = specialFiberι R f)
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) : p ≫ t.asHom = p := by
  obtain ⟨z, hz⟩ := section_closedPoint_in_specialFiber f p hp
  have hxz : t.asHom (specialFiberι R f z) = specialFiberι R f z :=
    congrArg (fun m : (specialFiber R f).left ⟶ X ↦ m z) hfib
  have hfix : t.asHom (p (IsLocalRing.closedPoint R)) = p (IsLocalRing.closedPoint R) := by
    rw [← hz, hxz]
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let T := (fixedStalkAlgHom f t.asHom _ hfix hbase).toLinearMap
  have hmod (y : X) (hy : specialFiberι R f z = y) (hyfix : t.asHom y = y) :
      ∀ a, fixedStalkAlgHom f t.asHom y hyfix hbase a - a ∈
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R (X.presheaf.stalk y)) := by
    subst y
    exact fixedStalkAlgHom_congruent f t.asHom hbase hfib z
  have hEval := Module.End.comp_eq_of_pow_eq_one_of_sub_mem_maximalIdeal_smul_top T hn
    (fixedStalkAlgHom_periodic f t _ hfix hbase n hperiod) (hmod _ hz hfix)
    (sectionStalkAlgHom f p hp).toLinearMap
  exact section_comp_eq_of_stalk f t.asHom hbase p hp hfix hEval

end TauCeti
