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
import TauCeti.AlgebraicGeometry.Scheme.FixedStalkMap
import TauCeti.RingTheory.Filtration.FinitePeriod

/-!
# Invariance of sections under finite-order endomorphisms

Over a Noetherian local ring, an endomorphism that fixes the special fibre and has invertible
finite period fixes every section. At the closed point of a section, the endomorphism acts on
the stalk as the identity modulo the maximal ideal of the base. Its finite period then forces
evaluation along the section to be invariant, by the ideal-adic filtration argument.

## References

* J. S. Milne, *Abelian Varieties*, proof of Theorem IV.3.5,
  for the related torsion reduction result.
-/

public section

open AlgebraicGeometry CategoryTheory Scheme.Hom

namespace TauCeti

universe u

variable {X : Scheme.{u}}

variable {R : Type u} [CommRing R] [IsLocalRing R]

section OverBase

variable (f : X ⟶ Spec (.of R))

private def algHomOfSpecMapOver {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : CommRingCat.of A ⟶ CommRingCat.of B)
    (hg : Spec.map g ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) : A →ₐ[R] B := by
  have h := Spec.map_injective ((Spec.map_comp _ _).trans hg)
  exact { g.hom with commutes' := fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r }

private noncomputable def fixedStalkAlgHom (t : X ⟶ X) (x : X) (ht : t x = x)
    (hbase : t ≫ f = f) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk x →ₐ[R] X.presheaf.stalk x := by
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  have h : X.fromSpecStalk x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x))) :=
    Scheme.fromSpecStalk_comp_over R X x
  exact algHomOfSpecMapOver (t.fixedStalkMap x ht) (by
    rw [← h, specMap_fixedStalkMap_assoc ht, hbase])

private noncomputable def sectionStalkAlgHom (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk (p (IsLocalRing.closedPoint R)) →ₐ[R] R := by
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  have h : X.fromSpecStalk (p (IsLocalRing.closedPoint R)) ≫ f =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (X.presheaf.stalk (p (IsLocalRing.closedPoint R))))) :=
    Scheme.fromSpecStalk_comp_over R X _
  exact algHomOfSpecMapOver (Scheme.stalkClosedPointTo p) (by
    rw [← h, Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc, hp]
    exact (Spec.map_id _).symm)

omit [IsLocalRing R] in
private theorem fixedStalkAlgHom_periodic (t : End X) (x : X) (ht : t.asHom x = x)
    (hbase : t.asHom ≫ f = f) (n : ℕ) (hn : t ^ n = 1) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    (fixedStalkAlgHom f t.asHom x ht hbase).toLinearMap ^ n = 1 := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have he : fixedStalkMap (t ^ n).asHom x (t.asHom_pow_apply_eq_of_fixed x ht n) = 𝟙 _ := by
    apply fixedStalkMap_eq
    rw [hn]
    simp
  rw [t.fixedStalkMap_pow x ht] at he
  have hi (k : ℕ) (y : X.presheaf.stalk x) :
      ((fixedStalkAlgHom f t.asHom x ht hbase).toLinearMap ^ k) y =
        (((End.of (fixedStalkMap t.asHom x ht)) ^ k).asHom) y := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ, End.mul_asHom,
        CommRingCat.comp_apply]
      exact ih _
  ext y
  simp only [hi, he, CommRingCat.id_apply, one_apply_eq_self]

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

/-- If an endomorphism over `Spec R` fixes the special fibre and its period `n` is a unit in the
Noetherian local ring `R`, the endomorphism fixes every section over `R`. -/
theorem section_comp_eq_of_pow_eq_one_of_specialFiber [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) (t : End X) (hbase : t.asHom ≫ f = f)
    {n : ℕ} (hn : IsUnit (n : R)) (hperiod : t ^ n = 1)
    (hfib : specialFiberι R f ≫ t.asHom = specialFiberι R f)
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) : p ≫ t.asHom = p := by
  obtain ⟨z, hz⟩ := section_closedPoint_in_specialFiber p hp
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
