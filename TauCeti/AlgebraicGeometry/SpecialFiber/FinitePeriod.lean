/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.Scheme.FixedStalkMap
import TauCeti.RingTheory.Filtration.FinitePeriod

/-!
# Invariance of sections under finite-order endomorphisms

Over a local ring separated for its maximal-ideal-adic topology, an endomorphism that fixes the
special fibre and has invertible finite period fixes every section. At the closed point of a
section, the endomorphism acts on the stalk as the identity modulo the maximal ideal of the
base. Its finite period then forces evaluation along the section to be invariant by the
ideal-adic filtration argument.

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

private theorem fixedStalkAlgHom_congruent (t : X ⟶ X) (hbase : t ≫ f = f)
    (ht : specialFiberι R f ≫ t = specialFiberι R f) (z : (specialFiber R f).left) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    ∀ a, t.fixedStalkAlgHom f (specialFiberι R f z)
        (by simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun g : (specialFiber R f).left ⟶ X ↦ g z) ht) hbase a - a ∈
      IsLocalRing.maximalIdeal R •
        (⊤ : Submodule R (X.presheaf.stalk (specialFiberι R f z))) := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  intro a
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← ker_specialFiberι_stalkMap]
  apply RingHom.mem_ker.mpr
  rw [fixedStalkAlgHom_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (fixedStalkMap_comp_stalkMap (specialFiberι R f) z ht)) a

end OverBase

/-- If an endomorphism over `Spec R` fixes the special fibre and its period `n` is a unit in the
local ring `R` separated for its maximal-ideal-adic topology, it fixes every section over `R`. -/
theorem section_comp_eq_of_pow_eq_one_of_specialFiber
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    (f : X ⟶ Spec (.of R)) (t : End X) (hbase : t.asHom ≫ f = f)
    {n : ℕ} (hn : IsUnit (n : R)) (hperiod : t ^ n = 1)
    (hfib : specialFiberι R f ≫ t.asHom = specialFiberι R f)
    (p : Spec (.of R) ⟶ X) (hp : p ≫ f = 𝟙 _) : p ≫ t.asHom = p := by
  obtain ⟨z, hz⟩ := exists_specialFiberι_eq_apply_closedPoint p hp
  have hxz : t.asHom (specialFiberι R f z) = specialFiberι R f z :=
    congrArg (fun m : (specialFiber R f).left ⟶ X ↦ m z) hfib
  have hfix : t.asHom (p (IsLocalRing.closedPoint R)) = p (IsLocalRing.closedPoint R) := by
    rw [← hz, hxz]
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let T := (t.asHom.fixedStalkAlgHom f _ hfix hbase).toLinearMap
  have hmod (y : X) (hy : specialFiberι R f z = y) (hyfix : t.asHom y = y) :
      ∀ a, t.asHom.fixedStalkAlgHom f y hyfix hbase a - a ∈
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R (X.presheaf.stalk y)) := by
    subst y
    exact fixedStalkAlgHom_congruent f t.asHom hbase hfib z
  have hEval := Module.End.comp_eq_of_pow_eq_one_of_sub_mem_smul_top
    (IsLocalRing.maximalIdeal R) T hn
    (t.fixedStalkAlgHom_toLinearMap_pow_eq_one f _ hfix hbase n hperiod) (hmod _ hz hfix)
    (p.sectionStalkAlgHom f hp).toLinearMap
  exact p.section_comp_eq_of_stalk f hp t.asHom hbase hfix hEval

end TauCeti
