/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete

/-!
# Principal décalage preserves derived completeness

Let `R` be a commutative ring, `J` an ideal of `R`, `f ∈ R`, and `C` a `ℤ`-graded cochain complex
of `R`-modules on whose terms `f` acts injectively. If `C` is derived `J`-complete, then so is its
principal décalage `E_f(C)`. No relation between `f` and `J` is assumed.

## Main results

* `CochainComplex.isDerivedComplete_homology_principalDecalage`: if `f` acts injectively on the
  terms of `C` and `Hⁿ(C)` is derived `J`-complete, then `Hⁿ(E_f(C))` is derived `J`-complete.
* `CochainComplex.derivedComplete_Q_obj_principalDecalage`: if `f` acts injectively on the terms
  of `C` and `C` is derived `J`-complete as an object of the derived category, then so is `E_f(C)`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  arXiv:1602.03148, Lemma 6.19.
-/

public section

open CategoryTheory TauCeti

universe w v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {f : R} {J : Ideal R}

/-- If `f` acts injectively on the terms of `C` and `Hⁿ(C)` is derived `J`-complete, then the
cohomology `Hⁿ(E_f(C))` of the principal décalage is derived `J`-complete. -/
theorem isDerivedComplete_homology_principalDecalage {C : CochainComplex (ModuleCat.{v} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) {n : ℤ} (h : IsDerivedComplete J (C.homology n)) :
    IsDerivedComplete J ((C.principalDecalage f hC).homology n) :=
  -- `Hⁿ(E_f(C))` is the quotient of `Hⁿ(C)` by its `f`-torsion, so it is the image of `f`.
  (h.range h (DistribSMul.toLinearMap R (C.homology n) f)).of_linearEquiv
    ((LinearMap.quotKerEquivRange _).symm ≪≫ₗ homologyPrincipalDecalageEquiv f hC n)

/-- If `f` acts injectively on the terms of a derived `J`-complete complex `C` of `R`-modules, then
the principal décalage `E_f(C)` is derived `J`-complete. -/
theorem derivedComplete_Q_obj_principalDecalage
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {C : CochainComplex (ModuleCat.{u} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) (h : derivedComplete J (DerivedCategory.Q.obj C)) :
    derivedComplete J (DerivedCategory.Q.obj (C.principalDecalage f hC)) := by
  rw [derivedComplete_iff_isDerivedComplete_homology] at h ⊢
  intro n
  have e (D : CochainComplex (ModuleCat.{u} R) ℤ) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app D).toLinearEquiv
  exact (isDerivedComplete_homology_principalDecalage hC
    ((h n).of_linearEquiv (e C))).of_linearEquiv (e _).symm

end CochainComplex
