/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.SpanSingleton
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients

/-!
# The first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`

The first Chern class `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ)` of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), the tautological line `O(-1)`, is an
Euler class formed with chain coefficients and cochain values `ULift ℤ`. This file shows that, read
in unit coefficients through `TopCat.uliftIntegralCohomologyEquiv`, it generates `H²(CPⁿ; ℤ)`
(`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass`). So
`c` and `-c`, the hyperplane class, are both admissible generators for the truncated polynomial
presentation `H*(CPⁿ; ℤ) ≅ ℤ[X] / (Xⁿ⁺¹)` of
`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`.

The Gysin argument of `TauCeti.ComplexProjectiveSpace.span_eulerClass_eq_top` shows that the Euler
class of every Thom class of the Hopf line with coefficients in a commutative ring `K` generates
`H²(CPⁿ; K)`. The Thom class of an orientation of the Hopf line, with coefficients `ULift ℤ`, is
carried to an integral Thom class by `TopPair.uliftIntCoeffMap`
(`TauCeti.IsThomClass.uliftIntCoeffMap`), whose Euler class is the original Euler class with its
coefficients changed along `ULift ℤ ≅ ℤ`
(`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`). Every change made on
the way, of chain coefficients, of cochain values and of the presentation of the `ℤ`-linear
structure of `ModuleCat ℤ`, is an isomorphism, so generators go to generators
(`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_eulerClass`).

## Main results

* `TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_eulerClass`: the Euler class of
  every orientation of the Hopf line generates `H²(CPⁿ; ℤ)`.
* `TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass`: the
  first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.D
  (the Gysin sequence of the Hopf bundle and the generator of `H²(CPⁿ; ℤ)`).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module

namespace TauCeti

section Generators

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A generator condition on the Euler class can be moved from the degree `finrank ℝ F` to any
degree `a` equal to it. The statement is generic in `F` and `K`, so that the rank and the linear
structure are those of the Thom class lemmas it is applied to. -/
private theorem span_eulerClass_of_finrank_eq {K : Type} [CommRing K] {a : ℕ}
    (ha : finrank ℝ F = a)
    (y : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) a)
    (h : Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F)
      (ha ▸ y))} = ⊤) :
    Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E a y)} = ⊤ := by
  subst ha
  exact h

end Generators

/-- An isomorphism of modules, given by a morphism `f` known to be its underlying map, carries
generators to generators. -/
private theorem span_singleton_hom_eq_top {A B : ModuleCat.{0} ℤ} (i : A ≅ B) {f : A ⟶ B}
    (hf : i.hom = f) {x : A} (hx : Submodule.span ℤ {x} = ⊤) : Submodule.span ℤ {f x} = ⊤ := by
  subst hf
  exact i.toLinearEquiv.span_singleton_apply_eq_top_iff.2 hx

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- **The integral Euler class of the Hopf line generates `H²(CPⁿ; ℤ)`.** For every orientation `o`
of the Hopf line `S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, its Euler class, formed with coefficients `ULift ℤ` and
read in unit coefficients, spans `H²(CPⁿ; ℤ)`. -/
theorem span_uliftIntegralCohomologyEquiv_eulerClass {m : ℕ}
    (o : VectorBundleOrientation ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (Fin (m + 1)))
    (hF : finrank ℝ ℂ = m + 1) :
    Submodule.span ℤ {((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv (m + 1)
      (o.eulerClass hF))} = ⊤ := by
  -- The integral image of the Thom class of `o`, read with the `ℤ`-linear structure of a category
  -- of modules, is a Thom class, so its Euler class generates.
  have h := isThomClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) hF _ (IsThomClass.uliftIntCoeffMap hF (o.isThomClass_thomClass hF))
  have h2 := span_eulerClass_eq_top h
  have hspan := span_eulerClass_of_finrank_eq hF _ h2
  -- Its Euler class is the Euler class of `o` with the coefficients changed along `ULift ℤ ≅ ℤ`.
  have hcoeff : (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyValueMap ℤ
      integralCoeffIso.hom (m + 1) (o.eulerClass hF) =
      (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyChainCoefficientMap ℤ
        (ModuleCat.of ℤ ℤ) uliftIntIso.hom (m + 1)
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) ℂ
          (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (m + 1)
          ((thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).uliftIntCoeffMap (m + 1)
            (o.thomClass hF))) := by
    rw [VectorBundleOrientation.eulerClass_def, ← uliftIntIso_hom_eq_integralCoeffIso_hom]
    exact (singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap (m + 1)
      (o.thomClass hF)).symm
  rw [TopCat.uliftIntegralCohomologyEquiv_apply, TopCat.integralCohomologyEquiv_apply, hcoeff]
  -- Every remaining map is an isomorphism.
  refine span_singleton_hom_eq_top (@TopCat.singularCohomologyChainCoefficientIso _ _ _ _ _ _
    (TopCat.of (ComplexProjectiveSpace n)) ℤ _ ModuleCat.instLinear _ integralCoeffIso
      (m + 1)).symm (by simp) ?_
  refine span_singleton_hom_eq_top (eqToIso (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
    @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L (ModuleCat.of ℤ ℤ)
      (TopCat.of (ComplexProjectiveSpace n)) (m + 1))
    (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))) rfl ?_
  refine span_singleton_hom_eq_top
    ((TopCat.of (ComplexProjectiveSpace n)).singularCohomologyChainCoefficientIso ℤ
      (ModuleCat.of ℤ ℤ) uliftIntIso (m + 1)) (by simp) ?_
  rw [eulerClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _)]
  exact span_singleton_hom_eq_top (eqToIso (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
    letI := L; (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) (m + 1))
    (Subsingleton.elim ModuleCat.instLinear Linear.preadditiveIntLinear))) rfl hspan

/-- **The first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`.** The class
`c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ)`, read in unit coefficients, spans `H²(CPⁿ; ℤ)`. -/
theorem span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass :
    Submodule.span ℤ {((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
      (hopfLineFirstChernClass n))} = ⊤ := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, complexEulerClass_def]
  exact span_uliftIntegralCohomologyEquiv_eulerClass _ _

end ComplexProjectiveSpace

end TauCeti
