/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`

The first Chern class `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ)` of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), the tautological line `O(-1)`, is an
Euler class formed with chain coefficients and cochain values `ULift ℤ`. This file shows that, read
in unit coefficients through `TopCat.uliftIntegralCohomologyEquiv`, it generates `H²(CPⁿ; ℤ)`
(`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top`).
So `c` and `-c`, the hyperplane class, are both admissible generators for the truncated polynomial
presentation `H*(CPⁿ; ℤ) ≅ ℤ[X] / (Xⁿ⁺¹)` of
`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`. Its image under the change of
coefficients along `ℤ → k` (`TauCeti.ComplexProjectiveSpace.hopfLineClass`) generates `H²(CPⁿ; k)`
for every commutative ring `k`
(`TauCeti.ComplexProjectiveSpace.span_hopfLineClass_eq_top`).

The Gysin argument of `TauCeti.ComplexProjectiveSpace.span_eulerClass_eq_top` shows that the Euler
class of every Thom class of the Hopf line with coefficients in a commutative ring `K` generates
`H²(CPⁿ; K)`. The Thom class of an orientation of the Hopf line, with coefficients `ULift ℤ`, is
carried to an integral Thom class by `TopPair.uliftIntCoeffMap`
(`TauCeti.IsThomClass.uliftIntCoeffMap`), whose Euler class is the original Euler class with its
coefficients changed along `ULift ℤ ≅ ℤ`
(`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`). Every change made on
the way, of chain coefficients, of cochain values and of the presentation of the `ℤ`-linear
structure of `ModuleCat ℤ`, is an isomorphism, so generators go to generators
(`TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_eulerClass_eq_top`).

A continuous character `χ` of the circle gives the line `S²ⁿ⁺¹ ×_χ ℂ` over `CPⁿ`, associated with
the Hopf bundle. Every such character is a power `z ↦ zᵏ`
(`ContinuousMonoidHom.existsUnique_circle_eq_zpow`), and the first Chern class of its line is `k c`.
For `1 ≤ n` the class `c` has infinite order, so the first Chern class of the line determines the
character (`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_hopf_injective`).

## Main results

* `TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_eulerClass_eq_top`: the Euler
  class of every orientation of the Hopf line generates `H²(CPⁿ; ℤ)`.
* `TauCeti.ComplexProjectiveSpace.span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top`:
  the first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`.
* `TauCeti.ComplexProjectiveSpace.exists_eq_zsmul_hopfLineFirstChernClass`,
  `TauCeti.ComplexProjectiveSpace.zsmul_hopfLineFirstChernClass_injective`: every class of
  `H²(CPⁿ; ℤ)` is a multiple of the first Chern class of the Hopf line, which has infinite order
  for `1 ≤ n`.
* `TauCeti.ComplexProjectiveSpace.span_hopfLineClass_eq_top`: with coefficients in any commutative
  ring `k`, the first Chern class of the Hopf line generates `H²(CPⁿ; k)`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_hopf_injective`: a character of the
  circle is determined by the first Chern class of its line over `CPⁿ`, for `1 ≤ n`.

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
private theorem span_eulerClass_eq_top_of_finrank_eq {K : Type} [CommRing K] {a : ℕ}
    (ha : finrank ℝ F = a)
    (y : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) a)
    (h : Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F)
      (ha ▸ y))} = ⊤) :
    Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E a y)} = ⊤ := by
  subst ha
  exact h

end Generators

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- **The integral Euler class of the Hopf line generates `H²(CPⁿ; ℤ)`.** For every orientation `o`
of the Hopf line `S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, its Euler class, formed with coefficients `ULift ℤ` and
read in unit coefficients, spans `H²(CPⁿ; ℤ)`. -/
theorem span_uliftIntegralCohomologyEquiv_eulerClass_eq_top {m : ℕ}
    (o : VectorBundleOrientation ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (Fin (m + 1)))
    (hF : finrank ℝ ℂ = m + 1) :
    Submodule.span ℤ {((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv (m + 1)
      (o.eulerClass hF))} = ⊤ := by
  -- The integral image of the Thom class of `o`, read with the `ℤ`-linear structure of a category
  -- of modules, is a Thom class, so its Euler class generates.
  have h := isThomClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) hF _ (IsThomClass.uliftIntCoeffMap hF (o.isThomClass_thomClass hF))
  have h2 := span_eulerClass_eq_top h
  have hspan := span_eulerClass_eq_top_of_finrank_eq hF _ h2
  -- Its Euler class is the Euler class of `o` with the coefficients changed along `ULift ℤ ≅ ℤ`.
  rw [TopCat.uliftIntegralCohomologyEquiv_apply, TopCat.integralCohomologyEquiv_apply,
    o.singularCohomologyValueMap_eulerClass hF]
  -- Every remaining map is an isomorphism.
  rw [← TopCat.singularCohomologyChainCoefficientIso_inv]
  refine (ModuleCat.span_singleton_apply_eq_top_iff _).2 ?_
  refine (ModuleCat.span_singleton_apply_eq_top_iff _).2 ?_
  rw [← TopCat.singularCohomologyChainCoefficientIso_hom]
  refine (ModuleCat.span_singleton_apply_eq_top_iff _).2 ?_
  rw [eulerClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _)]
  exact (ModuleCat.span_singleton_apply_eq_top_iff _).2 hspan

/-- **The first Chern class of the Hopf line generates `H²(CPⁿ; ℤ)`.** The class
`c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ)`, read in unit coefficients, spans `H²(CPⁿ; ℤ)`. -/
theorem span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top :
    Submodule.span ℤ {((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
      (hopfLineFirstChernClass n))} = ⊤ := by
  rw [hopfLineFirstChernClass_def, lineFirstChernClass_def, complexEulerClass_def]
  exact span_uliftIntegralCohomologyEquiv_eulerClass_eq_top _ _

/-- Every class of `H²(CPⁿ; ℤ)`, with coefficients `ULift ℤ`, is an integer multiple of the first
Chern class `c` of the Hopf line. -/
theorem exists_eq_zsmul_hopfLineFirstChernClass
    (u : (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∃ k : ℤ, u = k • hopfLineFirstChernClass n := by
  let e := (TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    ((span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top (n := n)).ge
      (Submodule.mem_top (x := e u)))
  exact ⟨k, e.injective (by rw [map_zsmul, ← hk]; exact int_smul_eq_zsmul _ k _)⟩

/-- For `1 ≤ n` the first Chern class of the Hopf line over `CPⁿ` has infinite order: `H²(CPⁿ; ℤ)`
is infinite cyclic, and generated by the class. -/
theorem zsmul_hopfLineFirstChernClass_injective (hn : 1 ≤ n) :
    Function.Injective fun k : ℤ ↦ k • hopfLineFirstChernClass n := by
  let e₂ := singularCohomologyEquivSelf ℤ (𝟙_ (ModuleCat.{0} ℤ)) (i := 1) hn
  let e := (TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2 ≪≫ₗ e₂
  -- A generator of `H²(CPⁿ; ℤ) ≃ ℤ` is a unit of `ℤ`, so it is nonzero.
  have h0 : (e (hopfLineFirstChernClass n) : ℤ) ≠ 0 :=
    (e₂.span_singleton_eq_top_iff_isUnit.1
      span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top).ne_zero
  intro a b hab
  have h := congrArg e hab
  simp only [map_zsmul] at h
  exact mul_right_cancel₀ h0 h

/-- The first Chern class of the Hopf line with coefficients in a commutative ring `k`: the image
in `H²(CPⁿ; k)` of the integral class `TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`
under the change of coefficients along `ℤ → k`. -/
def hopfLineClass (k : Type) [CommRing k] (n : ℕ) :
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} k)) k
      (𝟙_ (ModuleCat.{0} k)) (2 * 1) :=
  (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyRingCoefficientMap
    (Int.castRingHom k) 2 ((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
      (hopfLineFirstChernClass n))

/-- `TauCeti.ComplexProjectiveSpace.hopfLineClass` is the change of coefficients of the integral
first Chern class of the Hopf line. -/
theorem hopfLineClass_def (k : Type) [CommRing k] (n : ℕ) : hopfLineClass k n =
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyRingCoefficientMap
      (Int.castRingHom k) 2 ((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
        (hopfLineFirstChernClass n)) :=
  (rfl)

/-- **The first Chern class of the Hopf line generates `H²(CPⁿ; k)`**, for every commutative ring
`k`. For `n = 0` the module `H²(CP⁰; k)` is zero. -/
theorem span_hopfLineClass_eq_top (k : Type) [CommRing k] :
    Submodule.span k {hopfLineClass k n} = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_lt (n := 0)
      (𝟙_ (ModuleCat.{0} k)) (𝟙_ (ModuleCat.{0} k)) (m := 2 * 1) (by omega))
    exact Subsingleton.elim _ _
  · exact span_singularCohomologyRingCoefficientMap_eq_top (Int.castRingHom k) hn
      span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top

/-- **Distinct characters of the circle have distinct classes on the Hopf bundle.** For `1 ≤ n`, a
continuous character `χ` of the circle is determined by the first Chern class of the line
`S²ⁿ⁺¹ ×_χ ℂ` over `CPⁿ`. -/
theorem characterFirstChernClass_hopf_injective (hn : 1 ≤ n) :
    Function.Injective (PrincipalBundle.characterFirstChernClass (MapFiber (mk n)) :
      (Circle →ₜ* Circle) → _) := by
  have hpow (χ : Circle →ₜ* Circle) : ∃ k : ℤ, χ = ContinuousMonoidHom.id Circle ^ k := by
    obtain ⟨k, hk, -⟩ := χ.existsUnique_circle_eq_zpow
    exact ⟨k, ContinuousMonoidHom.ext fun z ↦ by simp [hk]⟩
  intro χ ψ h
  obtain ⟨a, rfl⟩ := hpow χ
  obtain ⟨b, rfl⟩ := hpow ψ
  rw [PrincipalBundle.characterFirstChernClass_zpow, PrincipalBundle.characterFirstChernClass_zpow,
    characterFirstChernClass_hopf_id] at h
  rw [zsmul_hopfLineFirstChernClass_injective hn h]

end ComplexProjectiveSpace

end TauCeti
