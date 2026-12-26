/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Exact.Resolution.Basic
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.Single.Cokernel
import TauCeti.CategoryTheory.Exact.Resolution.OfChainComplex
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Additive functions along a finite resolution

Let `Q` be a property of objects such that in every conflation `X₁ ↪ X₂ ↠ X₃` with `X₁` and `X₂` in
`Q` the quotient `X₃` is in `Q`, and let `v` be a function into an abelian group with
`v X₂ = v X₁ + v X₃` for these conflations. If `X` has a finite resolution
`0 ⟶ Kₙ ⟶ ⋯ ⟶ K₀ ⟶ X ⟶ 0` with terms in `Q`, then

`v X = v K₀ - v K₁ + ⋯ + (-1)ⁿ v Kₙ`.

This is proved for the finite resolutions of an exact category, and then for a chain complex in an
abelian category with a quasi-isomorphism to an object placed in degree `0`. In the abelian case it
is also stated that `X` satisfies the property.

The property `Q` need not be closed under kernels, or under cokernels of morphisms that are not
monomorphisms. An example is the class of sheaves of modules on a scheme over a field whose
cohomology is finite-dimensional and vanishes in large degrees, with `v` the Euler characteristic.
When `Q` is closed under all kernels and cokernels,
`HomologicalComplex.sum_χ_smul_X_eq_sum_χ_smul_homology` treats complexes that are not exact.

## Main results

* `TauCeti.ExactStructure.FiniteResolution.foldAlternating_eq_of_additive`: the alternating fold of
  an additive function along a finite resolution of `X` is its value at `X`.
* `CategoryTheory.ObjectProperty.prop_of_quasiIso`: let `P` be a property of objects of an abelian
  category which passes to the cokernel of a monomorphism between objects satisfying it. Then an
  object with a finite resolution by objects satisfying `P` satisfies `P`.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.eq_sum_of_quasiIso`: for such `P`, the value at this
  object of a function additive on `P` is the alternating sum of its values on the terms of the
  resolution.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS (2013), Chapter II, Proposition 7.5 and the proof of Theorem 7.6, for the
  same formula in the Grothendieck group of a class closed under kernels of surjections.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure.FiniteResolution

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C}

/-- **An additive function along a finite resolution.** Let `Q` be a property containing `P` and
closed under the quotients of conflations with first two terms in `Q`, and let `v` be additive on
the conflations with terms in `Q`. Then the alternating fold of `v` along a finite `P`-resolution
of `X` is `v X`. -/
theorem foldAlternating_eq_of_additive {G : Type*} [AddCommGroup G] {v : C → G} (hPQ : P ≤ Q)
    (hQ : ∀ S : ShortComplex C, E.Conflation S → Q S.X₁ → Q S.X₂ → Q S.X₃)
    (hv : ∀ S : ShortComplex C, E.Conflation S → Q S.X₁ → Q S.X₂ → Q S.X₃ →
      v S.X₂ = v S.X₁ + v S.X₃)
    {X : C} (r : E.FiniteResolution P X) : (r.foldAlternating fun Z _ ↦ v Z) = v X := by
  induction r with
  | base hX => rw [foldAlternating_base]
  | step hY i p zero hp r ih =>
    have hK := E.admitsFiniteResolution_induction P hPQ
      (fun hY _ _ _ hS hK ↦ hQ _ hS hK (hPQ _ hY))
      ((E.admitsFiniteResolution_iff P).2 ⟨r⟩)
    rw [foldAlternating_step, ih, hv _ hp hK (hPQ _ hY) (hQ _ hp hK (hPQ _ hY)),
      add_sub_cancel_left]

end TauCeti.ExactStructure.FiniteResolution

namespace CategoryTheory.ObjectProperty

open TauCeti TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}

variable (hP : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
  {X : C} {K : ChainComplex C ℕ} (π : K ⟶ (ChainComplex.single₀ C).obj X) [QuasiIso π]
  {n : ℕ} (hn : IsZero (K.X (n + 1))) (hK : ∀ i ≤ n, P (K.X i))

include hP π hn hK

/-- Let `P` be a property of objects of an abelian category which holds for the cokernel of a
monomorphism between objects satisfying it. If a chain complex `K` with `Kₙ₊₁ = 0` resolves `X`, and
`K₀, …, Kₙ` satisfy `P`, then `X` satisfies `P`. -/
theorem prop_of_quasiIso : P X := by
  have := P.isClosedUnderIsomorphisms_of_prop_X₃ hP
  -- The term of `X[0]` in degree `0` is `X` by definition (`ChainComplex.single₀_obj_zero`).
  exact admitsFiniteResolution_induction _ P le_rfl
    (fun hY _ _ _ hS hK ↦ hP _ ((abelian_conflation _).1 hS) hK hY)
    ((admitsFiniteResolution_iff _ P).2 ⟨.ofChainComplex (ChainComplex.exact_f_zero_of_quasiIsoAt π)
      (fun i _ ↦ ChainComplex.exact_succ_of_quasiIsoAt π i) hn hK⟩)

/-- **An additive function along a resolution by a chain complex.** Let `P` be a property of objects
of an abelian category which holds for the cokernel of a monomorphism between objects satisfying it,
and `v` a function additive on short exact sequences in `P`. If a chain complex `K` with `Kₙ₊₁ = 0`
resolves `X`, and `K₀, …, Kₙ` satisfy `P`, then `v X = ∑_{i ≤ n} (-1)ⁱ v Kᵢ`. -/
theorem IsAdditiveOn.eq_sum_of_quasiIso {G : Type*} [AddCommGroup G] {v : C → G}
    (hv : P.IsAdditiveOn v) : v X = ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • v (K.X i) := by
  have := P.isClosedUnderIsomorphisms_of_prop_X₃ hP
  have : P.ContainsZero := ⟨0, isZero_zero C, P.prop_zero_of_prop_X₃ hP (hK 0 n.zero_le)⟩
  -- The term of `X[0]` in degree `0` is `X` by definition (`ChainComplex.single₀_obj_zero`).
  let r : (ExactStructure.abelian C).FiniteResolution P X :=
    .ofChainComplex (ChainComplex.exact_f_zero_of_quasiIsoAt π)
      (fun i _ ↦ ChainComplex.exact_succ_of_quasiIsoAt π i) hn hK
  rw [← r.foldAlternating_eq_of_additive (v := v) le_rfl
      (fun S hS ↦ hP S ((abelian_conflation S).1 hS))
      fun S hS ↦ hv.map_shortExact ((abelian_conflation S).1 hS),
    FiniteResolution.foldAlternating_ofChainComplex _ _ _ _ _ fun e hY _ ↦ hv.eq_of_iso e hY,
    Finset.sum_range]

end CategoryTheory.ObjectProperty
