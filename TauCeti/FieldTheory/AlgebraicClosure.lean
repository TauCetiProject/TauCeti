/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LinearDisjoint
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Relative algebraic closure: finiteness and extension of scalars

Let `K / k` be a field extension, and write `algebraicClosure k K` for the relative algebraic
closure of `k` in `K`: the elements of `K` algebraic over `k`.

If `K / k` is finitely generated (`Algebra.EssFiniteType k K`), then `algebraicClosure k K` is a
finite extension of `k`. Choose a transcendence basis `x` of `K / k`. It stays algebraically
independent over the algebraic extension `algebraicClosure k K`, which makes
`algebraicClosure k K` linearly disjoint from the polynomial ring `k[x]` inside `K`. So
`[algebraicClosure k K : k]` is the rank of `k[x][algebraicClosure k K]` over `k[x]`, which is at
most the rank of `K` over `k[x]`, that is, the degree of `K` over the fraction field `k(x)`. That
degree is finite because `K` is a finitely generated algebraic extension of `k(x)`. This
finiteness is what reduces integral closures in finitely generated field extensions to integral
closures in finite ones, as in Stacks, Lemma 10.162.2 (03GH).

Second, let `L` be an algebraically closed field containing `k`. If `K ⊗[k] L` is a domain, then
`k` is algebraically closed in `K`: the relative algebraic closure `algebraicClosure k K` is `⊥`.

Indeed, `E = algebraicClosure k K` is algebraic over `k`, and `L ⊗[k] E` embeds in the domain
`L ⊗[k] K` because every `k`-module is flat. So `L ⊗[k] E` is a domain that is integral over the
algebraically closed field `L`, hence equal to `L`; comparing dimensions, `[E : k] = 1`.

This is the field-theoretic content of the fact that the function field of a geometrically
integral scheme over `k` contains no nontrivial algebraic extension of `k`: there `K ⊗[k] L` is a
localization of the ring of functions on an affine open of the base change of the scheme to `L`,
which is integral.

Conversely, exact constants ensure that `K ⊗[k] L` is a domain for every separable algebraic
extension `L / k`. This follows from
`TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn`, by embedding `L` in an algebraic
closure of `K`, and Mathlib's `IntermediateField.LinearDisjoint.isDomain`.

## Main results

* `AlgebraicIndependent.linearDisjoint_algebraicClosure`: an algebraically independent family
  generates a subalgebra linearly disjoint from the relative algebraic closure.
* `TauCeti.finiteDimensional_algebraicClosure`: the relative algebraic closure of `k` in a
  finitely generated field extension is finite over `k`.
* `TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn`: `k` is integrally closed in `K` if
  and only if `algebraicClosure k K = ⊥`.
* `Subfield.algebraicClosure_toSubfield_le`: a relatively algebraically closed subfield contains the
  relative algebraic closure of each smaller subfield, in particular the constant field.
* `TauCeti.isIntegrallyClosedIn_of_isDomain_tensorProduct` and
  `TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct`: if `A ⊗[k] L` is a domain for an
  algebraically closed field `L` over `k`, then `k` is integrally closed in the commutative
  `k`-algebra `A` (and `algebraicClosure k K = ⊥` when `K` is a field).
* `TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn`: exact constants give a domain after
  a separable algebraic extension of scalars, and
  `TauCeti.isField_tensorProduct_of_isIntegrallyClosedIn`: this domain is a field.
* `TauCeti.map_mem_algebraicClosure_of_finite`: a multiplicative map sends the elements algebraic
  over a finite field to algebraic elements, even if it does not preserve the field.
* `TauCeti.countable_algebraicClosure`: the relative algebraic closure of a countable field is
  countable.
* `TauCeti.integralClosure_eq_map_integralClosure_algebraicClosure`: for fields `k ⊆ K` over a
  ring `R`, the integral closure of `R` in `K` is the integral closure of `R` in
  `algebraicClosure k K`, read in `K`.
* `TauCeti.isAlgebraic_rat_algebraicClosure`: the algebraic closure of `ℚ` in a field `K` is
  algebraic over `ℚ` for the `ℚ`-algebra structure `DivisionRing.toRatAlgebra` that instance
  search finds on it, which differs from the intermediate field's own structure.

## References

* [Stacks Project, Lemma 10.162.2 (03GH)](https://stacks.math.columbia.edu/tag/03GH), whose proof
  uses the finiteness of the algebraic part of a finitely generated field extension.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open scoped TensorProduct

section Finite

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A family `x` of elements of `K` algebraically independent over `k` generates a subalgebra
`k[x]` linearly disjoint from the relative algebraic closure of `k` in `K`: the multiplication map
`algebraicClosure k K ⊗[k] k[x] → K` is injective. -/
theorem AlgebraicIndependent.linearDisjoint_algebraicClosure {ι : Type*} {x : ι → K}
    (hx : AlgebraicIndependent k x) :
    (algebraicClosure k K).toSubalgebra.LinearDisjoint (Algebra.adjoin k (Set.range x)) := by
  set A := (algebraicClosure k K).toSubalgebra
  have : Algebra.IsAlgebraic k A := (inferInstance : Algebra.IsAlgebraic k (algebraicClosure k K))
  -- Through `k[x] ≃ k[X]` and `A ⊗[k] k[X] ≃ A[X]`, the multiplication map becomes evaluation at
  -- `x` on `A[X]`, which is injective since `x` stays algebraically independent over `A`.
  let f : A ⊗[k] Algebra.adjoin k (Set.range x) →ₐ[k] K :=
    ((MvPolynomial.aeval x).restrictScalars k).comp
      (((MvPolynomial.algebraTensorAlgEquiv (σ := ι) k A).toAlgHom.restrictScalars k).comp
        (Algebra.TensorProduct.congr AlgEquiv.refl hx.aevalEquiv.symm).toAlgHom)
  have hf : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.mp (hx.extendScalars A)).comp
      ((MvPolynomial.algebraTensorAlgEquiv (σ := ι) k A).injective.comp
        (Algebra.TensorProduct.congr AlgEquiv.refl hx.aevalEquiv.symm).injective)
  have : A.mulMap (Algebra.adjoin k (Set.range x)) = f := by
    refine Algebra.TensorProduct.ext' fun a b ↦ ?_
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective b
    simp [f, MvPolynomial.aeval_map_algebraMap, Algebra.smul_def]
  rw [Subalgebra.linearDisjoint_iff_injective, this]
  exact hf

namespace TauCeti

/-- The relative algebraic closure of `k` in a finitely generated field extension `K` is a finite
extension of `k`. -/
instance finiteDimensional_algebraicClosure [Algebra.EssFiniteType k K] :
    FiniteDimensional k (algebraicClosure k K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  set B := Algebra.adjoin k (Set.range ((↑) : s → K))
  set F := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  -- `K` is a finite extension of the fraction field `F = k(s)` of `B = k[s]`.
  have : Algebra.IsAlgebraic F K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType F K := .of_comp k F K
  have : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hK : Module.rank B K < Cardinal.aleph0 := by
    rw [← IsFractionRing.rank_right_eq B F K]
    exact Module.rank_lt_aleph0 F K
  -- By linear disjointness, `[algebraicClosure k K : k]` is the rank of a `B`-submodule of `K`.
  have hle := Submodule.rank_le (Subalgebra.toSubmodule
    (Algebra.adjoin B ((algebraicClosure k K).toSubalgebra : Set K)))
  have : Module.rank k (algebraicClosure k K).toSubalgebra < Cardinal.aleph0 :=
    hs.1.linearDisjoint_algebraicClosure.adjoin_rank_eq_rank_left ▸ hle.trans_lt hK
  exact Module.rank_lt_aleph0_iff.mp this

end TauCeti

end Finite

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `k` is integrally closed in `K` exactly when no element of `K` outside `k` is algebraic over
`k`, that is, when `algebraicClosure k K = ⊥`. -/
theorem algebraicClosure_eq_bot_iff_isIntegrallyClosedIn :
    algebraicClosure k K = ⊥ ↔ IsIntegrallyClosedIn k K := by
  rw [← IsIntegrallyClosedIn.integralClosure_eq_bot_iff K (algebraMap k K).injective,
    ← algebraicClosure_toSubalgebra, ← IntermediateField.bot_toSubalgebra,
    IntermediateField.toSubalgebra_inj]

/-- A field with exact constants stays a domain after extending scalars by a separable
algebraic extension of the constants. -/
theorem isDomain_tensorProduct_of_isIntegrallyClosedIn (hex : IsIntegrallyClosedIn k K)
    (L : Type*) [Field L] [Algebra k L] [Algebra.IsSeparable k L] :
    IsDomain (K ⊗[k] L) := by
  let e : L →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  algebraize [e.toRingHom]
  have : IsScalarTower k L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  have h := linearDisjoint_fieldRange_of_isIntegrallyClosedIn
    (k' := L) (E := AlgebraicClosure K) hex
  have : IsDomain (e.fieldRange ⊗[k] K) := h.isDomain
  exact ((Algebra.TensorProduct.congr e.equivFieldRange.symm (AlgEquiv.refl : K ≃ₐ[k] K)).trans
    (Algebra.TensorProduct.comm k L K)).symm.toMulEquiv.isDomain

/-- A field with exact constants stays a field after extending scalars by a separable algebraic
extension of the constants. -/
theorem isField_tensorProduct_of_isIntegrallyClosedIn (hex : IsIntegrallyClosedIn k K)
    (L : Type*) [Field L] [Algebra k L] [Algebra.IsSeparable k L] : IsField (K ⊗[k] L) :=
  have := isDomain_tensorProduct_of_isIntegrallyClosedIn hex L
  Algebra.TensorProduct.isField_of_isAlgebraic k K L (.inr inferInstance)

/-- If `A ⊗[k] L` is a domain for some algebraically closed field `L` over `k`, then `k` is
integrally closed in the commutative `k`-algebra `A`. -/
theorem isIntegrallyClosedIn_of_isDomain_tensorProduct {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] [IsDomain (A ⊗[k] L)] :
    IsIntegrallyClosedIn k A := by
  have : Nontrivial A :=
    (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] L).domain_nontrivial
  let E := integralClosure k A
  -- `L ⊗[k] E` is a subring of the domain `L ⊗[k] A`, since `L` is flat over the field `k`.
  let f : L ⊗[k] E →ₐ[L] L ⊗[k] A := Algebra.TensorProduct.map (AlgHom.id L L) E.val
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) E.val.toLinearMap
      Subtype.val_injective
  have : IsDomain (L ⊗[k] A) :=
    (Algebra.TensorProduct.comm k A L).toMulEquiv.isDomain_iff.mp inferInstance
  have : IsDomain (L ⊗[k] E) := hf.isDomain f.toRingHom
  -- A domain integral over the algebraically closed field `L` is `L` itself.
  have hrank := (LinearEquiv.ofBijective (Algebra.linearMap L (L ⊗[k] E))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := L ⊗[k] E))).lift_rank_eq
  rw [Module.rank_self, Module.rank_baseChange, Cardinal.lift_one, Cardinal.lift_lift,
    eq_comm, Cardinal.lift_eq_one] at hrank
  exact (IsIntegrallyClosedIn.integralClosure_eq_bot_iff A (algebraMap k A).injective).mp
    (Subalgebra.eq_bot_of_rank_le_one hrank.le)

/-- If `K ⊗[k] L` is a domain for some algebraically closed field `L` over `k`, then `k` is
algebraically closed in `K`. -/
theorem algebraicClosure_eq_bot_of_isDomain_tensorProduct (L : Type*) [Field L] [Algebra k L]
    [IsAlgClosed L] [IsDomain (K ⊗[k] L)] : algebraicClosure k K = ⊥ :=
  algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr
    (isIntegrallyClosedIn_of_isDomain_tensorProduct (k := k) (A := K) L)

/-- A multiplicative map between fields sends an element algebraic over a finite field `k` to an
element algebraic over any base field `k'` of the target, even if it does not map `k` to `k'`. -/
theorem map_mem_algebraicClosure_of_finite {k' K' G : Type*} [Finite k] [Field k'] [Field K']
    [Algebra k' K'] [FunLike G K K'] [MonoidHomClass G K K'] (f : G) {x : K}
    (hx : x ∈ algebraicClosure k K) : f x ∈ algebraicClosure k' K' :=
  mem_algebraicClosure_iff'.2 ((mem_algebraicClosure_iff'.1 hx).map_of_finite f)

/-- The relative algebraic closure of a countable field `k` in `K` is countable: there are only
countably many polynomials over `k`, each with finitely many roots. -/
instance countable_algebraicClosure [Countable k] : Countable (algebraicClosure k K) :=
  Set.Countable.to_subtype <|
    (Algebraic.countable k K).mono (s₁ := algebraicClosure k K) fun _ ↦ mem_algebraicClosure_iff.mp

end TauCeti

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The algebraic closure of `ℚ` in `K` is algebraic over `ℚ`. Since the intermediate field has
characteristic zero, instance search finds the `ℚ`-algebra structure `DivisionRing.toRatAlgebra`
on it rather than its own, so Mathlib's `algebraicClosure.isAlgebraic` does not apply directly. -/
instance isAlgebraic_rat_algebraicClosure : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := by
  have h := algebraicClosure.isAlgebraic (F := ℚ) (E := K)
  rwa [Subsingleton.elim (algebraicClosure ℚ K).algebra' DivisionRing.toRatAlgebra] at h

end TauCeti

namespace TauCeti

variable (R k K : Type*) [CommRing R] [Field k] [Field K] [Algebra R k] [Algebra k K]
  [Algebra R K] [IsScalarTower R k K]

/-- For a tower `R → k → K` with `k` and `K` fields, every element of `K` integral over `R` is
algebraic over `k`, so the integral closure of `R` in `K` is the image in `K` of the integral
closure of `R` in the relative algebraic closure `algebraicClosure k K`. -/
theorem integralClosure_eq_map_integralClosure_algebraicClosure :
    integralClosure R K = (integralClosure R (algebraicClosure k K)).map
      ((algebraicClosure k K).val.restrictScalars R) := by
  ext x
  rw [mem_integralClosure_iff, Subalgebra.mem_map]
  refine ⟨fun hx ↦ ⟨⟨x, mem_algebraicClosure_iff'.2 hx.tower_top⟩, ?_, rfl⟩, ?_⟩
  · exact (isIntegral_algHom_iff ((algebraicClosure k K).val.restrictScalars R)
      Subtype.val_injective).1 hx
  · rintro ⟨y, hy, rfl⟩
    exact hy.map _

end TauCeti

namespace Subfield

variable {K : Type*} [Field K] {S T : Subfield K}

/-- A subfield `T` of `K` that is relatively algebraically closed in `K` contains the relative
algebraic closure in `K` of every smaller subfield `S`. For `S = ⊥` this says that `T` contains the
constant field `algebraicClosure (⊥ : Subfield K) K` of `K`. -/
theorem algebraicClosure_toSubfield_le (h : S ≤ T) (hT : IsIntegrallyClosedIn T K) :
    (algebraicClosure S K).toSubfield ≤ T := by
  intro x hx
  obtain ⟨p, hp, hpx⟩ := (mem_algebraicClosure_iff.mp hx : IsAlgebraic S x)
  have hx' : IsAlgebraic T x := ⟨p.map (inclusion h),
    (Polynomial.map_ne_zero_iff (inclusion h).injective).mpr hp, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx⟩
  obtain ⟨y, rfl⟩ := (isIntegrallyClosedIn_iff.mp hT).2 hx'.isIntegral
  exact y.property

end Subfield
