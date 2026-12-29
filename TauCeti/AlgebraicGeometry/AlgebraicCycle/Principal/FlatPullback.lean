/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

import Mathlib.Data.ENat.BigOperators
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.MinimalPrimes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.MinimalPrimes
import TauCeti.RingTheory.LocalRing.Length
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober

/-!
# Flat pullback of principal cycles

Let `f : X ⟶ W` be a flat morphism of pure relative dimension `n` between schemes locally of finite
type over a field `k`, with `W` integral, and let `r` be a nonzero rational function on `W`.
Flatness sends every generic point `ξ` of an irreducible component of `X` to the generic point of
`W`, so the reduced closure `V_ξ` of `ξ` maps dominantly to `W` and `r` pulls back to a nonzero
rational function `r_ξ` on `V_ξ`. The pullback of the principal cycle of `r` is the sum, over the
irreducible components of `X` counted with the lengths `ℓ(𝒪_{X,ξ})` of their generic local rings,
of the principal cycles of the `r_ξ`:

`f^* div(r) = Σ_ξ ℓ(𝒪_{X,ξ}) [div(r_ξ)]`.

This is the identity behind the compatibility of flat pullback with rational equivalence (Fulton,
*Intersection Theory*, proof of Theorem 1.7): the right-hand side is a sum of pushforwards of
principal cycles of the integral closed subschemes `V_ξ` of `X`, one for each irreducible component
of `X`. When `X` is integral there is a single term, with multiplicity one, and `V_ξ` is `X` itself
up to the canonical isomorphism, so the identity reads `f^* div(r) = div(f^* r)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullback_div_apply`: the coefficients of `f^* div(r)` are those
  of `Σ_ξ ℓ(𝒪_{X,ξ}) [div(r_ξ)]`.

* `AlgebraicGeometry.Scheme.Hom.pullback_div`: `f^* div(r) = div(f^* r)` for flat morphisms of
  locally Noetherian integral schemes, without a base field or relative-dimension assumption.

## Implementation notes

At a point `x` of `X` over `y = f x`, when `y` has codimension one in `W` and `x` is a generic point
of its fibre, the coefficient of `f^* div(r)` is `ord_y(r) · ℓ(𝒪_{X,x} ⧸ 𝔪_y 𝒪_{X,x})`, and the
commutative-algebra identity `TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum` for the
flat local homomorphism `𝒪_{W,y} ⟶ 𝒪_{X,x}` writes it as a sum over the minimal primes of
`𝒪_{X,x}`. These are the primes of the generic points `ξ ⤳ x`
(`TauCeti.AlgebraicGeometry.Scheme.minimalPrimesStalkEquiv`); the localization at such a prime is
`𝒪_{X,ξ}`, and the quotient by it is the local ring of `V_ξ` at `x`. At every other point both
coefficients vanish, by the dimension formulas `dim {x}⁻ = dim {f x}⁻ + dim {x}⁻_{X_{f x}}` and
`codim + dim = dim` on the integral schemes `W` and `V_ξ`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), §1.7 and Appendix A.2.
* The Stacks Project, Section 42.14, [Tag 02RA](https://stacks.math.columbia.edu/tag/02RA)
  (flat pullback).
-/

public section

open CategoryTheory Order Topology TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

open Scheme.IdealSheafData TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)
open TauCeti.AlgebraicGeometry.Scheme (minimalPrimesStalkEquiv
  minimalPrimesStalkEquiv_symm_apply_asIdeal ord_algebraMap_stalk
  finite_setOf_mem_genericPoints_and_specializes length_localization_eq_length_stalk_of_specializes)

variable {X W : Scheme.{u}}

namespace Scheme.Hom

section Local

open scoped Classical in
/-- The contribution of a generic point `ξ` of an irreducible component of `X` to the local
identity at `x` for an element `c` of the local ring of `W` at `f x`: when `ξ ⤳ x`, the length
`ℓ(𝒪_{X,ξ})` times the order of `c` in `𝒪_{X,x} ⧸ 𝔭_ξ`, where `𝔭_ξ` is the prime of `𝒪_{X,x}`
lying under the maximal ideal of `𝒪_{X,ξ}`; and zero otherwise. -/
private noncomputable def ordLengthSummand (f : X ⟶ W) (x : X) (c : W.presheaf.stalk (f x))
    (ξ : X) : ℕ∞ :=
  if h : ξ ⤳ x then
    Module.length (X.presheaf.stalk ξ) (X.presheaf.stalk ξ) *
      Ring.ord (X.presheaf.stalk x ⧸ (maximalIdeal (X.presheaf.stalk ξ)).comap
        (X.presheaf.stalkSpecializes h).hom) (Ideal.Quotient.mk _ (f.stalkMap x c))
  else 0

/-- Only finitely many generic points of irreducible components of a locally Noetherian scheme
specialize to a given point. -/
private lemma finite_setOf_specializes [IsLocallyNoetherian X] (x : X) :
    {ξ : genericPoints X | ξ.val ⤳ x}.Finite :=
  (finite_setOf_mem_genericPoints_and_specializes x).preimage Subtype.val_injective.injOn
    |>.subset fun ξ hξ ↦ ⟨ξ.property, hξ⟩

/-- On a locally Noetherian scheme, a function of `ordLengthSummand` vanishing at `0` is supported
on the finitely many generic points `ξ ⤳ x`. -/
private lemma support_comp_ordLengthSummand_subset [IsLocallyNoetherian X] {M : Type*} [Zero M]
    {g : ℕ∞ → M} (hg : g 0 = 0) (f : X ⟶ W) (x : X) (c : W.presheaf.stalk (f x)) :
    (Function.support fun ξ : genericPoints X ↦ g (ordLengthSummand f x c ξ.val)) ⊆
      ((finite_setOf_specializes x).toFinset : Set (genericPoints X)) := fun ξ hξ ↦ by
  rw [Set.Finite.coe_toFinset]
  by_contra h
  have h' : ¬ ξ.val ⤳ x := h
  exact hξ (by simp only [ordLengthSummand, h', ↓reduceDIte, hg])

variable [IsIntegral W] [IsLocallyNoetherian X]

/-- On an integral closed subscheme `V(I)` of `X` mapping dominantly to `W`, at a point `x'` of
codimension one, the order of the pullback of an element `c` of the local ring of `W` is the order
of the image of `c` in `𝒪_{X,x} ⧸ I_x`, the local ring of `V(I)` at `x'`. -/
private lemma ord_functionFieldMap_algebraMap (f : X ⟶ W) (I : X.IdealSheafData)
    [IsIntegral I.subscheme] [IsDominant (I.subschemeι ≫ f)] (x' : I.subscheme)
    (hx' : coheight x' = 1) (c : W.presheaf.stalk (f (I.subschemeι x'))) :
    haveI : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
    Scheme.ord ((I.subschemeι ≫ f).functionFieldMap.hom (algebraMap _ W.functionField c)) x' =
      (Ring.ord (X.presheaf.stalk (I.subschemeι x') ⧸ I.stalkIdeal (I.subschemeι x'))
        (Ideal.Quotient.mk _ (f.stalkMap _ c))).toNat := by
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have hc : (I.subschemeι ≫ f).functionFieldMap.hom
      (algebraMap (W.presheaf.stalk (f (I.subschemeι x'))) W.functionField c) =
      algebraMap _ _ ((I.subschemeι ≫ f).stalkMap x' c) :=
    functionFieldMap_algebraMap_stalk (I.subschemeι ≫ f) x' c
  have hker := I.subschemeι.ker_stalkMap_of_isClosedImmersion x'
  rw [ker_subschemeι] at hker
  rw [hc, ← I.subschemeι.ord_algebraMap_stalkMap (I.subschemeι.stalkMap_surjective x') hx' hker,
    Scheme.Hom.stalkMap_comp]
  -- The stalk map of `V(I) ⟶ X ⟶ W` at `x'` is the composite of the two stalk maps; `rw` does
  -- not see this application of a composite, whose source is the stalk at `(V(I) ⟶ W) x'`.
  rfl

/-- **The local identity, summed over the components through `x`.** For a flat morphism `f` and a
point `x` of `X`, the order of a nonzero element `c` of the local ring of `W` at `f x`, times the
length of the local ring of the fibre at `x`, is the sum over the generic points `ξ ⤳ x` of the
irreducible components of `X` of `ℓ(𝒪_{X,ξ})` times the order of `c` in `𝒪_{X,x} ⧸ 𝔭_ξ`. This is
`TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum`, reindexed along
`minimalPrimesStalkEquiv`. -/
private lemma ord_mul_length_eq_finsum (f : X ⟶ W) [Flat f] (x : X)
    {c : W.presheaf.stalk (f x)} (hc : c ≠ 0) :
    Ring.ord (W.presheaf.stalk (f x)) c * Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom) =
    ∑ᶠ ξ : genericPoints X, ordLengthSummand f x c ξ.val := by
  have hflat := Flat.stalkMap f x
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have key := TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum
    (A := W.presheaf.stalk (f x)) (B := X.presheaf.stalk x) (mem_nonZeroDivisors_of_ne_zero hc)
  rw [RingHom.algebraMap_toAlgebra] at key
  rw [key]
  -- The summand at a minimal prime is the summand at the corresponding generic point.
  have hterm (ξ : {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}) :
      Module.length (Localization.AtPrime ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal)
          (Localization.AtPrime ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal) *
        Ring.ord (X.presheaf.stalk x ⧸ ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal)
          (Ideal.Quotient.mk _ ((f.stalkMap x).hom c)) = ordLengthSummand f x c ξ.val := by
    have hP := minimalPrimesStalkEquiv_symm_apply_asIdeal ξ
    simp only [ordLengthSummand, ξ.property.right, ↓reduceDIte]
    rw [length_localization_eq_length_stalk_of_specializes ξ.property.right _ hP,
      ← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hP), Ideal.quotEquivOfEq_mk]
  calc ∑ᶠ (q : PrimeSpectrum (X.presheaf.stalk x)) (_ : q.asIdeal ∈ minimalPrimes _),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Ring.ord (X.presheaf.stalk x ⧸ q.asIdeal) (Ideal.Quotient.mk _ ((f.stalkMap x).hom c))
      = ∑ᶠ q : {q : PrimeSpectrum (X.presheaf.stalk x) // q.asIdeal ∈ minimalPrimes _},
        Module.length (Localization.AtPrime q.val.asIdeal) (Localization.AtPrime q.val.asIdeal) *
          Ring.ord (X.presheaf.stalk x ⧸ q.val.asIdeal)
            (Ideal.Quotient.mk _ ((f.stalkMap x).hom c)) :=
        (finsum_subtype_eq_finsum_cond _).symm
    _ = ∑ᶠ ξ : {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}, ordLengthSummand f x c ξ.val := by
        rw [← finsum_comp_equiv (minimalPrimesStalkEquiv x).symm]
        exact finsum_congr hterm
    _ = ∑ᶠ (ξ : X) (_ : ξ ∈ genericPoints X), ordLengthSummand f x c ξ := by
        rw [finsum_subtype_eq_finsum_cond]
        refine finsum_congr fun ξ ↦ ?_
        by_cases h : ξ ⤳ x
        · simp only [h, and_true]
        · simp only [h, and_false, ordLengthSummand, ↓reduceDIte, finsum_zero]
    _ = _ := (finsum_subtype_eq_finsum_cond _).symm

/-- `ord_mul_length_eq_finsum` read in `ℤ`, when both factors on the left are finite. -/
private lemma ord_toNat_mul_length_toNat_eq_finsum (f : X ⟶ W) [Flat f] (x : X)
    {c : W.presheaf.stalk (f x)} (hc : c ≠ 0) (hord : Ring.ord (W.presheaf.stalk (f x)) c ≠ ⊤)
    (hlen : Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom) ≠ ⊤) :
    ((Ring.ord (W.presheaf.stalk (f x)) c).toNat : ℤ) * ((Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map
        (f.stalkMap x).hom)).toNat : ℤ) =
    ∑ᶠ ξ : genericPoints X, ((ordLengthSummand f x c ξ.val).toNat : ℤ) := by
  have key := ord_mul_length_eq_finsum f x hc
  rw [finsum_eq_sum_of_support_subset _
    (support_comp_ordLengthSummand_subset (g := fun a ↦ a) rfl f x c)] at key
  rw [finsum_eq_sum_of_support_subset _
      (support_comp_ordLengthSummand_subset (g := fun a ↦ (a.toNat : ℤ)) rfl f x c),
    ← Nat.cast_mul, ← ENat.toNat_mul, key, ENat.toNat_sum, Nat.cast_sum]
  -- Every summand is bounded by the (finite) sum.
  exact fun ξ hξ ↦ ne_top_of_le_ne_top (key ▸ WithTop.mul_ne_top hord hlen)
    (Finset.single_le_sum (f := fun ξ : genericPoints X ↦ ordLengthSummand f x c ξ.val)
      (fun _ _ ↦ zero_le) hξ)

/-- At a generic point `x` of its fibre over a point of codimension one of `W`, writing
`r = p / q` in the local ring of `W` at `f x`, the coefficient of `f^* div(r)` at `x` is the
difference of the local identities `ord_toNat_mul_length_toNat_eq_finsum` for `p` and `q`. -/
private lemma ord_mul_pullbackMultiplicity_eq_finsum (f : X ⟶ W) [Flat f]
    [IsLocallyNoetherian W] (r : W.functionFieldˣ) {x : X} (hx : f.IsFiberGenericPoint x)
    (hc1 : coheight (f x) = 1) {p q : W.presheaf.stalk (f x)} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : algebraMap _ W.functionField p / algebraMap _ W.functionField q = r) :
    Scheme.ord (r : W.functionField) (f x) * (AlgebraicCycle.pullbackMultiplicity f x : ℤ) =
      ∑ᶠ ξ : genericPoints X,
        (((ordLengthSummand f x p ξ.val).toNat : ℤ) - (ordLengthSummand f x q ξ.val).toNat) := by
  have : Ring.KrullDimLE 1 (W.presheaf.stalk (f x)) := krullDimLE_of_coheight_le hc1.le
  have hlen := AlgebraicCycle.length_ne_top_of_isFiberGenericPoint f hx
  have hord {c : W.presheaf.stalk (f x)} (hc : c ≠ 0) : Ring.ord (W.presheaf.stalk (f x)) c ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc)
  rw [← hpq, Scheme.ord_div _ (Scheme.algebraMap_functionField_ne_zero hp)
      (Scheme.algebraMap_functionField_ne_zero hq), ord_algebraMap_stalk hc1,
    ord_algebraMap_stalk hc1, AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f hx,
    sub_mul, ord_toNat_mul_length_toNat_eq_finsum f x hp (hord hp) hlen,
    ord_toNat_mul_length_toNat_eq_finsum f x hq (hord hq) hlen, ← finsum_sub_distrib]
  all_goals
    exact (Finset.finite_toSet _).subset
      (support_comp_ordLengthSummand_subset (g := fun a ↦ (a.toNat : ℤ)) rfl f x _)

end Local

/-- Away from the closure of `ξ`, the pushforward of a cycle on the reduced closure of `ξ`
vanishes. -/
private lemma map_subschemeι_apply_eq_zero {ξ x : X} (h : ¬ ξ ⤳ x)
    (c : AlgebraicCycle (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme ℤ) :
    AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι height height
      c x = 0 :=
  AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _
    ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff ξ x).not.mpr h)

/-- In an integral scheme, a nonzero rational function is the image of a unit of the local ring at
the generic point. -/
private lemma exists_isUnit_algebraMap_eq [IsIntegral W] {y : W} (hy : y = genericPoint W)
    {s : W.functionField} (hs : s ≠ 0) :
    ∃ u : W.presheaf.stalk y, IsUnit u ∧ algebraMap _ W.functionField u = s := by
  subst hy
  refine ⟨s, isUnit_iff_ne_zero.mpr hs, ?_⟩
  simp [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]

/-- The coefficient at a point `x'` of codimension one of the pushforward to `X` of the principal
cycle of the pullback of `r = p / q` to an integral closed subscheme `V(I)` mapping dominantly to
`W`, computed in the local ring `𝒪_{X,x} ⧸ I_x = 𝒪_{X,x} ⧸ P` of `V(I)` at `x'`. -/
private lemma map_subschemeι_div_apply [IsIntegral W] [IsLocallyNoetherian X] (f : X ⟶ W)
    (I : X.IdealSheafData) [IsIntegral I.subscheme] [IsDominant (I.subschemeι ≫ f)]
    (x' : I.subscheme) (hx' : coheight x' = 1) {P : Ideal (X.presheaf.stalk (I.subschemeι x'))}
    (hI : I.stalkIdeal (I.subschemeι x') = P) {p q : W.presheaf.stalk (f (I.subschemeι x'))}
    (hp : p ≠ 0) (hq : q ≠ 0) (r : W.functionFieldˣ)
    (hpq : algebraMap _ W.functionField p / algebraMap _ W.functionField q = r) :
    haveI : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
    AlgebraicCycle.map I.subschemeι height height
        (div (Units.map (I.subschemeι ≫ f).functionFieldMap.hom.toMonoidHom r))
        (I.subschemeι x') =
      ((Ring.ord (X.presheaf.stalk _ ⧸ P) (Ideal.Quotient.mk _ (f.stalkMap _ p))).toNat : ℤ) -
        (Ring.ord (X.presheaf.stalk _ ⧸ P) (Ideal.Quotient.mk _ (f.stalkMap _ q))).toNat := by
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have hne {c : W.presheaf.stalk (f (I.subschemeι x'))} (hc : c ≠ 0) :
      (I.subschemeι ≫ f).functionFieldMap.hom (algebraMap _ W.functionField c) ≠ 0 :=
    (map_ne_zero _).mpr (Scheme.algebraMap_functionField_ne_zero hc)
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.coe_map,
    RingHom.coe_toMonoidHom, ← hpq, map_div₀, Scheme.ord_div _ (hne hp) (hne hq),
    ord_functionFieldMap_algebraMap f I x' hx', ord_functionFieldMap_algebraMap f I x' hx',
    ← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hI), Ideal.quotEquivOfEq_mk,
    ← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hI) (Ideal.Quotient.mk _ _),
    Ideal.quotEquivOfEq_mk]

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]

variable [IsIntegral W]

include k in
/-- **The dimension count.** For a flat morphism `f : X ⟶ W` of pure relative dimension `n` to an
integral scheme, let `x'` be a point of the reduced closure of a generic point `ξ` of `X`, with
image `x` in `X`. The codimension `c` of `x'` in that closure, the dimension `a` of `x`, and the
codimension `c_W` and dimension `b` of `f x` in `W` are natural numbers with
`c + a = c_W + b + n`: both sides are `dim W + n`, the dimension of the closure of `ξ`. -/
private lemma exists_coheight_subschemeι (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) :
    ∃ c cW a b : ℕ, coheight x' = c ∧
      coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) = cW ∧
      height ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') = a ∧
      height (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) = b ∧
      c + a = cW + b + n := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, height (genericPoint W) = N :=
    ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  have hWdim : topologicalKrullDim W = N := by
    rw [← (genericPoint_spec W).height_eq_topologicalKrullDim]
    exact_mod_cast hN
  obtain ⟨cW, b, hcW, hb, hcb⟩ := exists_coheight_height k hWdim
    (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x'))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, height ((vanishingIdeal ⟨closure {ξ},
    isClosed_closure⟩).subschemeι x') = a := ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  -- The closure of `ξ` has dimension `N + n`, since `ξ` is generic in its fibre over the generic
  -- point of `W`.
  have hgξ := f.isFiberGenericPoint_of_mem_genericPoints hξ
  have h := coheight_add_height_subschemeι_vanishingIdeal_closure_singleton k ξ x'
  rw [ha, height_eq_height_add_of_isFiberGenericPoint k f n hgξ,
    (Flat.generalizingMap f).apply_eq_genericPoint_of_mem_genericPoints f.continuous hξ, hN] at h
  have h2 : coheight x' + a = ((N + n : ℕ) : ℕ∞) := by exact_mod_cast h
  have hne : coheight x' ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at h2
    exact ENat.top_ne_natCast _ h2
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hc] at h2
  have hca : c + a = N + n := by exact_mod_cast h2
  exact ⟨c, cW, a, b, hc.symm, hcW, ha, hb, by omega⟩

include k in
/-- A point `x'` of the reduced closure of a generic point `ξ` of `X` whose image is a generic point
of its fibre has the codimension of its image in `W`. -/
private lemma coheight_subschemeι_eq (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme)
    (hx : f.IsFiberGenericPoint ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) :
    coheight x' =
      coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) := by
  obtain ⟨c, cW, a, b, hc, hcW, ha, hb, h⟩ := exists_coheight_subschemeι k f n hξ x'
  have hab := height_eq_height_add_of_isFiberGenericPoint k f n hx
  rw [ha, hb] at hab
  have : a = b + n := by exact_mod_cast hab
  rw [hc, hcW, (by omega : c = cW)]

include k in
/-- A point `x'` of the reduced closure of a generic point `ξ` of `X` whose image is not a generic
point of its fibre has larger codimension than its image in `W`. -/
private lemma coheight_lt_coheight_subschemeι (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))]
    (n : ℕ) [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme)
    (hx : ¬ f.IsFiberGenericPoint
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) :
    coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) <
      coheight x' := by
  obtain ⟨c, cW, a, b, hc, hcW, ha, hb, h⟩ := exists_coheight_subschemeι k f n hξ x'
  have hab := height_lt_height_add_of_not_isFiberGenericPoint k f n hx
  rw [ha, hb] at hab
  have : a < b + n := by exact_mod_cast hab
  rw [hc, hcW]
  exact_mod_cast (by omega : cW < c)

include k in
/-- Unless `x` is a generic point of its fibre over a point of codimension one of `W`, the
pushforward of the principal cycle of `r_ξ` from the reduced closure of `ξ` vanishes at `x`: either
`x` does not have codimension one in that closure, or it lies over the generic point of `W`, where
`r` is a unit. -/
private lemma map_subschemeι_div_apply_eq_zero (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))]
    (n : ℕ) [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    [IsDominant ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f)]
    [IsLocallyNoetherian (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme]
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) (r : W.functionFieldˣ)
    (hx : ¬ (f.IsFiberGenericPoint ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')
      ∧ coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) = 1)) :
    AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι height height
      (div (Units.map ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫
        f).functionFieldMap.hom.toMonoidHom r))
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') = 0 := by
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.coe_map]
  by_cases hc1 : coheight x' = 1
  · -- Then `f x` has codimension zero: its codimension is that of `x'` at a generic point of the
    -- fibre, which is excluded, and smaller otherwise.
    have hcW0 : coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) =
        0 := by
      by_cases hfib : f.IsFiberGenericPoint
          ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')
      · exact absurd ((coheight_subschemeι_eq k f n hξ x' hfib).symm.trans hc1)
          fun h1 ↦ hx ⟨hfib, h1⟩
      · exact Order.lt_one_iff.mp (hc1 ▸ coheight_lt_coheight_subschemeι k f n hξ x' hfib)
    have hgen := (genericPoint_spec W).specializes
      (Set.mem_univ (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')))
    have h1 : f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') ⤳
        genericPoint W :=
      coheight_eq_zero.mp hcW0 hgen
    obtain ⟨u, hu, hur⟩ := exists_isUnit_algebraMap_eq
      (y := ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f) x')
      (h1.antisymm hgen).eq r.ne_zero
    rw [RingHom.coe_toMonoidHom, ← hur, functionFieldMap_algebraMap_stalk,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map _)]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hc1]

/-- **Flat pullback of a principal cycle** (Fulton, *Intersection Theory*, proof of Theorem 1.7).
Let `f : X ⟶ W` be a flat morphism of pure relative dimension `n` between schemes locally of finite
type over a field `k`, with `W` integral, and let `r` be a nonzero rational function on `W`. For
each generic point `ξ` of an irreducible component of `X`, `f` maps the reduced closure `V_ξ` of `ξ`
dominantly to `W` (`Scheme.Hom.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp`), so
`r` pulls back to a nonzero rational function `r_ξ` on `V_ξ`. The coefficient at every point `x` of
the pullback `f^* div(r)` is that of `Σ_ξ ℓ(𝒪_{X,ξ}) · [div(r_ξ)]`, the sum running over the
(finitely many) `ξ` that generize `x`. -/
theorem pullback_div_apply (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] (r : W.functionFieldˣ) (x : X) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    AlgebraicCycle.pullback f (div r) x =
      ∑ᶠ ξ : genericPoints X,
        haveI := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
          (Flat.generalizingMap f) ξ.property
        haveI : IsLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
          LocallyOfFiniteType.isLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
        ((Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val)).toNat : ℤ) *
          AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
            height height (div (Units.map
              ((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫
                f).functionFieldMap.hom.toMonoidHom r)) x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  rw [AlgebraicCycle.pullback_apply, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  by_cases hmain : f.IsFiberGenericPoint x ∧ coheight (f x) = 1
  · -- At a generic point of a fibre over a point of codimension one, write `r = p / q` and compare
    -- the two sides component by component.
    obtain ⟨p, q, hq, hpq⟩ :=
      IsFractionRing.div_surjective (A := W.presheaf.stalk (f x)) (r : W.functionField)
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hpq
      exact r.ne_zero hpq.symm
    rw [ord_mul_pullbackMultiplicity_eq_finsum f r hmain.1 hmain.2 hp0 hq0 hpq]
    refine finsum_congr fun ξ ↦ ?_
    by_cases h : ξ.val ⤳ x
    · obtain ⟨x', rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff _ x).mpr h
      have := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
        (Flat.generalizingMap f) ξ.property
      rw [map_subschemeι_div_apply f _ x'
        ((coheight_subschemeι_eq k f n ξ.property x' hmain.1).trans hmain.2)
        (stalkIdeal_vanishingIdeal_closure_singleton_of_specializes h) hp0 hq0 r hpq]
      simp only [ordLengthSummand, h, ↓reduceDIte, ENat.toNat_mul, Nat.cast_mul]
      ring
    · simp only [ordLengthSummand, h, ↓reduceDIte, ENat.toNat_zero, Nat.cast_zero, sub_zero,
        map_subschemeι_apply_eq_zero h, mul_zero]
  -- Elsewhere both sides vanish.
  have hlhs : Scheme.ord (r : W.functionField) (f x) *
      (AlgebraicCycle.pullbackMultiplicity f x : ℤ) = 0 := by
    by_cases hx : f.IsFiberGenericPoint x
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one fun h ↦ hmain ⟨hx, h⟩, zero_mul]
    · rw [AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f hx, Nat.cast_zero,
        mul_zero]
  rw [hlhs]
  refine (finsum_eq_zero_of_forall_eq_zero fun ξ ↦ ?_).symm
  by_cases h : ξ.val ⤳ x
  · obtain ⟨x', rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff _ x).mpr h
    have := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
      (Flat.generalizingMap f) ξ.property
    have : IsLocallyNoetherian (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian
        (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
    rw [map_subschemeι_div_apply_eq_zero k f n ξ.property x' r hmain, mul_zero]
  · rw [map_subschemeι_apply_eq_zero h, mul_zero]

end OverField

section Integral

variable [IsIntegral X] [IsIntegral W] [IsLocallyNoetherian X] [IsLocallyNoetherian W]

/-- The order of the image of a local element under a flat map is multiplied by the
pullback multiplicity at the point. -/
private lemma ord_stalkMap_eq_mul_pullbackMultiplicity (f : X ⟶ W) [Flat f]
    {x : X} (c : W.presheaf.stalk (f x)) :
    X.ord (algebraMap _ X.functionField (f.stalkMap x c)) x =
      W.ord (algebraMap _ W.functionField c) (f x) *
        (AlgebraicCycle.pullbackMultiplicity f x : ℤ) := by
  by_cases hy : coheight (f x) = 1
  · have hcodim : coheight x = 1 ↔ f.IsFiberGenericPoint x := by
      have : QuasiSober (f ⁻¹' {f x}) := (f.fiberHomeo (f x)).symm.isOpenEmbedding.quasiSober
      have hfiber : f.IsFiberGenericPoint x ↔
          coheight (⟨x, rfl⟩ : f ⁻¹' {f x}) = 0 := by
        rw [f.isFiberGenericPoint_iff, ← TauCeti.isMax_iff_mem_genericPoints]
        rw [← specializationPreorder_subtype]
        exact (@coheight_eq_zero _ (specializationPreorder (f ⁻¹' {f x})) ⟨x, rfl⟩).symm
      rw [f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f), hy, hfiber]
      exact ⟨fun h ↦ ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
        (h.trans (add_zero 1).symm), fun h ↦ by rw [h, add_zero]⟩
    by_cases hx' : coheight x = 1
    · have hlen := IsLocalRing.length_quotient_map_comp
        (RingHom.id (W.presheaf.stalk (f x))) (f.stalkMap x).hom (Flat.stalkMap f x)
        (Ideal.span {c})
      rw [RingHom.comp_id, Ideal.map_span, Set.image_singleton, Ideal.map_id] at hlen
      rw [ord_algebraMap_stalk hx', ord_algebraMap_stalk hy,
        AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f (hcodim.mp hx'),
        ← Nat.cast_mul, ← ENat.toNat_mul]
      exact congrArg (fun a : ℕ∞ ↦ (a.toNat : ℤ)) hlen
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx',
        AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f
          (fun h ↦ hx' (hcodim.mpr h)),
        Nat.cast_zero, mul_zero]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy, zero_mul]
    by_cases hx : coheight x = 1
    · have hle : coheight (f x) ≤ 1 := by
        rw [← hx, f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f)]
        exact le_self_add
      have hzero := Order.lt_one_iff.mp (lt_of_le_of_ne hle hy)
      have hgeneric := TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
        (coheight_eq_zero.mp hzero)
      have hfield : IsField (W.presheaf.stalk (f x)) :=
        isField_stalk_of_closure_mem_irreducibleComponents W (f x) (by
          rw [hgeneric, genericPoint_closure, irreducibleComponents_eq_singleton]
          exact Set.mem_singleton _)
      rcases eq_or_ne c 0 with rfl | hc
      · simp only [map_zero, Scheme.ord_zero, Pi.zero_apply]
      · let := hfield.toField
        exact Scheme.ord_algebraMap_eq_zero_of_isUnit
          ((isUnit_iff_ne_zero.mpr hc).map (f.stalkMap x).hom)
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

/-- **Flat pullback of a principal cycle on integral schemes.** For a flat morphism of locally
Noetherian integral schemes, `f^* div(r) = div(f^* r)`. No base field, finite-type or
relative-dimension hypothesis is required. -/
@[simp]
theorem pullback_div (f : X ⟶ W) [Flat f] (r : W.functionFieldˣ) :
    haveI : IsDominant f :=
      f.isMaximallyDominating_iff_isDominant.mp f.isMaximallyDominating_of_flat
    AlgebraicCycle.pullback f (div r) = div (Units.map f.functionFieldMap.hom.toMonoidHom r) := by
  have : IsDominant f := f.isMaximallyDominating_iff_isDominant.mp f.isMaximallyDominating_of_flat
  ext x
  rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.div_apply, AlgebraicCycle.div_apply]
  simp only [Units.coe_map, RingHom.coe_toMonoidHom]
  obtain ⟨p, q, hq, hpq⟩ :=
    IsFractionRing.div_surjective (A := W.presheaf.stalk (f x)) (r : W.functionField)
  have hq0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hpq
    exact r.ne_zero hpq.symm
  have hnz (c : W.presheaf.stalk (f x)) (hc : c ≠ 0) :
      algebraMap _ X.functionField (f.stalkMap x c) ≠ 0 := by
    rw [← f.functionFieldMap_algebraMap_stalk]
    exact (map_ne_zero f.functionFieldMap.hom).mpr (Scheme.algebraMap_functionField_ne_zero hc)
  rw [← hpq, map_div₀, f.functionFieldMap_algebraMap_stalk,
    f.functionFieldMap_algebraMap_stalk,
    Scheme.ord_div _ (Scheme.algebraMap_functionField_ne_zero hp0)
      (Scheme.algebraMap_functionField_ne_zero hq0),
    Scheme.ord_div _ (hnz p hp0) (hnz q hq0),
    ord_stalkMap_eq_mul_pullbackMultiplicity f,
    ord_stalkMap_eq_mul_pullbackMultiplicity f, sub_mul]

end Integral

end Scheme.Hom

end AlgebraicGeometry
