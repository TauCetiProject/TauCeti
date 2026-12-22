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
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.MinimalPrimes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.MinimalPrimes
import TauCeti.RingTheory.OrderOfVanishing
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
* `AlgebraicGeometry.Scheme.Hom.isDominant_subschemeι_vanishingIdeal_closure_comp`: for a
  generalizing morphism to an irreducible scheme, the reduced closure of a generic point of the
  source maps dominantly to the target.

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
  finite_setOf_mem_genericPoints_and_specializes)

variable {X W : Scheme.{u}}

/-- A generalizing morphism, for instance a flat one, sends the generic point of every irreducible
component of its source to the generic point of an irreducible target. -/
private lemma apply_eq_genericPoint_of_mem_genericPoints [IrreducibleSpace W] (f : X ⟶ W)
    (hf : GeneralizingMap f) {ξ : X} (hξ : ξ ∈ genericPoints X) : f ξ = genericPoint W :=
  (TauCeti.mem_genericPoints_iff.mp (hf.mapsTo_genericPoints f.continuous hξ) _
    ((genericPoint_spec W).specializes (Set.mem_univ (f ξ)))).symm

/-- For a generalizing morphism `f : X ⟶ W` to an irreducible scheme, for instance a flat one, the
reduced closure of the generic point `ξ` of an irreducible component of `X` maps dominantly to
`W`. -/
theorem Scheme.Hom.isDominant_subschemeι_vanishingIdeal_closure_comp [IrreducibleSpace W]
    (f : X ⟶ W) (hf : GeneralizingMap f) {ξ : X} (hξ : ξ ∈ genericPoints X) :
    IsDominant ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f) := by
  rw [isDominant_iff_genericPoint_eq, Scheme.Hom.comp_apply,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton,
    apply_eq_genericPoint_of_mem_genericPoints f hf hξ]

namespace Scheme.Hom

section Local

/-- The local ring of a scheme at the generic point `ξ` of an irreducible component through `x` is
the localization of `𝒪_{X,x}` at the corresponding minimal prime, so the two have the same
length. -/
private lemma length_localization_eq {x ξ : X} (h : ξ ⤳ x) (P : Ideal (X.presheaf.stalk x))
    [P.IsPrime] (hP : P = (maximalIdeal (X.presheaf.stalk ξ)).comap
      (X.presheaf.stalkSpecializes h).hom) :
    Module.length (Localization.AtPrime P) (Localization.AtPrime P) =
      Module.length (X.presheaf.stalk ξ) (X.presheaf.stalk ξ) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk ξ) P :=
    hP ▸ TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  let σ : Localization.AtPrime P ≃+* X.presheaf.stalk ξ :=
    (IsLocalization.algEquiv P.primeCompl _ _).toRingEquiv
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.symm (σ : Localization.AtPrime P →+* X.presheaf.stalk ξ)
    (σ.symm : X.presheaf.stalk ξ →+* Localization.AtPrime P)
  exact LinearMap.length_eq_of_bijective σ.toSemilinearEquiv.toLinearMap σ.bijective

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
  rw [hc, ord_algebraMap_stalk hx', Scheme.Hom.stalkMap_comp,
    ← TauCeti.Ring.ord_ringEquiv (I.stalkQuotientStalkIdealEquiv x'),
    stalkQuotientStalkIdealEquiv_mk]
  -- The stalk map of `V(I) ⟶ X ⟶ W` at `x'` is the composite of the two stalk maps; `rw` does
  -- not see this application of a composite, whose source is the stalk at `(V(I) ⟶ W) x'`.
  rfl

open scoped Classical in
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
    ∑ᶠ ξ : genericPoints X, if h : ξ.val ⤳ x then
      Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val) *
        Ring.ord (X.presheaf.stalk x ⧸ (maximalIdeal (X.presheaf.stalk ξ.val)).comap
          (X.presheaf.stalkSpecializes h).hom) (Ideal.Quotient.mk _ (f.stalkMap x c))
      else 0 := by
  have hflat := Flat.stalkMap f x
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have key := TauCeti.ord_mul_length_quotient_map_maximalIdeal_eq_finsum
    (A := W.presheaf.stalk (f x)) (B := X.presheaf.stalk x) (mem_nonZeroDivisors_of_ne_zero hc)
  rw [RingHom.algebraMap_toAlgebra] at key
  rw [key]
  -- The summand at a generic point `ξ ⤳ x`, written as a function of the generic point.
  let S : X → ℕ∞ := fun ξ ↦ if h : ξ ⤳ x then
      Module.length (X.presheaf.stalk ξ) (X.presheaf.stalk ξ) *
        Ring.ord (X.presheaf.stalk x ⧸ (maximalIdeal (X.presheaf.stalk ξ)).comap
          (X.presheaf.stalkSpecializes h).hom) (Ideal.Quotient.mk _ (f.stalkMap x c))
      else 0
  -- The summand at a minimal prime is the summand at the corresponding generic point.
  have hterm (ξ : {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}) :
      Module.length (Localization.AtPrime ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal)
          (Localization.AtPrime ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal) *
        Ring.ord (X.presheaf.stalk x ⧸ ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal)
          (Ideal.Quotient.mk _ ((f.stalkMap x).hom c)) = S ξ.val := by
    have hP := minimalPrimesStalkEquiv_symm_apply_asIdeal ξ
    simp only [S, ξ.property.right, ↓reduceDIte]
    rw [length_localization_eq ξ.property.right _ hP,
      ← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hP), Ideal.quotEquivOfEq_mk]
  calc ∑ᶠ (q : PrimeSpectrum (X.presheaf.stalk x)) (_ : q.asIdeal ∈ minimalPrimes _),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Ring.ord (X.presheaf.stalk x ⧸ q.asIdeal) (Ideal.Quotient.mk _ ((f.stalkMap x).hom c))
      = ∑ᶠ q : {q : PrimeSpectrum (X.presheaf.stalk x) // q.asIdeal ∈ minimalPrimes _},
        Module.length (Localization.AtPrime q.val.asIdeal) (Localization.AtPrime q.val.asIdeal) *
          Ring.ord (X.presheaf.stalk x ⧸ q.val.asIdeal)
            (Ideal.Quotient.mk _ ((f.stalkMap x).hom c)) :=
        (finsum_subtype_eq_finsum_cond _).symm
    _ = ∑ᶠ ξ : {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}, S ξ.val := by
        rw [← finsum_comp_equiv (minimalPrimesStalkEquiv x).symm]
        exact finsum_congr hterm
    _ = ∑ᶠ (ξ : X) (_ : ξ ∈ genericPoints X), S ξ := by
        rw [finsum_subtype_eq_finsum_cond]
        refine finsum_congr fun ξ ↦ ?_
        by_cases h : ξ ⤳ x
        · simp only [h, and_true]
        · simp only [h, and_false, S, ↓reduceDIte, finsum_zero]
    _ = _ := (finsum_subtype_eq_finsum_cond _).symm

end Local

/-- Away from the closure of `ξ`, the pushforward of a cycle on the reduced closure of `ξ`
vanishes. -/
private lemma map_subschemeι_apply_eq_zero {ξ x : X} (h : ¬ ξ ⤳ x)
    (c : AlgebraicCycle (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme ℤ) :
    AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι height height
      c x = 0 := by
  refine AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ fun hx ↦ h ?_
  rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk] at hx
  exact specializes_iff_mem_closure.mpr hx

/-- Only finitely many generic points of irreducible components of a locally Noetherian scheme
specialize to a given point. -/
private lemma finite_setOf_specializes [IsLocallyNoetherian X] (x : X) :
    {ξ : genericPoints X | ξ.val ⤳ x}.Finite :=
  (finite_setOf_mem_genericPoints_and_specializes x).preimage Subtype.val_injective.injOn
    |>.subset fun ξ hξ ↦ ⟨ξ.property, hξ⟩

/-- In an integral scheme, a nonzero rational function is the image of a unit of the local ring at
the generic point. -/
private lemma exists_isUnit_algebraMap_eq [IsIntegral W] {y : W} (hy : y = genericPoint W)
    {s : W.functionField} (hs : s ≠ 0) :
    ∃ u : W.presheaf.stalk y, IsUnit u ∧ algebraMap _ W.functionField u = s := by
  subst hy
  refine ⟨s, isUnit_iff_ne_zero.mpr hs, ?_⟩
  simp [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]

open scoped Classical in
/-- `ord_mul_length_eq_finsum` read in `ℤ`, when both factors on the left are finite. -/
private lemma ord_toNat_mul_length_toNat_eq_finsum [IsIntegral W] [IsLocallyNoetherian X]
    (f : X ⟶ W) [Flat f]
    (x : X) {c : W.presheaf.stalk (f x)} (hc : c ≠ 0)
    (hord : Ring.ord (W.presheaf.stalk (f x)) c ≠ ⊤)
    (hlen : Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom) ≠ ⊤) :
    ((Ring.ord (W.presheaf.stalk (f x)) c).toNat : ℤ) * ((Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map
        (f.stalkMap x).hom)).toNat : ℤ) =
    ∑ᶠ ξ : genericPoints X, if h : ξ.val ⤳ x then
      ((Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val)).toNat : ℤ) *
        ((Ring.ord (X.presheaf.stalk x ⧸ (maximalIdeal (X.presheaf.stalk ξ.val)).comap
          (X.presheaf.stalkSpecializes h).hom) (Ideal.Quotient.mk _ (f.stalkMap x c))).toNat : ℤ)
      else 0 := by
  have key := ord_mul_length_eq_finsum f x hc
  set S : genericPoints X → ℕ∞ := fun ξ ↦ if h : ξ.val ⤳ x then
      Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val) *
        Ring.ord (X.presheaf.stalk x ⧸ (maximalIdeal (X.presheaf.stalk ξ.val)).comap
          (X.presheaf.stalkSpecializes h).hom) (Ideal.Quotient.mk _ (f.stalkMap x c))
      else 0 with hS
  have hsub {M : Type} [Zero M] (g : genericPoints X → M) (hg : ∀ ξ, ¬ ξ.val ⤳ x → g ξ = 0) :
      (Function.support g).Finite :=
    (finite_setOf_specializes x).subset fun ξ hξ ↦ by
      by_contra h
      exact hξ (hg ξ h)
  have hSfin : (Function.support S).Finite := hsub S fun ξ h ↦ by simp only [hS, h, ↓reduceDIte]
  -- Every summand is bounded by the (finite) sum.
  have hne (ξ : genericPoints X) : S ξ ≠ ⊤ :=
    ne_top_of_le_ne_top (key ▸ WithTop.mul_ne_top hord hlen)
      (single_le_finsum ξ hSfin fun _ ↦ zero_le)
  have hnat : (Ring.ord (W.presheaf.stalk (f x)) c).toNat * (Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map
        (f.stalkMap x).hom)).toNat = ∑ᶠ ξ, (S ξ).toNat := by
    apply Nat.cast_injective (R := ℕ∞)
    have hcast := (Nat.castAddMonoidHom ℕ∞).map_finsum (hsub (fun ξ ↦ (S ξ).toNat)
      fun ξ h ↦ by simp only [hS, h, ↓reduceDIte, ENat.toNat_zero])
    simp only [Nat.coe_castAddMonoidHom] at hcast
    rw [hcast, Nat.cast_mul, ENat.natCast_toNat hord, ENat.natCast_toNat hlen, key]
    exact finsum_congr fun ξ ↦ (ENat.natCast_toNat (hne ξ)).symm
  have hcast := (Nat.castAddMonoidHom ℤ).map_finsum (hsub (fun ξ ↦ (S ξ).toNat)
    fun ξ h ↦ by simp only [hS, h, ↓reduceDIte, ENat.toNat_zero])
  simp only [Nat.coe_castAddMonoidHom] at hcast
  rw [← Nat.cast_mul, hnat, hcast]
  refine finsum_congr fun ξ ↦ ?_
  by_cases h : ξ.val ⤳ x
  · simp only [hS, h, ↓reduceDIte, ENat.toNat_mul, Nat.cast_mul]
  · simp only [hS, h, ↓reduceDIte, ENat.toNat_zero, Nat.cast_zero]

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

include k in
/-- On the reduced closure `V` of a point `ξ` of a scheme locally of finite type over a field, the
codimension of a point `x'` and the dimension of its closure add up to the dimension of the closure
of `ξ`. -/
private lemma coheight_add_height_subschemeι (ξ : X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) :
    (coheight x' : WithBot ℕ∞) +
      height ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') = height ξ := by
  let _ : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme.Over (Spec (.of k)) :=
    ⟨(vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ X ↘ Spec (.of k)))
  rw [Scheme.Hom.height_apply_eq_height, coheight_add_height_eq_topologicalKrullDim k x',
    ← (genericPoint_spec _).height_eq_topologicalKrullDim, ← Scheme.Hom.height_apply_eq_height
    (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton]

/-- A point `x` specialized from `ξ` is the image of a point of the reduced closure of `ξ`. -/
private lemma exists_subschemeι_eq_of_specializes {ξ x : X} (h : ξ ⤳ x) :
    ∃ x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme,
      (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x' = x := by
  rw [← Set.mem_range, range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk]
  exact specializes_iff_mem_closure.mp h

variable [IsIntegral W]

include k in
/-- For a flat morphism `f : X ⟶ W` of pure relative dimension `n` to an integral scheme of
dimension `N`, a point `x'` of the reduced closure of a generic point `ξ` of `X`, whose image in `X`
has dimension `a`, has codimension `c` in that closure with `c + a = N + n`: the closure of `ξ` has
dimension `N + n`. -/
private lemma exists_coheight_subschemeι (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme) {N a : ℕ}
    (hN : height (genericPoint W) = N)
    (ha : height ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') = a) :
    ∃ c : ℕ, coheight x' = c ∧ c + a = N + n := by
  have hgξ : f.IsFiberGenericPoint ξ :=
    (isFiberGenericPoint_iff_forall_specializes f _).mpr fun z _ hz ↦
      TauCeti.mem_genericPoints_iff.mp hξ z hz
  have h := coheight_add_height_subschemeι k ξ x'
  rw [ha, height_eq_height_add_of_isFiberGenericPoint k f n hgξ,
    apply_eq_genericPoint_of_mem_genericPoints f (Flat.generalizingMap f) hξ, hN] at h
  have h2 : coheight x' + a = ((N + n : ℕ) : ℕ∞) := by exact_mod_cast h
  have hne : coheight x' ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at h2
    exact ENat.top_ne_natCast _ h2
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨c, hc.symm, ?_⟩
  rw [← hc] at h2
  exact_mod_cast h2

include k in
/-- A point `x'` of the reduced closure of a generic point `ξ` of `X` whose image is a generic point
of its fibre over a point of codimension one of `W` has codimension one in that closure. -/
private lemma coheight_subschemeι_eq_one (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] {ξ : X} (hξ : ξ ∈ genericPoints X)
    (x' : (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme)
    (hx : f.IsFiberGenericPoint ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x'))
    (hc1 : coheight (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')) = 1) :
    coheight x' = 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, height (genericPoint W) = N :=
    ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, height ((vanishingIdeal ⟨closure {ξ},
    isClosed_closure⟩).subschemeι x') = a := ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  obtain ⟨c, hc, hca⟩ := exists_coheight_subschemeι k f n hξ x' hN ha
  have hWdim : topologicalKrullDim W = N := by
    rw [← (genericPoint_spec W).height_eq_topologicalKrullDim, hN]
    rfl
  obtain ⟨cW, b, hcW, hb, hcb⟩ := exists_coheight_height k hWdim
    (f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x'))
  -- `x` has dimension `b + n`, where `f x` has dimension `b` and codimension `1 = N - b`.
  have hab := height_eq_height_add_of_isFiberGenericPoint k f n hx
  rw [ha, hb] at hab
  have hab' : a = b + n := by exact_mod_cast hab
  have hcW1 : cW = 1 := by
    rw [hcW] at hc1
    exact_mod_cast hc1
  rw [hc]
  exact_mod_cast (by omega : c = 1)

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
  set y := f ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x') with hy
  -- All the dimensions involved are natural numbers.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, height (genericPoint W) = N :=
    ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  have hWdim : topologicalKrullDim W = N := by
    rw [← (genericPoint_spec W).height_eq_topologicalKrullDim, hN]
    rfl
  obtain ⟨cW, b, hcW, hb, hcb⟩ := exists_coheight_height k hWdim y
  obtain ⟨a, ha⟩ : ∃ a : ℕ, height ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')
      = a := ⟨_, height_eq_toNat_trdeg_residueField k _⟩
  obtain ⟨c, hc, hca⟩ := exists_coheight_subschemeι k f n hξ x' hN ha
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.coe_map]
  by_cases hc1 : c = 1
  · -- Then `y` has codimension zero: the dimension of `x` is at most that of `y` plus `n`, with
    -- equality only at a generic point of the fibre, which is excluded.
    have hcW0 : cW = 0 := by
      by_cases hfib : f.IsFiberGenericPoint
          ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι x')
      · have h := height_eq_height_add_of_isFiberGenericPoint k f n hfib
        rw [ha, ← hy, hb] at h
        have : a = b + n := by exact_mod_cast h
        exact absurd (by rw [hcW]; exact_mod_cast (by omega : cW = 1)) fun h1 ↦ hx ⟨hfib, h1⟩
      · have h := height_lt_height_add_of_not_isFiberGenericPoint k f n hfib
        rw [ha, ← hy, hb] at h
        have : a < b + n := by exact_mod_cast h
        omega
    have hη : y = genericPoint W := by
      have h1 : y ⤳ genericPoint W := (coheight_eq_zero.mp (by rw [hcW, hcW0]; rfl) :
        IsMax y) ((genericPoint_spec W).specializes (Set.mem_univ y))
      exact (h1.antisymm ((genericPoint_spec W).specializes (Set.mem_univ y))).eq
    obtain ⟨u, hu, hur⟩ := exists_isUnit_algebraMap_eq
      (y := ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f) x') hη r.ne_zero
    rw [RingHom.coe_toMonoidHom, ← hur, functionFieldMap_algebraMap_stalk,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map _)]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one (by rw [hc]; exact_mod_cast hc1)]

include k in
/-- `pullback_div_apply` at a generic point `x` of its fibre over a point of codimension one of
`W`: writing `r = p / q` in the local ring of `W`, both sides are computed by the local identity
`ord_toNat_mul_length_toNat_eq_finsum` for `p` and `q`. -/
private lemma pullback_div_apply_of_isFiberGenericPoint (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] [IsLocallyNoetherian X]
    [IsLocallyNoetherian W] (r : W.functionFieldˣ) {x : X} (hx : f.IsFiberGenericPoint x)
    (hc1 : coheight (f x) = 1) :
    Scheme.ord (r : W.functionField) (f x) * (AlgebraicCycle.pullbackMultiplicity f x : ℤ) =
      ∑ᶠ ξ : genericPoints X,
        haveI := f.isDominant_subschemeι_vanishingIdeal_closure_comp (Flat.generalizingMap f)
          ξ.property
        haveI : IsLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
          LocallyOfFiniteType.isLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
        ((Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val)).toNat : ℤ) *
          AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
            height height (div (Units.map
              ((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫
                f).functionFieldMap.hom.toMonoidHom r)) x := by
  have : Ring.KrullDimLE 1 (W.presheaf.stalk (f x)) := krullDimLE_of_coheight_le hc1.le
  obtain ⟨p, q, hq, hpq⟩ :=
    IsFractionRing.div_surjective (A := W.presheaf.stalk (f x)) (r : W.functionField)
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hpq
    exact r.ne_zero hpq.symm
  have hlen := AlgebraicCycle.length_ne_top_of_isFiberGenericPoint f hx
  have hord {c : W.presheaf.stalk (f x)} (hc : c ≠ 0) : Ring.ord (W.presheaf.stalk (f x)) c ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc)
  rw [← hpq, Scheme.ord_div _ (Scheme.algebraMap_functionField_ne_zero hp0)
      (Scheme.algebraMap_functionField_ne_zero hq0), ord_algebraMap_stalk hc1,
    ord_algebraMap_stalk hc1, AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f hx,
    sub_mul, ord_toNat_mul_length_toNat_eq_finsum f x hp0 (hord hp0) hlen,
    ord_toNat_mul_length_toNat_eq_finsum f x hq0 (hord hq0) hlen, ← finsum_sub_distrib]
  · refine finsum_congr fun ξ ↦ ?_
    by_cases h : ξ.val ⤳ x
    · obtain ⟨x', rfl⟩ := exists_subschemeι_eq_of_specializes h
      have hc' := coheight_subschemeι_eq_one k f n ξ.property x' hx hc1
      have := f.isDominant_subschemeι_vanishingIdeal_closure_comp (Flat.generalizingMap f)
        ξ.property
      simp only [h, ↓reduceDIte]
      rw [map_subschemeι_div_apply f _ x' hc'
        (stalkIdeal_vanishingIdeal_closure_singleton_of_specializes h) hp0 hq0 r hpq]
      ring
    · simp only [h, ↓reduceDIte, sub_zero, map_subschemeι_apply_eq_zero h, mul_zero]
  all_goals
    refine (finite_setOf_specializes x).subset fun ξ hξ ↦ ?_
    by_contra h
    rw [Set.mem_ofPred_eq] at h
    exact hξ (by simp only [h, ↓reduceDIte])

/-- **Flat pullback of a principal cycle** (Fulton, *Intersection Theory*, proof of Theorem 1.7).
Let `f : X ⟶ W` be a flat morphism of pure relative dimension `n` between schemes locally of finite
type over a field `k`, with `W` integral, and let `r` be a nonzero rational function on `W`. For
each generic point `ξ` of an irreducible component of `X`, `f` maps the reduced closure `V_ξ` of `ξ`
dominantly to `W` (`Scheme.Hom.isDominant_subschemeι_vanishingIdeal_closure_comp`), so `r` pulls
back to a nonzero rational function `r_ξ` on `V_ξ`. The coefficient at every point `x` of the
pullback `f^* div(r)` is that of `Σ_ξ ℓ(𝒪_{X,ξ}) · [div(r_ξ)]`, the sum running over the
(finitely many) `ξ` that generize `x`. -/
theorem pullback_div_apply (f : X ⟶ W) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] (r : W.functionFieldˣ) (x : X) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    AlgebraicCycle.pullback f (div r) x =
      ∑ᶠ ξ : genericPoints X,
        haveI := f.isDominant_subschemeι_vanishingIdeal_closure_comp (Flat.generalizingMap f)
          ξ.property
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
  · exact pullback_div_apply_of_isFiberGenericPoint k f n r hmain.1 hmain.2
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
  · obtain ⟨x', rfl⟩ := exists_subschemeι_eq_of_specializes h
    have := f.isDominant_subschemeι_vanishingIdeal_closure_comp (Flat.generalizingMap f)
      ξ.property
    have : IsLocallyNoetherian (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian
        (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
    rw [map_subschemeι_div_apply_eq_zero k f n ξ.property x' r hmain, mul_zero]
  · rw [map_subschemeι_apply_eq_zero h, mul_zero]

end OverField

end Scheme.Hom

end AlgebraicGeometry
