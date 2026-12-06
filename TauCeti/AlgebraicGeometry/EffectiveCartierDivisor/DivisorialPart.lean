/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.Length
import TauCeti.Topology.KrullDimension.Basic

/-!
# The divisorial part of an ideal sheaf on a locally factorial scheme

Let `X` be a Noetherian integral scheme whose local rings are unique factorization domains, for
instance a regular one, and let `I` be a nonzero ideal sheaf, the ideal of a closed subscheme
`Z ≠ X`. At each codimension-one point `η` the local ring `𝒪_{X,η}` is a discrete valuation ring,
so `I_η` is the power of its maximal ideal whose exponent `n_η` is the length of `𝒪_{X,η} ⧸ I_η`.
The *divisorial part* of `I` is the effective Cartier divisor
`D = ∏_η 𝒪_X(-closure {η}) ^ n_η = Σ_η n_η · closure {η}`
(`AlgebraicGeometry.Scheme.IdealSheafData.divisorialPart`), a finite product since `n_η = 0`
outside the finitely many codimension-one points of `Z`.

Then `D` is the largest effective Cartier divisor contained in `Z`: `I ≤ D`, and `D ≤ E` for every
effective Cartier ideal `E ≥ I`. The residual ideal `J = I : D` satisfies `I = D · J`, and `J`
agrees with the unit ideal at every point of codimension at most one. So the closed subscheme
`V(J)` has codimension at least two; on a scheme of dimension at most two it consists of closed
points.

This is the first step of embedded resolution of curves on a regular surface (Stacks, Lemma
54.15.5, tag 0BIB): `I_Z = I_D · I_{Z'}` with `D` an effective Cartier divisor and `Z'` supported
at closed points, so that blowing up closed points to make `I_{Z'}` invertible makes the inverse
image of `Z` an effective Cartier divisor.

The proof is local. In the factorial local ring `𝒪_{X,x}` a nonzero germ `b` generates the product
of the primes of the codimension-one generizations `η` of `x`, raised to the orders of `b`
(`AlgebraicGeometry.Scheme.IdealSheafData.span_singleton_eq_prod_stalkIdeal_vanishingIdeal`).
Comparing these orders with the exponents `n_η` gives both inclusions.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.divisorialPart`: the divisorial part of an ideal sheaf.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.finite_setOf_codimensionOnePoint_mem_support`: a
  nonzero ideal sheaf vanishes at only finitely many codimension-one points;
* `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_divisorialPart`: the divisorial part
  is an effective Cartier divisor;
* `AlgebraicGeometry.Scheme.IdealSheafData.le_divisorialPart`: it contains the ideal;
* `AlgebraicGeometry.Scheme.IdealSheafData.divisorialPart_le_iff`: an effective Cartier ideal
  contains the divisorial part of a nonzero ideal exactly when it contains that ideal;
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.divisorialPart_eq`: an effective
  Cartier divisor is its own divisorial part;
* `AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_divisorialPart_of_coheight_eq_one`: at a
  codimension-one point its stalk is that of the ideal;
* `AlgebraicGeometry.Scheme.IdealSheafData.two_le_coheight_of_mem_support_colon_divisorialPart`:
  the residual ideal `I : D` is cosupported in codimension at least two;
* `AlgebraicGeometry.Scheme.IdealSheafData.isClosed_singleton_of_mem_support_colon_divisorialPart`:
  on a scheme of dimension at most two it is cosupported at closed points;
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_isEffectiveCartier_mul_eq`: the resulting
  factorization `I = D · J`.

## References

* The Stacks Project, Lemma 31.16.8 (tag 0AGB): a closed subscheme of a regular scheme contains
  an effective Cartier divisor built from its codimension-one components, isomorphic to it away
  from codimension two.
* The Stacks Project, Lemma 54.15.5 (tag 0BIB): the decomposition `I_Z = I_D · I_{Z'}` on a
  regular surface.
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry (CodimensionOnePoint IsNormalScheme)

variable {X : Scheme.{u}}

/-- The **divisorial part** of an ideal sheaf `I` is the product over codimension-one points `η`
of the ideals of the prime divisors `closure {η}`, with exponents
`(Module.length (X.presheaf.stalk η) (X.presheaf.stalk η ⧸ I.stalkIdeal η)).toNat`.
For `I = ⊥` these lengths are infinite, so the exponents are zero and `divisorialPart ⊥ = ⊤`.
For a nonzero ideal sheaf on a Noetherian integral scheme with factorial local rings it is the
largest effective Cartier divisor contained in the closed subscheme of `I`
(`le_divisorialPart`, `divisorialPart_le_iff`). -/
noncomputable def divisorialPart (I : X.IdealSheafData) : X.IdealSheafData :=
  ∏ᶠ η : CodimensionOnePoint X, vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩ ^
    (Module.length (X.presheaf.stalk η) (X.presheaf.stalk η ⧸ I.stalkIdeal η)).toNat

/-- The divisorial part of the zero ideal sheaf is the unit ideal sheaf. -/
@[simp]
theorem divisorialPart_bot : (⊥ : X.IdealSheafData).divisorialPart = ⊤ := by
  unfold divisorialPart
  refine (finprod_eq_one_of_forall_eq_one fun η ↦ ?_).trans one_eq_top
  have hdim : 0 < ringKrullDim (X.presheaf.stalk (η : X)) := by
    rw [ringKrullDim_stalk_eq_coheight, η.property]
    exact zero_lt_one
  rw [stalkIdeal_bot, (Submodule.quotEquivOfEqBot _ rfl).length_eq,
    TauCeti.length_self_eq_top_of_ringKrullDim_pos hdim, ENat.toNat_top, pow_zero]

/-- The divisorial part of the unit ideal sheaf is the unit ideal sheaf. -/
@[simp]
theorem divisorialPart_top : (⊤ : X.IdealSheafData).divisorialPart = ⊤ := by
  unfold divisorialPart
  refine (finprod_eq_one_of_forall_eq_one fun η ↦ ?_).trans one_eq_top
  simp [Module.length_eq_zero]

/-- The divisorial part is the finite product of its factors over any finite set of
codimension-one points containing those in the support of `I`. -/
theorem divisorialPart_eq_prod (I : X.IdealSheafData) {s : Finset (CodimensionOnePoint X)}
    (hs : ∀ η : CodimensionOnePoint X, (η : X) ∈ I.support → η ∈ s) :
    I.divisorialPart = ∏ η ∈ s, vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩ ^
      (Module.length (X.presheaf.stalk η) (X.presheaf.stalk η ⧸ I.stalkIdeal η)).toNat := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun η hη ↦ hs η ?_
  -- Away from the support of `I` the stalk is the unit ideal, so the exponent vanishes.
  by_contra hηI
  rw [Function.mem_mulSupport, I.stalkIdeal_eq_top_of_notMem_support hηI] at hη
  simp [Module.length_eq_zero] at hη

/-- In the local ring `𝒪_{X,x}`, products of powers of the stalks of prime divisors grow as the
exponents at the generizations of `x` shrink. -/
private lemma prod_stalkIdeal_pow_le {x : X} (s : Finset (CodimensionOnePoint X))
    {m m' : CodimensionOnePoint X → ℕ} (h : ∀ η ∈ s, (η : X) ⤳ x → m' η ≤ m η) :
    ∏ η ∈ s, (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).stalkIdeal x ^ m η ≤
      ∏ η ∈ s, (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).stalkIdeal x ^ m' η := by
  refine Finset.prod_le_prod fun η hη ↦ ?_
  by_cases hηx : (η : X) ⤳ x
  · exact Ideal.pow_le_pow_right (h η hη hηx)
  · rw [stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes hηx, Ideal.top_pow,
      Ideal.top_pow]

/-- **The divisorial part is an effective Cartier divisor**, a product of prime divisors, on a
locally Noetherian scheme with factorial local rings. -/
theorem isEffectiveCartier_divisorialPart [IsLocallyNoetherian X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (I : X.IdealSheafData) :
    I.divisorialPart.IsEffectiveCartier := by
  refine finprod_induction _ (by simp) (fun _ _ ↦ TauCeti.isEffectiveCartier_mul)
    fun η ↦ TauCeti.isEffectiveCartier_pow ?_ _
  exact isEffectiveCartier_vanishingIdeal_closure_singleton η.property

variable [IsIntegral X]

variable [IsNoetherian X]

/-- A nonzero ideal sheaf on a Noetherian integral scheme has only finitely many codimension-one
points in its support. -/
theorem finite_setOf_codimensionOnePoint_mem_support {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    {η : CodimensionOnePoint X | (η : X) ∈ I.support}.Finite := by
  have hgen : genericPoint X ∉ I.support := by
    rw [mem_support_iff_stalkIdeal_ne_top, not_not]
    exact (Ideal.eq_bot_or_top (K := X.functionField) _).resolve_left
      (mt stalkIdeal_eq_bot_iff.mp hI)
  have : Nonempty I.support.compl := ⟨⟨genericPoint X, hgen⟩⟩
  exact (CodimensionOnePoint.finite_setOfPred_notMem I.support.compl).subset fun η hη h ↦ h hη

/-- **At a codimension-one point, the divisorial part has the same stalk as the ideal.** -/
@[simp]
theorem stalkIdeal_divisorialPart_of_coheight_eq_one [IsNormalScheme X]
    {I : X.IdealSheafData} (hI : I ≠ ⊥) {x : X} (hx : coheight x = 1) :
    I.divisorialPart.stalkIdeal x = I.stalkIdeal x := by
  classical
  let ξ : CodimensionOnePoint X := ⟨x, hx⟩
  have := IsNormalScheme.isDiscreteValuationRing_stalk x hx
  have hfin := finite_setOf_codimensionOnePoint_mem_support hI
  set s := insert ξ hfin.toFinset
  rw [I.divisorialPart_eq_prod (s := s) fun η hη ↦
      Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hη),
    stalkIdeal_prod, Finset.prod_eq_single_of_mem ξ (Finset.mem_insert_self _ _), stalkIdeal_pow,
    stalkIdeal_vanishingIdeal_closure_singleton_self]
  · exact (Ideal.eq_maximalIdeal_pow_length_quotient _ (mt stalkIdeal_eq_bot_iff.mp hI)).symm
  -- The prime divisors of the other codimension-one points do not pass through `x`.
  intro η _ hne
  rw [stalkIdeal_pow, stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes
    fun h ↦ hne (CodimensionOnePoint.eq_of_specializes (x := ξ) h), Ideal.top_pow,
    Ideal.one_eq_top]

/-- The order of a germ at a codimension-one generization is the length of the quotient by its
image. -/
private lemma toNat_ord_algebraMap_stalk {x : X} (η : CodimensionOnePoint X) (h : (η : X) ⤳ x)
    (b : X.presheaf.stalk x) :
    (X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) η).toNat =
      (Module.length (X.presheaf.stalk (η : X)) (X.presheaf.stalk (η : X) ⧸
        Ideal.span {(X.presheaf.stalkSpecializes h).hom b})).toNat := by
  rw [TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_of_specializes η.property h,
    Int.toNat_natCast, Ring.ord]

/-- A finite set of codimension-one points containing those at which a nonzero germ vanishes. -/
private lemma exists_finset_of_mem_stalkIdeal {x : X} {b : X.presheaf.stalk x} (hb : b ≠ 0) :
    ∃ t : Finset (CodimensionOnePoint X), ∀ η : CodimensionOnePoint X, (η : X) ⤳ x →
      b ∈ (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).stalkIdeal x → η ∈ t := by
  have hf : algebraMap (X.presheaf.stalk x) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  have hfin : (Function.support fun η : CodimensionOnePoint X ↦
      X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) η).Finite := by
    simpa using TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finite_support_orderAt (X := X)
      (Additive.ofMul (Units.mk0 _ hf))
  refine ⟨hfin.toFinset, fun η hηx hmem ↦ hfin.mem_toFinset.mpr ?_⟩
  rw [Function.mem_support, ne_eq,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff η.property hηx hb, not_not]
  rwa [stalkIdeal_vanishingIdeal_closure_singleton_of_specializes hηx] at hmem

variable [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The stalk of the divisorial part and the principal ideal of a nonzero germ can be factored
over the same finite set of prime divisors. -/
private lemma exists_finset_stalkIdeal_divisorialPart_and_span {I : X.IdealSheafData}
    (hI : I ≠ ⊥) {x : X} {a : X.presheaf.stalk x} (ha : a ≠ 0) :
    ∃ s : Finset (CodimensionOnePoint X),
      I.divisorialPart.stalkIdeal x =
        (∏ η ∈ s, (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).stalkIdeal x ^
          (Module.length (X.presheaf.stalk η) (X.presheaf.stalk η ⧸ I.stalkIdeal η)).toNat) ∧
      Ideal.span {a} =
        ∏ η ∈ s, (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).stalkIdeal x ^
          (X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) η).toNat := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_of_mem_stalkIdeal ha
  have hfin := finite_setOf_codimensionOnePoint_mem_support hI
  refine ⟨hfin.toFinset ∪ t, ?_, span_singleton_eq_prod_stalkIdeal_vanishingIdeal ha _
    fun η hηx hmem ↦ Finset.mem_union_right _ (ht η hηx hmem)⟩
  rw [I.divisorialPart_eq_prod (s := hfin.toFinset ∪ t) fun η hη ↦
    Finset.mem_union_left _ (hfin.mem_toFinset.mpr hη),
    stalkIdeal_prod]
  simp only [stalkIdeal_pow]

/-- **The divisorial part contains the ideal.** -/
theorem le_divisorialPart (I : X.IdealSheafData) : I ≤ I.divisorialPart := by
  classical
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact bot_le
  refine le_iff_forall_stalkIdeal_le.mpr fun x a ha ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_mem _
  obtain ⟨s, hD, hspan⟩ := exists_finset_stalkIdeal_divisorialPart_and_span hI ha0
  -- The germ `a` generates the product of the primes of its codimension-one generizations, each
  -- to the order of `a`, which is at least the exponent `n_η` since `a` lies in `I_η`.
  apply (Ideal.span_singleton_le_iff_mem _).mp
  rw [hD, hspan]
  refine prod_stalkIdeal_pow_le s fun η _ hηx ↦ ?_
  have := η.isDiscreteValuationRing_stalk_of_uniqueFactorizationMonoid
  rw [toNat_ord_algebraMap_stalk η hηx]
  have hle : Ideal.span {(X.presheaf.stalkSpecializes hηx).hom a} ≤ I.stalkIdeal η := by
    rw [Ideal.span_le, Set.singleton_subset_iff, ← I.map_stalkSpecializes_stalkIdeal hηx]
    exact Ideal.mem_map_of_mem _ ha
  have hne : Ideal.span {(X.presheaf.stalkSpecializes hηx).hom a} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact fun h0 ↦ ha0 (TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective hηx
      (h0.trans (map_zero _).symm))
  exact Ideal.toNat_length_quotient_le_of_le hne hle

/-- **The divisorial part is the largest effective Cartier divisor contained in the subscheme.**
An effective Cartier ideal containing a nonzero ideal sheaf contains its divisorial part. -/
theorem divisorialPart_le {I E : X.IdealSheafData} (hI : I ≠ ⊥) (hE : E.IsEffectiveCartier)
    (hIE : I ≤ E) : I.divisorialPart ≤ E := by
  classical
  refine le_iff_forall_stalkIdeal_le.mpr fun x ↦ ?_
  obtain ⟨e, he, hEe⟩ := hE.exists_stalkIdeal_eq_span_singleton x
  have he0 : e ≠ 0 := he.isLeftRegular.ne_zero
  obtain ⟨s, hD, hspan⟩ := exists_finset_stalkIdeal_divisorialPart_and_span hI he0
  rw [hD, hEe, hspan]
  -- At each codimension-one generization `η`, the stalk `E_η` is generated by the image of `e`
  -- and contains `I_η`, so the order of `e` at `η` is at most the exponent `n_η`.
  refine prod_stalkIdeal_pow_le s fun η _ hηx ↦ ?_
  have := η.isDiscreteValuationRing_stalk_of_uniqueFactorizationMonoid
  rw [toNat_ord_algebraMap_stalk η hηx]
  have hE' : Ideal.span {(X.presheaf.stalkSpecializes hηx).hom e} = E.stalkIdeal η := by
    rw [← E.map_stalkSpecializes_stalkIdeal hηx, hEe, Ideal.map_span, Set.image_singleton]
  have hle : I.stalkIdeal η ≤ Ideal.span {(X.presheaf.stalkSpecializes hηx).hom e} :=
    hE' ▸ stalkIdeal_mono hIE _
  exact Ideal.toNat_length_quotient_le_of_le (mt stalkIdeal_eq_bot_iff.mp hI) hle

/-- An effective Cartier ideal contains the divisorial part of a nonzero ideal if and only if it
contains the ideal. -/
@[simp]
theorem divisorialPart_le_iff {I E : X.IdealSheafData} (hI : I ≠ ⊥) (hE : E.IsEffectiveCartier) :
    I.divisorialPart ≤ E ↔ I ≤ E :=
  ⟨fun h ↦ I.le_divisorialPart.trans h, divisorialPart_le hI hE⟩

/-- A nonzero effective Cartier divisor is its own divisorial part. -/
@[simp]
theorem IsEffectiveCartier.divisorialPart_eq {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    I.divisorialPart = I := by
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    obtain ⟨a, ha, h⟩ := hI.exists_stalkIdeal_eq_span_singleton (genericPoint X)
    rw [stalkIdeal_bot, eq_comm, Ideal.span_singleton_eq_bot] at h
    exact ha.isLeftRegular.ne_zero h
  exact le_antisymm (divisorialPart_le hI0 hI le_rfl) I.le_divisorialPart

/-- **The residual ideal is cosupported in codimension at least two.** The ideal `I : D` of a
nonzero ideal sheaf `I` by its divisorial part `D` is the unit ideal at every point of codimension
at most one. -/
theorem two_le_coheight_of_mem_support_colon_divisorialPart {I : X.IdealSheafData} (hI : I ≠ ⊥)
    {x : X} (hx : x ∈ (I.colon I.divisorialPart).support) : 2 ≤ coheight x := by
  rw [mem_support_iff_stalkIdeal_ne_top] at hx
  by_contra hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (not_le.mp hlt).ne_top
  have hn2 : n < 2 := by exact_mod_cast hn ▸ not_le.mp hlt
  obtain ⟨d, hd, hDd⟩ := (isEffectiveCartier_divisorialPart I).exists_stalkIdeal_eq_span_singleton x
  -- In both cases `I_x = D_x`, and `I_x = D_x · J_x` with `D_x` principal on a nonzerodivisor.
  have hID : I.stalkIdeal x = I.divisorialPart.stalkIdeal x := by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have h0 : coheight x = 0 := hn.symm
      rw [stalkIdeal_eq_top_of_coheight_eq_zero hI h0, eq_comm, ← top_le_iff,
        ← stalkIdeal_eq_top_of_coheight_eq_zero hI h0]
      exact stalkIdeal_mono I.le_divisorialPart x
    · have := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
      exact (stalkIdeal_divisorialPart_of_coheight_eq_one hI (by simpa using hn.symm)).symm
  have hmul := congrArg (stalkIdeal · x) (eq_colon_mul I I.divisorialPart
    (isEffectiveCartier_divisorialPart I).locallyPrincipal I.le_divisorialPart)
  simp only [stalkIdeal_mul, hID, hDd] at hmul
  have hdmem := Ideal.mem_span_singleton_self d
  rw [hmul] at hdmem
  obtain ⟨j, hj, hdj⟩ := Ideal.mem_mul_span_singleton.mp hdmem
  refine hx (Ideal.eq_top_of_isUnit_mem _ hj ?_)
  rw [mul_comm] at hdj
  have hj1 : j = 1 := mul_left_cancel₀ hd.isLeftRegular.ne_zero (by simpa using hdj)
  exact hj1.symm ▸ isUnit_one

/-- On a scheme of dimension at most two, the residual ideal `I : D` of a nonzero ideal sheaf by
its divisorial part is cosupported at closed points: a point of codimension two has no proper
specialization. -/
theorem isClosed_singleton_of_mem_support_colon_divisorialPart {I : X.IdealSheafData}
    (hI : I ≠ ⊥) (hX : ∀ y : X, coheight y ≤ 2) {x : X}
    (hx : x ∈ (I.colon I.divisorialPart).support) : IsClosed ({x} : Set X) :=
  TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq (n := 2) hX
    (le_antisymm (hX x) (two_le_coheight_of_mem_support_colon_divisorialPart hI hx))

/-- **Decomposition of an ideal sheaf on a locally factorial scheme.** On a Noetherian integral
scheme with factorial local rings, a nonzero ideal sheaf is the product of an effective Cartier
divisor and an ideal sheaf cosupported in codimension at least two. -/
theorem exists_isEffectiveCartier_mul_eq {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ D J : X.IdealSheafData, D.IsEffectiveCartier ∧ I = D * J ∧
      ∀ x ∈ J.support, 2 ≤ coheight x := by
  refine ⟨I.divisorialPart, I.colon I.divisorialPart, isEffectiveCartier_divisorialPart I, ?_,
    fun x hx ↦ two_le_coheight_of_mem_support_colon_divisorialPart hI hx⟩
  rw [mul_comm]
  exact eq_colon_mul I _ (isEffectiveCartier_divisorialPart I).locallyPrincipal
    I.le_divisorialPart

end AlgebraicGeometry.Scheme.IdealSheafData
