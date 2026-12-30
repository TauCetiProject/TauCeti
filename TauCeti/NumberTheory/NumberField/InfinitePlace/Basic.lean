/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.NumberTheory.Ostrowski
import Mathlib.Algebra.Ring.Semireal.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Complex.NormSq

/-!
# Totally real and totally complex fields at infinite places

An extension of a totally real field is unramified at every infinite place exactly when it is
itself totally real. Indeed, a complex place above a real place is precisely a ramified infinite
place.

Every infinite place restricts to a real place on the maximal real subfield. Consequently, it
ramifies over that subfield exactly when it is complex, without any algebraicity assumption.

An extension containing an even root of an element that is negative at every real place of the base
is totally complex: a real embedding would send that root to a real even root of a negative number.
In particular a field containing a square root of a negative rational is totally complex. A totally
complex field, having only complex infinite places, is then unramified at every infinite place in
any extension, and in degree `2` it has exactly one such place.

Restricting a real place along a field embedding gives a real place, and the real embedding of the
restriction is the composite of the embeddings. For an extension `L / k`, a place of `L` lies over
a place `v` of `k` exactly when its restriction to `k` is `v`. Grouping the places of `L` by the
place of `k` below them therefore regroups any product over the places of `L` as a product over
the places of `k` of products over the places above. If `w` lies over `v`, then `w.embedding` and
its conjugate restrict to `v.embedding` and its conjugate, in one order or the other.

An infinite place is archimedean, since it takes the value `2` at `2`, and is therefore never
equivalent to a nonarchimedean absolute value. In characteristic zero it restricts to the real
absolute value on `ℚ`.

An infinite place `w` is induced by exactly `w.mult` complex embeddings, its embedding and the
conjugate one, so the norms of their values at `x` multiply to `w x ^ w.mult`.

Real ring homomorphisms `K →+* ℝ` correspond bijectively to the real complex embeddings of `K`,
and hence count the real infinite places of a number field.

## Main results

* `NumberField.IsTotallyReal.of_isUnramifiedAtInfinitePlaces`: an everywhere-unramified
  extension of a totally real field is totally real.
* `NumberField.isUnramifiedAtInfinitePlaces_iff_isTotallyReal`: the resulting characterization.
* `NumberField.InfinitePlace.isRamified_of_isTotallyComplex`: every infinite place of a totally
  complex extension of a totally real field is ramified.
* `NumberField.InfinitePlace.realEmbedding`: the real embedding at a place of a totally real
  field.
* `NumberField.InfinitePlace.apply_eq_embedding_of_isReal_of_nonneg`: at a real place, the absolute
  value of an element with nonnegative real embedding is that embedding.
* `NumberField.InfinitePlace.exists_embedding_of_isReal_eq`: every ring homomorphism to `ℝ` is the
  real embedding of a real place.
* `NumberField.InfinitePlace.isRamified_maximalRealSubfield_iff`: a place ramifies over the
  maximal real subfield exactly when it is complex.
* `NumberField.isTotallyReal_of_adjoin_eq_top`: a field generated over a totally real field by
  elements that are real under every embedding is totally real.
* `NumberField.isTotallyReal_of_sq_eq_of_nonneg`: a square root of an element that is nonnegative
  at the real places generates a totally real extension of a totally real field.
* `NumberField.isTotallyReal_of_sq_ratCast_of_nonneg`: a nonnegative square generating the field
  forces total reality.
* `NumberField.isTotallyComplex_of_pow_eq_of_neg`: an even root of an element negative at the real
  places forces total complexity.
* `NumberField.isTotallyComplex_of_sq_ratCast_of_neg`: a negative square forces total
  complexity.
* `NumberField.isTotallyComplex_of_aeval_eq_zero_of_forall_aeval_ne_zero`: a root of a rational
  polynomial without real roots forces total complexity.
* `NumberField.isTotallyComplex_of_isAlgClosed`: an algebraically closed field, such as an
  algebraic closure of a number field, is totally complex.
* `NumberField.IsTotallyComplex.isUnramifiedAtInfinitePlaces`: a totally complex base is
  unramified at all infinite places of any extension.
* `NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two`: a totally complex
  field of degree `2` — an imaginary quadratic field — has exactly one complex place.
* `NumberField.IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace`: a totally complex number
  field has degree twice the number of its infinite places.
* `NumberField.IsTotallyComplex.not_isTotallyReal`: a field with an infinite place, such as a
  number field, is not both totally complex and totally real.
* `NumberField.isTotallyComplex_iff_neg_of_sq_ratCast`: a field generated by a square root of a
  rational `r` is totally complex exactly when `r < 0`.
* `NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr`: Brill's theorem in parity
  form, the number of complex places is even exactly when the discriminant is positive; hence
  `nrComplexPlaces_eq_zero_of_zero_lt_discr` (degree less than `4`),
  `nrComplexPlaces_eq_one_of_discr_lt_zero` (degree less than `6`) and
  `NumberField.IsTotallyReal.of_zero_lt_discr` read the signature off the sign of the
  discriminant in low degree, and `NumberField.IsTotallyComplex.of_discr_lt_zero` shows that a
  quadratic field of negative discriminant is totally complex, with converse
  `NumberField.IsTotallyComplex.discr_lt_zero`.
* `NumberField.isTotallyComplex_iff_discr_lt_zero_of_finrank_eq_two`: a quadratic number field
  is imaginary exactly when its discriminant is negative.
* `NumberField.IsTotallyComplex.of_finrank_le_two_mul_nrComplexPlaces`: a field is totally complex
  as soon as its complex places use up the degree.
* `NumberField.IsTotallyComplex.of_finrank_le_two_of_not_isReal`: a nonreal embedding of a
  number field of degree at most two accounts for its entire degree.
* `NumberField.IsTotallyReal.nontrivial_ringHom_real`: a totally real field of degree greater
  than one has two distinct real embeddings.
* `NumberField.InfinitePlace.finrank_sub_nrRealPlaces_div_two_eq_nrComplexPlaces`: halving the
  degree less the real places counts the complex places, for any number field.
* `NumberField.InfinitePlace.nrRealPlaces_add_nrComplexPlaces_pos`: a number field has at least
  one infinite place.
* `NumberField.InfinitePlace.abs_norm_le_abs_norm_of_forall_le`: the absolute norm to `ℚ` is
  monotone in the values at the infinite places.
* `NumberField.one_le_norm_of_card_infinitePlace_eq_one`: in a field with a single infinite place,
  such as `ℚ` or an imaginary quadratic field, a nonzero algebraic integer has absolute value at
  least one under every complex embedding.
* `NumberField.one_le_norm_of_map_eq_pow`: in such a field, a nonzero complex number whose `n`-th
  power, `n ≠ 0`, is the image of an algebraic integer has absolute value at least one.
* `NumberField.InfinitePlace.embedding_of_isReal_comap`: the real embedding of a restricted real
  place.
* `NumberField.InfinitePlace.embedding_of_isReal_comap_mk_apply`: the real embedding of a real
  restriction of `InfinitePlace.mk φ` is `φ` composed with the restriction map.
* `NumberField.InfinitePlace.liesOver_comap`: a place lies over its restriction.
* `NumberField.InfinitePlace.liesOver_iff_comap_eq`: lying over a place is having it as the
  restriction.
* `NumberField.InfinitePlace.prod_eq_prod_finprod_liesOver`: `∏_w f(w) = ∏_v ∏_{w ∣ v} f(w)`,
  regrouping a product over the infinite places of `K` by the place of `k` below them.
* `NumberField.InfinitePlace.LiesOver.embedding_comp_eq_and_conjugate_embedding_comp_eq_or`: the
  embedding of a place and its conjugate restrict to the embedding of the place below and its
  conjugate, in one order or the other.
* `NumberField.InfinitePlace.mk_eq_mk_iff_of_isUnramified`: embeddings with a common restriction
  and the same unramified infinite place are equal.
* `NumberField.InfinitePlace.setOf_mk_eq`: the complex embeddings inducing an infinite place are
  its embedding and the conjugate one. The set is finite and its cardinality is the
  multiplicity of the place (`NumberField.InfinitePlace.ncard_setOf_mk_eq`).
* `NumberField.InfinitePlace.EmbeddingAt` is the type of embeddings inducing a given place.
  `EmbeddingAt.continuousAlgEquiv` takes the chosen embedding to the given one.
* `NumberField.InfinitePlace.IsComplex.finsum_embeddingAt` evaluates a sum over the two
  embeddings at a complex place, starting from either one.
* `NumberField.InfinitePlace.re_apply_eq_re_embedding`: a complex embedding at `w` has the real
  part of `w.embedding`.
* `NumberField.InfinitePlace.finprod_mem_setOf_mk_eq_norm_apply`: the norms of `τ x` over these
  embeddings multiply to `w x ^ w.mult`.
* `NumberField.InfinitePlace.IsReal.eq_embedding`: a real place is induced by its embedding
  alone.
* `NumberField.InfinitePlace.map_ofNat`: an infinite place takes the value `n` at the numeral `n`.
* `NumberField.InfinitePlace.not_isNonarchimedean`: an infinite place is archimedean.
* `NumberField.InfinitePlace.under_rat`: an infinite place restricts to the real absolute value
  on `ℚ`.
* `NumberField.InfinitePlace.not_isEquiv_of_isNonarchimedean`: an infinite place is never
  equivalent to a nonarchimedean absolute value.
* `NumberField.IsTotallyReal.instIsEmptyIsComplex`: a totally real field has no complex infinite
  places.
* `NumberField.InfinitePlace.IsReal.isFormallyReal`: a field with a real place is formally real.
* `NumberField.IsTotallyReal.isFormallyReal`: a totally real field with an infinite place, such as
  a totally real number field, is formally real.
* `NumberField.ComplexEmbedding.realRingHomEquiv`: bijection between `K →+* ℝ` and the real
  complex embeddings of `K`.
* `NumberField.InfinitePlace.natCard_ringHom_real`: `Nat.card (K →+* ℝ) = nrRealPlaces K`.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped ComplexOrder Polynomial

namespace NumberField

variable {K : Type*} [Field K]

/-- The real embedding corresponding to an infinite place of a totally real field. -/
noncomputable abbrev InfinitePlace.realEmbedding [IsTotallyReal K] (w : InfinitePlace K) :
    K →+* ℝ :=
  embedding_of_isReal (IsTotallyReal.isReal w)

/-- At a real place `w`, an element whose real embedding is nonnegative has that embedding as its
absolute value. -/
theorem InfinitePlace.apply_eq_embedding_of_isReal_of_nonneg {w : InfinitePlace K} (hw : w.IsReal)
    {x : K} (hx : 0 ≤ embedding_of_isReal hw x) : w x = embedding_of_isReal hw x := by
  rw [← norm_embedding_of_isReal hw, Real.norm_of_nonneg hx]

/-- Every ring homomorphism `σ : K →+* ℝ` is the real embedding of a real infinite place: the
place of `σ` followed by `ℝ → ℂ`. -/
theorem InfinitePlace.exists_embedding_of_isReal_eq (σ : K →+* ℝ) :
    ∃ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw = σ := by
  have hφ : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) :=
    ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦ by simp)
  exact ⟨mk _, isReal_iff.mpr (by rwa [embedding_mk_eq_of_isReal hφ]),
    RingHom.ext fun x ↦ Complex.ofReal_injective (by simp [embedding_mk_eq_of_isReal hφ])⟩

/-- A complex embedding `φ` at an infinite place `w` has the same real part as the embedding of
`w`: `φ` is `w.embedding` or its conjugate. -/
theorem InfinitePlace.re_apply_eq_re_embedding {φ : K →+* ℂ} {w : InfinitePlace K}
    (h : InfinitePlace.mk φ = w) (x : K) : (φ x).re = (w.embedding x).re := by
  rw [← h]
  rcases embedding_mk_eq φ with h | h <;> simp [h]

/-- A totally real field has no complex infinite places. -/
instance IsTotallyReal.instIsEmptyIsComplex [IsTotallyReal K] :
    IsEmpty {w : InfinitePlace K // w.IsComplex} :=
  ⟨fun w ↦ not_isReal_iff_isComplex.mpr w.property (IsTotallyReal.isReal w.val)⟩

/-- **A field with a real place is formally real.** -/
theorem InfinitePlace.IsReal.isFormallyReal {w : InfinitePlace K} (hw : w.IsReal) :
    IsFormallyReal K := by
  have : IsSemireal K := .of_ringHom (InfinitePlace.embedding_of_isReal hw)
  infer_instance

/-- **A totally real field with an infinite place is formally real.** Every number field has an
infinite place, so this applies to every totally real number field. -/
instance IsTotallyReal.isFormallyReal [Nonempty (InfinitePlace K)] [IsTotallyReal K] :
    IsFormallyReal K :=
  (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace K))).isFormallyReal

/-- **An extension of a totally real field unramified at infinity is totally real.** If every
infinite place of `K` is unramified over a totally real field `k`, then every infinite place of
`K` is real: the only other alternative in `InfinitePlace.isUnramified_iff` would make its
restriction a complex place of `k`. -/
theorem IsTotallyReal.of_isUnramifiedAtInfinitePlaces {k : Type*} [Field k] [Algebra k K]
    [IsTotallyReal k] [IsUnramifiedAtInfinitePlaces k K] : IsTotallyReal K where
  isReal w := (isUnramified_iff.mp (isUnramified (k := k) w)).resolve_right
    (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal _))

/-- **A totally real extension is unramified at every infinite place.** Every infinite place of
the extension is real, and real places are unramified (`InfinitePlace.IsReal.isUnramified`). -/
theorem IsTotallyReal.isUnramifiedAtInfinitePlaces {k : Type*} [Field k] [Algebra k K]
    [IsTotallyReal K] : IsUnramifiedAtInfinitePlaces k K where
  isUnramified w := (IsTotallyReal.isReal w).isUnramified k

/-- Over a totally real base, an extension is unramified at every infinite place exactly
when it is totally real. -/
@[simp] theorem isUnramifiedAtInfinitePlaces_iff_isTotallyReal {k : Type*} [Field k] [Algebra k K]
    [IsTotallyReal k] : IsUnramifiedAtInfinitePlaces k K ↔ IsTotallyReal K :=
  ⟨fun _ ↦ IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := k),
    fun _ ↦ IsTotallyReal.isUnramifiedAtInfinitePlaces⟩

/-- **Every infinite place of a totally complex extension of a totally real field is ramified**: it
is complex, and the place below it is real. -/
theorem InfinitePlace.isRamified_of_isTotallyComplex (k : Type*) [Field k] [Algebra k K]
    [IsTotallyReal k] [IsTotallyComplex K] (w : InfinitePlace K) : w.IsRamified k :=
  isRamified_iff.mpr ⟨IsTotallyComplex.isComplex w, IsTotallyReal.isReal _⟩

/-- A place ramifies over the maximal real subfield exactly when it is complex. Its restriction
is real because every element of the maximal real subfield is real under every embedding of `K`.
No algebraicity assumption on `K` is needed. -/
@[simp]
theorem InfinitePlace.isRamified_maximalRealSubfield_iff (w : InfinitePlace K) :
    w.IsRamified (maximalRealSubfield K) ↔ w.IsComplex := by
  have hreal : (w.comap (algebraMap (maximalRealSubfield K) K)).IsReal := by
    rw [← mk_embedding w, comap_mk, isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext x
    exact (mem_maximalRealSubfield_iff (x : K)).mp x.property w.embedding
  simp only [isRamified_iff, hreal, and_true]

/-- **A field generated by totally real elements is totally real.** If `S` generates `K` as a
field over a totally real field `k` (`IntermediateField.adjoin k S = ⊤`), for example over `ℚ`, and
every complex embedding of `K` sends each element of `S` to a real number, then every complex
embedding of `K` is real. -/
theorem isTotallyReal_of_adjoin_eq_top {k : Type*} [Field k] [IsTotallyReal k] [Algebra k K]
    {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : ∀ x ∈ S, ∀ φ : K →+* ℂ, (φ x).im = 0) : IsTotallyReal K := by
  refine ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
  refine TauCeti.IntermediateField.ringHom_ext_of_adjoin_eq_top hS ?_ fun y hy ↦ ?_
  · rw [ComplexEmbedding.conjugate_comp]
    exact ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (w.embedding.comp (algebraMap k K)))
  · rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
    exact h y hy _

/-- If the restriction of the place `InfinitePlace.mk φ` along `f` is real, its real embedding is
`φ ∘ f`. Unlike `InfinitePlace.embedding_of_isReal_comap`, the place `InfinitePlace.mk φ` itself
may be complex, as for a place of a CM field restricted to its maximal real subfield. -/
theorem InfinitePlace.embedding_of_isReal_comap_mk_apply {k : Type*} [Field k] (f : k →+* K)
    {φ : K →+* ℂ} (h : ((mk φ).comap f).IsReal) (x : k) :
    (embedding_of_isReal h x : ℂ) = φ (f x) := by
  rw [embedding_of_isReal_apply, comap_mk,
    embedding_mk_eq_of_isReal (isReal_mk_iff.mp (comap_mk φ f ▸ h)), RingHom.comp_apply]

/-- **A field generated by a square root of a nonnegative element is totally real.** If `k` is
totally real, `K = k(x)` and `x² = a` for some `a` that is nonnegative at every real place of `k`,
then every complex embedding of `K` is real: it sends `x` to a complex number whose square is a
nonnegative real number. -/
theorem isTotallyReal_of_sq_eq_of_nonneg {k : Type*} [Field k] [IsTotallyReal k] [Algebra k K]
    {x : K} {a : k} (hx2 : x ^ 2 = algebraMap k K a) (hgen : Algebra.adjoin k {x} = ⊤)
    (ha : ∀ (w : InfinitePlace k) (hw : w.IsReal), 0 ≤ embedding_of_isReal hw a) :
    IsTotallyReal K := by
  refine isTotallyReal_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_of_algebra (hS := hgen))
    fun y hy φ ↦ ?_
  obtain rfl := hy
  apply Complex.sq_nonneg_iff.mp
  rw [← map_pow, hx2, ← InfinitePlace.embedding_of_isReal_comap_mk_apply (algebraMap k K)
    (IsTotallyReal.isReal _)]
  exact Complex.zero_le_real.mpr (ha _ _)

/-- **A field generated by a nonnegative rational square root is totally real.** This is
`NumberField.isTotallyReal_of_sq_eq_of_nonneg` over `ℚ`. -/
theorem isTotallyReal_of_sq_ratCast_of_nonneg [Algebra ℚ K] {x : K} {r : ℚ}
    (hx2 : x ^ 2 = algebraMap ℚ K r) (hgen : Algebra.adjoin ℚ {x} = ⊤) (hr : 0 ≤ r) :
    IsTotallyReal K :=
  isTotallyReal_of_sq_eq_of_nonneg hx2 hgen fun _ _ ↦ by simpa using hr

/-- The real embedding of the restriction of a real place `w` along `f` is the real embedding of
`w` composed with `f`. -/
@[simp]
theorem InfinitePlace.embedding_of_isReal_comap {k : Type*} [Field k] (f : k →+* K)
    {w : InfinitePlace K} (hw : w.IsReal) :
    embedding_of_isReal (hw.comap f) = (embedding_of_isReal hw).comp f :=
  RingHom.ext fun x ↦ Complex.ofReal_injective <| by
    simp [comap_embedding_of_isReal _ (hw.comap f)]

/-- **An even root of an element negative at the real places removes the real places.** If `b : k`
is negative at every real place of `k` and its image in the extension `K` is an `n`-th power with
`n` even, then every infinite place of `K` is complex. -/
theorem isTotallyComplex_of_pow_eq_of_neg {k : Type*} [Field k] [Algebra k K] {n : ℕ}
    (hn : Even n) {b : k}
    (hb : ∀ (w : InfinitePlace k) (hw : w.IsReal), embedding_of_isReal hw b < 0)
    {x : K} (hx : x ^ n = algebraMap k K b) : IsTotallyComplex K := by
  -- A real embedding would carry `x` to a real `n`-th root of a negative number.
  refine ⟨fun w ↦ not_isReal_iff_isComplex.1 fun hw ↦ ?_⟩
  have h := hb (w.comap (algebraMap k K)) (hw.comap (algebraMap k K))
  rw [InfinitePlace.embedding_of_isReal_comap (algebraMap k K) (hw := hw), RingHom.comp_apply, ← hx,
    map_pow] at h
  exact h.not_ge (hn.pow_nonneg _)

/-- **A field with a negative square is totally complex.** If some `x : K` has `x² = r` for a
negative rational `r`, then every infinite place of `K` is complex. -/
theorem isTotallyComplex_of_sq_ratCast_of_neg [Algebra ℚ K] {x : K} {r : ℚ}
    (hx2 : x ^ 2 = algebraMap ℚ K r)
    (hr : r < 0) : IsTotallyComplex K :=
  isTotallyComplex_of_pow_eq_of_neg even_two (fun _ _ ↦ by simpa using hr) hx2

/-- **A root of a rational polynomial without real roots forces total complexity.** If some `x : K`
is a root of `P : ℚ[X]` and `P` has no real root, then every infinite place of `K` is complex: a
real embedding would send `x` to a real root of `P`. -/
theorem isTotallyComplex_of_aeval_eq_zero_of_forall_aeval_ne_zero [Algebra ℚ K] {P : ℚ[X]} {x : K}
    (hx : Polynomial.aeval x P = 0) (hP : ∀ y : ℝ, Polynomial.aeval y P ≠ 0) :
    IsTotallyComplex K := by
  refine ⟨fun w ↦ not_isReal_iff_isComplex.1 fun hw ↦ hP (embedding_of_isReal hw x) ?_⟩
  rw [← RingHom.toRatAlgHom_apply, Polynomial.aeval_algHom_apply, hx, map_zero]

/-- **An algebraically closed field is totally complex**: a real embedding would send a square
root of `-1` to a real number whose square is `-1`. -/
instance (priority := 100) isTotallyComplex_of_isAlgClosed [IsAlgClosed K] : IsTotallyComplex K :=
  ⟨fun _ ↦ isComplex_iff.mpr fun hφ ↦ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
    have h := congrArg hφ.embedding hx
    rw [map_pow, map_neg, map_one] at h
    nlinarith [sq_nonneg (hφ.embedding x)]⟩

/-- **A totally complex base is unramified at all infinite places.** Since a totally complex field
has only complex infinite places and a complex place never ramifies, every infinite place is
unramified in any extension `K` of a totally complex field `k`. -/
theorem IsTotallyComplex.isUnramifiedAtInfinitePlaces {k : Type*} [Field k] [Algebra k K]
    [IsTotallyComplex k] : IsUnramifiedAtInfinitePlaces k K where
  isUnramified _ := isUnramified_iff.mpr (.inr (IsTotallyComplex.isComplex _))

/-- **A field with an infinite place is not both totally complex and totally real.** That place
cannot be both complex and real. Every number field has an infinite place. -/
theorem IsTotallyComplex.not_isTotallyReal [Nonempty (InfinitePlace K)] [IsTotallyComplex K] :
    ¬ IsTotallyReal K := fun _ ↦
  not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex (Classical.arbitrary (InfinitePlace K)))
    (IsTotallyReal.isReal _)

/-- **A field generated by a rational square root is totally complex exactly when the square is
negative.** If `K = ℚ(x)` with `x² = r`, then `K` is totally complex exactly when `r < 0`: a
negative square forces total complexity, while a nonnegative one forces total reality, and a number
field is never both. -/
theorem isTotallyComplex_iff_neg_of_sq_ratCast [Algebra ℚ K] {x : K} {r : ℚ}
    (hx2 : x ^ 2 = algebraMap ℚ K r) (hgen : Algebra.adjoin ℚ {x} = ⊤) :
    IsTotallyComplex K ↔ r < 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : ‹Algebra ℚ K› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hint : IsIntegral ℚ x := ⟨Polynomial.X ^ 2 - Polynomial.C r,
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hx2]⟩
  have := Algebra.finite_adjoin_simple_of_isIntegral hint
  have : NumberField K :=
    { to_finiteDimensional := Module.Finite.equiv
        ((Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv).toLinearEquiv }
  refine ⟨fun _ => lt_of_not_ge fun hr => ?_, isTotallyComplex_of_sq_ratCast_of_neg hx2⟩
  exact IsTotallyComplex.not_isTotallyReal (isTotallyReal_of_sq_ratCast_of_nonneg hx2 hgen hr)

section NumberField

variable [NumberField K]

/-- **A totally complex field of degree `2` has exactly one complex place.** Such a field
satisfies `Module.finrank ℚ K = 2 * nrComplexPlaces K`, so degree `2` leaves exactly one
complex place; with `NumberField.IsTotallyComplex.nrRealPlaces_eq_zero` it is the field's only
infinite place. This is the imaginary quadratic case. -/
theorem InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) : InfinitePlace.nrComplexPlaces K = 1 := by
  have := NumberField.IsTotallyComplex.finrank (K := K)
  omega

variable (K) in
/-- The degree of a totally complex number field is twice the number of its infinite places. -/
theorem IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace [IsTotallyComplex K] :
    Module.finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
  rw [IsTotallyComplex.finrank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]

variable (K) in
/-- **Halving the degree less the real places counts the complex places.** The degree is
`r₁ + 2 r₂`, so subtracting the real places and halving leaves the complex ones. -/
theorem InfinitePlace.finrank_sub_nrRealPlaces_div_two_eq_nrComplexPlaces :
    (Module.finrank ℚ K - nrRealPlaces K) / 2 = nrComplexPlaces K := by
  have key := card_add_two_mul_card_eq_rank K
  omega

variable (K) in
/-- A number field has at least one infinite place: `0 < r₁ + r₂`. -/
theorem InfinitePlace.nrRealPlaces_add_nrComplexPlaces_pos :
    0 < nrRealPlaces K + nrComplexPlaces K := by
  rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos

variable (K) in
/-- **Brill's theorem, parity form.** The number of complex places is even exactly when the
discriminant is positive. -/
theorem InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr :
    Even (nrComplexPlaces K) ↔ 0 < discr K := by
  rw [← Int.sign_eq_one_iff_pos, sign_discr, neg_one_pow_eq_one_iff_even (by decide)]

/-- **The signature in degree less than `4`, positive discriminant.** Such a number field has no
complex place. -/
theorem InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr (hd : 0 < discr K)
    (hK : Module.finrank ℚ K < 4) : nrComplexPlaces K = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  obtain ⟨k, hk⟩ := (InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K).mpr hd
  omega

/-- **The signature in degree less than `6`, negative discriminant.** Such a number field has
exactly one complex place: the number of complex places is odd and at most `2`. -/
theorem InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero (hd : discr K < 0)
    (hK : Module.finrank ℚ K < 6) : nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp
    (mt (InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K).mp hd.not_gt)
  omega

/-- A number field of degree less than `4` with positive discriminant is totally real. -/
theorem IsTotallyReal.of_zero_lt_discr (hd : 0 < discr K) (hK : Module.finrank ℚ K < 4) :
    IsTotallyReal K :=
  nrComplexPlaces_eq_zero_iff.mp (InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr hd hK)

/-- A number field whose complex places use up the degree, `[K : ℚ] ≤ 2 r₂`, is totally complex:
the converse of Mathlib's `NumberField.IsTotallyComplex.finrank`. -/
theorem IsTotallyComplex.of_finrank_le_two_mul_nrComplexPlaces
    (h : Module.finrank ℚ K ≤ 2 * nrComplexPlaces K) : IsTotallyComplex K := by
  have h' := card_add_two_mul_card_eq_rank K
  exact nrRealPlaces_eq_zero_iff.mp (by omega)

/-- A number field of degree at most two with a nonreal embedding is totally complex. -/
theorem IsTotallyComplex.of_finrank_le_two_of_not_isReal (hK : Module.finrank ℚ K ≤ 2)
    {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ) : IsTotallyComplex K := by
  classical
  have : 0 < nrComplexPlaces K :=
    Fintype.card_pos_iff.mpr ⟨⟨InfinitePlace.mk σ, isComplex_mk_iff.mpr hσ⟩⟩
  exact .of_finrank_le_two_mul_nrComplexPlaces (by omega)

/-- A number field of degree `2` with negative discriminant, an imaginary quadratic field, is
totally complex: its single complex place uses up the degree. -/
theorem IsTotallyComplex.of_discr_lt_zero (hd : discr K < 0) (hK : Module.finrank ℚ K = 2) :
    IsTotallyComplex K :=
  .of_finrank_le_two_mul_nrComplexPlaces <| by
    rw [hK, InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hd (by omega)]

/-- A totally complex number field of degree `2`, an imaginary quadratic field, has negative
discriminant: the converse of `NumberField.IsTotallyComplex.of_discr_lt_zero`. Its single complex
place is odd in number, so by Brill's theorem the discriminant is not positive, and it is
nonzero. -/
theorem IsTotallyComplex.discr_lt_zero [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    discr K < 0 := by
  have h := (InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K).not.mp
    (by simp [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK])
  exact lt_of_le_of_ne (not_lt.mp h) (discr_ne_zero K)

/-- A number field of degree `2` is totally complex exactly when its discriminant is negative. -/
theorem isTotallyComplex_iff_discr_lt_zero_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    IsTotallyComplex K ↔ discr K < 0 :=
  ⟨fun _ ↦ IsTotallyComplex.discr_lt_zero hK, fun hd ↦ IsTotallyComplex.of_discr_lt_zero hd hK⟩

/-- A totally real number field of degree greater than one has two distinct real embeddings:
each of its complex embeddings, of which there are as many as the degree, is real. -/
theorem IsTotallyReal.nontrivial_ringHom_real [IsTotallyReal K]
    (hK : 1 < Module.finrank ℚ K) : Nontrivial (K →+* ℝ) := by
  rw [← Embeddings.card K ℂ, Fintype.one_lt_card_iff] at hK
  obtain ⟨φ, ψ, hφψ⟩ := hK
  have hφ := IsTotallyReal.complexEmbedding_isReal φ
  have hψ := IsTotallyReal.complexEmbedding_isReal ψ
  refine ⟨⟨hφ.embedding, hψ.embedding, fun h ↦ hφψ (RingHom.ext fun x ↦ ?_)⟩⟩
  rw [← hφ.coe_embedding_apply, ← hψ.coe_embedding_apply, h]

/-- The absolute norm is monotone in the values at the infinite places: if `w x ≤ w y` at every
infinite place `w`, then `|N x| ≤ |N y|` for the norm `N` to `ℚ`. -/
theorem InfinitePlace.abs_norm_le_abs_norm_of_forall_le {x y : K}
    (h : ∀ w : InfinitePlace K, w x ≤ w y) :
    |(Algebra.norm ℚ x : ℝ)| ≤ |(Algebra.norm ℚ y : ℝ)| := by
  rw [← Rat.cast_abs, ← Rat.cast_abs, ← prod_eq_abs_norm, ← prod_eq_abs_norm]
  exact Finset.prod_le_prod₀ (fun w _ ↦ by positivity)
    fun w _ ↦ pow_le_pow_left₀ (apply_nonneg w x) (h w) _

/-- If `K` has a single infinite place, a nonzero algebraic integer `x` of `K` has `1 ≤ ‖σ x‖` for
every complex embedding `σ`, since the absolute norm `|N(x)| ≥ 1` is a power of the value of `x`
at the only infinite place. -/
theorem one_le_norm_of_card_infinitePlace_eq_one (hK : Fintype.card (InfinitePlace K) = 1)
    (σ : K →+* ℂ) {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ ‖σ x‖ := by
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp hK.le
  simpa only [InfinitePlace.apply] using InfinitePlace.one_le_of_lt_one (w := InfinitePlace.mk σ)
    hx fun w hw ↦ (hw (Subsingleton.elim w _)).elim

/-- **Powers of images of algebraic integers.** If `K` has a single infinite place, `n ≠ 0`, and
the image of an algebraic integer of `K` under a complex embedding is `z ^ n` with `z ≠ 0`, then
`1 ≤ ‖z‖`, since a nonzero algebraic integer of `K` has image of absolute value at least one
(`NumberField.one_le_norm_of_card_infinitePlace_eq_one`). -/
theorem one_le_norm_of_map_eq_pow (hK : Fintype.card (InfinitePlace K) = 1) {σ : K →+* ℂ}
    {x : 𝓞 K} {z : ℂ} {n : ℕ} (hx : σ x = z ^ n) (hz : z ≠ 0) (hn : n ≠ 0) : 1 ≤ ‖z‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hz (by simp [← hx])
  have h1 := one_le_norm_of_card_infinitePlace_eq_one hK σ hx0
  rw [hx, norm_pow] at h1
  by_contra! hz1
  exact h1.not_gt (pow_lt_one₀ (norm_nonneg _) hz1 hn)

end NumberField

/-- An infinite place of `K` lies over its restriction to `k`.

Mathlib's `AbsoluteValue.LiesOver` instance is this statement for `AbsoluteValue.under`, which is
not the spelling `InfinitePlace.comap` produces, so it is registered here. Constructions indexed by
`w.comap (algebraMap k K)` that consume a `LiesOver` hypothesis, such as
`AbsoluteValue.Completion.map`, need it. -/
instance InfinitePlace.liesOver_comap {k : Type*} [Field k] [Algebra k K]
    (w : InfinitePlace K) : w.LiesOver (w.comap (algebraMap k K)) :=
  ⟨rfl⟩

/-- An infinite place of `K` lies over an infinite place `v` of `k` exactly when its restriction
to `k` is `v`. -/
theorem InfinitePlace.liesOver_iff_comap_eq {k : Type*} [Field k] [Algebra k K]
    {w : InfinitePlace K} {v : InfinitePlace k} :
    w.LiesOver v ↔ w.comap (algebraMap k K) = v :=
  ⟨fun _ ↦ InfinitePlace.LiesOver.comap_eq w v, fun h ↦ h ▸ InfinitePlace.liesOver_comap w⟩

/-- Grouping the infinite places of `K` by the place of `k` below them
(`InfinitePlace.liesOver_iff_comap_eq`): a product over the infinite places of `K` is the product
over the infinite places `v` of `k` of the products over the places of `K` above `v`. The inner
products are finitary products, so the statement needs no finiteness instance for the places
above `v`; rewrite with `finprod_eq_prod_of_fintype` where one is at hand. -/
theorem InfinitePlace.prod_eq_prod_finprod_liesOver (k : Type*) [Field k] [Algebra k K]
    [Fintype (InfinitePlace K)] [Fintype (InfinitePlace k)] {M : Type*} [CommMonoid M]
    (f : InfinitePlace K → M) :
    ∏ w : InfinitePlace K, f w =
      ∏ v : InfinitePlace k, ∏ᶠ w : {w : InfinitePlace K // w.LiesOver v}, f w.val := by
  classical
  rw [← Fintype.prod_fiberwise fun w : InfinitePlace K ↦ w.comap (algebraMap k K)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let e : {w : InfinitePlace K // w.comap (algebraMap k K) = v} ≃
      {w : InfinitePlace K // w.LiesOver v} :=
    Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.liesOver_iff_comap_eq.symm
  exact (finprod_eq_prod_of_fintype _).symm.trans
    (finprod_comp_equiv (f := fun w : {w : InfinitePlace K // w.LiesOver v} ↦ f w.val) e)

/-- If `w` lies over `v`, the embedding of `w` and its conjugate restrict to the embedding of `v`
and its conjugate, in one order or the other. This pairs the restriction of `w.embedding` given by
`InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq` with the matching
restriction of its conjugate. -/
theorem InfinitePlace.LiesOver.embedding_comp_eq_and_conjugate_embedding_comp_eq_or
    {k : Type*} [Field k] [Algebra k K]
    (w : InfinitePlace K) (v : InfinitePlace k) [w.LiesOver v] :
    (w.embedding.comp (algebraMap k K) = v.embedding ∧
      (ComplexEmbedding.conjugate w.embedding).comp (algebraMap k K) =
        ComplexEmbedding.conjugate v.embedding) ∨
    (w.embedding.comp (algebraMap k K) = ComplexEmbedding.conjugate v.embedding ∧
      (ComplexEmbedding.conjugate w.embedding).comp (algebraMap k K) = v.embedding) := by
  rcases embedding_comp_eq_or_conjugate_embedding_comp_eq w v with h | h
  · exact .inl ⟨h, by rw [ComplexEmbedding.conjugate_comp, h]⟩
  · refine .inr ⟨?_, h⟩
    rw [← h, ComplexEmbedding.conjugate_comp]
    exact (ComplexEmbedding.involutive_conjugate k _).symm

/-- Two complex embeddings over a common restriction agree if they induce the same infinite
place and that place is unramified over the base. -/
theorem InfinitePlace.mk_eq_mk_iff_of_isUnramified {L : Type*} [Field L] [Algebra K L]
    {φ ψ : L →+* ℂ} (h : φ.comp (algebraMap K L) = ψ.comp (algebraMap K L))
    (hφ : (mk φ).IsUnramified K) : mk φ = mk ψ ↔ φ = ψ := by
  refine ⟨fun he ↦ ?_, congrArg mk⟩
  rcases mk_eq_iff.mp he with he | hc
  · exact he
  have hr : ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) := by
    rw [ComplexEmbedding.isReal_iff, ← ComplexEmbedding.conjugate_comp, hc, h]
  have hφreal := (isUnramified_mk_iff_isUnmixed.mp hφ) hr
  exact (ComplexEmbedding.isReal_iff.mp hφreal).symm.trans hc

/-- The complex embeddings inducing an infinite place `w` are its embedding and the conjugate of
its embedding; these coincide exactly when `w` is real. -/
theorem InfinitePlace.setOf_mk_eq (w : InfinitePlace K) :
    {τ : K →+* ℂ | mk τ = w} = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext τ
  have h := mk_eq_iff (φ := τ) (ψ := w.embedding)
  rw [mk_embedding, ComplexEmbedding.conjugate, star_involutive.eq_iff] at h
  simpa [eq_comm (b := star _)] using h

/-- Only finitely many complex embeddings induce a given infinite place. -/
theorem InfinitePlace.finite_setOf_mk_eq (w : InfinitePlace K) :
    {σ : K →+* ℂ | mk σ = w}.Finite := by
  rw [setOf_mk_eq]
  exact Set.toFinite _

/-- The set of complex embeddings inducing `w` has cardinality `w.mult`. -/
theorem InfinitePlace.ncard_setOf_mk_eq (w : InfinitePlace K) :
    {σ : K →+* ℂ | mk σ = w}.ncard = w.mult := by
  rw [setOf_mk_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [conjugate_embedding_eq_of_isReal hw, Set.pair_eq_singleton, Set.ncard_singleton,
      hw.mult_eq_one]
  · rw [Set.ncard_pair fun h ↦ isComplex_iff.mp hw (ComplexEmbedding.isReal_iff.mpr h.symm),
      hw.mult_eq_two]

/-- At a real place `v`, the distinguished embedding `v.embedding` is the only complex embedding
inducing `v`. -/
theorem InfinitePlace.IsReal.eq_embedding {v : InfinitePlace K} (hv : v.IsReal)
    {σ : K →+* ℂ} (h : mk σ = v) : σ = v.embedding := by
  subst h
  exact (embedding_mk_eq_of_isReal (isReal_mk_iff.1 hv)).symm

/-- At a real place `v`, at most one complex embedding induces `v`. -/
theorem InfinitePlace.subsingleton_of_isReal {v : InfinitePlace K} (hv : v.IsReal) :
    Subsingleton {σ : K →+* ℂ // mk σ = v} :=
  ⟨fun σ τ ↦ Subtype.ext <| (hv.eq_embedding σ.property).trans
    (hv.eq_embedding τ.property).symm⟩

namespace InfinitePlace

variable (w : InfinitePlace K)

/-- The complex embeddings inducing a given infinite place. -/
abbrev EmbeddingAt := {σ : K →+* ℂ // mk σ = w}

/-- One embedding for a real place and two for a complex place. -/
theorem natCard_embeddingAt : Nat.card w.EmbeddingAt = w.mult := by
  rw [EmbeddingAt, ← Set.coe_ofPred, Nat.card_coe_set_eq, ncard_setOf_mk_eq]

instance instFiniteEmbeddingAt : Finite w.EmbeddingAt := by
  rw [EmbeddingAt, ← Set.coe_ofPred]
  exact w.finite_setOf_mk_eq.to_subtype

namespace EmbeddingAt

variable {w} (σ : w.EmbeddingAt)

/-- The label corresponding to the conjugate embedding. -/
noncomputable def conjugate : w.EmbeddingAt :=
  ⟨ComplexEmbedding.conjugate σ.val, (mk_conjugate_eq _).trans σ.property⟩

@[simp] theorem conjugate_val : σ.conjugate.val = ComplexEmbedding.conjugate σ.val := (rfl)

@[simp] theorem conjugate_conjugate : σ.conjugate.conjugate = σ := by
  apply Subtype.ext
  rw [conjugate_val, conjugate_val]
  exact star_star _

@[simp] theorem conjugate_eq_self_iff : σ.conjugate = σ ↔ w.IsReal := by
  have h := isReal_mk_iff (φ := σ.val)
  rw [σ.property, ComplexEmbedding.isReal_iff] at h
  rw [Subtype.ext_iff, conjugate_val, h]

/-- The continuous ℝ-algebra automorphism of ℂ taking `w.embedding` to `σ`.
It is the identity when `σ.val = w.embedding`, in particular at a real place,
and complex conjugation otherwise. -/
noncomputable def continuousAlgEquiv : ℂ ≃A[ℝ] ℂ := open Classical in
  if σ.val = w.embedding then ContinuousAlgEquiv.refl ℝ ℂ else Complex.conjCAE

/-- The distinguished embedding uses the identity automorphism. -/
theorem continuousAlgEquiv_of_eq (h : σ.val = w.embedding) :
    σ.continuousAlgEquiv = ContinuousAlgEquiv.refl ℝ ℂ := by
  rw [continuousAlgEquiv, ite_eq_left h]

/-- The other embedding uses complex conjugation. -/
theorem continuousAlgEquiv_of_ne (h : σ.val ≠ w.embedding) :
    σ.continuousAlgEquiv = Complex.conjCAE := by
  rw [continuousAlgEquiv, ite_eq_right h]

@[simp]
theorem continuousAlgEquiv_embedding :
    continuousAlgEquiv (w := w) ⟨w.embedding, mk_embedding w⟩ = ContinuousAlgEquiv.refl ℝ ℂ :=
  continuousAlgEquiv_of_eq (w := w) ⟨w.embedding, mk_embedding w⟩ rfl

/-- There is only one label at a real place, so its change of embedding is the identity. -/
theorem continuousAlgEquiv_of_isReal (hw : w.IsReal) :
    σ.continuousAlgEquiv = ContinuousAlgEquiv.refl ℝ ℂ :=
  σ.continuousAlgEquiv_of_eq (hw.eq_embedding σ.property)

/-- Applying the real algebra automorphism associated to a label gives its embedding. -/
@[simp]
theorem continuousAlgEquiv_apply_embedding (x : K) :
    σ.continuousAlgEquiv (w.embedding x) = σ.val x := by
  by_cases h : σ.val = w.embedding
  · rw [σ.continuousAlgEquiv_of_eq h, ContinuousAlgEquiv.refl_apply, h]
  · have hσ : σ.val ∈ {τ : K →+* ℂ | mk τ = w} := σ.property
    rw [setOf_mk_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rw [σ.continuousAlgEquiv_of_ne h, Complex.conjCAE_apply, hσ.resolve_left h,
      ComplexEmbedding.conjugate_coe_eq]

/-- At a complex place the automorphism for the conjugate label is
complex conjugation composed with the automorphism for the original label. -/
theorem continuousAlgEquiv_conjugate (hw : w.IsComplex) :
    σ.conjugate.continuousAlgEquiv = σ.continuousAlgEquiv.trans Complex.conjCAE := by
  by_cases h : σ.val = w.embedding
  · have hn : σ.conjugate.val ≠ w.embedding := by
      intro he
      exact not_isReal_iff_isComplex.mpr hw
        (σ.conjugate_eq_self_iff.mp (Subtype.ext (he.trans h.symm)))
    rw [σ.conjugate.continuousAlgEquiv_of_ne hn, σ.continuousAlgEquiv_of_eq h]
    rfl
  · have he : σ.conjugate.val = w.embedding := by
      ext x
      rw [conjugate_val, ComplexEmbedding.conjugate_coe_eq, ← σ.continuousAlgEquiv_apply_embedding,
        σ.continuousAlgEquiv_of_ne h, Complex.conjCAE_apply, starRingEnd_self_apply]
    rw [σ.conjugate.continuousAlgEquiv_of_eq he, σ.continuousAlgEquiv_of_ne h]
    ext z
    simp

end EmbeddingAt

variable {w} {M : Type*} [CommMonoid M]

/-- A product over the embeddings at a real place has only one factor. -/
@[to_additive /-- A sum over the embeddings at a real place has only one term. -/]
theorem IsReal.finprod_embeddingAt (hw : w.IsReal) (σ : w.EmbeddingAt) (f : w.EmbeddingAt → M) :
    ∏ᶠ τ, f τ = f σ := by
  let : Unique w.EmbeddingAt := @uniqueOfSubsingleton _ (subsingleton_of_isReal hw) σ
  exact finprod_unique f

/-- A product over the embeddings at a complex place uses both members of the conjugate pair. -/
@[to_additive /-- A sum over the embeddings at a complex place uses both conjugate labels. -/]
theorem IsComplex.finprod_embeddingAt (hw : w.IsComplex) (σ : w.EmbeddingAt)
    (f : w.EmbeddingAt → M) : ∏ᶠ τ, f τ = f σ * f σ.conjugate := by
  have hne : σ ≠ σ.conjugate :=
    fun h ↦ not_isReal_iff_isComplex.mpr hw (σ.conjugate_eq_self_iff.mp h.symm)
  have h : ({σ, σ.conjugate} : Set w.EmbeddingAt) = Set.univ := by
    rw [Set.eq_univ_iff_ncard, Set.ncard_pair hne, natCard_embeddingAt, hw.mult_eq_two]
  rw [← finprod_mem_univ, ← h, finprod_mem_pair hne]

end InfinitePlace

/-- The product of `‖τ x‖` over the complex embeddings `τ` inducing an infinite place `w` is
`w x ^ w.mult`. -/
theorem InfinitePlace.finprod_mem_setOf_mk_eq_norm_apply (w : InfinitePlace K) (x : K) :
    ∏ᶠ τ ∈ {τ : K →+* ℂ | mk τ = w}, ‖τ x‖ = w x ^ w.mult := by
  calc
    _ = ∏ᶠ _τ ∈ {τ : K →+* ℂ | mk τ = w}, w x :=
      finprod_mem_congr rfl fun τ hτ ↦ by rw [← InfinitePlace.apply, hτ.out]
    _ = _ := by rw [Set.finprod_mem_const, ncard_setOf_mk_eq]

/-- Every infinite place takes the value `n` at the numeral `n`. -/
@[simp]
protected theorem InfinitePlace.map_ofNat (w : InfinitePlace K) (n : ℕ) [n.AtLeastTwo] :
    w ofNat(n) = ofNat(n) := by
  simpa using w.map_natCast ofNat(n)

/-- An infinite place is archimedean: it takes the value `2` at `2`. -/
theorem InfinitePlace.not_isNonarchimedean (v : InfinitePlace K) : ¬IsNonarchimedean v.val := by
  intro h
  have := h.apply_natCast_le_one (n := 2) (by simp) (by simp)
  rw [← InfinitePlace.coe_apply, v.map_natCast] at this
  norm_num at this

/-- An infinite place of a field of characteristic zero restricts to the real absolute value on
`ℚ`. -/
@[simp]
theorem InfinitePlace.under_rat [CharZero K] (v : InfinitePlace K) :
    v.val.under ℚ = Rat.AbsoluteValue.real := by
  ext q
  rw [AbsoluteValue.under_apply, ← coe_apply, ← v.norm_embedding_eq, eq_ratCast (algebraMap ℚ K),
    map_ratCast, Complex.norm_ratCast]
  rfl

/-- An infinite place is never equivalent to a nonarchimedean absolute value. -/
theorem InfinitePlace.not_isEquiv_of_isNonarchimedean (v : InfinitePlace K)
    {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) : ¬ v.val.IsEquiv w :=
  fun h ↦ v.not_isNonarchimedean (h.isNonarchimedean_iff.mpr hw)

/-- At an infinite place, a square root of an integer `D` has size `√|D|`. -/
theorem InfinitePlace.apply_eq_sqrt_abs_of_sq_eq_intCast {E : Type*} [Field E]
    (v : InfinitePlace E) {D : ℤ} {b : E} (hb : b ^ 2 = (D : E)) : v b = √|(D : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact v.embedding.norm_apply_eq_sqrt_abs_of_sq_eq_intCast hb

/-- At an infinite place, a square root of `-d` has size `√d`. -/
theorem InfinitePlace.apply_eq_sqrt_of_sq_eq_neg_natCast {E : Type*} [Field E]
    (v : InfinitePlace E) {d : ℕ} {b : E} (hb : b ^ 2 = -(d : E)) : v b = √(d : ℝ) := by
  simpa using v.apply_eq_sqrt_abs_of_sq_eq_intCast (D := -d) (by push_cast; exact hb)

end NumberField

namespace NumberField.ComplexEmbedding

/-- Real ring homomorphisms `K →+* ℝ` correspond bijectively to the real complex embeddings of `K`,
by composing with the inclusion `ℝ →+* ℂ` and taking the real part as inverse. -/
def realRingHomEquiv (K : Type*) [Field K] :
    (K →+* ℝ) ≃ {φ : K →+* ℂ // IsReal φ} where
  toFun σ := ⟨Complex.ofRealHom.comp σ, isReal_iff.mpr (RingHom.ext fun x ↦ by simp)⟩
  invFun φ := φ.property.embedding
  left_inv σ := RingHom.ext fun x ↦ by simp [IsReal.embedding]
  right_inv φ := Subtype.ext (RingHom.ext fun x ↦ φ.property.coe_embedding_apply x)

@[simp]
theorem coe_realRingHomEquiv {K : Type*} [Field K] (σ : K →+* ℝ) :
    (realRingHomEquiv K σ : K →+* ℂ) = Complex.ofRealHom.comp σ :=
  (rfl)

@[simp]
theorem realRingHomEquiv_symm_apply {K : Type*} [Field K]
    (φ : {φ : K →+* ℂ // IsReal φ}) :
    (realRingHomEquiv K).symm φ = φ.property.embedding :=
  (rfl)

end NumberField.ComplexEmbedding

namespace NumberField.InfinitePlace

/-- Every complex embedding is the chosen embedding of an infinite place or its conjugate. -/
theorem exists_eq_embedding_or_conjugate {E : Type*} [Field E] (τ : E →+* ℂ) :
    ∃ w : InfinitePlace E, τ = w.embedding ∨ τ = ComplexEmbedding.conjugate w.embedding :=
  ⟨mk τ, (embedding_mk_eq τ).imp Eq.symm fun h ↦ by
    rw [h, ComplexEmbedding.involutive_conjugate E τ]⟩

/-- The number of ring homomorphisms from a number field `K` to `ℝ` equals the number of real
infinite places of `K`. -/
theorem natCard_ringHom_real (K : Type*) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  rw [← card_real_embeddings, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (ComplexEmbedding.realRingHomEquiv K)

end NumberField.InfinitePlace
