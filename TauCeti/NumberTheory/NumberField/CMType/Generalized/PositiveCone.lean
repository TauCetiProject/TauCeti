/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Generalized.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Algebraic.Denominator

/-!
# The positive imaginary cone of a CM type

Let `Ψ` be a generalized CM type of rank one on a commutative ring `E`, that is a CM type `Φ`
(`TauCeti.GeneralizedCMType.equivCMType`), recorded by its coefficients `Ψ τ ∈ {0, 1}`. Its
**positive imaginary cone** (`TauCeti.GeneralizedCMType.positiveImaginaryCone`) is the set of
`a ∈ E` that are purely imaginary under every complex embedding, `Re τ(a) = 0`, and have
`Im τ(a) > 0` at every embedding `τ` with coefficient one. These are the parameters of the
Riemann forms of type `Φ`: for a CM field `E` and `a` with `conj a = -a`, the trace form
`E_a(x, y) = Tr_{E/ℚ}(a x conj y)` satisfies `E_a(u, J u) > 0` for every nonzero `u ∈ ℝ ⊗ E`,
with `J` the complex structure of `Φ`, exactly when `a` lies in the cone
(`TauCeti.CMType.forall_pos_baseChange_traceRiemannForm_iff`). The signs at the remaining
embeddings are forced: since `Ψ (conj ∘ τ) = 1 - Ψ τ` and `(conj ∘ τ)(a) = conj (τ a)`, an element
of the cone has `Im τ(a) < 0` exactly where `Ψ τ = 0`.

The cone is closed under addition and under multiplication by totally positive elements `t`,
those with `τ(t) > 0` (a positive real number) for every `τ`; in particular under multiplication
by positive rationals. Complex conjugation `conj • Ψ` of the type negates the cone.

The cones of different types are disjoint, and when `E` has finitely many complex embeddings
their union is the set of elements `a` with `τ(a)` nonzero and purely imaginary for every `τ`: each
such `a` determines the type `{τ | Im τ(a) > 0}`. For a CM field `E` these are the nonzero `a` with
`conj a = -a`. Every cone of a CM number field is nonempty
(`TauCeti.GeneralizedCMType.positiveImaginaryCone_nonempty`): by weak approximation at the infinite
places there is `b ∈ E` with `Im τ(b) > 0` for every `τ` in the type, and `b - conj b` lies in the
cone. Thus every CM type of a CM number field is the type of some purely imaginary element.

## Main definitions

* `TauCeti.GeneralizedCMType.positiveImaginaryCone Ψ`: the positive imaginary cone of a rank-one
  generalized CM type.

## Main results

* `TauCeti.GeneralizedCMType.mem_positiveImaginaryCone_iff_im_pos_iff`: `a` lies in the cone of
  `Ψ` exactly when every `τ(a)` is purely imaginary with positive imaginary part exactly at the
  embeddings of `Ψ`.
* `TauCeti.GeneralizedCMType.add_mem_positiveImaginaryCone`,
  `TauCeti.GeneralizedCMType.mul_mem_positiveImaginaryCone`: the cone is closed under addition and
  under multiplication by totally positive elements.
* `TauCeti.GeneralizedCMType.positiveImaginaryCone_starRingAut_smul`: the cone of the conjugate
  type is the negative of the cone.
* `TauCeti.GeneralizedCMType.pairwise_disjoint_positiveImaginaryCone`: the cones of different types
  are disjoint, and `TauCeti.GeneralizedCMType.exists_mem_positiveImaginaryCone_iff`: when there
  are finitely many complex embeddings, they cover the elements whose images are nonzero and
  purely imaginary.
* `TauCeti.GeneralizedCMType.mem_positiveImaginaryCone_iff_complexConj_eq_neg`,
  `TauCeti.GeneralizedCMType.exists_mem_positiveImaginaryCone_iff_complexConj_eq_neg`: on a CM
  field the cones are described through complex conjugation, and when there are finitely many
  complex embeddings they partition the nonzero elements with `conj a = -a`.
* `TauCeti.GeneralizedCMType.positiveImaginaryCone_nonempty`: every cone of a CM number field is
  nonempty, and `TauCeti.GeneralizedCMType.exists_ringOfIntegers_mem_positiveImaginaryCone`: it
  contains an algebraic integer.
* `TauCeti.CMType.exists_nat_im_add_mul_pos`: shifting any element by a sufficiently large natural
  multiple of an element with positive imaginary parts under `Φ` makes all imaginary parts under
  `Φ` positive.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.5.3.
* J. S. Milne, *Complex Multiplication*, Example 2.9.
-/

public section

open NumberField NumberField.IsCMField
open scoped ComplexConjugate ComplexOrder Pointwise

namespace TauCeti.GeneralizedCMType

variable {E : Type*} [CommRing E]

/-- The **positive imaginary cone** of a generalized CM type `Ψ` of rank one: the elements `a` such
that `τ(a)` is purely imaginary for every complex embedding `τ`, with positive imaginary part
whenever `τ` has coefficient one in `Ψ`, that is whenever `τ` lies in the CM type of `Ψ`. -/
def positiveImaginaryCone (Ψ : GeneralizedCMType E 1) : Set E :=
  {a | ∀ τ : E →+* ℂ, (τ a).re = 0 ∧ (Ψ τ = 1 → 0 < (τ a).im)}

variable {Ψ : GeneralizedCMType E 1} {a b : E}

/-- Membership in the positive imaginary cone, by definition. -/
theorem mem_positiveImaginaryCone_iff :
    a ∈ Ψ.positiveImaginaryCone ↔ ∀ τ : E →+* ℂ, (τ a).re = 0 ∧ (Ψ τ = 1 → 0 < (τ a).im) :=
  Iff.rfl

/-- An element of the positive imaginary cone is purely imaginary under every embedding. -/
theorem re_eq_zero_of_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone)
    (τ : E →+* ℂ) : (τ a).re = 0 :=
  (ha τ).1

/-- An element of the positive imaginary cone has positive imaginary part at the embeddings with
coefficient one. -/
theorem im_pos_of_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone) {τ : E →+* ℂ}
    (hτ : Ψ τ = 1) : 0 < (τ a).im :=
  (ha τ).2 hτ

/-- An element of the positive imaginary cone has negative imaginary part at the embeddings with
coefficient zero, since their conjugates have coefficient one. -/
theorem im_neg_of_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone) {τ : E →+* ℂ}
    (hτ : Ψ τ = 0) : (τ a).im < 0 := by
  have h := im_pos_of_mem_positiveImaginaryCone ha (τ := star τ) (by rw [Ψ.apply_star, hτ])
  rwa [RingHom.star_apply, Complex.star_def, Complex.conj_im, neg_pos] at h

/-- For an element of the positive imaginary cone of `Ψ`, the embeddings at which it has positive
imaginary part are exactly those with coefficient one. -/
theorem im_pos_iff_of_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone)
    (τ : E →+* ℂ) : 0 < (τ a).im ↔ Ψ τ = 1 := by
  rcases Ψ.apply_eq_zero_or_eq_one τ with h | h
  · simp only [h, zero_ne_one, iff_false, not_lt]
    exact (im_neg_of_mem_positiveImaginaryCone ha h).le
  · simp only [h, iff_true]
    exact im_pos_of_mem_positiveImaginaryCone ha h

/-- **The cone through the signs of the imaginary parts.** `a` lies in the positive imaginary cone
of `Ψ` exactly when every `τ(a)` is purely imaginary, with positive imaginary part exactly at the
embeddings of `Ψ`. -/
theorem mem_positiveImaginaryCone_iff_im_pos_iff :
    a ∈ Ψ.positiveImaginaryCone ↔ ∀ τ : E →+* ℂ, (τ a).re = 0 ∧ (0 < (τ a).im ↔ Ψ τ = 1) :=
  ⟨fun ha τ ↦ ⟨(ha τ).1, im_pos_iff_of_mem_positiveImaginaryCone ha τ⟩,
    fun h τ ↦ ⟨(h τ).1, (h τ).2.2⟩⟩

/-- An element of the positive imaginary cone has nonzero image under every embedding. -/
theorem apply_ne_zero_of_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone)
    (τ : E →+* ℂ) : τ a ≠ 0 := fun h ↦ by
  rcases Ψ.apply_eq_zero_or_eq_one τ with hτ | hτ
  · simpa [h] using im_neg_of_mem_positiveImaginaryCone ha hτ
  · simpa [h] using im_pos_of_mem_positiveImaginaryCone ha hτ

/-- If `E` has a complex embedding, then `0` is not in any positive imaginary cone. -/
theorem zero_notMem_positiveImaginaryCone [Nonempty (E →+* ℂ)] :
    (0 : E) ∉ Ψ.positiveImaginaryCone := fun h ↦
  apply_ne_zero_of_mem_positiveImaginaryCone h (Classical.arbitrary _) (map_zero _)

/-- The positive imaginary cone is closed under addition. -/
theorem add_mem_positiveImaginaryCone (ha : a ∈ Ψ.positiveImaginaryCone)
    (hb : b ∈ Ψ.positiveImaginaryCone) : a + b ∈ Ψ.positiveImaginaryCone := fun τ ↦ by
  simp only [map_add, Complex.add_re, Complex.add_im, (ha τ).1, (hb τ).1, add_zero, true_and]
  exact fun hτ ↦ add_pos ((ha τ).2 hτ) ((hb τ).2 hτ)

/-- The positive imaginary cone is closed under multiplication by totally positive elements, those
`t` whose image `τ(t)` is a positive real number for every complex embedding `τ`. -/
theorem mul_mem_positiveImaginaryCone {t : E} (ht : ∀ τ : E →+* ℂ, 0 < τ t)
    (ha : a ∈ Ψ.positiveImaginaryCone) : t * a ∈ Ψ.positiveImaginaryCone := fun τ ↦ by
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 (ht τ)
  simp only [map_mul, Complex.mul_re, Complex.mul_im, (ha τ).1, ← him, mul_zero, zero_mul,
    sub_zero, add_zero, true_and]
  exact fun hτ ↦ mul_pos hre ((ha τ).2 hτ)

/-- The positive imaginary cone is closed under multiplication by positive rationals. -/
theorem smul_mem_positiveImaginaryCone [Algebra ℚ E] {q : ℚ} (hq : 0 < q)
    (ha : a ∈ Ψ.positiveImaginaryCone) : q • a ∈ Ψ.positiveImaginaryCone := by
  rw [Algebra.smul_def]
  refine mul_mem_positiveImaginaryCone (fun τ ↦ ?_) ha
  rw [show τ (algebraMap ℚ E q) = q from eq_ratCast (τ.comp (algebraMap ℚ E)) q,
    ← Complex.ofReal_ratCast, Complex.zero_lt_real]
  exact_mod_cast hq

/-- **The cones of different types are disjoint**: an element of a positive imaginary cone
determines the type, as the set of embeddings at which it has positive imaginary part. -/
theorem pairwise_disjoint_positiveImaginaryCone :
    Pairwise (Function.onFun Disjoint (positiveImaginaryCone : GeneralizedCMType E 1 → Set E)) := by
  refine fun Ψ Ψ' hne ↦ Set.disjoint_left.2 fun a ha ha' ↦ hne (ext fun τ ↦ ?_)
  have h := (im_pos_iff_of_mem_positiveImaginaryCone ha τ).symm.trans
    (im_pos_iff_of_mem_positiveImaginaryCone ha' τ)
  rcases Ψ.apply_eq_zero_or_eq_one τ with h₁ | h₁ <;>
    rcases Ψ'.apply_eq_zero_or_eq_one τ with h₂ | h₂ <;> simp_all

/-- **Every nonzero purely imaginary element has a type.** When `E` has finitely many complex
embeddings, `a` lies in the positive imaginary cone of some rank-one generalized CM type exactly
when every `τ(a)` is nonzero and purely imaginary; the type is `{τ | Im τ(a) > 0}`, and it is
unique by `TauCeti.GeneralizedCMType.pairwise_disjoint_positiveImaginaryCone`. -/
theorem exists_mem_positiveImaginaryCone_iff [Finite (E →+* ℂ)] :
    (∃ Ψ : GeneralizedCMType E 1, a ∈ Ψ.positiveImaginaryCone) ↔
      ∀ τ : E →+* ℂ, (τ a).re = 0 ∧ τ a ≠ 0 := by
  refine ⟨fun ⟨Ψ, ha⟩ τ ↦ ⟨(ha τ).1, apply_ne_zero_of_mem_positiveImaginaryCone ha τ⟩,
    fun h ↦ ?_⟩
  have him (τ : E →+* ℂ) : (τ a).im ≠ 0 := fun him ↦ (h τ).2 (Complex.ext (h τ).1 him)
  let Φ : CMType E :=
    { carrier := {τ | 0 < (τ a).im}
      star_mem_iff' τ := by
        simp only [Set.mem_ofPred_eq, RingHom.star_apply, Complex.star_def, Complex.conj_im,
          neg_pos, not_lt]
        exact (him τ).le_iff_lt.symm }
  refine ⟨ofCMType Φ, fun τ ↦ ⟨(h τ).1, fun hτ ↦ ?_⟩⟩
  exact ofCMType_apply_eq_one_iff.1 hτ

/-- Complex conjugation `conj • Ψ` of a type negates its positive imaginary cone. -/
@[simp]
theorem positiveImaginaryCone_starRingAut_smul [CMType.StarCompCommute E]
    (Ψ : GeneralizedCMType E 1) :
    ((starRingAut : RingAut ℂ) • Ψ).positiveImaginaryCone = -Ψ.positiveImaginaryCone := by
  ext a
  simp only [Set.mem_neg, mem_positiveImaginaryCone_iff, starRingAut_smul_apply, map_neg,
    Complex.neg_re, Complex.neg_im, neg_eq_zero, neg_pos]
  refine ⟨fun h τ ↦ ?_, fun h τ ↦ ?_⟩
  · have := h (star τ)
    simp only [star_star, RingHom.star_apply, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_pos] at this
    exact this
  · have := h (star τ)
    simp only [RingHom.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im] at this
    exact ⟨this.1, fun hτ ↦ neg_lt_zero.1 (this.2 hτ)⟩

/-! ### The positive imaginary cone of a CM field -/

section CMField

variable {K : Type*} [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
  {Ψ : GeneralizedCMType K 1} {a : K}

/-- On a CM field, `a` lies in the positive imaginary cone of `Ψ` exactly when complex conjugation
negates it and `Im τ(a) > 0` at every embedding `τ` with coefficient one. -/
theorem mem_positiveImaginaryCone_iff_complexConj_eq_neg :
    a ∈ Ψ.positiveImaginaryCone ↔
      complexConj K a = -a ∧ ∀ τ : K →+* ℂ, Ψ τ = 1 → 0 < (τ a).im := by
  rw [complexConj_eq_neg_iff_forall_re_eq_zero, mem_positiveImaginaryCone_iff, forall_and]

/-- **The cones partition the purely imaginary elements of a CM field.** When `K` has finitely
many complex embeddings, a nonzero `a` with `conj a = -a` lies in the positive imaginary cone of
exactly one rank-one generalized CM type
(`TauCeti.GeneralizedCMType.pairwise_disjoint_positiveImaginaryCone`), and every element of a cone
is of this form. -/
theorem exists_mem_positiveImaginaryCone_iff_complexConj_eq_neg [Finite (K →+* ℂ)] :
    (∃ Ψ : GeneralizedCMType K 1, a ∈ Ψ.positiveImaginaryCone) ↔ complexConj K a = -a ∧ a ≠ 0 := by
  simp only [exists_mem_positiveImaginaryCone_iff, forall_and, map_ne_zero,
    complexConj_eq_neg_iff_forall_re_eq_zero, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h ↦ h (Classical.arbitrary _), fun h _ ↦ h⟩

/-- For `b` in a CM field with `Im τ(b) > 0` at every embedding `τ` with coefficient one, the
purely imaginary element `b - conj b`, with `τ(b - conj b) = 2 i Im τ(b)`, lies in the positive
imaginary cone. -/
theorem sub_complexConj_mem_positiveImaginaryCone {b : K}
    (hb : ∀ τ : K →+* ℂ, Ψ τ = 1 → 0 < (τ b).im) :
    b - complexConj K b ∈ Ψ.positiveImaginaryCone := fun τ ↦ by
  simp only [map_sub, complexEmbedding_complexConj, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, sub_self, sub_neg_eq_add, true_and]
  exact fun hτ ↦ add_pos (hb τ hτ) (hb τ hτ)

end CMField

section NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **The positive imaginary cone of a CM field is nonempty.** For every rank-one generalized CM
type `Ψ` of a CM number field there is a purely imaginary `a` with `Im τ(a) > 0` at the embeddings
`τ` of `Ψ`. By weak approximation at the infinite places
(`TauCeti.CMType.denseRange_embedding`) some `b` has `Im τ(b) > 0` for every `τ` in the CM type of
`Ψ`, and `b - conj b` lies in the cone. -/
theorem positiveImaginaryCone_nonempty (Ψ : GeneralizedCMType K 1) :
    Ψ.positiveImaginaryCone.Nonempty := by
  let Φ := Ψ.toCMType
  have hopen : IsOpen (Set.univ.pi fun _ : InfinitePlace K ↦ {z : ℂ | 0 < z.im}) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨b, hb⟩ := Φ.denseRange_embedding.exists_mem_open hopen
    ⟨fun _ ↦ Complex.I, fun _ _ ↦ by simp⟩
  refine ⟨_, sub_complexConj_mem_positiveImaginaryCone (b := b) fun τ hτ ↦ ?_⟩
  have hτΦ : τ ∈ Φ := mem_toCMType.2 hτ
  simpa [Φ.embedding_mk hτΦ] using hb (InfinitePlace.mk τ) (Set.mem_univ _)

/-- **The positive imaginary cone of a CM number field contains an algebraic integer.** Clearing
the denominator of any element of `Ψ.positiveImaginaryCone` produces `z ∈ 𝓞 K` lying in the cone. -/
theorem exists_ringOfIntegers_mem_positiveImaginaryCone (Ψ : GeneralizedCMType K 1) :
    ∃ z : 𝓞 K, (z : K) ∈ Ψ.positiveImaginaryCone := by
  obtain ⟨w, hw⟩ := Ψ.positiveImaginaryCone_nonempty
  let d : ℕ := Algebra.natDenominator w
  have hd_pos : 0 < d := Nat.pos_of_ne_zero
    (Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (.of_finite ℚ w))
  refine ⟨⟨d • w, Algebra.isIntegral_natDenominator_smul w⟩, ?_⟩
  simpa [nsmul_eq_mul, Algebra.smul_def] using
    smul_mem_positiveImaginaryCone (q := (d : ℚ)) (Nat.cast_pos.mpr hd_pos) hw

end NumberField

end TauCeti.GeneralizedCMType

namespace TauCeti.CMType

/-- **Positive imaginary shift.** Given a CM type `Φ` on a ring `E` with finitely many complex
embeddings, an element `x : E`, and `z : E` with `Im φ(z) > 0` for every `φ ∈ Φ`, some natural
multiple `k * z` shifts `x` into `{y | ∀ φ ∈ Φ, 0 < Im φ(y)}`. -/
theorem exists_nat_im_add_mul_pos {E : Type*} [CommRing E] [Finite (E →+* ℂ)]
    (Φ : CMType E) (x z : E) (hz : ∀ φ : Φ, 0 < ((φ : E →+* ℂ) z).im) :
    ∃ k : ℕ, ∀ φ : Φ, 0 < ((φ : E →+* ℂ) (x + (k : E) * z)).im := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun φ : Φ ↦ |((φ : E →+* ℂ) x).im| / ((φ : E →+* ℂ) z).im
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, fun φ ↦ ?_⟩
  have hmul : |((φ : E →+* ℂ) x).im| < (k : ℝ) * ((φ : E →+* ℂ) z).im :=
    (div_lt_iff₀ (hz φ)).mp ((hB φ).trans_lt hk)
  have hneg : -((φ : E →+* ℂ) x).im < (k : ℝ) * ((φ : E →+* ℂ) z).im :=
    (neg_le_abs _).trans_lt hmul
  have him_term : ((φ : E →+* ℂ) ((k : E) * z)).im = (k : ℝ) * ((φ : E →+* ℂ) z).im := by
    simp [Complex.mul_im]
  rw [map_add, Complex.add_im, him_term]
  linarith

end TauCeti.CMType
