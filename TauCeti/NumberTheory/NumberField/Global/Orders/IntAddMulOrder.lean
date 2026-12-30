/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# The order `ℤ + f 𝓞 K`

For a positive integer `f`, the set `ℤ + f 𝓞 K` of algebraic integers congruent to a rational
integer modulo `f` is an order of the number field `K`. In a quadratic field it is the order of
conductor `f`, and every order arises this way for exactly one `f`; that comparison lives in
`TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor`. This file collects
what holds in every degree `n = [K : ℚ]`.

Modulo `f 𝓞 K`, the order `ℤ + f 𝓞 K` is the image of `ℤ`. Since a rational integer divisible
by `f` in `𝓞 K` is divisible by `f` in `ℤ`, this image is `ℤ / f`, of size `f` inside a ring of
size `f ^ n`. Hence `[𝓞 K : ℤ + f 𝓞 K] = f ^ (n - 1)`, the discriminant is
`f ^ (2 (n - 1)) disc K`, and the residue ring of the order modulo `f 𝓞 K` is `ℤ / f`. Moreover,
for `f > 1`, the only roots of unity in `ℤ + f 𝓞 K` are `±1`: replacing `a` in `ζ = a + f y` by
its balanced residue modulo `f` places `y` strictly inside the unit disk at every infinite place,
forcing `y = 0`.

## Main definitions

* `TauCeti.GlobalNumberFields.intAddMulOrder K f`: the order `ℤ + f 𝓞 K`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.quotientIntAddMulOrderEquiv`: the residue ring
  of `ℤ + f 𝓞 K` modulo `f 𝓞 K` is `ZMod f`; it sends the class of `a + f y` to `a`
  (`TauCeti.GlobalNumberFields.NumberFieldOrder.quotientIntAddMulOrderEquiv_mk`).

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_intAddMulOrder`:
  `[𝓞 K : ℤ + f 𝓞 K] = f ^ (n - 1)`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.discr_intAddMulOrder`: the discriminant of
  `ℤ + f 𝓞 K` is `f ^ (2 (n - 1)) disc K`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_iff`: for
  `n ≥ 2`, `ℤ + f 𝓞 K ⊆ ℤ + g 𝓞 K` exactly when `g ∣ f`; the inclusion for `g ∣ f` holds in every
  degree (`TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_of_dvd`).
* `TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_inj`: for `n ≥ 2`, the orders
  `ℤ + f 𝓞 K` are pairwise distinct.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.mem_intAddMulOrder_iff_exists_of_forall_exists`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.toSubmodule_intAddMulOrder_eq_span_of_forall_exists`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_eq_adjoin_of_forall_exists`: if
  `𝓞 K = ℤ + ℤ θ`, as in a quadratic field, then `ℤ + f 𝓞 K = ℤ + ℤ · f θ = ℤ[f θ]`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.map_mem_intAddMulOrder_iff`: an isomorphism of
  number fields `K ≃+* L` carries `ℤ + f 𝓞 K` onto `ℤ + f 𝓞 L`; conversely, for `n ≥ 2`, it
  carries `ℤ + f 𝓞 K` onto `ℤ + g 𝓞 L` only if `f = g`
  (`TauCeti.GlobalNumberFields.NumberFieldOrder.eq_of_forall_map_mem_intAddMulOrder_iff`).
* `TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_one`: the Picard group of
  `ℤ + 1 𝓞 K` has `h_K` elements.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder_one`: the
  units of `ℤ + 1 𝓞 K` have index `1` in the units of `𝓞 K`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.eq_one_or_eq_neg_one_of_mem_intAddMulOrder`: for
  `f > 1`, the only roots of unity in `ℤ + f 𝓞 K` are `±1`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.card_units_quotientIntAddMulOrder`: the residue
  ring of `ℤ + f 𝓞 K` modulo `f 𝓞 K` has `φ(f)` units.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Lemma 7.2.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (f : ℕ) [NeZero f]

/-- The `ℤ`-subalgebra `ℤ + f 𝓞 K` of `K`. -/
private def intAddMulSubalgebra : Subalgebra ℤ K where
  carrier := {x | ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * (y : K)}
  mul_mem' := by
    rintro _ _ ⟨a, y, rfl⟩ ⟨b, z, rfl⟩
    refine ⟨a * b, a * z + b * y + f * y * z, ?_⟩
    simp only [map_add, map_mul, map_intCast, map_natCast]
    push_cast
    ring
  add_mem' := by
    rintro _ _ ⟨a, y, rfl⟩ ⟨b, z, rfl⟩
    exact ⟨a + b, y + z, by simp only [map_add]; push_cast; ring⟩
  algebraMap_mem' a := ⟨a, 0, by simp⟩

/-- **The order `ℤ + f 𝓞 K`**: the algebraic integers congruent to a rational integer modulo `f`.
-/
def intAddMulOrder : NumberFieldOrder K where
  toSubalgebra := intAddMulSubalgebra K f
  finite := by
    have h : intAddMulSubalgebra K f ≤ integralClosure ℤ K := by
      rintro _ ⟨a, y, rfl⟩
      exact add_mem (Subalgebra.algebraMap_mem _ a)
        (mul_mem (Subalgebra.natCast_mem _ f) y.property)
    have : Module.Finite ℤ (integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
    exact Module.Finite.of_injective (Subalgebra.inclusion h).toLinearMap
      (Subalgebra.inclusion_injective h)
  spans := by
    refine top_unique ((maximalNumberFieldOrder K).spans.symm.trans_le (Submodule.span_le.mpr ?_))
    intro y hy
    rw [SetLike.mem_coe, maximalNumberFieldOrder_toSubalgebra] at hy
    have hf : (f : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hy' : y = (f : ℚ)⁻¹ • ((f : K) * y) := by
      rw [Rat.smul_def]
      push_cast
      field_simp
    rw [hy']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ⟨y, hy⟩, by simp⟩)

namespace NumberFieldOrder

variable {K f}

/-- An element of `K` lies in `ℤ + f 𝓞 K` exactly when it is a rational integer plus `f` times an
algebraic integer. -/
@[simp]
theorem mem_intAddMulOrder {x : K} :
    x ∈ (intAddMulOrder K f).toSubalgebra ↔ ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * (y : K) :=
  Iff.rfl

/-- An algebraic integer lies in `ℤ + f 𝓞 K` exactly when it is a rational integer plus `f` times an
algebraic integer. -/
theorem mem_toRingOfIntegers_intAddMulOrder {x : 𝓞 K} :
    x ∈ (intAddMulOrder K f).toRingOfIntegers ↔ ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * y := by
  rw [mem_toRingOfIntegers, mem_intAddMulOrder]
  refine exists_congr fun a ↦ exists_congr fun y ↦ ?_
  rw [← RingOfIntegers.coe_injective.eq_iff]
  simp

/-- An algebraic integer lies in `ℤ + f 𝓞 K` exactly when its residue modulo `f` is the residue
of a rational integer. -/
private theorem mem_toRingOfIntegers_intAddMulOrder_iff_mk {x : 𝓞 K} :
    x ∈ (intAddMulOrder K f).toRingOfIntegers ↔
      ∃ a : ℤ, (a : 𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) = Ideal.Quotient.mk _ x := by
  rw [mem_toRingOfIntegers_intAddMulOrder]
  refine exists_congr fun a ↦ ?_
  rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(f : 𝓞 K)})) a, eq_comm, Ideal.Quotient.eq,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by ring⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [mul_comm, hy]; ring⟩

section

variable {c m : ℕ} [NeZero c] [NeZero m]

/-- Inside `O_c`, the order `O_{cm}` is the preimage of the scalar residues modulo `m O_c`. -/
theorem mem_toRingOfIntegers_intAddMulOrder_mul_iff
    {x : (intAddMulOrder K c).toRingOfIntegers} :
    (x : 𝓞 K) ∈ (intAddMulOrder K (c * m)).toRingOfIntegers ↔
      ∃ a : ℤ, Ideal.Quotient.mk (Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)}) x =
        a := by
  rw [mem_toRingOfIntegers_intAddMulOrder]
  simp only [← map_intCast (Ideal.Quotient.mk
    (Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, y, hy⟩
    let z : (intAddMulOrder K c).toRingOfIntegers :=
      ⟨c * y, mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, y, by simp⟩⟩
    refine ⟨a, z, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_sub, SubringClass.coe_intCast, Subalgebra.coe_mul,
      SubringClass.coe_natCast, z, hy, Nat.cast_mul]
    ring
  · rintro ⟨a, y, hy⟩
    obtain ⟨b, z, hz⟩ := mem_toRingOfIntegers_intAddMulOrder.mp y.property
    refine ⟨a + m * b, z, ?_⟩
    rw [eq_add_of_sub_eq hy, Subalgebra.coe_add, Subalgebra.coe_mul, SubringClass.coe_natCast,
      SubringClass.coe_intCast, hz]
    push_cast
    ring

variable (K c m)

/-- The ideal `m O_c` of `O_c` is contained in `O_{cm}`. -/
theorem span_natCast_le_intAddMulOrder_mul :
    ∀ x ∈ Ideal.span {(m : (intAddMulOrder K c).toRingOfIntegers)},
      (x : 𝓞 K) ∈ (intAddMulOrder K (c * m)).toRingOfIntegers := by
  intro x hx
  exact mem_toRingOfIntegers_intAddMulOrder_mul_iff.mpr
    ⟨0, by rw [Int.cast_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩

end

variable (K f)

/-- **The index of `ℤ + f 𝓞 K`.** For a number field of degree `n`,
`[𝓞 K : ℤ + f 𝓞 K] = f ^ (n - 1)`. -/
@[simp]
theorem index_intAddMulOrder :
    (intAddMulOrder K f).index = f ^ (Module.finrank ℚ K - 1) := by
  set I := Ideal.span {(f : 𝓞 K)}
  set π := Ideal.Quotient.mk I
  -- The order is the preimage of the additive subgroup `ℤ · 1` of `𝓞 K / f`.
  have hS : (Subalgebra.toSubmodule (intAddMulOrder K f).toRingOfIntegers).toAddSubgroup =
      (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).comap π.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule,
      mem_toRingOfIntegers_intAddMulOrder_iff_mk]
    simp [AddSubgroup.mem_zmultiples_iff, π, I]
  have hindex : (intAddMulOrder K f).index = (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).index := by
    rw [index_eq_addSubgroup_index, hS,
      AddSubgroup.index_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  -- `𝓞 K / f` has `f ^ n` elements, and its subgroup `ℤ · 1` has `f`.
  have hcard : Nat.card (𝓞 K ⧸ I) = f ^ Module.finrank ℚ K :=
    RingOfIntegers.natCard_quotient_span_natCast f
  have hone : Nat.card (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)) = f := by
    rw [Nat.card_zmultiples, CharP.eq _ (CharP.addOrderOf_one _)
      (RingOfIntegers.charP_quotient_span_natCast K f)]
  have hmul := (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).index_mul_card
  rw [hone, hcard, ← pow_sub_one_mul Module.finrank_pos.ne'] at hmul
  exact hindex.trans (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero f) hmul)

/-- **The discriminant of `ℤ + f 𝓞 K`.** For a number field of degree `n`, the order
`ℤ + f 𝓞 K` has discriminant `f ^ (2 (n - 1)) disc K`. -/
theorem discr_intAddMulOrder :
    (intAddMulOrder K f).discr =
      (f : ℤ) ^ (2 * (Module.finrank ℚ K - 1)) * NumberField.discr K := by
  rw [discr_eq_index_sq_mul, index_intAddMulOrder]
  push_cast
  ring

/-- `ℤ + 1 𝓞 K` is the maximal order. -/
@[simp]
theorem intAddMulOrder_one : intAddMulOrder K 1 = maximalNumberFieldOrder K :=
  (index_eq_one_iff _).mp (by simp [index_intAddMulOrder])

/-- **The maximal-order specialization.** The Picard group of `ℤ + 1 𝓞 K` has `h_K` elements. -/
theorem card_pic_intAddMulOrder_one :
    Nat.card (Pic (intAddMulOrder K 1)) = Nat.card (ClassGroup (𝓞 K)) := by
  rw [intAddMulOrder_one]
  exact Nat.card_congr (maximalOrderPicEquiv K).toEquiv

/-- **The unit index of the maximal order.** Every unit of `𝓞 K` is a unit of `ℤ + 1 𝓞 K`, so
`[(𝓞 K)ˣ : O_1ˣ] = 1`. -/
@[simp]
theorem index_range_unitsMap_intAddMulOrder_one :
    (Units.map ((intAddMulOrder K 1).toRingOfIntegers.val :
      (intAddMulOrder K 1).toRingOfIntegers →* 𝓞 K)).range.index = 1 := by
  rw [Subgroup.index_eq_one, MonoidHom.range_eq_top]
  intro ε
  have hmem (x : 𝓞 K) : x ∈ (intAddMulOrder K 1).toRingOfIntegers :=
    mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, x, by simp⟩
  exact ⟨⟨⟨ε, hmem _⟩, ⟨_, hmem _⟩, Subtype.ext ε.mul_inv, Subtype.ext ε.inv_mul⟩,
    Units.ext rfl⟩

/-- If `g ∣ f`, then `ℤ + f 𝓞 K ⊆ ℤ + g 𝓞 K`. -/
theorem intAddMulOrder_le_intAddMulOrder_of_dvd {f g : ℕ} [NeZero f] [NeZero g] (h : g ∣ f) :
    (intAddMulOrder K f).toSubalgebra ≤ (intAddMulOrder K g).toSubalgebra := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨a, y, rfl⟩
  exact ⟨a, k * y, by push_cast; ring⟩

variable {K}

/-- For `z` on the unit circle with `z ≠ -1` and a balanced residue `-n < 2 r ≤ n` modulo `n > 1`,
the distance `‖z - r‖` is strictly less than `n`. -/
private theorem norm_sub_intCast_lt_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ -1)
    {n : ℕ} (hn : 1 < n) {r : ℤ} (hlo : -(n : ℤ) < 2 * r) (hhi : 2 * r ≤ n) :
    ‖z - (r : ℂ)‖ < (n : ℝ) := by
  by_cases h21 : n = 2 ∧ r = 1
  · rcases h21 with ⟨rfl, rfl⟩
    have hpos : 0 < ‖z + 1‖ := norm_pos_iff.mpr fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
    have h1 := Complex.norm_sub_one_sq_eq_of_norm_eq_one hz
    have h2 := Complex.norm_sub_one_sq_eq_of_norm_eq_one (z := -z) (by simpa using hz)
    rw [show -z - 1 = -(z + 1) by ring, norm_neg, Complex.neg_re] at h2
    push_cast
    nlinarith [norm_nonneg (z - 1)]
  · have h1r : (1 : ℝ) + |(r : ℝ)| < (n : ℝ) := by
      exact_mod_cast (show (1 : ℤ) + |r| < n by
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0]; omega
        · rw [abs_of_neg hr0]; omega)
    calc ‖z - (r : ℂ)‖ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
      _ = 1 + |(r : ℝ)| := by rw [hz, Complex.norm_intCast]
      _ < n := h1r

variable {f} in
/-- **Roots of unity in `ℤ + f 𝓞 K`.** In any number field, a root of unity lying in the order
`ℤ + f 𝓞 K` with `f > 1` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_intAddMulOrder (hf : 1 < f)
    {u : (𝓞 K)ˣ} (hu : u ∈ NumberField.Units.torsion K)
    (huf : (u : 𝓞 K) ∈ (intAddMulOrder K f).toRingOfIntegers) : u = 1 ∨ u = -1 := by
  by_cases hm1 : u = -1
  · exact Or.inr hm1
  obtain ⟨a, y, hy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp huf
  -- Replace `a` by its balanced representative `r` modulo `f`, with `-f < 2 * r ≤ f`.
  obtain ⟨r, y', hy', hr_lo, hr_hi⟩ :
      ∃ (r : ℤ) (y' : 𝓞 K), (u : 𝓞 K) = r + f * y' ∧ -(f : ℤ) < 2 * r ∧ 2 * r ≤ f := by
    let q : ℤ := if 2 * (a % f) ≤ f then a / f else a / f + 1
    refine ⟨a - f * q, q + y, by rw [hy]; push_cast; ring, ?_⟩
    have := Int.emod_add_mul_ediv a f
    have := Int.emod_nonneg a (show (f : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos a (show (0 : ℤ) < f by omega)
    dsimp only [q]; split_ifs
    · omega
    · rw [mul_add, mul_one]; omega
  -- Every infinite place maps `y'` strictly inside the unit disk, forcing `y' = 0`.
  have hlt : ∀ w : InfinitePlace K, w (y' : K) < 1 := by
    intro w
    set φ : K →+* ℂ := w.embedding
    have hφu : ‖φ ((u : 𝓞 K) : K)‖ = 1 := by
      simpa [φ, InfinitePlace.norm_embedding_eq] using (NumberField.Units.mem_torsion K).mp hu w
    have hφne : φ ((u : 𝓞 K) : K) ≠ -1 := fun h ↦
      hm1 (Units.ext (RingOfIntegers.coe_injective (φ.injective (by simpa using h))))
    have hφeq : φ ((u : 𝓞 K) : K) - (r : ℂ) = (f : ℂ) * φ (y' : K) := by
      have hK : ((u : 𝓞 K) : K) = (r : K) + (f : K) * (y' : K) := by
        simpa using congrArg (algebraMap (𝓞 K) K) hy'
      simpa [sub_eq_iff_eq_add', add_comm] using congrArg φ hK
    have hnorm_lt := norm_sub_intCast_lt_of_norm_eq_one hφu hφne hf hr_lo hr_hi
    have hfy : (f : ℝ) * w (y' : K) = ‖φ ((u : 𝓞 K) : K) - (r : ℂ)‖ := by
      rw [hφeq, norm_mul, Complex.norm_natCast, ← InfinitePlace.norm_embedding_eq w]
    nlinarith [show (0 : ℝ) < f by exact_mod_cast (show 0 < f by omega)]
  have hy'0 : y' = 0 := by
    by_contra hy'0
    exact (hlt (Classical.arbitrary _)).not_ge
      (InfinitePlace.one_le_of_lt_one hy'0 fun z _ ↦ hlt z)
  have hur : (u : 𝓞 K) = r := by simpa [hy'0] using hy'
  have hr1 : |r| = 1 := by
    have h1 := (NumberField.Units.mem_torsion K).mp hu (Classical.arbitrary _)
    rw [← InfinitePlace.norm_embedding_eq] at h1
    exact_mod_cast (show |(r : ℝ)| = 1 by simpa [hur] using h1)
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hr1 with rfl | rfl
  · exact Or.inl (Units.ext (by simpa using hur))
  · exact Or.inr (Units.ext (by simpa using hur))

/-- **Inclusions between the orders `ℤ + f 𝓞 K`.** In degree at least two,
`ℤ + f 𝓞 K ⊆ ℤ + g 𝓞 K` exactly when `g ∣ f`. -/
theorem intAddMulOrder_le_intAddMulOrder_iff (hK : 1 < Module.finrank ℚ K) {f g : ℕ}
    [NeZero f] [NeZero g] :
    (intAddMulOrder K f).toSubalgebra ≤ (intAddMulOrder K g).toSubalgebra ↔ g ∣ f := by
  refine ⟨fun h ↦ ?_, intAddMulOrder_le_intAddMulOrder_of_dvd K⟩
  have hdvd := index_dvd_index_of_le h
  rwa [index_intAddMulOrder, index_intAddMulOrder, Nat.pow_dvd_pow_iff (by omega)] at hdvd

/-- **The orders `ℤ + f 𝓞 K` are pairwise distinct** in degree at least two. -/
theorem intAddMulOrder_inj (hK : 1 < Module.finrank ℚ K) {f g : ℕ} [NeZero f] [NeZero g] :
    intAddMulOrder K f = intAddMulOrder K g ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hindex := congrArg index h
  rwa [index_intAddMulOrder, index_intAddMulOrder,
    Nat.pow_left_inj (by omega)] at hindex

section Generator

/-! ### Rings of integers of the form `ℤ + ℤ θ` -/

variable {f} {θ : 𝓞 K} (hθ : ∀ y : 𝓞 K, ∃ m n : ℤ, y = m + n * θ)
include hθ

/-- **`ℤ + f 𝓞 K = ℤ + ℤ · f θ`.** If every algebraic integer of `K` is `m + n θ` with
`m, n ∈ ℤ`, as in a quadratic field, then the elements of `ℤ + f 𝓞 K` are the `a + b f θ` with
`a, b ∈ ℤ`. -/
theorem mem_intAddMulOrder_iff_exists_of_forall_exists {x : K} :
    x ∈ (intAddMulOrder K f).toSubalgebra ↔ ∃ a b : ℤ, x = a + b * (f * (θ : K)) := by
  rw [mem_intAddMulOrder]
  constructor
  · rintro ⟨a, y, rfl⟩
    obtain ⟨m, n, rfl⟩ := hθ y
    exact ⟨a + f * m, n, by simp; ring⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b * θ, by simp; ring⟩

/-- **`ℤ + f 𝓞 K = ℤ + ℤ · f θ`** as `ℤ`-modules, when every algebraic integer of `K` is
`m + n θ` with `m, n ∈ ℤ`. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_forall_exists :
    Subalgebra.toSubmodule (intAddMulOrder K f).toSubalgebra =
      Submodule.span ℤ {1, (f : K) * θ} := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_intAddMulOrder_iff_exists_of_forall_exists hθ,
    Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- **`ℤ + f 𝓞 K = ℤ[f θ]`** when every algebraic integer of `K` is `m + n θ` with
`m, n ∈ ℤ`. -/
theorem intAddMulOrder_eq_adjoin_of_forall_exists :
    (intAddMulOrder K f).toSubalgebra = Algebra.adjoin ℤ {(f : K) * θ} := by
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ((mem_intAddMulOrder_iff_exists_of_forall_exists hθ).mpr ⟨0, 1, by simp⟩)))
  obtain ⟨a, b, rfl⟩ := (mem_intAddMulOrder_iff_exists_of_forall_exists hθ).mp hx
  exact add_mem (intCast_mem _ a)
    (mul_mem (intCast_mem _ b) (Algebra.self_mem_adjoin_singleton _ _))

end Generator

section Map

variable {L : Type*} [Field L] [NumberField L] {f}

/-- A ring homomorphism of number fields `K →+* L` maps `ℤ + f 𝓞 K` into `ℤ + f 𝓞 L`. -/
theorem map_mem_intAddMulOrder (e : K →+* L) {x : K}
    (hx : x ∈ (intAddMulOrder K f).toSubalgebra) : e x ∈ (intAddMulOrder L f).toSubalgebra := by
  obtain ⟨a, y, rfl⟩ := hx
  exact ⟨a, RingOfIntegers.mapRingHom e y, by simp⟩

/-- **Isomorphisms of number fields preserve the orders `ℤ + f 𝓞 K`**: an isomorphism
`e : K ≃+* L` carries `ℤ + f 𝓞 K` onto `ℤ + f 𝓞 L`. -/
theorem map_mem_intAddMulOrder_iff (e : K ≃+* L) {x : K} :
    e x ∈ (intAddMulOrder L f).toSubalgebra ↔ x ∈ (intAddMulOrder K f).toSubalgebra :=
  ⟨fun h ↦ by simpa using map_mem_intAddMulOrder (e.symm : L →+* K) h,
    map_mem_intAddMulOrder (e : K →+* L)⟩

/-- **The integer `f` is an isomorphism invariant of `ℤ + f 𝓞 K`.** In degree at least two, if an
isomorphism of number fields `e : K ≃+* L` carries `ℤ + f 𝓞 K` onto `ℤ + g 𝓞 L`, then `f = g`. -/
theorem eq_of_forall_map_mem_intAddMulOrder_iff (hK : 1 < Module.finrank ℚ K) (e : K ≃+* L)
    {f g : ℕ} [NeZero f] [NeZero g]
    (h : ∀ x, e x ∈ (intAddMulOrder L g).toSubalgebra ↔ x ∈ (intAddMulOrder K f).toSubalgebra) :
    f = g :=
  (intAddMulOrder_inj hK).mp
    (ext (Subalgebra.ext fun x ↦ (h x).symm.trans (map_mem_intAddMulOrder_iff e)))

end Map

variable {f} in
/-- An element `a + f y` of `ℤ + f 𝓞 K` is congruent to `a` modulo `f 𝓞 K`. -/
private theorem mk_eq_intCast {x : (intAddMulOrder K f).toRingOfIntegers} {a : ℤ} {y : 𝓞 K}
    (hxy : (x : 𝓞 K) = a + f * y) :
    Ideal.Quotient.mk ((Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K)) x = a := by
  exact (Ideal.Quotient.eq.mpr (by simp [hxy, Ideal.mem_span_singleton])).trans (map_intCast _ a)

variable (K)

/-- **The residue ring of `ℤ + f 𝓞 K` modulo `f 𝓞 K` is `ℤ / f`.** Every element of the order is
congruent to a rational integer modulo `f 𝓞 K`, and a rational integer lies in `f 𝓞 K` exactly when
`f` divides it. -/
def quotientIntAddMulOrderEquiv :
    (intAddMulOrder K f).toRingOfIntegers ⧸ (Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K) ≃+* ZMod f :=
  let O := (intAddMulOrder K f).toRingOfIntegers
  let J := (Ideal.span {(f : 𝓞 K)}).comap (O.val : O →+* 𝓞 K)
  let ψ := Int.castRingHom (O ⧸ J)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, y, hxy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp x.property
    exact ⟨a, by rw [eq_intCast, mk_eq_intCast hxy]⟩
  have hker : RingHom.ker ψ = Ideal.span {(f : ℤ)} := by
    ext a
    rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem]
    simp only [J, Ideal.mem_comap, map_intCast, Ideal.mem_span_singleton]
    norm_cast
  ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans (Ideal.quotEquivOfEq hker)).trans
    (Int.quotientSpanNatEquivZMod f)

variable {f} in
/-- The residue of `a + f y` in `ℤ / f` is the residue of `a`. -/
theorem quotientIntAddMulOrderEquiv_mk {x : (intAddMulOrder K f).toRingOfIntegers} {a : ℤ}
    {y : 𝓞 K} (hxy : (x : 𝓞 K) = a + f * y) :
    quotientIntAddMulOrderEquiv K f (Ideal.Quotient.mk _ x) = a := by
  rw [mk_eq_intCast hxy, map_intCast]

/-- **The residue ring of `ℤ + f 𝓞 K` modulo `f 𝓞 K` has `φ(f)` units.** -/
theorem card_units_quotientIntAddMulOrder :
    Nat.card ((intAddMulOrder K f).toRingOfIntegers ⧸ (Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K))ˣ = f.totient := by
  rw [Nat.card_congr (Units.mapEquiv (quotientIntAddMulOrderEquiv K f).toMulEquiv).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

end NumberFieldOrder

end TauCeti.GlobalNumberFields
