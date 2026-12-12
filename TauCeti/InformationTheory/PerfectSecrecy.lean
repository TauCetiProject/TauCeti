/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.LabelEntropy

/-!
# Shannon ciphers and perfect secrecy

A *Shannon cipher* over a key type `K`, a message type `M` and a ciphertext type `C` is a pair of
maps `enc : K → M → C` and `dec : K → C → M` with `dec k (enc k m) = m`. Encryption is
deterministic: all the randomness is in the key, which is drawn from a *key law* `κ`, a measure
on `K`. The cipher is *perfectly secure* for `κ` when, for every ciphertext `c`, the probability
that encrypting `m` gives `c` does not depend on the message `m`. This is Shannon's notion of
perfect secrecy, stated for an arbitrary key law rather than only for the uniform one.

## Main definitions

* `TauCeti.ShannonCipher K M C`: a cipher with keys `K`, messages `M` and ciphertexts `C`.
* `TauCeti.ShannonCipher.IsPerfectlySecure E κ`: perfect security of `E` for the key law `κ`.
* `TauCeti.ShannonCipher.oneTimePad G`: the one-time pad `m ↦ m + k` over an additive group.

## Main results

* `TauCeti.ShannonCipher.isPerfectlySecure_uniformOn_iff`: for the uniform key law on a finite
  key type, perfect security says that the number of keys encrypting `m` to `c` does not depend
  on `m`.
* `TauCeti.ShannonCipher.isPerfectlySecure_iff_forall_set`: for a countable key type, perfect
  security says that the probability that the ciphertext of `m` lies in any set `A` does not
  depend on `m`.
* `TauCeti.ShannonCipher.indepFun_enc_of_isPerfectlySecure`: if a cipher with countably many keys
  and countably many messages is perfectly secure for the law of a key independent of a measurable
  message, then the message is independent of the ciphertext.
* `TauCeti.ShannonCipher.isPerfectlySecure_of_indepFun`: conversely, if the key is independent of
  a message taking every value with positive probability and the message is independent of the
  ciphertext, then the cipher is perfectly secure for the law of the key;
  `TauCeti.ShannonCipher.isPerfectlySecure_iff_indepFun` combines the two directions.
* `TauCeti.ShannonCipher.isPerfectlySecure_oneTimePad_iff`: the one-time pad over a finite
  additive group is perfectly secure for a key law that is a probability measure exactly when the
  key law is uniform.
* `TauCeti.ShannonCipher.exists_injective_of_isPerfectlySecure`: Shannon's bound. For a cipher
  with countably many keys that is perfectly secure for a nonzero key law (for instance a
  probability measure), the messages inject into the keys of positive mass;
  `TauCeti.ShannonCipher.natCard_le_natCard_of_isPerfectlySecure` deduces
  `Nat.card M ≤ Nat.card K` when `K` is finite. For the zero measure every cipher is perfectly
  secure, so the nonzero assumption cannot be dropped.
* `TauCeti.ShannonCipher.labelEntropy_le_labelEntropy_of_indepFun`: Shannon's bound in entropy
  form. For finite key, message and ciphertext types, if the message is independent of the
  ciphertext, then the entropy of the message is at most that of the key;
  `TauCeti.ShannonCipher.labelEntropy_le_labelEntropy_of_isPerfectlySecure` derives the
  hypothesis from perfect security for the law of a key independent of the message.

## References

* C. E. Shannon, *Communication theory of secrecy systems*, Bell System Technical Journal 28
  (1949).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Chapter 2:
  Definition 2.1, Theorems 2.1, 2.2, 2.3, 2.4 and 2.5, Examples 2.1 and 2.7.
-/

open MeasureTheory ProbabilityTheory

public section

namespace TauCeti

/-- A Shannon cipher over keys `K`, messages `M` and ciphertexts `C`: an encryption map, a
decryption map, and correctness `dec k (enc k m) = m`. -/
@[ext]
structure ShannonCipher (K M C : Type*) where
  /-- Encryption of a message under a key. -/
  enc : K → M → C
  /-- Decryption of a ciphertext under a key. -/
  dec : K → C → M
  /-- Decryption undoes encryption. -/
  dec_enc : ∀ k m, dec k (enc k m) = m

namespace ShannonCipher

attribute [simp] dec_enc

variable {K M C : Type*}

section IsPerfectlySecure

variable [MeasurableSpace K]

/-- A cipher `E` is *perfectly secure* for the key law `κ` when, for all messages `m₀`, `m₁` and
every ciphertext `c`, the events `E.enc k m₀ = c` and `E.enc k m₁ = c` have the same
probability under `κ`. -/
def IsPerfectlySecure (E : ShannonCipher K M C) (κ : Measure K) : Prop :=
  ∀ m₀ m₁ c, κ {k | E.enc k m₀ = c} = κ {k | E.enc k m₁ = c}

/-- Unfolding lemma for `IsPerfectlySecure`. -/
theorem isPerfectlySecure_iff {E : ShannonCipher K M C} {κ : Measure K} :
    E.IsPerfectlySecure κ ↔ ∀ m₀ m₁ c, κ {k | E.enc k m₀ = c} = κ {k | E.enc k m₁ = c} :=
  Iff.rfl

/-- For a countable key type, perfect security is equivalent to its version for events: the
probability that the ciphertext of `m` lies in a set `A` does not depend on `m`. -/
theorem isPerfectlySecure_iff_forall_set [Countable K] [MeasurableSingletonClass K]
    {E : ShannonCipher K M C} {κ : Measure K} :
    E.IsPerfectlySecure κ ↔
      ∀ m₀ m₁ (A : Set C), κ {k | E.enc k m₀ ∈ A} = κ {k | E.enc k m₁ ∈ A} := by
  refine ⟨fun hE m₀ m₁ A => ?_, fun h m₀ m₁ c => by simpa using h m₀ m₁ {c}⟩
  -- Both events are disjoint unions of the fibres over the countably many ciphertexts in `A`
  -- that encrypt `m₀` or `m₁` under some key.
  let S : Set C := A ∩ (Set.range (E.enc · m₀) ∪ Set.range (E.enc · m₁))
  have hS : S.Countable := (Set.countable_range _ |>.union (Set.countable_range _)).mono
    Set.inter_subset_right
  have hunion : ∀ m ∈ ({m₀, m₁} : Set M),
      κ {k | E.enc k m ∈ A} = ∑' c : S, κ {k | E.enc k m = c} := by
    intro m hm
    calc κ {k | E.enc k m ∈ A} = κ ((E.enc · m) ⁻¹' S) := by
          congr 1
          ext k
          rcases hm with rfl | rfl <;> simp [S]
      _ = ∑' c : S, κ {k | E.enc k m = c} :=
          (tsum_measure_preimage_singleton hS fun _ _ => (Set.to_countable _).measurableSet).symm
  rw [hunion m₀ (by simp), hunion m₁ (by simp)]
  exact tsum_congr fun c => hE m₀ m₁ c

/-- For the uniform key law on a finite key type, perfect security says that, for every
ciphertext `c`, the number of keys encrypting `m` to `c` does not depend on `m`. -/
theorem isPerfectlySecure_uniformOn_iff [Finite K] [MeasurableSingletonClass K]
    {E : ShannonCipher K M C} :
    E.IsPerfectlySecure (uniformOn Set.univ) ↔
      ∀ m₀ m₁ c, {k | E.enc k m₀ = c}.ncard = {k | E.enc k m₁ = c}.ncard := by
  have := Fintype.ofFinite K
  rcases isEmpty_or_nonempty K with hK | hK
  · simp [isPerfectlySecure_iff, Set.eq_empty_of_isEmpty]
  have hcard : (Fintype.card K : ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hcard' : (Fintype.card K : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  simp only [isPerfectlySecure_iff, uniformOn_univ, div_eq_mul_inv,
    Measure.count_apply (Set.toFinite _).measurableSet, ← Set.Finite.cast_ncard_eq (Set.toFinite _),
    ENNReal.mul_left_inj hcard hcard', ENat.toENNReal_inj, Nat.cast_inj]

end IsPerfectlySecure

/-! ### Perfect security as independence of message and ciphertext

A key `Kv` with law `κ` and a message `Mv` are random variables on a measure space `(Ω, μ)`, and
the ciphertext is `fun ω => E.enc (Kv ω) (Mv ω)`. Suppose that the key is independent of the
message, that there are countably many keys and that `μ` is a finite measure. If the message is
measurable and takes every value with positive probability, then perfect security of `E` for `κ`
is the independence of the message and the ciphertext.
-/

section Independence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace K] [MeasurableSpace M]

/-- If a key `Kv` with law `κ` is independent of a message `Mv`, the probability that the message
is `m` and the ciphertext lies in `A` is the probability of `m` times the probability under `κ`
that a key encrypts `m` into `A`. -/
theorem measure_preimage_singleton_inter_enc_preimage [Countable K] [MeasurableSingletonClass K]
    [MeasurableSingletonClass M] {E : ShannonCipher K M C} {κ : Measure K} {Kv : Ω → K}
    {Mv : Ω → M} (hK : HasLaw Kv κ μ) (hKM : IndepFun Kv Mv μ) (m : M) (A : Set C) :
    μ (Mv ⁻¹' {m} ∩ (fun ω => E.enc (Kv ω) (Mv ω)) ⁻¹' A) =
      μ (Mv ⁻¹' {m}) * κ {k | E.enc k m ∈ A} := by
  have hD : MeasurableSet {k | E.enc k m ∈ A} := (Set.to_countable _).measurableSet
  have hset : Mv ⁻¹' {m} ∩ (fun ω => E.enc (Kv ω) (Mv ω)) ⁻¹' A =
      Kv ⁻¹' {k | E.enc k m ∈ A} ∩ Mv ⁻¹' {m} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    grind
  rw [hset, hKM.measure_inter_preimage_eq_mul _ _ hD (measurableSet_singleton m), mul_comm]
  exact congrArg (μ (Mv ⁻¹' {m}) * ·) (hK.measure_eq hD)

/-- If a cipher with countably many keys and countably many messages is perfectly secure for the
law `κ` of a key `Kv` independent of a measurable message `Mv`, then the message is independent
of the ciphertext. -/
theorem indepFun_enc_of_isPerfectlySecure [Countable K] [MeasurableSingletonClass K] [Countable M]
    [MeasurableSingletonClass M] [MeasurableSpace C] {E : ShannonCipher K M C} {κ : Measure K}
    (hE : E.IsPerfectlySecure κ) {Kv : Ω → K} {Mv : Ω → M} (hK : HasLaw Kv κ μ)
    (hM : Measurable Mv) (hKM : IndepFun Kv Mv μ) :
    IndepFun Mv (fun ω => E.enc (Kv ω) (Mv ω)) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B A _ _
  rcases isEmpty_or_nonempty M with hM' | ⟨⟨m₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty B]
  set Cv := fun ω => E.enc (Kv ω) (Mv ω)
  -- By perfect security, the probability that a key encrypts `m` into `A` does not depend on `m`.
  set p := κ {k | E.enc k m₀ ∈ A}
  have hp : ∀ m, κ {k | E.enc k m ∈ A} = p := fun m => isPerfectlySecure_iff_forall_set.1 hE m m₀ A
  -- Summing over the messages in a set `s` of messages.
  have hsum : ∀ s : Set M, μ (Mv ⁻¹' s ∩ Cv ⁻¹' A) = μ (Mv ⁻¹' s) * p := by
    intro s
    have hfib : ∀ y ∈ s, MeasurableSet (Mv ⁻¹' {y}) := fun y _ => hM (measurableSet_singleton y)
    calc μ (Mv ⁻¹' s ∩ Cv ⁻¹' A) = μ.restrict (Cv ⁻¹' A) (Mv ⁻¹' s) :=
          (Measure.restrict_apply (hM s.to_countable.measurableSet)).symm
      _ = ∑' m : s, μ.restrict (Cv ⁻¹' A) (Mv ⁻¹' {(m : M)}) :=
          (tsum_measure_preimage_singleton s.to_countable hfib).symm
      _ = ∑' m : s, μ (Mv ⁻¹' {(m : M)}) * p := tsum_congr fun m => by
          rw [Measure.restrict_apply (hM (measurableSet_singleton _)),
            measure_preimage_singleton_inter_enc_preimage hK hKM, hp]
      _ = μ (Mv ⁻¹' s) * p := by
          rw [ENNReal.tsum_mul_right, tsum_measure_preimage_singleton s.to_countable hfib]
  -- Independence of key and message, tested against all messages, gives `μ univ * p = p`.
  have hp1 : μ Set.univ * p = p := by
    have hD : MeasurableSet {k | E.enc k m₀ ∈ A} := (Set.to_countable _).measurableSet
    have h := hKM.measure_inter_preimage_eq_mul _ _ hD MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ] at h
    have hKp : μ (Kv ⁻¹' {k | E.enc k m₀ ∈ A}) = p := hK.measure_eq hD
    rw [hKp, mul_comm] at h
    exact h.symm
  have hC : μ (Cv ⁻¹' A) = p := by
    have h := hsum Set.univ
    rw [Set.preimage_univ, Set.univ_inter] at h
    rw [h, hp1]
  rw [hsum, hC]

/-- If a key `Kv` with law `κ` is independent of a message `Mv` that takes every value with
positive probability, and the message is independent of the ciphertext, then the cipher is
perfectly secure for `κ`. -/
theorem isPerfectlySecure_of_indepFun [IsFiniteMeasure μ] [Countable K]
    [MeasurableSingletonClass K] [MeasurableSingletonClass M] [MeasurableSpace C]
    [MeasurableSingletonClass C] {E : ShannonCipher K M C} {κ : Measure K} {Kv : Ω → K}
    {Mv : Ω → M} (hK : HasLaw Kv κ μ) (hKM : IndepFun Kv Mv μ) (hpos : ∀ m, μ (Mv ⁻¹' {m}) ≠ 0)
    (h : IndepFun Mv (fun ω => E.enc (Kv ω) (Mv ω)) μ) : E.IsPerfectlySecure κ := by
  -- The probability under `κ` that a key encrypts `m` to `c` is that of the ciphertext `c`.
  have key : ∀ m c, κ {k | E.enc k m = c} = μ ((fun ω => E.enc (Kv ω) (Mv ω)) ⁻¹' {c}) := by
    intro m c
    have h1 := measure_preimage_singleton_inter_enc_preimage (E := E) hK hKM m {c}
    rw [h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton m)
      (measurableSet_singleton c)] at h1
    simpa using ((ENNReal.mul_right_inj (hpos m) (measure_ne_top _ _)).1 h1).symm
  exact fun m₀ m₁ c => (key m₀ c).trans (key m₁ c).symm

/-- On a finite measure space, for a cipher with countably many keys and the law `κ` of a key
`Kv` independent of a measurable message `Mv` taking every value with positive probability,
perfect security for `κ` is the independence of the message and the ciphertext. -/
theorem isPerfectlySecure_iff_indepFun [IsFiniteMeasure μ] [Countable K]
    [MeasurableSingletonClass K] [MeasurableSingletonClass M] [MeasurableSpace C]
    [MeasurableSingletonClass C] {E : ShannonCipher K M C} {κ : Measure K} {Kv : Ω → K}
    {Mv : Ω → M} (hK : HasLaw Kv κ μ) (hM : Measurable Mv) (hKM : IndepFun Kv Mv μ)
    (hpos : ∀ m, μ (Mv ⁻¹' {m}) ≠ 0) :
    E.IsPerfectlySecure κ ↔ IndepFun Mv (fun ω => E.enc (Kv ω) (Mv ω)) μ := by
  -- In a finite measure space, a message taking every value with positive probability has
  -- countably many values.
  have : Countable M := by
    have hc : {m | 0 < μ (Mv ⁻¹' {m})}.Countable := by
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        Measure.countable_meas_level_set_pos (μ := μ) hM
    have huniv : {m | 0 < μ (Mv ⁻¹' {m})} = Set.univ :=
      Set.eq_univ_of_forall fun m => pos_iff_ne_zero.2 (hpos m)
    rwa [huniv, Set.countable_univ_iff] at hc
  exact ⟨fun hE => indepFun_enc_of_isPerfectlySecure hE hK hM hKM,
    isPerfectlySecure_of_indepFun hK hKM hpos⟩

end Independence

/-! ### The one-time pad -/

/-- The one-time pad over an additive group `G`: keys, messages and ciphertexts are elements of
`G`, a message is encrypted as `m + k` and a ciphertext decrypted as `c - k`. Bit strings of
length `n` with exclusive or are the case `G = Fin n → ZMod 2`. -/
def oneTimePad (G : Type*) [AddGroup G] : ShannonCipher G G G where
  enc k m := m + k
  dec k c := c - k
  dec_enc k m := add_sub_cancel_right m k

@[simp]
theorem oneTimePad_enc {G : Type*} [AddGroup G] (k m : G) : (oneTimePad G).enc k m = m + k :=
  (rfl)

@[simp]
theorem oneTimePad_dec {G : Type*} [AddGroup G] (k c : G) : (oneTimePad G).dec k c = c - k :=
  (rfl)

/-- The one-time pad over any additive group is perfectly secure for a key law `κ` exactly when
`κ` gives every key the same mass. -/
theorem isPerfectlySecure_oneTimePad_iff_measure_singleton_eq {G : Type*} [AddGroup G]
    [MeasurableSpace G] {κ : Measure G} :
    (oneTimePad G).IsPerfectlySecure κ ↔ ∀ x y, κ {x} = κ {y} := by
  have hfib : ∀ m c : G, {k | (oneTimePad G).enc k m = c} = {-m + c} := fun m c => by
    ext k
    simp [eq_neg_add_iff_add_eq]
  simp only [isPerfectlySecure_iff, hfib]
  refine ⟨fun h x y => by simpa using h (-x) (-y) 0, fun h m₀ m₁ c => h _ _⟩

/-- The one-time pad over a finite additive group is perfectly secure for a key law `κ` that is a
probability measure exactly when `κ` is the uniform law. -/
theorem isPerfectlySecure_oneTimePad_iff {G : Type*} [AddGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {κ : Measure G} [IsProbabilityMeasure κ] :
    (oneTimePad G).IsPerfectlySecure κ ↔ κ = uniformOn Set.univ := by
  have := Fintype.ofFinite G
  rw [isPerfectlySecure_oneTimePad_iff_measure_singleton_eq]
  refine ⟨fun h => Measure.ext_of_singleton fun x => ?_, fun h x y => ?_⟩
  · -- All masses equal that of `0`, and they add up to `1`.
    have hsum : (Fintype.card G : ENNReal) * κ {0} = 1 := by
      rw [← measure_univ (μ := κ), ← Finset.coe_univ, ← sum_measure_singleton]
      simp [h _ 0]
    rw [h x 0, uniformOn_univ, Measure.count_singleton, ENNReal.eq_div_iff (by simp) (by simp),
      hsum]
  · simp [h, uniformOn_univ]

/-- The one-time pad over a finite additive group is perfectly secure for the uniform key law. -/
theorem isPerfectlySecure_oneTimePad_uniformOn {G : Type*} [AddGroup G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] :
    (oneTimePad G).IsPerfectlySecure (uniformOn Set.univ) :=
  isPerfectlySecure_oneTimePad_iff.2 rfl

/-! ### Shannon's bound -/

section ShannonBound

variable [MeasurableSpace K]

/-- **Shannon's bound.** If a cipher with countably many keys is perfectly secure for a nonzero
key law `κ` (for instance a probability measure), then the messages inject into the keys of
positive mass. -/
theorem exists_injective_of_isPerfectlySecure [Countable K] {E : ShannonCipher K M C}
    {κ : Measure K} [NeZero κ] (hE : E.IsPerfectlySecure κ) :
    ∃ f : M → K, Function.Injective f ∧ ∀ m, κ {f m} ≠ 0 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · exact ⟨isEmptyElim, fun m => isEmptyElim m, isEmptyElim⟩
  -- Countable subadditivity: a set of positive mass contains a key of positive mass.
  have key : ∀ s : Set K, κ s ≠ 0 → ∃ k ∈ s, κ {k} ≠ 0 := fun s hs => by
    by_contra! h
    exact hs ((measure_null_iff_singleton s.to_countable).2 h)
  obtain ⟨k₀, -, hk₀⟩ := key Set.univ (Measure.measure_univ_ne_zero.2 (NeZero.ne κ))
  -- Every message encrypts to `c` under some key of positive mass.
  set c := E.enc k₀ m₀
  have hpos : ∀ m, κ {k | E.enc k m = c} ≠ 0 := fun m => by
    rw [hE m m₀]
    exact fun h0 => hk₀ (measure_mono_null (by simp [c]) h0)
  choose f hf hfpos using fun m => key _ (hpos m)
  refine ⟨f, fun m m' hmm' => ?_, hfpos⟩
  have hf : ∀ m, E.dec (f m) c = m := fun m => by rw [← (hf m : E.enc (f m) m = c), dec_enc]
  rw [← hf m, ← hf m', hmm']

/-- **Shannon's bound**, counting form: for a cipher with countably many keys that is perfectly
secure for a nonzero key law `κ`, there are at most as many messages as keys of positive mass. -/
theorem enatCard_le_enatCard_of_isPerfectlySecure [Countable K] {E : ShannonCipher K M C}
    {κ : Measure K} [NeZero κ] (hE : E.IsPerfectlySecure κ) :
    ENat.card M ≤ ENat.card {k : K // κ {k} ≠ 0} := by
  obtain ⟨f, hf, hfpos⟩ := exists_injective_of_isPerfectlySecure hE
  exact ENat.card_le_card_of_injective (f := fun m => ⟨f m, hfpos m⟩)
    fun m m' h => hf (congrArg Subtype.val h)

/-- **Shannon's bound** for a finite key type: a cipher that is perfectly secure for a nonzero
key law `κ` has at most as many messages as keys. -/
theorem natCard_le_natCard_of_isPerfectlySecure [Finite K] {E : ShannonCipher K M C}
    {κ : Measure K} [NeZero κ] (hE : E.IsPerfectlySecure κ) :
    Nat.card M ≤ Nat.card K := by
  obtain ⟨f, hf, -⟩ := exists_injective_of_isPerfectlySecure hE
  exact Nat.card_le_card_of_injective f hf

/-- **Shannon's bound**, entropy form. Let `E` be a cipher with finitely many keys, messages and
ciphertexts, and `Kv`, `Mv` measurable key and message labels. If the message is independent of
the ciphertext `E.enc Kv Mv`, then `H(Mv) ≤ H(Kv)`. No independence of key and message is
assumed; for a key independent of the message, `indepFun_enc_of_isPerfectlySecure` supplies the
hypothesis from perfect security. -/
theorem labelEntropy_le_labelEntropy_of_indepFun [Fintype K] [MeasurableSingletonClass K]
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] (E : ShannonCipher K M C) {Kv : Ω → K} {Mv : Ω → M}
    (hKv : Measurable Kv) (hMv : Measurable Mv)
    (h : IndepFun Mv (fun ω => E.enc (Kv ω) (Mv ω)) μ) :
    labelEntropy μ Mv ≤ labelEntropy μ Kv := by
  have := Fintype.ofFinite C
  set Cv := fun ω => E.enc (Kv ω) (Mv ω)
  have hCv : Measurable Cv :=
    (measurable_of_countable fun p : K × M => E.enc p.1 p.2).comp (hKv.prodMk hMv)
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ)
  · simp
  -- `H(Mv) + H(Cv) = H((Mv, Cv))`, by independence.
  have hMC := labelEntropy_pair_of_indepFun hMv hCv h
  -- `H((Mv, Cv)) ≤ H((Kv, (Mv, Cv))) = H((Kv, Cv))`, since `Mv = E.dec Kv Cv`.
  have hle := labelEntropy_le_labelEntropy_pair (μ := μ)
    (fun k => hKv (measurableSet_singleton k)) fun ω => (Mv ω, Cv ω)
  have heq : labelEntropy μ (fun ω => (Kv ω, (Mv ω, Cv ω))) =
      labelEntropy μ (fun ω => (Kv ω, Cv ω)) := by
    have := labelEntropy_comp_of_injective (μ := μ) (fun ω => (Kv ω, Cv ω))
      (e := fun p : K × C => (p.1, (E.dec p.1 p.2, p.2)))
      fun p q hpq => by
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext hpq.1 hpq.2.2
    simpa [Function.comp_def, Cv] using this
  -- `H((Kv, Cv)) ≤ H(Kv) + H(Cv)`, by subadditivity.
  have hKC := labelEntropy_pair_le_add (μ := μ) hKv hCv
  linarith

/-- **Shannon's bound**, entropy form for a perfectly secure cipher. Let `E` be a cipher with
finitely many keys, messages and ciphertexts, and `Kv`, `Mv` independent measurable key and
message labels. If `E` is perfectly secure for the law of `Kv`, then `H(Mv) ≤ H(Kv)`. -/
theorem labelEntropy_le_labelEntropy_of_isPerfectlySecure [Fintype K] [MeasurableSingletonClass K]
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {E : ShannonCipher K M C} {Kv : Ω → K} {Mv : Ω → M}
    (hE : E.IsPerfectlySecure (μ.map Kv)) (hKv : Measurable Kv) (hMv : Measurable Mv)
    (hKM : IndepFun Kv Mv μ) :
    labelEntropy μ Mv ≤ labelEntropy μ Kv :=
  E.labelEntropy_le_labelEntropy_of_indepFun hKv hMv
    (indepFun_enc_of_isPerfectlySecure hE (hasLaw_map hKv.aemeasurable) hMv hKM)

end ShannonBound

end ShannonCipher

end TauCeti
