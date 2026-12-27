/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.OuterMeasure.Basic

/-!
# Distribution schemes and perfectly private secret sharing

A *distribution scheme* for a type `P` of parties and a type `S` of secrets draws a random string
`r` from a probability law on a finite type, and hands each party `i` a share `share s r i` in a
finite type `Share i`, computed from the secret `s` and the random string. The scheme is *correct*
on a finite set `B` of parties when some map recovers the secret from the shares of `B` with
probability one, whatever the secret; it is *perfectly private* on a finite set `T` when every
vector of shares of `T` has the same probability for every two secrets. It *realizes* a family
`𝒜` of finite sets of parties when it is correct on every member of `𝒜` and perfectly private on
every finite set outside `𝒜`. No probability law on the secrets is assumed.

Which families can be realized, and by which schemes, is the subject of perfectly private secret
sharing; the first constraint is proved here: with at least two secrets, a realized family is
closed under supersets and does not contain `∅`.

## Main definitions

* `TauCeti.DistributionScheme P S`: a distribution scheme for parties `P` and secrets `S`.
* `TauCeti.DistributionScheme.sharesOn D B s r`: the shares held by the parties of `B`.
* `TauCeti.DistributionScheme.IsCorrectOn D B`: the shares of `B` determine the secret almost
  surely.
* `TauCeti.DistributionScheme.IsPrivateOn D T`: the law of the shares of `T` does not depend on
  the secret.
* `TauCeti.DistributionScheme.Realizes D 𝒜`: correctness on `𝒜` and privacy off `𝒜`.
* `TauCeti.DistributionScheme.mapSecret D e`: the scheme `D` with its secrets relabelled along a
  bijection `e`.
* `TauCeti.DistributionScheme.single i`: the scheme giving the secret to party `i` and `0` to
  every other party.

## Main results

* `TauCeti.DistributionScheme.isCorrectOn_iff_forall_sharesOn_eq`: correctness on `B` says that
  the shares of `B` at random strings of positive probability determine the secret.
* `TauCeti.DistributionScheme.isPrivateOn_iff_forall_set`: privacy on `T` says that the
  probability that the shares of `T` lie in any set does not depend on the secret.
* `TauCeti.DistributionScheme.IsCorrectOn.mono`, `TauCeti.DistributionScheme.IsPrivateOn.mono`:
  correctness passes to larger sets, privacy to smaller ones.
* `TauCeti.DistributionScheme.isPrivateOn_of_measurePreserving`: a scheme is private on `T` when
  law-preserving bijections of the random strings carry the shares of `T` for any secret to
  those for any other.
* `TauCeti.DistributionScheme.subsingleton_of_isCorrectOn_of_isPrivateOn`: a set on which a
  scheme is both correct and private exists only when there is at most one secret.
* `TauCeti.DistributionScheme.Realizes.isUpperSet`,
  `TauCeti.DistributionScheme.Realizes.empty_notMem`: with at least two secrets, a realized
  family is closed under supersets and does not contain `∅`.
* `TauCeti.DistributionScheme.card_le_card_share_of_isCorrectOn_of_isPrivateOn`,
  `TauCeti.DistributionScheme.Realizes.card_le_card_share`: the share-size bound. If a scheme is
  correct on `insert j T` and private on `T`, in particular if a realized family contains `B` but
  not `B.erase j`, party `j` has at least as many possible shares as there are secrets.
* `TauCeti.DistributionScheme.realizes_mapSecret_iff`: relabelling the secrets along a bijection
  does not change the realized families.
* `TauCeti.DistributionScheme.realizes_single`: the scheme `single i` realizes the family of sets
  containing `i`.
* `TauCeti.DistributionScheme.isPrivateOn_iff_indepFun`: for a secret drawn from a law giving
  every secret positive probability, independently of the random string, privacy on `T` is the
  independence of the secret and the shares of `T`.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011), LNCS 6639;
  numbering of the author's copy: Definitions 1 and 2 (a distribution scheme, correctness,
  perfect privacy), Claim 1 (privacy as independence) and Lemma 2 (the share-size bound).
-/

open MeasureTheory ProbabilityTheory

public section

namespace TauCeti

/-- A distribution scheme for parties `P` and secrets `S`: a finite type `Rand` of random strings
with a probability law `law`, a finite share type `Share i` for each party `i`, and the map
`share` sending a secret and a random string to the shares of all parties. -/
structure DistributionScheme (P : Type*) (S : Type*) where
  /-- The random strings. -/
  Rand : Type*
  [instFiniteRand : Finite Rand]
  [instMeasurableSpaceRand : MeasurableSpace Rand]
  [instMeasurableSingletonClassRand : MeasurableSingletonClass Rand]
  /-- The law of the random string. -/
  law : Measure Rand
  [instIsProbabilityMeasureLaw : IsProbabilityMeasure law]
  /-- The share type of each party. -/
  Share : P → Type*
  [instFiniteShare : ∀ i, Finite (Share i)]
  /-- The shares of all parties for a secret and a random string. -/
  share : S → Rand → (i : P) → Share i

attribute [instance] DistributionScheme.instFiniteRand
  DistributionScheme.instMeasurableSpaceRand DistributionScheme.instMeasurableSingletonClassRand
  DistributionScheme.instIsProbabilityMeasureLaw DistributionScheme.instFiniteShare

namespace DistributionScheme

variable {P S S' : Type*} {D : DistributionScheme P S} {B C T : Finset P}

/-- The shares held by the parties of a finite set `B`, for the secret `s` and the random
string `r`. -/
def sharesOn (D : DistributionScheme P S) (B : Finset P) (s : S) (r : D.Rand) :
    (i : B) → D.Share i :=
  fun i => D.share s r i

@[simp]
theorem sharesOn_apply (B : Finset P) (s : S) (r : D.Rand) (i : B) :
    D.sharesOn B s r i = D.share s r i :=
  (rfl)

/-- The scheme is *correct* on `B` when some map recovers the secret from the shares of `B` with
probability one, for every secret. -/
def IsCorrectOn (D : DistributionScheme P S) (B : Finset P) : Prop :=
  ∃ recon : ((i : B) → D.Share i) → S, ∀ s, ∀ᵐ r ∂D.law, recon (D.sharesOn B s r) = s

/-- The scheme is *perfectly private* on `T` when every vector of shares of `T` has the same
probability for every two secrets. -/
def IsPrivateOn (D : DistributionScheme P S) (T : Finset P) : Prop :=
  ∀ s₁ s₂ (v : (i : T) → D.Share i),
    D.law {r | D.sharesOn T s₁ r = v} = D.law {r | D.sharesOn T s₂ r = v}

/-- The scheme *realizes* the family `𝒜` of finite sets of parties when it is correct on every
member of `𝒜` and perfectly private on every finite set of parties outside `𝒜`. -/
def Realizes (D : DistributionScheme P S) (𝒜 : Set (Finset P)) : Prop :=
  (∀ B ∈ 𝒜, D.IsCorrectOn B) ∧ ∀ T ∉ 𝒜, D.IsPrivateOn T

/-- Unfolding lemma for `IsCorrectOn`. -/
theorem isCorrectOn_iff :
    D.IsCorrectOn B ↔
      ∃ recon : ((i : B) → D.Share i) → S, ∀ s, ∀ᵐ r ∂D.law, recon (D.sharesOn B s r) = s :=
  Iff.rfl

/-- Unfolding lemma for `IsPrivateOn`. -/
theorem isPrivateOn_iff :
    D.IsPrivateOn T ↔ ∀ s₁ s₂ (v : (i : T) → D.Share i),
      D.law {r | D.sharesOn T s₁ r = v} = D.law {r | D.sharesOn T s₂ r = v} :=
  Iff.rfl

/-- Unfolding lemma for `Realizes`. -/
theorem realizes_iff {𝒜 : Set (Finset P)} :
    D.Realizes 𝒜 ↔ (∀ B ∈ 𝒜, D.IsCorrectOn B) ∧ ∀ T ∉ 𝒜, D.IsPrivateOn T :=
  Iff.rfl

/-! ### Random strings of positive probability -/

/-- Some random string has positive probability. -/
theorem exists_law_singleton_ne_zero (D : DistributionScheme P S) : ∃ r, D.law {r} ≠ 0 := by
  obtain ⟨r, -, hr⟩ := exists_mem_measure_singleton_ne_zero Set.countable_univ (μ := D.law)
    (by simp)
  exact ⟨r, hr⟩

/-! ### Correctness -/

/-- On a set where the scheme is correct, equal shares at two random strings of positive
probability come from equal secrets. -/
theorem IsCorrectOn.eq_of_sharesOn_eq (hB : D.IsCorrectOn B) {s₁ s₂ : S} {r₁ r₂ : D.Rand}
    (hr₁ : D.law {r₁} ≠ 0) (hr₂ : D.law {r₂} ≠ 0) (h : D.sharesOn B s₁ r₁ = D.sharesOn B s₂ r₂) :
    s₁ = s₂ := by
  obtain ⟨recon, hrecon⟩ := hB
  rw [← ae_iff_of_countable.1 (hrecon s₁) r₁ hr₁, ← ae_iff_of_countable.1 (hrecon s₂) r₂ hr₂, h]

/-- Correctness on `B` says that the shares of `B` at random strings of positive probability
determine the secret. -/
theorem isCorrectOn_iff_forall_sharesOn_eq [Nonempty S] :
    D.IsCorrectOn B ↔ ∀ s₁ s₂ (r₁ r₂ : D.Rand), D.law {r₁} ≠ 0 → D.law {r₂} ≠ 0 →
      D.sharesOn B s₁ r₁ = D.sharesOn B s₂ r₂ → s₁ = s₂ := by
  refine ⟨fun hB _ _ _ _ => hB.eq_of_sharesOn_eq, fun h => ?_⟩
  classical
  -- Recover the secret from any share vector arising from a random string of positive mass.
  refine ⟨fun v => if hv : ∃ s r, D.law {r} ≠ 0 ∧ D.sharesOn B s r = v then hv.choose
    else Classical.arbitrary S, fun s => ae_iff_of_countable.2 fun r hr => ?_⟩
  dsimp only
  split_ifs with hv
  · obtain ⟨r', hr', hrr'⟩ := hv.choose_spec
    exact h _ _ _ _ hr' hr hrr'
  · exact absurd ⟨s, r, hr, rfl⟩ hv

/-- Correctness passes to larger sets of parties. -/
theorem IsCorrectOn.mono (hB : D.IsCorrectOn B) (hBC : B ⊆ C) : D.IsCorrectOn C := by
  obtain ⟨recon, hrecon⟩ := hB
  refine ⟨fun v => recon fun i => v ⟨i, hBC i.property⟩, fun s => ?_⟩
  filter_upwards [hrecon s] with r hr
  rwa [show (fun i : B => D.sharesOn C s r ⟨i, hBC i.property⟩) = D.sharesOn B s r from
    funext fun _ => by simp]

/-! ### Privacy -/

/-- Privacy on `T` says that the probability that the shares of `T` lie in a set `A` does not
depend on the secret. -/
theorem isPrivateOn_iff_forall_set :
    D.IsPrivateOn T ↔ ∀ s₁ s₂ (A : Set ((i : T) → D.Share i)),
      D.law {r | D.sharesOn T s₁ r ∈ A} = D.law {r | D.sharesOn T s₂ r ∈ A} := by
  refine ⟨fun hT s₁ s₂ A => ?_, fun h s₁ s₂ v => by simpa using h s₁ s₂ {v}⟩
  -- Both events are disjoint unions of the events `D.sharesOn T s r = v` over `v ∈ A`.
  have hsum : ∀ s, D.law {r | D.sharesOn T s r ∈ A} =
      ∑' v : A, D.law {r | D.sharesOn T s r = v} := fun s =>
    (tsum_measure_preimage_singleton A.to_countable fun _ _ => (Set.toFinite _).measurableSet).symm
  rw [hsum, hsum]
  exact tsum_congr fun v => hT s₁ s₂ v

/-- Privacy passes to smaller sets of parties. -/
theorem IsPrivateOn.mono (hT : D.IsPrivateOn T) (hCT : C ⊆ T) : D.IsPrivateOn C := by
  intro s₁ s₂ w
  have hset : ∀ s, {r | D.sharesOn C s r = w} =
      {r | D.sharesOn T s r ∈ {v | (fun i : C => v ⟨i, hCT i.property⟩) = w}} := fun s => by
    ext r
    simp [funext_iff]
  rw [hset, hset]
  exact isPrivateOn_iff_forall_set.1 hT s₁ s₂ _

/-- Every scheme is private on the empty set of parties, whose share vector is constant. -/
theorem isPrivateOn_empty : D.IsPrivateOn ∅ := by
  intro s₁ s₂ v
  have h : ∀ s r, D.sharesOn ∅ s r = v := fun _ _ =>
    funext fun i => absurd i.property (Finset.notMem_empty _)
  simp [h]

/-- A scheme is perfectly private on `T` when, for every two secrets `s₁` and `s₂`, some bijection
of the random strings preserving their law carries the shares of `T` for `s₁` to those for
`s₂`. -/
theorem isPrivateOn_of_measurePreserving
    (h : ∀ s₁ s₂, ∃ e : D.Rand ≃ D.Rand, MeasurePreserving e D.law D.law ∧
      ∀ r, D.sharesOn T s₂ (e r) = D.sharesOn T s₁ r) :
    D.IsPrivateOn T := by
  intro s₁ s₂ v
  obtain ⟨e, he, hshares⟩ := h s₁ s₂
  have hset : {r | D.sharesOn T s₁ r = v} = e ⁻¹' {r | D.sharesOn T s₂ r = v} := by
    ext r
    simp [hshares]
  rw [hset, he.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]

/-- On a set where the scheme is private, the shares of a secret at a random string of positive
probability are also the shares of any other secret at some random string of positive
probability. -/
theorem IsPrivateOn.exists_sharesOn_eq (hT : D.IsPrivateOn T) {s₁ : S} {r₁ : D.Rand}
    (hr₁ : D.law {r₁} ≠ 0) (s₂ : S) :
    ∃ r₂, D.law {r₂} ≠ 0 ∧ D.sharesOn T s₂ r₂ = D.sharesOn T s₁ r₁ := by
  have hpos : D.law {r | D.sharesOn T s₂ r = D.sharesOn T s₁ r₁} ≠ 0 := by
    rw [← hT s₁ s₂]
    exact fun h0 => hr₁ (measure_mono_null (by simp) h0)
  obtain ⟨r₂, hr₂eq, hr₂⟩ := exists_mem_measure_singleton_ne_zero (Set.toFinite _).countable hpos
  exact ⟨r₂, hr₂, hr₂eq⟩

/-! ### Correct and private sets -/

/-- A set of parties on which a scheme is both correct and perfectly private exists only when
there is at most one secret. -/
theorem subsingleton_of_isCorrectOn_of_isPrivateOn (hc : D.IsCorrectOn B) (hp : D.IsPrivateOn B) :
    Subsingleton S := by
  -- A share vector of positive probability under `s₁` has positive probability under `s₂`, and
  -- the reconstruction sends it to both.
  refine ⟨fun s₁ s₂ => ?_⟩
  obtain ⟨r₁, hr₁⟩ := D.exists_law_singleton_ne_zero
  obtain ⟨r₂, hr₂, h⟩ := hp.exists_sharesOn_eq hr₁ s₂
  exact hc.eq_of_sharesOn_eq hr₁ hr₂ h.symm

/-- With at least two secrets, a family realized by a distribution scheme is closed under
supersets. -/
theorem Realizes.isUpperSet [Nontrivial S] {𝒜 : Set (Finset P)} (hD : D.Realizes 𝒜) :
    IsUpperSet 𝒜 := fun B C hBC hB => by
  by_contra hC
  exact not_subsingleton S
    (subsingleton_of_isCorrectOn_of_isPrivateOn ((hD.1 B hB).mono hBC) (hD.2 C hC))

/-- With at least two secrets, a family realized by a distribution scheme does not contain the
empty set. -/
theorem Realizes.empty_notMem [Nontrivial S] {𝒜 : Set (Finset P)} (hD : D.Realizes 𝒜) :
    ∅ ∉ 𝒜 := fun h =>
  not_subsingleton S (subsingleton_of_isCorrectOn_of_isPrivateOn (hD.1 ∅ h) isPrivateOn_empty)

/-! ### The share-size bound -/

/-- If a scheme is correct on `insert j T` and perfectly private on `T`, the share type of party
`j` has at least as many elements as the set of secrets. -/
theorem card_le_card_share_of_isCorrectOn_of_isPrivateOn [DecidableEq P] {j : P}
    (hc : D.IsCorrectOn (insert j T)) (hp : D.IsPrivateOn T) :
    Nat.card S ≤ Nat.card (D.Share j) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · simp
  obtain ⟨r₀, hr₀⟩ := D.exists_law_singleton_ne_zero
  -- For each secret `s`, a random string `r s` of positive probability at which the shares of
  -- `T` are those of `s₀` at `r₀`.
  choose r hr hrT using hp.exists_sharesOn_eq (s₁ := s₀) hr₀
  -- Equal shares of `j` then give equal shares of `insert j T`, so equal secrets.
  refine Nat.card_le_card_of_injective (fun s => D.share s (r s) j) fun s₁ s₂ h =>
    hc.eq_of_sharesOn_eq (hr s₁) (hr s₂) (funext fun ⟨i, hi⟩ => ?_)
  rcases Finset.mem_insert.1 hi with rfl | hiT
  · simpa using h
  · simpa using congrFun ((hrT s₁).trans (hrT s₂).symm) ⟨i, hiT⟩

/-- **The share-size bound.** If a scheme realizes `𝒜`, `B ∈ 𝒜` and `B.erase j ∉ 𝒜`, then the
share type of party `j` has at least as many elements as the set of secrets. -/
theorem Realizes.card_le_card_share [DecidableEq P] {𝒜 : Set (Finset P)} (hD : D.Realizes 𝒜)
    {j : P} (hB : B ∈ 𝒜) (hB' : B.erase j ∉ 𝒜) : Nat.card S ≤ Nat.card (D.Share j) :=
  card_le_card_share_of_isCorrectOn_of_isPrivateOn
    ((hD.1 B hB).mono (Finset.insert_erase_subset j B)) (hD.2 _ hB')

/-! ### Relabelling the secrets -/

/-- The scheme `D` with its secrets relabelled along a bijection `e : S ≃ S'`: the secret `s'`
is shared as `D` shares `e.symm s'`. It is an abbreviation, so that the random strings, their law
and the share types of the relabelled scheme are reducibly those of `D`. -/
abbrev mapSecret (D : DistributionScheme P S) (e : S ≃ S') : DistributionScheme P S' where
  Rand := D.Rand
  law := D.law
  Share := D.Share
  share s' := D.share (e.symm s')

@[simp]
theorem sharesOn_mapSecret (e : S ≃ S') (B : Finset P) (s' : S') (r : D.Rand) :
    (D.mapSecret e).sharesOn B s' r = D.sharesOn B (e.symm s') r :=
  (rfl)

@[simp]
theorem isCorrectOn_mapSecret_iff (e : S ≃ S') :
    (D.mapSecret e).IsCorrectOn B ↔ D.IsCorrectOn B := by
  refine ⟨fun ⟨recon, h⟩ => ⟨e.symm ∘ recon, fun s => ?_⟩,
    fun ⟨recon, h⟩ => ⟨e ∘ recon, fun s' => ?_⟩⟩
  · filter_upwards [h (e s)] with r hr
    simp_all
  · filter_upwards [h (e.symm s')] with r hr
    simp_all

@[simp]
theorem isPrivateOn_mapSecret_iff (e : S ≃ S') :
    (D.mapSecret e).IsPrivateOn T ↔ D.IsPrivateOn T := by
  refine ⟨fun h s₁ s₂ v => ?_, fun h s₁' s₂' v => ?_⟩
  · have := h (e s₁) (e s₂) v
    simp_all
  · have := h (e.symm s₁') (e.symm s₂') v
    simp_all

/-- Relabelling the secrets along a bijection does not change the realized families. -/
@[simp]
theorem realizes_mapSecret_iff (e : S ≃ S') {𝒜 : Set (Finset P)} :
    (D.mapSecret e).Realizes 𝒜 ↔ D.Realizes 𝒜 := by
  simp [realizes_iff]

/-! ### The scheme giving the secret to one party -/

section Single

variable [DecidableEq P] [Zero S] [Finite S]

/-- The scheme giving the secret to party `i` and the share `0` to every other party, with no
randomness. It is an abbreviation, so that its share types are reducibly `S`. -/
noncomputable abbrev single (i : P) : DistributionScheme P S where
  Rand := Unit
  law := Measure.dirac ()
  Share _ := S
  share s _ := Pi.single i s

@[simp]
theorem single_share (i : P) (s : S) (r : Unit) : (single i).share s r = Pi.single i s :=
  (rfl)

/-- The scheme `single i` realizes the family of sets of parties containing `i`. -/
theorem realizes_single (i : P) : (single (S := S) i).Realizes {B | i ∈ B} := by
  refine ⟨fun B hB => ⟨fun v => v ⟨i, hB⟩, fun s => .of_forall fun r => by simp⟩,
    fun T hT s₁ s₂ v => ?_⟩
  -- Off `i` every share is `0`, whatever the secret.
  have h : ∀ s r, (single i).sharesOn T s r = fun _ => (0 : S) := fun s r => funext fun j => by
    simp [show (j : P) ≠ i from fun h => hT (h ▸ j.property)]
  simp [h]

end Single

/-! ### Privacy as independence -/

section Independence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace S]
  [MeasurableSingletonClass S] {Sv : Ω → S} {Rv : Ω → D.Rand}

/-- For a random string independent of the secret, the probability that the secret is `s` and
the shares of `T` are `v` is that of the secret being `s` times that of the shares of `s` being
`v`. -/
private theorem measure_preimage_singleton_inter_sharesOn (hRv : HasLaw Rv D.law μ)
    (hind : IndepFun Sv Rv μ) (T : Finset P) (s : S) (v : (i : T) → D.Share i) :
    μ (Sv ⁻¹' {s} ∩ {ω | D.sharesOn T (Sv ω) (Rv ω) = v}) =
      μ (Sv ⁻¹' {s}) * D.law {r | D.sharesOn T s r = v} := by
  have hset : Sv ⁻¹' {s} ∩ {ω | D.sharesOn T (Sv ω) (Rv ω) = v} =
      Sv ⁻¹' {s} ∩ Rv ⁻¹' {r | D.sharesOn T s r = v} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [hset, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton s)
    (Set.toFinite _).measurableSet, ← hRv.map_eq,
    Measure.map_apply₀ hRv.aemeasurable (Set.toFinite _).measurableSet.nullMeasurableSet]

/-- If the secret is independent of the random string, privacy on `T` makes the probability that
the shares of `T` are `v` equal to the probability that the shares of any fixed secret `s`
are `v`. -/
private theorem IsPrivateOn.measure_sharesOn_eq [Countable S] (hT : D.IsPrivateOn T)
    (hSv : Measurable Sv) (hRv : HasLaw Rv D.law μ) (hind : IndepFun Sv Rv μ) (s : S)
    (v : (i : T) → D.Share i) :
    μ {ω | D.sharesOn T (Sv ω) (Rv ω) = v} = D.law {r | D.sharesOn T s r = v} := by
  have : IsProbabilityMeasure μ := hRv.isProbabilityMeasure_iff.2 inferInstance
  -- Split the event along the fibres `Sv ⁻¹' {s'}` of the secret, and use privacy on each.
  calc μ {ω | D.sharesOn T (Sv ω) (Rv ω) = v}
      = ∑' s', μ ({ω | D.sharesOn T (Sv ω) (Rv ω) = v} ∩ Sv ⁻¹' {s'}) :=
        (tsum_measure_inter_preimage_singleton hSv _).symm
    _ = ∑' s', μ (Sv ⁻¹' {s'}) * D.law {r | D.sharesOn T s r = v} := tsum_congr fun s' => by
        rw [Set.inter_comm, measure_preimage_singleton_inter_sharesOn hRv hind, hT s' s]
    _ = D.law {r | D.sharesOn T s r = v} := by
        rw [ENNReal.tsum_mul_right, tsum_measure_preimage_singleton_eq_measure_univ hSv,
          measure_univ, one_mul]

variable [∀ i, MeasurableSpace (D.Share i)] [∀ i, MeasurableSingletonClass (D.Share i)]

/-- The joint law of the secret and the shares of `T`, at a point, is the probability that the
secret and the shares take these values. -/
private theorem map_prodMk_sharesOn_singleton (hX : AEMeasurable
      (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ) (hSv : Measurable Sv) (s : S)
    (v : (i : T) → D.Share i) :
    μ.map (fun ω => (Sv ω, D.sharesOn T (Sv ω) (Rv ω))) {(s, v)} =
      μ (Sv ⁻¹' {s} ∩ {ω | D.sharesOn T (Sv ω) (Rv ω) = v}) := by
  rw [Measure.map_apply₀ (hSv.aemeasurable.prodMk hX) (measurableSet_singleton _).nullMeasurableSet,
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-- The product of the laws of the secret and of the shares of `T`, at a point, is the product of
the probabilities that the secret and the shares take these values. -/
private theorem prod_map_sharesOn_singleton (hX : AEMeasurable
      (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ) (hSv : Measurable Sv) (s : S)
    (v : (i : T) → D.Share i) :
    (μ.map Sv).prod (μ.map fun ω => D.sharesOn T (Sv ω) (Rv ω)) {(s, v)} =
      μ (Sv ⁻¹' {s}) * μ {ω | D.sharesOn T (Sv ω) (Rv ω) = v} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hSv (measurableSet_singleton _),
    Measure.map_apply₀ hX (measurableSet_singleton _).nullMeasurableSet]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-- If the secret is independent of the random string, privacy on `T` makes the secret
independent of the shares of `T`. -/
theorem IsPrivateOn.indepFun [Countable S] (hT : D.IsPrivateOn T) (hSv : Measurable Sv)
    (hRv : HasLaw Rv D.law μ) (hind : IndepFun Sv Rv μ) :
    IndepFun Sv (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ := by
  have : IsProbabilityMeasure μ := hRv.isProbabilityMeasure_iff.2 inferInstance
  have hX : AEMeasurable (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ :=
    (measurable_of_countable fun p : S × D.Rand => D.sharesOn T p.1 p.2).comp_aemeasurable
      (hSv.aemeasurable.prodMk hRv.aemeasurable)
  rw [indepFun_iff_map_prod_eq_prod_map_map hSv.aemeasurable hX, Measure.ext_iff_singleton]
  rintro ⟨s, v⟩
  rw [map_prodMk_sharesOn_singleton hX hSv, prod_map_sharesOn_singleton hX hSv,
    measure_preimage_singleton_inter_sharesOn hRv hind, hT.measure_sharesOn_eq hSv hRv hind s]

/-- If the secret is independent of the random string and takes every value with positive
probability, independence of the secret and the shares of `T` makes the scheme private on `T`. -/
theorem isPrivateOn_of_indepFun (hRv : HasLaw Rv D.law μ) (hind : IndepFun Sv Rv μ)
    (hpos : ∀ s, μ (Sv ⁻¹' {s}) ≠ 0) (h : IndepFun Sv (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ) :
    D.IsPrivateOn T := by
  have : IsProbabilityMeasure μ := hRv.isProbabilityMeasure_iff.2 inferInstance
  -- The probability of the shares `v` under the secret `s` is that of the shares being `v`.
  have key : ∀ s v, D.law {r | D.sharesOn T s r = v} =
      μ {ω | D.sharesOn T (Sv ω) (Rv ω) = v} := fun s v => by
    have h₁ := (measure_preimage_singleton_inter_sharesOn hRv hind T s v).symm.trans
      (h.measure_inter_preimage_eq_mul {s} {v} (measurableSet_singleton s)
        (measurableSet_singleton v))
    exact (ENNReal.mul_right_inj (hpos s) (measure_ne_top μ _)).1 h₁
  exact fun s₁ s₂ v => (key s₁ v).trans (key s₂ v).symm

/-- **Privacy as independence.** Let the secret be independent of the random string and take
every value with positive probability. Then the scheme is private on `T` exactly when the secret
is independent of the shares of `T`. -/
theorem isPrivateOn_iff_indepFun (hSv : Measurable Sv) (hRv : HasLaw Rv D.law μ)
    (hind : IndepFun Sv Rv μ) (hpos : ∀ s, μ (Sv ⁻¹' {s}) ≠ 0) :
    D.IsPrivateOn T ↔ IndepFun Sv (fun ω => D.sharesOn T (Sv ω) (Rv ω)) μ := by
  have : IsProbabilityMeasure μ := hRv.isProbabilityMeasure_iff.2 inferInstance
  -- Positive probability of every secret leaves only countably many secrets.
  have : Countable S := Set.countable_univ_iff.1 <| by
    simpa [pos_iff_ne_zero, hpos] using Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (fun s => hSv (measurableSet_singleton s))
      fun s₁ s₂ hs => (Set.disjoint_singleton.2 hs).preimage Sv
  exact ⟨fun hT => hT.indepFun hSv hRv hind, isPrivateOn_of_indepFun hRv hind hpos⟩

end Independence

end DistributionScheme

end TauCeti
