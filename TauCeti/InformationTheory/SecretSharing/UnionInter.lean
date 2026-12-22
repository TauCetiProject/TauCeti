/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.SecretSharing
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Unions and intersections of realized families

Two distribution schemes `D₁` and `D₂` for the same parties combine into a scheme for the union
and a scheme for the intersection of the families that they realize.

* The union scheme `D₁.orScheme D₂` shares the secret with both schemes, with independent random
  strings, and gives each party the pair of its two shares. A set of parties that is correct for
  one of the schemes is correct for it, and a set that is private for both is private for it.
* For secrets in a finite additive group `G`, the intersection scheme `D₁.andScheme D₂` draws
  `u` uniformly from `G`, shares `u` with `D₁` and `-u + s` with `D₂`, with independent random
  strings, and gives each party the pair of its two shares. A set of parties that is correct for
  both schemes recovers `u + (-u + s) = s`, and a set that is private for one of the schemes sees
  a law of shares that does not depend on the secret.

## Main definitions

* `TauCeti.DistributionScheme.orScheme D₁ D₂`: the union scheme.
* `TauCeti.DistributionScheme.andScheme D₁ D₂`: the intersection scheme, for secrets in a finite
  additive group.

## Main statements

* `TauCeti.DistributionScheme.realizes_orScheme`: if `D₁` realizes `𝒜₁` and `D₂` realizes `𝒜₂`,
  then `D₁.orScheme D₂` realizes `𝒜₁ ∪ 𝒜₂`.
* `TauCeti.DistributionScheme.realizes_andScheme`: if `D₁` realizes `𝒜₁` and `D₂` realizes
  `𝒜₂`, then `D₁.andScheme D₂` realizes `𝒜₁ ∩ 𝒜₂`.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011), LNCS 6639;
  numbering of the author's copy: §3.4, pp. 9-10 (for secrets in `ℤ/m`; the intersection scheme
  here takes secrets in any finite additive group).

The union and intersection constructions are due to J. Benaloh and J. Leichter, as Beimel's
survey attributes them.
-/

open MeasureTheory ProbabilityTheory

public section

namespace TauCeti

namespace DistributionScheme

variable {P S G : Type*} {B T : Finset P}

/-! ### The union scheme -/

section Or

variable {D₁ : DistributionScheme P S} {D₂ : DistributionScheme P S}

/-- The union scheme of `D₁` and `D₂`: the random string is a pair of independent random strings
of `D₁` and `D₂`, and each party receives the pair of its shares of the secret in `D₁` and in
`D₂`. It is an abbreviation, so that its random strings and share types are reducibly the
products of those of `D₁` and `D₂`. -/
noncomputable abbrev orScheme (D₁ : DistributionScheme P S) (D₂ : DistributionScheme P S) :
    DistributionScheme P S where
  Rand := D₁.Rand × D₂.Rand
  law := D₁.law.prod D₂.law
  Share i := D₁.Share i × D₂.Share i
  share s r i := (D₁.share s r.1 i, D₂.share s r.2 i)

@[simp]
theorem orScheme_law : (D₁.orScheme D₂).law = D₁.law.prod D₂.law :=
  (rfl)

@[simp]
theorem orScheme_share (s : S) (r : D₁.Rand × D₂.Rand) (i : P) :
    (D₁.orScheme D₂).share s r i = (D₁.share s r.1 i, D₂.share s r.2 i) :=
  (rfl)

/-- The shares of `B` in the union scheme are the pairs of the shares of `B` in `D₁` and `D₂`. -/
@[simp]
theorem sharesOn_orScheme (B : Finset P) (s : S) (r : D₁.Rand × D₂.Rand) :
    (D₁.orScheme D₂).sharesOn B s r = fun i => (D₁.sharesOn B s r.1 i, D₂.sharesOn B s r.2 i) :=
  funext fun _ => by simp

/-- A set of parties on which `D₁` is correct is correct for the union scheme. -/
theorem IsCorrectOn.orScheme_left (h : D₁.IsCorrectOn B) (D₂ : DistributionScheme P S) :
    (D₁.orScheme D₂).IsCorrectOn B := by
  obtain ⟨recon, hrecon⟩ := isCorrectOn_iff.1 h
  refine isCorrectOn_iff.2 ⟨fun v => recon fun i => (v i).1, fun s => ?_⟩
  rw [orScheme_law]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hrecon s)] with r hr
  simpa only [sharesOn_orScheme] using hr

/-- A set of parties on which `D₂` is correct is correct for the union scheme. -/
theorem IsCorrectOn.orScheme_right (D₁ : DistributionScheme P S) (h : D₂.IsCorrectOn B) :
    (D₁.orScheme D₂).IsCorrectOn B := by
  obtain ⟨recon, hrecon⟩ := isCorrectOn_iff.1 h
  refine isCorrectOn_iff.2 ⟨fun v => recon fun i => (v i).2, fun s => ?_⟩
  rw [orScheme_law]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hrecon s)] with r hr
  simpa only [sharesOn_orScheme] using hr

/-- A set of parties on which both `D₁` and `D₂` are private is private for the union scheme. -/
theorem IsPrivateOn.orScheme (h₁ : D₁.IsPrivateOn T) (h₂ : D₂.IsPrivateOn T) :
    (D₁.orScheme D₂).IsPrivateOn T := by
  refine isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  -- The event that the shares of `T` are `v` is a product of an event for each component.
  have hset : ∀ s, {r | (D₁.orScheme D₂).sharesOn T s r = v} =
      {r₁ | D₁.sharesOn T s r₁ = fun i => (v i).1} ×ˢ
        {r₂ | D₂.sharesOn T s r₂ = fun i => (v i).2} := fun s => by
    ext r
    simp [sharesOn_orScheme, funext_iff, Prod.ext_iff, forall_and]
  rw [hset, hset, orScheme_law, Measure.prod_prod, Measure.prod_prod, isPrivateOn_iff.1 h₁ s₁ s₂,
    isPrivateOn_iff.1 h₂ s₁ s₂]

/-- **The union scheme.** If `D₁` realizes `𝒜₁` and `D₂` realizes `𝒜₂`, then the union scheme
`D₁.orScheme D₂` realizes `𝒜₁ ∪ 𝒜₂`. -/
theorem realizes_orScheme {𝒜₁ 𝒜₂ : Set (Finset P)} (h₁ : D₁.Realizes 𝒜₁)
    (h₂ : D₂.Realizes 𝒜₂) : (D₁.orScheme D₂).Realizes (𝒜₁ ∪ 𝒜₂) := by
  obtain ⟨hc₁, hp₁⟩ := realizes_iff.1 h₁
  obtain ⟨hc₂, hp₂⟩ := realizes_iff.1 h₂
  refine realizes_iff.2 ⟨fun B hB => hB.elim (fun hB => (hc₁ B hB).orScheme_left D₂)
    fun hB => (hc₂ B hB).orScheme_right D₁, fun T hT => ?_⟩
  rw [Set.mem_union, not_or] at hT
  exact (hp₁ T hT.1).orScheme (hp₂ T hT.2)

end Or

/-! ### The intersection scheme -/

section And

variable [AddGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {D₁ : DistributionScheme P G} {D₂ : DistributionScheme P G}

/-- The intersection scheme of `D₁` and `D₂`, for secrets in a finite additive group `G`: the
random string is a triple `(u, r₁, r₂)` of a uniform element `u` of `G` and independent random
strings of `D₁` and `D₂`, and for the secret `s` each party receives the pair of its share of `u`
in `D₁` and its share of `-u + s` in `D₂`. It is an abbreviation, so that its random strings and
share types are reducibly the products of those of `G`, `D₁` and `D₂`. -/
noncomputable abbrev andScheme (D₁ : DistributionScheme P G) (D₂ : DistributionScheme P G) :
    DistributionScheme P G where
  Rand := G × D₁.Rand × D₂.Rand
  law := (uniformOn (Set.univ : Set G)).prod (D₁.law.prod D₂.law)
  Share i := D₁.Share i × D₂.Share i
  share s r i := (D₁.share r.1 r.2.1 i, D₂.share (-r.1 + s) r.2.2 i)

@[simp]
theorem andScheme_law :
    (D₁.andScheme D₂).law = (uniformOn (Set.univ : Set G)).prod (D₁.law.prod D₂.law) :=
  (rfl)

@[simp]
theorem andScheme_share (s : G) (r : G × D₁.Rand × D₂.Rand) (i : P) :
    (D₁.andScheme D₂).share s r i = (D₁.share r.1 r.2.1 i, D₂.share (-r.1 + s) r.2.2 i) :=
  (rfl)

/-- For the random string `r = (u, r₁, r₂)`, the shares of `B` in the intersection scheme are
the pairs of the shares of `B` of `u` in `D₁` and of `-u + s` in `D₂`. -/
@[simp]
theorem sharesOn_andScheme (B : Finset P) (s : G) (r : G × D₁.Rand × D₂.Rand) :
    (D₁.andScheme D₂).sharesOn B s r =
      fun i => (D₁.sharesOn B r.1 r.2.1 i, D₂.sharesOn B (-r.1 + s) r.2.2 i) :=
  funext fun _ => by simp

/-- A set of parties on which both `D₁` and `D₂` are correct is correct for the intersection
scheme. -/
theorem IsCorrectOn.andScheme (h₁ : D₁.IsCorrectOn B) (h₂ : D₂.IsCorrectOn B) :
    (D₁.andScheme D₂).IsCorrectOn B := by
  obtain ⟨recon₁, hrecon₁⟩ := isCorrectOn_iff.1 h₁
  obtain ⟨recon₂, hrecon₂⟩ := isCorrectOn_iff.1 h₂
  refine isCorrectOn_iff.2
    ⟨fun v => recon₁ (fun i => (v i).1) + recon₂ (fun i => (v i).2), fun s => ?_⟩
  -- Almost every pair of random strings recovers every `u` in `D₁` and every `-u + s` in `D₂`.
  have e₁ : ∀ᵐ r₁ ∂D₁.law, ∀ u, recon₁ (D₁.sharesOn B u r₁) = u := ae_all_iff.2 hrecon₁
  have e₂ : ∀ᵐ r₂ ∂D₂.law, ∀ u : G, recon₂ (D₂.sharesOn B (-u + s) r₂) = -u + s :=
    ae_all_iff.2 fun u => hrecon₂ (-u + s)
  rw [andScheme_law]
  filter_upwards
    [Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae e₁),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae e₂)]
    with r hr₁ hr₂
  simp only [sharesOn_andScheme, hr₁, hr₂, add_neg_cancel_left]

/-- The probability that the shares of `T` in the intersection scheme are `v` is the sum over `u`
of the probability of `u` times the probabilities that the shares of `u` in `D₁` and of
`-u + s` in `D₂` are the two components of `v`. -/
private theorem law_andScheme_sharesOn_eq_tsum (T : Finset P) (s : G)
    (v : (i : T) → D₁.Share i × D₂.Share i) :
    (D₁.andScheme D₂).law {r | (D₁.andScheme D₂).sharesOn T s r = v} =
      ∑' u, D₁.law {r₁ | D₁.sharesOn T u r₁ = fun i => (v i).1} *
        D₂.law {r₂ | D₂.sharesOn T (-u + s) r₂ = fun i => (v i).2} *
          uniformOn (Set.univ : Set G) {u} := by
  rw [andScheme_law, Measure.prod_apply (Set.toFinite _).measurableSet, lintegral_countable']
  refine tsum_congr fun u => congrArg (· * _) ?_
  rw [← Measure.prod_prod]
  congr 1
  ext r
  simp [sharesOn_andScheme, funext_iff, Prod.ext_iff, forall_and]

/-- A set of parties on which `D₁` is private is private for the intersection scheme. -/
theorem IsPrivateOn.andScheme_left (h₁ : D₁.IsPrivateOn T) (D₂ : DistributionScheme P G) :
    (D₁.andScheme D₂).IsPrivateOn T := by
  refine isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  -- The uniform law gives every element the same mass.
  have hunif : ∀ u : G, uniformOn (Set.univ : Set G) {u} = uniformOn (Set.univ : Set G) {0} :=
    fun u => by
    have := Fintype.ofFinite G
    simp [uniformOn_univ]
  -- The `D₁`-factor does not depend on `u`, and `u ↦ -u + s` is a bijection of `G`.
  have key : ∀ s, (D₁.andScheme D₂).law {r | (D₁.andScheme D₂).sharesOn T s r = v} =
      ∑' w, D₁.law {r₁ | D₁.sharesOn T 0 r₁ = fun i => (v i).1} *
        D₂.law {r₂ | D₂.sharesOn T w r₂ = fun i => (v i).2} * uniformOn (Set.univ : Set G) {0} :=
    fun s => by
    rw [law_andScheme_sharesOn_eq_tsum,
      ← ((Equiv.neg G).trans (Equiv.addRight s)).symm.tsum_eq]
    refine tsum_congr fun u => ?_
    rw [isPrivateOn_iff.1 h₁ _ 0, hunif]
    simp
  rw [key, key]

/-- A set of parties on which `D₂` is private is private for the intersection scheme. -/
theorem IsPrivateOn.andScheme_right (D₁ : DistributionScheme P G) (h₂ : D₂.IsPrivateOn T) :
    (D₁.andScheme D₂).IsPrivateOn T := by
  refine isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  rw [law_andScheme_sharesOn_eq_tsum, law_andScheme_sharesOn_eq_tsum]
  exact tsum_congr fun u => by rw [isPrivateOn_iff.1 h₂ (-u + s₁) (-u + s₂)]

/-- **The intersection scheme.** If `D₁` realizes `𝒜₁` and `D₂` realizes `𝒜₂`, then the
intersection scheme `D₁.andScheme D₂` realizes `𝒜₁ ∩ 𝒜₂`. -/
theorem realizes_andScheme {𝒜₁ 𝒜₂ : Set (Finset P)} (h₁ : D₁.Realizes 𝒜₁)
    (h₂ : D₂.Realizes 𝒜₂) : (D₁.andScheme D₂).Realizes (𝒜₁ ∩ 𝒜₂) := by
  obtain ⟨hc₁, hp₁⟩ := realizes_iff.1 h₁
  obtain ⟨hc₂, hp₂⟩ := realizes_iff.1 h₂
  refine realizes_iff.2 ⟨fun B hB => (hc₁ B hB.1).andScheme (hc₂ B hB.2), fun T hT => ?_⟩
  rw [Set.mem_inter_iff, not_and_or] at hT
  exact hT.elim (fun hT => (hp₁ T hT).andScheme_left D₂) fun hT => (hp₂ T hT).andScheme_right D₁

end And

end DistributionScheme

end TauCeti
