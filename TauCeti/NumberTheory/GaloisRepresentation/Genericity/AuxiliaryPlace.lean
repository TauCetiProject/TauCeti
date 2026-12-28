/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DualTwist
public import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.CMType.Signature
public import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.LocalDegree
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Auxiliary places for compact unitary Shimura varieties

We formalize the local conditions of Caraiani and Scholze, *On the generic part of the
cohomology of compact unitary Shimura varieties*, Theorem 6.3.1(2) and Remarks 6.3.2–3,
for a finite Galois realization and a fixed comparison embedding `ι : ℂ →+* Ω`.
Here `ι` goes from the complex numbers to the p-adic field, so it corresponds to the
inverse of the comparison isomorphism in that theorem. The reflex prime is implicit in
this choice. We keep the place `u` of the imaginary quadratic subfield explicit.

The signature at `τ` is written `(a τ, a (star τ))` as in `TauCeti.CMType.signatureDim`.
Only embeddings with nonzero product matter. Over each place above `u` there can be at
most one such embedding, and only places with such an embedding require strong genericity.
This is the input to the ordinary-stratum argument in both unitary cases.

* `MonoidHom.isAuxiliaryThrough_iff` tests the conditions one fibre at a time.
* `MonoidHom.isAuxiliaryThrough_iff_of_single` reduces the test to one prime when
  only one conjugate pair is indefinite.
* `MonoidHom.IsCompletelySplitStronglyGenericPrime.isAuxiliaryThrough` gives the
  condition through either place at a completely split strongly generic prime.
* `MonoidHom.IsStronglyGenericPrime.infinite_setOf_exists_isAuxiliaryThrough` chooses
  infinitely many auxiliary primes and comparison isomorphisms in the single-pair case.
-/

public section

open NumberField IsDedekindDomain TauCeti

namespace MonoidHom

variable {F L k n : Type*} [Field F] [NumberField F] [Field L] [Algebra F L]
  [NumberField L] [IsGalois F L] [Field k] [Fintype n] [DecidableEq n]
  {K : Type*} [Field K] [NumberField K] [IsCMField K] [Algebra K F]
  {Ω : Type*} [NormedDivisionRing Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω]

/-- The Caraiani–Scholze auxiliary condition through a chosen place `u` for a fixed
comparison embedding. For the unitary application `K` is imaginary quadratic. The
condition on the fibres makes sense for any CM subfield. -/
structure IsAuxiliaryThrough (r : Gal(L/F) →* GL n k) (S : Set ℕ) (a : (F →+* ℂ) → ℕ)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] (ι : ℂ →+* Ω)
    (u : HeightOneSpectrum (𝓞 K)) : Prop where
  /-- The level and ramification exclusions. -/
  notMem : p ∉ S
  /-- The auxiliary prime differs from the coefficient characteristic. -/
  ne_ringChar : p ≠ ringChar k
  /-- The chosen place lies over the auxiliary prime. -/
  mem : (p : 𝓞 K) ∈ u.asIdeal
  /-- Conjugation exchanges the two places in the imaginary quadratic case. -/
  conjPlace_ne : u.conjPlace ≠ u
  /-- The indefinite embeddings over each relevant place form a subsingleton. -/
  subsingleton : ∀ v : HeightOneSpectrum (𝓞 F), v.under (𝓞 K) = u →
    {τ : F →+* ℂ | (ι.comp τ).padicPrime p = v ∧ a τ * a (star τ) ≠ 0}.Subsingleton
  /-- Strong genericity is required at the primes of indefinite embeddings over `u`. -/
  generic : ∀ τ : F →+* ℂ, ((ι.comp τ).padicPrime p).under (𝓞 K) = u →
    a τ * a (star τ) ≠ 0 → r.IsStronglyGenericPrime ((ι.comp τ).padicPrime p)

variable {r : Gal(L/F) →* GL n k} {S : Set ℕ} {a : (F →+* ℂ) → ℕ}
  {ι : ℂ →+* Ω} {u : HeightOneSpectrum (𝓞 K)}

/-- At a prime over `u`, nonemptiness of the indefinite fibre triggers genericity. -/
theorem isAuxiliaryThrough_iff :
    r.IsAuxiliaryThrough S a p ι u ↔
      p ∉ S ∧ p ≠ ringChar k ∧ (p : 𝓞 K) ∈ u.asIdeal ∧ u.conjPlace ≠ u ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.under (𝓞 K) = u →
        let T := {τ : F →+* ℂ | (ι.comp τ).padicPrime p = v ∧ a τ * a (star τ) ≠ 0}
        T.Subsingleton ∧ (T.Nonempty → r.IsStronglyGenericPrime v) := by
  constructor
  · intro h
    refine ⟨h.notMem, h.ne_ringChar, h.mem, h.conjPlace_ne, fun v hv ↦
      ⟨h.subsingleton v hv, ?_⟩⟩
    rintro ⟨τ, rfl, hτ⟩
    exact h.generic τ hv hτ
  · rintro ⟨hs, hc, hp, hu, h⟩
    exact ⟨hs, hc, hp, hu, fun v hv ↦ (h v hv).1, fun τ hv hτ ↦
      (h _ hv).2 ⟨τ, rfl, hτ⟩⟩

/-- At dimension zero the auxiliary condition has no representation-theoretic part. -/
theorem isAuxiliaryThrough_iff_of_signatureDim_eq_zero {Φ : CMType F}
    (hd : Φ.signatureDim a = 0) :
    r.IsAuxiliaryThrough S a p ι u ↔
      p ∉ S ∧ p ≠ ringChar k ∧ (p : 𝓞 K) ∈ u.asIdeal ∧ u.conjPlace ≠ u := by
  have hz (τ) : a τ * a (star τ) = 0 :=
    mul_eq_zero.mpr ((Φ.signatureDim_eq_zero_iff a).mp hd τ)
  simp [isAuxiliaryThrough_iff, hz]

/-- If only one conjugate pair can be indefinite, the member over `u` determines the
entire genericity test, regardless of the residue degree of its prime. -/
theorem isAuxiliaryThrough_iff_of_single
    (hu : u.conjPlace ≠ u)
    {τ : F →+* ℂ} (ht : ((ι.comp τ).padicPrime p).under (𝓞 K) = u)
    (ha : ∀ σ : F →+* ℂ, a σ * a (star σ) ≠ 0 → σ = τ ∨ σ = star τ) :
    r.IsAuxiliaryThrough S a p ι u ↔ p ∉ S ∧ p ≠ ringChar k ∧
      (a τ * a (star τ) ≠ 0 → r.IsStronglyGenericPrime ((ι.comp τ).padicPrime p)) := by
  have unique (σ : F →+* ℂ) (hs : ((ι.comp σ).padicPrime p).under (𝓞 K) = u)
      (hn : a σ * a (star σ) ≠ 0) : σ = τ := by
    rcases ha σ hn with h | rfl
    · exact h
    · rw [← RingHom.padicPrime_comp_algebraMap, RingHom.comp_assoc,
        ← RingHom.star_comp_right, RingHom.padicPrime_comp_star] at hs
      rw [← RingHom.padicPrime_comp_algebraMap, RingHom.comp_assoc] at ht
      exact (hu ((congrArg HeightOneSpectrum.conjPlace ht.symm).trans hs)).elim
  constructor
  · intro h
    exact ⟨h.notMem, h.ne_ringChar, h.generic τ ht⟩
  · rintro ⟨hs, hc, hg⟩
    have hp : (p : 𝓞 K) ∈ u.asIdeal := by
      rw [← ht, ← RingHom.padicPrime_comp_algebraMap]
      exact RingHom.natCast_p_mem_padicPrime _ _
    refine ⟨hs, hc, hp, hu, ?_, ?_⟩
    · intro v hv σ hσ ψ hψ
      exact (unique σ (hσ.1 ▸ hv) hσ.2).trans (unique ψ (hψ.1 ▸ hv) hψ.2).symm
    · intro σ hv hn
      obtain rfl := unique σ hv hn
      exact hg hn

/-- Duality preserves the auxiliary condition through the same place. -/
@[simp]
theorem isAuxiliaryThrough_inverseTranspose_iff :
    (((Matrix.GeneralLinearGroup.inverseTranspose : GL n k ≃* GL n k) : GL n k →* GL n k).comp
      r).IsAuxiliaryThrough S a p ι u ↔ r.IsAuxiliaryThrough S a p ι u := by
  simp only [isAuxiliaryThrough_iff, isStronglyGenericPrime_inverseTranspose_iff]

/-- It suffices that a twisting character kill inertia at one prime over each
indefinite embedding above `u`. -/
theorem isAuxiliaryThrough_charTwist_iff {χ : Gal(L/F) →* kˣ}
    (hχ : ∀ τ : F →+* ℂ, ((ι.comp τ).padicPrime p).under (𝓞 K) = u →
      a τ * a (star τ) ≠ 0 → ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
        Q.LiesOver ((ι.comp τ).padicPrime p).asIdeal ∧ Q.inertia Gal(L/F) ≤ χ.ker) :
    (χ.charTwist r).IsAuxiliaryThrough S a p ι u ↔ r.IsAuxiliaryThrough S a p ι u := by
  have aux (τ) (hv : ((ι.comp τ).padicPrime p).under (𝓞 K) = u)
      (hn : a τ * a (star τ) ≠ 0) :
      (χ.charTwist r).IsStronglyGenericPrime ((ι.comp τ).padicPrime p) ↔
        r.IsStronglyGenericPrime ((ι.comp τ).padicPrime p) := by
    obtain ⟨Q, _, _, hQ⟩ := hχ τ hv hn
    exact isStronglyGenericPrime_charTwist_iff Q hQ
  exact ⟨fun h ↦ ⟨h.notMem, h.ne_ringChar, h.mem, h.conjPlace_ne, h.subsingleton,
    fun τ hv hn ↦ (aux τ hv hn).mp (h.generic τ hv hn)⟩,
    fun h ↦ ⟨h.notMem, h.ne_ringChar, h.mem, h.conjPlace_ne, h.subsingleton,
    fun τ hv hn ↦ (aux τ hv hn).mpr (h.generic τ hv hn)⟩⟩

section Split

variable {C : Type*} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C]

/-- At a completely split strongly generic prime outside `S`, every comparison
embedding and every choice of place above `p` satisfy the auxiliary condition. -/
theorem IsCompletelySplitStronglyGenericPrime.isAuxiliaryThrough
    (h : r.IsCompletelySplitStronglyGenericPrime p) (hs : p ∉ S)
    (a : (F →+* ℂ) → ℕ) (ι : ℂ →+* C) (hu : (p : 𝓞 K) ∈ u.asIdeal) :
    r.IsAuxiliaryThrough S a p ι u := by
  obtain ⟨_, hsplit, hg⟩ := isCompletelySplitStronglyGenericPrime_iff.mp h
  have hK : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact Ideal.ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 F) _
      (by rwa [RingOfIntegers.rank])
  obtain ⟨τ, ht, hτ⟩ := ι.existsUnique_padicPrime_comp_eq_of_splitsCompletely hK hu
  refine ⟨hs, fun e ↦ h.not_dvd_ringChar (dvd_of_eq e), hu, ?_, ?_,
    fun σ _ _ ↦ hg _ ((ι.comp σ).natCast_p_mem_padicPrime p)⟩
  · intro he
    exact CMType.nonempty_iff.mp inferInstance τ
      (hτ (star τ) (by simp only [RingHom.padicPrime_comp_star, ht, he]))
  · intro v _ σ hσ ψ hψ
    have hv := (ι.comp σ).natCast_p_mem_padicPrime p
    rw [hσ.1] at hv
    exact (ι.existsUnique_padicPrime_comp_eq_of_splitsCompletely hsplit hv).unique hσ.1 hψ.1

end Split

/-- For a prescribed complex embedding, choose the comparison isomorphism to put it
over the strongly generic prime. This allows either member of a conjugate pair to
be used, even if the conjugate prime is not strongly generic. -/
theorem IsStronglyGenericPrime.exists_isAuxiliaryThrough
    {v : HeightOneSpectrum (𝓞 F)} (hv : r.IsStronglyGenericPrime v)
    (hp : (p : 𝓞 F) ∈ v.asIdeal) (hs : p ∉ S)
    (hu : (v.under (𝓞 K)).conjPlace ≠ v.under (𝓞 K))
    (τ : F →+* ℂ) (ha : ∀ σ : F →+* ℂ, a σ * a (star σ) ≠ 0 → σ = τ ∨ σ = star τ) :
    ∃ ι : ℂ ≃+* PadicAlgCl p, (ι.toRingHom.comp τ).padicPrime p = v ∧
      r.IsAuxiliaryThrough S a p ι.toRingHom (v.under (𝓞 K)) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hp
  -- Use σ as the structure map so the comparison extends the prescribed τ along σ.
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p (PadicAlgCl p) τ
  have heq : e.symm.toRingHom.comp τ = σ := by
    ext x
    exact e.symm_apply_eq.mpr (he x).symm
  have ht : (e.symm.toRingHom.comp τ).padicPrime p = v := by rw [heq, hσ]
  refine ⟨e.symm, ht, (isAuxiliaryThrough_iff_of_single hu
    (τ := τ) (by rw [ht]) ha).mpr ⟨hs, ?_, ?_⟩⟩
  · exact fun h ↦ hv.ringChar_notMem (h ▸ hp)
  · intro _
    rwa [ht]

/-- With at most one indefinite pair, one strongly generic prime suffices for infinitely
many rational auxiliary primes outside any finite set. Each comes with a degree-one
strongly generic place induced by the specified embedding. -/
theorem IsStronglyGenericPrime.infinite_setOf_exists_isAuxiliaryThrough
    {v : HeightOneSpectrum (𝓞 F)} (hv : r.IsStronglyGenericPrime v)
    (hs : S.Finite)
    (τ : F →+* ℂ) (ha : ∀ σ : F →+* ℂ, a σ * a (star σ) ≠ 0 → σ = τ ∨ σ = star τ) :
    {q : ℕ | ∃ (_ : Fact q.Prime) (w : HeightOneSpectrum (𝓞 F)) (ι : ℂ ≃+* PadicAlgCl q),
      w.asIdeal.absNorm = q ∧ r.IsStronglyGenericPrime w ∧
      (ι.toRingHom.comp τ).padicPrime q = w ∧
      r.IsAuxiliaryThrough S a q ι.toRingHom (w.under (𝓞 K))}.Infinite := by
  have hi := hv.infinite_setOf_isStronglyGenericPrime_degree_one
  have hn : ((fun w : HeightOneSpectrum (𝓞 F) ↦ w.asIdeal.absNorm) ''
      {w | r.IsStronglyGenericPrime w ∧ w.asIdeal.absNorm.Prime}).Infinite := by
    intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    exact hi ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B).subset
      fun w hw ↦ hB ⟨w, hw, rfl⟩)
  have he := (TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq K).image
    fun u ↦ u.asIdeal.absNorm
  refine (hn.sdiff (hs.union he)).mono ?_
  rintro q ⟨⟨w, ⟨hw, hq⟩, rfl⟩, hex⟩
  have : Fact w.asIdeal.absNorm.Prime := ⟨hq⟩
  have hu : (w.under (𝓞 K)).conjPlace ≠ w.under (𝓞 K) := by
    intro hc
    have hnorm : (w.under (𝓞 K)).asIdeal.absNorm = w.asIdeal.absNorm :=
      (hq.eq_one_or_self_of_dvd _ (Ideal.absNorm_dvd_absNorm_of_liesOver _ w.asIdeal)).resolve_left
        (fun h ↦ (w.under (𝓞 K)).isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h))
    exact hex (.inr ⟨_, ⟨hnorm.symm ▸ hq, hc⟩, hnorm⟩)
  obtain ⟨ι, ht, haux⟩ := hw.exists_isAuxiliaryThrough w.asIdeal.absNorm_mem
    (fun h ↦ hex (.inl h)) hu τ ha
  exact ⟨this, w, ι, rfl, hw, ht, haux⟩

end MonoidHom
