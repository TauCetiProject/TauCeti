/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Pure

import TauCeti.Analysis.Complex.AlgebraicOrbit
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Weil numbers from `ι`-purity at every complex embedding

Let `E` be a field of characteristic zero of cardinality at most the continuum, such as a finite
extension of `ℚ_[ℓ]` or an algebraic closure `AlgebraicClosure ℚ_[ℓ]`, and let `q > 1`. An element
`α ∈ E` is a Weil `q`-number of weight `n` if and only if `|ι α| = q ^ (n / 2)` for every field
embedding `ι : E → ℂ`, that is, if and only if `α` is `ι`-pure of weight `n` for every `ι`. When
`E` is algebraically closed of cardinality exactly the continuum, as `AlgebraicClosure ℚ_[ℓ]` is,
it is enough to test the field isomorphisms `ι : E ≃ ℂ`. This is how Deligne passes from real
`ι`-weights, read through an isomorphism of an algebraic closure of `ℚ_[ℓ]` with `ℂ`, to Weil
numbers. In particular an endomorphism of a finite-dimensional vector space whose
characteristic roots in `AlgebraicClosure ℚ_[ℓ]` are `ι`-pure of weight `n` for every `ι` is pure
of weight `n`.

Two inputs make the converse work. The embeddings detect algebraicity: if `α` is transcendental,
it can be sent to any transcendental complex number, in particular to one of arbitrarily large
absolute value, so an element with bounded images under all embeddings is algebraic
(`TauCeti.Complex.isAlgebraic_of_forall_norm_apply_le`). And every embedding into `ℂ` of the
algebraic closure of `ℚ` in `E`, which is countable, extends to `E`, so the embeddings of `E` see
every Galois conjugate of an algebraic `α`. Both inputs need the cardinality bound and the
quantifier over all embeddings: a single embedding detects neither algebraicity nor Weil purity
(see `TauCeti.not_isWeilNumber_of_aeval_X_pow_four_sub_X_pow_three_sub_X_sq_sub_X_add_one_eq_zero`
and the transcendental example at the end of `TauCeti.NumberTheory.WeilNumber.IotaWeight`).

## Main results

* `TauCeti.isWeilNumber_iff_forall_isIotaPure`: for `#E ≤ 𝔠` and `1 < q`, `α` is a Weil
  `q`-number of weight `n` if and only if it is `ι`-pure of weight `n` for every
  `ι : E →+* ℂ`.
* `TauCeti.isWeilNumber_iff_forall_ringEquiv_isIotaPure`: for `E` algebraically closed with
  `#E = 𝔠`, it is enough to test the isomorphisms `ι : E ≃+* ℂ`.
* `TauCeti.isPure_iff_forall_isIotaPure`, `TauCeti.isPure_iff_forall_ringEquiv_isIotaPure`: the
  same characterizations of pure endomorphisms through their characteristic roots.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.6) and
  Remarque (1.2.11).
-/

public section

open Cardinal

namespace TauCeti

variable {E : Type*} [Field E] [Algebra ℚ E] {q : ℝ} {n : ℤ} {α : E}

/-! ### Weil numbers -/

/-- Let `E` be a field of characteristic zero with `#E ≤ 𝔠`. Then `α ∈ E` is a Weil `q`-number of
weight `n` if and only if `1 < q` and every field embedding `ι : E → ℂ` sends `α` to a complex
number of absolute value `q ^ (n / 2)`. -/
theorem isWeilNumber_iff_forall_norm_apply_eq_of_cardinalMk_le (hE : #E ≤ 𝔠) :
    IsWeilNumber q n α ↔ 1 < q ∧ ∀ ι : E →+* ℂ, ‖ι α‖ = q ^ ((n : ℝ) / 2) := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.norm_apply_eq⟩, fun ⟨hq, h⟩ ↦ ?_⟩
  have hα := (Complex.isAlgebraic_of_forall_norm_apply_le hE fun ι ↦ (h ι).le).isIntegral
  refine (isWeilNumber_iff_forall_algebraicClosure hα).mpr ⟨hq, fun σ ↦ ?_⟩
  -- Extend `σ` from the countable algebraic closure of `ℚ` in `E` to `E`.
  obtain ⟨ψ, -, hψ⟩ := IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (by rw [mk_complex]; exact aleph0_lt_continuum) (algebraicClosure ℚ E).val.injective
    σ.injective (by simpa using hE)
  rw [← hψ, RingHom.comp_apply]
  simpa using h ψ

/-- Let `E` be an algebraically closed field of characteristic zero with `#E = 𝔠`, such as
`AlgebraicClosure ℚ_[ℓ]`. Then `α ∈ E` is a Weil `q`-number of weight `n` if and only if `1 < q`
and every field isomorphism `ι : E ≃ ℂ` sends `α` to a complex number of absolute value
`q ^ (n / 2)`. -/
theorem isWeilNumber_iff_forall_norm_ringEquiv_eq [IsAlgClosed E] (hE : #E = 𝔠) :
    IsWeilNumber q n α ↔ 1 < q ∧ ∀ ι : E ≃+* ℂ, ‖ι α‖ = q ^ ((n : ℝ) / 2) := by
  refine ⟨fun h ↦ ⟨h.one_lt, fun ι ↦ h.norm_apply_eq ι⟩, fun ⟨hq, h⟩ ↦ ?_⟩
  have hα := (Complex.isAlgebraic_of_forall_norm_ringEquiv_le hE fun ι ↦ (h ι).le).isIntegral
  refine (isWeilNumber_iff_forall_algebraicClosure hα).mpr ⟨hq, fun σ ↦ ?_⟩
  -- Extend `σ` from the countable algebraic closure of `ℚ` in `E` to an isomorphism `E ≃ ℂ`.
  obtain ⟨ψ, hψ⟩ := IsAlgClosed.exists_ringEquiv_extend
    (by rw [hE]; exact aleph0_lt_continuum) (by simp [hE])
    (algebraicClosure ℚ E).val σ (algebraicClosure ℚ E).val.injective σ.injective
  rw [← hψ]
  simpa using h ψ

/-- Let `E` be a field of characteristic zero with `#E ≤ 𝔠`, such as a finite extension of
`ℚ_[ℓ]`, and `1 < q`. Then `α ∈ E` is a Weil `q`-number of weight `n` if and only if it is `ι`-pure
of weight `n` for every field embedding `ι : E → ℂ`. -/
theorem isWeilNumber_iff_forall_isIotaPure (hE : #E ≤ 𝔠) (hq : 1 < q) :
    IsWeilNumber q n α ↔ ∀ ι : E →+* ℂ, IsIotaPure ι q n α := by
  simp only [isWeilNumber_iff_forall_norm_apply_eq_of_cardinalMk_le hE, hq, true_and,
    isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hq) hq.ne']

/-- Let `E` be an algebraically closed field of characteristic zero with `#E = 𝔠`, such as
`AlgebraicClosure ℚ_[ℓ]`, and `1 < q`. Then `α ∈ E` is a Weil `q`-number of weight `n` if and
only if it is `ι`-pure of weight `n` for every field isomorphism `ι : E ≃ ℂ`. -/
theorem isWeilNumber_iff_forall_ringEquiv_isIotaPure [IsAlgClosed E] (hE : #E = 𝔠)
    (hq : 1 < q) : IsWeilNumber q n α ↔ ∀ ι : E ≃+* ℂ, IsIotaPure (ι : E →+* ℂ) q n α := by
  simp only [isWeilNumber_iff_forall_norm_ringEquiv_eq hE, hq, true_and,
    isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hq) hq.ne', RingHom.coe_coe]

/-! ### Pure endomorphisms -/

section Pure

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {F : Module.End K V} (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra ℚ Ω]

/-- Let `Ω` be an algebraically closed field over `K` with `#Ω ≤ 𝔠`, and `1 < q`. An endomorphism
`F` of a finite-dimensional `K`-vector space is pure of weight `n` relative to `q` if and only if,
for every field embedding `ι : Ω → ℂ`, every characteristic root of `F` in `Ω` is `ι`-pure of
weight `n`. -/
theorem isPure_iff_forall_isIotaPure (hΩ : #Ω ≤ 𝔠) (hq : 1 < q) :
    IsPure q n F ↔ ∀ ι : Ω →+* ℂ, ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure ι q n μ := by
  rw [isPure_iff_forall_mem_aroots Ω]
  simp only [isWeilNumber_iff_forall_isIotaPure hΩ hq]
  exact ⟨fun h ι μ hμ ↦ h μ hμ ι, fun h μ hμ ι ↦ h ι μ hμ⟩

/-- Let `Ω` be an algebraically closed field over `K` with `#Ω = 𝔠`, such as an algebraic
closure of a finite extension `K` of `ℚ_[ℓ]`, and `1 < q`. An endomorphism `F` of a
finite-dimensional `K`-vector space is pure of weight `n` relative to `q` if and only if, for every
field isomorphism `ι : Ω ≃ ℂ`, every characteristic root of `F` in `Ω` is `ι`-pure of weight
`n`. -/
theorem isPure_iff_forall_ringEquiv_isIotaPure (hΩ : #Ω = 𝔠) (hq : 1 < q) :
    IsPure q n F ↔
      ∀ ι : Ω ≃+* ℂ, ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure (ι : Ω →+* ℂ) q n μ := by
  rw [isPure_iff_forall_mem_aroots Ω]
  simp only [isWeilNumber_iff_forall_ringEquiv_isIotaPure hΩ hq]
  exact ⟨fun h ι μ hμ ↦ h μ hμ ι, fun h μ hμ ι ↦ h ι μ hμ⟩

end Pure

end TauCeti
