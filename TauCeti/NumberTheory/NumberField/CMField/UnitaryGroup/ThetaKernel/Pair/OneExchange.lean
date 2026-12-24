/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ModularIntegral
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Block

/-!
# One exchange for a target with an orthogonal summand

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, `V` a hermitian space with an adelic frame of signs `t` on `b`, and `T₁`, `T₂` hermitian
spaces with index sets `b` and `n`. Let `𝔪 ≠ 𝒪_E` be a conjugation-free modulus, `R = Ô / 𝔪 Ô` its
residues and `χ` a multiplicative character of `R`.

For a function `Ψ` on `n × b` matrices over `R` that is invariant under right multiplication by
`GL_b(R)`, the partner for `χ⁻¹` of the row block function `Φ(x) = χ(det x₂) Ψ(x₂⁻¹ x₁)` is the
product `χ(det y₁) Ψ(y₂)`, whose kernel for `(V, T₁ ⊕ T₂)` is, up to a constant `c` of modulus
one, the product of the kernel of `(V, T₁)` with datum `χ ∘ det` and the kernel of `(V, T₂)` with
datum `Ψ`. The constant depends only on the theta functionals, not on the measure, the
characters, the modulus, the data or the points. So the exchange identity confines
`χ` to the pair `(V, T₁)` of equal rank: let `A` assign a number to each function on
`n × (b ⊕ n)` matrices over `R`, such that `A(Φ₀)` is the integral of the kernel of
`(V, T₁ ⊕ T₂)` with datum `Ψ₀` for every pair of partners `Φ₀`, `Ψ₀` for `χ⁻¹`. Then
`A(Φ) = c ∫ θ₁[χ ∘ det, 1](x, h₁) θ₂[Ψ, P](x, h₂) dμ(x)`, and the integrand is integrable for every
finite measure `μ`, as the first factor decays rapidly.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel`: one exchange.
* `TauCeti.WeilData.exists_norm_eq_one_sum_mul_eq_integral_mul_modKernel`: one exchange, summed
  over finitely many points `h₁` with weights.

## References

Adapted from `New.Rows.hasLeftInv_of_isUnit_det_toRows₁`,
`New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul` and
`New.Rows.mul_stdClassSum_eq_integral_mul_modKernel` in
`src/New/OneLift/ComparisonOperator/OneExchange.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There `T₁` is the standard
definite space, the value `A(Φ)` is `c` times the class sum of a function of `Φ`, the integral is
over the automorphic quotient, the class sum over `h₁` is taken at full level, and the theta
functionals are fixed by the spaces, so that the constant of the product law is `1`. Here `T₁` is
any space, `A` any function that satisfies the exchange identity for all partners, `μ` any finite
measure, the sum over `h₁` any finite weighted sum, and the theta functionals are arbitrary, which
gives a constant of modulus one.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {b n : Type*} [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] {t : b → ℤˣ} {s₁ : b → ℤˣ} {s₂ : n → ℤˣ} {V : FramedHermitianSpace E t}
  {T₁ : FramedHermitianSpace E s₁} {T₂ : FramedHermitianSpace E s₂}
  {ν : Measure ((((b ⊕ n) × b → InfiniteAdeleRing E) × ((b ⊕ n) × b → 𝔸ᶠ[E])) ⧸
    (V.hom (T₁.sum T₂)).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns (Sum.elim s₁ s₂) t) →L[ℂ] ℂ}
  (hθ : IsThetaFunctional (V.hom (T₁.sum T₂)).rationalVectors ν θ)
  {ν₁ : Measure (((b × b → InfiniteAdeleRing E) × (b × b → 𝔸ᶠ[E])) ⧸
    (V.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  {θ₁ : W.spaceOfData (pairSigns s₁ t) →L[ℂ] ℂ}
  (hθ₁ : IsThetaFunctional (V.hom T₁).rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((n × b → InfiniteAdeleRing E) × (n × b → 𝔸ᶠ[E])) ⧸
    (V.hom T₂).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  {θ₂ : W.spaceOfData (pairSigns s₂ t) →L[ℂ] ℂ}
  (hθ₂ : IsThetaFunctional (V.hom T₂).rationalVectors ν₂ θ₂)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]

include hθ hθ₁ hθ₂

/-- **One exchange.** Let `θ`, `θ₁`, `θ₂` be theta functionals of `Hom(V, T₁ ⊕ T₂)`,
`Hom(V, T₁)`, `Hom(V, T₂)`. There is `c` of modulus one with the following property, for all
finite measures `μ` on `G(t)` and all characters `a`, `b₁`, `b₂`. Let `𝔪 ≠ 𝒪_E` be a
conjugation-free modulus, `χ` a character of `R = Ô / 𝔪 Ô` and `Ψ` a function on `n × b`
matrices over `R` invariant under right multiplication by `GL_b(R)`. Let `A` assign a number to
each function on `n × (b ⊕ n)` matrices over `R`, such that
`A(Φ₀) = ∫ θ_{a, b₁ b₂}[Ψ₀, P](x, diag(h₁, h₂)) dμ(x)` for all partners `Φ₀`, `Ψ₀` for `χ⁻¹`.
Then `x ↦ θ₁_{a,b₁}[χ ∘ det, 1](x, h₁) θ₂_{a,b₂}[Ψ, P](x, h₂)` is integrable, and `A` at
`Φ(x) = χ(det x₂) Ψ(x₂⁻¹ x₁)` is `c` times its integral. -/
theorem exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure μ]
      (a b₁ b₂ : normOneAutomorphicCharacters E) {𝔪 : Modulus E}
      (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ (χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ)
        (Ψ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ),
      (∀ y (γ : GL b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)),
        Ψ (y * γ.val) = Ψ y) →
      ∀ (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (h₁ : adelicUnitaryGroup E s₁)
        (h₂ : adelicUnitaryGroup E s₂)
        (A : (Matrix n (b ⊕ n) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) →
          ℂ),
      (∀ Φ₀ Ψ₀, (⊤ : Subring _).AreMatrixPartners (χ⁻¹.domRestrict ⊤) Φ₀ Ψ₀ →
        A Φ₀ = ∫ x, W.modKernel a (b₁ * b₂) h₄ h₇ θ h𝔪 (fun r ↦ Ψ₀ (of (Function.curry r)))
          (MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P)
          (x, sumHom E s₁ s₂ (h₁, h₂)) ∂μ) →
      Integrable (fun x ↦ W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
          (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁) *
        W.modKernel a b₂ h₄ h₇ θ₂ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂)) μ ∧
      A (blockRowFunction χ Ψ) = c * ∫ x, W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
          (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁) *
        W.modKernel a b₂ h₄ h₇ θ₂ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂) ∂μ := by
  obtain ⟨c, hc, hker⟩ := W.exists_norm_eq_one_modKernel_sum_right h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun μ _ a b₁ b₂ 𝔪 h𝔪 h𝔪_ne χ Ψ hΨ P h₁ h₂ A hA ↦ ⟨?_, ?_⟩⟩
  · -- The datum `χ ∘ det` is supported on invertible matrices.
    exact W.integrable_modKernel_mul_modKernel h₄ h₇ a b₁ hθ₁.isLatticeInvariant
      hθ₂.isLatticeInvariant a b₂ h𝔪 h𝔪_ne h𝔪
      (fun y hy ↦ ⟨_, nonsing_inv_mul _ (MulChar.apply_ne_zero_iff.mp hy)⟩) _ 1 P μ h₁ h₂
  · -- The partner of the row block function is a product, whose kernel is a product.
    rw [hA _ _ (χ.areMatrixPartners_top_blockRowFunction_of_mul_right hΨ),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    -- The two blocks of rows of `of (curry r)` are `of (curry (r ∘ Prod.map Sum.inl id))` and
    -- `of (curry (r ∘ Prod.map Sum.inr id))`, entry by entry.
    change W.modKernel a (b₁ * b₂) h₄ h₇ θ h𝔪 (fun r ↦ χ (of (Function.curry
      (r ∘ Prod.map Sum.inl id))).det * Ψ (of (Function.curry (r ∘ Prod.map Sum.inr id)))) _ _ = _
    simpa only [map_one, one_mul, mul_assoc] using
      hker a b₁ b₂ 𝔪 h𝔪 (fun r ↦ χ (of (Function.curry r)).det)
        (fun r ↦ Ψ (of (Function.curry r))) 1 P x h₁ h₂

/-- **One exchange, summed.** With `θ`, `θ₁`, `θ₂` as in
`exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel`, there is `c` of modulus one with
the following property, for all `μ`, `a`, `b₁`, `b₂`, `𝔪`, `χ` and `Ψ` as there. Let `h₁ i` be
points of `G(s₁)` with weights `w i` for `i` in a finite set `S`, and `F` a function on `G(t)` with
`F(x) = Σ_i w i θ₁_{a,b₁}[χ ∘ det, 1](x, h₁ i)`. Let `A i` satisfy the exchange identity at `h₁ i`
for all partners, for `i ∈ S`. Then `Σ_i w i A i (Φ) = c ∫ F(x) θ₂_{a,b₂}[Ψ, P](x, h₂) dμ(x)` for
`Φ(x) = χ(det x₂) Ψ(x₂⁻¹ x₁)`. -/
theorem exists_norm_eq_one_sum_mul_eq_integral_mul_modKernel :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure μ]
      (a b₁ b₂ : normOneAutomorphicCharacters E) {𝔪 : Modulus E}
      (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ (χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ)
        (Ψ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ),
      (∀ y (γ : GL b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)),
        Ψ (y * γ.val) = Ψ y) →
      ∀ (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (h₂ : adelicUnitaryGroup E s₂) {ι : Type*}
        (S : Finset ι) (w : ι → ℂ) (h₁ : ι → adelicUnitaryGroup E s₁)
        (F : adelicUnitaryGroup E t → ℂ)
        (A : ι →
          (Matrix n (b ⊕ n) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) → ℂ),
      (∀ x, ∑ i ∈ S, w i * W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
          (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁ i) = F x) →
      (∀ i ∈ S, ∀ Φ₀ Ψ₀, (⊤ : Subring _).AreMatrixPartners (χ⁻¹.domRestrict ⊤) Φ₀ Ψ₀ →
        A i Φ₀ = ∫ x, W.modKernel a (b₁ * b₂) h₄ h₇ θ h𝔪 (fun r ↦ Ψ₀ (of (Function.curry r)))
          (MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P)
          (x, sumHom E s₁ s₂ (h₁ i, h₂)) ∂μ) →
      ∑ i ∈ S, w i * A i (blockRowFunction χ Ψ) =
        c * ∫ x, F x * W.modKernel a b₂ h₄ h₇ θ₂ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂)
          ∂μ := by
  obtain ⟨c, hc, hone⟩ :=
    W.exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel h₄ h₇ hθ hθ₁ hθ₂
  refine ⟨c, hc, fun μ _ a b₁ b₂ 𝔪 h𝔪 h𝔪_ne χ Ψ hΨ P h₂ {ι} S w h₁ F A hF hA ↦ ?_⟩
  -- Each term is one exchange, and the finite sum commutes with the integral.
  set k₁ : ι → adelicUnitaryGroup E t → ℂ := fun i x ↦ W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
    (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁ i)
  set k₂ : adelicUnitaryGroup E t → ℂ := fun x ↦ W.modKernel a b₂ h₄ h₇ θ₂ h𝔪
    (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂)
  have h_one i (hi : i ∈ S) :=
    hone μ a b₁ b₂ h𝔪 h𝔪_ne χ Ψ hΨ P (h₁ i) h₂ (A i) (hA i hi)
  have hF' (x : adelicUnitaryGroup E t) : ∑ i ∈ S, w i * k₁ i x = F x := hF x
  calc ∑ i ∈ S, w i * A i (blockRowFunction χ Ψ)
      = ∑ i ∈ S, c * ∫ x, w i * (k₁ i x * k₂ x) ∂μ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(h_one i hi).2, integral_const_mul]
        ring
    _ = c * ∫ x, ∑ i ∈ S, w i * (k₁ i x * k₂ x) ∂μ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i hi ↦ (h_one i hi).1.const_mul (w i)]
    _ = c * ∫ x, F x * k₂ x ∂μ := by
        simp_rw [← hF', Finset.sum_mul, mul_assoc]

end TauCeti.WeilData
