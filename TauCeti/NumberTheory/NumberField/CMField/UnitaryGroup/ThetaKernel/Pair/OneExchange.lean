/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Block
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
public import TauCeti.NumberTheory.ThetaLift.Emb.StabilizerDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Multiplier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ChangeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Reduction
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# One exchange for a target with an orthogonal summand

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, `V` a hermitian space with an adelic frame of signs `t` on `b`, and `T₁`, `T₂` hermitian
spaces with index sets `b` and `n`. Let `𝔪 ≠ 𝒪_E` be a conjugation-free modulus, `R = Ô / 𝔪 Ô` its
residues and `χ` a multiplicative character of `R`.

The exchange identity compares a value `A(Φ)` of a function `Φ` on `n × (b ⊕ n)` matrices over `R`
(in use, a multiple of a class sum of theta kernels of `Φ`) with the integral over `G(t)` of the
theta kernel of `(V, T₁ ⊕ T₂)` for the partner `Ψ` of `Φ`. For a function `Ψ'` on `n × b` matrices
that is invariant under right multiplication by `GL_b(R)`, the partner of the row block function
`Φ(x) = χ(det x₂) Ψ'(x₂⁻¹ x₁)` is the product `χ(det y₁) Ψ'(y₂)`, whose kernel is the product of
the kernel of `(V, T₁)` with datum `χ ∘ det` and the kernel of `(V, T₂)` with datum `Ψ'`, up to a
constant of modulus one. So the exchange identity confines `χ` to the pair `(V, T₁)` of equal rank:
`A(Φ) = c ∫ θ₁[χ ∘ det, 1](x, h₁) θ₂[Ψ', P](x, h₂) dμ(x)`, and the integrand is integrable for
every finite measure `μ`, as the first factor decays rapidly.

## Main results

* `TauCeti.WeilData.integrable_modKernel_mul_modKernel`: the product of a kernel whose datum is
  supported on left invertible matrices and any kernel of the same source is integrable for every
  finite measure.
* `TauCeti.WeilData.exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel`: one exchange.
* `TauCeti.WeilData.exists_norm_eq_one_sum_mul_eq_integral_mul_modKernel`: one exchange, summed
  over finitely many points `h₁` with weights.
* `TauCeti.WeilData.integral_mul_modKernel_sum_translates`: against an automorphic function of
  rapid decay and full level, the kernel of the sum of the right translates of a datum by a
  finite set `Γ ⊆ GL_n(Ô / 𝔪 Ô)` has `#Γ` times the period of the kernel of the datum.
* `TauCeti.WeilData.doubleCosetClassSum_modKernel_embStabilizerDatum`: the class sum of the
  kernel of a product datum at the level of a row stabiliser is the class sum at full level of
  the kernel of the row block function, which is the kernel instance of
  `TauCeti.doubleCosetClassSum_embStabilizerDatum`.

## References

Adapted from `New.Rows.hasLeftInv_of_isUnit_det_toRows₁`, `New.Rows.areMatched_det_mul`,
`New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul`,
`New.Rows.mul_stdClassSum_eq_integral_mul_modKernel`,
`New.Rows.integral_mul_modKernel_translate_right`, `New.Rows.integral_mul_modKernel_sum_translates`,
`New.Rows.modKernelStdSpace_stdEmbFin_mul` and `New.Rows.stdClassSum_rowStabilizer_eq` in
`src/New/OneLift/ComparisonOperator/OneExchange.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There `T₁` is the standard
definite space, the value `A(Φ)` is `c` times the class sum of a function of `Φ`, the integral is
over the automorphic quotient, the class sum over `h₁` is taken at full level, and the theta
functionals are fixed by the spaces, so that the constant of the product law is `1`. Here `T₁`
is any space, `A` any function, `μ` any finite measure, the sum over `h₁` any finite weighted sum,
and the theta functionals are arbitrary, which gives a constant of modulus one. The translates
and the row stabiliser are stated for any automorphic function, any source space and any
bi-invariant measure; the row stabiliser identity is deduced from the abstract class sum identity
on Tau Ceti instead of a tower of class sums.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing Kronecker

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)]

section Integrable

variable {b n n' : Type*} [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {t : b → ℤˣ} {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E t}
  {T : FramedHermitianSpace E s} {T' : FramedHermitianSpace E s'}
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure μ]

/-- **Products of kernels are integrable.** Let `θ`, `θ'` be bounded forms invariant under the
rational vectors of `Hom(V, T)` and `Hom(V, T')`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus and `Ψ` a
function on `n × b` matrices over `Ô / 𝔪 Ô` supported on matrices with a left inverse. Then
`x ↦ θ_{a,b}[Ψ, P](x, h) · θ'_{a,b'}[Ψ', P'](x, h')` is integrable for every finite measure. -/
theorem integrable_modKernel_mul_modKernel (a b₁ b₂ : normOneAutomorphicCharacters E)
    {θ : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    {θ' : W.spaceOfData (pairSigns s' t) →L[ℂ] ℂ}
    (hθ' : IsLatticeInvariant (V.hom T').rationalVectors θ') {𝔪 : Modulus E}
    (h𝔪 : 𝔪.IsConjFree) (h𝔪_ne : 𝔪.support.Nonempty)
    {Ψ : (n × b → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix b n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1)
    (Ψ' : (n' × b → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (P' : MvPolynomial (InfinitePlace E × n' × b) ℂ)
    (h : adelicUnitaryGroup E s) (h' : adelicUnitaryGroup E s') :
    Integrable (fun x ↦ W.modKernel a b₁ h₄ h₇ θ h𝔪 Ψ P (x, h) *
      W.modKernel a b₂ h₄ h₇ θ' h𝔪 Ψ' P' (x, h')) μ := by
  have h_rapid := (W.hasRapidDecay_modKernel h₄ h₇ a b₁ hθ h𝔪 h𝔪_ne hΨ P h).mul
    (W.hasModerateGrowth_modKernel a b₂ h₄ h₇ hθ' h𝔪 Ψ' P' h')
  obtain ⟨C, hC⟩ := (FramedHermitianSpace.hasRapidDecay_iff V).1 h_rapid 0
  refine .of_bound (((W.isAutomorphicFunction_modKernel a b₁ h₄ h₇ hθ h𝔪 Ψ P h).continuous.mul
    (W.isAutomorphicFunction_modKernel a b₂ h₄ h₇ hθ' h𝔪 Ψ' P' h').continuous).aestronglyMeasurable)
    C (.of_forall fun x ↦ ?_)
  simpa only [pow_zero, mul_one, Pi.mul_apply] using hC x

end Integrable

section OneExchange

variable {b n : Type*} [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {t : b → ℤˣ} {s₁ : b → ℤˣ} {s₂ : n → ℤˣ} {V : FramedHermitianSpace E t}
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
  (a b₁ b₂ : normOneAutomorphicCharacters E) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  (h𝔪_ne : 𝔪.support.Nonempty)
  (χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ)
  {Ψ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  (hΨ : ∀ (y : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (γ : GL b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)), Ψ (y * γ.val) = Ψ y)
  (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (h₂ : adelicUnitaryGroup E s₂)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (μ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure μ]

include hθ hθ₁ hθ₂ h𝔪_ne hΨ

/-- **One exchange.** Let `θ`, `θ₁`, `θ₂` be theta functionals of `Hom(V, T₁ ⊕ T₂)`,
`Hom(V, T₁)`, `Hom(V, T₂)`, `𝔪 ≠ 𝒪_E` a conjugation-free modulus, `χ` a character of
`R = Ô / 𝔪 Ô` and `Ψ` a function on `n × b` matrices over `R` invariant under right
multiplication by `GL_b(R)`. There is `c` of modulus one with the following property. Let `A`
assign a number to each function `Φ` on `n × (b ⊕ n)` matrices over `R`, such that
`A(Φ) = ∫ θ_{a, b₁ b₂}[Ψ₀, P](x, diag(h₁, h₂)) dμ(x)` for all partners `Φ`, `Ψ₀` for `χ⁻¹`. Then
`x ↦ θ₁_{a,b₁}[χ ∘ det, 1](x, h₁) θ₂_{a,b₂}[Ψ, P](x, h₂)` is integrable, and `A` at
`Φ(x) = χ(det x₂) Ψ(x₂⁻¹ x₁)` is `c` times its integral. -/
theorem exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (h₁ : adelicUnitaryGroup E s₁)
      (A : (Matrix n (b ⊕ n) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) → ℂ),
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
  refine ⟨c, hc, fun h₁ A hA ↦ ⟨?_, ?_⟩⟩
  · -- The datum `χ ∘ det` is supported on invertible matrices.
    refine W.integrable_modKernel_mul_modKernel h₄ h₇ μ a b₁ b₂ hθ₁.isLatticeInvariant
      hθ₂.isLatticeInvariant h𝔪 h𝔪_ne (fun y hy ↦ ?_) _ 1 P h₁ h₂
    have h_det : IsUnit (of (Function.curry y)).det := by
      by_contra h_det
      exact hy (χ.map_nonunit h_det)
    exact ⟨(of (Function.curry y))⁻¹, nonsing_inv_mul _ h_det⟩
  · -- The partner of the row block function is a product, whose kernel is a product.
    rw [hA _ _ (Subring.areMatrixPartners_top_blockRowFunction_of_mul_right χ hΨ),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    -- The two blocks of rows of `of (curry r)` are `of (curry (r ∘ Prod.map Sum.inl id))` and
    -- `of (curry (r ∘ Prod.map Sum.inr id))`, entry by entry.
    change W.modKernel a (b₁ * b₂) h₄ h₇ θ h𝔪 (fun r ↦ χ (of (Function.curry
      (r ∘ Prod.map Sum.inl id))).det * Ψ (of (Function.curry (r ∘ Prod.map Sum.inr id)))) _ _ = _
    simpa only [map_one, one_mul, mul_assoc] using
      hker a b₁ b₂ 𝔪 h𝔪 (fun r ↦ χ (of (Function.curry r)).det)
        (fun r ↦ Ψ (of (Function.curry r))) 1 P x h₁ h₂

/-- **One exchange, summed.** With `θ`, `θ₁`, `θ₂`, `χ` and `Ψ` as in
`exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel`, there is `c` of modulus one with
the following property. Let `h₁ i` be points of `G(s₁)` with weights `w i` for `i` in a finite set
`S`, and `F` a function on `G(t)` with `F(x) = Σ_i w i θ₁_{a,b₁}[χ ∘ det, 1](x, h₁ i)`. Let `A i`
satisfy the exchange identity at `h₁ i` for all partners. Then
`Σ_i w i A i (Φ) = c ∫ F(x) θ₂_{a,b₂}[Ψ, P](x, h₂) dμ(x)` for `Φ(x) = χ(det x₂) Ψ(x₂⁻¹ x₁)`. -/
theorem exists_norm_eq_one_sum_mul_eq_integral_mul_modKernel :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ {ι : Type*} (S : Finset ι) (w : ι → ℂ)
      (h₁ : ι → adelicUnitaryGroup E s₁) (F : adelicUnitaryGroup E t → ℂ)
      (A : ι → (Matrix n (b ⊕ n) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) → ℂ),
      (∀ x, ∑ i ∈ S, w i * W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
          (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁ i) = F x) →
      (∀ i, ∀ Φ₀ Ψ₀, (⊤ : Subring _).AreMatrixPartners (χ⁻¹.domRestrict ⊤) Φ₀ Ψ₀ →
        A i Φ₀ = ∫ x, W.modKernel a (b₁ * b₂) h₄ h₇ θ h𝔪 (fun r ↦ Ψ₀ (of (Function.curry r)))
          (MvPolynomial.rename (Prod.map id (Prod.map Sum.inr id)) P)
          (x, sumHom E s₁ s₂ (h₁ i, h₂)) ∂μ) →
      ∑ i ∈ S, w i * A i (blockRowFunction χ Ψ) =
        c * ∫ x, F x * W.modKernel a b₂ h₄ h₇ θ₂ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂)
          ∂μ := by
  obtain ⟨c, hc, hone⟩ := W.exists_norm_eq_one_integrable_and_eq_integral_mul_modKernel h₄ h₇ hθ hθ₁
    hθ₂ a b₁ b₂ h𝔪 h𝔪_ne χ hΨ P h₂ μ
  refine ⟨c, hc, fun {ι} S w h₁ F A hF hA ↦ ?_⟩
  -- Each term is one exchange, and the finite sum commutes with the integral.
  set k₁ : ι → adelicUnitaryGroup E t → ℂ := fun i x ↦ W.modKernel a b₁ h₄ h₇ θ₁ h𝔪
    (fun r ↦ χ (of (Function.curry r)).det) 1 (x, h₁ i)
  set k₂ : adelicUnitaryGroup E t → ℂ := fun x ↦ W.modKernel a b₂ h₄ h₇ θ₂ h𝔪
    (fun r ↦ Ψ (of (Function.curry r))) P (x, h₂)
  have h_one i := hone (h₁ i) (A i) (hA i)
  have hF' (x : adelicUnitaryGroup E t) : ∑ i ∈ S, w i * k₁ i x = F x := hF x
  calc ∑ i ∈ S, w i * A i (blockRowFunction χ Ψ)
      = ∑ i ∈ S, c * ∫ x, w i * (k₁ i x * k₂ x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(h_one i).2, integral_const_mul]
        ring
    _ = c * ∫ x, ∑ i ∈ S, w i * (k₁ i x * k₂ x) ∂μ := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦ (h_one i).1.const_mul (w i)]
    _ = c * ∫ x, F x * k₂ x ∂μ := by
        simp_rw [← hF', Finset.sum_mul, mul_assoc]

end OneExchange

section Translates

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {F : adelicUnitaryGroup E s → ℂ}
  (hF : S.IsAutomorphicFunction F)
  (hF_level : ∀ k ∈ integralAdelicUnitaryGroup E n, ∀ x, F (x * ofFinite E s k) = F x)
  (hb : ∀ k ∈ integralAdelicUnitaryGroup E n, (b.val (det E s (ofFinite E s k)) : ℂ) = 1)

include hθ hF hF_level hb

/-- **Translating the datum by `GL_n(Ô / 𝔪 Ô)` does not change the period against a function of
full level.** Let `F` be automorphic on `G(s)` and right invariant under `K₀`, and let `b` be
trivial on the determinants of `K₀`. For `γ ∈ GL_n(Ô / 𝔪 Ô)` the integral over `Γ_S \ G(s)` of
`F(x) θ_{a,b}[Ψ(· γ), P](x, h)` is that of `F(x) θ_{a,b}[Ψ, P](x, h)`. -/
theorem integral_mul_modKernel_mul_right_eq
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s')
    (γ : GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) :
    ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪
        (fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ r)) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ =
      ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (x, h) ∂S.rationalPoints.cutoffMeasure μ := by
  -- `γ` is the reduction of an integral point `k`, and the datum moved by `γ` is the kernel
  -- moved by `k`.
  obtain ⟨⟨k, hk⟩, rfl⟩ :=
    integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪) γ
  have h_move (x : adelicUnitaryGroup E s) :
      F x * W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ
          ((integralAdelicUnitaryReduction E n 𝔪.finitePart ⟨k, hk⟩ : GL n _) : Matrix n n _)ᵀ) *ᵥ
            r)) P (x, h) =
        F (x * ofFinite E s k) * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (x * ofFinite E s k, h) := by
    have h_point : ((x * ofFinite E s k, h) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
        (x, h) * (ofFinite E s k, 1) := by
      rw [Prod.mk_mul_mk, mul_one]
    rw [hF_level k hk, h_point, W.modKernel_mul_ofFinite_left a b h₄ h₇ h𝔪 θ hk, hb k hk,
      inv_one, one_smul]
  simp_rw [h_move]
  refine S.rationalPoints.integral_cutoffMeasure_mul_right _
    (hF.continuous.mul
      (W.isAutomorphicFunction_modKernel a b h₄ h₇ hθ h𝔪 Ψ P h).continuous).measurable
    fun γ x ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, hF.rationalPoint_mul γ.property,
    (W.isAutomorphicFunction_modKernel a b h₄ h₇ hθ h𝔪 Ψ P h).rationalPoint_mul γ.property]

/-- **The sum of the translates of a datum.** Let `F` be automorphic, of rapid decay and of full
level `K₀` on `G(s)`, and `b` trivial on the determinants of `K₀`. Let `𝔫` be a conjugation-free
modulus with `𝔫 Ô ⊆ 𝔪 Ô`, `Γ` a finite set of elements of `GL_n(Ô / 𝔪 Ô)` and `Ψ` a function of
residues modulo `𝔪`. The period of `F` against the kernel modulo `𝔫` of `x ↦ Σ_{γ ∈ Γ} Ψ(x₀ γ)`,
with `x₀` the reduction of `x` modulo `𝔪`, is `#Γ` times its period against the kernel of `Ψ`. -/
theorem integral_mul_modKernel_sum_translates [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (hF_rapid : S.HasRapidDecay F) {𝔫 : Modulus E} (h𝔫 : 𝔫.IsConjFree)
    (h_le : 𝔫.finitePart ≤ 𝔪.finitePart)
    (Γ : Finset (GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)))
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s') :
    ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔫 (fun r ↦ ∑ γ ∈ Γ,
        Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r))) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ =
      Γ.card * ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ := by
  -- Each translate is integrable against `F`, as `F` decays rapidly.
  have h_int (γ : GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) :
      Integrable (fun x ↦ F x * W.modKernel a b h₄ h₇ θ h𝔪
        (fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ r)) P (x, h))
        (S.rationalPoints.cutoffMeasure μ) := by
    obtain ⟨C, hC⟩ := (FramedHermitianSpace.hasRapidDecay_iff S).1
      (hF_rapid.mul (W.hasModerateGrowth_modKernel a b h₄ h₇ hθ h𝔪 _ P h)) 0
    refine .of_bound (hF.continuous.mul
      (W.isAutomorphicFunction_modKernel a b h₄ h₇ hθ h𝔪 _ P h).continuous).aestronglyMeasurable
      C (.of_forall fun x ↦ ?_)
    simpa only [pow_zero, mul_one, Pi.mul_apply] using hC x
  -- The kernel modulo `𝔫` of the sum is the sum of the kernels modulo `𝔪` of the translates.
  have h_sum (x : adelicUnitaryGroup E s) :
      W.modKernel a b h₄ h₇ θ h𝔫 (fun r ↦ ∑ γ ∈ Γ,
          Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ
            (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r))) P (x, h) =
        ∑ γ ∈ Γ, W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ r)) P (x, h) := by
    have h_fun : (fun r ↦ ∑ γ ∈ Γ, Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r))) =
        ∑ γ ∈ Γ, (1 : ℂ) • fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r)) := by
      ext r
      simp [Finset.sum_apply]
    rw [h_fun, modKernel_sum_smul_left]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [one_mul]
    exact W.modKernel_factor a b h₄ h₇ θ h𝔫 h_le
      (fun r ↦ Ψ (((1 : Matrix n' n' _) ⊗ₖ (γ : Matrix n n _)ᵀ) *ᵥ r)) P (x, h)
  simp_rw [h_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun γ _ ↦ h_int γ]
  simp_rw [W.integral_mul_modKernel_mul_right_eq h₄ h₇ a b hθ h𝔪 μ hF hF_level hb]
  rw [Finset.sum_const, nsmul_eq_mul]

end Translates

section RowStabilizer

variable {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
  {s : c ⊕ m → ℤˣ} {s' : m → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ}
  (ha : ∀ k (hk : k ∈ integralAdelicUnitaryGroup E m),
    (a.val (det E s' (ofFinite E s' k)) : ℂ) =
      χ ((integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩ : GL m _) : Matrix m m _).det)

include ha

/-- **Right translation of the kernel by `K₀` is the twisted translation of the datum.** If
`a(det k) = χ(det [k])` for `k ∈ K₀`, with `[k]` the reduction of `k` modulo `𝔪 Ô`, then for a
function `Ψ` of `m × (c ⊕ m)` matrices over `Ô / 𝔪 Ô` the kernel at `(g, k′ k)` is the kernel at
`(g, k′)` of `x ↦ χ(det [k]) Ψ([k]⁻¹ x)`. -/
theorem modKernel_ofFinite_mul_eq_detTranslation {k : finiteAdelicUnitaryGroup E m}
    (hk : k ∈ integralAdelicUnitaryGroup E m)
    (Ψ : Matrix m (c ⊕ m) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × m × (c ⊕ m)) ℂ) (g : adelicUnitaryGroup E s)
    (k' : finiteAdelicUnitaryGroup E m) :
    W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (g, ofFinite E s' (k' * k)) =
      W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ detTranslation χ
        (integralAdelicUnitaryReduction E m 𝔪.finitePart ⟨k, hk⟩) Ψ (of (Function.curry r))) P
        (g, ofFinite E s' k') := by
  have h_point : ((g, ofFinite E s' (k' * k)) :
      adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
        (g, ofFinite E s' k') * (1, ofFinite E s' k) := by
    rw [Prod.mk_mul_mk, mul_one, map_mul]
  rw [h_point, W.modKernel_mul_ofFinite_right a b h₄ h₇ h𝔪 θ hk, ha k hk]
  congr 1
  ext r
  rw [Pi.smul_apply, smul_eq_mul, detTranslation_apply, of_curry_kronecker_one_mulVec]

/-- **Class sums of kernels at the level of a row stabiliser.** Let `H = embRowStabilizer φ w e`
have finite index in `GL_m(Ô / 𝔪 Ô)`, let `F` be invariant under left multiplication by `H`, let
`a(det k) = χ(det [k])` for `k ∈ K₀`, and let `Γ_T \ G_f / K₀` be finite. If the kernel of the
product datum `embStabilizerDatum χ φ w e F` at `(g, k′)` is left invariant in `k′` under the
rational points of `T`, its class sum at the level of the elements of `K₀` that reduce into `H` is
the class sum at level `K₀` of the kernel of `x ↦ χ(det x₂) F(x₂⁻¹ x₁)`. -/
theorem doubleCosetClassSum_modKernel_embStabilizerDatum {l r S' : Type*} [Fintype r]
    [DecidableEq r] [CommRing S']
    (φ : integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart →+* S')
    (w : Matrix l m S') (e : r ↪ m) [(embRowStabilizer φ w e).FiniteIndex]
    [Finite (DoubleCoset.Quotient (T.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E m))
      (integralAdelicUnitaryGroup E m))]
    {F : Matrix m c (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix m m _) * y) = F y)
    (P : MvPolynomial (InfinitePlace E × m × (c ⊕ m)) ℂ) (g : adelicUnitaryGroup E s)
    (hΓ : ∀ γ ∈ T.finiteRationalPoints, ∀ k', W.modKernel a b h₄ h₇ θ h𝔪
      (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P (g, ofFinite E s' (γ * k')) =
        W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P
          (g, ofFinite E s' k')) :
    doubleCosetClassSum T.finiteRationalPoints (((embRowStabilizer φ w e).comap
        (integralAdelicUnitaryReduction E m 𝔪.finitePart)).map
          (integralAdelicUnitaryGroup E m).subtype)
        (fun k' ↦ W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ embStabilizerDatum χ φ w e F (of (Function.curry r))) P (g, ofFinite E s' k')) =
      doubleCosetClassSum T.finiteRationalPoints (integralAdelicUnitaryGroup E m)
        (fun k' ↦ W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ blockRowFunction χ F (of (Function.curry r))) P (g, ofFinite E s' k')) := by
  -- The kernel at `(g, ·)` is additive in the datum.
  let Θ : (Matrix m (c ⊕ m) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) →+
      (finiteAdelicUnitaryGroup E m → ℂ) :=
    { toFun Ψ k' := W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P
        (g, ofFinite E s' k')
      map_zero' := funext fun k' ↦ W.modKernel_zero_left a b h₄ h₇ θ h𝔪 P _
      map_add' Ψ Ψ' := funext fun k' ↦ W.modKernel_add_left a b h₄ h₇ θ h𝔪
        (fun r ↦ Ψ (of (Function.curry r))) P (fun r ↦ Ψ' (of (Function.curry r))) _ }
  exact doubleCosetClassSum_embStabilizerDatum
    (integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪)) Θ
    (fun k Ψ k' ↦ W.modKernel_ofFinite_mul_eq_detTranslation h₄ h₇ a b θ h𝔪 ha k.property Ψ P g k')
    hF hΓ

end RowStabilizer

end TauCeti.WeilData
