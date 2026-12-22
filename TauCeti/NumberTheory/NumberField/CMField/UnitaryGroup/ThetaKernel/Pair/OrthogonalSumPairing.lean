/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic

/-!
# Pairing theta kernels of an orthogonal sum for data modulo an ideal

Let `E` be a CM field with Weil data `W`, `V₁`, `V₂`, `T` hermitian spaces with adelic frames, `𝔪` a
conjugation-free modulus different from `𝒪_E`, `R_𝔪 = Ô / 𝔪 Ô`, and `Ψ` a function on matrices over
`R_𝔪`. Let `f₁`, `f₂` decay rapidly on the adelic unitary groups of `V₁` and `V₂`.

For the pair `(V₁ ⊕ V₂, T)`, let `Ψ` be supported on matrices whose transpose has a left inverse,
and for a Fock vector `v` let `J(v)` be the integral of

  `f₁(g₁) f₂(g₂) θ_{a,b}(v ⊗ (lift Ψ · vac); diag(g₁, g₂), h)`

over the three groups, for finite measures. The integrand is bounded by a multiple of one moment of
`v`. So `J` is defined on vectors with finite moments, and `|J(v) - J(w)| ≤ D M_N(v - w)`. This is
the estimate under which a relation between such integrals passes from polynomial vectors to all
vectors with finite moments (`TauCeti.Fock.exists_eq_mul_of_forall_polyVector`).

## Main results

* `TauCeti.WeilData.isTargetBounded_modDatum_of_transpose`,
  `TauCeti.WeilData.isTargetBounded_swap_modDatum`: a datum modulo `𝔪 ≠ 𝒪_E` is target-bounded, for
  the kernel of a pair if `Ψ` is supported on matrices whose transpose has a left inverse, and for
  the kernel with the groups exchanged if `Ψ` is supported on matrices with a left inverse.
* `TauCeti.WeilData.exists_norm_mul_mul_pairTheta_modDatum_sumHom_le`: the integrand of `J(v)` is
  bounded by `D M_N(v)`.
* `TauCeti.WeilData.exists_norm_integral_mul_mul_pairTheta_modDatum_sub_le`:
  `|J(v) - J(w)| ≤ D M_N(v - w)`.

## Attribution

Ported from `New.Exchange.exists_upIntegrand_bound` and
`New.Exchange.exists_norm_integral_upIntegrand_sub_le`, and the target bound from
`New.Exchange.integrable_downIntegrand`, in `src/New/Determinant/Exchange/OneSquare.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `Ψ` is a point mass and the integrand
carries a character of `det g₂`, which here is part of `f₂`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  (h𝔪_ne : 𝔪.support.Nonempty)

/-! ### Target-bounded data -/

section TargetBounded

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}

include h𝔪_ne

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices whose transpose has a left inverse and a
Fock vector `v` with finite moments, the datum `v ⊗ (lift Ψ · vac)` is target-bounded: the theta
kernel at `(g, h)` is bounded, uniformly in `h`, by a function of `g` of moderate growth. -/
theorem isTargetBounded_modDatum_of_transpose
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * (of (Function.curry y))ᵀ = 1) (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).IsTargetBounded (W.modDatum h𝔪 Ψ v) := by
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ 0
  refine (ThetaKernel.isTargetBounded_iff _ _).2
    ⟨fun g ↦ C * (Fock.moment M v).toReal * S.height g ^ B, ?_, fun g h ↦ ?_⟩
  · refine S.hasModerateGrowth_iff.2 ⟨‖C * (Fock.moment M v).toReal‖, B, fun g ↦ ?_⟩
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (S.height_pos g).le B)]
  · simpa only [pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply, pow_zero, mul_one]
      using hC v g h (hv.moment_ne_top M)

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices with a left inverse and a Fock vector `v`
with finite moments, the datum `v ⊗ (lift Ψ · vac)` is target-bounded for the kernel with the groups
exchanged: the theta kernel at `(g, h)` is bounded, uniformly in `g`, by a function of `h` of
moderate growth. -/
theorem isTargetBounded_swap_modDatum
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n n' (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * of (Function.curry y) = 1) (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).swap.IsTargetBounded (W.modDatum h𝔪 Ψ v) := by
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ 0
  refine (ThetaKernel.isTargetBounded_iff _ _).2
    ⟨fun h ↦ C * (Fock.moment M v).toReal * T.height h ^ B, ?_, fun h g ↦ ?_⟩
  · refine T.hasModerateGrowth_iff.2 ⟨‖C * (Fock.moment M v).toReal‖, B, fun h ↦ ?_⟩
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (T.height_pos h).le B)]
  · simpa only [ThetaKernel.swap_omega_apply, ThetaKernel.swap_theta, pairThetaKernel_omega,
      pairThetaKernel_theta, pairTheta_apply, pow_zero, mul_one]
      using hC v g h (hv.moment_ne_top M)

end TargetBounded

/-! ### Pairings with functions on the summands -/

section Pairing

variable {n₁ n₂ m : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
  [DecidableEq m] {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {t : m → ℤˣ} {V₁ : FramedHermitianSpace E s₁}
  {V₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t}
  {θ : W.spaceOfData (pairSigns t (Sum.elim s₁ s₂)) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant ((V₁.sum V₂).hom T).rationalVectors θ)
  {Ψ : (m × (n₁ ⊕ n₂) → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
  (hΨ : ∀ y, Ψ y ≠ 0 →
    ∃ L : Matrix m (n₁ ⊕ n₂) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
      L * (of (Function.curry y))ᵀ = 1)
  {f₁ : adelicUnitaryGroup E s₁ → ℂ} {f₂ : adelicUnitaryGroup E s₂ → ℂ}
  (hf₁ : V₁.HasRapidDecay f₁) (hf₂ : V₂.HasRapidDecay f₂)

include h𝔪_ne hθ hΨ hf₁ hf₂

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices whose transpose has a left inverse, and
functions `f₁`, `f₂` of rapid decay on the groups of `V₁`, `V₂`, there are `M` and `D` such that
`|f₁(g₁) f₂(g₂) θ_{a,b}(v ⊗ (lift Ψ · vac); diag(g₁, g₂), h)| ≤ D M_M(v)` for all `g₁`, `g₂`, `h`
and all Fock vectors `v` of finite moment `M_M(v)`. -/
theorem exists_norm_mul_mul_pairTheta_modDatum_sumHom_le :
    ∃ (M : ℕ) (D : ℝ), ∀ v : Fock.FockSpace
        (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂))),
      Fock.moment M v ≠ ⊤ → ∀ g₁ g₂ h, ‖f₁ g₁ * f₂ g₂ * W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂), h)‖ ≤ D * (Fock.moment M v).toReal := by
  obtain ⟨B, M, C, hC⟩ :=
    W.exists_norm_pairTheta_modDatum_mul_height_pow_le_of_transpose h₄ h₇ a b hθ h𝔪 h𝔪_ne hΨ 0
  obtain ⟨D, hD⟩ := hf₁.exists_norm_mul_norm_mul_height_sum_pow_le hf₂ B
  refine ⟨M, |C| * D, fun v hv g₁ g₂ h ↦ ?_⟩
  set g := adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)
  have h_height : 0 ≤ (V₁.sum V₂).height g := (height_pos _ _).le
  have h_kernel : ‖W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖ ≤
      |C| * (Fock.moment M v).toReal * (V₁.sum V₂).height g ^ B := by
    have h_le := hC v g h hv
    rw [pow_zero, mul_one] at h_le
    exact h_le.trans (by gcongr; exact le_abs_self C)
  calc ‖f₁ g₁ * f₂ g₂ * W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v) (g, h)‖
      ≤ ‖f₁ g₁‖ * ‖f₂ g₂‖ * (|C| * (Fock.moment M v).toReal * (V₁.sum V₂).height g ^ B) := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = |C| * (Fock.moment M v).toReal * (‖f₁ g₁‖ * ‖f₂ g₂‖ * (V₁.sum V₂).height g ^ B) := by ring
    _ ≤ |C| * (Fock.moment M v).toReal * D := by
        gcongr
        exact hD g₁ g₂
    _ = |C| * D * (Fock.moment M v).toReal := by ring

/-- For `𝔪 ≠ 𝒪_E`, a function `Ψ` supported on matrices whose transpose has a left inverse, and
functions `f₁`, `f₂` of rapid decay on the groups of `V₁`, `V₂`, let `J(v)` be the integral over the
three groups, for finite measures, of `f₁(g₁) f₂(g₂) θ_{a,b}(v ⊗ (lift Ψ · vac); diag(g₁, g₂), h)`.
There are `M` and `D` with `|J(v) - J(w)| ≤ D M_M(v - w)` for all Fock vectors `v`, `w` with finite
moments. -/
theorem exists_norm_integral_mul_mul_pairTheta_modDatum_sub_le
    [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
    [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    (μ₁ : Measure (adelicUnitaryGroup E s₁)) [IsFiniteMeasure μ₁]
    (μ₂ : Measure (adelicUnitaryGroup E s₂)) [IsFiniteMeasure μ₂]
    (ν : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure ν]
    (hf₁m : AEStronglyMeasurable f₁ μ₁) (hf₂m : AEStronglyMeasurable f₂ μ₂) :
    ∃ (M : ℕ) (D : ℝ), ∀ v w : Fock.FockSpace
        (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂))),
      Fock.HasFiniteMoments v → Fock.HasFiniteMoments w →
      ‖(∫ q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) × adelicUnitaryGroup E t,
            f₁ q.1.1 * f₂ q.1.2 * W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ v)
              (adelicUnitaryGroup.sumHom E s₁ s₂ q.1, q.2) ∂(μ₁.prod μ₂).prod ν) -
          ∫ q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) × adelicUnitaryGroup E t,
            f₁ q.1.1 * f₂ q.1.2 * W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ w)
              (adelicUnitaryGroup.sumHom E s₁ s₂ q.1, q.2) ∂(μ₁.prod μ₂).prod ν‖ ≤
        D * (Fock.moment M (v - w)).toReal := by
  obtain ⟨M, D, hD⟩ := W.exists_norm_mul_mul_pairTheta_modDatum_sumHom_le a b h₄ h₇ h𝔪 h𝔪_ne hθ hΨ
    hf₁ hf₂
  refine ⟨M, D * ((μ₁.prod μ₂).prod ν).real Set.univ, fun v w hv hw ↦ ?_⟩
  have h_int {u : Fock.FockSpace
      (Fock.blockSign (InfinitePlace E) (pairSigns t (Sum.elim s₁ s₂)))}
      (hu : Fock.HasFiniteMoments u) := by
    simpa only [pairThetaKernel_omega, pairThetaKernel_theta, ← pairTheta_apply] using
      (W.isTargetBounded_modDatum_of_transpose a b h₄ h₇ h𝔪 h𝔪_ne hθ hΨ
        hu).integrable_mul_mul_sumHom (ν := ν) hf₁ hf₁m hf₂ hf₂m
  -- The integrand is additive in the Fock vector, so the difference is the integral for `v - w`.
  have h_add := W.modDatum_add_right h𝔪 Ψ (v - w) w
  rw [sub_add_cancel] at h_add
  rw [← integral_sub (h_int hv) (h_int hw), mul_right_comm]
  refine norm_integral_le_of_norm_le_const (.of_forall fun q ↦ ?_)
  rw [h_add, pairTheta_add, mul_add, add_sub_cancel_right]
  exact hD (v - w) ((hv.sub hw).moment_ne_top M) q.1.1 q.1.2 q.2

end Pairing

end TauCeti.WeilData
