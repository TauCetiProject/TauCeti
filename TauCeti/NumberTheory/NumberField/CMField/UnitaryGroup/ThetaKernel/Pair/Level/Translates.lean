/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ModularIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ChangeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Reduction
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Translates of the datum of a kernel against functions of full level

Let `E` be a CM field with Weil data, `S` and `T` hermitian spaces with adelic frames of signs `s`
on `n` and `s′` on `n′`, `𝔪` a conjugation-free modulus and `θ_{a,b}[Ψ, P]` the kernel modulo `𝔪`
of a function `Ψ` of `n′ × n` matrices over `Ô / 𝔪 Ô` (`TauCeti.WeilData.modKernel`, with the
datum `r ↦ Ψ (of (curry r))`). Let `F` be
an automorphic function on `G(s)`, right invariant under `K₀ = U(s)(Ô)`, with `b` trivial on the
determinants of `K₀`. For `γ ∈ GL_n(Ô / 𝔪 Ô)` the datum `x ↦ Ψ(x γ)` is the right translate of the
kernel by a lift of `γ` to `K₀`, which moves to `F`. So over `Γ_S \ G(s)` the periods of `F`
against the kernels of `Ψ` and of its translate agree, and summing over a finite set `Γ` of
translates multiplies the period by `#Γ`.

## Main results

* `TauCeti.WeilData.integral_mul_modKernel_mul_right_eq`: translating the datum by
  `γ ∈ GL_n(Ô / 𝔪 Ô)`, `Ψ ↦ Ψ(· γ)`, does not change the period against `F`.
* `TauCeti.WeilData.integral_mul_modKernel_sum_translates`: for `F` of rapid decay, the period of
  `F` against the kernel modulo `𝔫 ⊆ 𝔪` of `x ↦ Σ_{γ ∈ Γ} Ψ(x₀ γ)` is `#Γ` times its period against
  the kernel of `Ψ`.

## References

Adapted from `New.Rows.integral_mul_modKernel_translate_right` and
`New.Rows.integral_mul_modKernel_sum_translates` in
`src/New/OneLift/ComparisonOperator/OneExchange.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There `S` is the standard space
and the quotient measure is fixed; here the period is over `Γ_S \ G(s)` for the cutoff measure of
any right invariant measure, and the equivariance is that of the theta lift
(`TauCeti.FramedHermitianSpace.ThetaKernel.lift_omega_comp_mul_right`).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E s'} (a b : normOneAutomorphicCharacters E)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
  (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
  {F : adelicUnitaryGroup E s → ℂ} (hF : S.IsAutomorphicFunction F)
  (hF_level : ∀ k ∈ integralAdelicUnitaryGroup E n, ∀ x, F (x * ofFinite E s k) = F x)
  (hb : ∀ k ∈ integralAdelicUnitaryGroup E n, (b.val (det E s (ofFinite E s k)) : ℂ) = 1)

include hθ hF hF_level hb

/-- **Translating the datum by `GL_n(Ô / 𝔪 Ô)` does not change the period against a function of
full level.** Let `F` be automorphic on `G(s)` and right invariant under `K₀`, and let `b` be
trivial on the determinants of `K₀`. For `γ ∈ GL_n(Ô / 𝔪 Ô)` the integral over `Γ_S \ G(s)` of
`F(x) θ_{a,b}[Ψ(· γ), P](x, h)` is that of `F(x) θ_{a,b}[Ψ, P](x, h)`. -/
theorem integral_mul_modKernel_mul_right_eq
    (Ψ : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s')
    (γ : GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) :
    ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r) * γ.val)) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ =
      ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ := by
  -- `γ` is the reduction of an integral point `k`; the lift moves `(k, 1)` from the datum to `F`.
  obtain ⟨⟨k, hk⟩, rfl⟩ :=
    integralAdelicUnitaryReduction_surjective (Modulus.isConjFree_iff.1 h𝔪) γ
  have h_lift := (W.pairThetaKernel a b h₄ h₇ hθ).lift_omega_comp_mul_right
    hF.continuous.measurable (fun _ hγ g ↦ hF.rationalPoint_mul hγ g)
    (W.modDatum (ε := pairSigns s' s) h𝔪 (fun r ↦ Ψ (of (Function.curry r)))
      (Fock.polyVector _ P)) (ofFinite E s k) 1 h (μ := μ)
  simp only [FramedHermitianSpace.ThetaKernel.lift_def, pairThetaKernel_theta,
    pairThetaKernel_omega, mul_one, hF_level k hk,
    W.pairWeilRep_ofFinite_left_modDatum a b h₄ h₇ h𝔪 hk, hb k hk, inv_one, one_smul,
    of_curry_one_kronecker_transpose_mulVec] at h_lift
  simpa only [modKernel_apply, pairTheta_apply, mul_comm (F _)] using h_lift

/-- **The sum of the translates of a datum.** Let `F` be automorphic, of rapid decay and of full
level `K₀` on `G(s)`, and `b` trivial on the determinants of `K₀`. Let `𝔫` be a conjugation-free
modulus with `𝔫 Ô ⊆ 𝔪 Ô`, `Γ` a finite set of elements of `GL_n(Ô / 𝔪 Ô)` and `Ψ` a function of
residues modulo `𝔪`. The period of `F` against the kernel modulo `𝔫` of `x ↦ Σ_{γ ∈ Γ} Ψ(x₀ γ)`,
with `x₀` the reduction of `x` modulo `𝔪`, is `#Γ` times its period against the kernel of `Ψ`. -/
theorem integral_mul_modKernel_sum_translates [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (hF_rapid : S.HasRapidDecay F) {𝔫 : Modulus E} (h𝔫 : 𝔫.IsConjFree)
    (h_le : 𝔫.finitePart ≤ 𝔪.finitePart)
    (Γ : Finset (GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)))
    (Ψ : Matrix n' n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : adelicUnitaryGroup E s') :
    ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔫 (fun r ↦ ∑ γ ∈ Γ, Ψ (of (Function.curry
        (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r)) * γ.val)) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ =
      Γ.card * ∫ x, F x * W.modKernel a b h₄ h₇ θ h𝔪 (fun r ↦ Ψ (of (Function.curry r))) P (x, h)
        ∂S.rationalPoints.cutoffMeasure μ := by
  -- The kernel modulo `𝔫` of the sum is the sum of the kernels modulo `𝔪` of the translates.
  have h_sum (x : adelicUnitaryGroup E s) :
      W.modKernel a b h₄ h₇ θ h𝔫 (fun r ↦ ∑ γ ∈ Γ, Ψ (of (Function.curry
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r)) * γ.val)) P (x, h) =
        ∑ γ ∈ Γ, W.modKernel a b h₄ h₇ θ h𝔪
          (fun r ↦ Ψ (of (Function.curry r) * γ.val)) P (x, h) := by
    have h_fun : (fun r ↦ ∑ γ ∈ Γ, Ψ (of (Function.curry
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r)) * γ.val)) =
        ∑ γ ∈ Γ, (1 : ℂ) • fun r ↦ Ψ (of (Function.curry
          (Ideal.Quotient.factor (completedIdeal_mono E h_le) ∘ r)) * γ.val) := by
      ext r
      simp [Finset.sum_apply]
    rw [h_fun, modKernel_sum_smul_left]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [one_mul]
    exact W.modKernel_factor a b h₄ h₇ θ h𝔫 h_le
      (fun r ↦ Ψ (of (Function.curry r) * γ.val)) P (x, h)
  -- Each translate is integrable against `F`, as `F` decays rapidly.
  simp_rw [h_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun γ _ ↦ W.integrable_mul_modKernel h₄ h₇ a b hθ h𝔪 _ hF_rapid
    hF.continuous.aestronglyMeasurable _ P h]
  simp_rw [W.integral_mul_modKernel_mul_right_eq h₄ h₇ a b hθ h𝔪 μ hF hF_level hb]
  rw [Finset.sum_const, nsmul_eq_mul]

end TauCeti.WeilData
