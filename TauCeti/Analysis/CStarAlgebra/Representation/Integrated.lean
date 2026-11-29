/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.L1.Completion
public import TauCeti.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Vector-valued integration along Hilbert-space representations

Let `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` be a (possibly degenerate) Hilbert-space `⋆`-representation of a
possibly nonunital C⋆-algebra `A`. Because `π` is automatically norm-continuous and contractive,
vector evaluation `a ↦ π a w` commutes with Bochner integration
(`NonUnitalStarAlgHom.integral_apply_apply`).

Given a topological measurable space `X` with `[OpensMeasurableSpace X]`, a measure `μ` finite on
compacts, and a strongly continuous uniformly bounded operator family `U : X → H →L[ℂ] H`, every
compactly supported continuous function `f : C_c(X, A)` integrates pointwise in `H` to a bounded
linear operator

`π.integratedOperator U hU hbdd μ f v = ∫ x, π (f x) (U x v) ∂μ`,

with `‖π.integratedOperator U hU hbdd μ f‖ ≤ C * ∫ x, ‖f x‖ ∂μ` whenever `‖U x‖ ≤ C` for all `x`.
Integrating in `H` rather than `H →L[ℂ] H` requires only strong continuity of `U` and needs no
group structure on `X`, no covariance or multiplicativity of `U`, and no separability, second
countability, or σ-finiteness. On a topological group with a left-invariant measure finite on
compacts, compact-support Fubini and left-translation invariance turn a convolution-type integral
`h s = ∫ r, F r (r⁻¹ * s) ∂μ` satisfying `π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)`
into the operator product of the integrated forms of `f` and `g`
(`NonUnitalStarAlgHom.integratedOperator_eq_mul`), still without σ-finiteness. Both untwisted
(`CovariantRepresentation.integratedOperator`) and cocycle-twisted
(`CentralCovariantPair.integratedOperator`) covariant integrated forms specialize this
construction.

On any measurable space `[MeasurableSpace X]`, any uniformly bounded operator family `U` whose
orbits `x ↦ U x v` are `AEStronglyMeasurable` on every finite-measure measurable restriction
`μ.restrict s` induces the bounded linear operator
`NonUnitalStarAlgHom.integratedOperatorBochnerL1OfAEStronglyMeasurable` on Bochner `Lp A 1 μ`
and the existence estimate `NonUnitalStarAlgHom.exists_integratedOperator_of_aestronglyMeasurable`.
On an `R₁` Borel space `[R1Space X] [BorelSpace X]` with an inner-regular measure
`[μ.InnerRegularCompactLTTop]`, every strongly continuous family satisfies this finite-measure
orbit measurability condition, giving `NonUnitalStarAlgHom.integratedOperatorBochnerL1` and
`NonUnitalStarAlgHom.exists_integratedOperator` without weak local compactness or finiteness on
compact sets. Separately, when `X` is also weakly locally compact (`[WeaklyLocallyCompactSpace X]`)
and `μ` is finite on compact sets (`[IsFiniteMeasureOnCompacts μ]`),
`NonUnitalStarAlgHom.integratedOperatorBochnerL1` agrees with any continuous extension from
`CompactlySupportedL1 tag A μ` across `CompactlySupportedL1.completionEquivL1`.

## Main definitions and results

* `NonUnitalStarAlgHom.integral_apply_apply`: `∫ x, π (F x) w ∂ν = π (∫ x, F x ∂ν) w` for
  integrable `F : X → A`.
* `NonUnitalStarAlgHom.integratedOperator`: the vector-valued integrated form
  `C_c(X, A) →ₗ[ℂ] (H →L[ℂ] H)` of `π` and a strongly continuous bounded family `U : X → H →L[ℂ] H`.
* `NonUnitalStarAlgHom.norm_integratedOperator_le`: operator-norm bound by `C * ∫ x, ‖f x‖ ∂μ`.
* `NonUnitalStarAlgHom.inner_integratedOperator_apply`,
  `NonUnitalStarAlgHom.integratedOperator_smul`, and
  `NonUnitalStarAlgHom.integratedOperator_apply_apply`: matrix-coefficient, left-multiplier, and
  right-covariance formulas.
* `NonUnitalStarAlgHom.integratedOperator_eq_mul`: multiplicativity for convolution-type integrals
  against a left-invariant measure.
* `NonUnitalStarAlgHom.integratedOperator_eq_star`: adjoint identity for coefficients satisfying an
  almost-everywhere modular-weighted adjoint relation.
* `NonUnitalStarAlgHom.integratedOperatorCLM`: continuous linear map on
  `CompactlySupportedL1 tag A μ` when `‖U x‖ ≤ C` for all `x`, with operator norm at most `C` when
  `0 ≤ C` (contractive when `0 ≤ C ≤ 1`).
* `NonUnitalStarAlgHom.integrable_integrand_of_aestronglyMeasurable`,
  `NonUnitalStarAlgHom.integratedOperatorBochnerL1OfAEStronglyMeasurable`, and
  `NonUnitalStarAlgHom.exists_integratedOperator_of_aestronglyMeasurable`: measure-only Bochner
  `L¹` integrability, vector-integral operator, and existence bound for uniformly bounded families
  with orbits a.e. strongly measurable on finite-measure measurable restrictions.
* `NonUnitalStarAlgHom.integrable_integrand_of_integrable`,
  `NonUnitalStarAlgHom.integratedOperatorBochnerL1`,
  `NonUnitalStarAlgHom.exists_integratedOperator`, and
  `NonUnitalStarAlgHom.integratedOperatorBochnerL1_completionEquivL1_eq`: Bochner `L¹`
  integrability, vector-integral operator, existence bound for integrable coefficients (without
  weak local compactness or finiteness on compact sets), and completion comparison (requiring
  `[WeaklyLocallyCompactSpace X]` and `[IsFiniteMeasureOnCompacts μ]`) on inner-regular `R₁` Borel
  spaces.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported InnerProductSpace CStarAlgebra

namespace NonUnitalStarAlgHom

section Bochner

variable {X A H : Type*} [MeasurableSpace X] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vector evaluation of a Hilbert-space `⋆`-representation commutes with Bochner integration. -/
theorem integral_apply_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {ν : Measure X} {F : X → A}
    (hF : Integrable F ν) (w : H) :
    ∫ x, π (F x) w ∂ν = π (∫ x, F x ∂ν) w := by
  let L : A →L[ℂ] H := (ContinuousLinearMap.apply ℂ H w).comp
    { toLinearMap := (π : A →ₗ[ℂ] (H →L[ℂ] H)), cont := map_continuous π }
  have hL (a : A) : L a = π a w := rfl
  simpa only [hL] using L.integral_comp_comm hF

end Bochner

section Integrated

variable {X A H : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {U : X → H →L[ℂ] H}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- For a strongly continuous operator family `U : X → H →L[ℂ] H` and `f : C_c(X, A)`, the vector
integrand `x ↦ π (f x) (U x v)` is continuous. -/
@[fun_prop]
theorem continuous_integrand (hU : ∀ v : H, Continuous fun x => U x v) (f : C_c(X, A)) (v : H) :
    Continuous fun x => π (f x) (U x v) :=
  (map_continuous π |>.comp f.continuous).clm_apply (hU v)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The vector integrand `x ↦ π (f x) (U x v)` vanishes outside the support of `f`, hence has
compact support. -/
theorem hasCompactSupport_integrand (U : X → H →L[ℂ] H) (f : C_c(X, A)) (v : H) :
    HasCompactSupport fun x => π (f x) (U x v) :=
  f.hasCompactSupport.mono fun _ hf hzero => hf (by simp [hzero])

/-- Against any measure finite on compact sets, the vector integrand `x ↦ π (f x) (U x v)` of a
strongly continuous operator family is integrable. -/
theorem integrable_integrand (hU : ∀ v : H, Continuous fun x => U x v) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(X, A)) (v : H) :
    Integrable (fun x => π (f x) (U x v)) μ :=
  (π.continuous_integrand hU f v).integrable_of_hasCompactSupport
    (π.hasCompactSupport_integrand U f v)

private theorem norm_integral_le {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] (f : C_c(X, A)) (v : H) :
    ‖∫ x, π (f x) (U x v) ∂μ‖ ≤ max C 0 * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
  calc ‖∫ x, π (f x) (U x v) ∂μ‖
      ≤ ∫ x, ‖f x‖ * (max C 0 * ‖v‖) ∂μ := by
        refine norm_integral_le_of_norm_le (f.integrable.norm.mul_const _) (.of_forall fun x => ?_)
        calc ‖π (f x) (U x v)‖
            ≤ ‖π (f x)‖ * ‖U x v‖ := (π (f x)).le_opNorm _
          _ ≤ ‖f x‖ * (max C 0 * ‖v‖) :=
            mul_le_mul (NonUnitalStarAlgHom.norm_apply_le π _)
              ((U x).le_of_opNorm_le ((hC x).trans (le_max_left C 0)) v)
              (norm_nonneg _) (norm_nonneg _)
    _ = max C 0 * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by rw [integral_mul_const]; ring

variable (U) in
/-- Vector-valued integrated form `v ↦ ∫ x, π (f x) (U x v) ∂μ` on `C_c(X, A)` for a
`⋆`-representation `π` and a strongly continuous uniformly bounded operator family
`U : X → H →L[ℂ] H`. -/
def integratedOperator (hU : ∀ v : H, Continuous fun x => U x v) (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : C_c(X, A) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun f := LinearMap.mkContinuous
    { toFun v := ∫ x, π (f x) (U x v) ∂μ
      map_add' v w := by
        simp_rw [map_add]
        exact integral_add (π.integrable_integrand hU μ f v) (π.integrable_integrand hU μ f w)
      map_smul' c v := by
        simp_rw [map_smul]
        exact integral_smul c _ }
    (max hbdd.choose 0 * ∫ x, ‖f x‖ ∂μ) (π.norm_integral_le hbdd.choose_spec μ f)
  map_add' f g := by
    ext v
    simp only [LinearMap.mkContinuous_apply, CompactlySupportedContinuousMap.add_apply, map_add,
      add_apply]
    exact integral_add (π.integrable_integrand hU μ f v) (π.integrable_integrand hU μ g v)
  map_smul' c f := by
    ext v
    simp only [LinearMap.mkContinuous_apply, CompactlySupportedContinuousMap.smul_apply, map_smul,
      smul_apply, RingHom.id_apply]
    exact integral_smul c _

variable {π}

/-- Defining vector formula for `NonUnitalStarAlgHom.integratedOperator`. -/
theorem integratedOperator_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(X, A)) (v : H) :
    π.integratedOperator U hU hbdd μ f v = ∫ x, π (f x) (U x v) ∂μ :=
  (rfl)

/-- If `‖U x‖ ≤ C` for every `x`, then `‖π.integratedOperator U hU hbdd μ f‖ ≤ C * ∫ x, ‖f x‖ ∂μ`.
-/
theorem norm_integratedOperator_le (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (f : C_c(X, A)) :
    ‖π.integratedOperator U hU hbdd μ f‖ ≤ C * ∫ x, ‖f x‖ ∂μ := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x₀)
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC0 (integral_nonneg fun _ => norm_nonneg _)) fun v => ?_
    simpa [max_eq_left hC0, integratedOperator_apply] using π.norm_integral_le hC μ f v
  · have : IsEmpty X := not_nonempty_iff.1 hX
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp [integral_of_isEmpty]) fun v => ?_
    simp [integratedOperator_apply, integral_of_isEmpty]

/-- Matrix coefficients of `π.integratedOperator` are integrals of pointwise matrix coefficients. -/
theorem inner_integratedOperator_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(X, A)) (w v : H) :
    ⟪w, π.integratedOperator U hU hbdd μ f v⟫_ℂ = ∫ x, ⟪w, π (f x) (U x v)⟫_ℂ ∂μ := by
  rw [integratedOperator_apply]
  simpa using ((innerSL ℂ w).integral_comp_comm (π.integrable_integrand hU μ f v)).symm

/-- Left multiplication of `f` by `a : A` becomes left multiplication by `π a`. -/
@[simp]
theorem integratedOperator_smul (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (a : A) (f : C_c(X, A)) :
    π.integratedOperator U hU hbdd μ (a • f) = π a * π.integratedOperator U hU hbdd μ f := by
  ext v
  simp only [integratedOperator_apply, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
    map_mul, mul_apply_eq_comp]
  exact (π a).integral_comp_comm (π.integrable_integrand hU μ f v)

/-- Whenever `U x (π a v) = π (b x) (U x v)` for all `x`, applying `π.integratedOperator` to
`π a v` moves `b x` inside the coefficient product. -/
theorem integratedOperator_apply_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {b : X → A} {a : A} {v : H} (hcov : ∀ x, U x (π a v) = π (b x) (U x v)) (f : C_c(X, A)) :
    π.integratedOperator U hU hbdd μ f (π a v) = ∫ x, π (f x * b x) (U x v) ∂μ := by
  simp_rw [integratedOperator_apply, hcov, map_mul, mul_apply_eq_comp]

end Integrated

section Group

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : G → H →L[ℂ] H}

/-- On a topological group with a left-invariant measure finite on compacts, if `h : C_c(G, A)` is
given pointwise by `h s = ∫ r, F r (r⁻¹ * s) ∂μ` for a jointly continuous compactly supported
kernel `F : G → G → A` satisfying `π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)`, then
`π.integratedOperator U hU hbdd μ h` is the operator product of the integrated forms of `f` and `g`.
Compact-support Fubini exchanges the integrals without assuming σ-finiteness. -/
theorem integratedOperator_eq_mul (hU : ∀ v : H, Continuous fun g => U g v)
    (hbdd : ∃ C, ∀ g, ‖U g‖ ≤ C) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {f g h : C_c(G, A)} {F : G → G → A}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : HasCompactSupport (Function.uncurry F))
    (hh : ∀ s, h s = ∫ r, F r (r⁻¹ * s) ∂μ)
    (hmul : ∀ r t, π (f r) * U r * (π (g t) * U t) = π (F r t) * U (r * t)) :
    π.integratedOperator U hU hbdd μ h =
      π.integratedOperator U hU hbdd μ f * π.integratedOperator U hU hbdd μ g := by
  ext v
  have hF_int (s : G) : Integrable (fun r => F r (r⁻¹ * s)) μ :=
    (hF_cont.comp (continuous_id.prodMk
      (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      ((hF_supp.image continuous_fst).closure_of_subset fun r hr =>
        ⟨(r, r⁻¹ * s), subset_tsupport _ hr, rfl⟩)
  -- The integrand on `G × G` obtained by expanding `h s` inside the Hilbert-space integral.
  set Ψ : G → G → H := fun s r => π (F r (r⁻¹ * s)) (U s v)
  have hcont : Continuous (Function.uncurry Ψ) :=
    ((map_continuous π).comp (hF_cont.comp
      (continuous_snd.prodMk (continuous_snd.inv.mul continuous_fst)))).clm_apply
      ((hU v).comp continuous_fst)
  have hsupp : HasCompactSupport (Function.uncurry Ψ) :=
    (hF_supp.image ((continuous_fst.mul continuous_snd).prodMk
      continuous_fst)).closure_of_subset fun p hp =>
        ⟨(p.2, p.2⁻¹ * p.1), subset_tsupport _ fun h0 => hp <| by
          simp only [Function.uncurry_apply_pair] at h0
          simp [Function.uncurry, Ψ, h0],
          Prod.ext (mul_inv_cancel_left p.2 p.1) rfl⟩
  calc π.integratedOperator U hU hbdd μ h v
      = ∫ s, ∫ r, Ψ s r ∂μ ∂μ := by
        rw [integratedOperator_apply]
        congr 1 with s
        rw [hh s, ← π.integral_apply_apply (hF_int s)]
    _ = ∫ r, ∫ s, Ψ s r ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hcont hsupp
    _ = ∫ r, (π (f r) * U r) (π.integratedOperator U hU hbdd μ g v) ∂μ := by
        congr 1 with r
        -- Substitute `s ↦ r * t`, then use `hmul` to pull `π (f r) * U r` out of the integral.
        rw [← integral_mul_left_eq_self (Ψ · r) r, integratedOperator_apply,
          ← ContinuousLinearMap.integral_comp_comm _ (π.integrable_integrand hU μ g v)]
        congr 1 with t
        simpa [Ψ, inv_mul_cancel_left, mul_apply_eq_comp] using congr($((hmul r t).symm) v)
    _ = (π.integratedOperator U hU hbdd μ f * π.integratedOperator U hU hbdd μ g) v := by
        simp [integratedOperator_apply]

end Group

section GroupStar

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : G → H →L[ℂ] H}

/-- On a locally compact topological group with a left-invariant Borel measure finite on compacts,
if `f g : C_c(G, A)` satisfy the almost-everywhere modular-weighted adjoint identity
`∀ᵐ s ∂μ, π (g s) * U s = c(s) • (π (f s⁻¹) * U s⁻¹)*`, then
`π.integratedOperator U hU hbdd μ g` is the adjoint of `π.integratedOperator U hU hbdd μ f`. -/
theorem integratedOperator_eq_star (hU : ∀ v : H, Continuous fun g => U g v)
    (hbdd : ∃ C, ∀ g, ‖U g‖ ≤ C) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {f g : C_c(G, A)}
    (hstar : ∀ᵐ s ∂μ, π (g s) * U s =
      ((Measure.modularCharacter s : ℝ) : ℂ) • star (π (f s⁻¹) * U s⁻¹)) :
    π.integratedOperator U hU hbdd μ g = star (π.integratedOperator U hU hbdd μ f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
  rw [← inner_conj_symm _ w, π.inner_integratedOperator_apply hU hbdd μ g,
    π.inner_integratedOperator_apply hU hbdd μ f, ← integral_conj]
  calc
    (∫ s, starRingEnd ℂ ⟪w, π (g s) (U s v)⟫_ℂ ∂μ) =
        ∫ s, (Measure.modularCharacter s : ℝ) • ⟪v, π (f s⁻¹) (U s⁻¹ w)⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hstar] with s hs
      have hgv : π (g s) (U s v) =
          (Measure.modularCharacter s : ℝ) •
            ContinuousLinearMap.adjoint (π (f s⁻¹) * U s⁻¹) v := by
        simpa only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.star_eq_adjoint,
          ← Complex.coe_smul] using congrArg (fun T => T v) hs
      simp only [inner_conj_symm, hgv, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
        ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
    _ = ∫ s, ⟪v, π (f s) (U s w)⟫_ℂ ∂μ :=
      TauCeti.integral_modularCharacter_smul_inv_eq_self (μ := μ)
        (continuous_const.inner (π.continuous_integrand hU f w))
        ((π.hasCompactSupport_integrand U f w).comp_left (inner_zero_right v))

end GroupStar

section CompactlySupportedL1

open TauCeti UniformSpace

variable {ι : Type*} (tag : ι) {X A H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NonUnitalCStarAlgebra A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {U : X → H →L[ℂ] H}
  (hU : ∀ v : H, Continuous fun x => U x v) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C)

/-- Bundle `π.integratedOperator U hU ⟨C, hC⟩ μ` as a continuous linear map on
`CompactlySupportedL1 tag A μ` when `‖U x‖ ≤ C` for every `x`. -/
def integratedOperatorCLM : CompactlySupportedL1 tag A μ →L[ℂ] (H →L[ℂ] H) :=
  CompactlySupportedL1.liftCLM (π.integratedOperator U hU ⟨C, hC⟩ μ) C fun f =>
    π.norm_integratedOperator_le hU ⟨C, hC⟩ μ hC f

variable {π tag hU μ hC} in
/-- Evaluating `integratedOperatorCLM` on `f` computes `π.integratedOperator` on `f.toFun`. -/
@[simp]
theorem integratedOperatorCLM_apply (f : CompactlySupportedL1 tag A μ) :
    π.integratedOperatorCLM tag hU μ hC f =
      π.integratedOperator U hU ⟨C, hC⟩ μ f.toFun :=
  CompactlySupportedL1.liftCLM_apply (π.integratedOperator U hU ⟨C, hC⟩ μ) _ f

/-- The operator norm of `integratedOperatorCLM` is at most `C` when `0 ≤ C`. -/
theorem norm_integratedOperatorCLM_le (hC0 : 0 ≤ C) :
    ‖π.integratedOperatorCLM tag hU μ hC‖ ≤ C :=
  CompactlySupportedL1.norm_liftCLM_le (π.integratedOperator U hU ⟨C, hC⟩ μ) hC0 _

end CompactlySupportedL1

section Measurable

open TauCeti UniformSpace
open scoped ENNReal

variable {X A H : Type*} [MeasurableSpace X] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {U : X → H →L[ℂ] H}

omit [MeasurableSpace X] in
private theorem norm_apply_apply_le {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (a : A) (x : X) (v : H) :
    ‖π a (U x v)‖ ≤ ‖a‖ * (max C 0 * ‖v‖) := by
  calc
    ‖π a (U x v)‖ ≤ ‖π a‖ * ‖U x v‖ := (π a).le_opNorm _
    _ ≤ ‖a‖ * (max C 0 * ‖v‖) :=
      mul_le_mul (NonUnitalStarAlgHom.norm_apply_le π _)
        ((U x).le_of_opNorm_le ((hC x).trans (le_max_left C 0)) v)
        (norm_nonneg _) (norm_nonneg _)

/-- For a Bochner-integrable coefficient function `f : X → A` on an arbitrary measurable space
`(X, μ)` and a uniformly bounded family `U : X → H →L[ℂ] H` whose orbits `x ↦ U x v` are
a.e. strongly measurable on every finite-measure measurable restriction `μ.restrict s`, each
orbit integrand `x ↦ π (f x) (U x v)` is Bochner integrable. Neither topology on `X`, separability
of `H` or `A`, nor σ-finiteness of `μ` is assumed. -/
theorem integrable_integrand_of_aestronglyMeasurable {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {f : X → A} (hf : Integrable f μ) (v : H) :
    Integrable (fun x => π (f x) (U x v)) μ := by
  obtain ⟨C, hC⟩ := hbdd
  let L : H →L[ℂ] A →L[ℂ] H :=
    ({ toLinearMap := (π : A →ₗ[ℂ] H →L[ℂ] H)
       cont := map_continuous π } : A →L[ℂ] H →L[ℂ] H).flip
  have hfin := hf.aefinStronglyMeasurable
  let ν : Measure X := μ.restrict hfin.sigmaFiniteSet
  have _ : SigmaFinite ν := hfin.sigmaFinite_restrict
  have hU_restrict : AEStronglyMeasurable (fun x => U x v) ν := by
    rw [← Measure.restrict_univ (μ := ν), ← iUnion_spanningSets ν,
      aestronglyMeasurable_iUnion_iff]
    intro n
    rw [Measure.restrict_restrict (measurableSet_spanningSets ν n)]
    refine hU _ ((measurableSet_spanningSets ν n).inter hfin.measurableSet) ?_ v
    rw [← Measure.restrict_apply' hfin.measurableSet]
    exact (measure_spanningSets_lt_top ν n).ne
  have hmeas : AEStronglyMeasurable (fun x => L (U x v) (f x)) μ :=
    hfin.aestronglyMeasurable_of_restrict
      ((ContinuousLinearMap.id ℂ (A →L[ℂ] H)).aestronglyMeasurable_comp₂
        (L.continuous.comp_aestronglyMeasurable hU_restrict) hf.aestronglyMeasurable.restrict)
      fun x hx => by simp [hx]
  exact (hf.norm.mul_const (max C 0 * ‖v‖)).mono' hmeas
    (.of_forall fun x => π.norm_apply_apply_le hC _ x v)

private theorem norm_integral_integrand_le {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) {μ : Measure X}
    {f : X → A} (hf : Integrable f μ) (v : H) :
    ‖∫ x, π (f x) (U x v) ∂μ‖ ≤ max C 0 * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
  calc
    ‖∫ x, π (f x) (U x v) ∂μ‖ ≤ ∫ x, ‖f x‖ * (max C 0 * ‖v‖) ∂μ :=
      norm_integral_le_of_norm_le (hf.norm.mul_const _)
        (.of_forall fun x => π.norm_apply_apply_le hC _ x v)
    _ = max C 0 * (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by rw [integral_mul_const]; ring

variable (U) in
/-- **Measure-only vector-valued `L¹` integrated form** on Bochner `Lp A 1 μ` for a
`⋆`-representation `π` and a uniformly bounded operator family `U : X → H →L[ℂ] H` whose orbits
are `AEStronglyMeasurable` on finite-measure measurable restrictions `μ.restrict s`, sending `f` to
the bounded operator `v ↦ ∫ x, π (f x) (U x v) ∂μ`. -/
def integratedOperatorBochnerL1OfAEStronglyMeasurable {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) :
    Lp A 1 μ →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun (f : Lp A 1 μ) (v : H) => ∫ x, π (f x) (U x v) ∂μ)
      (fun f₁ f₂ v => by
        rw [← integral_add
          (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f₁) v)
          (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f₂) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, map_add, add_apply])
      (fun c f v => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, map_smul, smul_apply])
      (fun f v w => by
        rw [← integral_add
          (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f) v)
          (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f) w)]
        simp_rw [map_add])
      (fun c f v => by
        rw [← integral_smul]
        simp_rw [map_smul]))
    (max hbdd.choose 0) fun f v => by
      simpa only [LinearMap.mk₂_apply, L1.norm_eq_integral_norm] using
        π.norm_integral_integrand_le hbdd.choose_spec (L1.integrable_coeFn f) v

variable {π}

/-- Defining Hilbert-space vector integral for
`NonUnitalStarAlgHom.integratedOperatorBochnerL1OfAEStronglyMeasurable`. -/
theorem integratedOperatorBochnerL1OfAEStronglyMeasurable_apply {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (f : Lp A 1 μ) (v : H) :
    π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f v =
      ∫ x, π (f x) (U x v) ∂μ :=
  (rfl)

@[simp]
theorem integratedOperatorBochnerL1OfAEStronglyMeasurable_toL1_apply {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {f : X → A} (hf : Integrable f μ) (v : H) :
    π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd (hf.toL1 f) v =
      ∫ x, π (f x) (U x v) ∂μ := by
  rw [integratedOperatorBochnerL1OfAEStronglyMeasurable_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- If `‖U x‖ ≤ C` for every `x`, then
`‖π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f‖ ≤ C * ‖f‖`. -/
theorem norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_le {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (f : Lp A 1 μ) :
    ‖π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f‖ ≤ C * ‖f‖ := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x₀)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg f)) fun v => ?_
    rw [integratedOperatorBochnerL1OfAEStronglyMeasurable_apply, L1.norm_eq_integral_norm]
    simpa [max_eq_left hC0, mul_assoc] using
      π.norm_integral_integrand_le hC (L1.integrable_coeFn f) v
  · have : IsEmpty X := not_nonempty_iff.1 hX
    have hnorm : ‖f‖ = 0 := by rw [L1.norm_eq_integral_norm, integral_of_isEmpty]
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp [hnorm]) fun v => ?_
    simp [integratedOperatorBochnerL1OfAEStronglyMeasurable_apply, integral_of_isEmpty, hnorm]

/-- If `0 ≤ C` and `‖U x‖ ≤ C` for every `x`, then
`‖π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd‖ ≤ C`. -/
theorem norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_le {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖U x‖ ≤ C) :
    ‖π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun f =>
    π.norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_le hU hbdd hC f

/-- **Measure-only integrated operator of an integrable coefficient function**: on any measurable
space `(X, μ)`, for every Bochner-integrable `f : X → A` and every uniformly bounded operator field
`U : X → H →L[ℂ] H` (`∀ x, ‖U x‖ ≤ C`) whose orbits are `AEStronglyMeasurable` on finite-measure
measurable restrictions `μ.restrict s`, the vector integrals `ξ ↦ ∫ x, π (f x) (U x ξ) ∂μ` assemble
to a bounded operator on `H` of norm at most `C * ∫ x, ‖f x‖ ∂μ`. -/
theorem exists_integratedOperator_of_aestronglyMeasurable {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (f : X → A) (hf : Integrable f μ) :
    ∃ T : H →L[ℂ] H,
      (∀ ξ, T ξ = ∫ x, π (f x) (U x ξ) ∂μ) ∧ ‖T‖ ≤ C * ∫ x, ‖f x‖ ∂μ := by
  refine ⟨π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU ⟨C, hC⟩ (hf.toL1 f),
    π.integratedOperatorBochnerL1OfAEStronglyMeasurable_toL1_apply hU ⟨C, hC⟩ hf, ?_⟩
  refine (π.norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_le hU ⟨C, hC⟩ hC
    (hf.toL1 f)).trans_eq ?_
  rw [L1.norm_eq_integral_norm]
  exact congrArg (C * ·) (integral_congr_ae (hf.coeFn_toL1.fun_comp norm))

/-- Matrix coefficients of `π.integratedOperatorBochnerL1OfAEStronglyMeasurable` are integrals
of pointwise matrix coefficients. -/
theorem inner_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (f : Lp A 1 μ) (w v : H) :
    ⟪w, π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f v⟫_ℂ =
      ∫ x, ⟪w, π (f x) (U x v)⟫_ℂ ∂μ := by
  rw [integratedOperatorBochnerL1OfAEStronglyMeasurable_apply]
  simpa using ((innerSL ℂ w).integral_comp_comm
    (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f) v)).symm

/-- Whenever `U x (π a v) = π (b x) (U x v)` for all `x`, applying
`π.integratedOperatorBochnerL1OfAEStronglyMeasurable` to `π a v` moves `b x` inside the
coefficient product. -/
theorem integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_apply {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {b : X → A} {a : A} {v : H}
    (hcov : ∀ x, U x (π a v) = π (b x) (U x v)) (f : Lp A 1 μ) :
    π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f (π a v) =
      ∫ x, π (f x * b x) (U x v) ∂μ := by
  rw [integratedOperatorBochnerL1OfAEStronglyMeasurable_apply]
  simp_rw [hcov, map_mul, mul_apply_eq_comp]

/-- `π.integratedOperatorBochnerL1OfAEStronglyMeasurable` intertwines pointwise left coefficient
multiplication on `Lp A 1 μ` with `π`. -/
@[simp]
theorem integratedOperatorBochnerL1OfAEStronglyMeasurable_compLp_mul {μ : Measure X}
    (hU : ∀ s : Set X, MeasurableSet s → μ s ≠ ∞ → ∀ v : H,
      AEStronglyMeasurable (fun x => U x v) (μ.restrict s))
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (a : A) (f : Lp A 1 μ) :
    π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd
        ((ContinuousLinearMap.mul ℂ A a).compLp f) =
      π a * π.integratedOperatorBochnerL1OfAEStronglyMeasurable U hU hbdd f := by
  ext v
  rw [mul_apply_eq_comp, integratedOperatorBochnerL1OfAEStronglyMeasurable_apply,
    integratedOperatorBochnerL1OfAEStronglyMeasurable_apply,
    ← (π a).integral_comp_comm
      (π.integrable_integrand_of_aestronglyMeasurable hU hbdd (L1.integrable_coeFn f) v)]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℂ A a).coeFn_compLp f] with x hx
  rw [hx, ContinuousLinearMap.mul_apply', map_mul, mul_apply_eq_comp]

end Measurable

section InnerRegular

open TauCeti UniformSpace
open scoped ENNReal

variable {X A H : Type*} [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {U : X → H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem aestronglyMeasurable_restrict_of_continuous {μ : Measure X}
    [μ.InnerRegularCompactLTTop] (hU : ∀ v : H, Continuous fun x => U x v)
    (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (v : H) :
    AEStronglyMeasurable (fun x => U x v) (μ.restrict s) :=
  (hU v).continuousOn.aestronglyMeasurable_of_measure_ne_top hs hμs

/-- For a Bochner-integrable coefficient function `f : X → A` against an inner-regular Borel
measure on an `R₁` space, each Hilbert-space orbit integrand `x ↦ π (f x) (U x v)` is Bochner
integrable. Neither separability of `H` or `A` nor σ-finiteness of `μ` is assumed. -/
theorem integrable_integrand_of_integrable (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {μ : Measure X} [μ.InnerRegularCompactLTTop]
    {f : X → A} (hf : Integrable f μ) (v : H) :
    Integrable (fun x => π (f x) (U x v)) μ :=
  π.integrable_integrand_of_aestronglyMeasurable
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd hf v

variable (U) in
/-- **Vector-valued `L¹` integrated form** on Bochner `Lp A 1 μ` for a `⋆`-representation `π`
and a strongly continuous uniformly bounded operator family `U : X → H →L[ℂ] H`, sending `f` to
the bounded operator `v ↦ ∫ x, π (f x) (U x v) ∂μ`. -/
def integratedOperatorBochnerL1 (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ →L[ℂ] (H →L[ℂ] H) :=
  π.integratedOperatorBochnerL1OfAEStronglyMeasurable U
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd

variable {π}

/-- Defining Hilbert-space vector integral for `NonUnitalStarAlgHom.integratedOperatorBochnerL1`. -/
theorem integratedOperatorBochnerL1_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) (v : H) :
    π.integratedOperatorBochnerL1 U hU hbdd μ f v = ∫ x, π (f x) (U x v) ∂μ :=
  (rfl)

@[simp]
theorem integratedOperatorBochnerL1_toL1_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {μ : Measure X} [μ.InnerRegularCompactLTTop]
    {f : X → A} (hf : Integrable f μ) (v : H) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (hf.toL1 f) v = ∫ x, π (f x) (U x v) ∂μ :=
  π.integratedOperatorBochnerL1OfAEStronglyMeasurable_toL1_apply
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd hf v

/-- If `‖U x‖ ≤ C` for every `x`, then `‖π.integratedOperatorBochnerL1 U hU hbdd μ f‖ ≤ C * ‖f‖`.
-/
theorem norm_integratedOperatorBochnerL1_apply_le (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {μ : Measure X} [μ.InnerRegularCompactLTTop]
    {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (f : Lp A 1 μ) :
    ‖π.integratedOperatorBochnerL1 U hU hbdd μ f‖ ≤ C * ‖f‖ :=
  π.norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_le
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd hC f

/-- If `0 ≤ C` and `‖U x‖ ≤ C` for every `x`, then
`‖π.integratedOperatorBochnerL1 U hU hbdd μ‖ ≤ C`. -/
theorem norm_integratedOperatorBochnerL1_le (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖U x‖ ≤ C) :
    ‖π.integratedOperatorBochnerL1 U hU hbdd μ‖ ≤ C :=
  π.norm_integratedOperatorBochnerL1OfAEStronglyMeasurable_le
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd hC0 hC

/-- **Integrated operator of an integrable coefficient function**: for every Bochner-integrable
`f : X → A`, a strongly continuous operator field `U : X → H →L[ℂ] H` with `∀ x, ‖U x‖ ≤ C`, and
an inner-regular Borel measure `μ` on an `R₁` space `X` (without weak local compactness or
finiteness on compact sets), the vector integrals `ξ ↦ ∫ x, π (f x) (U x ξ) ∂μ` assemble to a
bounded operator on `H` of norm at most `C * ∫ x, ‖f x‖ ∂μ`. -/
theorem exists_integratedOperator (hU : ∀ v : H, Continuous fun x => U x v)
    {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    (f : X → A) (hf : Integrable f μ) :
    ∃ T : H →L[ℂ] H,
      (∀ ξ, T ξ = ∫ x, π (f x) (U x ξ) ∂μ) ∧ ‖T‖ ≤ C * ∫ x, ‖f x‖ ∂μ :=
  π.exists_integratedOperator_of_aestronglyMeasurable
    (aestronglyMeasurable_restrict_of_continuous hU) hC f hf

/-- Matrix coefficients of `π.integratedOperatorBochnerL1` are integrals of pointwise matrix
coefficients. -/
theorem inner_integratedOperatorBochnerL1_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) (w v : H) :
    ⟪w, π.integratedOperatorBochnerL1 U hU hbdd μ f v⟫_ℂ =
      ∫ x, ⟪w, π (f x) (U x v)⟫_ℂ ∂μ :=
  π.inner_integratedOperatorBochnerL1OfAEStronglyMeasurable_apply
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd f w v

/-- Whenever `U x (π a v) = π (b x) (U x v)` for all `x`, applying
`π.integratedOperatorBochnerL1` to `π a v` moves `b x` inside the coefficient product. -/
theorem integratedOperatorBochnerL1_apply_apply (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    {b : X → A} {a : A} {v : H} (hcov : ∀ x, U x (π a v) = π (b x) (U x v)) (f : Lp A 1 μ) :
    π.integratedOperatorBochnerL1 U hU hbdd μ f (π a v) = ∫ x, π (f x * b x) (U x v) ∂μ :=
  π.integratedOperatorBochnerL1OfAEStronglyMeasurable_apply_apply
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd hcov f

/-- `π.integratedOperatorBochnerL1` intertwines pointwise left coefficient multiplication on
`Lp A 1 μ` with `π`. -/
@[simp]
theorem integratedOperatorBochnerL1_compLp_mul (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [μ.InnerRegularCompactLTTop]
    (a : A) (f : Lp A 1 μ) :
    π.integratedOperatorBochnerL1 U hU hbdd μ ((ContinuousLinearMap.mul ℂ A a).compLp f) =
      π a * π.integratedOperatorBochnerL1 U hU hbdd μ f :=
  π.integratedOperatorBochnerL1OfAEStronglyMeasurable_compLp_mul
    (aestronglyMeasurable_restrict_of_continuous hU) hbdd a f


/-- On compactly supported continuous coefficient functions, `π.integratedOperatorBochnerL1`
agrees with `π.integratedOperator`. -/
@[simp]
theorem integratedOperatorBochnerL1_toLp (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (f : C_c(X, A)) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      π.integratedOperator U hU hbdd μ f := by
  ext v
  rw [integratedOperatorBochnerL1_apply, integratedOperator_apply]
  refine integral_congr_ae ?_
  filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ f] with x hx
  rw [hx]

@[simp]
theorem integratedOperatorBochnerL1_compactlySupportedL1_toL1 {ι : Type*} (tag : ι)
    (hU : ∀ v : H, Continuous fun x => U x v) (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (f : CompactlySupportedL1 tag A μ) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (CompactlySupportedL1.toL1 ℂ f) =
      π.integratedOperator U hU hbdd μ f.toFun := by
  rw [CompactlySupportedL1.toL1_eq_toLp, π.integratedOperatorBochnerL1_toLp]

/-- On a weakly locally compact `R₁` Borel space with a measure `μ` that is finite on compact sets
and inner regular on finite-measure sets (unlike `integratedOperatorBochnerL1` itself, which does
not require weak local compactness or finiteness on compact sets), any continuous map out of
`Completion (CompactlySupportedL1 tag A μ)` agreeing on `CompactlySupportedL1` with
`π.integratedOperator` agrees across `CompactlySupportedL1.completionEquivL1` with
`π.integratedOperatorBochnerL1`. -/
theorem integratedOperatorBochnerL1_completionEquivL1_eq {ι : Type*} (tag : ι)
    [WeaklyLocallyCompactSpace X] (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop]
    {T : Completion (CompactlySupportedL1 tag A μ) → (H →L[ℂ] H)} (hT : Continuous T)
    (hT_coe : ∀ f : CompactlySupportedL1 tag A μ, T f = π.integratedOperator U hU hbdd μ f.toFun)
    (x : Completion (CompactlySupportedL1 tag A μ)) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (CompactlySupportedL1.completionEquivL1 tag A μ ℂ x) =
      T x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((π.integratedOperatorBochnerL1 U hU hbdd μ).continuous.comp
        (CompactlySupportedL1.completionEquivL1 tag A μ ℂ).continuous)
      hT
  | ih f =>
    rw [CompactlySupportedL1.completionEquivL1_coe,
      π.integratedOperatorBochnerL1_compactlySupportedL1_toL1, hT_coe]

/-- Symmetric form of `integratedOperatorBochnerL1_completionEquivL1_eq`: evaluating `T` on
`(CompactlySupportedL1.completionEquivL1 tag A μ ℂ).symm f` equals
`π.integratedOperatorBochnerL1 U hU hbdd μ f`. -/
theorem eq_integratedOperatorBochnerL1_of_completionEquivL1_symm {ι : Type*} (tag : ι)
    [WeaklyLocallyCompactSpace X] (hU : ∀ v : H, Continuous fun x => U x v)
    (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C) {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop]
    {T : Completion (CompactlySupportedL1 tag A μ) → (H →L[ℂ] H)} (hT : Continuous T)
    (hT_coe : ∀ f : CompactlySupportedL1 tag A μ, T f = π.integratedOperator U hU hbdd μ f.toFun)
    (f : Lp A 1 μ) :
    T ((CompactlySupportedL1.completionEquivL1 tag A μ ℂ).symm f) =
      π.integratedOperatorBochnerL1 U hU hbdd μ f := by
  rw [← π.integratedOperatorBochnerL1_completionEquivL1_eq tag hU hbdd hT hT_coe,
    LinearIsometryEquiv.apply_symm_apply]

end InnerRegular

end NonUnitalStarAlgHom
