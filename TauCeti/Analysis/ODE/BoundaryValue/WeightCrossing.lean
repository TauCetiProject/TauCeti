/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
public import TauCeti.Analysis.ODE.BoundaryValue.SpectralFlow
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Exponential weights on the trivial strip over a chord

Let `X` be a finite-dimensional real inner product space with an invertible skew-adjoint operator
`J`, such as `ℂⁿ` with multiplication by `i`, and let `F₀` and `F₁` be subspaces of `X` isotropic
for `ω(u, v) = ⟪J u, v⟫`, with `dim F₀ + dim F₁ = dim X`, such as two Lagrangian subspaces. For a
`J`-symmetric coefficient `A` represented by a continuous path `S`, the operator

`B = J (d/dt - A) : H1 F₀ F₁ → L²((0, 1], X)`

is the asymptotic operator of the stationary Floer strip over a chord from `F₀` to `F₁`, symmetric
through the compact value map `ι : H1 F₀ F₁ → L²`
(`TauCeti.Analysis.ODE.BoundaryValue.SpectralFlow`). Giving an end of the strip the exponential
weight `e^(δ s)` replaces `B` by the shift `B - δ ι`, which is again the asymptotic operator of a
chord: `B - δ ι = J (d/dt - (A + δ J⁻¹))`, the negative of
`TauCeti.PathSobolev.smul_valueL_sub_compLpL_comp_boundaryValueOperator` for `K = J⁻¹`. Let
`Ψ_δ = TauCeti.dysonSeriesLeft (S + δ J⁻¹)` be its propagator. When `J² = -1`, as for a complex
structure, `J⁻¹ = -J` and `Ψ_δ` is the propagator of `w' = (S_t - δ J) w`, as for the weighted
asymptotic operators of a cylinder.

This file is the chord counterpart of
`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow`, where the eigenvalue
multiplicities of the asymptotic operator of a loop are the dimensions of the fixed spaces of its
weighted return maps. For a chord they are dimensions of intersections of Lagrangian subspaces.
The declarations named below are in the namespace `TauCeti.PathSobolev`.

* **Multiplicities are intersection dimensions.** The multiplicity of `δ` as an eigenvalue of the
  pencil `B x = δ ι x`, the dimension of the kernel of `B - δ ι`, is
  `dim (Ψ_δ(1) F₀ ∩ F₁)`
  (`finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf`):
  a kernel element is a solution of `w' = (S + δ J⁻¹) w` starting in `F₀` and ending in `F₁`. In
  particular `B - δ ι` is invertible exactly when `Ψ_δ(1) F₀` and `F₁` are transverse
  (`isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff`).
* **Spectral flow.** For weights `δ₀ ≤ δ₁` at which these pairs are transverse, the spectral flow
  of `δ ↦ B - δ ι` from `δ₀` to `δ₁` is minus the sum of `dim (Ψ_δ(1) F₀ ∩ F₁)` over
  `δ ∈ (δ₀, δ₁)`
  (`domainSpectralFlow_compLpL_comp_boundaryValueOperator_sub_smul_eq_neg_finsum`).
* **The weighted trivial strip.** Let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊`
  at `∞`, at which the pairs are transverse. The trajectory operator
  `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` from `L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²)` to `L²(ℝ, L²)`, which is
  the linearized Floer operator along the stationary strip over the chord after conjugation by a
  weight of slope `λ`, is Fredholm (`isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`)
  of index the sum of `dim (Ψ_c(1) F₀ ∩ F₁)` over `c ∈ (c₊, c₋)` minus the sum over
  `c ∈ (c₋, c₊)` (`index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum`).
  So raising the weight at an end through an exceptional value lowers the index by the dimension
  of the crossed intersection.
* **Small weights at a degenerate chord.** At a degenerate chord, with `Ψ(1) F₀ ∩ F₁ ≠ 0` for the
  propagator `Ψ` of `S`, the asymptotic operator `B` is not invertible, so the unweighted trivial
  strip is not covered by the Fredholm theory. The exceptional weights are isolated
  (`exists_pos_forall_disjoint_map_dysonSeriesLeft`). The weights `e^(δ |s|)`, with slopes `-δ` at
  `-∞` and `δ` at `∞`, make the trivial strip Fredholm of index `-dim (Ψ(1) F₀ ∩ F₁)` as soon as
  `δ > 0` lies below every nonzero exceptional weight, since the only one crossed between `-δ` and
  `δ` is then `0` (`index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank`), so for
  all small `δ > 0`:
  `exists_pos_isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul_and_index_eq_neg_finrank`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §4 and §5 (spectral flow and the operators `J (d/dt) + S(t)` with
  Lagrangian boundary conditions).
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic eigenspace).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {J : X →L[ℝ] X} {F₀ F₁ : Submodule ℝ X} {A : Lp (X →L[ℝ] X) ∞ μ₁} {S : ℝ → X →L[ℝ] X}

/-! ### The shifted chord -/

omit [FiniteDimensional ℝ X] in
/-- The shifted coefficient `A + δ J⁻¹` of a `J`-symmetric coefficient is `J`-symmetric. -/
private theorem ae_inner_add_smul_const_inverse_comm (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJinv : J.IsInvertible) (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫) (δ : ℝ) :
    ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪(A + δ • Lp.const ∞ μ₁ J.inverse) t u, J v⟫ =
      ⟪J u, (A + δ • Lp.const ∞ μ₁ J.inverse) t v⟫ := by
  filter_upwards [hSymm, Lp.coeFn_add_smul_const A δ J.inverse] with t ht h u v
  have h' : (A + δ • Lp.const ∞ μ₁ J.inverse) t = A t + δ • J.inverse := h
  simp only [h', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ht,
    inner_apply_apply_comm_of_skew_of_rightInverse hJ hJinv.self_apply_inverse]

/-! ### Multiplicities and transversality -/

variable (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
  (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
  (hdim : finrank ℝ F₀ + finrank ℝ F₁ = finrank ℝ X)
  (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
  (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
include hJ hJinv hF₀ hF₁ hdim hA hS hSymm

/-- **Eigenvalue multiplicities of the asymptotic operator of a chord are intersection
dimensions.** Let `B = J (d/dt - A)` be the asymptotic operator of a chord from `F₀` to `F₁` and
`ι : H1 F₀ F₁ → L²` the value map. For every weight `δ`, the multiplicity of `δ` as an eigenvalue of
the pencil `B x = δ ι x`, the dimension of the kernel of `B - δ ι`, is the dimension of
`Ψ_δ(1) F₀ ∩ F₁`, for the propagator `Ψ_δ` of `w' = (S + δ J⁻¹) w`. -/
theorem finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf (δ : ℝ) :
    finrank ℝ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) -
        δ • valueL F₀ F₁).ker =
      finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ⊓
        F₁) := by
  have hS' : Continuous fun t ↦ S t + δ • J.inverse := hS.add continuous_const
  -- `B - δ ι = -(δ ι - B)` is the operator `J (d/dt - (A + δ J⁻¹))` of the shifted chord.
  have hshift : (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁ =
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A + δ • Lp.const ∞ μ₁ J.inverse)) := by
    refine (neg_sub (δ • valueL F₀ F₁)
      ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))).symm.trans ?_
    rw [smul_valueL_sub_compLpL_comp_boundaryValueOperator hJinv.self_apply_inverse]
    exact neg_neg (G := H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) _
  rw [hshift, ← (kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim
      (Lp.coeFn_add_smul_const_of_ae_eq hA δ J.inverse) hS'
      (ae_inner_add_smul_const_inverse_comm hJ hJinv hSymm δ)).finrank_eq]
  -- The initial values in `F₀` ending in `F₁` are carried onto `Ψ_δ(1) F₀ ∩ F₁` by the
  -- injective map `Ψ_δ(1)`.
  have hinj : Injective ((↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ∘ₗ
      F₀.subtype) :=
    (ContinuousLinearMap.isInvertible_iff_isUnit.2 (isUnit_dysonSeriesLeft hS' 1)).injective.comp
      F₀.injective_subtype
  rw [(Submodule.equivMapOfInjective _ hinj _).finrank_eq, Submodule.map_comap_eq,
    LinearMap.range_comp, Submodule.range_subtype, inf_comm]

omit hJ hF₀ hF₁ hSymm in
/-- **A weight is exceptional exactly when the weighted chord is degenerate.** The shift
`B - δ ι` of the asymptotic operator `B = J (d/dt - A)` of a chord is invertible from
`H1 F₀ F₁` onto `L²` exactly when `Ψ_δ(1) F₀` and `F₁` are transverse, for the propagator `Ψ_δ` of
`w' = (S + δ J⁻¹) w`. -/
theorem isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff (δ : ℝ) :
    ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁).IsInvertible ↔
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X)) F₁ := by
  rw [ContinuousLinearMap.isInvertible_sub_comm,
    isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator_iff hJinv
      hJinv.self_apply_inverse,
    isInvertible_boundaryValueOperator_iff (Lp.coeFn_add_smul_const_of_ae_eq hA δ J.inverse)
      (hS.add continuous_const) hdim]

/-! ### Spectral flow and the weighted trivial strip -/

/-- **The spectral flow of the weighted asymptotic operators of a chord.** Let `B = J (d/dt - A)`
be the asymptotic operator of a chord, and let `δ₀ ≤ δ₁` be weights at which `Ψ_δᵢ(1) F₀` and `F₁`
are transverse, for the propagators `Ψ_δ` of `w' = (S + δ J⁻¹) w`. Then the spectral flow of
`δ ↦ B - δ ι` from `δ₀` to `δ₁` is minus the sum of the dimensions of `Ψ_δ(1) F₀ ∩ F₁` over
`δ ∈ (δ₀, δ₁)`. -/
theorem domainSpectralFlow_compLpL_comp_boundaryValueOperator_sub_smul_eq_neg_finsum
    {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ₀ • J.inverse) 1) : X →ₗ[ℝ] X))
      F₁)
    (h₁ : Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ₁ • J.inverse) 1) : X →ₗ[ℝ] X))
      F₁) :
    domainSpectralFlow (valueL F₀ F₁)
        (fun δ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁)
        δ₀ δ₁ =
      -∑ᶠ δ ∈ Ioo δ₀ δ₁, (finrank ℝ ↥(F₀.map
        (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  have key := domainSpectralFlow_sub_smul_eq_neg_finsum (ι := valueL F₀ F₁)
    (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hδ
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 h₀)
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 h₁)
  rw [key]
  exact congrArg Neg.neg (finsum_mem_congr rfl fun δ _ ↦ by
    rw [finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf hJ hJinv hF₀
      hF₁ hdim hA hS hSymm])

/-- **The weighted trivial strip over a chord is Fredholm.** Let `B = J (d/dt - A)` be the
asymptotic operator of a chord, and let `λ` be a continuous slope with limits `c₋` at `-∞` and
`c₊` at `∞`, at which `Ψ_c±(1) F₀` and `F₁` are transverse, for the propagators `Ψ_c` of
`w' = (S + c J⁻¹) w`. Then the trajectory operator `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` from
`L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²)` to `L²(ℝ, L²)` is Fredholm. -/
theorem isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + cbot • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (htop' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + ctop • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    {AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).IsFredholm :=
  WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul (ι := valueL F₀ F₁)
    (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hlam hbot htop
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 hbot')
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 htop')
    hAL

/-- **The index of the weighted trivial strip over a chord.** Let `B = J (d/dt - A)` be the
asymptotic operator of a chord, and let `λ` be a continuous slope with limits `c₋` at `-∞` and
`c₊` at `∞`, at which `Ψ_c±(1) F₀` and `F₁` are transverse, for the propagators `Ψ_c` of
`w' = (S + c J⁻¹) w`. Then the trajectory operator `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` from
`L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²)` to `L²(ℝ, L²)` has index the sum of the dimensions of
`Ψ_c(1) F₀ ∩ F₁` over `c ∈ (c₊, c₋)` minus their sum over `c ∈ (c₋, c₊)`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + cbot • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (htop' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + ctop • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  have key := WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (ι := valueL F₀ F₁) (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hlam hbot htop
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 hbot')
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 htop')
    AL hAL
  have hk (c : ℝ) := finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf
    hJ hJinv hF₀ hF₁ hdim hA hS hSymm c
  rw [key]
  simp only [hk]

/-- **Exceptional weights are isolated.** Let `B = J (d/dt - A)` be the asymptotic operator of a
chord. There is `δ₀ > 0` such that every weight `c` with `0 < |c| < δ₀` is nonexceptional:
`Ψ_c(1) F₀` and `F₁` are transverse, for the propagator `Ψ_c` of `w' = (S + c J⁻¹) w`. -/
theorem exists_pos_forall_disjoint_map_dysonSeriesLeft :
    ∃ δ₀ > 0, ∀ c : ℝ, c ≠ 0 → |c| < δ₀ →
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁ := by
  obtain ⟨c₀, hc₀⟩ := exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator hJ
    hJinv hF₀ hF₁ hdim hA hS hSymm
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 <| eventually_nhdsWithin_iff.1 <|
    ContinuousLinearMap.eventually_isInvertible_smul_sub
      (A := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) isCompactOperator_valueL hc₀
      (0 : ℝ)
  exact ⟨δ₀, hδ₀, fun c hc0 hc ↦
    (isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS c).1 <|
      ContinuousLinearMap.isInvertible_sub_comm.1 <|
        hball (by rwa [Real.dist_eq, sub_zero]) hc0⟩

/-- **Weights below the spectral gap at a degenerate chord.** Let `B = J (d/dt - A)` be the
asymptotic operator of a chord with propagator `Ψ` of `w' = S w`, and let `δ > 0` be such that every
weight `c ≠ 0` with `|c| ≤ δ` is nonexceptional. For every continuous slope `λ` with limits `-δ` at
`-∞` and `δ` at `∞`, such as the slope of the weight `e^(δ |s|)` smoothed near `0`, the trajectory
operator `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` of the weighted trivial strip has index
`-dim (Ψ(1) F₀ ∩ F₁)`: the only exceptional weight crossed between `-δ` and `δ` is `0`. It is
Fredholm by `TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ c ∈ Icc (-δ) δ, c ≠ 0 →
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    {lam : ℝ → ℝ} (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 (-δ)))
    (htop : Tendsto lam atTop (𝓝 δ)) (AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
      -(finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  rw [index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum hJ hJinv hF₀ hF₁
      hdim hA hS hSymm hlam hbot htop
      (hgap _ (left_mem_Icc.2 (neg_le_self hδ.le)) (neg_ne_zero.2 hδ.ne'))
      (hgap _ (right_mem_Icc.2 (neg_le_self hδ.le)) hδ.ne') AL hAL,
    Ioo_eq_empty_of_le (neg_le_self hδ.le), finsum_mem_empty, zero_sub,
    finsum_mem_inter_support_eq' _ _ {0} fun c hc ↦ ⟨fun hcI ↦ ?_, fun h ↦ ?_⟩,
    finsum_mem_singleton]
  · have h0 : (fun t ↦ S t + (0 : ℝ) • J.inverse) = S := funext fun t ↦ by simp
    rw [h0]
  · -- The other weights in `(-δ, δ)` contribute nothing.
    by_contra hc0
    rw [Function.mem_support, (hgap c (Ioo_subset_Icc_self hcI) hc0).eq_bot, finrank_bot,
      Nat.cast_zero] at hc
    exact hc rfl
  · rw [mem_singleton_iff.1 h]
    exact ⟨neg_lt_zero.2 hδ, hδ⟩

/-- **Small weights at a degenerate chord.** Let `B = J (d/dt - A)` be the asymptotic operator of
a chord with propagator `Ψ` of `w' = S w`. There is `δ₀ > 0` such that for every `0 < δ < δ₀` and
every continuous slope `λ` with limits `-δ` at `-∞` and `δ` at `∞`, such as the slope of the weight
`e^(δ |s|)` smoothed near `0`, the trajectory operator `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` of the
weighted trivial strip is Fredholm of index `-dim (Ψ(1) F₀ ∩ F₁)`. -/
theorem
    exists_pos_isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul_and_index_eq_neg_finrank :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ lam : ℝ → ℝ, Continuous lam → Tendsto lam atBot (𝓝 (-δ)) →
      Tendsto lam atTop (𝓝 δ) → ∀ AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀,
        AL =ᵐ[μ₀] (fun s ↦
          (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) →
        (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).IsFredholm ∧
          (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
            -(finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_pos_forall_disjoint_map_dysonSeriesLeft hJ hJinv hF₀ hF₁ hdim
    hA hS hSymm
  refine ⟨δ₀, hδ₀, fun δ hδ lam hlam hbot htop AL hAL ↦ ?_⟩
  -- Every weight in `[-δ, δ]` other than `0` is nonexceptional.
  have hgap' (c : ℝ) (hc : c ∈ Icc (-δ) δ) (hc0 : c ≠ 0) :=
    hgap c hc0 ((abs_le.2 hc).trans_lt hδ.2)
  exact ⟨isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul hJ hJinv hF₀ hF₁ hdim hA hS
    hSymm hlam hbot htop (hgap' _ (left_mem_Icc.2 (neg_le_self hδ.1.le)) (neg_ne_zero.2 hδ.1.ne'))
    (hgap' _ (right_mem_Icc.2 (neg_le_self hδ.1.le)) hδ.1.ne') hAL,
    index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm hδ.1 hgap' hlam hbot htop AL hAL⟩

end PathSobolev

end TauCeti
