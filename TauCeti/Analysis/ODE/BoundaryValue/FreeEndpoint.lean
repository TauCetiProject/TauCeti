/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.WeightCrossing
public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint.Basic

/-!
# Free endpoint variables on the trivial strip over a chord

Let `X` be a finite-dimensional real inner product space with an invertible skew-adjoint operator
`J`, let `F₀` and `F₁` be subspaces of `X` isotropic for `ω(u, v) = ⟪J u, v⟫` with
`dim F₀ + dim F₁ = dim X`, and let `B = J (d/dt - A) : H1 F₀ F₁ → L²((0, 1], X)` be the asymptotic
operator of a chord from `F₀` to `F₁`, symmetric through the compact value map `ι`
(`TauCeti.Analysis.ODE.BoundaryValue.WeightCrossing`). The linearized Floer operator along the
stationary strip over the chord, on the space weighted by `exp w` and conjugated back to the
unweighted one, is the trajectory operator `u ↦ (ι ∘ u)' + (B - w'(s) ι) u` of the path of shifts
of `B`.

At a degenerate chord `B` has the kernel `Ψ(1) F₀ ∩ F₁`, for the propagator `Ψ` of `w' = S w`, and a
decay weight `e^(δ |s|)` below the nonzero exceptional weights makes the weighted trivial strip
Fredholm of index `-dim (Ψ(1) F₀ ∩ F₁)`: it only sees the solutions decaying to `0`. The solutions
converging to a nonzero `v ∈ ker B` are recovered by adjoining `v` as a free endpoint variable,
extended into the strip by a cutoff `χ`, as in
`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.FreeEndpoint.Basic`:

`D_extended (u, v) = D_B u + D_B (χ • v)`.

In the weighted coordinates the free variables enter through the end-tail map
`TauCeti.WeakDerivStep.endTailL w χ ι C hmem`. The index statements below hold for any such map,
with any weight `w`, cutoffs `χ`, coefficient `C` and end tails satisfying the weighted-tail
condition `hmem`, because the adjoined map has finite-dimensional domain. The extension
`D_B (χ • v)` of the trivial strip itself is the case of the constant coefficient `C = fun _ ↦ B`
and a weight `w` with `w' = λ`. There the weighted image `exp w • χ' • ι v` of `χ • v` lies in `L²`
for every free variable `v ∈ ker B`, every continuous weight and every cutoff whose derivative has
compact support (`TauCeti.memLp_endTail_const`), so `hmem` holds without any decay hypothesis. The
declarations named below are in the namespace `TauCeti.PathSobolev`.

* **The extended strip for nonexceptional slope limits.** When the limits `c±` of the slope are
  nonexceptional weights, the weighted strip is Fredholm
  (`isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`), hence so is every extension by
  finitely many finite-dimensional spaces of free variables
  (`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`), and the index is that of the
  weighted strip plus the dimensions of the spaces of free variables
  (`index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL`).
* **Small weights at a degenerate chord.** For a decay weight whose slopes `∓δ` at `∓∞` lie below
  every nonzero exceptional weight, as every small `δ` does
  (`exists_pos_forall_disjoint_map_dysonSeriesLeft`), the extended operator has index
  `-dim (Ψ(1) F₀ ∩ F₁) + ∑ i, dim K i`
  (`index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_neg_finrank_add`).
  With the free variables `ker B` attached through each cutoff of a finite family `κ` the index is
  `(card κ - 1) dim (Ψ(1) F₀ ∩ F₁)`
  (`index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_ker`). This is a numerical
  identity for any cutoffs and coefficient. For the trivial strip, with `κ = Fin 2`, end cutoffs
  adding up to `1` and `C = fun _ ↦ B`, it reads `dim (Ψ(1) F₀ ∩ F₁)`, the dimension of the family
  of constant strips at the points of the clean intersection: the constant strip at `v ∈ ker B` is
  the free variable `v` at both ends with the zero weighted path, which then lies in the kernel of
  the extended operator (`TauCeti.WeakDerivStep.endTailL_eq_zero_of_sum_eq_one`).
* **The constant strips are the whole kernel, and the extended strip is onto.** Take a `C¹` decay
  weight `w` whose slope `w'` tends to `∓δ` at `∓∞`, so `λ = w'`, a cutoff `χ 0` equal to `1` near
  `-∞` and `0` near `+∞`, and `χ 1 = 1 - χ 0`. Then `(ξ, v)` lies in the kernel of the extended
  trivial strip exactly when `ξ = 0` and `v 0 = v 1`
  (`familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_zero_iff`): the kernel is
  the family of constant strips, of dimension `dim (Ψ(1) F₀ ∩ F₁)`
  (`finrank_ker_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL`). As this is also
  the index, the extended strip is onto
  (`surjective_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL`): the trivial strip
  over a clean intersection is regular in the Morse–Bott sense. These are the strip cases of
  `TauCeti.WeakDerivStep.coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul` and
  `TauCeti.WeakDerivStep.surjective_coprod_endTailL_of_forall_isInvertible_sub_smul`.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (weighted spaces with asymptotic
  kernel elements adjoined).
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
  {κ : Type*} [Fintype κ] {w : ℝ → ℝ} {χ : κ → ℝ → ℝ} {C : ℝ → H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁}

variable (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
  (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
  (hdim : finrank ℝ F₀ + finrank ℝ F₁ = finrank ℝ X)
  (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
  (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
include hJ hJinv hF₀ hF₁ hdim hA hS hSymm

section Transverse

variable {K : κ → Submodule ℝ (H1 F₀ F₁)} [∀ i, FiniteDimensional ℝ (K i)]
  {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
  (htop : Tendsto lam atTop (𝓝 ctop))
  (hbot' : Disjoint
    (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + cbot • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
  (htop' : Disjoint
    (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + ctop • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
  {AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
  (hAL : AL =ᵐ[μ₀] fun s ↦
    (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁)
  (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) (valueL F₀ F₁) C v) 2)
include hlam hbot htop hbot' htop' hAL

/-- **The index of the extended trivial strip over a chord.** Let `B = J (d/dt - A)` be the
asymptotic operator of a chord and let `λ` be a continuous slope whose limits `c±` at `±∞` are
nonexceptional weights. Adjoining to the weighted trivial strip
`u ↦ (ι ∘ u)' + (B - λ(s) ι) u` free endpoint variables in finite-dimensional spaces `K i`, through
any end tails `endTail w (χ i) ι C` satisfying the weighted-tail condition `hmem`, gives an
operator of index the sum of the dimensions of `Ψ_c(1) F₀ ∩ F₁` over `c ∈ (c₊, c₋)`, minus their
sum over `c ∈ (c₋, c₊)`, plus `∑ i, dim K i`. The extension `D_B (χ • v)` of the strip itself is
the case `C = fun _ ↦ B` with `w' = λ`. The extended operator is Fredholm by
`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional` applied to
`TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL :
    ContinuousLinearMap.index
      (E := ↥(WeakDerivStep volume ⊤ 2 ((valueL F₀ F₁).compLpL 2 μ₀)) × Π i, K i)
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).coprod
        (WeakDerivStep.endTailL w χ (valueL F₀ F₁) C hmem)) =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) +
        ∑ i, (finrank ℝ (K i) : ℤ) := by
  rw [WeakDerivStep.index_coprod_endTailL
      (isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul hJ hJinv hF₀ hF₁ hdim hA hS hSymm
        hlam hbot htop hbot' htop' hAL),
    index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum hJ hJinv hF₀ hF₁
      hdim hA hS hSymm hlam hbot htop hbot' htop' AL hAL]

end Transverse

section Degenerate

variable {δ : ℝ} (hδ : 0 < δ)
  (hgap : ∀ c ∈ Icc (-δ) δ, c ≠ 0 →
    Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
  {lam : ℝ → ℝ} (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 (-δ)))
  (htop : Tendsto lam atTop (𝓝 δ)) {AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
  (hAL : AL =ᵐ[μ₀] fun s ↦
    (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁)
include hδ hgap hlam hbot htop hAL

/-- **Free endpoint variables at a degenerate chord.** Let `B = J (d/dt - A)` be the asymptotic
operator of a chord with propagator `Ψ` of `w' = S w`, and let `δ > 0` be smaller than every
nonzero exceptional weight, as every small `δ` is
(`TauCeti.PathSobolev.exists_pos_forall_disjoint_map_dysonSeriesLeft`). For every continuous slope
`λ` with limits `-δ` at `-∞` and `δ` at `∞`, such as the slope of the decay weight `e^(δ |s|)`
smoothed near `0`, adjoining to the weighted trivial strip free endpoint variables in
finite-dimensional spaces `K i`, through any end tails `endTail w (χ i) ι C` satisfying the
weighted-tail condition `hmem`, gives an operator of index `-dim (Ψ(1) F₀ ∩ F₁) + ∑ i, dim K i`. It
is Fredholm by `ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional` applied to
`TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_neg_finrank_add
    {K : κ → Submodule ℝ (H1 F₀ F₁)} [∀ i, FiniteDimensional ℝ (K i)]
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (endTail w (χ i) (valueL F₀ F₁) C v) 2) :
    ContinuousLinearMap.index
      (E := ↥(WeakDerivStep volume ⊤ 2 ((valueL F₀ F₁).compLpL 2 μ₀)) × Π i, K i)
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).coprod
        (WeakDerivStep.endTailL w χ (valueL F₀ F₁) C hmem)) =
      -(finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) +
        ∑ i, (finrank ℝ (K i) : ℤ) := by
  rw [WeakDerivStep.index_coprod_endTailL
      (isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul hJ hJinv hF₀ hF₁ hdim hA hS
        hSymm hlam hbot htop
        (hgap _ (left_mem_Icc.2 (neg_le_self hδ.le)) (neg_ne_zero.2 hδ.ne'))
        (hgap _ (right_mem_Icc.2 (neg_le_self hδ.le)) hδ.ne') hAL),
    index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank hJ hJinv hF₀ hF₁ hdim hA
      hS hSymm hδ hgap hlam hbot htop AL hAL]

/-- **The extended trivial strip at a degenerate chord.** Let `B = J (d/dt - A)` be the asymptotic
operator of a chord with propagator `Ψ` of `w' = S w`, so that `ker B` has the dimension of the
clean intersection `Ψ(1) F₀ ∩ F₁`, and let `δ > 0` be smaller than every nonzero exceptional
weight. For every continuous slope `λ` with limits `-δ` at `-∞` and `δ` at `∞`, adjoining to the
weighted trivial strip the free endpoint variables `ker B` through each cutoff `χ i` of a finite
family, with any end tails `endTail w (χ i) ι C` satisfying the weighted-tail condition `hmem`,
gives an operator of index `(card κ - 1) dim (Ψ(1) F₀ ∩ F₁)`. The space `ker B` of free variables
is finite-dimensional by
`TauCeti.PathSobolev.finiteDimensional_ker_compLpL_comp_boundaryValueOperator`. For the trivial
strip itself, with `κ = Fin 2`, cutoffs at the two ends adding up to `1` and `C = fun _ ↦ B`, the
index is `dim (Ψ(1) F₀ ∩ F₁)`, the dimension of the family of constant strips, which lie in the
kernel by `TauCeti.WeakDerivStep.endTailL_eq_zero_of_sum_eq_one`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_ker
    (hmem : ∀ i, ∀ v ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker,
      MemLp (endTail w (χ i) (valueL F₀ F₁) C v) 2) :
    haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm
    ContinuousLinearMap.index
      (E := ↥(WeakDerivStep volume ⊤ 2 ((valueL F₀ F₁).compLpL 2 μ₀)) ×
        Π _ : κ, ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker)
      ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).coprod
        (WeakDerivStep.endTailL w χ (valueL F₀ F₁) C hmem)) =
      (Fintype.card κ - 1 : ℤ) *
        finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) := by
  have := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS hSymm
  rw [index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_neg_finrank_add hJ
    hJinv hF₀ hF₁ hdim hA hS hSymm hδ hgap hlam hbot htop hAL hmem]
  -- The kernel of `B = B - 0 ι` has the dimension of `Ψ(1) F₀ ∩ F₁`.
  have hker := finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf hJ hJinv
    hF₀ hF₁ hdim hA hS hSymm 0
  have h0 : (fun t ↦ S t + (0 : ℝ) • J.inverse) = S := funext fun t ↦ by simp
  have hB : (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - (0 : ℝ) • valueL F₀ F₁ =
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sub_apply, smul_apply, zero_smul, sub_zero]
  rw [h0, hB] at hker
  rw [hker, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Degenerate

section ConstantStrips

variable {δ : ℝ} (hδ : 0 < δ)
  (hgap : ∀ c ∈ Icc (-δ) δ, c ≠ 0 →
    Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
  (hw : ContDiff ℝ 1 w) (hbot : Tendsto (deriv w) atBot (𝓝 (-δ)))
  (htop : Tendsto (deriv w) atTop (𝓝 δ)) {AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
  (hAL : AL =ᵐ[μ₀] fun s ↦
    (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - deriv w s • valueL F₀ F₁)
  {χ : Fin 2 → ℝ → ℝ} (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (hsum : ∀ s, χ 0 s + χ 1 s = 1)
  (hχbot : ∀ᶠ s in atBot, χ 0 s = 1) (hχtop : ∀ᶠ s in atTop, χ 0 s = 0)
include hδ hgap hw hbot htop hAL hχ hsum hχbot hχtop

/-- **The kernel of the extended trivial strip at a degenerate chord is the constant strips.** Let
`B = J (d/dt - A)` be the asymptotic operator of a chord, and let `δ > 0` be smaller than every
nonzero exceptional weight. Give the trivial strip a decay weight `exp w` with slopes `-δ` at
`-∞` and `δ` at `∞`, and adjoin the free variables `ker B` at the two ends, through a cutoff `χ 0`
equal to `1` near `-∞` and `0` near `+∞` and its complement `χ 1 = 1 - χ 0`. Then `(ξ, v)` lies
in the kernel of the extended operator exactly when `ξ = 0` and `v 0 = v 1`: the kernel is the
family of constant strips at the points of `ker B`, the clean intersection `Ψ(1) F₀ ∩ F₁`. -/
theorem familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_zero_iff
    (hmem : ∀ i, ∀ v ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker,
      MemLp (endTail w (χ i) (valueL F₀ F₁)
        (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) v) 2)
    (ξ : ↥(WeakDerivStep volume ⊤ 2 ((valueL F₀ F₁).compLpL 2 μ₀)))
    (v : Fin 2 → ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker) :
    haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).coprod
        (WeakDerivStep.endTailL w χ (valueL F₀ F₁)
          (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) hmem) (ξ, v) = 0 ↔
      ξ = 0 ∧ v 0 = v 1 :=
  haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
    hSymm
  WeakDerivStep.coprod_endTailL_eq_zero_iff_of_forall_isInvertible_sub_smul
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hδ
    (fun c hc hc0 ↦ (isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA
      hS c).2 (hgap c hc hc0)) hw hbot htop hAL hχ hsum hχbot
    hχtop hmem ξ v

/-- **The constant strips at a degenerate chord form the whole kernel.** Under the hypotheses of
`TauCeti.PathSobolev.familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_zero_iff`,
the kernel of the extended trivial strip has the dimension of the clean intersection
`Ψ(1) F₀ ∩ F₁`. -/
theorem finrank_ker_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL
    (hmem : ∀ i, ∀ v ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker,
      MemLp (endTail w (χ i) (valueL F₀ F₁)
        (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) v) 2) :
    haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm
    finrank ℝ ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).coprod
        (WeakDerivStep.endTailL w χ (valueL F₀ F₁)
          (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) hmem)).ker =
      finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) := by
  have := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
    hSymm
  rw [WeakDerivStep.finrank_ker_coprod_endTailL_eq_finrank_ker
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hδ
    (fun c hc hc0 ↦ (isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA
      hS c).2 (hgap c hc hc0)) hw hbot htop hAL hχ hsum hχbot
    hχtop hmem]
  -- The kernel of `B = B - 0 ι` has the dimension of `Ψ(1) F₀ ∩ F₁`.
  have hker := finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf hJ hJinv
    hF₀ hF₁ hdim hA hS hSymm 0
  have h0 : (fun t ↦ S t + (0 : ℝ) • J.inverse) = S := funext fun t ↦ by simp
  have hB : (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - (0 : ℝ) • valueL F₀ F₁ =
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sub_apply, smul_apply, zero_smul, sub_zero]
  rwa [h0, hB] at hker

/-- **The extended trivial strip at a degenerate chord is onto.** Under the hypotheses of
`TauCeti.PathSobolev.familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_eq_zero_iff`,
the extended operator is surjective: its index `dim (Ψ(1) F₀ ∩ F₁)`
(`TauCeti.PathSobolev.index_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL_ker`)
is the dimension of its kernel, the constant strips, so its cokernel vanishes. The trivial strip
over a clean intersection is cut out transversally in the Morse–Bott sense. -/
theorem surjective_familyDomainTrajectoryOperator_valueL_sub_smul_coprod_endTailL
    (hmem : ∀ i, ∀ v ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker,
      MemLp (endTail w (χ i) (valueL F₀ F₁)
        (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) v) 2) :
    haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm
    Function.Surjective ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁)
      AL).coprod (WeakDerivStep.endTailL w χ (valueL F₀ F₁)
        (fun _ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) hmem)) :=
  haveI := finiteDimensional_ker_compLpL_comp_boundaryValueOperator hJ hJinv hF₀ hF₁ hdim hA hS
    hSymm
  WeakDerivStep.surjective_coprod_endTailL_of_forall_isInvertible_sub_smul
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hδ
    (fun c hc hc0 ↦ (isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA
      hS c).2 (hgap c hc hc0)) hw hbot htop hAL hχ hsum hχbot
    hχtop hmem isCompactOperator_valueL

end ConstantStrips

end PathSobolev

end TauCeti
