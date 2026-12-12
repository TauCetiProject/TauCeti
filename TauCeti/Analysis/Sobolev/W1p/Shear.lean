/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Volume
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp.Lipschitz

/-!
# Sobolev functions under Lipschitz shears

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`ν ∈ E` with `‖ν‖ ≤ 1`, and let `γ : E → ℝ` be `K`-Lipschitz and invariant along `ν`. The shear

`Φ = TauCeti.shearAlong γ ν`, `Φ z = z + γ z • ν`,

is a bijection of `E` with inverse the shear by `-γ`; both are `(1 + K)`-Lipschitz and preserve
`μ` (`TauCeti.measurePreserving_shearAlong`), and the Jacobian determinant of `Φ` is `1` almost
everywhere (`TauCeti.ae_det_fderiv_shearAlong_eq_one`). For open sets `U` and `V = Φ(U)`, that is
`U = Φ⁻¹(V)`, this file proves that precomposition with `Φ` is an isomorphism of Banach spaces

`TauCeti.W1p.compShearAlongEquivL : W^{1,p}(V) ≃L[ℝ] W^{1,p}(U)`, `u ↦ u ∘ Φ`,

for every `1 ≤ p ≤ ∞`, of norm at most `1 + K` in both directions, whose inverse is precomposition
with the inverse shear (`TauCeti.W1p.compShearAlongEquivL_symm`). The weak gradient obeys the
chain rule `∇(u ∘ Φ) = DΦᵀ (∇u ∘ Φ)` almost everywhere, which for `DΦ = id + ν ⊗ Dγ` reads

`∇(u ∘ Φ)(z) = ∇u(Φ z) + ⟪ν, ∇u(Φ z)⟫ ∇γ(z)`

(`TauCeti.W1p.gradient_compShearAlongEquivL_ae`). With `E = ℝⁿ`, `ν` a standard basis vector and
`γ` a Lipschitz function of the other `n - 1` coordinates, this is the shear that moves one
coordinate by a Lipschitz function of the others. Separately, when `γ` is differentiable with
`‖Dγ‖ ≤ K`, any `v ∈ W^{1,p}(U')` whose gradient is `DΦ* (∇u ∘ Φ)` a.e. on `U'` satisfies the
`L^q` gradient transfer `∇v ∈ L^q(t)` and `‖∇v‖_{L^q(t)} ≤ (1 + K) ‖∇u‖_{L^q(S)}` on every
`t ⊆ U' ∩ Φ⁻¹(S)` (`TauCeti.W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong`).

On the product `ℝ × E`, graph flattening `Φ (t, y) = (t - γ y, y)` (`TauCeti.graphFlattening`) is
the shear along the normal direction `(1, 0)` by `-γ (·).snd`
(`TauCeti.coe_graphFlattening_eq_shearAlong`), so precomposition with it is an isomorphism
`TauCeti.W1p.compGraphFlatteningEquivL : W^{1,p}(V) ≃L[ℝ] W^{1,p}(U)` for `U = Φ⁻¹(V)` and every
`K`-Lipschitz `γ`, with inverse precomposition with `(t, y) ↦ (t + γ y, y)`
(`TauCeti.W1p.compGraphFlatteningEquivL_symm`) and weak gradient

`∇(u ∘ Φ)(t, y) = (∂ₜu(Φ (t, y)), ∇_y u(Φ (t, y)) - ∂ₜu(Φ (t, y)) ∇γ(y))`

(`TauCeti.W1p.gradient_compGraphFlatteningEquivL_ae`). These are the changes of variables that
flatten the boundary of a Lipschitz domain near a boundary point, and that straighten, inside the
flattened boundary, the interface between two parts of it. For `U` the region above the graph of `γ`
and `V` the half-space `{0 < t}`, the inverse of this isomorphism is the flattening isomorphism
`TauCeti.W1p.normalEpigraphEquivL` of the trace theory.

## The argument

The shear is Lipschitz and measure-preserving, so
`TauCeti.W1p.compMeasurePreservingL` applies to it and to its inverse, with the derivative bound
`‖DΦ‖ ≤ 1 + K` coming from the Lipschitz constant; the two composites are the identity because the
two shears are mutually inverse. The weak gradient given there is `(DΦ)† (∇u ∘ Φ)`; at the points
where `γ` is differentiable, almost every point by Rademacher's theorem
(`LipschitzWith.ae_differentiableAt`), `DΦ = id + ν ⊗ Dγ` (`TauCeti.fderiv_shearAlong`), whose
adjoint is `g ↦ g + ⟪ν, g⟫ ∇γ`. For graph flattening the height `-γ (·).snd` has gradient
`(0, -∇γ (·).snd)` at every point.

## Main declarations

* `TauCeti.W1p.compShearAlongEquivL`: precomposition with a Lipschitz shear, with
  `TauCeti.W1p.value_compShearAlongEquivL_ae`, `TauCeti.W1p.gradient_compShearAlongEquivL_ae`,
  `TauCeti.W1p.norm_compShearAlongEquivL_le` and `TauCeti.W1p.compShearAlongEquivL_symm`.
* `TauCeti.W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong`: for a differentiable shear with
  `‖Dγ‖ ≤ K`, transfers `∇u ∈ L^q(S)` to `∇v ∈ L^q(t)` with factor `1 + K` for any `v` whose
  gradient is `DΦ* (∇u ∘ Φ)` a.e. on `U'`.
* `TauCeti.W1p.compGraphFlatteningEquivL`: precomposition with graph flattening, with
  `TauCeti.W1p.value_compGraphFlatteningEquivL_ae`,
  `TauCeti.W1p.gradient_compGraphFlatteningEquivL_ae`,
  `TauCeti.W1p.norm_compGraphFlatteningEquivL_le` and `TauCeti.W1p.compGraphFlatteningEquivL_symm`.

## References

* W. P. Ziemer, *Weakly Differentiable Functions*, §2.2 (Sobolev functions under bi-Lipschitz
  changes of variables).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.4 and §5.5 (flattening the boundary).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### Shears along a direction -/

section ShearAlong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : E → ℝ} {ν : E} {K : ℝ≥0} {U V : Opens E}

/-- Precomposition with the shear by a `K`-Lipschitz function, as a bounded operator of norm at most
`1 + K`. -/
private def compShearAlongL (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    W1p μ V p →L[ℝ] W1p μ U p :=
  W1p.compMeasurePreservingL (M := 1 + K)
    (measurePreserving_shearAlong μ hγ.continuous.measurable hγν) hUV
    (lipschitzWith_shearAlong hν hγ).locallyLipschitz.locallyLipschitzOn fun x _ =>
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_shearAlong hν hγ)).trans_eq
        (NNReal.coe_add 1 K)

/-- **Lipschitz shears act on `W^{1,p}`.** For `‖ν‖ ≤ 1`, a `K`-Lipschitz `γ` invariant along `ν`
and open sets with `U = Φ⁻¹(V)` for the shear `Φ = shearAlong γ ν`, precomposition `u ↦ u ∘ Φ` is
an isomorphism from `W^{1,p}(V)` onto `W^{1,p}(U)`, with inverse precomposition with the inverse
shear `shearAlong (-γ) ν` (`TauCeti.W1p.compShearAlongEquivL_symm`). Both directions have norm at
most `1 + K` (`TauCeti.W1p.norm_compShearAlongEquivL_le`). -/
def W1p.compShearAlongEquivL (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    W1p μ V p ≃L[ℝ] W1p μ U p :=
  .ofContinuousLinearMap (compShearAlongL μ hν hγ hγν hUV)
    (compShearAlongL μ hν hγ.neg (neg_apply_add_smul_eq hγν)
      (eq_preimage_shearAlong_neg_of_eq_preimage hγν hUV))
    (ContinuousLinearMap.ext fun u => W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _
      _ _ _ _ (fun x _ => shearAlong_neg_shearAlong hγν x) u)
    (ContinuousLinearMap.ext fun v => W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _
      _ _ _ _ (fun x _ => shearAlong_shearAlong_neg hγν x) v)

private theorem compShearAlongEquivL_apply (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.compShearAlongEquivL μ hν hγ hγν hUV u = compShearAlongL μ hν hγ hγν hUV u :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) u

/-- The value of `u ∘ Φ` is the value of `u` composed with the shear `Φ = shearAlong γ ν`. -/
theorem W1p.value_compShearAlongEquivL_ae (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.value (W1p.compShearAlongEquivL μ hν hγ hγν hUV u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (shearAlong γ ν x) := by
  rw [compShearAlongEquivL_apply, compShearAlongL]
  exact W1p.value_compMeasurePreservingL_ae _ _ _ _ u

/-- **The chain rule for a Lipschitz shear.** The weak gradient of `u ∘ Φ`, `Φ = shearAlong γ ν`,
is `DΦᵀ (∇u ∘ Φ)`, that is `∇u(Φ x) + ⟪ν, ∇u(Φ x)⟫ ∇γ(x)` at almost every `x ∈ U`. -/
theorem W1p.gradient_compShearAlongEquivL_ae (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.gradient (W1p.compShearAlongEquivL μ hν hγ hγν hUV u) =ᵐ[μ.restrict U] fun x =>
      W1p.gradient u (shearAlong γ ν x) + ⟪ν, W1p.gradient u (shearAlong γ ν x)⟫_ℝ • ∇ γ x := by
  rw [compShearAlongEquivL_apply, compShearAlongL]
  filter_upwards [W1p.gradient_compMeasurePreservingL_ae _ _ _ _ u,
    ae_restrict_of_ae (hγ.ae_differentiableAt (μ := μ))] with x hx hγx
  refine hx.trans ?_
  rw [fderiv_shearAlong hγx]
  -- The adjoint of `id + ν ⊗ Dγ(x)` is `g ↦ g + ⟪ν, g⟫ ∇γ(x)`, tested against every `h`.
  refine ext_inner_right ℝ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
    inner_gradient_left]
  simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    real_inner_comm ν]
  ring

/-- Precomposition with the shear multiplies the `W^{1,p}` norm by at most `1 + K`. -/
theorem W1p.norm_compShearAlongEquivL_le (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    ‖W1p.compShearAlongEquivL μ hν hγ hγν hUV u‖ ≤ (1 + K) * ‖u‖ := by
  rw [compShearAlongEquivL_apply]
  -- Naming the exponent `p` lets the norm instances of `W1p` be found without a metavariable.
  refine ((compShearAlongL (p := p) μ hν hγ hγν hUV).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact (W1p.norm_compMeasurePreservingL_le _ _ _ _).trans_eq
    (max_eq_right (le_add_of_nonneg_right K.coe_nonneg))

/-- The inverse of precomposition with the shear by `γ` is precomposition with the shear by `-γ`.
-/
theorem W1p.compShearAlongEquivL_symm (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    (W1p.compShearAlongEquivL (p := p) μ hν hγ hγν hUV).symm =
      W1p.compShearAlongEquivL μ hν hγ.neg (neg_apply_add_smul_eq hγν)
        (eq_preimage_shearAlong_neg_of_eq_preimage hγν hUV) := by
  ext v
  rw [W1p.compShearAlongEquivL, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, compShearAlongEquivL_apply]

end ShearAlong

/-- **The flattened gradient in `L^q`.** If `v ∈ W^{1,p}(U')` has gradient `DΦ* (∇u ∘ Φ)` on `U'`,
for the shear `Φ = shearAlong γ ν` with `‖ν‖ ≤ 1` by a differentiable function `γ` invariant along
`ν` with `‖Dγ‖ ≤ K`, and `∇u ∈ L^q(S)`, then `∇v ∈ L^q(t)` and
`‖∇v‖_{L^q(t)} ≤ (1 + K) ‖∇u‖_{L^q(S)}` for every `t ⊆ U' ∩ Φ⁻¹(S)`, since `‖DΦ*‖ ≤ 1 + K` and `Φ`
preserves `μ`. -/
theorem W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : E → ℝ} {ν : E} {K : ℝ≥0}
    (hν : ‖ν‖ ≤ 1) (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {S t : Set E} (hS : MeasurableSet S)
    (htU' : t ⊆ U') (htS : t ⊆ shearAlong γ ν ⁻¹' S) {u : W1p μ Ω p} {v : W1p μ U' p}
    (hv : ∀ᵐ y ∂μ.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient u) q (μ.restrict S)) :
    MemLp (W1p.gradient v) q (μ.restrict t) ∧
      eLpNorm (W1p.gradient v) q (μ.restrict t) ≤
        ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient u) q (μ.restrict S) :=
  memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong hγ.continuous.measurable hγν hS htS
    hu ((Lp.aestronglyMeasurable (W1p.gradient v)).mono_measure
      (Measure.restrict_mono htU' le_rfl)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset htU' hv] with y hy
      rw [hy]
      exact norm_adjoint_fderiv_shearAlong_apply_le hν (hγ y) (hK y) _)

/-! ### Graph flattening -/

section GraphFlattening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : E → ℝ} {K : ℝ≥0}

/-- The height `x ↦ -γ x.snd` of graph flattening is invariant along the normal direction. -/
private theorem neg_comp_snd_add_smul (x : WithLp 2 (ℝ × E)) (t : ℝ) :
    -γ (x + t • WithLp.toLp 2 ((1 : ℝ), (0 : E))).snd = -γ x.snd := by
  simp

omit [InnerProductSpace ℝ E] in
/-- The normal direction `(1, 0)` is a unit vector. -/
private theorem norm_toLp_one_zero : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ ≤ 1 := by
  rw [WithLp.norm_toLp_fst, norm_one]

omit [InnerProductSpace ℝ E] in
/-- The height `x ↦ -γ x.snd` of graph flattening is `K`-Lipschitz when `γ` is. -/
private theorem lipschitzWith_neg_comp_snd (hγ : LipschitzWith K γ) :
    LipschitzWith K fun x : WithLp 2 (ℝ × E) => -γ x.snd :=
  (hγ.comp WithLp.prod_lipschitzWith_snd).neg.weaken (mul_one K).le

/-- A preimage under graph flattening is the preimage under the corresponding shear. -/
private theorem eq_preimage_shearAlong_of_eq_preimage_graphFlattening (hγ : Continuous γ)
    {U V : Set (WithLp 2 (ℝ × E))} (hUV : U = graphFlattening γ hγ ⁻¹' V) :
    U = shearAlong (fun x : WithLp 2 (ℝ × E) => -γ x.snd)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) ⁻¹' V := by
  rwa [← coe_graphFlattening_eq_shearAlong γ hγ]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (WithLp 2 (ℝ × E))) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U V : Opens (WithLp 2 (ℝ × E))}

/-- **Flattening a Lipschitz graph acts on `W^{1,p}`.** For a `K`-Lipschitz `γ` and open sets with
`U = Φ⁻¹(V)` for graph flattening `Φ (t, y) = (t - γ y, y)`, precomposition `u ↦ u ∘ Φ` is an
isomorphism from `W^{1,p}(V)` onto `W^{1,p}(U)`, with inverse precomposition with
`(t, y) ↦ (t + γ y, y)` (`TauCeti.W1p.compGraphFlatteningEquivL_symm`). Both directions have norm at
most `1 + K` (`TauCeti.W1p.norm_compGraphFlatteningEquivL_le`). -/
def W1p.compGraphFlatteningEquivL (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V) :
    W1p μ V p ≃L[ℝ] W1p μ U p :=
  W1p.compShearAlongEquivL μ norm_toLp_one_zero
    (lipschitzWith_neg_comp_snd hγ) neg_comp_snd_add_smul
    (eq_preimage_shearAlong_of_eq_preimage_graphFlattening hγ.continuous hUV)

/-- The value of `u ∘ Φ` is the value of `u` composed with graph flattening `Φ`. -/
theorem W1p.value_compGraphFlatteningEquivL_ae (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    W1p.value (W1p.compGraphFlatteningEquivL μ hγ hUV u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (graphFlattening γ hγ.continuous x) := by
  rw [W1p.compGraphFlatteningEquivL, coe_graphFlattening_eq_shearAlong]
  exact W1p.value_compShearAlongEquivL_ae μ _ _ _ _ u

/-- **The chain rule for graph flattening.** For `Φ (t, y) = (t - γ y, y)`, the weak gradient of
`u ∘ Φ` at almost every `x = (t, y) ∈ U` is `DΦᵀ (∇u(Φ x)) = (g₀, g₁ - g₀ ∇γ(y))`, where
`(g₀, g₁) = ∇u(Φ x)`. -/
theorem W1p.gradient_compGraphFlatteningEquivL_ae (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    W1p.gradient (W1p.compGraphFlatteningEquivL μ hγ hUV u) =ᵐ[μ.restrict U] fun x =>
      WithLp.toLp 2 ((W1p.gradient u (graphFlattening γ hγ.continuous x)).fst,
        (W1p.gradient u (graphFlattening γ hγ.continuous x)).snd -
          (W1p.gradient u (graphFlattening γ hγ.continuous x)).fst • ∇ γ x.snd) := by
  filter_upwards [W1p.gradient_compShearAlongEquivL_ae μ norm_toLp_one_zero
    (lipschitzWith_neg_comp_snd hγ) neg_comp_snd_add_smul
    (eq_preimage_shearAlong_of_eq_preimage_graphFlattening hγ.continuous hUV) u] with x hx
  have hgrad := gradient_comp_snd (𝕜 := ℝ) (E := ℝ) (-γ) x
  simp only [Pi.neg_apply] at hgrad
  rw [W1p.compGraphFlatteningEquivL, hx, hgrad, ← coe_graphFlattening_eq_shearAlong γ hγ.continuous]
  apply (WithLp.ext_iff 2).2
  apply Prod.ext <;> simp [WithLp.prod_inner_apply, sub_eq_add_neg]

/-- Precomposition with graph flattening multiplies the `W^{1,p}` norm by at most `1 + K`. -/
theorem W1p.norm_compGraphFlatteningEquivL_le (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    ‖W1p.compGraphFlatteningEquivL μ hγ hUV u‖ ≤ (1 + K) * ‖u‖ := by
  rw [W1p.compGraphFlatteningEquivL]
  exact W1p.norm_compShearAlongEquivL_le μ _ _ _ _ u

/-- The inverse of precomposition with graph flattening by `γ` is precomposition with graph
flattening by `-γ`, the inverse homeomorphism `(t, y) ↦ (t + γ y, y)`. -/
theorem W1p.compGraphFlatteningEquivL_symm (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V) :
    (W1p.compGraphFlatteningEquivL (p := p) μ hγ hUV).symm =
      W1p.compGraphFlatteningEquivL μ hγ.neg (by
        rw [← graphFlattening_symm γ hγ.continuous, hUV, Homeomorph.preimage_symm,
          Homeomorph.image_preimage]) := by
  -- The shear by `-(-γ (·).snd)` is graph flattening by `-γ`, up to unfolding `Pi.neg`.
  rw [W1p.compGraphFlatteningEquivL, W1p.compShearAlongEquivL_symm]
  rfl

end GraphFlattening

end TauCeti
