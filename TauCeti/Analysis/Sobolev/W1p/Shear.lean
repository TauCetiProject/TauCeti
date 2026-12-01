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
coordinate by a Lipschitz function of the others.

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
    (lipschitzWith_shearAlong hν hγ).locallyLipschitz.locallyLipschitzOn fun x _ => by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_shearAlong hν hγ)

/-- **Lipschitz shears act on `W^{1,p}`.** For `‖ν‖ ≤ 1`, a `K`-Lipschitz `γ` invariant along `ν`
and open sets with `U = Φ⁻¹(V)` for the shear `Φ = shearAlong γ ν`, precomposition `u ↦ u ∘ Φ` is
an isomorphism from `W^{1,p}(V)` onto `W^{1,p}(U)`, with inverse precomposition with the inverse
shear `shearAlong (-γ) ν` (`TauCeti.W1p.compShearAlongEquivL_symm`). Both directions have norm at
most `1 + K` (`TauCeti.W1p.norm_compShearAlongEquivL_le`). -/
def W1p.compShearAlongEquivL (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    W1p μ V p ≃L[ℝ] W1p μ U p :=
  .ofContinuousLinearMap (compShearAlongL μ hν hγ hγν hUV)
    (compShearAlongL μ hν hγ.neg (neg_apply_add_smul_eq hγν) (by
      ext x
      rw [mem_preimage, hUV, mem_preimage, shearAlong_shearAlong_neg hγν, SetLike.mem_coe]))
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
  refine ((compShearAlongL μ hν hγ hγν hUV).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact (W1p.norm_compMeasurePreservingL_le _ _ _ _).trans_eq
    (max_eq_right (le_add_of_nonneg_right K.coe_nonneg))

/-- The inverse of precomposition with the shear by `γ` is precomposition with the shear by `-γ`.
-/
theorem W1p.compShearAlongEquivL_symm (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (hVU : (V : Set E) = shearAlong (-γ) ν ⁻¹' U) :
    (W1p.compShearAlongEquivL (p := p) μ hν hγ hγν hUV).symm =
      W1p.compShearAlongEquivL μ hν hγ.neg (neg_apply_add_smul_eq hγν) hVU := by
  ext v
  rw [W1p.compShearAlongEquivL, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, compShearAlongEquivL_apply]

end ShearAlong

/-! ### Graph flattening -/

section GraphFlattening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : E → ℝ} {K : ℝ≥0}

omit [InnerProductSpace ℝ E] in
/-- The height `x ↦ -γ x.snd` of graph flattening is `K`-Lipschitz when `γ` is. -/
private theorem lipschitzWith_neg_comp_snd (hγ : LipschitzWith K γ) :
    LipschitzWith K fun x : WithLp 2 (ℝ × E) => -γ x.snd :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_neg_neg]
    refine (hγ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.sub_snd]
    exact WithLp.norm_snd_le (x := x - y)

/-- The height `x ↦ -γ x.snd` of graph flattening is invariant along the normal direction. -/
private theorem neg_comp_snd_add_smul (x : WithLp 2 (ℝ × E)) (t : ℝ) :
    -γ (x + t • WithLp.toLp 2 ((1 : ℝ), (0 : E))).snd = -γ x.snd := by
  simp

omit [InnerProductSpace ℝ E] in
/-- The normal direction `(1, 0)` is a unit vector. -/
private theorem norm_toLp_one_zero : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ ≤ 1 := by
  rw [WithLp.norm_toLp_fst, norm_one]

variable [FiniteDimensional ℝ E]

/-- The gradient of the height `x ↦ -γ x.snd` of graph flattening is `(0, -∇γ x.snd)`, at every
point: where `γ` is not differentiable at `x.snd`, neither is the height at `x`, and both gradients
vanish. -/
private theorem gradient_neg_comp_snd (x : WithLp 2 (ℝ × E)) :
    ∇ (fun z : WithLp 2 (ℝ × E) => -γ z.snd) x = WithLp.toLp 2 ((0 : ℝ), -∇ γ x.snd) := by
  by_cases hγx : DifferentiableAt ℝ γ x.snd
  · refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
    refine ((hγx.hasFDerivAt.comp x (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt).neg).congr_fderiv ?_
    ext h
    simp [WithLp.prod_inner_apply, inner_gradient_left]
  · have hx : ¬DifferentiableAt ℝ (fun z : WithLp 2 (ℝ × E) => -γ z.snd) x := fun hd => by
      -- `γ = -(height) ∘ (y ↦ (x.fst, y))` would be differentiable at `x.snd`.
      refine hγx ?_
      have hi : HasFDerivAt (fun y : E => WithLp.toLp 2 (x.fst, y))
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.inr ℝ ℝ E) x.snd := by
        refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp x.snd
          ((hasFDerivAt_const x.fst x.snd).prodMk (hasFDerivAt_id x.snd))).congr_fderiv ?_
        ext h
        simp
      have hd' := (hd.comp x.snd (by simpa using hi.differentiableAt)).neg
      simpa [Function.comp_def] using hd'
    rw [gradient_eq_zero_of_not_differentiableAt hx,
      gradient_eq_zero_of_not_differentiableAt hγx, neg_zero, Prod.mk_zero_zero, WithLp.toLp_zero]

variable [MeasurableSpace E] [BorelSpace E]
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
  W1p.compShearAlongEquivL μ norm_toLp_one_zero (lipschitzWith_neg_comp_snd hγ)
    neg_comp_snd_add_smul (by rwa [← coe_graphFlattening_eq_shearAlong γ hγ.continuous])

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
    (by rwa [← coe_graphFlattening_eq_shearAlong γ hγ.continuous]) u] with x hx
  rw [W1p.compGraphFlatteningEquivL, hx, gradient_neg_comp_snd,
    ← coe_graphFlattening_eq_shearAlong γ hγ.continuous]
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
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (hVU : (V : Set (WithLp 2 (ℝ × E))) = graphFlattening (-γ) hγ.neg.continuous ⁻¹' U) :
    (W1p.compGraphFlatteningEquivL (p := p) μ hγ hUV).symm =
      W1p.compGraphFlatteningEquivL μ hγ.neg hVU := by
  -- The shear by `-(-γ (·).snd)` is graph flattening by `-γ`, up to unfolding `Pi.neg`.
  rw [W1p.compGraphFlatteningEquivL, W1p.compShearAlongEquivL_symm _ _ _ _ _
    (hVU.trans (congrArg (· ⁻¹' (U : Set (WithLp 2 (ℝ × E))))
      (coe_graphFlattening_eq_shearAlong (-γ) hγ.neg.continuous)))]
  rfl

end GraphFlattening

end TauCeti
