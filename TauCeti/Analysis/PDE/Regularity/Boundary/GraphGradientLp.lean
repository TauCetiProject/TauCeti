/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.PDE.Regularity.Boundary.GradientLp
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# The `W^{1,p}` estimate up to a differentiable graph

Let `ν` be a unit vector of `ℝ^{n+1}` and let `γ : ℝ^{n+1} → ℝ` be differentiable, invariant under
translation along `ν`, with `‖Dγ‖ ≤ K`. Then `Ω = {x | γ x < ⟪x, ν⟫}` is the region above the graph
of a differentiable Lipschitz function over the hyperplane `ν^⊥`, a `C¹` graph when `Dγ` is
continuous. Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω` and solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`,

that is `∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every `v ∈ H¹₀(Ω)`, with `G ∈ Lᵖ(Ω)`. This file
proves the `W^{1,p}` estimate up to the curved boundary,

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)}`, `2 < p < ∞`,

for every such `u` whose gradient lies in `Lᵖ` and vanishes off a set `s` on which the
coefficients are close to a constant elliptic matrix `A` and `Dγ` is close to a constant
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph`). The constant `C` and the
tolerance `δ` depend only on `n`, `p`, the ellipticity constants `λ, Λ` of `A` and the bound `K`.
For `Dγ` continuous at a point `x₀` of the graph (for instance a `C¹` graph) and coefficients
continuous up to the boundary at `x₀`, `s` can be a small ball centred at `x₀` and `A = a(x₀)`:
this is the estimate for solutions supported near a boundary point, the local piece that a
partition of unity can assemble into a global `W^{1,p}` estimate on a domain with `C¹` boundary.
Only the oscillation of `Dγ` on `s` enters, not a modulus of continuity of `Dγ`, so beyond this
continuity no Hölder or Dini condition on the boundary is needed. It is the curved
counterpart of the flat-boundary estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`.

The estimate also holds for local solutions near a boundary point `x₀` of any open `Ω` whose
boundary, inside `B(x₀, 2R)`, is the graph: if `Ω ∩ B(x₀, 2R) = {γ < ⟪·, ν⟫} ∩ B(x₀, 2R)`,
`u ∈ H¹(Ω)` solves the equation in `Ω` and vanishes on `∂Ω ∩ B(x₀, 2R)`, and on `B(x₀, R)` the
coefficients are close to `A` and `Dγ` to `Dγ(x₀)`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θR))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, R))} + |B(x₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, R))})`

(`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le_of_graph`), with
`C`, `δ` and `θ` depending only on `n`, `p`, `λ`, `Λ` and `K`. This is the curved counterpart of
the local estimate near a flat boundary portion
`TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le`, and the estimate at
the boundary points that a covering argument assembles into the `W^{1,p}` estimate on a bounded
domain with `C¹` boundary.

## The argument

The shear `Φ = TauCeti.shearAlong γ ν`, `Φ y = y + γ y ν`, maps the half-space
`H = {0 < ⟪y, ν⟫}` onto `Ω`, with inverse the shear `Ψ` by `-γ`. Its derivative is a transvection,
of Jacobian determinant one (`TauCeti.det_fderiv_shearAlong`), so `Φ` preserves volume
(`TauCeti.measurePreserving_shearAlong`), and `DΨ(Φ y)` is the inverse of `DΦ(y)`, of norm at most
`1 + K`. The flattened function `v = u ∘ Φ` vanishes off `H`, and solves
`-∂ᵢ(a'ⁱʲ ∂ⱼv) = -div G'` weakly in `H`
(`TauCeti.PDE.energyFormH1_compL_eq_setIntegral_add_setIntegral_inner`), with
`a'(y) = DΨ(Φ y) a(Φ y) DΨ(Φ y)ᵀ` and `G'(y) = DΨ(Φ y) G(Φ y)`. Where `∇v` does not vanish, `a'`
is close to the constant matrix `A' = DΨ(x₀) A DΨ(x₀)ᵀ`, which is uniformly elliptic with constants
depending on `λ, Λ, K`, so the flat estimate bounds `‖∇v‖_{Lᵖ}` by `‖G'‖_{Lᵖ(H)}`. Since `Φ`
preserves volume and `DΦ`, `DΨ` are bounded by `1 + K`, the norms of `∇u` and `∇v`, and of `G` and
`G'`, agree up to factors `1 + K`.

For the local estimate, `u` is first extended by zero across the graph to `w ∈ H¹(B(x₀, R))`
(`TauCeti.PDE.exists_w1p_ball_forall_energyFormH1_eq`). The shear maps the ball
`B(y₀, R / (1 + K))` about `y₀ = Ψ x₀` into `B(x₀, R)`, and `w ∘ Φ` there vanishes off `H` and
solves the transformed equation in the half-ball, so the half-ball estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_inter_le` applies to it. The inverse shear maps
`B(x₀, θR) ∩ Ω` back into the smaller half-ball on which that estimate holds.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (flattening the boundary) and Section 9.5 (the `W^{2,p}` estimate near the boundary,
  by flattening and freezing the coefficients).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008 (`Lᵖ` estimates for divergence-form
  equations near the boundary).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The flattening shear -/

section Shear

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- The principal coefficient transformed by the shear `Φ = shearAlong γ ν` is measurable on the
half-space `H = Φ⁻¹(Ω)` when the coefficient is measurable on `Ω`. -/
private theorem aestronglyMeasurable_pullbackPrincipal_shearAlong (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {Ω H : Opens E}
    (hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict Ω)) :
    AEStronglyMeasurable (pullbackPrincipal (shearAlong γ ν) a) (volume.restrict H) := by
  have hΦd := differentiable_shearAlong (ν := ν) hγ
  have hΨd := differentiable_shearAlong (ν := ν) hγ.neg
  set S : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y))
  have hS : AEStronglyMeasurable S (volume.restrict H) :=
    Matrix.continuous_toEuclideanCLM_symm.comp_aestronglyMeasurable ((measurable_fderiv ℝ _).comp
      hΦd.continuous.measurable).aestronglyMeasurable
  -- Since `|det DΦ| = 1`, the transformed coefficient is `S (a ∘ Φ) Sᵀ`.
  refine ((hS.mul (ha.comp_measurePreserving hmp)).mul
    ((Continuous.matrix_transpose continuous_id).comp_aestronglyMeasurable hS)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  -- The inverse Jacobian matrix of `Φ` at `y` is the Jacobian matrix of `Ψ` at `Φ y`.
  have hinv : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ (shearAlong γ ν) y))⁻¹ = S y := by
    simp only [S]
    rw [← toEuclideanCLM_inv_fderiv_of_invOn (U := ⊤) (V := ⊤) hΦd.differentiableOn
      (mapsTo_univ _ _) hΨd.differentiableOn (fun x _ => shearAlong_shearAlong_neg hγν x)
      (fun x _ => shearAlong_neg_shearAlong hγν x) (mem_univ y), StarAlgEquiv.symm_apply_apply]
  simp only [pullbackPrincipal_apply, abs_det_fderiv_shearAlong hγ hγν y, one_smul, hinv,
    Function.comp_apply, Pi.mul_apply, id_eq]

/-- **The flattened constant coefficient is elliptic.** For a constant matrix `A`, uniformly
elliptic with constants `λ, Λ`, and a shear `Φ = shearAlong γ ν` by a function with derivative
bounded by `K`, the constant matrix `A' = DΦ(z)⁻¹ A DΦ(z)⁻ᵀ` is uniformly elliptic with constants
`λ / (1 + K)²` and `(1 + K)^(n + 1) (1 + K)² Λ`. -/
private theorem uniformlyEllipticOn_pullbackPrincipal_shearAlong_const (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn univ (fun _ : E => A) lam Lam) (z : E) :
    UniformlyEllipticOn univ (fun _ : E => pullbackPrincipal (shearAlong γ ν) (fun _ => A) z)
      (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam) := by
  have h := hA.pullbackPrincipal (Φ := shearAlong γ ν) (L' := 1 + K) (s := {z}) (mapsTo_univ _ _)
    (singleton_nonempty z) (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y))
    (fun y _ w => ?_) one_pos (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
  · obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 h
    exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun _ _ => h3 (mem_singleton z)⟩
  · -- `w = DΨ(Φ y) (DΦ(y) w)` with `‖DΨ‖ ≤ 1 + K`.
    calc ‖w‖ = ‖fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
          (fderiv ℝ (shearAlong γ ν) y w)‖ := by
          rw [← ContinuousLinearMap.comp_apply, fderiv_shearAlong_neg_comp_fderiv hγν (hγ _) (hγ _),
            ContinuousLinearMap.id_apply]
      _ ≤ (1 + K) * ‖fderiv ℝ (shearAlong γ ν) y w‖ :=
          ContinuousLinearMap.le_of_opNorm_le _
            (norm_fderiv_shearAlong_neg_le hν.le (hγ _) (hK _)) _

/-- **The flattened coefficient is close to the flattened constant.** Let `Φ = shearAlong γ ν`
and `Ψ = shearAlong (-γ) ν`. If at the point `Φ y` the coefficient `a` is within `δ` of the
constant `A`, whose bilinear form has norm at most `M`, and `Dγ` is within `δ` of `Dγ(x₀)`, then
the transformed coefficient `a'(y)` is within `δ ((1 + K)² + 2 M (1 + K))` of the constant
`A' = DΨ(x₀) A DΨ(x₀)ᵀ`. -/
private theorem norm_matrixBilinearForm_pullbackPrincipal_sub_le (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M δ : ℝ} {x₀ y : E}
    (hA : ‖matrixBilinearForm A‖ ≤ M)
    (ha : ‖matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A‖ ≤ δ)
    (hγx₀ : ‖fderiv ℝ γ (shearAlong γ ν y) - fderiv ℝ γ x₀‖ ≤ δ) :
    ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) a y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A)
          (shearAlong (-γ) ν x₀))‖ ≤ δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by
  set T := fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)
  set T₀ := fderiv ℝ (shearAlong (-γ) ν) x₀
  have hT₀ : fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν (shearAlong (-γ) ν x₀)) = T₀ := by
    rw [shearAlong_shearAlong_neg hγν]
  rw [matrixBilinearForm_pullbackPrincipal_eq_bilinearComp a
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ y) (hγ _)),
    matrixBilinearForm_pullbackPrincipal_eq_bilinearComp (fun _ => A)
      (fderiv_shearAlong_neg_comp_fderiv hγν (hγ (shearAlong (-γ) ν x₀)) (hγ _)), hT₀,
    abs_det_fderiv_shearAlong hγ hγν, abs_det_fderiv_shearAlong hγ hγν, one_smul, one_smul]
  -- `T - T₀ = (Dγ(x₀) - Dγ(Φ y)) ν`, of norm at most `δ`.
  have hdiff : T - T₀ = (fderiv ℝ γ x₀ - fderiv ℝ γ (shearAlong γ ν y)).smulRight ν := by
    ext w
    simp only [T, T₀, fderiv_shearAlong (hγ.neg _), fderiv_neg, add_sub_add_left_eq_sub, sub_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, neg_smul, sub_neg_eq_add, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sub_smul, PiLp.sub_apply]
    abel
  have hTT : ‖T.adjoint - T₀.adjoint‖ ≤ δ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, hdiff, ContinuousLinearMap.norm_smulRight_apply,
      hν, mul_one, norm_sub_rev]
    exact hγx₀
  have hT (z : E) : ‖(fderiv ℝ (shearAlong (-γ) ν) z).adjoint‖ ≤ 1 + K :=
    (LinearIsometryEquiv.norm_map _ _).trans_le (norm_fderiv_shearAlong_neg_le hν.le (hγ _) (hK _))
  have hδ : 0 ≤ δ :=
    (norm_nonneg (matrixBilinearForm (a (shearAlong γ ν y)) - matrixBilinearForm A)).trans ha
  have hM : 0 ≤ M := (norm_nonneg (matrixBilinearForm A)).trans hA
  -- Split the difference into three terms, each bounded by
  -- `ContinuousLinearMap.norm_bilinearComp_le`.
  set B := matrixBilinearForm (a (shearAlong γ ν y))
  set B₀ := matrixBilinearForm A
  have hsplit : B.bilinearComp T.adjoint T.adjoint - B₀.bilinearComp T₀.adjoint T₀.adjoint =
      (B - B₀).bilinearComp T.adjoint T.adjoint +
        B₀.bilinearComp (T.adjoint - T₀.adjoint) T.adjoint +
        B₀.bilinearComp T₀.adjoint (T.adjoint - T₀.adjoint) := by
    ext ξ η
    simp [map_sub]
  rw [hsplit]
  refine le_trans (@norm_add₃_le (E →L[ℝ] E →L[ℝ] ℝ) _ _ _ _) (le_trans
    (add_le_add_three (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)
      (ContinuousLinearMap.norm_bilinearComp_le _ _ _)) ?_)
  calc _ ≤ δ * (1 + K) * (1 + K) + M * δ * (1 + K) + M * (1 + K) * δ := by
        gcongr <;> exact hT _
    _ = δ * ((1 + K) ^ 2 + 2 * M * (1 + K)) := by ring

/-- **The flattened function.** Precomposition with the shear `Φ = shearAlong γ ν` maps
`u ∈ H¹(ℝ^{n+1})` to some `v ∈ H¹(ℝ^{n+1})` with value `u ∘ Φ` and gradient `DΦ* (∇u ∘ Φ)`. -/
private theorem exists_value_and_gradient_compL_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) (u : W1p volume (⊤ : Opens E) 2) :
    ∃ v : W1p volume (⊤ : Opens E) 2,
      (∀ᵐ y, W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      ∀ᵐ y, W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y)) := by
  have hmaps : MapsTo (shearAlong γ ν) ((⊤ : Opens E) : Set E) ((⊤ : Opens E) : Set E) :=
    fun _ _ => trivial
  have hinj : InjOn (shearAlong γ ν) ((⊤ : Opens E) : Set E) := (injective_shearAlong hγν).injOn
  have hΦL (y : E) (_ : y ∈ ((⊤ : Opens E) : Set E)) :=
    norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)
  have hdet (y : E) (_ : y ∈ ((⊤ : Opens E) : Set E)) :=
    (abs_det_fderiv_shearAlong hγ hγν y).ge
  refine ⟨W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top
      (differentiable_shearAlong hγ).differentiableOn hinj hmaps hΦL one_pos hdet u, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1
      (W1p.value_compL_ae _ ENNReal.ofNat_ne_top (differentiable_shearAlong hγ).differentiableOn
        hinj hmaps hΦL one_pos hdet u)] with y hy
    exact hy trivial
  · filter_upwards [(ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1
      (W1p.gradient_compL_ae _ ENNReal.ofNat_ne_top (differentiable_shearAlong hγ).differentiableOn
        hinj hmaps hΦL one_pos hdet u)] with y hy
    exact hy trivial

/-- **The flattened equation.** If `u ∈ H¹(ℝ^{n+1})` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in
`Ω = Φ(H)`, for the shear `Φ = shearAlong γ ν`, then a function `v` with value `u ∘ Φ` solves
`-∂ᵢ(a'ⁱʲ ∂ⱼv) = -div G'` weakly in `H`, with the transformed coefficient `a'` and datum `G'`. -/
private theorem energyFormH1_pullbackPrincipal_shearAlong_eq (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E} (hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E} {u v : W1p volume (⊤ : Opens E) 2}
    (hv : ∀ᵐ y, W1p.value v y = W1p.value u (shearAlong γ ν y))
    (hu : ∀ w : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (w : W1p volume Ω 2) =
        ∫ x in Ω, ⟪G x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ)
    (w : W1p0 volume H 2) :
    energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 (W1p.restrictL (le_top : H ≤ ⊤) v)
        (w : W1p volume H 2) =
      ∫ y in H, ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (w : W1p volume H 2) y⟫_ℝ := by
  have hmaps : MapsTo (shearAlong γ ν) H Ω := hpre ▸ mapsTo_preimage _ _
  have hΨmaps : MapsTo (shearAlong (-γ) ν) Ω H := fun x hx => by
    rw [← hpre, mem_preimage, shearAlong_shearAlong_neg hγν]
    exact hx
  have hinj : InjOn (shearAlong γ ν) H := (injective_shearAlong hγν).injOn
  have hΦL (y : E) (_ : y ∈ (H : Set E)) := norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)
  have hdet (y : E) (_ : y ∈ (H : Set E)) := (abs_det_fderiv_shearAlong hγ hγν y).ge
  -- The weak equation of `u` in the form of the change of variables theorem, with `f = 0`.
  have hu' : ∀ w : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (w : W1p volume Ω 2) =
        ∫ y in Ω, (0 : E → ℝ) y * W1p.value (w : W1p volume Ω 2) y ∂volume +
          ∫ y in Ω, ⟪G y, W1p.gradient (w : W1p volume Ω 2) y⟫_ℝ ∂volume := fun w => by
    simpa using hu w
  -- On `H` the restriction of `v` is `u ∘ Φ`, the change of variables of `u` on `Ω`.
  have hvw : W1p.restrictL (le_top : H ≤ ⊤) v = W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top
      (differentiable_shearAlong hγ).differentiableOn hinj hmaps hΦL one_pos hdet
      (W1p.restrictL (le_top : Ω ≤ ⊤) u) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) v, ae_restrict_of_ae hv,
      W1p.value_compL_ae (shearAlong γ ν) ENNReal.ofNat_ne_top
        (differentiable_shearAlong hγ).differentiableOn hinj hmaps hΦL one_pos hdet
        (W1p.restrictL (le_top : Ω ≤ ⊤) u),
      hmpH.quasiMeasurePreserving.ae (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u)]
      with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  simpa [hvw] using energyFormH1_compL_eq_setIntegral_add_setIntegral_inner (mu := volume)
    (differentiable_shearAlong hγ).differentiableOn hinj hmaps hΦL one_pos hdet
    (differentiable_shearAlong hγ.neg).differentiableOn hΨmaps
    (fun y _ => norm_fderiv_shearAlong_neg_le hν.le (hγ y) (hK y)) one_pos
    (fun y _ => (abs_det_fderiv_shearAlong hγ.neg (neg_apply_add_smul_eq hγν) y).ge)
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun x _ => shearAlong_shearAlong_neg hγν x) hu' w

/-- **Gradients under the shear.** If `∇v = DΦ* (∇u ∘ Φ)` for the shear `Φ = shearAlong γ ν`,
then `‖∇u ∘ Φ‖ ≤ (1 + K) ‖∇v‖` pointwise, since `DΨ(Φ ·)* ∘ DΦ* = id` for the inverse shear `Ψ`. -/
private theorem norm_gradient_comp_shearAlong_le (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {g h : E → E} {y : E}
    (hy : h y = (fderiv ℝ (shearAlong γ ν) y).adjoint (g (shearAlong γ ν y))) :
    ‖g (shearAlong γ ν y)‖ ≤ (1 + K) * ‖h y‖ := by
  calc ‖g (shearAlong γ ν y)‖ =
        ‖(fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)).adjoint
          ((fderiv ℝ (shearAlong γ ν) y).adjoint (g (shearAlong γ ν y)))‖ := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
          fderiv_comp_fderiv_shearAlong_neg hγν (hγ _) (hγ _), ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.id_apply]
    _ ≤ (1 + K) * ‖h y‖ := by
        rw [hy]
        exact ContinuousLinearMap.le_of_opNorm_le _ ((LinearIsometryEquiv.norm_map _ _).trans_le
          (norm_fderiv_shearAlong_neg_le hν.le (hγ _) (hK _))) _

/-- **Gradients in `Lᵖ` under the shear.** If `h = DΦ* (g ∘ Φ)` for the shear `Φ = shearAlong γ ν`
and `g ∈ Lᵖ`, then `h ∈ Lᵖ` and `‖g‖_{Lᵖ} ≤ (1 + K) ‖h‖_{Lᵖ}`, since `Φ` preserves volume. -/
private theorem memLp_and_eLpNorm_le_of_eq_adjoint_shearAlong (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {g h : E → E} {p : ℝ≥0∞} (hh : AEStronglyMeasurable h volume)
    (hgh : ∀ᵐ y, h y = (fderiv ℝ (shearAlong γ ν) y).adjoint (g (shearAlong γ ν y)))
    (hg : MemLp g p volume) :
    MemLp h p volume ∧ eLpNorm g p volume ≤ ENNReal.ofReal (1 + K) * eLpNorm h p volume := by
  have hmp := measurePreserving_shearAlong volume hγ hγν
  refine ⟨(hg.comp_measurePreserving hmp).of_le_mul (c := 1 + K) hh ?_, ?_⟩
  · filter_upwards [hgh] with y hy
    rw [hy, Function.comp_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((LinearIsometryEquiv.norm_map _ _).trans_le
      (norm_fderiv_shearAlong_le hν.le (hγ y) (hK y))) _
  · rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.aestronglyMeasurable.comp_measurePreserving hmp)
      (hgh.mono fun y hy => norm_gradient_comp_shearAlong_le hν hγ hγν hK hy) p

/-- **Divergence data under the shear.** For the shear `Φ = shearAlong γ ν` carrying `H` onto `Ω`,
the transformed datum `G' = DΨ(Φ ·) (G ∘ Φ)` lies in `L^q(H)` when `G ∈ L^q(Ω)`, with
`‖G'‖_{L^q(H)} ≤ (1 + K) ‖G‖_{L^q(Ω)}`. -/
private theorem memLp_pullbackDrift_shearAlong_and_eLpNorm_le (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E} (hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {G : E → E} {q : ℝ≥0∞} (hG : MemLp G q (volume.restrict Ω)) :
    MemLp (pullbackDrift (shearAlong γ ν) G) q (volume.restrict H) ∧
      eLpNorm (pullbackDrift (shearAlong γ ν) G) q (volume.restrict H) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G q (volume.restrict Ω) := by
  have hmaps : MapsTo (shearAlong γ ν) H Ω := hpre ▸ mapsTo_preimage _ _
  have hG' := memLp_pullbackDrift (differentiable_shearAlong hγ).differentiableOn hmaps
    (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
    (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
    (differentiable_shearAlong hγ.neg).differentiableOn
    (fun y _ => norm_fderiv_shearAlong_neg_le hν.le (hγ y) (hK y))
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun x _ => shearAlong_shearAlong_neg hγν x) hG
  refine ⟨hG', ?_⟩
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmpH]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hG'.aestronglyMeasurable ?_ q
  -- `G'(y) = |det DΦ(y)| DΨ(Φ y) G(Φ y)` with `|det DΦ| = 1` and `‖DΨ‖ ≤ 1 + K`.
  filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with y hy
  rw [pullbackDrift_eq_of_invOn (differentiable_shearAlong hγ).differentiableOn hmaps
    (differentiable_shearAlong hγ.neg).differentiableOn
    (fun x _ => shearAlong_shearAlong_neg hγν x) (fun y _ => shearAlong_neg_shearAlong hγν y) G hy,
    abs_det_fderiv_shearAlong hγ hγν y, one_smul, Function.comp_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_shearAlong_neg_le hν.le (hγ _) (hK _)) _

end Shear

/-! ### The estimate -/

/-- **The `W^{1,p}` estimate up to a differentiable graph, near an elliptic matrix.** Let
`2 < p < ∞`, `0 < λ ≤ Λ` and `K ≥ 0`. There are constants `C` and `δ > 0`, depending only on `n`,
`p`, `λ`, `Λ` and `K`, with the following property. Let `ν` be a unit vector, let `γ` be
differentiable, invariant under translation along `ν`, with `‖Dγ‖ ≤ K`, and let
`Ω = {x | γ x < ⟪x, ν⟫}` be the region above its graph. Let `A` be a constant matrix, uniformly
elliptic with constants `λ, Λ` and not necessarily symmetric, and let `s` be a measurable set on
which `Dγ` is within `δ` of `Dγ(x₀)` and on whose part in `Ω` the bilinear form of `a`, measurable
on `Ω`, is within `δ` of that of `A`, in operator norm. Let `u ∈ H¹(ℝ^{n+1})` vanish off `Ω`, let
`∇u` vanish off `s`, and let `u` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟨G, ∇v⟩` for every `v ∈ H¹₀(Ω)`, with `G ∈ Lᵖ(Ω)`. If `∇u` lies in `Lᵖ`,
then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(Ω)}`.

No continuity of `a` or of `Dγ`, and no bound on `a` off `s`, are assumed. For `γ = 0` the region
`Ω` is a half-space and this is the flat estimate
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero`. -/
theorem exists_eLpNorm_gradient_le_of_norm_sub_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {ν : E} {γ : E → ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E} {x₀ : E},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) → MeasurableSet s →
        AEStronglyMeasurable a (volume.restrict Ω) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ s, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ s, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E),
          (∀ᵐ x, x ∉ Ω → W1p.value u x = 0) → (∀ᵐ x, x ∉ s → W1p.gradient u x = 0) →
          (∀ v : W1p0 volume Ω 2,
            energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
              ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
          MemLp (W1p.gradient u : E → E) p volume → MemLp G p (volume.restrict Ω) →
          eLpNorm (W1p.gradient u : E → E) p volume ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C₀, δ₀, hδ₀, hflat⟩ := exists_eLpNorm_gradient_le_of_norm_sub_le_of_ae_gradient_eq_zero
    (n := n) hp hp_top (1 * lam / (1 + K) ^ 2)
    ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  set D : ℝ := (1 + K) ^ 2 + 2 * |Lam| * (1 + K)
  have hD : 0 < D := by positivity
  refine ⟨(1 + K) ^ 2 * C₀, δ₀ / D, div_pos hδ₀ hD, ?_⟩
  intro Ω ν γ a A s x₀ hν hγd hγν hK hΩ hs ha hA hγs has u G hu0 hus hu hgp hGp
  -- The half-space `H = {0 < ⟪y, ν⟫}`, carried onto `Ω` by the shear `Φ = shearAlong γ ν`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := hΩ' ▸ preimage_shearAlong_setOf_lt_inner hν hγν
  have hmp := measurePreserving_shearAlong (ν := ν) volume hγd hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) :=
    hΩ' ▸ measurePreserving_shearAlong_restrict volume hν hγd hγν
  -- The flattened function `v = u ∘ Φ` and the hypotheses of the flat estimate for it.
  obtain ⟨v, hv_val, hv_grad⟩ := exists_value_and_gradient_compL_shearAlong hν hγd hγν hK u
  have hv0 : ∀ᵐ y, y ∉ H → W1p.value v y = 0 := by
    filter_upwards [hv_val, hmp.quasiMeasurePreserving.ae hu0] with y h1 h2 hy
    exact h1.trans (h2 fun h => hy (by rw [← SetLike.mem_coe, ← hpre]; exact h))
  have hvs : ∀ᵐ y, y ∉ shearAlong γ ν ⁻¹' s → W1p.gradient v y = 0 := by
    filter_upwards [hv_grad, hmp.quasiMeasurePreserving.ae hus] with y h1 h2 hy
    rw [h1, h2 hy, map_zero]
  obtain ⟨hvp, hgv⟩ := memLp_and_eLpNorm_le_of_eq_adjoint_shearAlong hν hγd hγν hK
    (by simpa using Lp.aestronglyMeasurable (W1p.gradient v)) hv_grad hgp
  obtain ⟨hG'p, hG'⟩ := memLp_pullbackDrift_shearAlong_and_eLpNorm_le hν hγd hγν hK hpre hmpH hGp
  -- The flat estimate, with the constant matrix `A' = DΨ(x₀) A DΨ(x₀)ᵀ`.
  have hflat' := hflat (H := H) (ν := ν) (c₀ := 0) (a := pullbackPrincipal (shearAlong γ ν) a)
    (A := pullbackPrincipal (shearAlong γ ν) (fun _ => A) (shearAlong (-γ) ν x₀))
    (s := shearAlong γ ν ⁻¹' s) (fun h => by simp [h] at hν) (fun _ => Iff.rfl)
    (hs.preimage (differentiable_shearAlong hγd).continuous.measurable)
    (aestronglyMeasurable_pullbackPrincipal_shearAlong hγd hγν hmpH ha)
    (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν hγd hγν hK hA _)
    (fun y hys hyH => (norm_matrixBilinearForm_pullbackPrincipal_sub_le hν hγd hγν hK
      ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans (le_abs_self Lam))
      (has _ hys (by rw [← SetLike.mem_coe, ← hpre] at hyH; exact hyH)) (hγs _ hys)).trans
      (div_mul_cancel₀ δ₀ hD.ne').le)
    v (pullbackDrift (shearAlong γ ν) G) hv0 hvs
    (energyFormH1_pullbackPrincipal_shearAlong_eq hν hγd hγν hK hpre hmpH hv_val hu) hvp hG'p
  -- Back to `Ω`: the norms of `∇u` and `G` are those of `∇v` and `G'` up to factors `1 + K`.
  calc eLpNorm (W1p.gradient u : E → E) p volume ≤
        ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient v : E → E) p volume := hgv
    _ ≤ ENNReal.ofReal (1 + K) * (C₀ * (ENNReal.ofReal (1 + K) *
          eLpNorm G p (volume.restrict Ω))) :=
        mul_le_mul_right (hflat'.trans (mul_le_mul_right hG' _)) _
    _ = ((1 + K) ^ 2 * C₀ : ℝ≥0) * eLpNorm G p (volume.restrict Ω) := by
        rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_coe_nnreal]
        push_cast
        ring

/-! ### The local estimate near a boundary point -/

section Local

open Metric
open scoped Distributions Gradient

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- A differentiable function with `‖Dγ‖ ≤ K` is `K`-Lipschitz, so the shears by `γ` and `-γ`
are `(1 + K)`-Lipschitz. -/
private theorem lipschitzWith_shearAlong_of_norm_fderiv_le (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) :
    LipschitzWith (1 + K) (shearAlong γ ν) ∧ LipschitzWith (1 + K) (shearAlong (-γ) ν) := by
  have hγL : LipschitzWith K γ := lipschitzWith_of_nnNorm_fderiv_le hγ fun x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hK x
  exact ⟨lipschitzWith_shearAlong hν.le hγL, lipschitzWith_shearAlong hν.le hγL.neg⟩

/-- The shear `Φ = shearAlong γ ν` maps the ball `B(Ψ x₀, ρ / (1 + K))` about the image of `x₀`
under the inverse shear `Ψ = shearAlong (-γ) ν` into `B(x₀, ρ)`. -/
private theorem mapsTo_shearAlong_ball (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) (x₀ : E) (ρ : ℝ) :
    MapsTo (shearAlong γ ν) (ball (shearAlong (-γ) ν x₀) (ρ / (1 + K))) (ball x₀ ρ) := by
  intro y hy
  have h := (lipschitzWith_shearAlong_of_norm_fderiv_le hν hγ hK).1.dist_le_mul y
    (shearAlong (-γ) ν x₀)
  rw [shearAlong_shearAlong_neg hγν] at h
  rw [mem_ball] at hy ⊢
  push_cast at h
  calc dist (shearAlong γ ν y) x₀ ≤ (1 + K) * dist y (shearAlong (-γ) ν x₀) := h
    _ < (1 + K) * (ρ / (1 + K)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ρ := mul_div_cancel₀ ρ (by positivity)

/-- The inverse shear `Ψ = shearAlong (-γ) ν` maps `B(x₀, ρ)` into `B(Ψ x₀, (1 + K) ρ)`. -/
private theorem mapsTo_shearAlong_neg_ball (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) (x₀ : E) (ρ : ℝ) :
    MapsTo (shearAlong (-γ) ν) (ball x₀ ρ) (ball (shearAlong (-γ) ν x₀) ((1 + K) * ρ)) := by
  intro x hx
  have h := (lipschitzWith_shearAlong_of_norm_fderiv_le hν hγ hK).2.dist_le_mul x x₀
  rw [mem_ball] at hx ⊢
  push_cast at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hx (by positivity))

/-- For a unit vector `ν` and `γ` invariant along `ν`, the shear `shearAlong γ ν` maps `y` into the
region `{γ < ⟪·, ν⟫}` above the graph exactly when `y` lies in the half-space `{0 < ⟪·, ν⟫}`. -/
private theorem shearAlong_mem_iff (hν : ‖ν‖ = 1) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    {D H : Opens E} (hD : ∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ) (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ) (y : E) :
    shearAlong γ ν y ∈ D ↔ y ∈ H := by
  rw [hD, hH]
  exact Set.ext_iff.1 (preimage_shearAlong_setOf_lt_inner hν hγν) y

/-- Restricting `w ∘ Φ` to `U₁` is composing the restriction of `w` to `V₁` with `Φ`, for the shear
`Φ = shearAlong γ ν` mapping `U` into `V` and `U₁` into `V₁`. -/
private theorem restrictL_compL_shearAlong (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K)
    {U V U₁ V₁ : Opens E} (hU : U₁ ≤ U) (hV : V₁ ≤ V) (hmaps : MapsTo (shearAlong γ ν) U V)
    (hmaps₁ : MapsTo (shearAlong γ ν) U₁ V₁) (w : W1p volume V 2) :
    W1p.restrictL hU (W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top
      (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hmaps
      (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
      (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) w) =
      W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top
        (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hmaps₁
        (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
        (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) (W1p.restrictL hV w) := by
  have hq := (measurePreserving_shearAlong volume hγ hγν).quasiMeasurePreserving.restrict hmaps₁
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_restrictL_ae (mu := volume) (p := 2) hU _,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
      (W1p.value_compL_ae (shearAlong γ ν) ENNReal.ofNat_ne_top
        (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hmaps
        (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
        (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) w),
    W1p.value_compL_ae (shearAlong γ ν) ENNReal.ofNat_ne_top
      (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hmaps₁
      (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
      (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) (W1p.restrictL hV w),
    hq.ae_eq_comp (W1p.value_restrictL_ae hV w)] with y h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4.symm

/-- **The equation along the shear, on a ball.** Let `V ⊆ B(x₀, R) ∩ D` be the open set that the
inverse shear `Ψ = shearAlong (-γ) ν` maps onto `B(Ψ x₀, R / (1 + K)) ∩ H`. If `w` solves
`-∂ᵢ(aⁱʲ ∂ⱼw) = -div G` in `B(x₀, R) ∩ D`, tested against `H¹₀`, then `w ∘ Φ`,
`Φ = shearAlong γ ν`, solves the transformed equation in `B(Ψ x₀, R / (1 + K)) ∩ H`. -/
private theorem energyFormH1_compL_shearAlong_ball_eq (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {D H : Opens E}
    (hD : ∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ) (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ) {x₀ : E} {R : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E}
    (w : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens E) 2)
    (hweq : ∀ v : W1p0 volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2,
      energyFormH1 a 0 0 (W1p.restrictL inf_le_left w)
        (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) =
          ∫ x in (⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D, ⟪G x, W1p.gradient
            (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) x⟫_ℝ)
    (v : W1p0 volume
      ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2) :
    energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0
        (W1p.restrictL inf_le_left (W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top
          (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn
          (mapsTo_shearAlong_ball hν hγ hγν hK x₀ R)
          (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
          (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) w))
        (v : W1p volume
          ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2) =
      ∫ y in (⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H,
        ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (v : W1p volume
          ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2) y⟫_ℝ := by
  have hΨc := (lipschitzWith_shearAlong_of_norm_fderiv_le hν hγ hK).2.continuous
  let B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let B₁ : Opens E := ⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩
  -- `V = Φ(B₁ ∩ H)`, the part of `B ∩ D` that `Ψ` maps into `B₁ ∩ H`.
  let V : Opens E :=
    ⟨shearAlong (-γ) ν ⁻¹' ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball.preimage hΨc⟩ ⊓ D
  have hVB : V ≤ B ⊓ D := fun x hx => ⟨show x ∈ ball x₀ R by
    simpa only [shearAlong_shearAlong_neg hγν] using
      mapsTo_shearAlong_ball hν hγ hγν hK x₀ R hx.1, hx.2⟩
  have hmaps : MapsTo (shearAlong γ ν) ((B₁ ⊓ H : Opens E) : Set E) V := fun y hy =>
    ⟨show shearAlong (-γ) ν (shearAlong γ ν y) ∈ ball (shearAlong (-γ) ν x₀) (R / (1 + K)) by
      rw [shearAlong_neg_shearAlong hγν]
      exact hy.1,
      (shearAlong_mem_iff hν hγν hD hH y).2 hy.2⟩
  have hΨmaps : MapsTo (shearAlong (-γ) ν) (V : Set E) (B₁ ⊓ H : Opens E) := fun x hx =>
    ⟨hx.1, (shearAlong_mem_iff hν hγν hD hH _).1 (by
      rw [shearAlong_shearAlong_neg hγν]
      exact hx.2)⟩
  -- The equation of `w`, restricted to `V`.
  have hweqV (v : W1p0 volume V 2) :
      energyFormH1 a 0 0 (W1p.restrictL (hVB.trans inf_le_left) w) (v : W1p volume V 2) =
        ∫ y in V, (0 : E → ℝ) y * W1p.value (v : W1p volume V 2) y ∂volume +
          ∫ y in V, ⟪G y, W1p.gradient (v : W1p volume V 2) y⟫_ℝ ∂volume := by
    have h := W1p0.setIntegral_gradient_restrictL_extendByZeroL hVB le_rfl v
      (fun x y => ⟪G x, y⟫_ℝ) (fun x => inner_zero_right _)
    rw [W1p.restrictL_self, inter_eq_right.2 (SetLike.coe_subset_coe.mpr hVB)] at h
    rw [← W1p.restrictL_restrictL inf_le_left hVB, energyFormH1_restrictL, hweq, ← Opens.coe_inf,
      h]
    simp
  -- On `B₁ ∩ H`, the restriction of `w ∘ Φ` is the change of variables of `w` on `V`.
  have hrestr := restrictL_compL_shearAlong hν hγ hγν hK (inf_le_left : B₁ ⊓ H ≤ B₁)
    (hVB.trans inf_le_left) (mapsTo_shearAlong_ball hν hγ hγν hK x₀ R) hmaps w
  have key := energyFormH1_compL_eq_setIntegral_add_setIntegral_inner (mu := volume)
      (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hmaps
      (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
      (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
      (differentiable_shearAlong hγ.neg).differentiableOn hΨmaps
      (fun y _ => norm_fderiv_shearAlong_neg_le hν.le (hγ y) (hK y)) one_pos
      (fun y _ => (abs_det_fderiv_shearAlong hγ.neg (neg_apply_add_smul_eq hγν) y).ge)
      (fun y _ => shearAlong_neg_shearAlong hγν y) (fun x _ => shearAlong_shearAlong_neg hγν x)
      hweqV v
  simp only [pullbackDrift_zero, pullbackDensity_zero, Pi.zero_apply, zero_mul, integral_zero,
    zero_add] at key
  rw [hrestr]
  exact key

/-- **Flattening a local solution.** Let `y₀ = Ψ x₀` be the image of `x₀` under the inverse shear
`Ψ = shearAlong (-γ) ν` and let `r = R / (1 + K)`, so that the shear `Φ = shearAlong γ ν` maps
`B(y₀, r)` into `B(x₀, R)`. If `w ∈ H¹(B(x₀, R))` vanishes off the region `D = {γ < ⟪·, ν⟫}` above
the graph and solves `-∂ᵢ(aⁱʲ ∂ⱼw) = -div G` in `B(x₀, R) ∩ D`, tested against `H¹₀`, then
`w ∘ Φ ∈ H¹(B(y₀, r))` vanishes off the half-space `H = {0 < ⟪·, ν⟫}`, solves the transformed
equation in `B(y₀, r) ∩ H`, and has gradient `DΦ* (∇w ∘ Φ)`. -/
private theorem exists_shearAlong_ball (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {D H : Opens E}
    (hD : ∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ) (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ) {x₀ : E} {R : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E}
    (w : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens E) 2)
    (hw0 : ∀ᵐ x ∂volume.restrict (ball x₀ R), x ∉ D → W1p.value w x = 0)
    (hweq : ∀ v : W1p0 volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2,
      energyFormH1 a 0 0 (W1p.restrictL inf_le_left w)
        (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) =
          ∫ x in (⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D, ⟪G x, W1p.gradient
            (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) x⟫_ℝ) :
    ∃ w₁ : W1p volume (⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) 2,
      (∀ᵐ y ∂volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K))), y ∉ H →
        W1p.value w₁ y = 0) ∧
      (∀ v : W1p0 volume
          ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2,
        energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 (W1p.restrictL inf_le_left w₁)
          (v : W1p volume
            ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2) =
          ∫ y in (⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H,
            ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (v : W1p volume
              ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) ⊓ H) 2) y⟫_ℝ) ∧
      W1p.value w₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)))]
        (fun y => W1p.value w (shearAlong γ ν y)) ∧
      W1p.gradient w₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)))]
        (fun y => (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient w (shearAlong γ ν y))) := by
  have hB₁ : MapsTo (shearAlong γ ν)
      ((⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) : Set E)
      (⟨ball x₀ R, isOpen_ball⟩ : Opens E) := mapsTo_shearAlong_ball hν hγ hγν hK x₀ R
  have hq := (measurePreserving_shearAlong volume hγ hγν).quasiMeasurePreserving.restrict hB₁
  have hv₁ := W1p.value_compL_ae _ ENNReal.ofNat_ne_top
    (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hB₁
    (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
    (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) w
  refine ⟨_, ?_, energyFormH1_compL_shearAlong_ball_eq hν hγ hγν hK hD hH w hweq, hv₁, ?_⟩
  · filter_upwards [hv₁, hq.ae hw0] with y h1 h2 hyH
    rw [h1]
    exact h2 fun h => hyH ((shearAlong_mem_iff hν hγν hD hH y).1 h)
  · exact W1p.gradient_compL_ae _ ENNReal.ofNat_ne_top
      (differentiable_shearAlong hγ).differentiableOn (injective_shearAlong hγν).injOn hB₁
      (fun y _ => norm_fderiv_shearAlong_le hν.le (hγ y) (hK y)) one_pos
      (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge) w

/-- **Norms along the shear.** If `g₁ = DΦ* (g ∘ Φ)` almost everywhere on `B(Ψ x₀, r)`, for the
shear `Φ = shearAlong γ ν` with inverse `Ψ`, then on the part `s ∩ H` of `B(Ψ x₀, r)` that `Φ` maps
into a measurable `t`, `‖g₁‖_{L^q(s ∩ H)} ≤ (1 + K) ‖g‖_{L^q(t)}`. -/
private theorem eLpNorm_le_of_ae_eq_adjoint_shearAlong (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {x₀ : E} {r : ℝ}
    {s t : Set E} (hs : s ⊆ ball (shearAlong (-γ) ν x₀) r) (ht : MeasurableSet t)
    (hst : MapsTo (shearAlong γ ν) s t) {g g₁ : E → E}
    (hg₁m : AEStronglyMeasurable g₁ (volume.restrict s))
    (hg₁ : g₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) r)]
      fun y => (fderiv ℝ (shearAlong γ ν) y).adjoint (g (shearAlong γ ν y))) (q : ℝ≥0∞) :
    eLpNorm g₁ q (volume.restrict s) ≤
      ENNReal.ofReal (1 + K) * eLpNorm g q (volume.restrict t) := by
  have hmp := measurePreserving_shearAlong volume hγ hγν
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun y => g (shearAlong γ ν y)) hg₁m ?_
    q).trans (mul_le_mul_right (hmp.eLpNorm_comp_restrict_le_of_mapsTo ht hst g q) _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hg₁] with y hy
  rw [hy]
  exact ContinuousLinearMap.le_of_opNorm_le _ ((LinearIsometryEquiv.norm_map _ _).trans_le
    (norm_fderiv_shearAlong_le hν.le (hγ y) (hK y))) _

/-- **Back along the shear.** If `g₁ = DΦ* (g ∘ Φ)` almost everywhere on `B(Ψ x₀, r)`, for the
shear `Φ = shearAlong γ ν` with inverse `Ψ`, and `(1 + K) ρ ≤ ρ' ≤ r`, then `Ψ` maps
`B(x₀, ρ) ∩ D` into `B(Ψ x₀, ρ') ∩ H`, and
`‖g‖_{L^q(B(x₀, ρ) ∩ D)} ≤ (1 + K) ‖g₁‖_{L^q(B(Ψ x₀, ρ') ∩ H)}`. -/
private theorem eLpNorm_le_of_ae_eq_adjoint_shearAlong_neg (hν : ‖ν‖ = 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {D H : Opens E} (hD : ∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ)
    (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ) {x₀ : E} {ρ ρ' r : ℝ} (hρ : (1 + K) * ρ ≤ ρ') (hρ' : ρ' ≤ r)
    {g g₁ : E → E} (hgm : AEStronglyMeasurable g (volume.restrict (ball x₀ ρ ∩ D)))
    (hg₁ : g₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) r)]
      fun y => (fderiv ℝ (shearAlong γ ν) y).adjoint (g (shearAlong γ ν y))) (q : ℝ≥0∞) :
    eLpNorm g q (volume.restrict (ball x₀ ρ ∩ D)) ≤
      ENNReal.ofReal (1 + K) *
        eLpNorm g₁ q (volume.restrict (ball (shearAlong (-γ) ν x₀) ρ' ∩ H)) := by
  have hmpΨ := measurePreserving_shearAlong volume hγ.neg (neg_apply_add_smul_eq hγν)
  have hmaps : MapsTo (shearAlong (-γ) ν) (ball x₀ ρ ∩ D) (ball (shearAlong (-γ) ν x₀) ρ' ∩ H) :=
    fun x hx => ⟨ball_subset_ball hρ (mapsTo_shearAlong_neg_ball hν hγ hK x₀ ρ hx.1),
      (shearAlong_mem_iff hν hγν hD hH _).1 (by rw [shearAlong_shearAlong_neg hγν]; exact hx.2)⟩
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => g₁ (shearAlong (-γ) ν x)) hgm ?_
    q).trans (mul_le_mul_right (hmpΨ.eLpNorm_comp_restrict_le_of_mapsTo
      (measurableSet_ball.inter H.isOpen.measurableSet) hmaps g₁ q) _)
  filter_upwards [(hmpΨ.quasiMeasurePreserving.restrict
    fun x hx => ball_subset_ball hρ' (hmaps hx).1).ae hg₁] with x hx
  simpa only [shearAlong_shearAlong_neg hγν] using
    norm_gradient_comp_shearAlong_le hν hγ hγν hK (g := g) (h := g₁) hx

/-- **The flattened problem.** Let `w₁ = w ∘ Φ` on `B(y₀, r)`, `y₀ = Ψ x₀`, `r = R / (1 + K)`, for
the shear `Φ = shearAlong γ ν` with inverse `Ψ`. If on `B(x₀, R)` the derivative `Dγ` is within `δ`
of `Dγ(x₀)` and, on `B(x₀, R) ∩ D`, the coefficient `a` is within `δ` of a constant `A` with
`‖A‖ ≤ M`, then on `B(y₀, r) ∩ H` the transformed coefficient is measurable and within
`δ ((1 + K)² + 2 M (1 + K))` of the transformed constant, and the value of `w₁`, its gradient and
the transformed datum `G'` are controlled in `Lᵖ` by those of `w` and `G` on `B(x₀, R) ∩ D`. -/
private theorem shearAlong_ball_hypotheses (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {D H : Opens E}
    (hD : ∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ) (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ) {x₀ : E} {R δ M : ℝ}
    {p : ℝ≥0∞} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hAM : ‖matrixBilinearForm A‖ ≤ M)
    (hγs : ∀ x ∈ ball x₀ R, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ)
    (has : ∀ x ∈ ball x₀ R, x ∈ D → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    (ham : AEStronglyMeasurable a (volume.restrict (ball x₀ R ∩ D))) {G : E → E}
    (hGp : MemLp G p (volume.restrict (ball x₀ R ∩ D)))
    {w : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens E) 2}
    (hwvp : MemLp (W1p.value w) p (volume.restrict (ball x₀ R ∩ D)))
    {w₁ : W1p volume (⟨ball (shearAlong (-γ) ν x₀) (R / (1 + K)), isOpen_ball⟩ : Opens E) 2}
    (hv₁ : W1p.value w₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)))]
      (fun y => W1p.value w (shearAlong γ ν y)))
    (hg₁ : W1p.gradient w₁ =ᵐ[volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)))]
      (fun y => (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient w (shearAlong γ ν y)))) :
    AEStronglyMeasurable (pullbackPrincipal (shearAlong γ ν) a)
      (volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)) ∧
    (∀ y ∈ ball (shearAlong (-γ) ν x₀) (R / (1 + K)), y ∈ H →
      ‖matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) a y) -
        matrixBilinearForm (pullbackPrincipal (shearAlong γ ν) (fun _ => A)
          (shearAlong (-γ) ν x₀))‖ ≤ δ * ((1 + K) ^ 2 + 2 * M * (1 + K))) ∧
    MemLp (W1p.value w₁) p (volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)) ∧
    (∀ q, eLpNorm (W1p.gradient w₁) q
      (volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)) ≤
        ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient w) q (volume.restrict (ball x₀ R ∩ D))) ∧
    MemLp (pullbackDrift (shearAlong γ ν) G) p
      (volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)) ∧
    eLpNorm (pullbackDrift (shearAlong γ ν) G) p
      (volume.restrict (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G p (volume.restrict (ball x₀ R ∩ D)) := by
  have hΦD := shearAlong_mem_iff hν hγν hD hH
  have hSm : MeasurableSet (ball x₀ R ∩ (D : Set E)) :=
    measurableSet_ball.inter D.isOpen.measurableSet
  have hmapsS : MapsTo (shearAlong γ ν) (ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H)
      (ball x₀ R ∩ D) := fun y hy => ⟨mapsTo_shearAlong_ball hν hγ hγν hK x₀ R hy.1, (hΦD y).2 hy.2⟩
  -- `Φ` carries `U = Φ⁻¹(S)` onto `S = B(x₀, R) ∩ D`, preserving volume.
  let S : Opens E := ⟨ball x₀ R, isOpen_ball⟩ ⊓ D
  let U : Opens E := ⟨shearAlong γ ν ⁻¹' (ball x₀ R ∩ D),
    (isOpen_ball.inter D.isOpen).preimage (differentiable_shearAlong hγ).continuous⟩
  have hmpU : MeasurePreserving (shearAlong γ ν) (volume.restrict U) (volume.restrict S) :=
    (measurePreserving_shearAlong volume hγ hγν).restrict_preimage hSm
  have hUsub : ball (shearAlong (-γ) ν x₀) (R / (1 + K)) ∩ H ⊆ U := fun y hy => hmapsS hy
  obtain ⟨hG'p, hG'le⟩ := memLp_pullbackDrift_shearAlong_and_eLpNorm_le hν hγ hγν hK
    (Ω := S) (H := U) rfl hmpU hGp
  refine ⟨(aestronglyMeasurable_pullbackPrincipal_shearAlong hγ hγν hmpU ham).mono_measure
      (Measure.restrict_mono hUsub le_rfl), fun y hy hyH => ?_, ?_, fun q => ?_,
    hG'p.mono_measure (Measure.restrict_mono hUsub le_rfl),
    (eLpNorm_mono_measure _ (Measure.restrict_mono hUsub le_rfl)).trans hG'le⟩
  · have hx := hmapsS ⟨hy, hyH⟩
    exact norm_matrixBilinearForm_pullbackPrincipal_sub_le hν hγ hγν hK hAM (has _ hx.1 hx.2)
      (hγs _ hx.1)
  · rw [memLp_iff, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₁)]
    exact ((measurePreserving_shearAlong volume hγ hγν).eLpNorm_comp_restrict_le_of_mapsTo hSm
      hmapsS _ p).trans_lt hwvp
  · exact eLpNorm_le_of_ae_eq_adjoint_shearAlong hν hγ hγν hK inter_subset_left hSm hmapsS
      ((Lp.aestronglyMeasurable (W1p.gradient w₁)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)) hg₁ q

/-- The bookkeeping of the constants: if `X ≤ κ Y`, `Y ≤ C₀ (Z + V₁ W)`, `Z ≤ κ G`,
`V₁ ≤ κⁿ⁺¹ V` and `W ≤ κ T` with `1 ≤ κ`, then `X ≤ κⁿ⁺³ C₀ (G + V T)`. -/
private theorem le_pow_mul_mul_add_mul {κ C₀ X Y Z G V V₁ W T : ℝ≥0∞} (n : ℕ) (hκ : 1 ≤ κ)
    (hX : X ≤ κ * Y) (hY : Y ≤ C₀ * (Z + V₁ * W)) (hZ : Z ≤ κ * G) (hV : V₁ ≤ κ ^ (n + 1) * V)
    (hW : W ≤ κ * T) : X ≤ κ ^ (n + 3) * C₀ * (G + V * T) :=
  calc X ≤ κ * (C₀ * (κ * G + κ ^ (n + 1) * V * (κ * T))) :=
        hX.trans (mul_le_mul_right (hY.trans (mul_le_mul_right (add_le_add hZ (mul_le_mul' hV hW))
          _)) _)
    _ = κ * C₀ * (κ * G + κ ^ (n + 2) * (V * T)) := by ring
    _ ≤ κ * C₀ * (κ ^ (n + 2) * G + κ ^ (n + 2) * (V * T)) := by
        gcongr
        exact le_self_pow₀ hκ (by omega)
    _ = κ ^ (n + 3) * C₀ * (G + V * T) := by ring

/-- **The `W^{1,p}` estimate on a ball centred on a differentiable graph**, for a function already
extended by zero across the graph: the curved counterpart of the half-ball estimate
`TauCeti.PDE.exists_eLpNorm_gradient_ball_inter_le`, with `D = {γ < ⟪·, ν⟫}` in place of the
half-space and constants depending also on the bound `K` of `Dγ`. It is the half-ball estimate for
`w ∘ Φ`, `Φ = shearAlong γ ν`, carried back along the inverse shear. -/
private theorem exists_eLpNorm_gradient_ball_inter_le_of_graph {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {D : Opens E} {ν x₀ : E} {γ : E → ℝ} {R : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → (∀ x, x ∈ D ↔ γ x < ⟪x, ν⟫_ℝ) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < R →
        AEStronglyMeasurable a (volume.restrict (ball x₀ R ∩ D)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball x₀ R, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ R, x ∈ D → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (w : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens E) 2) (G : E → E),
          (∀ᵐ x ∂volume.restrict (ball x₀ R), x ∉ D → W1p.value w x = 0) →
          (∀ v : W1p0 volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2,
            energyFormH1 a 0 0 (W1p.restrictL inf_le_left w)
              (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) =
                ∫ x in (⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D, ⟪G x, W1p.gradient
                  (v : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens E) ⊓ D) 2) x⟫_ℝ) →
          MemLp (W1p.value w) p (volume.restrict (ball x₀ R ∩ D)) →
          MemLp (W1p.gradient w) p (volume.restrict (ball x₀ R ∩ D)) →
          MemLp G p (volume.restrict (ball x₀ R ∩ D)) →
          eLpNorm (W1p.gradient w) p (volume.restrict (ball x₀ (θ * R) ∩ D)) ≤
            C * (eLpNorm G p (volume.restrict (ball x₀ R ∩ D)) +
              volume (ball x₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient w) 2 (volume.restrict (ball x₀ R ∩ D))) := by
  obtain ⟨C₀, δ₀, θ₀, hδ₀, hθ₀, hcore⟩ := exists_eLpNorm_gradient_ball_inter_le (n := n) hp hp_top
    (1 * lam / (1 + K) ^ 2) ((1 + K) ^ Fintype.card (Fin (n + 1)) * (1 + K) ^ 2 * Lam)
  have hκ1 : (1 : ℝ) ≤ 1 + K := le_add_of_nonneg_right K.coe_nonneg
  have hκ : (0 : ℝ) < 1 + K := by positivity
  have hM : 0 < (1 + K : ℝ) ^ 2 + 2 * |Lam| * (1 + K) := by positivity
  have hθ1 : min θ₀ 1 / (1 + K : ℝ) ^ 2 ≤ 1 :=
    div_le_one_of_le₀ ((min_le_right _ _).trans (one_le_pow₀ hκ1)) (by positivity)
  refine ⟨(1 + K) ^ (n + 3) * C₀, δ₀ / ((1 + K) ^ 2 + 2 * |Lam| * (1 + K)),
    min θ₀ 1 / (1 + K) ^ 2, div_pos hδ₀ hM, div_pos (lt_min hθ₀ one_pos) (pow_pos hκ 2), hθ1, ?_⟩
  intro D ν x₀ γ R a A hν hγ hγν hK hD hx₀ hR ham hA hγs has w G hw0 hweq hwvp hwgp hGp
  -- Flatten by the shear `Φ = shearAlong γ ν`, onto the half-space `H`.
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  obtain ⟨w₁, hw0₁, hweq₁, hv₁, hg₁⟩ :=
    exists_shearAlong_ball (K := K) hν hγ hγν hK (H := H) hD (fun _ => Iff.rfl) w hw0 hweq
  obtain ⟨ham', hclose, hv₁p, hgle, hG'p, hG'le⟩ := shearAlong_ball_hypotheses hν hγ hγν hK hD
    (H := H) (fun _ => Iff.rfl) ((hA.opNorm_matrixBilinearForm_le (mem_univ x₀)).trans
      (le_abs_self Lam)) hγs has ham hGp hwvp hv₁ hg₁
  have hy₀ : ⟪shearAlong (-γ) ν x₀, ν⟫_ℝ = 0 := by
    rw [real_inner_shearAlong hν, Pi.neg_apply, hx₀]
    ring
  have hmain := hcore (H := H) (c₀ := 0) (fun h => by simp [h] at hν) (fun _ => Iff.rfl) hy₀
    (div_pos hR hκ) ham' (uniformlyEllipticOn_pullbackPrincipal_shearAlong_const hν hγ hγν hK hA _)
    (fun y hy hyH => (hclose y hy hyH).trans (div_mul_cancel₀ δ₀ hM.ne').le) w₁ _ hw0₁ hweq₁ hv₁p
    ((hgle p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwgp)) hG'p
  -- Back along the inverse shear, from `B(Ψ x₀, min θ₀ 1 R / (1 + K))` to `B(x₀, θ R)`.
  have hback := eLpNorm_le_of_ae_eq_adjoint_shearAlong_neg (ρ := min θ₀ 1 / (1 + K) ^ 2 * R)
    (ρ' := min θ₀ 1 * (R / (1 + K))) hν hγ hγν hK hD (H := H) (fun _ => Iff.rfl)
    (le_of_eq (by field_simp)) (mul_le_of_le_one_left (div_pos hR hκ).le (min_le_right _ _))
    ((Lp.aestronglyMeasurable (W1p.gradient w)).mono_measure (Measure.restrict_mono
      (inter_subset_left.trans (ball_subset_ball (mul_le_of_le_one_left hR.le hθ1))) le_rfl)) hg₁ p
  have hmono : eLpNorm (W1p.gradient w₁) p (volume.restrict
      (ball (shearAlong (-γ) ν x₀) (min θ₀ 1 * (R / (1 + K))) ∩ H)) ≤
      eLpNorm (W1p.gradient w₁) p (volume.restrict
        (ball (shearAlong (-γ) ν x₀) (θ₀ * (R / (1 + K))) ∩ H)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_inter_left _ (ball_subset_ball
      (mul_le_mul_of_nonneg_right (min_le_left θ₀ 1) (div_pos hR hκ).le))) le_rfl)
  have hV := Measure.addHaar_ball_div_rpow_le volume x₀ (shearAlong (-γ) ν x₀) hR hκ1
    (e := p.toReal⁻¹ - 2⁻¹) (by linarith [inv_nonneg.2 p.toReal_nonneg])
  have hκE : ENNReal.ofReal (1 + K) = ((1 + K : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_add, ENNReal.coe_one]
  rw [finrank_euclideanSpace_fin, hκE] at hV
  rw [hκE] at hgle hG'le hback
  rw [ENNReal.coe_mul, ENNReal.coe_pow]
  exact le_pow_mul_mul_add_mul n (ENNReal.one_le_coe_iff.2 le_self_add)
    (hback.trans (mul_le_mul_right hmono _)) hmain hG'le hV (hgle 2)

/-- **The local `W^{1,p}` estimate near a differentiable graph.** Let `2 < p < ∞`, `0 < λ ≤ Λ` and
`K ≥ 0`. There are constants `C`, `δ > 0` and `θ > 0`, depending only on `n`, `p`, `λ`, `Λ` and `K`,
with the following property. Let `ν` be a unit vector, let `γ` be differentiable, invariant under
translation along `ν`, with `‖Dγ‖ ≤ K`, and let `x₀` lie on its graph `{γ x = ⟪x, ν⟫}`. Let `Ω` be
open with `Ω ∩ B(x₀, 2R) = {γ x < ⟪x, ν⟫} ∩ B(x₀, 2R)`, so that inside `B(x₀, 2R)` the boundary of
`Ω` is the graph. Suppose that on `B(x₀, R)` the derivative `Dγ` is within `δ` of `Dγ(x₀)`, and the
bilinear form of `a`, measurable on `Ω ∩ B(x₀, R)`, is within `δ` on `Ω ∩ B(x₀, R)` of that of a
constant matrix `A`, uniformly elliptic with constants `λ, Λ` and not necessarily symmetric. Let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, tested against test functions, and vanish
on the boundary portion `∂Ω ∩ B(x₀, 2R)`: `χ u ∈ H¹₀(Ω)` for every smooth `χ` compactly supported
in `B(x₀, 2R)`. If `u`, `∇u` and `G` lie in `Lᵖ(Ω ∩ B(x₀, R))`, then

`‖∇u‖_{Lᵖ(Ω ∩ B(x₀, θR))} ≤`
`  C (‖G‖_{Lᵖ(Ω ∩ B(x₀, R))} + |B(x₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(Ω ∩ B(x₀, R))})`.

Nothing is assumed about the rest of `∂Ω`, nor about `a` away from `Ω ∩ B(x₀, R)`. For a `C¹` graph
and coefficients continuous up to the boundary, `A` can be `a(x₀)` and `R` small. For `γ = 0` this
is the flat estimate `TauCeti.PDE.exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le`.
-/
theorem exists_eLpNorm_gradient_inter_ball_le_eLpNorm_two_of_norm_sub_le_of_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ∞) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧
      ∀ {Ω : Opens E} {ν x₀ : E} {γ : E → ℝ} {R : ℝ}
        {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        ‖ν‖ = 1 → Differentiable ℝ γ → (∀ x (t : ℝ), γ (x + t • ν) = γ x) →
        (∀ x, ‖fderiv ℝ γ x‖ ≤ K) → γ x₀ = ⟪x₀, ν⟫_ℝ → 0 < R →
        (Ω : Set E) ∩ ball x₀ (2 * R) = {x | γ x < ⟪x, ν⟫_ℝ} ∩ ball x₀ (2 * R) →
        AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ R)) →
        UniformlyEllipticOn univ (fun _ : E => A) lam Lam →
        (∀ x ∈ ball x₀ R, ‖fderiv ℝ γ x - fderiv ℝ γ x₀‖ ≤ δ) →
        (∀ x ∈ ball x₀ R, x ∈ Ω → ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
        ∀ (u : W1p volume Ω 2) (G : E → E),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          (∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
            tsupport χ ⊆ ball x₀ (2 * R) → ∃ v : W1p0 volume Ω 2,
              W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
                fun x => χ x * W1p.value u x) →
          MemLp (W1p.value u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ R)) →
          MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict ((Ω : Set E) ∩ ball x₀ (θ * R))) ≤
            C * (eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ R)) +
              volume (ball x₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, θ, hδ, hθ, hθ1, h⟩ :=
    exists_eLpNorm_gradient_ball_inter_le_of_graph (n := n) hp hp_top lam Lam K
  refine ⟨C, min δ 1, θ, lt_min hδ one_pos, hθ, ?_⟩
  intro Ω ν x₀ γ R a A hν hγ hγν hK hx₀ hR hΩ ham hA hγs has u G hu hu0 hvp hgp hGp
  -- Inside `B(x₀, 2R)`, `Ω` is the region `D` above the graph.
  let D : Opens E := ⟨{x | γ x < ⟪x, ν⟫_ℝ}, isOpen_lt hγ.continuous (by fun_prop)⟩
  have hinter {ρ : ℝ} (hρ : ρ ≤ 2 * R) : (Ω : Set E) ∩ ball x₀ ρ = ball x₀ ρ ∩ D := by
    have hsub := ball_subset_ball (x := x₀) hρ
    calc (Ω : Set E) ∩ ball x₀ ρ = (Ω : Set E) ∩ ball x₀ (2 * R) ∩ ball x₀ ρ := by
          rw [inter_assoc, inter_eq_right.2 hsub]
      _ = {x | γ x < ⟪x, ν⟫_ℝ} ∩ ball x₀ (2 * R) ∩ ball x₀ ρ := by rw [hΩ]
      _ = ball x₀ ρ ∩ D := by rw [inter_assoc, inter_eq_right.2 hsub, inter_comm]; rfl
  have hR2 : R ≤ 2 * R := by linarith
  have hΩD {x : E} (hx : x ∈ ball x₀ R) (hxD : x ∈ D) : x ∈ Ω :=
    (show x ∈ (Ω : Set E) ∩ ball x₀ R by rw [hinter hR2]; exact ⟨hx, hxD⟩).1
  have hθR : θ * R ≤ R := mul_le_of_le_one_left hR.le hθ1
  rw [hinter hR2] at ham hvp hgp hGp ⊢
  rw [hinter (hθR.trans hR2)]
  -- Extend `u` by zero across the graph and apply the estimate on the ball.
  have := isFiniteMeasure_restrict_ball_inter volume x₀ R D
  obtain ⟨w, hw0, hweq, hwv, hwg⟩ := exists_w1p_ball_forall_energyFormH1_eq (H := D) hR hΩ
    (by linarith [hA.upper_nonneg] : (0 : ℝ) ≤ Lam + 1) ham
    (fun x hx hxD => hA.opNorm_matrixBilinearForm_le_add (mem_univ 0)
      ((has x hx (hΩD hx hxD)).trans (min_le_right _ _))) u hu hu0 (hGp.mono_exponent hp.le)
  have hmain := h hν hγ hγν hK (fun _ => Iff.rfl) hx₀ hR ham hA
    (fun x hx => (hγs x hx).trans (min_le_left _ _))
    (fun x hx hxD => (has x hx (hΩD hx hxD)).trans (min_le_left _ _)) w G hw0 hweq
    (hvp.ae_eq hwv.symm) (hgp.ae_eq hwg.symm) hGp
  rwa [eLpNorm_congr_ae hwg, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_left _ (ball_subset_ball hθR)) hwg)] at hmain

end Local

end PDE

end TauCeti
