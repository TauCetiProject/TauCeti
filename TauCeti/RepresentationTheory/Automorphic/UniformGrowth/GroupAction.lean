/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Operations
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Growth
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse
import TauCeti.RepresentationTheory.Continuous.SmoothOrbit
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The archimedean group acts smoothly on functions of uniform moderate growth

Let `G` be a finite-dimensional real Lie group, `D` a topological group, `H` a height on `G × D`,
`Γ` a subgroup of `G × D`, `J` a subgroup of `D` and `N` a real number. The space
`UniformGrowthStage I H Γ J N` of functions of level `J`, left invariant under `Γ`, whose
derivatives are bounded by multiples of `H ^ N` carries the topology of the seminorms
`p_u(f) = sup_x ‖R(u) f x‖ / H x ^ N`, for `u` in the enveloping algebra. Right translation by
`G × {1}` preserves it. This file proves that this action of `G` is jointly continuous and that its
orbit maps are smooth, with the derived action given by the enveloping algebra. It also proves that
the action has moderate growth if the adjoint representation of `G` has moderate growth for the
height. For an open level and a boundaryless model with corners the stage is a Fréchet space
(`TauCeti.UniformGrowthStage.completeSpace`), so in that case it is a smooth Fréchet representation
of `G`, and it is of moderate growth under the same condition on the adjoint representation.

## Outline of the proof

For each `u` the map `f ↦ (x ↦ R(u) f x / H x ^ N)` to the bounded functions on `G × D` has norm
`p_u(f)`. All statements are proved for these maps by induction on `u`, where `u` is multiplied on
the right by an element `Y` of the Lie algebra `𝔤`. For a basis `(b_j)` of `𝔤`, write
`Ad(g⁻¹) Y = ∑ j, c_j(g) b_j`. Then `R(u Y) R(g) f = ∑ j, c_j(g) R(u) R(g) R(b_j) f`, and the
functions `c_j` are smooth. For `u = 1` the statements follow from the mean value inequality along
the lines `s ↦ x * (exp (s X), 1)`, uniformly in `x`, since `H (x * y) ^ N ≤ C * H x ^ N * H y ^ M`.

## Main definitions

* `TauCeti.UniformGrowthStage.contRepresentation`: the action of `G` on the stage by right
  translation.

## Main results

* `TauCeti.UniformGrowthStage.exists_seminorm_contRepresentation_le_pow`: the action has moderate
  growth, if the adjoint representation has moderate growth for the height. By
  `TauCeti.UniformGrowthStage.exists_seminorm_contRepresentation_le_pow_of_injective` this holds
  if the height dominates a representation with injective differential.
* `TauCeti.UniformGrowthStage.continuous_contRepresentation`: the action is jointly continuous.
* `TauCeti.UniformGrowthStage.tendsto_slope_contRepresentation`: orbit maps are differentiable along
  one-parameter subgroups, in the topology of the stage.
* `TauCeti.UniformGrowthStage.contMDiff_comp_contRepresentation`: orbit maps are smooth.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, p. 18.
* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.5, for representations of moderate growth.
-/

public section

noncomputable section

open Asymptotics Filter Function Topology
open scoped ContDiff ENNReal Manifold Pointwise TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D} {N N' : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

section Action

variable [CompleteSpace E]

section Representation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation by an element of `G`, as an operator on the stage. -/
private def translateCLM (g : G) :
    UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N :=
  inclusion le_rfl (by simp) (isBigO_refl _ _) ∘L UniformGrowthStage.rightTranslate (g, 1)

private theorem toSmooth_translateCLM (g : G) (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (translateCLM g f) =
      adelicSmoothFunctions.rightTranslate I G D (g, 1) (toSmooth I H Γ J N f) := by
  rw [translateCLM, ContinuousLinearMap.comp_apply, toSmooth_inclusion, toSmooth_rightTranslate]

variable (I H Γ J N) in
/-- **The action of the archimedean group on the functions of uniform moderate growth** with fixed
level, height and exponent: `g` acts by right translation by `(g, 1)`, as a continuous operator.
Joint continuity is `continuous_contRepresentation`, for a finite-dimensional `G`. -/
def contRepresentation : ContRepresentation ℂ G (UniformGrowthStage I H Γ J N) :=
  .ofMonoidHom
    { toFun := translateCLM
      map_one' := ContinuousLinearMap.ext fun f ↦ ext <| by
        simp [toSmooth_translateCLM, ← Prod.one_eq_mk]
      map_mul' g h := ContinuousLinearMap.ext fun f ↦ ext <| by
        simp only [toSmooth_translateCLM, mul_apply_eq_comp]
        rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one] }

@[simp]
theorem toSmooth_contRepresentation (g : G) (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (contRepresentation I H Γ J N g f) =
      adelicSmoothFunctions.rightTranslate I G D (g, 1) (toSmooth I H Γ J N f) :=
  toSmooth_translateCLM g f

/-- The action of `g` is right translation by `(g, 1)`, followed by the inclusion which identifies
the level `1 J 1⁻¹` of the translate with `J`. -/
theorem contRepresentation_apply (g : G) (f : UniformGrowthStage I H Γ J N) :
    contRepresentation I H Γ J N g f = inclusion le_rfl (by simp) (isBigO_refl _ _)
      (UniformGrowthStage.rightTranslate (g, 1) f) :=
  ext <| by rw [toSmooth_contRepresentation, toSmooth_inclusion, toSmooth_rightTranslate]

/-- `R(u) R(g) = R(g) R(Ad(g⁻¹) u)` for `u` in the enveloping algebra. -/
theorem representation_contRepresentation (g : G)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    UniformGrowthStage.representation I H Γ J N u (contRepresentation I H Γ J N g f) =
      contRepresentation I H Γ J N g (UniformGrowthStage.representation I H Γ J N
        (UniversalEnvelopingAlgebra.map ℂ
          ((Lie.tangentAd (I := I) g⁻¹).baseChange ℂ).toLieHom u) f) :=
  ext <| by
    simp only [toSmooth_representation, toSmooth_contRepresentation, representation_rightTranslate]

/-- The inclusions of the stages commute with the action. -/
@[simp]
theorem inclusion_contRepresentation (hΓ : Γ' ≤ Γ)
    (hJ : J' ≤ J) (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (g : G)
    (f : UniformGrowthStage I H Γ J N) :
    inclusion hΓ hJ h (contRepresentation I H Γ J N g f) =
      contRepresentation I H' Γ' J' N' g (inclusion hΓ hJ h f) :=
  ext <| by simp only [toSmooth_inclusion, toSmooth_contRepresentation]

end Representation

/-! ### The model in bounded functions -/

variable (I H Γ J N) in
/-- The derived action of the real Lie algebra, as a function of the Lie algebra element. -/
private def lieDeriv (f : UniformGrowthStage I H Γ J N) :
    GroupLieAlgebra I G →ₗ[ℝ] UniformGrowthStage I H Γ J N where
  toFun X := UniformGrowthStage.representation I H Γ J N
    (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)) f
  map_add' X Y := by simp [TensorProduct.tmul_add]
  map_smul' c X := by
    have h : (1 : ℂ) ⊗ₜ[ℝ] (c • X) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.coe_smul]
    rw [h, map_smul, map_smul, smul_apply, Complex.coe_smul, RingHom.id_apply]

private theorem lieDeriv_apply (f : UniformGrowthStage I H Γ J N)
    (X : GroupLieAlgebra I G) : lieDeriv I H Γ J N f X = UniformGrowthStage.representation I H Γ J N
      (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)) f := rfl

/-- The weighted derivative `x ↦ R(u) f x / H x ^ N`, a bounded function whose norm is `p_u(f)`. -/
private def weighted (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    UniformGrowthStage I H Γ J N →ₗ[ℂ] lp (fun _ : G × D ↦ ℂ) ∞ where
  toFun f := ⟨fun x ↦ (toSmooth I H Γ J N (UniformGrowthStage.representation I H Γ J N u f)).val x /
      (H x ^ N : ℝ), memℓp_infty ⟨seminorm u f, by
        rintro _ ⟨x, rfl⟩
        have hx := Real.rpow_pos_of_pos (H.pos x) N
        simpa [abs_of_pos hx, div_le_iff₀ hx] using norm_representation_le u f x⟩⟩
  map_add' f g := by ext x; simp [add_div]
  map_smul' c f := by ext x; simp [mul_div_assoc]

private theorem weighted_apply (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) (x : G × D) :
    weighted u f x = (toSmooth I H Γ J N (UniformGrowthStage.representation I H Γ J N u f)).val x /
      (H x ^ N : ℝ) := rfl

private theorem norm_weighted (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) : ‖weighted u f‖ = seminorm u f := by
  rw [lp.norm_eq_ciSup, seminorm_apply]
  refine iSup_congr fun x ↦ ?_
  simp [weighted_apply, abs_of_pos (Real.rpow_pos_of_pos (H.pos x) N)]

private theorem weighted_mul (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    weighted (u * v) f = weighted u (UniformGrowthStage.representation I H Γ J N v f) := by
  ext x
  simp [weighted_apply]

private theorem weighted_add (u v : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) : weighted (u + v) f = weighted u f + weighted v f := by
  ext x
  simp [weighted_apply, add_div]

private theorem weighted_smul (c : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) : weighted (c • u) f = c • weighted u f := by
  ext x
  simp [weighted_apply, mul_div_assoc]

variable [ContinuousConstSMul (ConjAct D) D]

/-- `R(Y) R(g) = R(g) R(Ad(g⁻¹) Y)` for `Y` in the real Lie algebra. -/
private theorem lieDeriv_contRepresentation (g : G) (f : UniformGrowthStage I H Γ J N)
    (Y : GroupLieAlgebra I G) :
    lieDeriv I H Γ J N (contRepresentation I H Γ J N g f) Y =
      contRepresentation I H Γ J N g (lieDeriv I H Γ J N f (Lie.tangentAd (I := I) g⁻¹ Y)) := by
  rw [lieDeriv_apply, representation_contRepresentation, lieDeriv_apply]
  simp

omit [ContinuousConstSMul (ConjAct D) D] in
/-- `R(X) R(Y) + R([Y, X]) = R(Y) R(X)`. -/
private theorem lieDeriv_bracket (f : UniformGrowthStage I H Γ J N) (X Y : GroupLieAlgebra I G) :
    UniformGrowthStage.representation I H Γ J N (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X))
        (lieDeriv I H Γ J N f Y) + lieDeriv I H Γ J N f ⁅Y, X⁆ =
      UniformGrowthStage.representation I H Γ J N (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] Y))
        (lieDeriv I H Γ J N f X) := by
  have h : (1 : ℂ) ⊗ₜ[ℝ] ⁅Y, X⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, (1 : ℂ) ⊗ₜ[ℝ] X⁆ := by simp
  simp only [lieDeriv_apply, h, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
    map_mul, mul_apply_eq_comp, sub_apply, add_sub_cancel]

/-- `R(u Y) R(g) f = ∑ j, c_j R(u) R(g) R(b_j) f` for a basis `(b_j)` of the Lie algebra, where the
`c_j` are the coordinates of `Ad(g⁻¹) Y`. -/
private theorem weighted_mul_ι_contRepresentation {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (Y : GroupLieAlgebra I G)
    (g : G) (f : UniformGrowthStage I H Γ J N) :
    weighted (u * UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] Y)) (contRepresentation I H Γ J N g f) =
      ∑ j, b.repr (Lie.tangentAd (I := I) g⁻¹ Y) j •
        weighted u (contRepresentation I H Γ J N g (lieDeriv I H Γ J N f (b j))) := by
  rw [weighted_mul, ← lieDeriv_apply, lieDeriv_contRepresentation]
  conv_lhs => rw [← b.sum_repr (Lie.tangentAd (I := I) g⁻¹ Y)]
  simp only [map_sum, map_smul, ← Complex.coe_smul]

end Action

section Orbit

variable [FiniteDimensional ℝ E] [ContinuousConstSMul (ConjAct D) D]

/-- The step of the estimate for the action: if it holds for `u`, it holds for `u Y`. -/
private theorem exists_seminorm_mul_ι_le_pow {S : Type*} {a : S → G} {A : S → ℝ}
    (hA : ∀ s, 1 ≤ A s) {Y : GroupLieAlgebra I G}
    (hAd : ∀ l : GroupLieAlgebra I G →ₗ[ℝ] ℝ,
      HasModerateGrowth A fun s ↦ l (Lie.tangentAd (I := I) (a s)⁻¹ Y))
    {u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hu : ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ s f,
      seminorm u (contRepresentation I H Γ J N (a s) f) ≤ A s ^ n * q f) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ s f,
      seminorm (u * UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] Y))
        (contRepresentation I H Γ J N (a s) f) ≤ A s ^ n * q f := by
  have hA₀ s : 0 ≤ A s := zero_le_one.trans (hA s)
  obtain ⟨q, hq, n, h⟩ := hu
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  choose C₀ m hC₀' using fun j ↦ (HasModerateGrowth.iff_nat hA).1 (hAd (b.coord j))
  let C j := |C₀ j|
  have hC₀ j : 0 ≤ C j := abs_nonneg _
  have hC j s : ‖b.coord j (Lie.tangentAd (I := I) (a s)⁻¹ Y)‖ ≤ C j * A s ^ m j :=
    (hC₀' j s).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hA₀ s) _))
  let r : Seminorm ℂ (UniformGrowthStage I H Γ J N) := ∑ j, (C j).toNNReal • q.comp
    (UniformGrowthStage.representation I H Γ J N
      (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] b j))).toLinearMap
  have hr (f) : r f = ∑ j, C j * q (lieDeriv I H Γ J N f (b j)) := by
    simp [r, sum_apply, NNReal.smul_def, hC₀, lieDeriv_apply]
  refine ⟨r, ?_, n + ∑ j, m j, fun s f ↦ ?_⟩
  · simp only [funext hr]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (hq.comp (UniformGrowthStage.representation I H Γ J N _).continuous)
  rw [← norm_weighted, weighted_mul_ι_contRepresentation b, hr, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rw [norm_smul, norm_weighted]
  calc _ ≤ (C j * A s ^ m j) * (A s ^ n * q (lieDeriv I H Γ J N f (b j))) :=
        mul_le_mul (hC j s) (h s _) (apply_nonneg _ _)
          (mul_nonneg (hC₀ j) (pow_nonneg (hA₀ s) _))
    _ ≤ (C j * A s ^ ∑ j, m j) * (A s ^ n * q (lieDeriv I H Γ J N f (b j))) := by
        have := apply_nonneg q (lieDeriv I H Γ J N f (b j))
        have := hA₀ s
        have := hC₀ j
        gcongr
        · exact hA s
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by ring

/-- The estimate for the action, for the elements `a s` of the group and a function `A` which
dominates the height and, up to powers, the matrix coefficients of the adjoint representation. For
`a = id` this is moderate growth, for a constant `A` equicontinuity. -/
private theorem exists_forall_seminorm_le_pow {S : Type*} {a : S → G}
    {A : S → ℝ} (hA : ∀ s, 1 ≤ A s) (hH : ∀ s, H (a s, 1) ≤ A s)
    (hAd : ∀ (Y : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth A fun s ↦ l (Lie.tangentAd (I := I) (a s)⁻¹ Y))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ s f,
      seminorm u (contRepresentation I H Γ J N (a s) f) ≤ A s ^ n * q f := by
  induction u using UniversalEnvelopingAlgebra.baseChange_induction with
  | one =>
    obtain ⟨C, m, hC, h⟩ := H.exists_mul_rpow_le N
    refine ⟨C.toNNReal • seminorm 1, (continuous_seminorm 1).const_smul C.toNNReal, m,
      fun s f ↦ (seminorm_le_iff _ _).2 fun x ↦ ?_⟩
    have h₁ := norm_representation_le 1 f (x * (a s, 1))
    simp only [map_one, one_apply_eq_self, toSmooth_contRepresentation,
      adelicSmoothFunctions.rightTranslate_apply] at h₁ ⊢
    calc _ ≤ seminorm 1 f * H (x * (a s, 1)) ^ N := h₁
      _ ≤ seminorm 1 f * (C * (H x ^ N * A s ^ m)) := by
        refine mul_le_mul_of_nonneg_left ((h x (a s, 1)).trans ?_) (apply_nonneg _ _)
        have := Real.rpow_nonneg (H.nonneg x) N
        have := H.nonneg (a s, 1)
        gcongr
        exact hH s
      _ = _ := by simp [NNReal.smul_def, hC.le]; ring
  | add u v hu hv =>
    obtain ⟨q₁, hq₁, n₁, h₁⟩ := hu
    obtain ⟨q₂, hq₂, n₂, h₂⟩ := hv
    refine ⟨q₁ + q₂, hq₁.add hq₂, max n₁ n₂, fun s f ↦ ?_⟩
    rw [← norm_weighted, weighted_add, add_apply, mul_add]
    refine norm_add_le_of_le ?_ ?_ <;> rw [norm_weighted]
    · exact (h₁ s f).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hA s) (le_max_left _ _)) (apply_nonneg _ _))
    · exact (h₂ s f).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hA s) (le_max_right _ _)) (apply_nonneg _ _))
  | smul c u hu =>
    obtain ⟨q, hq, n, h⟩ := hu
    refine ⟨‖c‖₊ • q, hq.const_smul ‖c‖₊, n, fun s f ↦ ?_⟩
    rw [← norm_weighted, weighted_smul, norm_smul, norm_weighted]
    calc _ ≤ ‖c‖ * (A s ^ n * q f) := mul_le_mul_of_nonneg_left (h s f) (norm_nonneg c)
      _ = A s ^ n * (‖c‖₊ • q) f := by
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm, mul_left_comm]
  | mul_ι u Y hu => exact exists_seminorm_mul_ι_le_pow hA (hAd Y) hu

attribute [local instance] ContMDiffMul.boundarylessManifold

omit [ContinuousConstSMul (ConjAct D) D] in
/-- The derivative of the function `f` along an exponential line in the archimedean variable. -/
private theorem hasDerivAt_toSmooth_mul_mulInvariantExp [T2Space G]
    (f : UniformGrowthStage I H Γ J N) (X : GroupLieAlgebra I G) (x : G × D) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toSmooth I H Γ J N f).val (x * (mulInvariantExp (I := I) (s • X), 1)))
      ((toSmooth I H Γ J N (lieDeriv I H Γ J N f X)).val
        (x * (mulInvariantExp (I := I) (s • X), 1))) s := by
  have h := hasDerivAt_apply_mul_mulInvariantExp_smul X (toSmooth I H Γ J N f) x.1 x.2 s
  simpa only [Prod.mul_def, mul_one, lieDeriv_apply, toSmooth_representation,
    representation_ι_apply, lie_eq_derivedAction] using h

/-- The values of a translate: `(R(g) f) x = f (x * (g, 1))`. -/
private theorem toSmooth_contRepresentation_val (g : G) (f : UniformGrowthStage I H Γ J N)
    (x : G × D) : (toSmooth I H Γ J N (contRepresentation I H Γ J N g f)).val x =
      (toSmooth I H Γ J N f).val (x * (g, 1)) := by
  simp [Prod.mul_def]

/-- Translation by the initial point of an exponential line is the identity. -/
private theorem contRepresentation_mulInvariantExp_zero_smul [T2Space G] (X : GroupLieAlgebra I G)
    (f : UniformGrowthStage I H Γ J N) :
    contRepresentation I H Γ J N (mulInvariantExp (I := I) ((0 : ℝ) • X)) f = f := by
  rw [zero_smul, mulInvariantExp_zero, map_one, one_apply_eq_self]

/-- A bound at `x` on the weighted function of `R(g) f - f'` is a bound on `f (x * (g, 1)) - f' x`
by a multiple of `H x ^ N`. -/
private theorem norm_weighted_one_sub_apply_le_iff (g : G) (f f' : UniformGrowthStage I H Γ J N)
    (x : G × D) {c : ℝ} :
    ‖(weighted 1 (contRepresentation I H Γ J N g f) - weighted 1 f') x‖ ≤ c ↔
      ‖(toSmooth I H Γ J N f).val (x * (g, 1)) - (toSmooth I H Γ J N f').val x‖ ≤ c * H x ^ N := by
  have hx := Real.rpow_pos_of_pos (H.pos x) N
  have h : (weighted 1 (contRepresentation I H Γ J N g f) - weighted 1 f') x =
      ((toSmooth I H Γ J N f).val (x * (g, 1)) - (toSmooth I H Γ J N f').val x) /
        (H x ^ N : ℝ) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, weighted_apply, map_one, one_apply_eq_self,
      toSmooth_contRepresentation_val, sub_div]
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]

/-- Orbit maps are continuous at the identity for the seminorm `p_1`. -/
private theorem continuousAt_weighted_one (f : UniformGrowthStage I H Γ J N) :
    ContinuousAt (fun g ↦ weighted 1 (contRepresentation I H Γ J N g f)) 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let e : E → G := fun v ↦ mulInvariantExp (I := I) (v : GroupLieAlgebra I G)
  have he : map e (𝓝 0) = 𝓝 1 :=
    isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero.map_nhds_eq.trans
      (congrArg 𝓝 mulInvariantExp_zero)
  obtain ⟨C, m, hC, hmul⟩ := H.exists_mul_rpow_le N
  -- The height is bounded on the exponential lines of the vectors in a small ball.
  have hH : ∀ᶠ g in 𝓝 (1 : G), H (g, 1) < H 1 + 1 :=
    (H.continuous.comp (Continuous.prodMk_left 1)).continuousAt.eventually_lt_const (lt_add_one _)
  rw [← he, eventually_map] at hH
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hH
  rw [ContinuousAt, ← he, tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
  let L : E →ₗ[ℝ] UniformGrowthStage I H Γ J N := lieDeriv I H Γ J N f
  have hL : Tendsto (fun v ↦ C * (H 1 + 1) ^ m * seminorm 1 (L v)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_seminorm (I := I) (H := H) (Γ := Γ) (J := J) (N := N) 1).comp
      (LinearMap.continuous_of_finiteDimensional L)).const_mul (C * (H 1 + 1) ^ m)
    simpa using h.tendsto 0
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hL
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with v hv
  have hB : 0 < H 1 + 1 := add_pos (H.pos 1) one_pos
  refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
  let X : GroupLieAlgebra I G := v
  have hbound (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖(toSmooth I H Γ J N (lieDeriv I H Γ J N f X)).val
        (x * (mulInvariantExp (I := I) (s • X), 1))‖ ≤
        C * (H 1 + 1) ^ m * seminorm 1 (L v) * H x ^ N := by
    have hsv : s • v ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2.le).trans_lt hv
    have h₁ := norm_representation_le 1 (lieDeriv I H Γ J N f X)
      (x * (mulInvariantExp (I := I) (s • X), 1))
    have h₂ : H (mulInvariantExp (I := I) (s • X), 1) ≤ H 1 + 1 := (hball _ hsv).le
    have h₃ := H.nonneg (mulInvariantExp (I := I) (s • X), 1)
    have h₄ := Real.rpow_nonneg (H.nonneg x) N
    rw [map_one, one_apply_eq_self] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left (hmul _ _) (apply_nonneg _ _)).trans ?_)
    calc _ ≤ seminorm 1 (lieDeriv I H Γ J N f X) * (C * (H x ^ N * (H 1 + 1) ^ m)) := by gcongr
      _ = C * (H 1 + 1) ^ m * seminorm 1 (lieDeriv I H Γ J N f X) * H x ^ N := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hasDerivAt_toSmooth_mul_mulInvariantExp f X x s).hasDerivWithinAt) hbound
  rw [one_smul, zero_smul, mulInvariantExp_zero, ← Prod.one_eq_mk, mul_one] at h
  rwa [comp_apply, map_one, one_apply_eq_self, norm_weighted_one_sub_apply_le_iff]

/-- Orbit maps are continuous at the identity for every seminorm `p_u`. -/
private theorem continuousAt_weighted
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) :
    ContinuousAt (fun g ↦ weighted u (contRepresentation I H Γ J N g f)) 1 := by
  induction u using UniversalEnvelopingAlgebra.baseChange_induction generalizing f with
  | one => exact continuousAt_weighted_one f
  | add u v hu hv => simpa only [weighted_add] using (hu f).fun_add (hv f)
  | smul c u hu => simpa only [weighted_smul] using (hu f).fun_const_smul c
  | mul_ι u Y hu =>
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    simp only [weighted_mul_ι_contRepresentation b, Lie.tangentAd_apply]
    exact tendsto_finsetSum _ fun j _ ↦
      ((b.continuous_repr_adjoint Y j).comp continuous_inv).continuousAt.smul (hu _)

/-- Orbit maps are differentiable along exponential lines for the seminorm `p_1`. -/
private theorem hasDerivAt_weighted_one [T2Space G] (f : UniformGrowthStage I H Γ J N)
    (X : GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ ↦ weighted 1 (contRepresentation I H Γ J N
      (mulInvariantExp (I := I) (t • X)) f)) (weighted 1 (lieDeriv I H Γ J N f X)) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  -- The derivative at `s` is close to the derivative at `0`, uniformly in the point.
  have hcont : ContinuousAt (fun s : ℝ ↦ weighted 1 (contRepresentation I H Γ J N
      (mulInvariantExp (I := I) (s • X)) (lieDeriv I H Γ J N f X))) 0 := by
    refine ContinuousAt.comp (f := fun s : ℝ ↦ mulInvariantExp (I := I) (s • X))
      (g := fun g ↦ weighted 1 (contRepresentation I H Γ J N g (lieDeriv I H Γ J N f X))) ?_
      (GroupLieAlgebra.continuous_mulInvariantExp_smul X).continuousAt
    rw [zero_smul, mulInvariantExp_zero]
    exact continuousAt_weighted_one _
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 hcont).eventually_lt_const hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
  let F := toSmooth I H Γ J N f
  let F' := toSmooth I H Γ J N (lieDeriv I H Γ J N f X)
  have hd (s : ℝ) : HasDerivAt
      (fun s : ℝ ↦ F.val (x * (mulInvariantExp (I := I) (s • X), 1)) - s • F'.val x)
      (F'.val (x * (mulInvariantExp (I := I) (s • X), 1)) - F'.val x) s :=
    ((hasDerivAt_toSmooth_mul_mulInvariantExp f X x s).fun_sub
      ((hasDerivAt_id' s).smul_const (F'.val x))).congr_deriv (by rw [one_smul])
  have hbound (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) δ) :
      ‖F'.val (x * (mulInvariantExp (I := I) (s • X), 1)) - F'.val x‖ ≤ c * H x ^ N := by
    have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero _ x).trans (hball s hs).le
    simpa only [contRepresentation_mulInvariantExp_zero_smul, norm_weighted_one_sub_apply_le_iff]
      using h
  have h := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) hbound (Metric.mem_ball_self hδ) ht
  simp only [zero_smul, mulInvariantExp_zero, ← Prod.one_eq_mk, mul_one, sub_zero] at h
  -- The linear approximation is the value of `f + t • R(X) f`.
  have hval : (toSmooth I H Γ J N (f + t • lieDeriv I H Γ J N f X)).val x =
      F.val x + t • F'.val x := by
    simp only [F, F', map_add, LinearMap.map_smul_of_tower, Subalgebra.coe_add, Pi.add_apply,
      Subalgebra.coe_smul, Pi.smul_apply]
  have hsub : weighted 1 (contRepresentation I H Γ J N (mulInvariantExp (I := I) ((0 + t) • X)) f) -
      weighted 1 (contRepresentation I H Γ J N (mulInvariantExp (I := I) ((0 : ℝ) • X)) f) -
        t • weighted 1 (lieDeriv I H Γ J N f X) =
      weighted 1 (contRepresentation I H Γ J N (mulInvariantExp (I := I) (t • X)) f) -
        weighted 1 (f + t • lieDeriv I H Γ J N f X) := by
    simp only [zero_add, contRepresentation_mulInvariantExp_zero_smul, map_add,
      LinearMap.map_smul_of_tower, sub_sub]
  rw [hsub, norm_weighted_one_sub_apply_le_iff, hval, sub_add_eq_sub_sub_swap]
  exact h.trans_eq (by ring)

/-- Orbit maps are differentiable along exponential lines for every seminorm `p_u`, with derivative
given by the enveloping algebra. -/
private theorem hasDerivAt_weighted [T2Space G]
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J N) (X : GroupLieAlgebra I G) :
    HasDerivAt (fun t : ℝ ↦ weighted u (contRepresentation I H Γ J N
      (mulInvariantExp (I := I) (t • X)) f)) (weighted u (lieDeriv I H Γ J N f X)) 0 := by
  induction u using UniversalEnvelopingAlgebra.baseChange_induction generalizing f with
  | one => exact hasDerivAt_weighted_one f X
  | add u v hu hv => simpa only [weighted_add] using (hu f).fun_add (hv f)
  | smul c u hu => simpa only [weighted_smul] using (hu f).fun_const_smul c
  | mul_ι u Y hu =>
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    simp only [weighted_mul_ι_contRepresentation b]
    have hc (j) : HasDerivAt (fun t : ℝ ↦ b.repr (Lie.tangentAd (I := I)
        (mulInvariantExp (I := I) (t • X))⁻¹ Y) j) (b.coord j ⁅Y, X⁆) 0 := by
      have h :=
        Lie.hasDerivAt_linearMap_apply_tangentAd_mulInvariantExp_smul_zero (b.coord j) (-X) Y
      simpa only [smul_neg, mulInvariantExp_neg, neg_lie, lie_skew, Module.Basis.coord_apply]
        using h
    refine (HasDerivAt.fun_sum fun j _ ↦ (hc j).fun_smul (hu (lieDeriv I H Γ J N f (b j))))
      |>.congr_deriv ?_
    -- The derivative is `R(X) R(Y) f + R([Y, X]) f = R(Y) R(X) f`, expanded in the basis.
    have hsum (Z : GroupLieAlgebra I G) :
        lieDeriv I H Γ J N f Z = ∑ j, b.repr Z j • lieDeriv I H Γ J N f (b j) := by
      simp only [← map_smul, ← map_sum, b.sum_repr]
    rw [weighted_mul, ← lieDeriv_bracket, hsum Y, hsum ⁅Y, X⁆]
    simp only [zero_smul, mulInvariantExp_zero, inv_one, map_one, one_apply_eq_self,
      Module.Basis.coord_apply, Finset.sum_add_distrib, lieDeriv_apply, map_add, map_sum,
      ← Complex.coe_smul, map_smul]

variable (I H Γ J N) in
/-- The estimate for the action, for an arbitrary continuous seminorm. -/
private theorem exists_seminorm_le_pow {S : Type*} {a : S → G}
    {A : S → ℝ} (hA : ∀ s, 1 ≤ A s) (hH : ∀ s, H (a s, 1) ≤ A s)
    (hAd : ∀ (Y : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth A fun s ↦ l (Lie.tangentAd (I := I) (a s)⁻¹ Y))
    {p : Seminorm ℂ (UniformGrowthStage I H Γ J N)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ s f,
      p (contRepresentation I H Γ J N (a s) f) ≤ A s ^ n * q f := by
  obtain ⟨t, C, -, hpt⟩ := Seminorm.bound_of_continuous (withSeminorms I H Γ J N) p hp
  choose q hq n h using exists_forall_seminorm_le_pow (Γ := Γ) (J := J) (N := N) hA hH hAd
  have hr (f) : (C • ∑ u ∈ t, q u) f = C * ∑ u ∈ t, q u f := by
    simp [sum_apply, NNReal.smul_def]
  refine ⟨C • ∑ u ∈ t, q u, ?_, ∑ u ∈ t, n u, fun s f ↦ (hpt _).trans ?_⟩
  · simp only [funext hr]
    exact continuous_const.mul (continuous_finsetSum t fun u _ ↦ hq u)
  have hA₀ := zero_le_one.trans (hA s)
  rw [hr, mul_left_comm, smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
    (mul_nonneg (pow_nonneg hA₀ _) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
    fun u hu ↦ ?_) C.val_nonneg
  rw [seminormFamily_apply]
  exact (h u s f).trans (mul_le_mul
    (pow_le_pow_right₀ (hA s) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu))
    (Finset.single_le_sum (f := fun u ↦ q u f) (fun _ _ ↦ apply_nonneg _ _) hu)
    (apply_nonneg _ _) (pow_nonneg hA₀ _))

/-- **The action is equicontinuous on compact sets**: for a compact set `K` and a continuous
seminorm `p` of the stage there is a continuous seminorm `q` with `p (R(g) f) ≤ q f` for all `g` in
`K` and all `f`. -/
theorem exists_seminorm_contRepresentation_le_of_isCompact {K : Set G} (hK : IsCompact K)
    {p : Seminorm ℂ (UniformGrowthStage I H Γ J N)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∀ g ∈ K, ∀ f,
      p (contRepresentation I H Γ J N g f) ≤ q f := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun g ↦ H (g, 1))
    (H.continuous.comp (Continuous.prodMk_left 1)).continuousOn
  obtain ⟨q, hq, n, h⟩ := exists_seminorm_le_pow I H Γ J N (S := K) (a := Subtype.val)
    (A := fun _ ↦ max B 1) (fun _ ↦ le_max_right _ _)
    (fun g ↦ ((Real.le_norm_self _).trans (hB g g.property)).trans (le_max_left _ _)) (fun Y l ↦ by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (f := fun g ↦ l (Lie.tangentAd (I := I) g⁻¹ Y)) (by
          simp only [Lie.tangentAd_apply]
          exact ((LinearMap.continuous_of_finiteDimensional l).comp
            (Y.continuous_adjointContinuousLinearMap_apply.comp continuous_inv)).continuousOn)
      exact .of_bounded fun g ↦ hC g g.property) hp
  have hB₀ : 0 ≤ max B 1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨(max B 1 ^ n).toNNReal • q, hq.const_smul (max B 1 ^ n).toNNReal, fun g hg f ↦ ?_⟩
  simpa [NNReal.smul_def, hB₀] using h ⟨g, hg⟩ f

/-- **The action has moderate growth.** Suppose that the matrix coefficients of the adjoint
representation have moderate growth for the height. Then for every continuous seminorm `p` of the
stage there are a continuous seminorm `q` and an exponent `n` with
`p (R(g) f) ≤ H (g, 1) ^ n * q f` for all `g` and `f`.

The Lie algebra carries no preferred norm, so the hypothesis is stated for the linear forms on it.
It holds if the height dominates a representation with injective differential, see
`exists_seminorm_contRepresentation_le_pow_of_injective`. -/
theorem exists_seminorm_contRepresentation_le_pow
    (hAd : ∀ (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth H.restrictFst fun g ↦ l (Lie.tangentAd (I := I) g X))
    {p : Seminorm ℂ (UniformGrowthStage I H Γ J N)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ g f,
      p (contRepresentation I H Γ J N g f) ≤ H (g, 1) ^ n * q f := by
  simpa using exists_seminorm_le_pow I H Γ J N (a := id) H.restrictFst.one_le (by simp)
    (fun X l ↦ (hAd X l).comp H.restrictFst.hasModerateGrowth_self_comp_inv H.restrictFst.nonneg) hp

/-- **The action has moderate growth**, for a height which dominates a representation with
injective differential: let `ρ` be a homomorphism from `G` to a normed algebra, for instance a
matrix representation, whose differential at `1` is injective and which has moderate growth for the
height. Then for every continuous seminorm `p` of the stage there are a continuous seminorm `q` and
an exponent `n` with `p (R(g) f) ≤ H (g, 1) ^ n * q f` for all `g` and `f`. -/
theorem exists_seminorm_contRepresentation_le_pow_of_injective {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (ρ : G →* R) (hρ : Injective (mvfderiv I ρ 1))
    (hH : HasModerateGrowth H.restrictFst ρ) {p : Seminorm ℂ (UniformGrowthStage I H Γ J N)}
    (hp : Continuous p) :
    ∃ q : Seminorm ℂ (UniformGrowthStage I H Γ J N), Continuous q ∧ ∃ n : ℕ, ∀ g f,
      p (contRepresentation I H Γ J N g f) ≤ H (g, 1) ^ n * q f := by
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  refine exists_seminorm_contRepresentation_le_pow (fun X l ↦ ?_) hp
  simpa only [Lie.tangentAd_apply] using ρ.hasModerateGrowth_adjointContinuousLinearMap hρ hH X l

/-- **The action of the archimedean group on the stage is jointly continuous.** -/
theorem continuous_contRepresentation :
    Continuous fun p : G × UniformGrowthStage I H Γ J N ↦ contRepresentation I H Γ J N p.1 p.2 := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  refine ContRepresentation.continuous_apply_prod_of_continuousAt ?_ fun f ↦ ?_
  · refine ContRepresentation.continuousAt_apply_prod_zero_of_withSeminorms
      (withSeminorms I H Γ J N) fun u ↦ ?_
    obtain ⟨K, hK, hK₁⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨q, hq, h⟩ := exists_seminorm_contRepresentation_le_of_isCompact hK
      ((withSeminorms I H Γ J N).continuous_seminorm u)
    exact ⟨q, hq.tendsto' 0 0 (map_zero q), eventually_of_mem hK₁ h⟩
  · refine (withSeminorms I H Γ J N).tendsto_nhds_iff_tendsto_zero.2 fun u ↦ ?_
    simpa only [seminormFamily_apply, ← norm_weighted, map_sub] using
      tendsto_iff_norm_sub_tendsto_zero.1 (continuousAt_weighted u f)

/-- **Orbit maps are differentiable along one-parameter subgroups**: the difference quotients
`t⁻¹ (R(exp (t X)) f - f)` converge in the topology of the stage, and the limit is the derived
action of `X` on `f`. The group `G` is automatically Hausdorff (`I.t2Space_of_lieGroup ∞`); the
instance is needed to state the exponential map. -/
theorem tendsto_slope_contRepresentation [T2Space G] (f : UniformGrowthStage I H Γ J N)
    (X : GroupLieAlgebra I G) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ • (contRepresentation I H Γ J N (mulInvariantExp (I := I) (t • X)) f - f)) (𝓝[≠] 0)
      (𝓝 (UniformGrowthStage.representation I H Γ J N
        (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)) f)) := by
  refine (withSeminorms I H Γ J N).tendsto_nhds_iff_tendsto_zero.2 fun u ↦ ?_
  have h := tendsto_iff_norm_sub_tendsto_zero.1 (hasDerivAt_weighted u f X).tendsto_slope_zero
  refine h.congr fun t ↦ ?_
  simp only [zero_add, contRepresentation_mulInvariantExp_zero_smul, seminormFamily_apply,
    ← norm_weighted, map_sub, LinearMap.map_smul_of_tower, lieDeriv_apply]

/-- **Orbit maps are smooth**: for every `f` in the stage and every continuous real linear map `T`
from the stage to a normed space, `g ↦ T (R(g) f)` is smooth on `G`. Here `T` may for instance be
the map to the normed space defined by a continuous seminorm. -/
theorem contMDiff_comp_contRepresentation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : UniformGrowthStage I H Γ J N →L[ℝ] F)
    (f : UniformGrowthStage I H Γ J N) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun g ↦ T (contRepresentation I H Γ J N g f) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine ContRepresentation.contMDiff_comp_orbit (D := lieDeriv I H Γ J N)
    (ContRepresentation.continuous_apply_of_continuous_apply_prod continuous_contRepresentation)
    (fun f X ↦ ?_) T f
  rw [lieDeriv_apply]
  exact tendsto_slope_contRepresentation f X

end Orbit

end UniformGrowthStage
end TauCeti
