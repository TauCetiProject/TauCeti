/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complex
import TauCeti.Analysis.Distribution.Support
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FunctionalFamily
import TauCeti.Topology.Algebra.Module.Orthogonal

/-!
# The convolution algebra of compactly supported distributions on a Lie group

Let `G` be a real Lie group. A compactly supported distribution on `G` is a continuous linear
functional on the space `C^∞(G)` of all complex smooth functions, with the weak Whitney topology of
uniform convergence of all derivatives on compact sets. The convolution of two of them is

`(S * T) f = S (x ↦ T (y ↦ f (x * y)))`.

The inner function is smooth because `T` is continuous and `(x, y) ↦ f (x * y)` is smooth
(`ContMDiff.contMDiff_continuousLinearMap_apply`), and it depends continuously on `f` by the closed
graph theorem, for a `σ`-compact group. With this product the compactly supported distributions
form a unital associative algebra, whose unit is the point mass at the identity. It contains `G`,
through the point masses, and acts faithfully on `C^∞(G)` by operators commuting with left
translations.

A distribution `T` is supported on a closed set `A` when it kills the functions which vanish near
`A`, that is, when it vanishes on `Aᶜ` in the sense of Mathlib's `Distribution.IsVanishingOn`. The
product of distributions supported on `A` and on a compact set `B` is supported on `A * B`.

## Main definitions

* `TauCeti.CompactlySupportedDistribution I G`: the compactly supported distributions on `G`, with
  convolution as product.
* `TauCeti.CompactlySupportedDistribution.eval`: the pairing with smooth functions, as
  linear functionals on the distributions.
* `TauCeti.CompactlySupportedDistribution.convolutionOperator`: the action on smooth functions,
  `T ↦ (f ↦ (x ↦ T (y ↦ f (x * y))))`, as an algebra homomorphism.
* `TauCeti.CompactlySupportedDistribution.delta`: the point masses, as a homomorphism from `G`.
* `TauCeti.CompactlySupportedDistribution.leftTranslation`,
  `TauCeti.CompactlySupportedDistribution.rightTranslation`: the two actions of `G` on its compactly
  supported distributions.
* `TauCeti.CompactlySupportedDistribution.supportedOn A`: the distributions supported on `A`.

## Main results

* `TauCeti.CompactlySupportedDistribution.mul_apply`: the formula for the convolution.
* `TauCeti.CompactlySupportedDistribution.exists_isCompact_mem_supportedOn`: every distribution on
  this space has compact support.
* `TauCeti.CompactlySupportedDistribution.convolutionOperator_injective`: the action on smooth
  functions is faithful.
* `TauCeti.CompactlySupportedDistribution.contMDiff_delta_mul_apply`,
  `TauCeti.CompactlySupportedDistribution.contMDiff_mul_delta_apply`: the translates of a
  distribution by `g` depend smoothly on `g`.
* `TauCeti.CompactlySupportedDistribution.mul_mem_supportedOn`: the support of a convolution.
* `TauCeti.CompactlySupportedDistribution.mem_of_forall_apply_eq_zero`: a finite-dimensional
  space of distributions is determined by the functions it kills.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I and Appendix B.
-/

public section

noncomputable section

open Distribution Set
open scoped ContDiff LieGroup Manifold Pointwise TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

section Manifold

variable [IsManifold I ∞ G]

variable (I G) in
/-- The **compactly supported distributions** on `G`: the continuous linear functionals on the space
of complex smooth functions on `G`, with its weak Whitney topology. This is Mathlib's type synonym
`WithConv`, whose product is the convolution. -/
abbrev CompactlySupportedDistribution : Type _ :=
  WithConv (C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] ℂ)

namespace CompactlySupportedDistribution

@[ext]
theorem ext {S T : CompactlySupportedDistribution I G}
    (h : ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, S f = T f) : S = T :=
  WithConv.ext (ContinuousLinearMap.ext h)

/-- Evaluation of distributions at smooth functions: the linear functional `T ↦ T f` on the
distributions, linearly in `f`. -/
def eval : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Module.Dual ℂ (CompactlySupportedDistribution I G) :=
  (topDualPairing ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ∘ₗ (WithConv.linearEquiv ℂ _).toLinearMap).flip

@[simp]
theorem eval_apply (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (T : CompactlySupportedDistribution I G) :
    eval f T = T f :=
  (rfl)

/-- The evaluations at smooth functions separate the distributions. -/
theorem exists_eval_ne_zero {T : CompactlySupportedDistribution I G} (hT : T ≠ 0) :
    ∃ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, eval f T ≠ 0 := by
  contrapose! hT
  exact ext fun f ↦ by simpa using hT f

/-- **Duality for finite-dimensional spaces of distributions.** A distribution `T` lies in a
finite-dimensional space `W` of distributions as soon as it kills every function killed by `W`. -/
theorem mem_of_forall_apply_eq_zero {W : Submodule ℂ (CompactlySupportedDistribution I G)}
    (hW : W.FG) {T : CompactlySupportedDistribution I G}
    (hT : ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, (∀ S ∈ W, S f = 0) → T f = 0) : T ∈ W := by
  let e := WithConv.linearEquiv ℂ (C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] ℂ)
  have := (Submodule.fg_iff_finiteDimensional _).1 (hW.map e.toLinearMap)
  have h : e T ∈ W.map e.toLinearMap := by
    rw [← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional
      (W.map e.toLinearMap)]
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply]
    intro f hf
    rw [WithConv.linearEquiv_apply]
    refine hT f fun S hS ↦ ?_
    simpa only [e, WithConv.linearEquiv_apply] using hf (e S) (Submodule.mem_map_of_mem hS)
  rwa [Submodule.mem_map_equiv, e.symm_apply_apply] at h

/-! ### Support -/

/-- The distributions **supported on** `A`: those which kill every function vanishing near `A`. It
is meant for closed sets `A`. -/
def supportedOn (A : Set G) : Submodule ℂ (CompactlySupportedDistribution I G) where
  carrier := {T | IsVanishingOn T Aᶜ}
  zero_mem' := by simpa using IsVanishingOn.zero
  add_mem' hS hT := by simpa using IsVanishingOn.add hS hT
  smul_mem' c _ hT := by simpa using IsVanishingOn.smul c hT

/-- `T` is supported on `A` when it vanishes on the complement of `A`, in Mathlib's sense. -/
theorem mem_supportedOn_iff {A : Set G} {T : CompactlySupportedDistribution I G} :
    T ∈ supportedOn A ↔ IsVanishingOn T Aᶜ :=
  (Iff.rfl)

/-- A distribution supported on `A` is supported on every larger set. -/
theorem supportedOn_mono {A B : Set G} (h : A ⊆ B) :
    supportedOn (I := I) A ≤ supportedOn B :=
  fun _ hT ↦ mem_supportedOn_iff.2 ((mem_supportedOn_iff.1 hT).mono (compl_subset_compl.2 h))

/-- **Every compactly supported distribution has compact support.** By continuity `T f` is bounded
by the derivatives of `f` on finitely many compact sets in charts. -/
theorem exists_isCompact_mem_supportedOn (T : CompactlySupportedDistribution I G) :
    ∃ C : Set G, IsCompact C ∧ T ∈ supportedOn C := by
  let L := T.ofConv.restrictScalars ℝ
  obtain ⟨s, c, -, hs⟩ := Seminorm.bound_of_continuous
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := I) (M := G) (F := ℂ) (n := ∞))
    ((normSeminorm ℝ ℂ).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  refine ⟨⋃ i ∈ s, (fun z : (extChartAt I i.1).target ↦ (extChartAt I i.1).symm z) '' i.2.2,
    s.isCompact_biUnion fun i _ ↦ i.2.2.isCompact.image
      (continuousOn_extChartAt_symm i.1).domRestrict,
    mem_supportedOn_iff.2 fun f hf ↦ ?_⟩
  have hTf : ‖T f‖ ≤ c * (s.sup ContMDiffMap.chartSeminormFamily) f := by
    simpa [L, NNReal.smul_def] using hs f
  -- All the seminorms in the bound vanish on `f`.
  have h : (s.sup ContMDiffMap.chartSeminormFamily) f ≤ 0 :=
    Seminorm.finset_sup_apply_le le_rfl fun i hi ↦ by
      rw [ContMDiffMap.chartSeminormFamily_apply,
        ContMDiffMap.chartDerivativeSeminorm_le_iff _ _ _ _ _ le_rfl]
      intro z hz
      rw [ContMDiffMap.chartIteratedFDeriv_eq_zero_of_eventuallyEq_zero _ _ _ _
        (notMem_tsupport_iff_eventuallyEq.1 fun hzf ↦ hf hzf
          (mem_iUnion₂.2 ⟨i, hi, mem_image_of_mem _ hz⟩)), norm_zero]
  exact norm_le_zero_iff.1 (hTf.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg h))

end CompactlySupportedDistribution

end Manifold

namespace CompactlySupportedDistribution

variable [Group G] [LieGroup I ∞ G]

/-- The unit is the point mass at the identity. -/
@[no_expose]
instance instOne : One (CompactlySupportedDistribution I G) where
  one := .toConv (ContMDiffMap.evalCLM 1)

@[simp]
theorem one_apply (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : (1 : CompactlySupportedDistribution I G) f = f 1 :=
  ContMDiffMap.evalCLM_apply 1 f

variable [FiniteDimensional ℝ E]

/-! ### The action of a distribution on a smooth function -/

/-- The smooth function `x ↦ T (y ↦ f (x * y))`. -/
private def convolve (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  val x := T (f.comp (𝑳 I x))
  property := by
    have := ContMDiffMul.boundarylessManifold (I := I) (G := G)
    exact ContMDiff.contMDiff_continuousLinearMap_apply (T.ofConv.restrictScalars ℝ)
      (f := fun x ↦ f.comp (𝑳 I x)) (f.contMDiff.comp (contMDiff_mul I ∞))

private theorem convolve_apply (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : G) :
    convolve T f x = T (f.comp (𝑳 I x)) :=
  rfl

section Convolution

variable [SigmaCompactSpace G]

/-- The operator `f ↦ (x ↦ T (y ↦ f (x * y)))` on smooth functions. It is continuous by the closed
graph theorem, since the smooth functions on a `σ`-compact manifold form a Fréchet space. -/
private def convolveCLM (T : CompactlySupportedDistribution I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let L : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun := convolve T
      map_add' := fun f g ↦ ContMDiffMap.ext fun x ↦ by
        have h : (f + g).comp (𝑳 I x) = f.comp (𝑳 I x) + g.comp (𝑳 I x) := by ext y; simp
        simp [convolve_apply, h]
      map_smul' := fun c f ↦ ContMDiffMap.ext fun x ↦ by
        have h : (c • f).comp (𝑳 I x) = c • f.comp (𝑳 I x) := by ext y; simp
        simp [convolve_apply, h] }
  { L with
    cont := by
      let _ : UniformSpace C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := IsTopologicalAddGroup.rightUniformSpace _
      have : IsUniformAddGroup C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := isUniformAddGroup_of_addCommGroup
      have : CompleteSpace C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.completeSpace_manifoldWeakWhitney
      have := ContMDiffMap.metrizableSpace_manifoldWeakWhitney_of_sigmaCompact (I := I) (M := G)
        (F := ℂ) (n := ∞)
      refine ContMDiffMap.continuous_of_forall_continuous_apply (L.restrictScalars ℝ) fun x ↦ ?_
      have hL (f) : L f x = T (f.comp (𝑳 I x)) := convolve_apply T f x
      simp only [LinearMap.coe_restrictScalars, hL]
      exact T.ofConv.continuous.comp (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        (continuous_id.prodMk continuous_const)) }

private theorem convolveCLM_apply (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    convolveCLM T f x = T (f.comp (𝑳 I x)) :=
  rfl

/-! ### The algebra structure -/

/-- The convolution of compactly supported distributions,
`(S * T) f = S (x ↦ T (y ↦ f (x * y)))`. -/
@[no_expose]
instance instMul : Mul (CompactlySupportedDistribution I G) where
  mul S T := .toConv (S.ofConv.comp (convolveCLM T))

private theorem mul_apply_convolveCLM (S T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (S * T) f = S (convolveCLM T f) :=
  rfl

private theorem convolveCLM_add (S T : CompactlySupportedDistribution I G) :
    convolveCLM (S + T) = convolveCLM S + convolveCLM T := by
  ext f x
  simp [convolveCLM_apply]

private theorem convolveCLM_smul (c : ℂ) (T : CompactlySupportedDistribution I G) :
    convolveCLM (c • T) = c • convolveCLM T := by
  ext f x
  simp [convolveCLM_apply]

private theorem convolveCLM_mul (S T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolveCLM (S * T) f = convolveCLM S (convolveCLM T f) := by
  ext x
  rw [convolveCLM_apply, convolveCLM_apply, mul_apply_convolveCLM]
  congr 1
  ext y
  simp only [convolveCLM_apply, ContMDiffMap.comp_apply, L_apply]
  congr 1
  ext z
  simp

instance instRing : Ring (CompactlySupportedDistribution I G) where
  __ := WithConv.instAddCommGroup
  __ := instMul
  __ := instOne
  left_distrib R S T := by
    ext f
    simp only [mul_apply_convolveCLM, WithConv.ofConv_add, add_apply, convolveCLM_add, map_add]
  right_distrib R S T := by
    ext f
    simp only [mul_apply_convolveCLM, WithConv.ofConv_add, add_apply]
  zero_mul T := by ext f; simp only [mul_apply_convolveCLM, WithConv.ofConv_zero, zero_apply]
  mul_zero S := by
    ext f
    have h : convolveCLM (0 : CompactlySupportedDistribution I G) f = 0 := by
      ext x; simp [convolveCLM_apply]
    rw [mul_apply_convolveCLM, h, map_zero, WithConv.ofConv_zero, zero_apply]
  mul_assoc R S T := by ext f; simp only [mul_apply_convolveCLM, convolveCLM_mul]
  one_mul T := by
    ext f
    rw [mul_apply_convolveCLM, one_apply, convolveCLM_apply]
    congr 1
    ext y
    simp
  mul_one T := by
    ext f
    rw [mul_apply_convolveCLM]
    congr 1
    ext x
    simp [convolveCLM_apply]

instance instAlgebra : Algebra ℂ (CompactlySupportedDistribution I G) :=
  Algebra.ofModule
    (fun c S T ↦ by
      ext f
      simp only [mul_apply_convolveCLM, WithConv.ofConv_smul, smul_apply])
    fun c S T ↦ by
      ext f
      simp only [mul_apply_convolveCLM, WithConv.ofConv_smul, smul_apply, convolveCLM_smul,
        map_smul]

/-- The action of the compactly supported distributions on smooth functions, in which `T` sends `f`
to the smooth function `x ↦ T (y ↦ f (x * y))`. The point mass at `g` acts by the right translation
`f ↦ f (· * g)`. -/
def convolutionOperator :
    CompactlySupportedDistribution I G →ₐ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  AlgHom.ofLinearMap
    { toFun := convolveCLM
      map_add' := convolveCLM_add
      map_smul' := convolveCLM_smul }
    (by ext f x; simp [convolveCLM_apply])
    (fun S T ↦ by ext f x; simp [convolveCLM_mul])

@[simp]
theorem convolutionOperator_apply_apply (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    convolutionOperator T f x = T (f.comp (𝑳 I x)) :=
  (rfl)

/-- **The convolution of compactly supported distributions**: `(S * T) f = S (T · f)`, where
`(T · f) x = T (y ↦ f (x * y))`
(`TauCeti.CompactlySupportedDistribution.convolutionOperator_apply_apply`). -/
@[simp]
theorem mul_apply (S T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (S * T) f = S (convolutionOperator T f) :=
  (rfl)

/-- A distribution is recovered from its action on smooth functions by evaluating at `1`. -/
theorem convolutionOperator_apply_one (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator T f 1 = T f := by
  rw [← one_apply (I := I) (convolutionOperator T f), ← mul_apply, one_mul]

/-- The action of the compactly supported distributions on smooth functions is faithful. -/
theorem convolutionOperator_injective :
    Function.Injective (convolutionOperator (I := I) (G := G)) := fun S T h ↦ by
  ext f
  rw [← convolutionOperator_apply_one, h, convolutionOperator_apply_one]

/-- The action of distributions commutes with left translations. -/
theorem convolutionOperator_comp_smoothLeftMul (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (g : G) :
    convolutionOperator T (f.comp (𝑳 I g)) = (convolutionOperator T f).comp (𝑳 I g) := by
  ext x
  rw [ContMDiffMap.comp_apply, convolutionOperator_apply_apply, convolutionOperator_apply_apply]
  congr 1
  ext y
  simp

/-! ### Point masses -/

/-- The point masses: `delta g` is the evaluation at `g`. They multiply as the points do. -/
def delta : G →* CompactlySupportedDistribution I G where
  toFun g := .toConv (ContMDiffMap.evalCLM g)
  map_one' := by ext f; simp
  map_mul' g h := by ext f; simp

@[simp]
theorem delta_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (delta g : CompactlySupportedDistribution I G) f = f g :=
  ContMDiffMap.evalCLM_apply g f

/-- The point mass at `g` acts on smooth functions by the right translation `f ↦ f (· * g)`. -/
@[simp]
theorem convolutionOperator_delta (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator (delta g) f = f.comp (𝑹 I g) := by
  ext x
  simp

/-- Multiplying by a point mass on the left translates the argument of the function on the left. -/
theorem delta_mul_apply (g : G) (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (delta g * T : CompactlySupportedDistribution I G) f = T (f.comp (𝑳 I g)) := by
  simp

/-- Multiplying by a point mass on the right translates the argument of the function on the
right. -/
theorem mul_delta_apply (g : G) (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (T * delta g : CompactlySupportedDistribution I G) f = T (f.comp (𝑹 I g)) := by
  simp

/-- The left translates `δ_g * T` of a distribution, paired with a smooth function, depend smoothly
on `g`. -/
theorem contMDiff_delta_mul_apply (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ (delta g * T : CompactlySupportedDistribution I G) f :=
  (convolutionOperator T f).contMDiff.congr fun g ↦ by
    rw [delta_mul_apply, convolutionOperator_apply_apply]

/-- The right translates `T * δ_g` of a distribution, paired with a smooth function, depend smoothly
on `g`. -/
theorem contMDiff_mul_delta_apply (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ (T * delta g : CompactlySupportedDistribution I G) f := by
  have := ContMDiffMul.boundarylessManifold (I := I) (G := G)
  simpa using ContMDiff.contMDiff_continuousLinearMap_apply (T.ofConv.restrictScalars ℝ)
    (f := fun g ↦ f.comp (𝑹 I g))
    (f.contMDiff.comp ((contMDiff_mul I ∞).comp (contMDiff_snd.prodMk contMDiff_fst)))

/-! ### Translations -/

variable (I G) in
/-- The left translation action of `G` on its compactly supported distributions,
`T ↦ δ_g * T`. -/
def leftTranslation : Representation ℂ G (CompactlySupportedDistribution I G) :=
  (Algebra.lmul ℂ (CompactlySupportedDistribution I G)).toMonoidHom.comp delta

variable (I G) in
/-- The right translation action of `G` on its compactly supported distributions,
`T ↦ T * δ_{g⁻¹}`. -/
def rightTranslation : Representation ℂ G (CompactlySupportedDistribution I G) where
  toFun g := LinearMap.mulRight ℂ (delta g⁻¹)
  map_one' := by ext1 T; simp
  map_mul' g h := by ext1 T; simp [mul_assoc]

/-- Left translation by `g` is convolution with the point mass at `g` on the left. -/
@[simp]
theorem leftTranslation_apply (g : G) (T : CompactlySupportedDistribution I G) :
    leftTranslation I G g T = delta g * T :=
  (rfl)

/-- Right translation by `g` is convolution with the point mass at `g⁻¹` on the right. -/
@[simp]
theorem rightTranslation_apply (g : G) (T : CompactlySupportedDistribution I G) :
    rightTranslation I G g T = T * delta g⁻¹ :=
  (rfl)

/-! ### Supports of products -/

/-- The point mass at `g` is supported on every set containing `g`. -/
theorem delta_mem_supportedOn {A : Set G} {g : G} (hg : g ∈ A) :
    (delta g : CompactlySupportedDistribution I G) ∈ supportedOn A :=
  mem_supportedOn_iff.2 fun f hf ↦ by
    rw [delta_apply]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hf h hg

/-- **The support of a convolution.** If `S` is supported on `A` and `T` is supported on a compact
set `B`, then `S * T` is supported on `A * B`. -/
theorem mul_mem_supportedOn {A B : Set G} (hB : IsCompact B)
    {S T : CompactlySupportedDistribution I G} (hS : S ∈ supportedOn A) (hT : T ∈ supportedOn B) :
    S * T ∈ supportedOn (A * B) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine mem_supportedOn_iff.2 fun f hf ↦ ?_
  rw [mul_apply]
  refine mem_supportedOn_iff.1 hS _ fun x hx hxA ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  -- Neighbourhoods `U` of `x` and `V` of `B` with `f = 0` on `U * V`.
  obtain ⟨U, V, hU, hV, hxU, hBV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hB
    ((isClosed_tsupport f).isOpen_compl.preimage continuous_mul) fun p hp h ↦
      hf h (mul_mem_mul (mem_singleton_iff.1 hp.1 ▸ hxA) hp.2)
  filter_upwards [hU.mem_nhds (singleton_subset_iff.1 hxU)] with u hu
  rw [convolutionOperator_apply_apply]
  -- For `u` in `U`, the function `y ↦ f (u * y)` vanishes on the neighbourhood `V` of `B`.
  refine mem_supportedOn_iff.1 hT _ fun y hy hyB ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hy
  filter_upwards [hV.mem_nhds (hBV hyB)] with v hv
  rw [ContMDiffMap.comp_apply, L_apply, Pi.zero_apply]
  exact image_eq_zero_of_notMem_tsupport (hUV (mk_mem_prod hu hv))

/-- The distributions supported on a compact subgroup are closed under convolution. -/
theorem mul_mem_supportedOn_subgroup {K : Subgroup G} [CompactSpace K]
    {S T : CompactlySupportedDistribution I G} (hS : S ∈ supportedOn (K : Set G))
    (hT : T ∈ supportedOn (K : Set G)) : S * T ∈ supportedOn (K : Set G) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  simpa using mul_mem_supportedOn hK hS hT

end Convolution

end CompactlySupportedDistribution

end TauCeti
