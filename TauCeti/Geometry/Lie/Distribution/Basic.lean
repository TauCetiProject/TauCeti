/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complex
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FunctionalFamily
import TauCeti.Topology.Algebra.OpenMapping.FSpace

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
product of distributions supported on compact sets `A` and `B` is supported on `A * B`.

## Main definitions

* `TauCeti.LieDistribution I G`: the compactly supported distributions on `G`, with convolution as
  product.
* `TauCeti.LieDistribution.convolutionOperator`: the action on smooth functions,
  `T ↦ (f ↦ (x ↦ T (y ↦ f (x * y))))`, as an algebra homomorphism.
* `TauCeti.LieDistribution.delta`: the point masses, as a homomorphism from `G`.
* `TauCeti.LieDistribution.leftTranslation`, `TauCeti.LieDistribution.rightTranslation`: the two
  actions of `G` on its compactly supported distributions.
* `TauCeti.LieDistribution.supportedOn A`: the distributions supported on `A`.

## Main results

* `TauCeti.LieDistribution.mul_apply`: the formula for the convolution.
* `TauCeti.LieDistribution.convolutionOperator_injective`: the action on smooth functions is
  faithful.
* `TauCeti.LieDistribution.mul_mem_supportedOn`: the support of a convolution.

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
abbrev LieDistribution : Type _ :=
  WithConv (C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] ℂ)

namespace LieDistribution

@[ext]
theorem ext {S T : LieDistribution I G} (h : ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, S f = T f) : S = T :=
  WithConv.ext (ContinuousLinearMap.ext h)

/-! ### Support -/

/-- The distributions **supported on** `A`: those which kill every function vanishing near `A`. It
is meant for closed sets `A`. -/
def supportedOn (A : Set G) : Submodule ℂ (LieDistribution I G) where
  carrier := {T | IsVanishingOn T Aᶜ}
  zero_mem' _ _ := rfl
  add_mem' hS hT f hf := by rw [WithConv.ofConv_add, add_apply, hS f hf, hT f hf, add_zero]
  smul_mem' c T hT f hf := by rw [WithConv.ofConv_smul, smul_apply, hT f hf, smul_zero]

/-- `T` is supported on `A` when it vanishes on the complement of `A`, in Mathlib's sense. -/
theorem mem_supportedOn_iff {A : Set G} {T : LieDistribution I G} :
    T ∈ supportedOn A ↔ IsVanishingOn T Aᶜ :=
  (Iff.rfl)

/-- A distribution supported on `A` is supported on every larger set. -/
theorem supportedOn_mono {A B : Set G} (h : A ⊆ B) :
    supportedOn (I := I) A ≤ supportedOn B :=
  fun _ hT ↦ mem_supportedOn_iff.2 ((mem_supportedOn_iff.1 hT).mono (compl_subset_compl.2 h))

/-- The evaluation at `g`, as a distribution. -/
private def eval (g : G) : LieDistribution I G :=
  .toConv
    { toFun := fun f ↦ f g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ ContMDiffMap.complex_smul_apply c f _
      cont := ContMDiffMap.continuous_eval_const_manifoldWeakWhitney g }

private theorem eval_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (eval g : LieDistribution I G) f = f g :=
  rfl

end LieDistribution

end Manifold

namespace LieDistribution

variable [Group G] [LieGroup I ∞ G]

/-- The unit is the point mass at the identity. -/
@[no_expose]
instance instOne : One (LieDistribution I G) where
  one := eval 1

@[simp]
theorem one_apply (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : (1 : LieDistribution I G) f = f 1 :=
  (rfl)

variable [FiniteDimensional ℝ E]

/-! ### Convolution of a distribution with a smooth function -/

/-- The smooth function `x ↦ T (y ↦ f (x * y))`. -/
private def convolve (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  val x := T (f.comp (𝑳 I x))
  property := by
    have := ContMDiffMul.boundarylessManifold (I := I) (G := G)
    exact ContMDiff.contMDiff_continuousLinearMap_apply (T.ofConv.restrictScalars ℝ)
      (f := fun x ↦ f.comp (𝑳 I x)) (f.contMDiff.comp (contMDiff_mul I ∞))

private theorem convolve_apply (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    convolve T f x = T (f.comp (𝑳 I x)) :=
  rfl

section Convolution

variable [SigmaCompactSpace G]

/-- The operator `f ↦ (x ↦ T (y ↦ f (x * y)))` on smooth functions. It is continuous by the closed
graph theorem, since the smooth functions on a `σ`-compact manifold form a Fréchet space. -/
private def convolveCLM (T : LieDistribution I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let L : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun := convolve T
      map_add' := fun f g ↦ ContMDiffMap.ext fun x ↦
        T.ofConv.map_add (f.comp (𝑳 I x)) (g.comp (𝑳 I x))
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
      refine L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun f f₀ h hf hh ↦ ?_
      refine ContMDiffMap.ext fun x ↦ ?_
      have hx := (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x).tendsto h
      refine tendsto_nhds_unique (hx.comp hh) ?_
      exact ((T.ofConv.continuous.comp
        (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
          (continuous_id.prodMk continuous_const))).tendsto f₀).comp hf }

private theorem convolveCLM_apply (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    convolveCLM T f x = T (f.comp (𝑳 I x)) :=
  rfl

/-! ### The algebra structure -/

/-- The convolution of compactly supported distributions,
`(S * T) f = S (x ↦ T (y ↦ f (x * y)))`. -/
@[no_expose]
instance instMul : Mul (LieDistribution I G) where
  mul S T := .toConv (S.ofConv.comp (convolveCLM T))

private theorem mul_apply_convolveCLM (S T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (S * T) f = S (convolveCLM T f) :=
  rfl

private theorem convolveCLM_add (S T : LieDistribution I G) :
    convolveCLM (S + T) = convolveCLM S + convolveCLM T := by
  ext f x
  simp [convolveCLM_apply]

private theorem convolveCLM_smul (c : ℂ) (T : LieDistribution I G) :
    convolveCLM (c • T) = c • convolveCLM T := by
  ext f x
  simp [convolveCLM_apply]

private theorem convolveCLM_mul (S T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolveCLM (S * T) f = convolveCLM S (convolveCLM T f) := by
  ext x
  rw [convolveCLM_apply, convolveCLM_apply, mul_apply_convolveCLM]
  congr 1
  ext y
  simp only [convolveCLM_apply, ContMDiffMap.comp_apply, L_apply]
  congr 1
  ext z
  simp

instance instRing : Ring (LieDistribution I G) where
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
    have h : convolveCLM (0 : LieDistribution I G) f = 0 := by ext x; simp [convolveCLM_apply]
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

instance instAlgebra : Algebra ℂ (LieDistribution I G) :=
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
    LieDistribution I G →ₐ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  AlgHom.ofLinearMap
    { toFun := convolveCLM
      map_add' := convolveCLM_add
      map_smul' := convolveCLM_smul }
    (by ext f x; simp [convolveCLM_apply])
    (fun S T ↦ by ext f x; simp [convolveCLM_mul])

@[simp]
theorem convolutionOperator_apply_apply (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : G) : convolutionOperator T f x = T (f.comp (𝑳 I x)) :=
  (rfl)

/-- **The convolution of compactly supported distributions**: `(S * T) f = S (T · f)`, where
`(T · f) x = T (y ↦ f (x * y))` (`TauCeti.LieDistribution.convolutionOperator_apply_apply`). -/
@[simp]
theorem mul_apply (S T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (S * T) f = S (convolutionOperator T f) :=
  (rfl)

/-- A distribution is recovered from its action on smooth functions by evaluating at `1`. -/
theorem convolutionOperator_apply_one (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator T f 1 = T f := by
  rw [← one_apply (I := I) (convolutionOperator T f), ← mul_apply, one_mul]

/-- The action of the compactly supported distributions on smooth functions is faithful. -/
theorem convolutionOperator_injective :
    Function.Injective (convolutionOperator (I := I) (G := G)) := fun S T h ↦ by
  ext f
  rw [← convolutionOperator_apply_one, h, convolutionOperator_apply_one]

/-- The action of distributions commutes with left translations. -/
theorem convolutionOperator_comp_smoothLeftMul (T : LieDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (g : G) :
    convolutionOperator T (f.comp (𝑳 I g)) = (convolutionOperator T f).comp (𝑳 I g) := by
  ext x
  rw [ContMDiffMap.comp_apply, convolutionOperator_apply_apply, convolutionOperator_apply_apply]
  congr 1
  ext y
  simp

/-! ### Point masses -/

/-- The point masses: `delta g` is the evaluation at `g`. They multiply as the points do. -/
def delta : G →* LieDistribution I G where
  toFun := eval
  map_one' := by ext f; rw [eval_apply, one_apply]
  map_mul' g h := by ext f; simp [eval_apply]

@[simp]
theorem delta_apply (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (delta g : LieDistribution I G) f = f g :=
  (rfl)

/-- The point mass at `g` acts on smooth functions by the right translation `f ↦ f (· * g)`. -/
@[simp]
theorem convolutionOperator_delta (g : G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator (delta g) f = f.comp (𝑹 I g) := by
  ext x
  simp

/-- Multiplying by a point mass on the left translates the argument of the function on the left. -/
theorem delta_mul_apply (g : G) (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (delta g * T : LieDistribution I G) f = T (f.comp (𝑳 I g)) := by
  simp

/-- Multiplying by a point mass on the right translates the argument of the function on the
right. -/
theorem mul_delta_apply (g : G) (T : LieDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (T * delta g : LieDistribution I G) f = T (f.comp (𝑹 I g)) := by
  simp

/-! ### Translations -/

variable (I G) in
/-- The left translation action of `G` on its compactly supported distributions,
`T ↦ δ_g * T`. -/
def leftTranslation : Representation ℂ G (LieDistribution I G) where
  toFun g := LinearMap.mulLeft ℂ (delta g)
  map_one' := by ext1 T; simp
  map_mul' g h := by ext1 T; simp

variable (I G) in
/-- The right translation action of `G` on its compactly supported distributions,
`T ↦ T * δ_{g⁻¹}`. -/
def rightTranslation : Representation ℂ G (LieDistribution I G) where
  toFun g := LinearMap.mulRight ℂ (delta g⁻¹)
  map_one' := by ext1 T; simp
  map_mul' g h := by ext1 T; simp [mul_assoc]

/-- Left translation by `g` is convolution with the point mass at `g` on the left. -/
@[simp]
theorem leftTranslation_apply (g : G) (T : LieDistribution I G) :
    leftTranslation I G g T = delta g * T :=
  (rfl)

/-- Right translation by `g` is convolution with the point mass at `g⁻¹` on the right. -/
@[simp]
theorem rightTranslation_apply (g : G) (T : LieDistribution I G) :
    rightTranslation I G g T = T * delta g⁻¹ :=
  (rfl)

/-! ### Supports of products -/

/-- The point mass at `g` is supported on every set containing `g`. -/
theorem delta_mem_supportedOn {A : Set G} {g : G} (hg : g ∈ A) :
    (delta g : LieDistribution I G) ∈ supportedOn A :=
  mem_supportedOn_iff.2 fun f hf ↦ by
    rw [delta_apply]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hf h hg

/-- **The support of a convolution.** If `S` and `T` are supported on compact sets `A` and `B`, then
`S * T` is supported on `A * B`. -/
theorem mul_mem_supportedOn {A B : Set G} (hA : IsCompact A) (hB : IsCompact B)
    {S T : LieDistribution I G} (hS : S ∈ supportedOn A) (hT : T ∈ supportedOn B) :
    S * T ∈ supportedOn (A * B) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine mem_supportedOn_iff.2 fun f hf ↦ ?_
  -- Neighbourhoods `U` of `A` and `V` of `B` with `f = 0` on `U * V`.
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := generalized_tube_lemma hA hB
    ((isClosed_tsupport f).isOpen_compl.preimage continuous_mul) fun p hp h ↦
      hf h (mul_mem_mul hp.1 hp.2)
  rw [mul_apply]
  refine mem_supportedOn_iff.1 hS _ fun x hx hxA ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [hU.mem_nhds (hAU hxA)] with u hu
  rw [convolutionOperator_apply_apply]
  -- For `u` in `U`, the function `y ↦ f (u * y)` vanishes on the neighbourhood `V` of `B`.
  refine mem_supportedOn_iff.1 hT _ fun y hy hyB ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hy
  filter_upwards [hV.mem_nhds (hBV hyB)] with v hv
  rw [ContMDiffMap.comp_apply, L_apply, Pi.zero_apply]
  exact image_eq_zero_of_notMem_tsupport (hUV (mk_mem_prod hu hv))

/-- The distributions supported on a compact subgroup are closed under convolution. -/
theorem mul_mem_supportedOn_subgroup {K : Subgroup G} [CompactSpace K]
    {S T : LieDistribution I G} (hS : S ∈ supportedOn (K : Set G))
    (hT : T ∈ supportedOn (K : Set G)) : S * T ∈ supportedOn (K : Set G) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  simpa using mul_mem_supportedOn hK hK hS hT

end Convolution

end LieDistribution

end TauCeti
