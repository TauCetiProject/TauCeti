/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.ApproximateIdentity
public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.PointMass
public import TauCeti.MeasureTheory.Group.Convolution.Consistency
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Integrated
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The faithful left regular representation of the L¹ group algebra

Let `μ` be a regular left Haar measure on a locally compact group. The nonunital
star homomorphism `L1GroupAlgebra.leftRegular` sends an L¹ kernel to the corresponding
bounded convolution operator on L². By `Measure.integratedOperatorL1_leftRegular`
this is the integrated form of the unitary left regular representation.
The involution is `f⋆(x) = c(x) • star (f(x⁻¹))` with `c = Measure.modularCharacter`.

For an input in L¹ ∩ L², `ofConv_mul_ae_eq_leftRegular` identifies the two outputs
almost everywhere. On Hausdorff groups `L1GroupAlgebra.ofConv_mul_ae_eq` then supplies the
common representative `x ↦ ∫ y, f(y) * h(y⁻¹x) ∂μ`. The L¹ and L² bounds are respectively
`norm_mul_le` and `Lp.norm_convolutionL_apply_le`. No countability hypothesis is needed.

The approximate identity acts strongly on L². Testing on these same kernels, now on the
right of the convolution, detects every element of L¹ by `tendsto_mul_approximateIdentity`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.L1GroupAlgebra

section Regular

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular] [RCLike 𝕜]

/-- The modular involution on the group algebra acts by the Hilbert space adjoint
on L², with inner product linear in the second entry.
`ContRepresentation.adjoint_integratedOperatorL1` treats inversion-invariant measures.
For general left Haar measure the modular factor in `(star f).ofConv` compensates for
the change of measure under inversion. -/
theorem convolutionL_ofConv_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : L1GroupAlgebra 𝕜 μ) :
    Lp.convolutionL (E := E) μ 2 ENNReal.ofNat_ne_top (star f).ofConv =
      star (Lp.convolutionL (E := E) μ 2 ENNReal.ofNat_ne_top f.ofConv) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [Lp.convolutionL_apply, Lp.convolutionL_apply, ← inner_conj_symm _ v,
    ← integral_inner (Lp.integrable_smul_leftTranslation ENNReal.ofNat_ne_top
      (L1.integrable_coeFn (star f).ofConv) u),
    ← integral_inner (Lp.integrable_smul_leftTranslation ENNReal.ofNat_ne_top
      (L1.integrable_coeFn f.ofConv) v), ← integral_conj]
  simp_rw [inner_conj_symm, inner_smul_left, inner_smul_right,
    LinearIsometryEquiv.inner_map_eq_flip, Lp.leftTranslation_symm]
  have hi := integral_inv_eq_integral_modularCharacter_smul_of_regular (μ := μ)
    (fun x ↦ f.ofConv x⁻¹ * ⟪u, Lp.leftTranslation μ 2 𝕜 x⁻¹ v⟫_𝕜)
  simp only [inv_inv] at hi
  rw [hi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofConv_star f] with x hx
  rw [hx, ← RCLike.star_def, star_smul, star_trivial, star_star, smul_mul_assoc]

variable (𝕜 μ) in
/-- The integrated left regular representation. Its action on L² is left convolution
with respect to the given Haar measure. -/
def leftRegular : L1GroupAlgebra 𝕜 μ →⋆ₙₐ[𝕜] (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) where
  toFun f := Lp.convolutionL (E := 𝕜) μ 2 ENNReal.ofNat_ne_top f.ofConv
  map_zero' := by simp
  map_add' f g := by simp
  map_smul' c f := by simp
  map_mul' f g := by
    ext v : 1
    rw [ofConv_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Lp.convolutionL_assoc]
  map_star' := convolutionL_ofConv_star

/-- The operator attached to `f` is the L² convolution operator with kernel `f.ofConv`. -/
theorem leftRegular_apply (f : L1GroupAlgebra 𝕜 μ) :
    leftRegular 𝕜 μ f = Lp.convolutionL (E := 𝕜) μ 2 ENNReal.ofNat_ne_top f.ofConv :=
  (rfl)

/-- If `h` and `v` represent the same function in L¹ and L² respectively, the product
`f * h` and the vector `leftRegular 𝕜 μ f v` also agree almost everywhere. -/
theorem ofConv_mul_ae_eq_leftRegular (f : L1GroupAlgebra 𝕜 μ) {h : L1GroupAlgebra 𝕜 μ}
    {v : Lp 𝕜 2 μ} (hv : h.ofConv =ᵐ[μ] v) :
    (f * h).ofConv =ᵐ[μ] leftRegular 𝕜 μ f v := by
  rw [ofConv_mul, leftRegular_apply]
  exact Lp.convolutionL_ae_eq_convolutionL f.ofConv hv

/-- The integrated regular representation is contractive. -/
theorem norm_leftRegular_le (f : L1GroupAlgebra 𝕜 μ) :
    ‖leftRegular 𝕜 μ f‖ ≤ ‖f‖ := by
  rw [leftRegular_apply, norm_def]
  simpa only [one_mul] using
    (Lp.convolutionL (E := 𝕜) μ 2 ENNReal.ofNat_ne_top).le_of_opNorm_le
      Lp.norm_convolutionL_le f.ofConv

/-- The chosen approximate identities act strongly as the identity in the limit. -/
theorem tendsto_leftRegular_approximateIdentity_apply (u : Lp 𝕜 2 μ) :
    Tendsto (fun U ↦ leftRegular 𝕜 μ (approximateIdentity 𝕜 μ U) u) atBot (𝓝 u) := by
  simp_rw [leftRegular_apply, ofConv_approximateIdentity, Lp.convolutionL_ofRealCLM_compLp_left]
  exact μ.tendsto_approximateIdentityLp_convolutionL ENNReal.ofNat_ne_top u

/-- The regular action is nondegenerate. Each vector is a limit of its own convolutions. -/
theorem mem_closure_range_leftRegular_apply (u : Lp 𝕜 2 μ) :
    u ∈ closure (Set.range fun f ↦ leftRegular 𝕜 μ f u) :=
  mem_closure_of_tendsto (tendsto_leftRegular_approximateIdentity_apply u)
    (.of_forall fun _ ↦ Set.mem_range_self _)

/-- **Faithfulness of the regular representation.** The action of a kernel on L² uniquely
determines its L¹ class. -/
theorem leftRegular_injective : Function.Injective (leftRegular 𝕜 μ) := by
  intro f g hfg
  have heq (U : TopologicalSpace.OpenNhdsOf (1 : G)) :
      f * approximateIdentity 𝕜 μ U = g * approximateIdentity 𝕜 μ U := by
    have h₂ := memLp_ofConv_approximateIdentity (𝕜 := 𝕜) (μ := μ) U 2
    have h := h₂.coeFn_toLp.symm
    refine ofConv_injective (Lp.ext ((ofConv_mul_ae_eq_leftRegular f h).trans ?_))
    rw [hfg]
    exact (ofConv_mul_ae_eq_leftRegular g h).symm
  exact tendsto_nhds_unique ((tendsto_mul_approximateIdentity f).congr heq)
    (tendsto_mul_approximateIdentity g)

end Regular

open MeasureTheory.Measure

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]

/-- For counting measure, the point mass at `g` acts by the unitary left translation by `g`. -/
@[simp]
theorem leftRegular_pointMass (g : G) :
    leftRegular 𝕜 count (pointMass 𝕜 g) = (count : Measure G).leftRegular 𝕜 𝕜 2 g := by
  ext v : 1
  rw [leftRegular_apply, Lp.convolutionL_apply, integral_count_eq_single g fun y hy ↦ by simp [hy]]
  simp [leftRegular_apply_eq_leftTranslation]

end TauCeti.L1GroupAlgebra
