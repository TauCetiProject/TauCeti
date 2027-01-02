/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Basic
public import TauCeti.Geometry.Lie.TestFunction.Topology
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Geometry.Lie.TestFunction.Complete
import TauCeti.Geometry.Lie.TestFunction.Metrizable

/-!
# The topology of adelic test functions

Let `G` be a real Lie group and `Gf` a topological space, for instance a locally profinite group.
The adelic test functions `C_c^∞(G) ⊗ C_c^∞(Gf)` carry the finest locally convex topology for which
the maps `a ↦ a ⊗ f` are continuous on the test functions `a` supported in a compact set `C ⊆ G`,
for all `C` and all `f` in `C_c^∞(Gf)`. No topology on `C_c^∞(Gf)` enters: its elements only index
the maps.

A linear map `T` to a locally convex space is continuous exactly when `a ↦ T (a ⊗ f)` is continuous
on `C_c^∞(G)` for every `f` (`TauCeti.AdelicTestFunction.continuous_iff_continuous_tmul`). In
particular the values and the slices `F (·, h)` depend continuously on `F`.

## Main definitions

* `TauCeti.AdelicTestFunction.instTopologicalSpace`: the topology of the adelic test functions.

## Main results

* `TauCeti.AdelicTestFunction.continuous_iff_continuous_tmul`: the continuity criterion.
* `TauCeti.AdelicTestFunction.continuous_map`: `T ⊗ S` is continuous if `T` is.
* `TauCeti.AdelicTestFunction.instT2Space`: the topology is Hausdorff.
* `TauCeti.AdelicTestFunction.instBarrelledSpace`: the topology is barrelled.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {Gf : Type*} [TopologicalSpace Gf]

variable (I G Gf) in
/-- The maps `a ↦ a ⊗ f` from the test functions on `G` supported in a compact set to the adelic
test functions, for `f` in `C_c^∞(Gf)`, as real linear maps: the generating family of the
topology. -/
def tmulFamily (i : Compacts G × compactlySupported ℂ Gf ℂ) :
    LieTestFunction.FixedSupport I G (i.1 : Set G) →ₗ[ℝ] AdelicTestFunction I G Gf :=
  ((TensorProduct.mk ℂ _ _).flip i.2 ∘ₗ
    LieTestFunction.FixedSupport.inclusion I G (i.1 : Set G)).restrictScalars ℝ

@[simp]
theorem tmulFamily_apply (i : Compacts G × compactlySupported ℂ Gf ℂ)
    (a : LieTestFunction.FixedSupport I G (i.1 : Set G)) :
    tmulFamily I G Gf i a = LieTestFunction.FixedSupport.inclusion I G (i.1 : Set G) a ⊗ₜ[ℂ] i.2 :=
  (rfl)

variable [Group G] [LieGroup I ∞ G]

/-- The **topology of the adelic test functions**: the finest locally convex topology for which
`a ↦ a ⊗ f` is continuous on the test functions `a` supported in `C`, for every compact `C ⊆ G` and
every `f` in `C_c^∞(Gf)`. -/
instance instTopologicalSpace : TopologicalSpace (AdelicTestFunction I G Gf) :=
  finalLocallyConvexTopology (tmulFamily I G Gf)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AdelicTestFunction I G Gf) :=
  inferInstanceAs (@IsTopologicalAddGroup _ (finalLocallyConvexTopology (tmulFamily I G Gf)) _)

instance instContinuousSMulReal : ContinuousSMul ℝ (AdelicTestFunction I G Gf) :=
  inferInstanceAs (@ContinuousSMul ℝ _ _ _ (finalLocallyConvexTopology (tmulFamily I G Gf)))

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (AdelicTestFunction I G Gf) :=
  inferInstanceAs
    (@LocallyConvexSpace ℝ _ _ _ _ _ (finalLocallyConvexTopology (tmulFamily I G Gf)))

/-- Adelic test functions form a complex topological vector space. -/
instance instContinuousSMul : ContinuousSMul ℂ (AdelicTestFunction I G Gf) :=
  FinalLocallyConvexTopology.continuousSMul (tmulFamily I G Gf) fun i c a ↦ by
    rw [tmulFamily_apply, tmulFamily_apply, map_smul, TensorProduct.smul_tmul']

/-- The map `a ↦ a ⊗ f` is continuous for the LF topology on the test functions on `G`. -/
@[fun_prop]
theorem continuous_tmul_const (f : compactlySupported ℂ Gf ℂ) :
    Continuous fun a : LieTestFunction I G ↦ (a ⊗ₜ[ℂ] f : AdelicTestFunction I G Gf) :=
  (LieTestFunction.continuous_iff_continuous_comp ((TensorProduct.mk ℂ _ _).flip f)).2 fun C ↦
    (FinalLocallyConvexTopology.continuous (tmulFamily I G Gf) (C, f)).congr fun a ↦
      (tmulFamily_apply (C, f) a).trans (by simp)

section Criterion

variable {𝕜 F : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜] [Module 𝕜 (AdelicTestFunction I G Gf)]
  [IsScalarTower ℝ 𝕜 (AdelicTestFunction I G Gf)] [AddCommGroup F] [Module ℝ F] [Module 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  [LocallyConvexSpace ℝ F]

/-- **The continuity criterion.** A linear map `T` from the adelic test functions to a locally
convex space is continuous exactly when `a ↦ T (a ⊗ f)` is continuous on the test functions on `G`,
for every `f` in `C_c^∞(Gf)`. -/
theorem continuous_iff_continuous_tmul (T : AdelicTestFunction I G Gf →ₗ[𝕜] F) :
    Continuous T ↔ ∀ f : compactlySupported ℂ Gf ℂ,
      Continuous fun a : LieTestFunction I G ↦ T (a ⊗ₜ[ℂ] f) :=
  ⟨fun hT f ↦ hT.comp (continuous_tmul_const f), fun h ↦
    (FinalLocallyConvexTopology.continuous_iff_continuous_comp (tmulFamily I G Gf) T).2 fun i ↦
      ((h i.2).comp (LieTestFunction.FixedSupport.continuous_inclusion i.1)).congr fun a ↦ by simp⟩

end Criterion

/-- The tensor product of a continuous linear map `C_c^∞(G) → C_c^∞(G')` with an arbitrary linear
map `C_c^∞(Gf) → C_c^∞(Gf')` is continuous. -/
theorem continuous_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    {Gf' : Type*} [TopologicalSpace Gf']
    {T : LieTestFunction I G →ₗ[ℂ] LieTestFunction I' G'} (hT : Continuous T)
    (S : compactlySupported ℂ Gf ℂ →ₗ[ℂ] compactlySupported ℂ Gf' ℂ) :
    Continuous (TensorProduct.map T S :
      AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I' G' Gf') :=
  (continuous_iff_continuous_tmul _).2 fun f ↦ (continuous_tmul_const (S f)).comp hT

/-- The slice `F ↦ F (·, h)` is continuous. -/
@[fun_prop]
theorem continuous_archimedeanSlice (h : Gf) : Continuous (archimedeanSlice I G h) :=
  (continuous_iff_continuous_tmul _).2 fun f ↦ by
    simpa only [archimedeanSlice_tmul] using continuous_const_smul _

/-- The value of an adelic test function at a point depends continuously on the function. -/
@[fun_prop]
theorem continuous_toFunction_apply (p : G × Gf) :
    Continuous fun F : AdelicTestFunction I G Gf ↦ toFunction I G Gf F p := by
  obtain ⟨g, h⟩ := p
  simp only [← archimedeanSlice_apply]
  simpa [comp_def] using (continuous_eval_const (F := G →ᵇ ℂ) g).comp
    ((LieTestFunction.continuous_toBoundedContinuousFunction I G).comp
      (continuous_archimedeanSlice h))

/-- **The space of adelic test functions is Hausdorff**: the coefficients of `F` with respect to a
basis of `C_c^∞(Gf)` are test functions on `G` that depend continuously on `F`. -/
instance instT2Space : T2Space (AdelicTestFunction I G Gf) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ (compactlySupported ℂ Gf ℂ)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := LieTestFunction I G) b
  refine .of_injective_continuous (f := fun F i ↦ e F i)
    (fun F F' h ↦ e.injective (DFunLike.coe_injective h)) (continuous_pi fun i ↦ ?_)
  refine (continuous_iff_continuous_tmul
    (FunLike.evalLinearMap ℂ (_ →₀ LieTestFunction I G) i ∘ₗ e.toLinearMap)).2 fun f ↦ ?_
  simpa [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using
    continuous_const_smul (b.repr f i)

/-- **The space of adelic test functions is barrelled**, being a locally convex inductive limit of
Fréchet spaces: a pointwise bounded family of continuous linear maps out of it is
equicontinuous. -/
instance instBarrelledSpace [I.Boundaryless] : BarrelledSpace ℂ (AdelicTestFunction I G Gf) := by
  obtain _ | _ := LieTestFunction.subsingleton_or_finiteDimensional I G
  · exact ⟨fun _ _ ↦ continuous_of_const fun _ _ ↦ congrArg _ (Subsingleton.elim _ _)⟩
  have (i : Compacts G × compactlySupported ℂ Gf ℂ) :
      BarrelledSpace ℝ (LieTestFunction.FixedSupport I G (i.1 : Set G)) := by
    have := IsUniformAddGroup.uniformity_countably_generated
      (α := LieTestFunction.FixedSupport I G (i.1 : Set G))
    infer_instance
  exact FinalLocallyConvexTopology.barrelledSpace (tmulFamily I G Gf)

end TauCeti.AdelicTestFunction
