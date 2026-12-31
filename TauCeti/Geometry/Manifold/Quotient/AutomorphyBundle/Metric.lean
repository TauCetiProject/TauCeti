/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Invariant fibre metrics descend to automorphy bundles

Let `p : E → X` be a quotient covering for a group `G` and `J` an automorphy factor with values in
the linear automorphisms of a finite-dimensional space `F`, with bundle `E ×_G F` over `X`
(`IsQuotientCoveringMap.automorphyCore`). A fibre metric on the trivial bundle `E × F` is a family
`h y`, `y ∈ E`, of inner products on `F`. If it is invariant,

`h (g • y) (J g y v) (J g y w) = h y v w`,

then it descends to a fibre metric on `E ×_G F` (`IsQuotientCoveringMap.automorphyMetric`), of the
same regularity as `h`. On the vectors with coordinates `v` and `w` in the chart through `y` it is
`h y v w` (`IsQuotientCoveringMap.automorphyMetric_inner_apply`), so on two sections it is computed
from their equivariant functions (`IsQuotientCoveringMap.automorphyMetric_inner_section`).

For example, a positive function `w` on `V` with `w (z + l) |e_l (z)|² = w (z)` defines a Hermitian
metric on the line bundle on a complex torus `V / L` with factor of automorphy `e`.
-/

public section

noncomputable section

open Bundle Filter Set Topology VectorBundleCore
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
  VectorBundleCore.vectorBundleRestrictScalars

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners ℝ EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional ℝ F]
  (J : AutomorphyFactor G E (F →L[𝕜] F)ˣ) (hJ : ∀ g, Continuous fun y ↦ (J g y).val)

section Smooth

variable [ContMDiffVectorBundle n F (hp.automorphyCore J hJ).Fiber IB]

omit [FiniteDimensional ℝ F] in
/-- A section of the automorphy bundle, over a field containing the reals, is real `C^n` at `p y`
exactly when the corresponding equivariant function is real `C^n` at `y`. -/
theorem contMDiffAt_section_automorphyCore_iff_real {y : E}
    (hpd : IsLocalDiffeomorphAt IE IB n p y) {σ : ∀ x, (hp.automorphyCore J hJ).Fiber x} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (σ x)) (p y) ↔
      ContMDiffAt IE 𝓘(ℝ, F) n (hp.automorphySectionEquiv J hJ σ : E → F) y := by
  have : MemTrivializationAtlas ((hp.automorphyCore J hJ).localTriv y) := ⟨⟨y, rfl⟩⟩
  rw [Trivialization.contMDiffAt_section_iff ((hp.automorphyCore J hJ).localTriv y)
      (hp.mem_automorphyCore_baseSet_self J hJ y), ← hpd.contMDiffAt_comp_iff le_rfl]
  exact (hp.eventuallyEq_localTriv_automorphySectionEquiv J hJ σ y).contMDiffAt_iff

end Smooth

variable (h : E → F →L[ℝ] F →L[ℝ] ℝ)

omit [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional ℝ F] in
/-- An invariant bilinear form on `E × F`, evaluated at the point chosen over `p y` on the preferred
coordinates of two vectors, is its value at `y` on their coordinates in the chart through `y`. -/
private theorem apply_surjInv_eq
    (hinv : ∀ g y v w, h (g • y) ((J g y).val v) ((J g y).val w) = h y v w)
    (y : E) (v w : (hp.automorphyCore J hJ).Fiber (p y)) :
    h (Function.surjInv hp.surjective (p y)) v w =
      h y ((hp.automorphyCore J hJ).localTriv y ⟨p y, v⟩).2
        ((hp.automorphyCore J hJ).localTriv y ⟨p y, w⟩).2 := by
  set a := Function.surjInv hp.surjective (p y) with ha
  have hpa : p a = p y := Function.surjInv_eq hp.surjective (p y)
  have hinva : hp.isLocalHomeomorph.localInverseAt a (p y) = a := by
    rw [← hpa, IsLocalHomeomorph.localInverseAt_apply_self]
  have hdeck : hp.deckChange a y (p y) • a = y := hp.deckChange_surjInv_left_smul_surjInv y
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply,
    automorphyCore_coordChange, automorphyCore_indexAt, ← ha, hinva]
  exact ((congrArg (h · _ _) hdeck).symm.trans (hinv _ a v w)).symm

/-- **An invariant fibre metric descends to the automorphy bundle.** Let `h y`, `y ∈ E`, be a `C^n`
family of inner products on `F` with `h (g • y) (J g y v) (J g y w) = h y v w`. On the fibre of
`E ×_G F` over `p y`, the metric is `h y` in the chart through `y`
(`IsQuotientCoveringMap.automorphyMetric_inner_apply`). -/
def automorphyMetric [ContMDiffVectorBundle n F (hp.automorphyCore J hJ).Fiber IB]
    (hpd : IsLocalDiffeomorph IE IB n p)
    (hinv : ∀ g y v w, h (g • y) ((J g y).val v) ((J g y).val w) = h y v w)
    (hsymm : ∀ y v w, h y v w = h y w v) (hpos : ∀ y v, v ≠ 0 → 0 < h y v v)
    (hh : ContMDiff IE 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n h) :
    ContMDiffRiemannianMetric IB n F (hp.automorphyCore J hJ).Fiber where
  inner x := h (Function.surjInv hp.surjective x)
  symm x := hsymm _
  pos x := hpos _
  isVonNBounded x := (h _).isVonNBounded_setOf_lt_one_of_pos (hpos _)
  contMDiff x := by
    obtain ⟨y, rfl⟩ := hp.surjective x
    refine TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂
      (V := (hp.automorphyCore J hJ).Fiber) fun U W hU hW ↦ ?_
    rw [← (hpd y).contMDiffAt_comp_iff le_rfl]
    rw [hp.contMDiffAt_section_automorphyCore_iff_real J hJ (hpd y)] at hU hW
    refine (((hh y).clm_apply hU).clm_apply hW).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, automorphySectionEquiv_apply_coe]
    exact hp.apply_surjInv_eq J hJ h hinv z (U (p z)) (W (p z))

section Values

variable [ContMDiffVectorBundle n F (hp.automorphyCore J hJ).Fiber IB]
  (hpd : IsLocalDiffeomorph IE IB n p)
  (hinv : ∀ g y v w, h (g • y) ((J g y).val v) ((J g y).val w) = h y v w)
  (hsymm : ∀ y v w, h y v w = h y w v) (hpos : ∀ y v, v ≠ 0 → 0 < h y v v)
  (hh : ContMDiff IE 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n h)

/-- **The descended metric in the chart through `y`** is the form `h y`. -/
theorem automorphyMetric_inner_apply (y : E) (v w : (hp.automorphyCore J hJ).Fiber (p y)) :
    (hp.automorphyMetric J hJ h hpd hinv hsymm hpos hh).inner (p y) v w =
      h y ((hp.automorphyCore J hJ).localTriv y ⟨p y, v⟩).2
        ((hp.automorphyCore J hJ).localTriv y ⟨p y, w⟩).2 :=
  hp.apply_surjInv_eq J hJ h hinv y v w

/-- **The descended metric on two sections** is computed at `p y` by the form `h y` on the values at
`y` of their equivariant functions. -/
theorem automorphyMetric_inner_section (σ τ : ∀ x, (hp.automorphyCore J hJ).Fiber x) (y : E) :
    (hp.automorphyMetric J hJ h hpd hinv hsymm hpos hh).inner (p y) (σ (p y)) (τ (p y)) =
      h y ((hp.automorphySectionEquiv J hJ σ : E → F) y)
        ((hp.automorphySectionEquiv J hJ τ : E → F) y) := by
  rw [automorphySectionEquiv_apply_coe, automorphySectionEquiv_apply_coe]
  exact hp.automorphyMetric_inner_apply J hJ h hpd hinv hsymm hpos hh y _ _

end Values

end IsQuotientCoveringMap
