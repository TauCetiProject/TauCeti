/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The linearization of sums and scalar multiples of sections

Let `E` be a vector bundle over `B` and `s` a section of `E` along a map `b : M → B`. The
linearization `TauCeti.sectionLinearization` of `s` at a point `x` is the derivative of the fibre
coordinates of `s` in the preferred trivialization at `b x`. This file computes it on sums and on
multiples of `s` by scalar functions:

* the linearization is additive on sections differentiable at `x`
  (`TauCeti.sectionLinearization_add`), and commutes with multiplication by constants
  (`TauCeti.sectionLinearization_const_smul`);
* if the scalar function `φ` vanishes at `x`, the linearization of `φ s` at `x` is `dφ ⊗ s x`
  (`TauCeti.sectionLinearization_smul_of_eq_zero`). No derivative of `s` enters, so this holds for
  the intrinsic linearization at the zero `x` of `φ s`.

Together they give the linearization of `∑ φᵢ sᵢ` at a common zero of the `φᵢ`, the way to
prescribe the first derivative of a section at a zero by scalar functions.
-/

public section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 EM HM M B F : Type*} {E : B → Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace B]
  [∀ a, TopologicalSpace (E a)] [TopologicalSpace (TotalSpace F E)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {b : M → B} {s t : ∀ y, E (b y)} {x : M}

/-- **The linearization is additive** on sections whose fibre coordinates are differentiable at
the point. -/
theorem sectionLinearization_add [∀ a, ContinuousAdd (E a)] (hb : ContinuousAt b x)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x)
    (ht : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b x) ⟨b y, t y⟩).2) x) :
    sectionLinearization (F := F) IM b (fun y ↦ s y + t y) x =
      sectionLinearization (F := F) IM b s x + sectionLinearization (F := F) IM b t x := by
  have h : (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y + t y⟩).2) =ᶠ[𝓝 x]
      (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) +
        fun y ↦ (trivializationAt F E (b x) ⟨b y, t y⟩).2 := by
    filter_upwards [hb.preimage_mem_nhds
      ((trivializationAt F E (b x)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (b x)))]
      with y hy
    exact ((trivializationAt F E (b x)).linear 𝕜 hy).map_add _ _
  rw [sectionLinearization_def, sectionLinearization_def, sectionLinearization_def,
    ← ContinuousLinearMap.comp_add, ← mvfderiv_add hs ht, h.mvfderiv_eq]

/-- **The linearization is homogeneous**: the linearization of a constant multiple `c s` of a
section is `c` times that of `s`. -/
theorem sectionLinearization_const_smul (c : 𝕜) (hb : ContinuousAt b x)
    (v : TangentSpace IM x) :
    sectionLinearization (F := F) IM b (fun y ↦ c • s y) x v =
      c • sectionLinearization (F := F) IM b s x v := by
  have h : (fun y ↦ (trivializationAt F E (b x) ⟨b y, c • s y⟩).2) =ᶠ[𝓝 x]
      c • fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2 := by
    filter_upwards [hb.preimage_mem_nhds
      ((trivializationAt F E (b x)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (b x)))]
      with y hy
    exact ((trivializationAt F E (b x)).linear 𝕜 hy).map_smul _ _
  rw [sectionLinearization_def, sectionLinearization_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h.mvfderiv_eq, _root_.mvfderiv_const_smul, smul_apply,
    map_smul]

/-- **The linearization of a multiple of a section at a zero of the factor.** If the scalar
function `φ` vanishes at `x`, the linearization at `x` of `φ s` sends `v` to `dφ(v) • s x`. -/
theorem sectionLinearization_smul_of_eq_zero {φ : M → 𝕜} (hb : ContinuousAt b x)
    (hφ : MDifferentiableAt IM 𝓘(𝕜) φ x) (h0 : φ x = 0)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x)
    (v : TangentSpace IM x) :
    sectionLinearization (F := F) IM b (fun y ↦ φ y • s y) x v = mvfderiv IM φ x v • s x := by
  have hx := mem_baseSet_trivializationAt F E (b x)
  have h : (fun y ↦ (trivializationAt F E (b x) ⟨b y, φ y • s y⟩).2) =ᶠ[𝓝 x]
      φ • fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2 := by
    filter_upwards [hb.preimage_mem_nhds
      ((trivializationAt F E (b x)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (b x)))]
      with y hy
    exact ((trivializationAt F E (b x)).linear 𝕜 hy).map_smul _ _
  rw [sectionLinearization_def, ContinuousLinearMap.comp_apply, h.mvfderiv_eq,
    mvfderiv_smul hφ hs, h0, zero_smul, zero_add, ContinuousLinearMap.smulRight_apply, map_smul,
    Trivialization.symmL_apply _ hx, Trivialization.symm_apply_apply_mk _ hx]

end TauCeti
