/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Time-dependent flows on an open time slab

For an open set of times `J`, `suspendedTimeFieldOn` puts the clock and spatial velocities
on the product manifold `J × M`. Its maximal autonomous flow defines
`timeDependentFlowDomainOn` and `timeDependentFlowOn`, with target time first.
The identification `topSlabProdDiffeomorph` with the full time axis recovers
`timeDependentFlowOf`, and an autonomous field there recovers `flowOf`.
See J. M. Lee, *Introduction to Smooth Manifolds*, Theorem 9.48.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {J : Opens ℝ}

/-- The suspension on `J × M` advances the clock at unit speed and follows `X` in space. -/
def suspendedTimeFieldOn (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  (1, X p.1 p.2)

/-- The clock component of the open-slab suspension is `1`. -/
@[simp]
theorem suspendedTimeFieldOn_fst (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    (suspendedTimeFieldOn X p).1 = 1 := by rfl

/-- The spatial component of the open-slab suspension is `X` at the given time and point. -/
@[simp]
theorem suspendedTimeFieldOn_snd (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    (suspendedTimeFieldOn X p).2 = X p.1 p.2 := by rfl

/-- The maximal two-time domain in target-time, initial-time, initial-point order.
Membership of `(t, s, x)` means the suspension through `(s, x)` exists at elapsed time `t - s`. -/
def timeDependentFlowDomainOn (X : J → (x : M) → TangentSpace I x) : Set (J × J × M) :=
  {p | ((p.1 : ℝ) - (p.2.1 : ℝ), (p.2.1, p.2.2)) ∈ flowDomain (suspendedTimeFieldOn X)}

/-- The spatial component of the maximal suspended flow from `s` to `t`.
Outside `timeDependentFlowDomainOn X` this returns the initial point `x`. -/
def timeDependentFlowOn (X : J → (x : M) → TangentSpace I x) (t s : J) (x : M) : M :=
  (flowOf (suspendedTimeFieldOn X) ((t : ℝ) - (s : ℝ)) (s, x)).2

/-- The two-time domain is the preimage of the suspended flow domain under the map sending
`(t, s, x)` to `(t - s, s, x)`.
This is not `@[simp]` so simplification preserves the two-time domain. -/
theorem mem_timeDependentFlowDomainOn_iff {X : J → (x : M) → TangentSpace I x}
    {t s : J} {x : M} :
    (t, s, x) ∈ timeDependentFlowDomainOn X ↔
      ((t : ℝ) - (s : ℝ), (s, x)) ∈ flowDomain (suspendedTimeFieldOn X) := Iff.rfl

/-- The value of `timeDependentFlowOn` is the spatial component of the suspended flow.
This is not `@[simp]` to keep the two-time flow in its own normal form. -/
theorem timeDependentFlowOn_eq_snd_flowOf {X : J → (x : M) → TangentSpace I x} {t s : J} {x : M} :
    timeDependentFlowOn X t s x =
      (flowOf (suspendedTimeFieldOn X) ((t : ℝ) - (s : ℝ)) (s, x)).2 := by rfl

/-- At equal times, the open-slab flow returns the initial point. -/
@[simp]
theorem timeDependentFlowOn_self (X : J → (x : M) → TangentSpace I x) (t : J) (x : M) :
    timeDependentFlowOn X t t x = x := by
  rw [timeDependentFlowOn_eq_snd_flowOf, sub_self, flowOf_zero]

/-- Outside the two-time domain, `timeDependentFlowOn` returns the initial point. -/
@[simp]
theorem timeDependentFlowOn_of_notMem {X : J → (x : M) → TangentSpace I x} {t s : J} {x : M}
    (h : (t, s, x) ∉ timeDependentFlowDomainOn X) : timeDependentFlowOn X t s x = x := by
  rw [timeDependentFlowOn_eq_snd_flowOf,
    flowOf_of_notMem (mt mem_timeDependentFlowDomainOn_iff.mpr h)]

/-- The full time slab is identified with `ℝ × M` by coercing the time coordinate. -/
def topSlabProdDiffeomorph : ((⊤ : Opens ℝ) × M) ≃ₘ^1⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ ℝ × M :=
  (Diffeomorph.ofTop (I := 𝓘(ℝ, ℝ)) (⊤ : Opens ℝ) rfl).prodCongr (Diffeomorph.refl I M 1)

/-- The identification `topSlabProdDiffeomorph` leaves the spatial coordinate unchanged. -/
@[simp]
theorem topSlabProdDiffeomorph_apply (p : (⊤ : Opens ℝ) × M) :
    topSlabProdDiffeomorph (I := I) p = ((p.1 : ℝ), p.2) := by
  -- Compute the forward map by evaluating each factor of the product diffeomorphism.
  rw [topSlabProdDiffeomorph, Diffeomorph.coe_prodCongr, Diffeomorph.coe_ofTop,
    Diffeomorph.coe_refl, Prod.map_apply', id_eq]

/-- The canonical identification of the full slab carries the suspended field to
`timeDependentSuspensionField`. -/
theorem mfderiv_ofTop_suspendedTimeFieldOn
    (X : ℝ → (x : M) → TangentSpace I x) (p : (⊤ : Opens ℝ) × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (topSlabProdDiffeomorph (I := I)) p (suspendedTimeFieldOn (fun u : (⊤ : Opens ℝ) ↦ X u) p) =
      timeDependentSuspensionField X (topSlabProdDiffeomorph (I := I) p) := by
  have hcoe : ⇑(topSlabProdDiffeomorph (I := I) (M := M)) = Prod.map Subtype.val id := by
    funext q
    rw [topSlabProdDiffeomorph_apply, Prod.map_apply', id_eq]
  rw [hcoe, mfderiv_prodMap (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
    mdifferentiableAt_id]
  simp only [id_eq]
  have hd := Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, ℝ)) p.1
    (suspendedTimeFieldOn (fun u : (⊤ : Opens ℝ) ↦ X u) p).1
  apply Prod.ext
  · rw [timeDependentSuspensionField_fst]
    exact hd.trans (suspendedTimeFieldOn_fst (fun u : (⊤ : Opens ℝ) ↦ X u) p)
  · rw [mfderiv_id, timeDependentSuspensionField_snd]
    exact suspendedTimeFieldOn_snd (fun u : (⊤ : Opens ℝ) ↦ X u) p

variable {t s : (⊤ : Opens ℝ)} {x : M}

/-- On the full time axis, the two-time domains agree without any regularity assumption on `X`. -/
@[simp]
theorem mem_timeDependentFlowDomainOn_top_iff {X : ℝ → (x : M) → TangentSpace I x} :
    (t, s, x) ∈ timeDependentFlowDomainOn (fun u : (⊤ : Opens ℝ) ↦ X u) ↔
      (((s : ℝ), (t : ℝ)), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomainOn_iff, mem_timeDependentFlowDomain]
  simpa only [topSlabProdDiffeomorph_apply] using
    (topSlabProdDiffeomorph.mem_flowDomain_apply_iff one_ne_zero
      (mfderiv_ofTop_suspendedTimeFieldOn X) (t := (t : ℝ) - (s : ℝ)) (x := (s, x))).symm

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- On the full time axis, the slab flow of a jointly `C¹` field is `timeDependentFlowOf`. -/
theorem timeDependentFlowOn_top {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    timeDependentFlowOn (fun u : (⊤ : Opens ℝ) ↦ X u) t s x =
      timeDependentFlowOf X s t x := by
  have heq := topSlabProdDiffeomorph.apply_flowOf one_ne_zero
    (contMDiff_timeDependentSuspensionField hX) (mfderiv_ofTop_suspendedTimeFieldOn X)
    ((t : ℝ) - (s : ℝ)) (s, x)
  rw [timeDependentFlowOn_eq_snd_flowOf, timeDependentFlowOf_def]
  simpa only [topSlabProdDiffeomorph_apply] using congrArg Prod.snd heq

/-- On the full time axis, the slab flow of an autonomous `C¹` field is its maximal flow at
elapsed time `t - s`, including the initial-point value outside the domain. -/
theorem timeDependentFlowOn_top_const_eq_flowOf {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    timeDependentFlowOn (fun _ : (⊤ : Opens ℝ) ↦ v) t s x =
      flowOf v ((t : ℝ) - (s : ℝ)) x := by
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, v p.2⟩ : TangentBundle I M)) := hv.comp contMDiff_snd
  by_cases h : ((t : ℝ) - (s : ℝ), x) ∈ flowDomain v
  · rw [timeDependentFlowOn_top (X := fun _ ↦ v) hX]
    exact (timeDependentFlowOf_const_eq_flowOf_of_mem hv h).2
  have hnOn : (t, s, x) ∉ timeDependentFlowDomainOn (fun _ : (⊤ : Opens ℝ) ↦ v) :=
    fun ht ↦ h (mem_flowDomain_of_mem_timeDependentFlowDomain_const
      (mem_timeDependentFlowDomainOn_top_iff.mp ht))
  rw [timeDependentFlowOn_of_notMem hnOn, flowOf_of_notMem h]

end TauCeti
