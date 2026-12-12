/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The first-jet exact sequence is smooth

Let `V → M` be a vector bundle with first-jet bundle `J¹V`, which sits in the exact sequence

`0 → Hom(TM, V) → J¹V → V → 0`.

This file shows that the projection `J¹V → V` and the inclusion `Hom(TM, V) → J¹V` are smooth maps
of total spaces (`TauCeti.FirstJetBundle.contMDiff_totalSpace_value`,
`TauCeti.FirstJetBundle.contMDiff_totalSpace_ofDeriv`). No connection is needed: in the first-jet
chart at `x₀` they read `(w, A) ↦ w` and `L ↦ (0, L)`
(`TauCeti.FirstJetBundle.trivializationAt_value`,
`TauCeti.FirstJetBundle.trivializationAt_ofDeriv`). In particular the derivative of the projection,
read in these charts, is `(u, w, B) ↦ (u, w)`
(`TauCeti.FirstJetBundle.mfderiv_totalSpace_value_apply`).

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Cambridge University Press (1989), Chapter 4.
-/

public section

noncomputable section

open Bundle FiberBundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- In the trivialization of `V` at `x₀`, the value of a first jet over a point `y` of the
first-jet chart domain at `x₀` is the value coordinate of the jet in the first-jet chart at
`x₀`. -/
theorem trivializationAt_value {x₀ y : M} (hy : y ∈ baseSet (H := H) F V x₀)
    (j : FirstJetBundle I F V y) :
    (trivializationAt F V x₀ ⟨y, value I F y j⟩).2 =
      (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.1 := by
  rw [trivializationAt_apply_snd, congrArg Prod.fst (coordChange_apply I F V y x₀ y j),
    value_apply, Trivialization.coordChangeL_apply _ _
      ⟨mem_baseSet_trivializationAt F V y, ((mem_baseSet_iff F V).1 hy).1⟩]

/-- In the first-jet chart at `x₀`, the first jet `ofDeriv L` of a homomorphism
`L : T_y M → V_y`, over a point `y` of the first-jet chart domain at `x₀`, has value coordinate
zero and derivative coordinate `L` read in the trivializations of `TM` and `V` at `x₀`. -/
theorem trivializationAt_ofDeriv [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    {x₀ y : M} (hy : y ∈ baseSet (H := H) F V x₀)
    (L : TangentSpace I y →L[𝕜] V y) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, ofDeriv I F y L⟩).2 =
      (0, ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ y x₀ y L) := by
  rw [trivializationAt_apply_snd, coordChange_ofDeriv I F hy, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_trivializationAt_eq_core ((mem_baseSet_iff F V).1 hy).2]

variable {n : ℕ∞ω}

/-- **The projection `J¹V → V` is smooth**: the value of first jets is a `C^n` map of total
spaces, for every `n`. -/
theorem contMDiff_totalSpace_value :
    ContMDiff (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F)) n
      (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
        TotalSpace.mk' F p.proj (value I F p.proj p.snd)) := by
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- The coordinates of first jets in the first-jet chart at the base point of `p₀`.
  refine ((ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).contMDiff.contMDiffAt.comp p₀
    (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2).congr_of_eventuallyEq ?_
  filter_upwards [eventually_proj_mem_baseSet (H := H) F V p₀] with p hp
  exact trivializationAt_value hp p.snd

/-- **The derivative of the projection `J¹V → V`.** Read in the chart of `J¹V` at a first jet `j`
and in the chart of `V` at its value, the derivative of the value map `J¹V → V` sends a tangent
vector `(u, w, B)` to `(u, w)`. -/
@[simp]
theorem mfderiv_totalSpace_value_apply (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
        (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
          TotalSpace.mk' F p.proj (value I F p.proj p.snd)) j ζ =
      ((ζ.1, ζ.2.1) : E × F) := by
  set e := trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) j.proj
  have hf := (contMDiff_totalSpace_value (I := I) (F := F) (V := V) (n := 1) j).mdifferentiableAt
    one_ne_zero
  have h := TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.1 hf.hasMFDerivAt
  -- The base component is the derivative of the projection of `J¹V`.
  have h₁ := congrArg (fun T ↦ T ζ) h.1.mfderiv
  rw [Bundle.mfderiv_proj_apply] at h₁
  -- Near `j`, the value coordinate in the trivialization of `V` at the base point of `j` is the
  -- value coordinate of the first-jet chart there, whose derivative is the value component.
  have hev : (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
      (trivializationAt F V j.proj ⟨p.proj, value I F p.proj p.snd⟩).2) =ᶠ[𝓝 j]
        fun p ↦ (e p).2.1 := by
    filter_upwards [eventually_proj_mem_baseSet (H := H) F V j] with p hp
    exact trivializationAt_value hp p.snd
  have he : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F × (E →L[𝕜] F))
      (fun p ↦ (e p).2) j :=
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) j).mdifferentiableAt one_ne_zero
  have h₂ : mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (fun p ↦ (e p).2.1) j ζ = ζ.2.1 := by
    rw [he.mvfderiv_fst_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, Bundle.TotalSpace.mfderiv_trivializationAt_snd]
    exact congrArg Prod.fst
      (congrFun (ContinuousLinearMap.coe_snd' (R := 𝕜) (M₁ := E) (M₂ := F × (E →L[𝕜] F))) ζ)
  have h₂' := congrArg (fun T ↦ T ζ) h.2.mfderiv
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, hev.mvfderiv_eq, h₂,
    NormedSpace.fromTangentSpace_symm_apply] at h₂'
  exact Prod.ext h₁.symm h₂'.symm

/-- **The inclusion `Hom(TM, V) → J¹V` is smooth**: the first jets `ofDeriv L` of homomorphisms
form a `C^n` map of total spaces, for every `n`. -/
theorem contMDiff_totalSpace_ofDeriv [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul 𝕜 (V x)] :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] F)) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun q : TotalSpace (E →L[𝕜] F) (fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
        TotalSpace.mk' (F × (E →L[𝕜] F)) (E := FirstJetBundle I F V) q.proj
          (ofDeriv I F q.proj q.snd)) := by
  intro q₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- The homomorphisms read in the trivializations of `TM` and `V` at the base point of `q₀`.
  have hL := ((contMDiffAt_hom_bundle _).1
    (contMDiffAt_id (I := I.prod 𝓘(𝕜, E →L[𝕜] F)) (x := q₀) (n := n))).2
  refine ((contMDiffAt_const (c := (0 : F))).prodMk_space hL).congr_of_eventuallyEq ?_
  filter_upwards [eventually_proj_mem_baseSet (H := H) F V q₀] with q hq
  exact trivializationAt_ofDeriv hq q.snd

end TauCeti.FirstJetBundle
