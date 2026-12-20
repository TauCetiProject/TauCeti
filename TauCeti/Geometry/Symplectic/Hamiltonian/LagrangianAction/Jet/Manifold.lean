/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Jet.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.FirstVariation
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Reading the Euler covector in a smooth chart

For a smooth curve germ `γ` with `γ t` in the source of a smooth chart `φ`, pull the
Lagrangian back by the tangent map of the inverse chart. Assuming joint `C²` regularity
at the velocity lift, `TauCeti.Manifold.jetEuler_comp_mfderiv` identifies the resulting
second-jet covector pulled back by `dφ` with the intrinsic Euler–Lagrange covector.
`TauCeti.Manifold.jetEuler_eq_eulerLagrangeCovector` evaluates this identity on a vector.

The intrinsic expression from `TauCeti.Manifold.eulerLagrangeCovector` uses the
preferred tangent bundle chart. The momentum transformation law
`TauCeti.hasDerivAt_momentum_of_comp` compares it with the coordinates of an arbitrary
smooth partial diffeomorphism into a normed space. The second derivatives of the
change of coordinates cancel between force and differentiated momentum. This
comparison uses the sign convention of the intrinsic first variation and requires
no Legendre inversion.
-/

public section

noncomputable section

open Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

private theorem eulerCovector_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → E × E → ℝ) (B : ℝ → F × F → ℝ) (x : ℝ → E) (y : ℝ → F) (f : E → F)
    (hx : ContDiffAt ℝ 1 x t) (hy : ContDiffAt ℝ ∞ y t)
    (hf : ContDiffAt ℝ 2 f (x t)) (he : y =ᶠ[𝓝 t] f ∘ x)
    (hrel : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (x s, deriv x s)]
      fun w ↦ B s (f w.1, fderiv ℝ f w.1 w.2))
    (hB : ContDiffAt ℝ 2 (uncurry B) (t, y t, deriv y t)) :
    ((JetAt.mk (r := 2) y hy).eulerCovector B).comp (fderiv ℝ f (x t)) =
      fderiv ℝ (fun z ↦ A t (z, deriv x t)) (x t) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ A r (x r, u)) (deriv x r)) t := by
  have hy₂ : ContDiffAt ℝ 2 y t := hy.of_le (by simp)
  have hc : ContinuousAt (fun s ↦ (s, y s, deriv y s)) t :=
    continuousAt_id.prodMk (hy.continuousAt.prodMk (hy.continuousAt_deriv (by simp)))
  have hx' := hx.eventually_differentiableAt le_rfl
  have hf' := hx.continuousAt.eventually (hf.eventually_differentiableAt one_le_two)
  have hd : deriv y =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (x s) (deriv x s) := by
    filter_upwards [he.deriv, hx', hf'] with s hs hxs hfs
    exact hs.trans (hfs.hasFDerivAt.comp_hasDerivAt s hxs.hasDerivAt).deriv
  have hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (B s)
      (f (x s), fderiv ℝ f (x s) (deriv x s)) := by
    filter_upwards [he, hd, hc.eventually (hB.eventually_differentiableAt one_le_two)]
      with s hs hds hBs
    change y s = f (x s) at hs
    rw [← hds, ← hs]
    exact hBs.comp (f := fun w : F × F ↦ (s, w)) _ (by fun_prop)
  let P := deriv (fun r ↦ fderiv ℝ (fun u ↦ B r (y r, u)) (deriv y r)) t
  have hm : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ B s (f (x s), u)) (fderiv ℝ f (x s) (deriv x s))) P t := by
    refine ((contDiffAt_momentum hy₂ hB).differentiableAt one_ne_zero).hasDerivAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [he, hd] with s hs hds
    change y s = f (x s) at hs
    rw [hs, hds]
  have ht := (hasDerivAt_momentum_of_comp (v := deriv x) (L := A) (L' := B)
    hx'.self_of_nhds.hasDerivAt hf hrel hdiff hm).deriv
  have ht₀ : y t = f (x t) := he.eq_of_nhds
  have ht₁ : deriv y t = fderiv ℝ f (x t) (deriv x t) := hd.eq_of_nhds
  rw [JetAt.eulerCovector_mk hB hy]
  change (_ - P).comp _ = _
  -- The Hessian terms from the force and the differentiated momentum cancel.
  rw [ht, ht₀, ht₁]
  rw [sub_add_cancel_left, ← neg_sub P]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Pull a time-dependent Lagrangian back along the tangent map of the inverse chart. -/
def localLagrangian (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞)
    (L : ℝ → TangentBundle I Q → ℝ) (r : ℝ) (z : F × F) : ℝ :=
  L r (tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.1, z.2⟩)

variable {L : ℝ → TangentBundle I Q → ℝ} {γ : ℝ → Q}

/-- Evaluate the local Lagrangian at an arbitrary pair of model coordinates. -/
theorem localLagrangian_apply (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞)
    (L : ℝ → TangentBundle I Q → ℝ) (r : ℝ) (z : F × F) :
    localLagrangian φ L r z = L r (tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.1, z.2⟩) :=
  (rfl)

/-- In chart coordinates the local Lagrangian has its original value on every velocity. -/
theorem localLagrangian_apply_mfderiv (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞)
    (L : ℝ → TangentBundle I Q → ℝ) (t : ℝ) {x : Q} (hφ : x ∈ φ.source)
    (v : TangentSpace I x) :
    localLagrangian φ L t (φ x, mfderiv I 𝓘(ℝ, F) φ x v) = L t ⟨x, v⟩ :=
  congrArg (L t) (φ.tangentMap_symm_apply (by simp) ⟨x, v⟩ hφ)

variable [IsManifold I 1 Q]

/-- Joint regularity of the Lagrangian in chart coordinates. -/
theorem contDiffAt_localLagrangian {m : WithTop ℕ∞} (hm : m + 1 ≤ ∞)
    {x : Q} {v : TangentSpace I x}
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) m (uncurry L)
      (t, (⟨x, v⟩ : TangentBundle I Q)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : x ∈ φ.source) :
    ContDiffAt ℝ m (uncurry (localLagrangian φ L))
      (t, φ x, mfderiv I 𝓘(ℝ, F) φ x v) := by
  let y := φ x
  let u : F := mfderiv I 𝓘(ℝ, F) φ x v
  have hu : tangentMap 𝓘(ℝ, F) I φ.symm ⟨y, u⟩ = (⟨x, v⟩ : TangentBundle I Q) :=
    φ.tangentMap_symm_apply (by simp) ⟨x, v⟩ hφ
  have htangent : ContMDiffAt 𝓘(ℝ, F).tangent I.tangent m
      (tangentMap 𝓘(ℝ, F) I φ.symm) (⟨y, u⟩ : TangentBundle 𝓘(ℝ, F) F) :=
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds
      (φ.map_source hφ))).contMDiffAt_tangentMap hm
  have hmk : ContMDiff 𝓘(ℝ, ℝ × F × F) 𝓘(ℝ, F).tangent m
      (fun z : ℝ × F × F ↦ (⟨z.2.1, z.2.2⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_tangentBundle_mk_modelSpace contDiff_snd.fst.contMDiff contDiff_snd.snd.contMDiff
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × F × F) (𝓘(ℝ, ℝ).prod I.tangent) m
      (fun z : ℝ × F × F ↦ (z.1, tangentMap 𝓘(ℝ, F) I φ.symm ⟨z.2.1, z.2.2⟩)) (t, y, u) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (htangent.comp (t, y, u) hmk.contMDiffAt)
  rw [← hu] at hL
  exact (hL.comp (t, y, u) hp).contDiffAt

private theorem tangentChart {x : Q} (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞)
    (hφ : x ∈ φ.source) :
    I.IsInteriorPoint x ∧ ∀ᶠ y in 𝓝 (extChartAt I x x), ∀ u : E,
      (extChartAt I.tangent (⟨x, 0⟩ : TangentBundle I Q)).symm (y, u) =
        tangentMap 𝓘(ℝ, F) I φ.symm
          ⟨(φ ∘ (extChartAt I x).symm) y, fderiv ℝ (φ ∘ (extChartAt I x).symm) y u⟩ := by
  have hx : I.IsInteriorPoint x :=
    ((φ.isLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ hφ).isInteriorPoint_iff (by simp)).mpr
      BoundarylessManifold.isInteriorPoint
  refine ⟨hx, ?_⟩
  let e := extChartAt I x
  have hr : ∀ᶠ y in 𝓝 (e x), Set.range I ∈ 𝓝 y :=
    eventually_mem_nhds_iff.mpr (mem_interior_iff_mem_nhds.mp hx)
  have he : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hx)
  have hc : ContinuousAt e.symm (e x) :=
    continuousAt_extChartAt_symm (I := I) x
  have hev : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ φ.source :=
    (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from he).and (by
      apply hc.preimage_mem_nhds
      rw [e.left_inv (mem_extChartAt_source (I := I) x)]
      exact φ.open_source.mem_nhds hφ)
  filter_upwards [hev, hr] with y hy hry
  intro u
  let S := 𝓘(ℝ, E)
  have hd : MDifferentiableAt S I e.symm y :=
    (mdifferentiableWithinAt_extChartAt_symm hy.1).mdifferentiableAt hry
  -- Identify the inverse tangent-bundle chart using the inverse trivialization.
  have hchart :
      (extChartAt I.tangent (⟨x, 0⟩ : TangentBundle I Q)).symm (y, u) =
        tangentMap S I e.symm ⟨y, u⟩ := by
    have hb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (I := I) (x := x) hy.1
    rw [Bundle.extChartAt_symm_apply_of_mem_baseSet
      (⟨x, 0⟩ : TangentBundle I Q) (IB := I) hb u,
      ← Bundle.Trivialization.symmL_apply _ (R := ℝ) hb,
      TangentBundle.symmL_trivializationAt (I := I) (x₀ := x) (x := (extChartAt I x).symm y) hb,
      (extChartAt I x).right_inv hy.1, mfderivWithin_of_mem_nhds hry]
    rfl
  rw [hchart]
  have hf := mfderiv_comp_apply y (φ.mdifferentiableAt (by simp) hy.2) hd u
  rw [mfderiv_eq_fderiv] at hf
  change fderiv ℝ (φ ∘ e.symm) y u = mfderiv I 𝓘(ℝ, F) φ (e.symm y) (mfderiv S I e.symm y u) at hf
  rw [hf]
  exact (φ.tangentMap_symm_apply (by simp) (tangentMap S I e.symm ⟨y, u⟩) hy.2).symm

/-- Pulling the jet covector back along the chart differential gives the intrinsic
Euler–Lagrange covector. -/
theorem jetEuler_comp_mfderiv
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source) :
    ((JetAt.mk (r := 2) (φ ∘ γ)
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
    ).eulerCovector (localLagrangian φ L)).comp (mfderiv I 𝓘(ℝ, F) φ (γ t)) =
      eulerLagrangeCovector I L γ t := by
  let B := localLagrangian φ L
  have hy : ContDiffAt ℝ ∞ (φ ∘ γ) t :=
    ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
  -- The chart into a vector space already forces this point to be interior.
  obtain ⟨hInt, htr⟩ := tangentChart φ hφ
  let c := extChartAt I (γ t)
  let x := c ∘ γ
  let y := φ ∘ γ
  let f := φ ∘ c.symm
  let w : TangentBundle I Q := ⟨γ t, 0⟩
  let A : ℝ → E × E → ℝ := fun r z ↦ L r ((extChartAt I.tangent w).symm z)
  have hx : ContDiffAt ℝ 1 x t :=
    (contMDiffAt_iff_target.mp hγ).2.contDiffAt.of_le (by simp)
  have hφm := φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)
  have hf : ContDiffAt ℝ 2 f (x t) :=
    (hφm.of_le (by simp)).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hInt
  have he : y =ᶠ[𝓝 t] f ∘ x := by
    have hc : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
      hγ.continuousAt (extChartAt_source_mem_nhds (I := I) (γ t))
    filter_upwards [hc] with s hs
    exact congrArg φ (c.left_inv hs).symm
  have hAB : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (x s, deriv x s)]
      fun w ↦ B s (f w.1, fderiv ℝ f w.1 w.2) := by
    filter_upwards [hx.continuousAt.eventually htr.eventually_nhds] with s hs
    filter_upwards [continuousAt_fst.eventually hs] with w hw
    exact congrArg (L s) (hw w.2)
  have hB : ContDiffAt ℝ 2 (uncurry B) (t, y t, deriv y t) := by
    unfold y
    rw [← curveVelocity_eq_deriv, curveVelocity_map (φ.mdifferentiableAt (by simp) hφ)
      (hγ.mdifferentiableAt (by simp))]
    rw [curveVelocityLift_apply] at hL
    exact contDiffAt_localLagrangian (by simp) hL φ hφ
  have hmf : mfderiv I 𝓘(ℝ, F) φ (γ t) = fderiv ℝ f (x t) := by
    rw [(hφm.mdifferentiableAt (by simp)).mfderiv,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInt)]
    rfl
  have h := eulerCovector_comp A B x y f hx hy hf he hAB hB
  rw [hmf, eulerLagrangeCovector_def]
  exact h

/-- The jet expression in any smooth chart evaluates to the intrinsic Euler–Lagrange covector. -/
theorem jetEuler_eq_eulerLagrangeCovector
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source)
    (v : TangentSpace I (γ t)) :
    (JetAt.mk (r := 2) (φ ∘ γ)
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
    ).eulerCovector (localLagrangian φ L) (mfderiv I 𝓘(ℝ, F) φ (γ t) v) =
      eulerLagrangeCovector I L γ t v := by
  exact congrArg (fun k : TangentSpace I (γ t) →L[ℝ] ℝ ↦ k v)
    (jetEuler_comp_mfderiv hL hγ φ hφ)

end TauCeti.Manifold
