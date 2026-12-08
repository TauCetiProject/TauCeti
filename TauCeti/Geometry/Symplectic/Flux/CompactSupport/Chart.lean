/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# Compactly supported Hamiltonian diffeomorphisms read in a symplectic chart

Let `σ` be a symplectic form on a boundaryless Hausdorff manifold `M`, and let `κ` be a partial
diffeomorphism from `M` to a finite-dimensional vector space `V` pulling a constant symplectic
form `ω₀` back to `σ` on its source, such as a Darboux chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`). A smooth compactly supported
Hamiltonian `F` on `V` whose closed support lies in the target of `κ` gives the time maps `ψ_a`
of its Hamiltonian flow on `(V, ω₀)` (`TauCeti.SymplecticForm.hamiltonianFlow`). This file shows
that each of them, read through `κ`, is an element of the compactly supported Hamiltonian group
`Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`): some `Φ ∈ Ham_c(M, σ)` is
`κ⁻¹ ∘ ψ_a ∘ κ` on the source of `κ` and the identity outside the compact set `κ⁻¹ (supp F)`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow`).
So a local perturbation constructed on the model space by a Hamiltonian flow, such as a localized
translation or twist, is realized on `M` by a compactly supported Hamiltonian isotopy.

**The construction.** The function `f = F ∘ κ` on the source of `κ`, extended by `0`, is smooth
with compact support in `κ⁻¹ (supp F)` (`PartialDiffeomorph.contMDiff_indicator_comp`), and `Φ`
is the time-`a` map of the flow of its Hamiltonian vector field `X_f`, which lies in `Ham_c(M, σ)`
(`TauCeti.SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup`). Since `κ` pulls
`ω₀` back to `σ`, its differential carries `X_f` to the Hamiltonian vector field `X_F` of `F`
for `ω₀` (`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_hamiltonianVectorField_comp`). The
flow of `X_F` keeps the target of `κ` invariant, because it fixes every point outside the support
of `F` (`TauCeti.SymplecticForm.mapsTo_hamiltonianFlow`), so the curves `t ↦ κ⁻¹ (ψ_t (κ x))`
are integral curves of `X_f`, and the flow of `X_f` is read through `κ` as the flow of `X_F`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow`:
  the time maps of a compactly supported Hamiltonian flow in the target of a symplectic chart are
  realized by elements of `Ham_c(M, σ)`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Darboux charts) and Section 10.2 (the Hamiltonian group).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold Topology ContDiff NNReal

namespace TauCeti

namespace SmoothTwoForm

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {κ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
  {F : V → ℝ}

omit [T2Space M] in
/-- **The chart carries Hamiltonian vector fields to Hamiltonian vector fields.** If `κ` pulls
`ω₀` back to the nondegenerate form `σ`, and `f` agrees with `F ∘ κ` near `κ⁻¹ z`, where `F` is
differentiable at `z`, then the Hamiltonian vector field of `f` at `κ⁻¹ z` is the image of the
Hamiltonian vector field of `F` at `z` under the differential of `κ⁻¹`. -/
private theorem hamiltonianVectorField_symm_eq (hσ : σ.IsNondegenerate)
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    {f : M → ℝ} {z : V} (hz : z ∈ κ.target) (hf : f =ᶠ[𝓝 (κ.symm z)] F ∘ κ)
    (hFz : DifferentiableAt ℝ F z) :
    σ.hamiltonianVectorField f (κ.symm z) =
      mfderiv 𝓘(ℝ, V) I κ.symm z (ω₀.hamiltonianVectorField F z) := by
  have hy : κ.symm z ∈ κ.source := κ.map_target hz
  have hκz : κ (κ.symm z) = z := κ.right_inv hz
  have hsurj : Surjective (mvfderiv I κ (κ.symm z)) := fun w ↦ by
    obtain ⟨v, hv⟩ := (κ.isInvertible_mfderiv (by simp) hy).surjective w
    exact ⟨v, by rw [mvfderiv_apply_eq_mfderiv_apply]; exact hv⟩
  have hmap := hσ.mvfderiv_hamiltonianVectorField_comp (κ.mdifferentiableAt (by simp) hy) hsurj
    (hκσ _ hy) (g := F) (by rw [hκz]; exact hFz)
  rw [hκz, ← hf.hamiltonianVectorField_eq σ, mvfderiv_apply_eq_mfderiv_apply] at hmap
  have hinv := κ.mfderiv_symm_apply_mfderiv_apply (by simp) hy
    (σ.hamiltonianVectorField f (κ.symm z))
  rw [hκz] at hinv
  -- `hinv` is the goal read backwards; the tangent spaces at `κ⁻¹ z` and of `V` are type synonyms,
  -- so it closes the goal up to their definitional unfolding.
  rw [← hmap]
  exact hinv.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- **Hamiltonian orbits read through the chart are integral curves.** If the differential of
`κ⁻¹` carries the Hamiltonian vector field of `F` to the vector field `X` over the target of `κ`,
which contains the closed support of `F`, then for every `x` in the source the curve
`t ↦ κ⁻¹ (ψ_t (κ x))`, for the Hamiltonian flow `ψ` of `F`, is an integral curve of `X`. -/
private theorem isMIntegralCurve_symm_hamiltonianFlow {X : (x : M) → TangentSpace I x}
    (hXF : ∀ z ∈ κ.target,
      X (κ.symm z) = mfderiv 𝓘(ℝ, V) I κ.symm z (ω₀.hamiltonianVectorField F z))
    (hFt : tsupport F ⊆ κ.target) {K : ℝ≥0} (hX : LipschitzWith K (ω₀.hamiltonianVectorField F))
    {x : M} (hx : x ∈ κ.source) :
    IsMIntegralCurve (fun t ↦ κ.symm (ω₀.hamiltonianFlow F hX t (κ x))) X := by
  intro s
  set c : ℝ → V := fun t ↦ ω₀.hamiltonianFlow F hX t (κ x)
  have hcs : c s ∈ κ.target := ω₀.mapsTo_hamiltonianFlow F hX hFt s (κ.map_source hx)
  refine ((κ.symm.mdifferentiableAt (by simp) hcs).hasMFDerivAt.comp s
    (hasMFDerivAt_iff_hasFDerivAt.2
      (ω₀.hasDerivAt_hamiltonianFlow F hX (κ x) s).hasFDerivAt)).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  -- Both sides are evaluated at `1`, where `toSpanSingleton` and `smulRight 1` are `1 • ·`; the
  -- tangent spaces of `ℝ` and `V` are type synonyms, which block the `simp` lemmas for these.
  change mfderiv 𝓘(ℝ, V) I κ.symm (c s) ((1 : ℝ) • ω₀.hamiltonianVectorField F (c s)) =
    (1 : ℝ) • X (κ.symm (c s))
  rw [one_smul, one_smul, hXF _ hcs]

/-- **Compactly supported Hamiltonian flows in a symplectic chart.** Let `σ` be a symplectic form
on a boundaryless Hausdorff manifold `M` and `κ` a partial diffeomorphism from `M` to a
finite-dimensional vector space `V` pulling a constant symplectic form `ω₀` back to `σ` on its
source, such as a Darboux chart. Let `F` be a smooth compactly supported Hamiltonian on `V` whose
closed support lies in the target of `κ`, with globally Lipschitz Hamiltonian vector field. Then
for every time `a` some element `Φ` of `Ham_c(M, σ)` is the identity outside `κ⁻¹ (supp F)` and
is the time-`a` map `ψ_a` of the Hamiltonian flow of `F`, read through `κ`, on the source of
`κ`: `Φ x = κ⁻¹ (ψ_a (κ x))`. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow [I.Boundaryless]
    (hσ : σ.IsSymplectic)
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hFt : tsupport F ⊆ κ.target)
    {K : ℝ≥0} (hX : LipschitzWith K (ω₀.hamiltonianVectorField F)) (a : ℝ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∀ x ∉ κ.symm '' tsupport F, Φ x = x) ∧
      ∀ x ∈ κ.source, Φ x = κ.symm (ω₀.hamiltonianFlow F hX a (κ x)) := by
  have hnd : σ.IsNondegenerate := hσ.isNondegenerate
  -- The Hamiltonian `f = F ∘ κ`, extended by `0`, and its smooth complete vector field `X`.
  set f : M → ℝ := κ.source.indicator (F ∘ κ)
  have hfs : ContMDiff I 𝓘(ℝ) ∞ f := κ.contMDiff_indicator_comp hF.contMDiff hFc hFt
  have htsupp : tsupport f ⊆ κ.symm '' tsupport F := κ.tsupport_indicator_comp_subset hFc hFt
  have hfc : HasCompactSupport f := (hFc.image_of_continuousOn
    (κ.symm.contMDiffOn.continuousOn.mono hFt)).of_isClosed_subset (isClosed_tsupport f) htsupp
  have hfeq (x : M) (hx : x ∈ κ.source) : f =ᶠ[𝓝 x] F ∘ κ :=
    eventually_of_mem (κ.open_source.mem_nhds hx) fun y hy ↦ indicator_of_mem hy _
  let X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨σ.hamiltonianVectorField f, hnd.contMDiff_hamiltonianVectorField le_rfl (by simpa using hfs)⟩
  have hXf : σ.IsHamiltonianVectorField f X :=
    isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hnd.isInvertible_flat f
  have hc : IsCompleteVectorField X :=
    hnd.isCompleteVectorField_hamiltonianVectorField_of_hasCompactSupport (hfs.of_le (by simp)) hfc
  have hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by simp)
  -- Through `κ`, the flow of `X` is the flow of the Hamiltonian vector field of `F`.
  have hXF (z : V) (hz : z ∈ κ.target) :
      X (κ.symm z) = mfderiv 𝓘(ℝ, V) I κ.symm z (ω₀.hamiltonianVectorField F z) :=
    hamiltonianVectorField_symm_eq hnd hκσ hz (hfeq _ (κ.map_target hz))
      (hF.differentiable (by simp) z)
  refine ⟨(globalFlowDiffeotopy le_top X.contMDiff hc a).final,
    SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup hσ.isClosed hnd hfs hfc hXf
      hc a, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Diffeotopy.final_apply]
    exact globalFlowDiffeotopy_apply_of_eq_zero le_top X.contMDiff hc a
      (hXf.apply_eq_zero_of_notMem_tsupport hnd fun h ↦ hx (htsupp h)) 1
  · have h := globalFlow_eq_of_isMIntegralCurve hv hc
      (isMIntegralCurve_symm_hamiltonianFlow hXF hFt hX hx) a
    have h₀ : κ.symm (ω₀.hamiltonianFlow F hX 0 (κ x)) = x := by
      rw [Flow.map_zero_apply]
      exact κ.left_inv hx
    beta_reduce at h
    rw [h₀] at h
    rw [Diffeotopy.final_apply, globalFlowDiffeotopy_apply, Set.Icc.coe_one, mul_one,
      ← globalFlow_apply hv hc]
    exact h

end SmoothTwoForm

end TauCeti
