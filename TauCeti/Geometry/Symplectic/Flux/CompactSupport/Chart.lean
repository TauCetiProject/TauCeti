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
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.VectorSpace
import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Topology.OpenPartialHomeomorph.Support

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
of `F` (`TauCeti.SymplecticForm.mapsTo_hamiltonianFlow`), so the flow of `X_f` is read through
`κ` as the flow of `X_F` (`PartialDiffeomorph.flowOf_eq_symm_flowOf`), which is the flow `ψ`
(`TauCeti.SymplecticForm.flowOf_hamiltonianVectorField_constSmooth`).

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
`ω₀` back to the nondegenerate form `σ`, and `f` agrees with `F ∘ κ` near a point `y` of the
source, where `F` is differentiable at `κ y`, then the differential of `κ` at `y` carries the
Hamiltonian vector field of `f` at `y` to the Hamiltonian vector field of `F` at `κ y`. -/
private theorem mfderiv_hamiltonianVectorField_eq (hσ : σ.IsNondegenerate)
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    {f : M → ℝ} {y : M} (hy : y ∈ κ.source) (hf : f =ᶠ[𝓝 y] F ∘ κ)
    (hFy : DifferentiableAt ℝ F (κ y)) :
    mfderiv I 𝓘(ℝ, V) κ y (σ.hamiltonianVectorField f y) = ω₀.hamiltonianVectorField F (κ y) := by
  have hsurj : Surjective (mvfderiv I κ y) := fun w ↦ by
    obtain ⟨v, hv⟩ := (κ.isInvertible_mfderiv (by simp) hy).surjective w
    exact ⟨v, by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      exact hv⟩
  rw [hf.hamiltonianVectorField_eq σ, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  exact hσ.mvfderiv_hamiltonianVectorField_comp (κ.mdifferentiableAt (by simp) hy) hsurj
    (hκσ _ hy) hFy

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
  have htsupp : tsupport f ⊆ κ.symm '' tsupport F :=
    κ.toOpenPartialHomeomorph.tsupport_indicator_comp_subset_image hFc hFt
  have hfc : HasCompactSupport f := IsCompact.of_isClosed_subset
    (κ.toOpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport hFc hFt)
    (isClosed_tsupport f) htsupp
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
  refine ⟨(globalFlowDiffeotopy le_top X.contMDiff hc a).final,
    SmoothForm.final_globalFlowDiffeotopy_mem_compactHamiltonianGroup hσ.isClosed hnd hfs hfc hXf
      hc a, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Diffeotopy.final_apply]
    exact globalFlowDiffeotopy_apply_of_eq_zero le_top X.contMDiff hc a
      (hXf.apply_eq_zero_of_notMem_tsupport hnd fun h ↦ hx (htsupp h)) 1
  · -- Through `κ`, the flow of `X` is the flow of the Hamiltonian vector field `Y` of `F` for the
    -- constant form `ω₀`, which is the Hamiltonian flow of `F` and keeps the target invariant.
    set Y := ω₀.constSmooth.hamiltonianVectorField F
    have hY : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
        (fun z ↦ (⟨z, Y z⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
      (SymplecticForm.isNondegenerate_constSmooth ω₀).contMDiff_hamiltonianVectorField (n := 1)
        (by simp) (hF.contMDiff.of_le (by simp))
    have hψ := ω₀.flowOf_hamiltonianVectorField_constSmooth (hF.of_le (by simp)) hX
    have hXY (y : M) (hy : y ∈ κ.source) : mfderiv I 𝓘(ℝ, V) κ y (X y) = Y (κ y) := by
      simp only [Y, SymplecticForm.hamiltonianVectorField_constSmooth]
      exact mfderiv_hamiltonianVectorField_eq hnd hκσ hy (hfeq y hy)
        (hF.differentiable (by simp) _)
    obtain ⟨-, h⟩ := κ.flowOf_eq_symm_flowOf (by simp) hv.contMDiffOn hY hXY hx
      ((ω₀.isCompleteVectorField_hamiltonianVectorField_constSmooth hX).mem_flowDomain a _)
      fun s _ ↦ by rw [hψ]; exact ω₀.mapsTo_hamiltonianFlow F hX hFt s (κ.map_source hx)
    rw [Diffeotopy.final_apply, globalFlowDiffeotopy_apply, Set.Icc.coe_one, mul_one,
      ← globalFlow_apply hv hc, ← flowOf_eq_globalFlow hv hc, h, hψ]

end SmoothTwoForm

end TauCeti
