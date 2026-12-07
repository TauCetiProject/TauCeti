/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport
public import TauCeti.Geometry.Symplectic.Flux.OrderedFlow

import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Ordered flows of compactly supported symplectic vector fields

Let `σ` be a closed two-form on a boundaryless finite-dimensional manifold `M`, compact or not, and
let `Y₀, …, Y_(k-1)` be complete smooth symplectic vector fields vanishing outside a compact set
`L`. For smooth time functions `A i` with `A i 0 = 0`, the ordered symplectic flow

`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`

(`TauCeti.orderedGlobalFlowDiffeotopy`) is the identity outside `L`
(`TauCeti.orderedGlobalFlowDiffeotopy_apply_of_forall_eq_zero`). This file computes it modulo
Hamiltonian vector fields of compactly supported functions, in compactly supported cohomology
`H¹_c(M)`, as `TauCeti.Geometry.Symplectic.Flux.OrderedFlow` does in `H¹_dR(M)`. These are the
corrections by which a compactly supported symplectic isotopy is made a compactly supported
Hamiltonian isotopy.

* **Pushforward.** A diffeotopy equal to the identity outside a compact set acts trivially on
  `H¹_c(M)` (`TauCeti.Diffeotopy.mpullback_final_sub_mem_exactCompactlySupportedForms`). So if its
  final diffeomorphism `φ₁` preserves `σ`, and `ι_Y σ` is compactly supported and closed, then
  `(φ₁)_* Y` differs from `Y` by the Hamiltonian vector field of a compactly supported function
  (`TauCeti.Diffeotopy.exists_hasCompactSupport_eval₂_mfderiv_final_eq_add`).
* **Velocity.** At every time `t` the velocity field `X_t` of `ψ` differs from `∑ i, A i'(t) Y i`
  by the Hamiltonian vector field of a compactly supported function, so
  `[ι_(X_t) σ] = ∑ i, A i'(t) [ι_(Y i) σ]` in `H¹_c(M)` (`TauCeti.Diffeotopy.`
  `exists_hasCompactSupport_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub`).
  Consequently, if the velocity field of a diffeotopy `φ_t` differs from `∑ i, A i'(t) Y i` by a
  compactly supported Hamiltonian vector field, so does the velocity field of the corrected
  diffeotopy `ψ_t⁻¹ ∘ φ_t` from zero
  (`TauCeti.Diffeotopy.exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm`).
* **Flux.** The compactly supported flux of `ψ` is `∑ i, A i 1 [ι_(Y i) σ]`
  (`TauCeti.Diffeotopy.compactFlux_orderedGlobalFlowDiffeotopy`).

The compact support is the point: on a noncompact manifold a Hamiltonian vector field vanishing
outside a compact set need not have a compactly supported Hamiltonian, and the obstruction is a
class in `H¹_c(M)`. On the cylinder `ℝ × S¹`, the field `f(r) ∂_θ` with `∫ f ≠ 0` is the
Hamiltonian vector field of a primitive of `f`, which is constant near both ends of the cylinder,
with different constants.

## Main results

* `TauCeti.Diffeotopy.exists_hasCompactSupport_eval₂_mfderiv_final_eq_add`: `(φ₁)_* Y - Y` is the
  Hamiltonian vector field of a compactly supported function.
* `exists_hasCompactSupport_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub`,
  in the namespace `TauCeti.Diffeotopy`: the instantaneous classes in `H¹_c(M)` of an ordered
  flow of compactly supported symplectic vector fields.
* `TauCeti.Diffeotopy.exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm`: the
  corrected isotopy `ψ_t⁻¹ ∘ φ_t` has compactly supported Hamiltonians.
* `TauCeti.Diffeotopy.compactFlux_orderedGlobalFlowDiffeotopy`: the compactly supported flux of an
  ordered symplectic flow.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 4.
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

open SmoothForm

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable {σ : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Pushforward by a symplectomorphism isotopic to the identity with compact support.** If the
final diffeomorphism `φ₁` of a diffeotopy equal to the identity outside a compact set preserves `σ`,
and `Y` is a smooth vector field whose contraction `ι_Y σ` is compactly supported and closed, then
the pushforward `(φ₁)_* Y` differs from `Y` by the Hamiltonian vector field of a smooth compactly
supported function `f`: `σ(dφ₁ (Y z), v) = σ(Y (φ₁ z), v) + df(v)` for every tangent vector `v` at
`φ₁ z`. -/
theorem exists_hasCompactSupport_eval₂_mfderiv_final_eq_add {Φ : Diffeotopy I ∞ M} {K : Set M}
    (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ)
    (hΦ : Φ.final ∈ diffeomorphStabilizer σ) {Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : σ.interiorₗ Y ∈ compactlySupportedClosedForms I M 1) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      ∀ (z : M) (v : TangentSpace I (Φ.final z)),
        SmoothBundleForm.eval₂ σ (Φ.final z) (mfderiv I I Φ.final z (Y z)) v =
          SmoothBundleForm.eval₂ σ (Φ.final z) (Y (Φ.final z)) v +
            mvfderiv I f (Φ.final z) v := by
  -- Pullback along `φ₁⁻¹`, the final map of the inverse diffeotopy, changes `ι_Y σ` by `df` for a
  -- compactly supported `f`.
  have hex := Φ.symm.mpullback_final_sub_mem_exactCompactlySupportedForms hK (eqOn_id_symm hΦK)
    ⟨_, hY⟩
  rw [final_symm] at hex
  obtain ⟨f, hf, hfc, hdf⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I hex
  exact ⟨f, hf, hfc, Φ.eval₂_mfderiv_final_eq_add_of_mextDeriv_eq hΦ hdf⟩

variable {k : ℕ}

/-- **The velocity field of an ordered flow of compactly supported symplectic vector fields.**
For a closed two-form `σ`, complete smooth symplectic vector fields `Y i` vanishing outside a
compact set and smooth time functions `A i` with `A i 0 = 0`, the velocity field `X_t` of the
ordered flow `ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` differs at each time `t` from
`∑ i, A i'(t) Y i` by the Hamiltonian vector field of a smooth compactly supported function. In
`H¹_c(M)`, `[ι_(X_t) σ] = ∑ i, A i'(t) [ι_(Y i) σ]`. -/
theorem
    exists_hasCompactSupport_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub
    (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    {L : Set M} (hL : IsCompact L) (hYL : ∀ i, ∀ x ∉ L, Y i x = 0) (A : Fin k → ℝ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0) (t : unitInterval) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ σ.IsHamiltonianVectorField f
      fun x ↦ (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
        hA₀).velocity t x - ∑ i, deriv (A i) t • Y i x := by
  induction k with
  | zero =>
    simp_rw [orderedGlobalFlowDiffeotopy_of_fin_zero, velocity_refl, Fin.sum_univ_zero,
      Pi.zero_apply, sub_zero]
    exact ⟨fun _ ↦ 0, contMDiff_const, HasCompactSupport.zero,
      SmoothTwoForm.isHamiltonianVectorField_const 0⟩
  | succ k ih =>
    -- The ordered flow of the last `k` fields satisfies the claim for the times `A i.succ`.
    obtain ⟨f, hf, hfc, hfX⟩ := ih (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ)
      (fun i ↦ hc i.succ) (fun i ↦ hYL i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
      (fun i ↦ hA₀ i.succ)
    set F := globalFlowDiffeotopyAlong le_top (Y 0).contMDiff (hc 0) (A 0) (hA 0) (hA₀ 0)
    have hF := timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ (hY 0) (hc 0)
      (A 0) (hA 0) (hA₀ 0) t
    -- The remaining fields, weighted by the derivatives of their time functions.
    set Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := ∑ i : Fin k, deriv (A i.succ) t • Y i.succ
    have hZ : Z ∈ σ.symplecticVectorFields :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hY i.succ)
    have hZx : ∀ x, Z x = ∑ i : Fin k, deriv (A i.succ) t • Y i.succ x := fun x ↦ by simp [Z]
    have hZL : ∀ x ∉ L, Z x = 0 := fun x hx ↦ by simp [hZx, hYL _ x hx]
    -- The time-`t` map `ψ^(Y 0)_(A 0 t)` is the final map of the flow of `Y 0` for that duration,
    -- which is the identity outside `L`, so it changes `Z` by a compactly supported Hamiltonian
    -- vector field.
    have hGF : (globalFlowDiffeotopy le_top (Y 0).contMDiff (hc 0) (A 0 t)).final =
        F.timeSlice t := Diffeomorph.ext fun x ↦ by
      rw [final_apply, globalFlowDiffeotopy_apply, timeSlice_apply, globalFlowDiffeotopyAlong_apply]
      simp
    obtain ⟨g, hg, hgc, hgZ⟩ :=
      exists_hasCompactSupport_eval₂_mfderiv_final_eq_add
        (Φ := globalFlowDiffeotopy le_top (Y 0).contMDiff (hc 0) (A 0 t)) hL
        (fun s x hx ↦ globalFlowDiffeotopy_apply_of_eq_zero le_top (Y 0).contMDiff (hc 0) _
          (hYL 0 x hx) s)
        (hGF ▸ hF) (SmoothTwoForm.interiorₗ_mem_compactlySupportedClosedForms hZ hL hZL)
    rw [hGF] at hgZ
    have key := isHamiltonianVectorField_velocity_trans_sub_sub _ F hF
      (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) (by simpa only [hZx] using hfX)
      hgZ
    refine ⟨fun x ↦ f ((F.timeSlice t).symm x) + g x,
      (hf.comp (F.timeSlice t).symm.contMDiff).add hg,
      (hfc.comp_homeomorph (F.timeSlice t).symm.toHomeomorph).add hgc, ?_⟩
    rw [orderedGlobalFlowDiffeotopy_succ]
    convert key using 2 with x
    rw [velocity_globalFlowDiffeotopyAlong, Fin.sum_univ_succ, hZx]
    abel

/-- **Correcting an isotopy by an ordered flow of compactly supported symplectic vector fields.**
Let `σ` be a closed two-form, `Y i` complete smooth symplectic vector fields vanishing outside a
compact set and `A i` smooth time functions with `A i 0 = 0`, with ordered flow
`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)`. If the velocity field of a diffeotopy
`φ_t` at time `t` differs from `∑ i, A i'(t) Y i` by the Hamiltonian vector field of a smooth
compactly supported function, then the velocity field of the corrected diffeotopy `ψ_t⁻¹ ∘ φ_t` at
time `t` is the Hamiltonian vector field of a smooth compactly supported function. -/
theorem exists_hasCompactSupport_isHamiltonianVectorField_velocity_trans_symm
    (hσ : σ.IsClosed) {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ σ.symplecticVectorFields) (hc : ∀ i, IsCompleteVectorField (Y i))
    {L : Set M} (hL : IsCompact L) (hYL : ∀ i, ∀ x ∉ L, Y i x = 0) (A : Fin k → ℝ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0) (Φ : Diffeotopy I ∞ M)
    (t : unitInterval) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hΦ : σ.IsHamiltonianVectorField f fun x ↦ Φ.velocity t x - ∑ i, deriv (A i) t • Y i x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧ σ.IsHamiltonianVectorField g
      ((Φ.trans (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A
        hA hA₀).symm).velocity t) := by
  set Ψ := orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA hA₀
  obtain ⟨h, hh, hhc, hΨ⟩ :=
    exists_hasCompactSupport_isHamiltonianVectorField_velocity_orderedGlobalFlowDiffeotopy_sub
      hσ hY hc hL hYL A hA hA₀ t
  -- The two velocity fields differ by the Hamiltonian vector field of `f - h`.
  have hdiff := hΦ.sub hΨ (hf.mdifferentiable (by simp)) (hh.mdifferentiable (by simp))
  have hfield : ((fun x ↦ Φ.velocity t x - ∑ i, deriv (A i) t • Y i x) -
      fun x ↦ Ψ.velocity t x - ∑ i, deriv (A i) t • Y i x) =
      fun x ↦ Φ.velocity t x - Ψ.velocity t x :=
    funext fun x ↦ sub_sub_sub_cancel_right _ _ _
  rw [hfield] at hdiff
  exact ⟨(f - h) ∘ Ψ.timeSlice t, (hf.sub hh).comp (Ψ.timeSlice t).contMDiff,
    (hfc.sub hhc).comp_homeomorph (Ψ.timeSlice t).toHomeomorph,
    isHamiltonianVectorField_velocity_trans_symm Φ Ψ
      (timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσ hY hc A hA hA₀ t)
      ((hf.sub hh).mdifferentiable (by simp)) hdiff⟩

/-- **The compactly supported flux of an ordered symplectic flow.** For a closed two-form `σ`,
complete smooth symplectic vector fields `Y i` vanishing outside a compact set, with contractions
`ι_(Y i) σ = α i`, and smooth time functions `A i` with `A i 0 = 0`, the ordered flow
`ψ_t = ψ^(Y 0)_(A 0 t) ∘ ⋯ ∘ ψ^(Y (k-1))_(A (k-1) t)` has compactly supported flux
`∑ i, A i 1 [α i]`. -/
theorem compactFlux_orderedGlobalFlowDiffeotopy (σ : closedForms I M 2)
    {Y : Fin k → Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hY : ∀ i, Y i ∈ SmoothTwoForm.symplecticVectorFields σ.val)
    (hc : ∀ i, IsCompleteVectorField (Y i)) {L : Set M} (hL : IsCompact L)
    (hYL : ∀ i, ∀ x ∉ L, Y i x = 0) {α : Fin k → compactlySupportedClosedForms I M 1}
    (hYα : ∀ i, SmoothTwoForm.interiorₗ σ.val (Y i) = (α i).val) (A : Fin k → ℝ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA₀ : ∀ i, A i 0 = 0)
    (hΦ : (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).final ∈ diffeomorphStabilizer σ.val)
    (hcΦ : (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).fluxForm σ.val ∈ compactlySupportedForms I M 1) :
    (orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i) (fun i ↦ (Y i).contMDiff) hc A hA
      hA₀).compactFlux σ hΦ hcΦ = ∑ i, A i 1 • compactlySupportedDeRhamCohomology.mk I 1 (α i) := by
  have hσ : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms I σ.val).1 σ.property)
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    simp_rw [orderedGlobalFlowDiffeotopy_of_fin_zero] at hΦ hcΦ ⊢
    exact compactFlux_refl σ hΦ hcΦ
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [orderedGlobalFlowDiffeotopy_succ] at hΦ hcΦ ⊢
    -- The ordered flow of the last `k` fields, and the flow of `Y 0`, are the identity outside `L`.
    set Ψ := orderedGlobalFlowDiffeotopy le_top (fun i ↦ Y i.succ) (fun i ↦ (Y i.succ).contMDiff)
      (fun i ↦ hc i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ) (fun i ↦ hA₀ i.succ)
    set F := globalFlowDiffeotopyAlong le_top (Y 0).contMDiff (hc 0) (A 0) (hA 0) (hA₀ 0)
    have hΨL (t : unitInterval) : EqOn (fun x ↦ Ψ (t, x)) id Lᶜ := fun x hx ↦
      orderedGlobalFlowDiffeotopy_apply_of_forall_eq_zero le_top _ _ _ _ _ _
        (fun i ↦ hYL i.succ x hx) t
    have hFL (t : unitInterval) : EqOn (fun x ↦ F (t, x)) id Lᶜ := fun x hx ↦
      globalFlowDiffeotopyAlong_apply_of_eq_zero le_top (Y 0).contMDiff (hc 0) (A 0) (hA 0) (hA₀ 0)
        (hYL 0 x hx) t
    have hΨσ := final_mem_diffeomorphStabilizer
      (timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσ
        (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ) (fun i ↦ hc i.succ) (fun i ↦ A i.succ)
        (fun i ↦ hA i.succ) (fun i ↦ hA₀ i.succ))
    have hFσ := final_mem_diffeomorphStabilizer
      (timeSlice_globalFlowDiffeotopyAlong_mem_diffeomorphStabilizer hσ (hY 0) (hc 0) (A 0) (hA 0)
        (hA₀ 0))
    rw [compactFlux_trans Ψ F σ hΨσ hFσ hΦ (Ψ.fluxForm_mem_compactlySupportedForms σ.val hL hΨL)
        (F.fluxForm_mem_compactlySupportedForms σ.val hL hFL) hcΦ hL hΨL,
      ih (Y := fun i ↦ Y i.succ) (fun i ↦ hY i.succ) (fun i ↦ hc i.succ) (fun i ↦ hYL i.succ)
        (fun i ↦ hYα i.succ)]
    -- The flux form of the flow of `Y 0` along `A 0` is `A 0 1 ι_(Y 0) σ = A 0 1 α 0`.
    congr 1
    rw [compactFlux_def, ← map_smul]
    exact congrArg _ (Subtype.ext ((fluxForm_globalFlowDiffeotopyAlong (hY 0) (hc 0) (A 0) (hA 0)
      (hA₀ 0)).trans (by rw [hYα 0, Submodule.coe_smul])))

end Diffeotopy

end TauCeti
