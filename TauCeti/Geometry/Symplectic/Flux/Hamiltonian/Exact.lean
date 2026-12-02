/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian

/-!
# Hamiltonian isotopies of exact symplectic manifolds are exact

Let `θ` be a one-form on a manifold `M` and `σ = -dθ`, so that `(M, σ, θ)` is an exact symplectic
manifold when `σ` is nondegenerate. If a diffeotopy `φ_t` has a Hamiltonian `F` for `σ`, read
along the motion (`TauCeti.Diffeotopy.HasHamiltonian`), then its final diffeomorphism changes `θ`
by an exact form: `φ₁^* θ = θ + d g` for a smooth function `g`, which vanishes at every
point which no `φ_t` moves and at which `F` vanishes at every time
(`TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ`). So when the
diffeotopy and its Hamiltonian are supported in a compact set, `φ₁^* θ - θ` is the differential of
a compactly supported function
(`TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms`).

The proof compares two formulas for the flux form of the diffeotopy
(`TauCeti.Diffeotopy.fluxForm`). For the exact two-form `dθ` it is `φ₁^* θ - θ` up to the
differential of `x ↦ ∫₀¹ θ(∂ₜ φ_t x) dt` (`TauCeti.Diffeotopy.exists_fluxForm_mextDerivₗ_eq`),
and for a diffeotopy with Hamiltonian `F` it is the differential of `x ↦ ∫₀¹ F (x, t) dt`
(`TauCeti.Diffeotopy.HasHamiltonian.exists_fluxForm_eq_mextDerivₗ`). Neither closedness nor
nondegeneracy of `σ` is used beyond `σ = -dθ`.

Consequently every element of the Hamiltonian group `Ham(M, σ)` pulls `θ` back to `θ` plus an
exact form (`TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`), and every
element of the compactly supported Hamiltonian group `Ham_c(M, σ)` to `θ` plus the differential of
a compactly supported function
(`SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup`, in the
namespace `TauCeti`).
Hamiltonian diffeomorphisms of an exact symplectic manifold are thus exact symplectomorphisms;
this is what makes Hamiltonian images of exact Lagrangians exact
(`TauCeti.Geometry.Symplectic.Lagrangian.Hamiltonian`), so that the actions of the generators
`L ∩ φ(L)` of their Floer complex are defined.

## Main results

* `TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ`: `φ₁^* θ = θ + d g`
  for a function `g` vanishing where the diffeotopy and its Hamiltonian do.
* `TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactForms`,
  `TauCeti.Diffeotopy.HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms`:
  `φ₁^* θ - θ` is exact, and compactly supported exact for compactly supported data.
* `TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`,
  `SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup`:
  the same for the elements of `Ham(M, σ)` and `Ham_c(M, σ)`, in the namespace `TauCeti`.

## Implementation notes

The proof of `TauCeti.Diffeotopy.HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ` takes
`g x = ∫₀¹ (θ_{φ_t x}(∂ₜ φ_t x) - F (x, t)) dt`. In terms of the velocity field `X_t` and the
Hamiltonian `H_t = F_t ∘ φ_t⁻¹` with `ι_{X_t} σ = dH_t`, the integrand is `(θ(X_t) - H_t) ∘ φ_t`.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Sections 3.1 and 10.2 (Hamiltonian isotopies and the flux of an exact
  symplectic form).
* Paul Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 7a.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {σ : SmoothForm J M ℝ 2} {θ : SmoothForm J M ℝ 1}

namespace Diffeotopy

variable {Φ : Diffeotopy J ∞ M} {F : M × unitInterval → ℝ}

/-- **Hamiltonian isotopies of exact symplectic manifolds are exact.** If `σ = -dθ` and the
diffeotopy `φ_t` has a Hamiltonian `F` for `σ`, read along the motion, then `φ₁^* θ = θ + d g` for
a smooth function `g` vanishing at every point `x` which no `φ_t` moves and at which `F (x, t) = 0`
for all `t`. -/
theorem HasHamiltonian.exists_mpullback_final_eq_add_mextDerivₗ (hθ : σ = -mextDerivₗ J 1 θ)
    (h : Φ.HasHamiltonian σ F) :
    ∃ g : SmoothForm J M ℝ 0,
      (∀ x, (∀ t, Φ (t, x) = x) → (∀ t, F (x, t) = 0) → g.val x = 0) ∧
        SmoothForm.mpullback Φ.final Φ.final.contMDiff θ = θ + mextDerivₗ J 0 g := by
  obtain ⟨g₁, hg₁0, hg₁⟩ := Φ.exists_fluxForm_mextDerivₗ_eq θ
  obtain ⟨g₂, hg₂0, hg₂⟩ := h.exists_fluxForm_eq_mextDerivₗ
  refine ⟨g₁ - g₂, fun x hΦx hFx ↦ ?_, ?_⟩
  · rw [Submodule.coe_sub, Pi.sub_apply, hg₁0 x hΦx, hg₂0 x hFx, sub_zero]
  -- The flux form of `σ = -dθ` is both `-(φ₁^* θ - θ - d g₁)` and `d g₂`.
  rw [hθ, ← neg_one_smul ℝ (mextDerivₗ J 1 θ), fluxForm_smul, hg₁] at hg₂
  rw [map_sub, ← hg₂]
  module

/-- **Hamiltonian isotopies of exact symplectic manifolds are exact.** If `σ = -dθ` and the
diffeotopy `φ_t` has a Hamiltonian for `σ`, read along the motion, then `φ₁^* θ - θ` is exact. -/
theorem HasHamiltonian.mpullback_final_sub_mem_exactForms (hθ : σ = -mextDerivₗ J 1 θ)
    (h : Φ.HasHamiltonian σ F) :
    SmoothForm.mpullback Φ.final Φ.final.contMDiff θ - θ ∈ exactForms J M 1 := by
  obtain ⟨g, -, hg⟩ := h.exists_mpullback_final_eq_add_mextDerivₗ hθ
  rw [exactForms_succ, hg, add_sub_cancel_left]
  exact LinearMap.mem_range_self _ g

/-- **Compactly supported Hamiltonian isotopies of exact symplectic manifolds are exact with
compact support.** If `σ = -dθ`, every `φ_t` is the identity outside a compact set `K` and the
diffeotopy has a Hamiltonian for `σ`, read along the motion, vanishing at every time outside a
compact set `L`, then `φ₁^* θ - θ` is compactly supported exact, although `θ` itself need not be
compactly supported. -/
theorem HasHamiltonian.mpullback_final_sub_mem_exactCompactlySupportedForms [R1Space M]
    (hθ : σ = -mextDerivₗ J 1 θ) (h : Φ.HasHamiltonian σ F) {K L : Set M} (hK : IsCompact K)
    (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) (hL : IsCompact L)
    (hFL : ∀ x ∉ L, ∀ t, F (x, t) = 0) :
    SmoothForm.mpullback Φ.final Φ.final.contMDiff θ - θ ∈
      exactCompactlySupportedForms J M 1 := by
  obtain ⟨g, hg0, hg⟩ := h.exists_mpullback_final_eq_add_mextDerivₗ hθ
  rw [exactCompactlySupportedForms_succ, hg, add_sub_cancel_left]
  refine Submodule.mem_map_of_mem ((mem_compactlySupportedForms J).mpr
    (HasCompactSupport.intro (hK.union hL) fun x hx ↦ ?_))
  rw [mem_union, not_or] at hx
  exact hg0 x (fun t ↦ hΦK t hx.1) (hFL x hx.2)

end Diffeotopy

namespace SmoothForm

/-- **Hamiltonian diffeomorphisms of exact symplectic manifolds are exact.** If `σ = -dθ`, every
element `φ` of the Hamiltonian group `Ham(M, σ)` pulls `θ` back to `θ` plus an exact form. -/
theorem mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup (hθ : σ = -mextDerivₗ J 1 θ)
    {φ : M ≃ₘ⟮J, J⟯ M} (hφ : φ ∈ hamiltonianGroup σ) :
    SmoothForm.mpullback φ φ.contMDiff θ - θ ∈ exactForms J M 1 := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_hamiltonianGroup.1 hφ
  obtain ⟨F, hF⟩ := hΦ.exists_hasHamiltonian
  exact hF.mpullback_final_sub_mem_exactForms hθ

/-- **Compactly supported Hamiltonian diffeomorphisms of exact symplectic manifolds are exact with
compact support.** If `σ = -dθ`, every element `φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)` pulls `θ` back to `θ` plus the differential of a compactly supported function. -/
theorem mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup [R1Space M]
    (hθ : σ = -mextDerivₗ J 1 θ) {φ : M ≃ₘ⟮J, J⟯ M} (hφ : φ ∈ compactHamiltonianGroup σ) :
    SmoothForm.mpullback φ φ.contMDiff θ - θ ∈ exactCompactlySupportedForms J M 1 := by
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, -, ⟨F, L, hF, hL, hFL⟩, rfl⟩ := mem_compactHamiltonianGroup.1 hφ
  exact hF.mpullback_final_sub_mem_exactCompactlySupportedForms hθ hK hΦK hL hFL

end SmoothForm

end TauCeti
