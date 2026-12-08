/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Chart
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Geometry.Symplectic.Hamiltonian.TranslationPerturbation
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation

/-!
# Hamiltonian perturbations in a chart making periodic points nondegenerate

Let `σ` be a symplectic form on a boundaryless Hausdorff manifold `M`, and `κ` a partial
diffeomorphism from `M` to a finite-dimensional vector space `V` pulling a constant symplectic
form `ω₀` back to `σ` on its source, such as a Darboux chart of a symplectic surface. Let `φ` be a
self-map of `M`, `k > 0` a period, and `W` an open subset of the source of `κ` such that

* `φ^[k]` is differentiable at every point of `W` and maps `W` into the source of `κ`, and
* orbits starting in `W` leave `W` until time `k`: `φ^[j] y ∉ W` for `y ∈ W` and `0 < j < k`,

as happens on a small ball around a point of least period `k`. This file shows that, for every
compact `K ⊆ W` and every `ε > 0`, some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`), supported in a compact subset of
`W`, makes every point `x ∈ K` with `(φ ∘ Φ)^[k] x = x` a nondegenerate fixed point of
`(φ ∘ Φ)^[k]`, and is read through `κ` as a map `ψ` of `V` within `ε` of the identity in value and
derivative
(`IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp`, in the
namespace `TauCeti.SmoothTwoForm`). This is the step on one chart of Robinson's Baire argument
for the genericity of nondegenerate periodic points of symplectic maps; on a vector space it is
`TauCeti.SymplecticForm.exists_hamiltonianFlow_isNondegenerateFixedPt_iterate`.

**The proof.** Read through `κ`, the return map `φ^[k]` near `W` is the map
`F = κ ∘ φ^[k] ∘ κ⁻¹` of `κ '' W`, a single map without intermediate returns. A localized
Hamiltonian translation `ψ` of `V`, supported in `κ '' W`, makes the fixed points of `F ∘ ψ` in
`κ '' K` nondegenerate
(`TauCeti.SymplecticForm.exists_hamiltonianFlow_isNondegenerateFixedPt_iterate`), and is
realized on `M` by an element `Φ` of `Ham_c(M, σ)` equal to `κ⁻¹ ∘ ψ ∘ κ` on the source of `κ`
(`IsSymplectic.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow`).
Since `Φ` is the identity outside `W` and maps `W` to itself, and orbits from `W` leave `W`
before time `k`, on `W` the return map is `(φ ∘ Φ)^[k] = φ^[k] ∘ Φ = κ⁻¹ ∘ (F ∘ ψ) ∘ κ`
(`Function.iterate_comp_apply_eq_iterate_apply`), and nondegeneracy passes through the chart
(`PartialDiffeomorph.isNondegenerateFixedPt_of_eventuallyEq_symm_comp`).

## Main results

* `IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp`: a
  compactly supported Hamiltonian diffeomorphism, `C¹`-close to the identity in the chart, makes
  the points of period `k` in a compact subset of the chart nondegenerate.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603, for the genericity of nondegenerate periodic points of conservative maps by local
  perturbations.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Darboux charts) and Section 10.2 (the Hamiltonian group).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {κ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ V] in
/-- **The return map of a perturbation read in the chart.** Let `Φ` be a bijection of `M` that is
the identity outside a set `S ⊆ W` and is read through `κ` as `ψ` on the source of `κ`, and let
the orbits of `φ` starting in `W` leave `W` until time `k`, with `φ^[k]` mapping `W` into the
source of `κ`. Then on `W` the `k`-th iterate of `φ ∘ Φ` is `κ⁻¹ ∘ F ∘ ψ ∘ κ`, for the return map
`F = κ ∘ φ^[k] ∘ κ⁻¹` read in the chart, and `F ∘ ψ ∘ κ` takes values in the target of `κ`. -/
private theorem iterate_comp_apply_eq_symm_apply {φ : M → M} {k : ℕ} (hk : 0 < k) {W S : Set M}
    (hWκ : W ⊆ κ.source) (hφκ : ∀ y ∈ W, φ^[k] y ∈ κ.source)
    (hret : ∀ y ∈ W, ∀ j, 0 < j → j < k → φ^[j] y ∉ W) {Φ : M → M} (hΦi : Injective Φ)
    (hSW : S ⊆ W) (hΦS : ∀ x ∉ S, Φ x = x) {ψ : V → V}
    (hΦκ : ∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) {y : M} (hy : y ∈ W) :
    κ (φ^[k] (κ.symm (ψ (κ y)))) ∈ κ.target ∧
      (φ ∘ Φ)^[k] y = κ.symm (κ (φ^[k] (κ.symm (ψ (κ y))))) := by
  -- `Φ` maps `W` into itself, since it fixes the complement of `W` and is injective.
  have hΦW : MapsTo Φ W W := by
    simpa only [compl_compl] using ((surjOn_id Wᶜ).congr fun z hz ↦
      (hΦS z fun h ↦ hz (hSW h)).symm).mapsTo_compl hΦi
  rw [iterate_comp_apply_eq_iterate_apply hk fun j hj hjk ↦
    hΦS _ fun h ↦ hret _ (hΦW hy) j hj hjk (hSW h), ← hΦκ y (hWκ hy)]
  exact ⟨κ.map_source (hφκ _ (hΦW hy)), (κ.left_inv (hφκ _ (hΦW hy))).symm⟩

/-- **Hamiltonian perturbations in a chart make the points of period `k` nondegenerate.** Let `σ`
be a symplectic form on a boundaryless Hausdorff manifold `M` and `κ` a partial diffeomorphism
to a finite-dimensional vector space `V` pulling a constant symplectic form `ω₀` back to `σ` on
its source, such as a Darboux chart. Let `K` be a compact subset of an open set `W` inside the
source of `κ`, `k > 0`, and `φ : M → M` a map such that `φ^[k]` is differentiable at the points
of `W` and maps them into the source of `κ`, and whose orbits starting in `W` leave `W` until time
`k`. Then for every `ε > 0` some `Φ ∈ Ham_c(M, σ)`, the identity outside a compact subset of `W`,
is read through `κ` as a map `ψ` of `V` moving no point by more than `ε` and with derivative
within `ε` of the identity, and makes every point `x ∈ K` with `(φ ∘ Φ)^[k] x = x` a nondegenerate
fixed point of `(φ ∘ Φ)^[k]`. -/
theorem IsSymplectic.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp
    (hσ : σ.IsSymplectic)
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    {φ : M → M} {k : ℕ} (hk : 0 < k) {K W : Set M} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) (hWκ : W ⊆ κ.source) (hφ : ∀ y ∈ W, MDifferentiableAt I I φ^[k] y)
    (hφκ : ∀ y ∈ W, φ^[k] y ∈ κ.source) (hret : ∀ y ∈ W, ∀ j, 0 < j → j < k → φ^[j] y ∉ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, ∃ ψ : V → V,
      (∃ L, IsCompact L ∧ L ⊆ W ∧ ∀ x ∉ L, Φ x = x) ∧ (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) ∧
      (∀ z, ‖ψ z - z‖ ≤ ε) ∧ (∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ V‖ ≤ ε) ∧
      ∀ x ∈ K, (φ ∘ Φ)^[k] x = x → IsNondegenerateFixedPt I (φ ∘ Φ)^[k] x := by
  -- Read through `κ`, the return map near `W` is `F = κ ∘ φ^[k] ∘ κ⁻¹`, differentiable on `κ '' W`.
  set F : V → V := fun z ↦ κ (φ^[k] (κ.symm z))
  have hW't : κ '' W ⊆ κ.target := image_subset_iff.2 fun y hy ↦ κ.map_source (hWκ hy)
  have hFd (z : V) (hz : z ∈ κ '' W) : DifferentiableAt ℝ F z := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hyκ : κ.symm (κ y) = y := κ.left_inv (hWκ hy)
    have hφy : MDifferentiableAt I I φ^[k] (κ.symm (κ y)) := by
      rw [hyκ]
      exact hφ y hy
    have hκ : MDifferentiableAt I 𝓘(ℝ, V) κ (φ^[k] (κ.symm (κ y))) := by
      rw [hyκ]
      exact κ.mdifferentiableAt (by simp) (hφκ y hy)
    exact mdifferentiableAt_iff_differentiableAt.1 (hκ.comp (κ y) (hφy.comp (κ y)
      (κ.symm.mdifferentiableAt (by simp) (κ.map_source (hWκ hy)))))
  -- A Hamiltonian translation `ψ` of `V`, supported in `κ '' W`, makes the fixed points of
  -- `F ∘ ψ` in `κ '' K` nondegenerate; through `κ` it is an element `Φ` of `Ham_c(M, σ)`.
  obtain ⟨G, hG, hGc, hGW, ⟨L, hX⟩, hGprop⟩ :=
    ω₀.exists_hamiltonianFlow_isNondegenerateFixedPt_iterate (φ := F) one_pos
      (hK.image_of_continuousOn (κ.contMDiffOn.continuousOn.mono (hKW.trans hWκ)))
      (κ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW hWκ) (image_mono hKW)
      (fun z hz j hj ↦ by rw [Nat.lt_one_iff.1 hj]; exact hFd z hz)
      (fun _ _ j hj hj1 ↦ absurd hj1 (by omega)) hε
  obtain ⟨-, -, hψε, hψd, hnd⟩ := hGprop hX
  obtain ⟨Φ, hΦ, hΦS, hΦκ⟩ :=
    hσ.exists_mem_compactHamiltonianGroup_eq_symm_hamiltonianFlow hκσ hG hGc (hGW.trans hW't) hX 1
  set ψ : V → V := ω₀.hamiltonianFlow G hX 1
  have hSW : κ.symm '' tsupport G ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hGW hz
    convert hy using 1
    exact κ.left_inv (hWκ hy)
  refine ⟨Φ, hΦ, ψ, ⟨_, hGc.image_of_continuousOn
    (κ.symm.contMDiffOn.continuousOn.mono (hGW.trans hW't)), hSW, hΦS⟩, hΦκ, hψε, hψd,
    fun x hxK hfix ↦ ?_⟩
  -- On `W` the return map of `φ ∘ Φ` is `κ⁻¹ ∘ (F ∘ ψ) ∘ κ`, and `κ x` is a fixed point of `F ∘ ψ`.
  have hret' (y : M) (hy : y ∈ W) :=
    iterate_comp_apply_eq_symm_apply hk hWκ hφκ hret Φ.injective hSW hΦS hΦκ hy
  have heq : (φ ∘ Φ)^[k] =ᶠ[𝓝 x] κ.symm ∘ (F ∘ ψ) ∘ κ :=
    eventually_of_mem (hW.mem_nhds (hKW hxK)) fun y hy ↦ (hret' y hy).2
  obtain ⟨hmem, hx⟩ := hret' x (hKW hxK)
  have hFx : F (ψ (κ x)) = κ x :=
    calc F (ψ (κ x)) = κ (κ.symm (F (ψ (κ x)))) := (κ.right_inv hmem).symm
      _ = κ x := by
        rw [show F (ψ (κ x)) = κ (φ^[k] (κ.symm (ψ (κ x)))) from rfl, ← hx]
        exact congrArg κ hfix
  have hG' := hnd (κ x) (mem_image_of_mem κ hxK) (by rw [iterate_one]; exact hFx)
  rw [iterate_one] at hG'
  exact κ.isNondegenerateFixedPt_of_eventuallyEq_symm_comp (by simp) (hWκ (hKW hxK)) heq hG'

end SmoothTwoForm

end TauCeti
