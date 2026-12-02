/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer

/-!
# Locally free points of a symplectic toric manifold are free

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. This file proves that wherever the
action is locally free, it is free: if the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}` is trivial,
then so is the stabilizer `G_x`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_isotropy_eq_bot`). This is the case
`𝔤_x = 0` of `G_x = exp(𝔤_x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`).

By the moment-map differential identity, `𝔤_x = 0` exactly when `dμ_x` is surjective, so the action
is free exactly over the regular points of `μ`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_iff_differential_surjective`), and it is free
on a dense open set
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isOpen_dense_forall_stabilizer_eq_bot`).

Without `dim M ≤ 2 dim G` this fails. The circle acting on `ℂP²` by
`t • [z₀ : z₁ : z₂] = [z₀ : t z₁ : t² z₂]` is Hamiltonian and locally free at `[1 : 0 : 1]`, which
is not fixed, but `-1` fixes that point.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `stabilizer_eq_bot_of_isotropy_eq_bot`, `stabilizer_eq_bot_iff_isotropy_eq_bot`: on a symplectic
  toric manifold the action is free exactly where it is locally free.
* `stabilizer_eq_bot_iff_differential_surjective`: the action is free exactly at the points where
  `dμ_x` is surjective.
* `exists_isOpen_dense_forall_stabilizer_eq_bot`: the action is free on a dense open set.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

section Toric

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  [FaithfulSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Locally free points of a symplectic toric manifold are free.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the isotropy algebra
`𝔤_x` is trivial, then the stabilizer of `x` is trivial. -/
theorem stabilizer_eq_bot_of_isotropy_eq_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    MulAction.stabilizer G x = ⊥ := by
  -- By `G_x = exp(𝔤_x)`, every element of the stabilizer is `exp 0 = 1`.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  obtain ⟨ξ, hξ, rfl⟩ := h.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ hG hdim hg
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [hx, LieSubalgebra.mem_bot] at hξ
  rw [hξ, mulInvariantExp_zero]

/-- **A symplectic toric manifold is free exactly where it is locally free.** For a symplectic
toric manifold, the stabilizer of `x` is trivial exactly when the isotropy algebra `𝔤_x` is. -/
theorem stabilizer_eq_bot_iff_isotropy_eq_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} :
    MulAction.stabilizer G x = ⊥ ↔ (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  ⟨Lie.isotropy_eq_bot_of_stabilizer_eq_bot (I := I) (I' := I'),
    h.stabilizer_eq_bot_of_isotropy_eq_bot hσ hG hdim⟩

/-- **A symplectic toric manifold is free exactly over the regular points of its moment map.** For
a symplectic toric manifold, the stabilizer of `x` is trivial exactly when the differential
`dμ_x : T_x M → 𝔤*` of the moment map is surjective. -/
theorem stabilizer_eq_bot_iff_differential_surjective
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} :
    MulAction.stabilizer G x = ⊥ ↔ Function.Surjective (h.differential x) := by
  rw [h.differential_surjective_iff (hσ.isNondegenerate.nondegenerate_bilinFormAt x)]
  exact h.stabilizer_eq_bot_iff_isotropy_eq_bot hσ hG hdim

/-- **A symplectic toric manifold is free on a dense open set.** For a symplectic toric manifold,
there is a dense open set of points `x` whose stabilizer is trivial. -/
theorem exists_isOpen_dense_forall_stabilizer_eq_bot
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, MulAction.stabilizer G x = ⊥ := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  obtain ⟨U, hU, hUd, hUx⟩ :=
    Lie.exists_isOpen_dense_forall_isotropy_eq_bot (I := I) (I' := I') (G := G) (M := M)
  exact ⟨U, hU, hUd, fun x hx ↦ h.stabilizer_eq_bot_of_isotropy_eq_bot hσ hG hdim (hUx x hx)⟩

end Toric

end IsMomentMap

end SmoothTwoForm

end TauCeti
