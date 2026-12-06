/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Pulling back group-level moment maps along equivariant maps

Let a Lie group `G` act on `(M, σ)` with a group-level moment map `μ : M → 𝔤*`. If `f : N → M` is
a smooth `G`-equivariant map, then `μ ∘ f` is a group-level moment map for the pulled-back form
`f^* σ` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`): an equivariant map sends
fundamental vector fields to fundamental vector fields
(`TauCeti.mfderiv_fundamentalVectorField_of_map_smul`), so the infinitesimal moment map condition
pulls back (`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`), and the defect of `μ ∘ f` is the
defect of `μ` along `f` (`TauCeti.momentDefect_comp`). In particular an equivariant
symplectomorphism `f`, for which `f^* σ = τ`, carries group-level moment maps of `(M, σ)` to those
of `(N, τ)`.

For an equivariant partial diffeomorphism `Φ` from `(N, τ)` to `(M, σ)` pulling `σ` back to `τ` on
its source, the components of `μ ∘ Φ` and of a moment map `μ'` of `τ` have the same differential
on the source, so they differ there by a locally constant map: the points of the source at which
`μ ∘ Φ` and `μ'` agree form an open set
(`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_setOf_mem_source_and_apply_eq`).

## Main results

* `TauCeti.momentDefect_comp`: the defect of `μ ∘ f` at `(g, y)` is the defect of `μ` at
  `(g, f y)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`: pullback of a group-level moment map
  along a smooth equivariant map.
* `TauCeti.SmoothTwoForm.IsMomentMap.isOpen_setOf_mem_source_and_apply_eq`: along an equivariant
  symplectic partial diffeomorphism, two moment maps agree on an open subset of the source.

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26.
* Jerrold Marsden and Tudor Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  Chapters 11 and 12 (momentum maps and their equivariance).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

section Defect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G] {M : Type*} [MulAction G M] {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- **The defect along an equivariant map.** If `f : N → M` is `G`-equivariant, the defect of
`μ ∘ f` at `(g, y)` is the defect of `μ` at `(g, f y)`. -/
theorem momentDefect_comp {N : Type*} [MulAction G N] {f : N → M}
    (hf : ∀ (g : G) (y : N), f (g • y) = g • f y) (g : G) (y : N) :
    momentDefect (μ ∘ f) g y = momentDefect μ g (f y) := by
  simp only [momentDefect_def, Function.comp_apply, hf]

end Defect

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

-- The tangent adjoint maps only need `C¹` Lie groups; `lieGroupOne` lowers the smoothness.
attribute [local instance] lieGroupOne

namespace IsEquivariantMomentMap

/-- **Pullback of a group-level moment map along an equivariant map.** If `f : N → M` is a smooth
`G`-equivariant map and `μ` is a group-level moment map for `σ`, then `μ ∘ f` is a group-level
moment map for the pullback `f^* σ`. In particular, an equivariant symplectomorphism carries
group-level moment maps to group-level moment maps. -/
theorem mpullback {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
    (h : σ.IsEquivariantMomentMap μ) {f : N → M} (hf : ContMDiff IN I' ∞ f)
    (hfg : ∀ (g : G) (y : N), f (g • y) = g • f y) :
    IsEquivariantMomentMap (SmoothForm.mpullback f hf σ) (μ ∘ f) where
  toIsMomentMap := h.toIsMomentMap.mpullback hf fun ξ y ↦ by
    simpa only [InfinitesimalAction.fundamental_apply] using
      mfderiv_fundamentalVectorField_of_map_smul (hf.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) (hfg · y) ξ
  apply_smul g y := by rw [Function.comp_apply, Function.comp_apply, hfg, h.apply_smul]

end IsEquivariantMomentMap

namespace IsMomentMap

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {τ : SmoothTwoForm IN N} {μ' : N → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- Along a partial diffeomorphism `Φ` which is equivariant at `y` and pulls `σ` back to `τ` at
`y`, the components of `μ ∘ Φ` and `μ'` have the same differential at `y`. -/
private theorem mfderiv_sub_comp_partialDiffeomorph_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : τ.IsMomentMap (InfinitesimalAction.fundamental I G IN N) μ')
    (Φ : PartialDiffeomorph IN I' N M ∞) {y : N} (hy : y ∈ Φ.source)
    (hΦG : ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ v w : TangentSpace IN y,
      σ.eval₂ (Φ y) (mfderiv IN I' Φ y v) (mfderiv IN I' Φ y w) = τ.eval₂ y v w)
    (ξ : GroupLieAlgebra I G) :
    mfderiv IN 𝓘(ℝ) (fun z ↦ μ (Φ z) ξ - μ' z ξ) y = 0 := by
  have hΦ : MDifferentiableAt IN I' Φ y := Φ.mdifferentiableAt (by simp) hy
  have hcomp : MDifferentiableAt IN 𝓘(ℝ) (fun z ↦ μ (Φ z) ξ) y :=
    (h.mdifferentiableAt ξ (Φ y)).comp y hΦ
  rw [← mvfderiv_eq_zero_iff, mvfderiv_fun_sub hcomp (h'.mdifferentiableAt ξ y), sub_eq_zero]
  ext v
  -- `dΦ` carries `ξ_N(y)` to `ξ_M(Φ y)`, and `Φ` pulls `σ` back to `τ` at `y`.
  have hξ := mfderiv_fundamentalVectorField_of_map_smul hΦ
    ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) hΦG ξ
  rw [show (fun z ↦ μ (Φ z) ξ) = (fun x ↦ μ x ξ) ∘ Φ from rfl,
    mvfderiv_comp_apply y (h.mdifferentiableAt ξ (Φ y)) hΦ, ← h.eval₂_apply, ← h'.eval₂_apply,
    InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply, ← hξ, hΦσ]

/-- **Moment maps along an equivariant symplectic partial diffeomorphism.** Let `Φ` be a partial
diffeomorphism from `N` to `M` which is `G`-equivariant at the points of its source and pulls `σ`
back to `τ` there, and let `μ` and `μ'` be moment maps of the actions of `G` on `(M, σ)` and on
`(N, τ)`. Then the points of the source of `Φ` at which `μ ∘ Φ` and `μ'` agree form an open set:
the components of `μ ∘ Φ - μ'` have zero differential on the source. -/
theorem isOpen_setOf_mem_source_and_apply_eq [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : τ.IsMomentMap (InfinitesimalAction.fundamental I G IN N) μ')
    (Φ : PartialDiffeomorph IN I' N M ∞)
    (hΦG : ∀ y ∈ Φ.source, ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ y ∈ Φ.source, ∀ v w : TangentSpace IN y,
      σ.eval₂ (Φ y) (mfderiv IN I' Φ y v) (mfderiv IN I' Φ y w) = τ.eval₂ y v w) :
    IsOpen {y | y ∈ Φ.source ∧ μ (Φ y) = μ' y} := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨hy, hyμ⟩ ↦ ?_
  -- Each component of `μ ∘ Φ - μ'` is locally constant on the source.
  have hloc (ξ : GroupLieAlgebra I G) :
      (fun z ↦ μ (Φ z) ξ - μ' z ξ) =ᶠ[nhds y] fun _ ↦ μ (Φ y) ξ - μ' y ξ := by
    refine MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero (fun z hz ↦ ?_) Φ.open_source
      (fun z hz ↦ mfderiv_sub_comp_partialDiffeomorph_eq_zero h h' Φ hz (hΦG z hz) (hΦσ z hz) ξ)
      hy
    exact (((h.mdifferentiableAt ξ (Φ z)).comp z (Φ.mdifferentiableAt (by simp) hz)).sub
      (h'.mdifferentiableAt ξ z)).mdifferentiableWithinAt
  -- Finitely many components, along a basis of the Lie algebra, determine `μ ∘ Φ - μ'`.
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  filter_upwards [Filter.eventually_all.2 fun i ↦ hloc (b i), Φ.open_source.mem_nhds hy]
    with z hz hzs
  refine ⟨hzs, b.ext fun i ↦ ?_⟩
  have hi : μ (Φ z) (b i) - μ' z (b i) = 0 := by rw [hz i, hyμ, sub_self]
  exact sub_eq_zero.1 hi

end IsMomentMap

end SmoothTwoForm

end TauCeti
