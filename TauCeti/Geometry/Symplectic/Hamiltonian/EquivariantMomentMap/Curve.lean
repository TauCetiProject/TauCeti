/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Subrepresentation
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LocalImage

/-!
# Curves realizing an affine line of moment values

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)`, preserving `σ`,
with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M`. The differential of `μ` at `p`
has as image the covectors vanishing on the isotropy algebra `𝔤_p`, but the image of `μ` need not
contain a segment in such a direction: a coadjoint orbit of `SU(2)`, with its inclusion as moment
map, is a sphere. This file shows that `μ` does realize the directions `η` which vanish on `𝔤_p`
and, in addition, on a `G_p`-invariant complement `𝔮` of the coadjoint stabilizer `𝔤_{μ(p)}`: there
is a curve `s`, continuous at `0`, with `s 0 = p` and `μ (s t) = μ p + t η` for `t` near `0`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_apply_eq_add_smul`).

**Proof.** The Marle–Guillemin–Sternberg normal form gives a slice `s` through `p`, parametrised
by covectors `l` and vectors `v` of the symplectic slice, at which `μ (s (l, v)) = μ p + l` whenever
`l` vanishes on `𝔮` and restricts on `𝔤_p` to the value at `v` of the quadratic moment map
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_slice`). The curve is
`t ↦ s (t η, 0)`.

For a commutative group `𝔤_{μ(p)} = 𝔤` and `𝔮 = 0`, so the condition is only that `η` vanishes on
`𝔤_p`. The curves are used in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Polytope`
to show that the moment polytope has finitely many extreme points.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_apply_eq_add_smul`: a curve
  through `p` along which the moment map is `t ↦ μ p + t η`.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

open MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open IsNondegenerate (SymplecticSliceModule)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- **The moment map realizes an affine line of values.** Let a Lie group `G` act smoothly and
properly on a symplectic manifold `(M, σ)`, preserving `σ`, with coadjoint-equivariant moment map
`μ`. Let `𝔮` be a `G_p`-invariant complement of the coadjoint stabilizer of `μ p`, and let the
covector `η` vanish on the isotropy algebra `𝔤_p` and on `𝔮`. Then there is a curve `s` in `M`,
continuous at `0`, with `s 0 = p` and `μ (s t) = μ p + t η` for `t` near `0`. -/
theorem exists_continuousAt_apply_eq_add_smul
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
    {η : Dual ℝ (GroupLieAlgebra I G)}
    (hη : ∀ ξ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p, η ξ = 0)
    (hη𝔮 : ∀ ξ ∈ 𝔮.toSubmodule, η ξ = 0) :
    ∃ s : ℝ → M, ContinuousAt s 0 ∧ s 0 = p ∧ ∀ᶠ t in 𝓝 (0 : ℝ), μ (s t) = μ p + t • η := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨s, hs, hs0, hμs, -⟩ := h.exists_continuousAt_slice hσ hσG h𝔮
  -- The curve `t ↦ s (t η, 0)`.
  let c (t : ℝ) : StrongDual ℝ E × SymplecticSliceModule I G hσ.isNondegenerate p :=
    (t • (LinearMap.toContinuousLinearMap η : StrongDual ℝ E), 0)
  have hc : Continuous c := (continuous_id.smul continuous_const).prodMk continuous_const
  have hc0 : c 0 = 0 := by simp [c]
  refine ⟨s ∘ c, ContinuousAt.comp (hc0.symm ▸ hs) hc.continuousAt, (congrArg s hc0).trans hs0,
    ?_⟩
  filter_upwards [(hc.tendsto' 0 0 hc0).eventually hμs] with t ⟨_, _, ht⟩
  -- `(c t).1 ξ` is `t * η ξ` by unfolding the pointwise scalar multiplication of `c t`: `rw` cannot
  -- do it, as `η` is made continuous on the model space `E` of `𝔤`.
  have hct (ξ : GroupLieAlgebra I G) : (c t).1 ξ = t * η ξ :=
    congrArg (t * ·) (Lie.toContinuousLinearMap_dual_apply η ξ)
  -- `t η` vanishes on `𝔮` and on `𝔤_p`, where the quadratic moment map at `0` vanishes too.
  refine LinearMap.ext fun ξ ↦ (ht (fun ξ hξ ↦ ?_) (fun ξ ↦ ?_) ξ).trans ?_
  · rw [hct, hη𝔮 ξ hξ, mul_zero]
  · rw [hct, hη ξ ξ.property, mul_zero]
    simp [c, IsNondegenerate.symplecticSliceMomentMap_apply]
  · rw [hct, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
