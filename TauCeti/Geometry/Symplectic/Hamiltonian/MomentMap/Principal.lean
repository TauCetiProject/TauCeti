/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.Module
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal
import TauCeti.Geometry.Symplectic.Invariants
import TauCeti.Geometry.Symplectic.Manifold.Invariants

/-!
# The symplectic slice at a principal point

Let a finite-dimensional Lie group `G` act smoothly and properly on a finite-dimensional manifold
`M` without boundary with a nondegenerate two-form `σ`, and let `p` be a principal point
(`TauCeti.MulAction.principalPoints`), near which the orbit type is constant, with stabilizer
`H = G_p`. The stabilizer of a principal
point acts trivially on the normal space `T_p M ⧸ W` of the orbit, `W = 𝔤 · p`
(`ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints`). This file draws
the consequences for the Marle–Guillemin–Sternberg local model `G ×_H (𝔪* × V)` at `p`, when `H`
preserves `σ`, and for an equivariant momentum map, where it derives part (1) of Lemma 3.8 of
Lerman, Meinrenken, Tolman and Woodward, a step towards Kirwan's convexity theorem on the closed
Weyl chamber.

* **The symplectic complement of the orbit.** `H` fixes every vector of `W^σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.tangentRepresentation_eq_self_of_mem_principalPoints`),
  because `σ_p` pairs `W^σ` with `T_p M ⧸ W`, on which `H` acts trivially
  (`TauCeti.SymplecticForm.apply_eq_self_of_mem_orthogonal`).
* **The symplectic slice.** Hence `H` acts trivially on the symplectic slice `V = W^σ ⧸ (W ∩ W^σ)`
  (`smul_symplecticSliceModule_eq_self_of_mem_principalPoints`). The fibre momentum map
  `ν + a ∘ P + μ_V(v) ∘ R` of the local model is then `ν + a ∘ P`, since the quadratic momentum
  map `μ_V` of the trivial action vanishes
  (`localModelMap_symplecticSlice_eq_add_comp_of_mem_principalPoints`). When `σ` is moreover
  closed and `G`-invariant, with an equivariant momentum map `μ` and `ν = μ(p)`, the
  Marle–Guillemin–Sternberg local normal form
  (`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
  `TauCeti.CotangentBundle`) identifies an invariant neighbourhood of the orbit of `p` with an open
  subset of the model and carries `μ` to `[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`. Near the
  orbit of `p` the momentum map then takes the values `Ad*_g (ν + a ∘ P)`. This file proves only
  the identity of fibre maps, not this consequence.
* **The quotient `𝔤_ν / 𝔤_p`.** For an equivariant momentum map `μ` with `ν = μ(p)`, the vector
  `Y_M(p)` lies in `W^σ` for `Y ∈ 𝔤_ν`. Differentiating `μ (k⁻¹ • x) = Ad*_{k⁻¹} (μ x)` at `p` gives
  `σ_p ((Ad_k Y)_M(p) - Y_M(p), u) = σ_p (Y_M(p), dk⁻¹_p u - u)`, which vanishes because
  `dk⁻¹_p u - u ∈ W`. So `H` acts trivially on `𝔤_ν / 𝔤_p`: `Ad_k Y - Y ∈ 𝔤_p` for `k ∈ H` and
  `Y ∈ 𝔤_ν` (`adjointRepresentation_sub_mem_isotropy_of_mem_principalPoints`). This needs no
  invariance of `σ`.
* **The isotropy algebra is an ideal.** `𝔤_p` is an ideal of `𝔤_ν`: `⁅Y, ξ⁆ ∈ 𝔤_p` for `Y ∈ 𝔤_ν`
  and `ξ ∈ 𝔤_p` (`lie_mem_isotropy_of_mem_principalPoints`). This is part (1) of Lemma 3.8 of
  Lerman, Meinrenken, Tolman and Woodward. For `ξ ∈ 𝔤_p` the one-parameter subgroup `exp (t ξ)`
  lies in `H`, and differentiating `Ad_{exp (t ξ)} Y - Y ∈ 𝔤_p` at `t = 0` gives `⁅ξ, Y⁆ ∈ 𝔤_p`.

None of the results of this file needs `σ` to be closed.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `tangentRepresentation_eq_self_of_mem_principalPoints`: the stabilizer of a principal point fixes
  the symplectic complement of its orbit.
* `smul_symplecticSliceModule_eq_self_of_mem_principalPoints`: it acts trivially on the
  symplectic slice.
* `localModelMap_symplecticSlice_eq_add_comp_of_mem_principalPoints`: the fibre momentum map of
  the local model at a principal point is `ν + a ∘ P`.

In the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:

* `adjointRepresentation_sub_mem_isotropy_of_mem_principalPoints`: the stabilizer of a principal
  point acts trivially on `𝔤_{μ(p)} / 𝔤_p`.
* `lie_mem_isotropy_of_mem_principalPoints`: the isotropy algebra of a principal point is an ideal
  of `𝔤_{μ(p)}`.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Lemma 3.8 (arXiv:dg-ga/9603015).
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

noncomputable section

open Function Set Filter Topology MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] [I.Boundaryless] [ProperSMul G M] [IM.Boundaryless]
  {σ : SmoothTwoForm IM M} {p : M}

/-! ### The symplectic complement of the orbit and the symplectic slice -/

namespace SmoothTwoForm.IsNondegenerate

section Orthogonal

variable (hσ : σ.IsNondegenerate)
  (hσG : ∀ g ∈ stabilizer G p, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)

include hσG in
/-- **The stabilizer of a principal point fixes the symplectic complement of its orbit.** Let a
finite-dimensional Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`
without boundary, and let the stabilizer of a principal point `p` preserve a nondegenerate two-form
`σ`. Then `dk_p u = u` for `k ∈ G_p` and every vector `u` of the `σ_p`-orthogonal `W^σ` of the
orbit tangent space `W = 𝔤 · p`: `σ_p` pairs `W^σ` with `T_p M ⧸ W`, on which `G_p` acts
trivially. -/
theorem tangentRepresentation_eq_self_of_mem_principalPoints
    (hp : p ∈ MulAction.principalPoints G M)
    (hd : ∀ g ∈ stabilizer G p, MDifferentiableAt IM IM (fun y : M ↦ g • y) p)
    (k : stabilizer G p) {u : TangentSpace IM p}
    (hu : u ∈ (hσ.symplecticFormAt p).orthogonal
      ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)) :
    tangentRepresentation hd k u = u := by
  have : ContMDiffConstSMul IM ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  exact SymplecticForm.apply_eq_self_of_mem_orthogonal
    (ρ := (tangentRepresentation hd).toRepresentation)
    (hσ.symplecticFormAt_tangentRepresentation hσG hd)
    (ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints I IM hp hd) k hu

end Orthogonal

section Slice

variable (hσ : σ.IsNondegenerate)
  [Fact (∀ g ∈ stabilizer G p, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)]

/-- **The stabilizer of a principal point acts trivially on its symplectic slice.** Let a
finite-dimensional Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`
without boundary, and let the stabilizer of a principal point `p` preserve a nondegenerate two-form
`σ`. Then `G_p` fixes every vector of the symplectic slice `V = W^σ ⧸ (W ∩ W^σ)` at `p`, where
`W = 𝔤 · p`. -/
theorem smul_symplecticSliceModule_eq_self_of_mem_principalPoints
    (hp : p ∈ MulAction.principalPoints G M) (k : stabilizer G p)
    (v : SymplecticSliceModule I G hσ p) :
    k • v = v := by
  obtain ⟨u, rfl⟩ := (SymplecticSliceModule.linearEquiv hσ).symm.surjective v
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [SymplecticSliceModule.smul_mk]
  exact congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext
    (hσ.tangentRepresentation_eq_self_of_mem_principalPoints Fact.out hp _ k u.property)))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G p) G]

/-- **The momentum map of the local model at a principal point.** Let the stabilizer of a principal
point `p` of a proper action preserve a nondegenerate two-form `σ`, as in
`smul_symplecticSliceModule_eq_self_of_mem_principalPoints`. For any `ν`, `P` and `R`, the fibre
momentum map `ν + a ∘ P + μ_V(v) ∘ R` of the local model `G ×_{G_p} (𝔪* × V)` at `p` is
`ν + a ∘ P`: the stabilizer acts trivially on the symplectic slice `V`, so its quadratic momentum
map `μ_V` vanishes. -/
theorem localModelMap_symplecticSlice_eq_add_comp_of_mem_principalPoints
    (hp : p ∈ MulAction.principalPoints G M) {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
    (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] 𝔪) (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p))
    (a : StrongDual ℝ 𝔪) (v : SymplecticSliceModule I G hσ p) :
    CotangentBundle.localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ)
      ν P R (a, v) = ν + a.comp P :=
  CotangentBundle.localModelMap_eq_add_comp_of_mem_fixedPoints _ ν P R a
    fun k ↦ hσ.smul_symplecticSliceModule_eq_self_of_mem_principalPoints hp k v

end Slice

end SmoothTwoForm.IsNondegenerate

/-! ### The isotropy algebra of a principal point -/

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {μ : M → Dual ℝ (GroupLieAlgebra I G)} (hμ : σ.IsEquivariantMomentMap μ)
  (hσ : σ.IsNondegenerate)

include hμ hσ in
/-- **The stabilizer of a principal point acts trivially on `𝔤_{μ(p)} / 𝔤_p`.** Let a
finite-dimensional Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`
without boundary with a nondegenerate two-form `σ` and an equivariant momentum map `μ`. Then for
`k` in the stabilizer of a principal point `p` and `Y` in the coadjoint isotropy algebra
`𝔤_{μ(p)}`, `Ad_k Y - Y` lies in the isotropy algebra `𝔤_p`. -/
theorem adjointRepresentation_sub_mem_isotropy_of_mem_principalPoints
    (hp : p ∈ MulAction.principalPoints G M) {k : G} (hk : k ∈ stabilizer G p)
    {Y : GroupLieAlgebra I G} (hY : Y ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)) :
    Lie.adjointRepresentation ℝ I G k Y - Y ∈
      (InfinitesimalAction.fundamental I G IM M).isotropy p := by
  have hd (g : G) (_ : g ∈ stabilizer G p) : MDifferentiableAt IM IM (fun y : M ↦ g • y) p :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g p
  set a := InfinitesimalAction.fundamental I G IM M
  -- `Y_M(p)` is `σ_p`-orthogonal to the orbit.
  have hYp : a.eval p Y ∈ (hσ.symplecticFormAt p).orthogonal (a.orbitTangent p) := by
    have h := (hμ.toIsMomentMap.orbitTangent_inf_orthogonal (hμ.momentCocycle_eq_zero p)).ge
      (Submodule.mem_map_of_mem (f := a.eval p) hY)
    rw [SymplecticForm.orthogonal_def, hσ.toBilinForm_symplecticFormAt]
    exact (Submodule.mem_inf.1 h).2
  have hB (Z : GroupLieAlgebra I G) (v : TangentSpace IM p) :
      σ.bilinFormAt p (a.eval p Z) v = hμ.toIsMomentMap.differential p v Z := by
    rw [SmoothForm.bilinFormAt_apply, InfinitesimalAction.eval_apply,
      IsMomentMap.differential_apply_eq_eval₂]
  have hk' : k⁻¹ ∈ stabilizer G p := inv_mem hk
  rw [InfinitesimalAction.mem_isotropy_iff, ← InfinitesimalAction.eval_apply]
  refine (hσ.nondegenerate_bilinFormAt p).1 _ fun u ↦ ?_
  -- Differentiating `μ (k⁻¹ • x) = Ad*_{k⁻¹} (μ x)` at `p` moves `Ad_k` onto `dk⁻¹_p`, and
  -- `dk⁻¹_p u - u` lies in the orbit tangent space, to which `Y_M(p)` is `σ_p`-orthogonal.
  have h := congrArg (· Y) (hμ.differential_smul_mfderiv k⁻¹ p u)
  simp only [Lie.coadjointRepresentation_apply, inv_inv] at h
  rw [mem_stabilizer_iff.1 hk'] at h
  have hmem := ProperSMul.tangentRepresentation_sub_mem_orbitTangent_of_mem_principalPoints I IM hp
    hd ⟨k⁻¹, hk'⟩ u
  rw [tangentRepresentation_apply] at hmem
  rw [hB, map_sub, Lie.adjointRepresentation_apply, ← h, ← LinearMap.sub_apply, ← map_sub, ← hB,
    ← hσ.toBilinForm_symplecticFormAt]
  exact SymplecticForm.mem_orthogonal_iff'.1 hYp _ hmem

include hμ hσ in
/-- **The isotropy algebra of a principal point is an ideal of `𝔤_{μ(p)}`**, Lemma 3.8 (1) of
Lerman, Meinrenken, Tolman and Woodward. Let a finite-dimensional Lie group `G` act smoothly and
properly on a finite-dimensional manifold `M` without boundary with a nondegenerate two-form `σ`
and an equivariant momentum map `μ`, and let `p` be a principal point. Then `⁅Y, ξ⁆ ∈ 𝔤_p` for
`Y` in the coadjoint isotropy algebra `𝔤_{μ(p)}` and `ξ` in the isotropy algebra `𝔤_p`. -/
theorem lie_mem_isotropy_of_mem_principalPoints (hp : p ∈ MulAction.principalPoints G M)
    {Y : GroupLieAlgebra I G} (hY : Y ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p))
    {ξ : GroupLieAlgebra I G} (hξ : ξ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p) :
    ⁅Y, ξ⁆ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  rw [← lie_skew]
  refine neg_mem ?_
  -- Every covector `φ` vanishing on `𝔤_p` is constant along `t ↦ Ad_{exp (t ξ)} Y`, so it kills
  -- the derivative `⁅ξ, Y⁆` at `0`.
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule _).1 fun φ hφ ↦ ?_
  have hderiv : HasDerivAt (fun _ : ℝ ↦ φ Y) (φ ⁅ξ, Y⁆) 0 :=
    (Lie.hasDerivAt_dual_apply_tangentAd_mulInvariantExp_smul_zero φ ξ Y).congr_of_eventuallyEq
      (.of_forall fun t ↦ by
        have h := (Submodule.mem_dualAnnihilator φ).1 hφ _
          (adjointRepresentation_sub_mem_isotropy_of_mem_principalPoints hμ hσ hp
            (mulInvariantExp_smul_mem_stabilizer ⟨ξ, hξ⟩ t) hY)
        rw [map_sub, sub_eq_zero, Lie.adjointRepresentation_apply, ← Lie.tangentAd_apply] at h
        exact h.symm)
  exact hderiv.unique (hasDerivAt_const 0 (φ Y))

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
