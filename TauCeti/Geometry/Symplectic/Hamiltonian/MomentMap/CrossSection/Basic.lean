/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Linear algebra of symplectic cross-sections: orbit directions with nondegenerate Kirillov form

Let `Z ↦ Z_M` be an infinitesimal action of a Lie algebra `𝔤` on a manifold `M` with a
nondegenerate two-form `σ`, let `μ : M → 𝔤*` be a moment map for it, and let `x ∈ M` be a point
where the cocycle of `μ` vanishes, as it does for a coadjoint-equivariant moment map. There
`σ(Z_M x, Z'_M x) = μ(x) ⁅Z, Z'⁆`, the Kirillov–Kostant–Souriau form of `μ(x)`. This file proves,
for any subspace `S` of `𝔤` on which that form is nondegenerate, the linear algebra which makes
the level of `y ↦ μ(y)|_S` through `x` a symplectic submanifold.

* **The orbit directions of `S`.** The map `Z ↦ Z_M x` is injective on `S`
  (`TauCeti.SmoothTwoForm.injective_domRestrict_eval_of_momentCocycle_eq_zero`), and its image
  `W = S · x` is a symplectic subspace of `T_x M` of dimension `dim S`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_eval`,
  `TauCeti.SmoothTwoForm.finrank_map_eval_of_momentCocycle_eq_zero`).
* **The symplectic complement.** The `σ_x`-orthogonal `K = W^σ` is therefore a symplectic
  complement of `W` (`TauCeti.SmoothTwoForm.IsNondegenerate.isCompl_map_eval`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_eval`), of dimension
  `dim M - dim S` (`TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_eval_add_finrank`).
  By the moment map identity, `K` is the space of tangent vectors `v` whose image `dμ_x(v)`
  vanishes on `S` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_orthogonal_map_eval_iff`), and `σ`
  restricts to a symplectic form on it.
* **Transversality.** The map `v ↦ dμ_x(v)|_S` from `T_x M` to `S*` is surjective
  (`TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`): this is the
  hypothesis of the regular value theorem for `y ↦ μ(y)|_S` at `x`, whose level through `x` has
  tangent space `K`.
* **Orthogonal directions.** The orbit directions of a subspace `S'` with `μ(x) ⁅S', S⁆ = 0` lie
  in `K` (`TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_eval`).

The cocycle condition and nondegeneracy of `σ` are the only hypotheses on the action; neither
closedness of `σ`, nor a group action, nor compactness enters.

## The principal cross-section

Let `B` be an invariant form on `𝔤` and `𝔤 = t + Σ F_i` a root-plane decomposition
(`TauCeti.IsRootPlaneDecomposition`) over an abelian `t`, with roots `α_i`, rotations `J_i` and
`B` positive definite on each plane, as for a maximal torus of a compact Lie group, and write
`𝔪 = ⨆ i, F_i`. The **principal symplectic cross-section** of a Hamiltonian action of a compact
connected group is the part of `M` that `μ` sends to the covectors `B q` with `q` in the interior
of a Weyl chamber; the nonabelian convexity theorem of Kirwan is proved by restricting the action
to such cross-sections (Guillemin–Sternberg; Lerman–Meinrenken–Tolman–Woodward). The covectors
`B q`, `q ∈ t`, vanish on `𝔪`, so at a point with `μ(x) = B p` the space `K` for `S = 𝔪` is the
candidate tangent space of the cross-section. The results above apply to it when `p` is regular,
`α_i(p) ≠ 0` for every `i`: the Kirillov form of `B p` is then nondegenerate on `𝔪`
(`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero`). The torus directions
`t · x` lie in `K` even without regularity, because `B p` pairs `t` with `𝔪` to zero
(`TauCeti.IsRootPlaneDecomposition.apply_lie_eq_zero_of_mem_iSup`). Positivity of `B` on the root
planes replaces the compactness of the group.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_eval`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_eval`: the orbit directions
  of `S` and their symplectic complement are symplectic.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_eval_add_finrank`: the complement
  has dimension `dim M - dim S`.
* `TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`: transversality.
* `TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_eval`: orbit directions
  orthogonal for the Kirillov form lie in `K`.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259 (arXiv:dg-ga/9603015).
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤} {x : M}
  {S : Submodule ℝ 𝔤}

/-! ### The form on the orbit directions -/

section Cocycle

variable (hc : σ.momentCocycle a μ x = 0) (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0)

include hc hS

/-- **Nondegeneracy on the orbit directions.** Where the cocycle of `μ` vanishes and the Kirillov
form of `μ(x)` is nondegenerate on `S`, an element `Z ∈ S` whose generated vector pairs to zero
with the generated vectors of all of `S` is zero. -/
theorem eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero {Z : 𝔤} (hZ : Z ∈ S)
    (h : ∀ Z' ∈ S, SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) = 0) : Z = 0 :=
  hS Z hZ fun Z' hZ' ↦ by rw [← neg_eq_zero, ← momentCocycle_eq_zero_iff.1 hc, h Z' hZ']

/-- **The orbit map is injective.** Where the cocycle of `μ` vanishes and the Kirillov form of
`μ(x)` is nondegenerate on `S`, no nonzero element of `S` generates a vector vanishing at `x`. -/
theorem injective_domRestrict_eval_of_momentCocycle_eq_zero :
    Function.Injective ((a.eval x).domRestrict S) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro Z hZ
  rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, InfinitesimalAction.eval_apply] at hZ
  refine (Submodule.mk_eq_zero _ _).2 <|
    eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hc hS Z.property fun Z' _ ↦ ?_
  rw [hZ, SmoothBundleForm.eval₂_zero_left]

/-- The orbit map identifies `S` with its orbit directions: `dim (S · x) = dim S` where the cocycle
of `μ` vanishes and the Kirillov form of `μ(x)` is nondegenerate on `S`. -/
theorem finrank_map_eval_of_momentCocycle_eq_zero :
    finrank ℝ (S.map (a.eval x)) = finrank ℝ S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (injective_domRestrict_eval_of_momentCocycle_eq_zero hc hS)

end Cocycle

/-! ### The symplectic complement `K` of the orbit directions -/

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0)

include hc in
/-- **Orthogonal orbit directions lie in `K`.** Where the cocycle of
`μ` vanishes and `μ(x) ⁅Z', Z⁆ = 0` for `Z' ∈ S'` and `Z ∈ S`, the orbit directions `S' · x` lie
in the `σ_x`-orthogonal `K` of the orbit directions `S · x`. -/
theorem map_eval_le_orthogonal_map_eval {S' : Submodule ℝ 𝔤}
    (h : ∀ Z' ∈ S', ∀ Z ∈ S, μ x ⁅Z', Z⁆ = 0) :
    S'.map (a.eval x) ≤ (hσ.symplecticFormAt x).orthogonal (S.map (a.eval x)) := by
  rintro _ ⟨Z', hZ', rfl⟩
  rw [SymplecticForm.mem_orthogonal_iff']
  rintro _ ⟨Z, hZ, rfl⟩
  rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply,
    momentCocycle_eq_zero_iff.1 hc, h Z' hZ' Z hZ, neg_zero]

section Nondegenerate

variable (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0)

include hc hS

/-- **The orbit directions form a symplectic subspace.** Where the cocycle of `μ` vanishes and
the Kirillov form of `μ(x)` is nondegenerate on `S`, the orbit directions `S · x` form a
symplectic subspace of `(T_x M, σ_x)`. -/
theorem isSymplectic_map_eval : (hσ.symplecticFormAt x).IsSymplectic (S.map (a.eval x)) := by
  rw [SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def]
  rintro _ ⟨Z, hZ, rfl⟩ horth
  have hZ0 : Z = 0 := by
    refine eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hc hS hZ fun Z' hZ' ↦ ?_
    have h0 := (SymplecticForm.mem_orthogonal_iff.1 horth) (a.eval x Z')
      (Submodule.mem_map_of_mem hZ')
    rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply,
      InfinitesimalAction.eval_apply] at h0
    rw [← neg_eq_zero, ← SmoothBundleForm.eval₂_swap, h0]
  rw [hZ0, map_zero]

/-- **The `σ_x`-orthogonal of the orbit directions is symplectic.** Where the cocycle of `μ`
vanishes and the Kirillov form of `μ(x)` is nondegenerate on `S`, the `σ_x`-orthogonal `K` of the
orbit directions `S · x` is a symplectic subspace of `(T_x M, σ_x)`. -/
theorem isSymplectic_orthogonal_map_eval [FiniteDimensional ℝ E] :
    (hσ.symplecticFormAt x).IsSymplectic
      ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) :=
  (isSymplectic_map_eval hσ hc hS).orthogonal

/-- Where the cocycle of `μ` vanishes and the Kirillov form of `μ(x)` is nondegenerate on `S`,
the tangent space `T_x M` is the direct sum of the orbit directions `S · x` and their
`σ_x`-orthogonal `K`. -/
theorem isCompl_map_eval [FiniteDimensional ℝ E] :
    IsCompl (S.map (a.eval x)) ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) :=
  (isSymplectic_map_eval hσ hc hS).isCompl

/-- **The dimension of `K`.** Where the cocycle of `μ` vanishes and the Kirillov form of
`μ(x)` is nondegenerate on `S`, the `σ_x`-orthogonal `K` of the orbit directions `S · x` has
dimension `dim M - dim S`. -/
theorem finrank_orthogonal_map_eval_add_finrank [FiniteDimensional ℝ E] :
    finrank ℝ ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) + finrank ℝ S =
      finrank ℝ E := by
  rw [← finrank_map_eval_of_momentCocycle_eq_zero hc hS, add_comm,
    ← finrank_tangentSpace (I := I) x]
  exact (hσ.symplecticFormAt x).finrank_add_finrank_orthogonal _

end Nondegenerate

end IsNondegenerate

/-! ### Transversality of the moment map -/

namespace IsMomentMap

variable (h : σ.IsMomentMap a μ)

/-- **Transversality of the moment map.** Where the cocycle of `μ` vanishes and the Kirillov form
of `μ(x)` is nondegenerate on `S`, on a finite-dimensional manifold every linear form on `S` is
the restriction to `S` of `dμ_x(v)` for some tangent vector `v`: `y ↦ μ(y)|_S` is a submersion
at `x`, that is, `μ` is transverse at `x` to the affine subspace `μ(x) + S°`. When `μ(x)` vanishes
on `S`, as for `μ(x) = B p` and `S = 𝔪` in the principal case, this is transversality to the
annihilator `S°`. -/
theorem surjective_dualRestrict_comp_differential [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0) :
    Function.Surjective (S.dualRestrict ∘ₗ h.differential x) := by
  set W := S.map (a.eval x)
  -- `S` embeds into the finite-dimensional tangent space.
  have hinj := injective_domRestrict_eval_of_momentCocycle_eq_zero hc hS
  have : FiniteDimensional ℝ S := Module.Finite.of_injective _ hinj
  -- Restricted to `W = S · x`, the map is injective, since `W` is symplectic, and its source and
  -- target have the same dimension.
  let Φ := (S.dualRestrict ∘ₗ h.differential x) ∘ₗ W.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hmem : (w : TangentSpace I x) ∈ (hσ.symplecticFormAt x).orthogonal W :=
      (h.mem_orthogonal_map_eval_iff hσ).2 fun Z hZ ↦ by
        have hwZ := congr($hw ⟨Z, hZ⟩)
        simp only [Φ, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.dualRestrict_apply, LinearMap.zero_apply] at hwZ
        exact hwZ
    have h0 := Submodule.disjoint_def.1 (SymplecticForm.isSymplectic_iff_disjoint.1
      (hσ.isSymplectic_map_eval hc hS)) _ w.property hmem
    exact (Submodule.mk_eq_zero _ _).2 h0
  have hdim : finrank ℝ W = finrank ℝ (Dual ℝ S) := by
    rw [Subspace.dual_finrank_eq, finrank_map_eval_of_momentCocycle_eq_zero hc hS]
  intro ν
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦ ν
  refine ⟨w, ?_⟩
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    ← LinearMap.comp_apply] at hw

end IsMomentMap

end SmoothTwoForm

end TauCeti
