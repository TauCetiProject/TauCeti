/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# The tangent space of the principal symplectic cross-section

Let `Z ↦ Z_M` be an infinitesimal action of a Lie algebra `𝔤` on a manifold `M` with a
nondegenerate two-form `σ`, and let `μ : M → 𝔤*` be a moment map for it. Let `B` be an invariant
form on `𝔤` and `𝔤 = t + Σ F_i` a root-plane decomposition (`TauCeti.IsRootPlaneDecomposition`)
over an abelian `t`, with roots `α_i`, rotations `J_i` and `B` positive definite on each plane, as
for a maximal torus of a compact Lie group. Write `𝔪 = ⨆ i, F_i` for the sum of the root planes.

The **principal symplectic cross-section** of a Hamiltonian action of a compact connected group is
the part of `M` that `μ` sends to the covectors `B q` with `q` in the interior of a Weyl chamber;
the nonabelian convexity theorem of Kirwan is proved by restricting the action to such
cross-sections (Guillemin–Sternberg; Lerman–Meinrenken–Tolman–Woodward). This file proves the
linear algebra which makes it a symplectic submanifold, at a point `x` with `μ(x) = B p` for a
regular `p ∈ t`, that is `α_i(p) ≠ 0` for every `i`, where the cocycle of `μ` vanishes, as it does
for a coadjoint-equivariant moment map.

* **The root-plane orbit directions.** There `σ(Z_M x, Z'_M x) = B p ⁅Z, Z'⁆`, the
  Kirillov–Kostant–Souriau form of `B p`, which is nondegenerate on `𝔪`
  (`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero`). Hence `Z ↦ Z_M x` is
  injective on `𝔪` (`TauCeti.SmoothTwoForm.injective_domRestrict_eval_of_momentCocycle_eq_zero`)
  and its image `W = 𝔪 · x` is a symplectic subspace of `T_x M` of dimension `dim 𝔪`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_iSup_eval`,
  `TauCeti.SmoothTwoForm.finrank_map_iSup_eval_of_momentCocycle_eq_zero`).
* **The tangent space of the cross-section.** The `σ_x`-orthogonal `K = W^σ` is therefore a
  symplectic complement of `W` (`TauCeti.SmoothTwoForm.IsNondegenerate.isCompl_map_iSup_eval`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_iSup_eval`), of dimension
  `dim M - dim 𝔪`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_iSup_eval_add_finrank`). By the
  moment map identity, `K` is the space of tangent vectors `v` whose image `dμ_x(v)` vanishes on
  `𝔪` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_orthogonal_map_iSup_eval_iff`). The covectors
  `B q`, `q ∈ t`, vanish on `𝔪`, so `K` is the candidate tangent space of the cross-section, and
  `σ` restricts to a symplectic form on it.
* **Transversality.** The map `v ↦ dμ_x(v)|_𝔪` from `T_x M` to `𝔪*` is surjective
  (`TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`): this is the
  hypothesis of the regular value theorem for `y ↦ μ(y)|_𝔪` at `x`, whose level
  through `x` has tangent space `K`.
* **The torus directions.** The orbit directions `t · x` lie in `K`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_iSup_eval`), because `B p`
  pairs `t` with `𝔪` to zero
  (`TauCeti.IsRootPlaneDecomposition.apply_lie_eq_zero_of_mem_iSup`); this needs only nonzero roots,
  not regularity of `p`.

The cocycle condition and nondegeneracy of `σ` are the only hypotheses on the action; neither
closedness of `σ`, nor a group action, nor compactness enters. Positivity of `B` on the root planes
replaces the compactness of the group.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_iSup_eval`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_iSup_eval`: the root-plane
  orbit directions and their symplectic complement are symplectic.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_iSup_eval_add_finrank`: the
  complement has dimension `dim M - dim 𝔪`.
* `TauCeti.SmoothTwoForm.IsMomentMap.mem_orthogonal_map_iSup_eval_iff`: the complement is the
  space of tangent vectors along which `dμ` vanishes on `𝔪`.
* `TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`: transversality.
* `TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_iSup_eval`: the torus
  directions are tangent to the cross-section.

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
  {B : LinearMap.BilinForm ℝ 𝔤} {t : Submodule ℝ 𝔤} {ι : Type*} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ 𝔤} {J : (i : ι) → End ℝ (F i)} {p : t}

/-! ### The form on the root-plane orbit directions -/

section Cocycle

variable (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant 𝔤)
  (hc : σ.momentCocycle a μ x = 0) (hμ : μ x = B p)

include hD hB hc hμ

/-- **Nondegeneracy on the root-plane orbit directions.** Where the cocycle of `μ` vanishes and
`μ(x) = B p` for a regular `p ∈ t`, an element `Z ∈ 𝔪` whose generated vector pairs to zero with
the generated vectors of all of `𝔪` is zero. -/
theorem eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero [Finite ι] (hp : ∀ i, α i p ≠ 0)
    {Z : 𝔤} (hZ : Z ∈ ⨆ i, F i)
    (h : ∀ Z' ∈ ⨆ i, F i, SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) = 0) : Z = 0 :=
  hD.eq_zero_of_forall_apply_lie_eq_zero hB hp hZ fun Z' hZ' ↦ by
    rw [← hμ, ← momentCocycle_eq_zero_iff.1 hc, h Z' hZ']

/-- **The orbit map is injective on the root planes.** Where the cocycle of `μ` vanishes and
`μ(x) = B p` for a regular `p ∈ t`, no nonzero element of `𝔪` generates a vector vanishing at
`x`. -/
theorem injective_domRestrict_eval_of_momentCocycle_eq_zero [Finite ι] (hp : ∀ i, α i p ≠ 0) :
    Function.Injective ((a.eval x).domRestrict (⨆ i, F i)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro Z hZ
  rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, InfinitesimalAction.eval_apply] at hZ
  refine (Submodule.mk_eq_zero _ _).2 <|
    eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hD hB hc hμ hp Z.property
      fun Z' _ ↦ ?_
  rw [hZ, SmoothBundleForm.eval₂_zero_left]

/-- The orbit map identifies the root planes with their orbit directions: `dim (𝔪 · x) = dim 𝔪`
where the cocycle of `μ` vanishes and `μ(x) = B p` for a regular `p ∈ t`. -/
theorem finrank_map_iSup_eval_of_momentCocycle_eq_zero [Finite ι] (hp : ∀ i, α i p ≠ 0) :
    finrank ℝ (Submodule.map (a.eval x) (⨆ i, F i)) = finrank ℝ ↥(⨆ i, F i) := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj
    (injective_domRestrict_eval_of_momentCocycle_eq_zero hD hB hc hμ hp)

/-- **The torus orbit directions are orthogonal to the root-plane orbit directions.** Where the
cocycle of `μ` vanishes and `μ(x) = B p` for `p ∈ t`, with nonzero roots, `σ(H_M x, Z_M x) = 0`
for `H ∈ t` and `Z ∈ 𝔪`. -/
theorem eval₂_eq_zero_of_momentCocycle_eq_zero (hα : ∀ i, α i ≠ 0) {H : 𝔤} (hH : H ∈ t)
    {Z : 𝔤} (hZ : Z ∈ ⨆ i, F i) : SmoothBundleForm.eval₂ σ x (a H x) (a Z x) = 0 := by
  rw [momentCocycle_eq_zero_iff.1 hc, hμ, hD.apply_lie_eq_zero_of_mem_iSup hB hα p hH hZ]

end Cocycle

/-! ### The cross-section tangent space -/

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hD : IsRootPlaneDecomposition B t α F J)
  (hB : B.lieInvariant 𝔤) (hc : σ.momentCocycle a μ x = 0) (hμ : μ x = B p)

include hD hB hc hμ in
/-- **The torus acts on the cross-section.** Where the cocycle of `μ` vanishes and `μ(x) = B p`
for `p ∈ t`, with nonzero roots, the orbit directions `t · x` lie in the `σ_x`-orthogonal `K` of
the root-plane orbit directions. -/
theorem map_eval_le_orthogonal_map_iSup_eval (hα : ∀ i, α i ≠ 0) :
    t.map (a.eval x) ≤
      (hσ.symplecticFormAt x).orthogonal (Submodule.map (a.eval x) (⨆ i, F i)) := by
  rintro _ ⟨H, hH, rfl⟩
  rw [SymplecticForm.mem_orthogonal_iff']
  rintro _ ⟨Z, hZ, rfl⟩
  rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply,
    eval₂_eq_zero_of_momentCocycle_eq_zero hD hB hc hμ hα hH hZ]

section Regular

variable [Finite ι] (hp : ∀ i, α i p ≠ 0)

include hD hB hc hμ hp

/-- **The root-plane orbit directions form a symplectic subspace.** Where the cocycle of `μ`
vanishes and `μ(x) = B p` for a regular `p ∈ t`, the image `𝔪 · x` of the root planes under the
orbit map is a symplectic subspace of `(T_x M, σ_x)`. -/
theorem isSymplectic_map_iSup_eval :
    (hσ.symplecticFormAt x).IsSymplectic (Submodule.map (a.eval x) (⨆ i, F i)) := by
  rw [SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def]
  rintro _ ⟨Z, hZ, rfl⟩ horth
  have hZ0 : Z = 0 := by
    refine eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hD hB hc hμ hp hZ
      fun Z' hZ' ↦ ?_
    have h0 := (SymplecticForm.mem_orthogonal_iff.1 horth) (a.eval x Z')
      (Submodule.mem_map_of_mem hZ')
    rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply,
      InfinitesimalAction.eval_apply] at h0
    rw [← neg_eq_zero, ← SmoothBundleForm.eval₂_swap, h0]
  rw [hZ0, map_zero]

/-- **The cross-section tangent space is symplectic.** Where the cocycle of `μ` vanishes and
`μ(x) = B p` for a regular `p ∈ t`, the `σ_x`-orthogonal `K` of the root-plane orbit directions
`𝔪 · x` is a symplectic subspace of `(T_x M, σ_x)`. -/
theorem isSymplectic_orthogonal_map_iSup_eval [FiniteDimensional ℝ E] :
    (hσ.symplecticFormAt x).IsSymplectic
      ((hσ.symplecticFormAt x).orthogonal (Submodule.map (a.eval x) (⨆ i, F i))) :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  (isSymplectic_map_iSup_eval hσ hD hB hc hμ hp).orthogonal

/-- Where the cocycle of `μ` vanishes and `μ(x) = B p` for a regular `p ∈ t`, the tangent space
`T_x M` is the direct sum of the root-plane orbit directions `𝔪 · x` and their `σ_x`-orthogonal
`K`. -/
theorem isCompl_map_iSup_eval [FiniteDimensional ℝ E] :
    IsCompl (Submodule.map (a.eval x) (⨆ i, F i))
      ((hσ.symplecticFormAt x).orthogonal (Submodule.map (a.eval x) (⨆ i, F i))) :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  (isSymplectic_map_iSup_eval hσ hD hB hc hμ hp).isCompl

/-- **The dimension of the cross-section.** Where the cocycle of `μ` vanishes and `μ(x) = B p` for
a regular `p ∈ t`, the `σ_x`-orthogonal `K` of the root-plane orbit directions has dimension
`dim M - dim 𝔪`. -/
theorem finrank_orthogonal_map_iSup_eval_add_finrank [FiniteDimensional ℝ E] :
    finrank ℝ ((hσ.symplecticFormAt x).orthogonal (Submodule.map (a.eval x) (⨆ i, F i))) +
      finrank ℝ ↥(⨆ i, F i) = finrank ℝ E := by
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [← finrank_map_iSup_eval_of_momentCocycle_eq_zero hD hB hc hμ hp, add_comm,
    ← finrank_tangentSpace (I := I) x]
  exact (hσ.symplecticFormAt x).finrank_add_finrank_orthogonal _

end Regular

end IsNondegenerate

/-! ### The moment map along the cross-section -/

namespace IsMomentMap

variable (h : σ.IsMomentMap a μ)

/-- **The cross-section tangent space as a level.** A tangent vector `v` lies in the
`σ_x`-orthogonal of the root-plane orbit directions `𝔪 · x` exactly when `dμ_x(v)` vanishes on
`𝔪`. -/
theorem mem_orthogonal_map_iSup_eval_iff (hσ : σ.IsNondegenerate) {v : TangentSpace I x} :
    v ∈ (hσ.symplecticFormAt x).orthogonal (Submodule.map (a.eval x) (⨆ i, F i)) ↔
      ∀ Z ∈ ⨆ i, F i, h.differential x v Z = 0 := by
  simp only [SymplecticForm.mem_orthogonal_iff, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, IsNondegenerate.symplecticFormAt_apply,
    InfinitesimalAction.eval_apply, h.differential_apply_eq_eval₂]

/-- **Transversality of the moment map to the cross-section.** Where the cocycle of `μ` vanishes
and `μ(x) = B p` for a regular `p ∈ t`, on a finite-dimensional manifold every linear form on `𝔪`
is the restriction to `𝔪` of `dμ_x(v)` for some tangent vector `v`: `μ` is transverse at `x` to
the covectors vanishing on `𝔪`. -/
theorem surjective_dualRestrict_comp_differential [Finite ι] [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant 𝔤)
    (hc : σ.momentCocycle a μ x = 0) (hμ : μ x = B p) (hp : ∀ i, α i p ≠ 0) :
    Function.Surjective (Submodule.dualRestrict (⨆ i, F i) ∘ₗ h.differential x) := by
  set W := Submodule.map (a.eval x) (⨆ i, F i)
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  -- The root planes embed into the finite-dimensional tangent space.
  have hinj := injective_domRestrict_eval_of_momentCocycle_eq_zero hD hB hc hμ hp
  have : FiniteDimensional ℝ ↥(⨆ i, F i) := Module.Finite.of_injective _ hinj
  -- Restricted to `W = 𝔪 · x`, the map is injective, since `W` is symplectic, and its source and
  -- target have the same dimension.
  let Φ := (Submodule.dualRestrict (⨆ i, F i) ∘ₗ h.differential x) ∘ₗ W.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hmem : (w : TangentSpace I x) ∈ (hσ.symplecticFormAt x).orthogonal W :=
      (h.mem_orthogonal_map_iSup_eval_iff hσ).2 fun Z hZ ↦ by
        simpa [Φ] using congr($hw ⟨Z, hZ⟩)
    have h0 := Submodule.disjoint_def.1 (SymplecticForm.isSymplectic_iff_disjoint.1
      (hσ.isSymplectic_map_iSup_eval hD hB hc hμ hp)) _ w.property hmem
    exact (Submodule.mk_eq_zero _ _).2 h0
  have hdim : finrank ℝ W = finrank ℝ (Dual ℝ ↥(⨆ i, F i)) := by
    rw [Subspace.dual_finrank_eq, finrank_map_iSup_eval_of_momentCocycle_eq_zero hD hB hc hμ hp]
  intro ν
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦ ν
  exact ⟨w, hw⟩

end IsMomentMap

end SmoothTwoForm

end TauCeti
