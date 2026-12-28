/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Symplectic cross-sections as embedded symplectic submanifolds

Let `μ : M → 𝔤*` be a moment map of an infinitesimal action `Z ↦ Z_M` of a finite-dimensional real
Lie algebra `𝔤` on a finite-dimensional boundaryless manifold `M` with a two-form `σ`
(`TauCeti.SmoothTwoForm.IsMomentMap`), let `S` be a subspace of `𝔤` and let `U` be an open subset
of `M`. The **cross-section** of `μ` along `S` in `U` is the set of points `x ∈ U` at which `μ(x)`
vanishes on `S`,

`Y = {x ∈ U | μ(x) ∈ S°}`,

carried by the subtype `{x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}` with its subspace topology.

* **Manifold structure.** If `v ↦ dμ_x(v)|_S` is surjective at every point of `Y`
  (the transversality of `μ` to `S°`), then `Y` is the regular level of the coordinates of
  `x ↦ μ(x)|_S` on the open submanifold `U`. Its atlas is the regular-level atlas
  `TauCeti.regularLevelChartedSpace` of these coordinates on `U`, carried to `Y` along the identity
  of points. It is the atlas `TauCeti.regularLevelOnChartedSpace` of a regular level on an open
  set, which also gives the regular levels `μ⁻¹(c)`. With this atlas
  `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, modelled on `Fin n → ℝ` for
  `n = dim M - dim S`, it is a smooth manifold
  (`TauCeti.SmoothTwoForm.IsMomentMap.isManifold_crossSection`), its inclusion is a smooth
  embedding (`TauCeti.SmoothTwoForm.IsMomentMap.isSmoothEmbedding_coe_crossSection`), and its
  tangent space at `x` is `ker (v ↦ dμ_x(v)|_S)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_crossSection`). When `σ` is
  nondegenerate this is the `σ_x`-orthogonal `(S · x)^σ` of the orbit directions of `S`
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_crossSection_eq_orthogonal`), a
  complement of the orbit directions `S · x` where the cocycle of `μ` vanishes and the Kirillov
  form of `μ(x)` is nondegenerate on `S`
  (`TauCeti.SmoothTwoForm.IsMomentMap.isCompl_map_eval_range_mfderiv_coe_crossSection`), and the
  differential at `x` of the restriction of `μ` to `Y` has image `S° ∩ 𝔤_x°`
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_differential_comp_mfderiv_coe_crossSection`). So, for
  nondegenerate `σ`, the orbit directions `S' · x` of a subspace `S'` are tangent to `Y` at a point
  where the cocycle of `μ` vanishes and `μ(x) ⁅S', S⁆ = 0`
  (`TauCeti.SmoothTwoForm.IsMomentMap.map_eval_le_range_mfderiv_coe_crossSection`).
* **The symplectic cross-section.** Suppose `σ` is nondegenerate and, at every point `x` of `Y`,
  the cocycle of `μ` vanishes and the Kirillov form `(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` is nondegenerate on
  `S`. Then the linear algebra of
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Basic` supplies the
  transversality, and makes each tangent space `(S · x)^σ` a symplectic subspace. So
  the inclusion of `Y` is a symplectic submanifold embedding
  (`TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection`), and
  `σ` restricts to a symplectic form on `Y` when it is symplectic on `M`
  (`TauCeti.SmoothTwoForm.IsMomentMap.isSymplectic_mpullback_coe_crossSection`).
* **The principal cross-section.** Let `𝔤 = t + Σ P_i` be a root-plane decomposition
  (`TauCeti.IsRootPlaneDecomposition`) for an invariant form `B`, as for a maximal torus of a
  compact Lie group, and take `S = 𝔪 = ⨆ i, P_i`. If at each point of `Y` the value `μ(x)` is the
  covector `B p` of a regular point `p ∈ t`, `α_i(p) ≠ 0` for every root `α_i`, then the Kirillov
  form of `μ(x)` is nondegenerate on `𝔪`
  (`TauCeti.IsRootPlaneDecomposition.forall_eq_zero_of_forall_apply_lie_eq_zero`). So when `σ` is
  nondegenerate and the cocycle of `μ` vanishes along `Y`, `Y` is a symplectic submanifold of
  dimension `dim M - dim 𝔪`
  (`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the
  namespace `TauCeti.SmoothTwoForm.IsMomentMap`). This is the situation over the interior of a
  Weyl chamber, the principal symplectic cross-section of Guillemin–Sternberg used in the proof
  of Kirwan's convexity theorem. When `σ` is nondegenerate, the torus directions `t · x` are
  tangent to `Y` at every point where the cocycle of `μ` vanishes and `μ(x)` is a covector `B p`,
  `p ∈ t` (`map_eval_le_range_mfderiv_coe_crossSection_of_isRootPlaneDecomposition`, in the same
  namespace): infinitesimally, the torus action preserves the cross-section.

The open set `U` localizes the hypotheses: away from `U` the level `μ⁻¹(S°)` may be singular, for
instance where `μ(x) = B p` with `p` on a wall of the Weyl chamber. No closedness of `σ`, group
action or compactness is needed for the submanifold statements.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsRootPlaneDecomposition

variable {X 𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Finite ι] {B : LinearMap.BilinForm ℝ 𝔤}
  {t : Submodule ℝ 𝔤} {α : ι → Dual ℝ t} {P : ι → Submodule ℝ 𝔤} {J : ∀ i, Module.End ℝ (P i)}

/-- **The Kirillov form is nondegenerate on the root planes over regular torus covectors.** Let
`𝔤 = t + Σ P_i` be a root-plane decomposition for an invariant form `B`, with roots `α_i`, and
`𝔪 = ⨆ i, P_i`. If at every point `x` satisfying `q` with `μ(x) ∈ 𝔪°` the value `μ(x)` is the
covector `B p` of a regular point `p ∈ t`, `α_i(p) ≠ 0` for every `i`, then at each such point the
Kirillov form `(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` is nondegenerate on `𝔪`. -/
theorem forall_eq_zero_of_forall_apply_lie_eq_zero (hD : IsRootPlaneDecomposition B t α P J)
    (hB : B.lieInvariant 𝔤) {q : X → Prop} {μ : X → Dual ℝ 𝔤}
    (hp : ∀ x, q x → μ x ∈ (⨆ i, P i).dualAnnihilator →
      ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0) :
    ∀ x, q x → μ x ∈ (⨆ i, P i).dualAnnihilator →
      ∀ Z ∈ ⨆ i, P i, (∀ Z' ∈ ⨆ i, P i, μ x ⁅Z, Z'⁆ = 0) → Z = 0 := by
  intro x hx hxP Z hZ hZ'
  obtain ⟨p, hpx, hα⟩ := hp x hx hxP
  rw [hpx] at hZ'
  exact hD.eq_zero_of_forall_apply_lie_eq_zero hB hα hZ hZ'

end IsRootPlaneDecomposition

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {S : Submodule ℝ 𝔤} {U : TopologicalSpace.Opens M} {n : ℕ}

/-! ### Coordinates of the restriction of a moment map to a subspace -/

omit [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem mem_crossSection_iff {x : M} :
    x ∈ U ∧ μ x ∈ S.dualAnnihilator ↔ x ∈ U ∧ (fun i ↦ μ x (Module.finBasis ℝ S i)) = 0 :=
  and_congr_right'
    ((Submodule.mem_dualAnnihilator_iff_forall_basis (Module.finBasis ℝ S) (μ x)).trans
      funext_iff.symm)

/-- The components of `μ` along `Module.finBasis ℝ S` have a regular point at every point of the
cross-section as soon as `v ↦ dμ_x(v)|_S` is surjective there. -/
private theorem isRegularPoint_coords_of_mem (h : σ.IsMomentMap a μ)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (x : M) (hx : x ∈ U ∧ μ x ∈ S.dualAnnihilator) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ S) → ℝ) (fun y i ↦ μ y (Module.finBasis ℝ S i)) x :=
  (h.isRegularPoint_components_iff_surjective_dualMap_comp S.subtype _).2 (hreg x hx.1 hx.2)

omit [FiniteDimensional ℝ 𝔤] in
private theorem finrank_sub_finrank_components (hn : finrank ℝ E - finrank ℝ S = n) :
    finrank ℝ E - finrank ℝ (Fin (finrank ℝ S) → ℝ) = n := by
  rwa [finrank_fin_fun]

/-! ### The atlas of a cross-section -/

section Atlas

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The **atlas of a cross-section** `{x ∈ U | μ(x) ∈ S°}` of a moment map, modelled on
`Fin n → ℝ` for `n = dim M - dim S`, when `v ↦ dμ_x(v)|_S` is surjective at each of its points:
the atlas `TauCeti.regularLevelOnChartedSpace` of the level of the
coordinates of `μ(x)|_S` in the basis `Module.finBasis ℝ S` on the open submanifold `U`. -/
@[instance_reducible]
def crossSectionChartedSpace (h : σ.IsMomentMap a μ)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ S = n) :
    ChartedSpace (Fin n → ℝ) {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  regularLevelOnChartedSpace (fun x _ ↦ (h.contMDiff_components _ x).of_le (by simp))
    (fun _ ↦ mem_crossSection_iff) (h.isRegularPoint_coords_of_mem hreg)
    (finrank_sub_finrank_components hn)

variable (h : σ.IsMomentMap a μ)
  (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
  (hn : finrank ℝ E - finrank ℝ S = n)

/-- **A cross-section of a moment map is a smooth manifold** of dimension `dim M - dim S`, for the
atlas `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem isManifold_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  isManifold_regularLevelOn (by simp) (fun x _ ↦ h.contMDiff_components _ x)
    (fun _ ↦ mem_crossSection_iff) (h.isRegularPoint_coords_of_mem hreg)
    (finrank_sub_finrank_components hn)

/-- **A cross-section of a moment map is an embedded submanifold**: for the atlas
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, the inclusion of the cross-section
`{x ∈ U | μ(x) ∈ S°}` into `M` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I ∞
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) :=
  isSmoothEmbedding_coe_regularLevelOn (by simp) (fun x _ ↦ h.contMDiff_components _ x)
    (fun _ ↦ mem_crossSection_iff) (h.isRegularPoint_coords_of_mem hreg)
    (finrank_sub_finrank_components hn)

/-- The inclusion of a cross-section of a moment map is smooth. -/
theorem contMDiff_coe_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) :=
  letI := h.crossSectionChartedSpace hreg hn
  (h.isSmoothEmbedding_coe_crossSection hreg hn).contMDiff

/-- **The tangent space of a cross-section.** At a point `x` of the cross-section
`{x ∈ U | μ(x) ∈ S°}`, the differential of the inclusion has range the space of tangent vectors
`v` with `dμ_x(v) ∈ S°`, that is, the kernel of `v ↦ dμ_x(v)|_S`. -/
theorem range_mfderiv_coe_crossSection (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionChartedSpace hreg hn
    LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap =
      S.dualAnnihilator.comap (h.differential z) := by
  refine (range_mfderiv_coe_regularLevelOn
    (fun x _ ↦ (h.contMDiff_components _ x).of_le (by simp)) (fun _ ↦ mem_crossSection_iff)
    (h.isRegularPoint_coords_of_mem hreg) (finrank_sub_finrank_components hn) z).trans <|
    (h.ker_mfderiv_components_eq_ker_dualMap_comp S.subtype _ z).trans ?_
  rw [← Submodule.dualRestrict_def, LinearMap.ker_comp,
    Submodule.dualRestrict_ker_eq_dualAnnihilator]

/-- **The image of the differential of the moment map of a cross-section.** If `σ` is
nondegenerate at a point `z` of the cross-section `{x ∈ U | μ(x) ∈ S°}`, the differential at `z` of
the restriction of `μ` to the cross-section has image the covectors annihilating both `S` and the
isotropy algebra `𝔤_z`: it is `S° ∩ 𝔤_z°`. -/
theorem range_differential_comp_mfderiv_coe_crossSection
    (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) (hσ : (σ.bilinFormAt z).Nondegenerate) :
    letI := h.crossSectionChartedSpace hreg hn
    LinearMap.range (h.differential z ∘ₗ (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap) =
      (S ⊔ (a.isotropy z).toSubmodule).dualAnnihilator := by
  rw [LinearMap.range_comp, h.range_mfderiv_coe_crossSection hreg hn, Submodule.map_comap_eq,
    h.range_differential hσ, Submodule.dualAnnihilator_sup_eq, inf_comm]

/-- **The tangent space of a cross-section is a symplectic complement.** If `σ` is nondegenerate,
the tangent space of the cross-section `{x ∈ U | μ(x) ∈ S°}` at `x` is the `σ_x`-orthogonal
`(S · x)^σ` of the orbit directions of `S`. -/
theorem range_mfderiv_coe_crossSection_eq_orthogonal (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionChartedSpace hreg hn
    LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap =
      (hσ.symplecticFormAt z).orthogonal (S.map (a.eval z)) := by
  rw [h.range_mfderiv_coe_crossSection hreg hn]
  ext v
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, h.mem_orthogonal_map_eval_iff hσ]

/-- **Orbit directions complement a cross-section.** Suppose `σ` is nondegenerate. At a point `x` of
the cross-section `Y = {x ∈ U | μ(x) ∈ S°}` where the cocycle of `μ` vanishes and the Kirillov form
of `μ(x)` is nondegenerate on `S`, the orbit directions `S · x` are a complement of the tangent
space of `Y`: `T_x M = S · x ⊕ T_x Y`. -/
theorem isCompl_map_eval_range_mfderiv_coe_crossSection (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) (hcz : σ.momentCocycle a μ z = 0)
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    IsCompl (S.map (a.eval z)) (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap) := by
  rw [h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ]
  exact hσ.isCompl_map_eval hcz hS

/-- **Orbit directions tangent to a cross-section.** Suppose `σ` is nondegenerate. Let `x` be a
point of the cross-section `{x ∈ U | μ(x) ∈ S°}` at which the cocycle of `μ` vanishes, and let `S'`
be a subspace of `𝔤` with `μ(x) ⁅Z', Z⁆ = 0` for `Z' ∈ S'` and `Z ∈ S`. Then the orbit directions
`S' · x` of `S'` are tangent to the cross-section at `x`. -/
theorem map_eval_le_range_mfderiv_coe_crossSection (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) (hcz : σ.momentCocycle a μ z = 0)
    {S' : Submodule ℝ 𝔤} (hS' : ∀ Z' ∈ S', ∀ Z ∈ S, μ z ⁅Z', Z⁆ = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    S'.map (a.eval z) ≤ LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap := by
  rw [h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ]
  exact hσ.map_eval_le_orthogonal_map_eval hcz hS'

/-- **The torus directions are tangent to the principal cross-section.** Suppose `σ` is
nondegenerate. Let `𝔤 = t + Σ P_i` be a root-plane decomposition for an invariant form `B` and let
`x` be a point of the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}`, `𝔪 = ⨆ i, P_i`, at which `μ(x)` is the
covector `B p` of a point `p ∈ t` and the cocycle of `μ` vanishes. Then the orbit directions
`t · x` of `t` are tangent to the cross-section at `x`. -/
theorem map_eval_le_range_mfderiv_coe_crossSection_of_isRootPlaneDecomposition {ι : Type*}
    {B : LinearMap.BilinForm ℝ 𝔤} {t : Submodule ℝ 𝔤} {α : ι → Dual ℝ t} {P : ι → Submodule ℝ 𝔤}
    {J : ∀ i, Module.End ℝ (P i)} (hD : IsRootPlaneDecomposition B t α P J)
    (hB : B.lieInvariant 𝔤)
    (hreg : ∀ x ∈ U, μ x ∈ (⨆ i, P i).dualAnnihilator →
      Surjective ((⨆ i, P i).dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ (⨆ i, P i : Submodule ℝ 𝔤) = n) (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, P i).dualAnnihilator})
    (hcz : σ.momentCocycle a μ z = 0) {p : t} (hpz : μ z = B p) :
    letI := h.crossSectionChartedSpace hreg hn
    t.map (a.eval z) ≤ LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, P i).dualAnnihilator} → M) z).toLinearMap :=
  h.map_eval_le_range_mfderiv_coe_crossSection hreg hn hσ z hcz fun H hH Z hZ ↦ by
    rw [hpz]
    exact hD.apply_lie_eq_zero_of_mem_iSup hB p hH hZ

end Atlas

/-! ### The symplectic cross-section -/

section Symplectic

variable [FiniteDimensional ℝ E] [I.Boundaryless] (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)

omit [FiniteDimensional ℝ 𝔤] [I.Boundaryless] in
include hσ in
/-- **Transversality along a cross-section.** If `σ` is nondegenerate and, at every point `x` of
the cross-section `{x ∈ U | μ(x) ∈ S°}`, the cocycle of `μ` vanishes and the Kirillov form
`(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` is nondegenerate on `S`, then `v ↦ dμ_x(v)|_S` is surjective at every
point of the cross-section. These are the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem forall_surjective_dualRestrict_comp_differential
    (hc : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → σ.momentCocycle a μ x = 0)
    (hS : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0) :
    ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x) :=
  fun x hxU hx ↦ h.surjective_dualRestrict_comp_differential hσ (hc x hxU hx) (hS x hxU hx)

variable (hc : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → σ.momentCocycle a μ x = 0)
  (hS : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0)
  (hn : finrank ℝ E - finrank ℝ S = n)

/-- **The symplectic cross-section.** If `σ` is nondegenerate and, at every point `x` of the
cross-section `{x ∈ U | μ(x) ∈ S°}`, the cocycle of `μ` vanishes and the Kirillov form
`(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` is nondegenerate on `S`, then the cross-section, with the atlas
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, is an embedded symplectic
submanifold of `M` of dimension `dim M - dim S`. -/
theorem isSymplecticSubmanifoldEmbedding_coe_crossSection :
    letI := h.crossSectionChartedSpace (h.forall_surjective_dualRestrict_comp_differential hσ hc hS)
      hn
    hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential hσ hc hS
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  refine (IsNondegenerate.isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding
    (h.isSmoothEmbedding_coe_crossSection hreg hn)).2
    (IsNondegenerate.hasSymplecticTangentImages_iff_forall.2 fun z ↦ ?_)
  rw [h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ]
  exact hσ.isSymplectic_orthogonal_map_eval (hc z z.property.1 z.property.2)
    (hS z z.property.1 z.property.2)

/-- **The symplectic form of a symplectic cross-section.** If `σ` is symplectic and, at every
point `x` of the cross-section `{x ∈ U | μ(x) ∈ S°}`, the cocycle of `μ` vanishes and the Kirillov
form of `μ(x)` is nondegenerate on `S`, then `σ` restricts to a symplectic form on the
cross-section. -/
theorem isSymplectic_mpullback_coe_crossSection (hσs : σ.IsSymplectic) :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential hσs.isNondegenerate hc hS) hn
    letI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential hσs.isNondegenerate hc hS) hn
    SmoothTwoForm.IsSymplectic
      (SmoothForm.mpullback (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M)
        (h.contMDiff_coe_crossSection
          (h.forall_surjective_dualRestrict_comp_differential hσs.isNondegenerate hc hS) hn)
        σ) := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential hσs.isNondegenerate hc hS
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  exact (h.isSymplecticSubmanifoldEmbedding_coe_crossSection hσs.isNondegenerate hc hS
    hn).isSymplectic_mpullback hσs

/-- **The principal symplectic cross-section.** Let `𝔤 = t + Σ P_i` be a root-plane decomposition
for an invariant form `B`, with roots `α_i`, and `𝔪 = ⨆ i, P_i`. Suppose `σ` is nondegenerate and,
at every point `x` of the cross-section `{x ∈ U | μ(x) ∈ 𝔪°}`, the cocycle of `μ` vanishes and
`μ(x)` is the covector `B p` of a regular point `p ∈ t`, `α_i(p) ≠ 0` for every `i`. Then the
cross-section is an embedded symplectic submanifold of `M` of dimension `dim M - dim 𝔪`. -/
theorem isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition
    {ι : Type*} [Finite ι] {B : LinearMap.BilinForm ℝ 𝔤} {t : Submodule ℝ 𝔤} {α : ι → Dual ℝ t}
    {P : ι → Submodule ℝ 𝔤} {J : ∀ i, Module.End ℝ (P i)}
    (hD : IsRootPlaneDecomposition B t α P J) (hB : B.lieInvariant 𝔤)
    (hc : ∀ x ∈ U, μ x ∈ (⨆ i, P i).dualAnnihilator → σ.momentCocycle a μ x = 0)
    (hp : ∀ x ∈ U, μ x ∈ (⨆ i, P i).dualAnnihilator → ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0)
    (hn : finrank ℝ E - finrank ℝ (⨆ i, P i : Submodule ℝ 𝔤) = n) :
    letI := h.crossSectionChartedSpace (h.forall_surjective_dualRestrict_comp_differential hσ hc
      (hD.forall_eq_zero_of_forall_apply_lie_eq_zero hB hp)) hn
    hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, P i).dualAnnihilator} → M) :=
  h.isSymplecticSubmanifoldEmbedding_coe_crossSection hσ hc
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero hB hp) hn

end Symplectic

end IsMomentMap

end SmoothTwoForm

end TauCeti
