/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic

import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel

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
  `x ↦ μ(x)|_S` on the open submanifold `U`. With the atlas
  `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, modelled on `Fin n → ℝ` for
  `n = dim M - dim S`, it is a smooth manifold
  (`TauCeti.SmoothTwoForm.IsMomentMap.isManifold_crossSection`), its inclusion is a smooth
  embedding (`TauCeti.SmoothTwoForm.IsMomentMap.isSmoothEmbedding_coe_crossSection`), and its
  tangent space at `x` is `ker (v ↦ dμ_x(v)|_S)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_crossSection`). When `σ` is
  nondegenerate this is the `σ_x`-orthogonal `(S · x)^σ` of the orbit directions of `S`
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_crossSection_eq_orthogonal`).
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
  form of `μ(x)` is nondegenerate on `𝔪`, so `Y` is a symplectic submanifold of dimension
  `dim M - dim 𝔪`
  (`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the
  namespace `TauCeti.SmoothTwoForm.IsMomentMap`). This is the situation over the interior of a
  Weyl chamber, the principal symplectic cross-section of Guillemin–Sternberg used in the proof
  of Kirwan's convexity theorem. The torus directions `t · x` are tangent to `Y` at every point
  where `μ(x)` is a covector `B p`, `p ∈ t`
  (`map_eval_le_range_mfderiv_coe_crossSection_of_isRootPlaneDecomposition`, in the same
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

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {S : Submodule ℝ 𝔤} {U : TopologicalSpace.Opens M} {n : ℕ}

/-! ### Coordinates of the restriction of a moment map to a subspace -/

variable (μ S) in
/-- The coordinates `x ↦ (μ x (b i))ᵢ` of the restriction `μ(x)|_S` in the basis
`b = Module.finBasis ℝ S`. -/
private def coords (x : M) : Fin (finrank ℝ S) → ℝ :=
  fun i ↦ μ x (Module.finBasis ℝ S i)

omit [TopologicalSpace M] in
private theorem coords_apply (x : M) (i : Fin (finrank ℝ S)) :
    coords μ S x i = μ x (Module.finBasis ℝ S i) :=
  (rfl)

omit [TopologicalSpace M] in
/-- The coordinates of `μ(x)|_S` vanish exactly when `μ(x)` vanishes on `S`. -/
private theorem coords_eq_zero_iff {x : M} : coords μ S x = 0 ↔ μ x ∈ S.dualAnnihilator := by
  rw [← Submodule.dualRestrict_ker_eq_dualAnnihilator, LinearMap.mem_ker]
  refine ⟨fun h ↦ (Module.finBasis ℝ S).ext fun i ↦ congrFun h i, fun h ↦ funext fun i ↦ ?_⟩
  simpa only [coords_apply, Submodule.dualRestrict_apply, Pi.zero_apply,
    LinearMap.zero_apply] using LinearMap.congr_fun h (Module.finBasis ℝ S i)

private theorem contMDiff_coords (h : σ.IsMomentMap a μ) :
    ContMDiff I 𝓘(ℝ, Fin (finrank ℝ S) → ℝ) ∞ (coords μ S) :=
  h.contMDiff_components fun i ↦ (Module.finBasis ℝ S i : 𝔤)

/-- The derivative of the coordinates of `μ(x)|_S` is `v ↦ dμ_x(v)|_S` read in the dual basis. -/
private theorem mfderiv_coords_eq (h : σ.IsMomentMap a μ) (x : M) :
    ⇑(mfderiv I 𝓘(ℝ, Fin (finrank ℝ S) → ℝ) (coords μ S) x) =
      ⇑(Module.finBasis ℝ S).dualBasis.equivFun ∘ ⇑(S.dualRestrict ∘ₗ h.differential x) := by
  funext v i
  rw [comp_apply, Basis.dualBasis_equivFun, LinearMap.comp_apply, Submodule.dualRestrict_apply]
  exact h.mfderiv_components_apply (fun i ↦ (Module.finBasis ℝ S i : 𝔤)) x v i

private theorem isRegularPoint_coords (h : σ.IsMomentMap a μ) {x : M}
    (hx : Surjective (S.dualRestrict ∘ₗ h.differential x)) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ S) → ℝ) (coords μ S) x := by
  rw [isRegularPoint_iff, h.mfderiv_coords_eq]
  exact (EquivLike.comp_surjective _ _).2 hx

/-- On the open submanifold `U`, `0` is a regular value of the coordinates of `μ(x)|_S` as soon as
`v ↦ dμ_x(v)|_S` is surjective at the points of `U` where `μ(x)` vanishes on `S`. -/
private theorem isRegularValue_coords (h : σ.IsMomentMap a μ)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x)) :
    IsRegularValue I 𝓘(ℝ, Fin (finrank ℝ S) → ℝ) (fun x : U ↦ coords μ S x) 0 :=
  isRegularValue_iff.2 fun x hx ↦
    (h.isRegularPoint_coords (hreg x x.property (coords_eq_zero_iff.1 hx))).comp
      (isRegularPoint_subtype_val x)

variable (μ S U) in
/-- The cross-section is the level of the coordinates of `μ(x)|_S` on `U`, with the same points. -/
private def crossSectionHomeomorph :
    {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ≃ₜ {x : U // coords μ S x = 0} where
  toFun x := ⟨⟨x.val, x.property.1⟩, coords_eq_zero_iff.2 x.property.2⟩
  invFun y := ⟨y.val.val, y.val.property, coords_eq_zero_iff.1 y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [FiniteDimensional ℝ 𝔤] in
private theorem finrank_sub_finrank_coords (hn : finrank ℝ E - finrank ℝ S = n) :
    finrank ℝ E - finrank ℝ (Fin (finrank ℝ S) → ℝ) = n := by
  rwa [finrank_fin_fun]

/-! ### The atlas of a cross-section -/

section Atlas

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The regular-level atlas of the level of the coordinates of `μ(x)|_S` on `U`. -/
@[instance_reducible]
private def coordsChartedSpace (h : σ.IsMomentMap a μ)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ S = n) :
    ChartedSpace (Fin n → ℝ) {x : U // coords μ S x = 0} :=
  regularLevelChartedSpace (f := fun x : U ↦ coords μ S x)
    (fun x _ ↦ ((h.contMDiff_coords.comp contMDiff_subtypeVal) x).of_le (by simp))
    (h.isRegularValue_coords hreg) (finrank_sub_finrank_coords hn)

/-- The **atlas of a cross-section** `{x ∈ U | μ(x) ∈ S°}` of a moment map, modelled on
`Fin n → ℝ` for `n = dim M - dim S`, when `v ↦ dμ_x(v)|_S` is surjective at each of its points:
the regular-level atlas of the coordinates of `μ(x)|_S` on the open submanifold `U`, carried to
the cross-section along the identity of points. -/
@[instance_reducible]
def crossSectionChartedSpace (h : σ.IsMomentMap a μ)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ S = n) :
    ChartedSpace (Fin n → ℝ) {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  letI := h.coordsChartedSpace hreg hn
  (crossSectionHomeomorph μ S U).pullbackChartedSpace

variable (h : σ.IsMomentMap a μ)
  (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
  (hn : finrank ℝ E - finrank ℝ S = n)

private theorem isManifold_coords :
    letI := h.coordsChartedSpace hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : U // coords μ S x = 0} :=
  isManifold_regularLevel (n := n) (m := ∞) (f := fun x : U ↦ coords μ S x) (by simp)
    (fun x _ ↦ (h.contMDiff_coords.comp contMDiff_subtypeVal) x) (h.isRegularValue_coords hreg)
    (finrank_sub_finrank_coords hn)

/-- The cross-section is diffeomorphic to the level of the coordinates of `μ(x)|_S` on `U` by the
identity of points. -/
private def crossSectionDiffeomorph :
    letI := h.crossSectionChartedSpace hreg hn
    letI := h.coordsChartedSpace hreg hn
    {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
      {x : U // coords μ S x = 0} :=
  letI := h.coordsChartedSpace hreg hn
  (crossSectionHomeomorph μ S U).pullbackDiffeomorph _ _

/-- The inclusion of the cross-section is the inclusion of the level of the coordinates in `U`,
followed by the inclusion of `U`, after the identification of the two levels. -/
private theorem coe_comp_crossSectionDiffeomorph :
    letI := h.crossSectionChartedSpace hreg hn
    letI := h.coordsChartedSpace hreg hn
    (Subtype.val ∘ Subtype.val) ∘ h.crossSectionDiffeomorph hreg hn =
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) := by
  let := h.crossSectionChartedSpace hreg hn
  let := h.coordsChartedSpace hreg hn
  funext x
  rw [comp_apply, crossSectionDiffeomorph, Homeomorph.coe_pullbackDiffeomorph]
  rfl

/-- **A cross-section of a moment map is a smooth manifold** of dimension `dim M - dim S`, for the
atlas `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem isManifold_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  letI := h.coordsChartedSpace hreg hn
  letI := h.isManifold_coords hreg hn
  (crossSectionHomeomorph μ S U).pullback_isManifold _ _

/-- **A cross-section of a moment map is an embedded submanifold**: for the atlas
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, the inclusion of the cross-section
`{x ∈ U | μ(x) ∈ S°}` into `M` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I ∞
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) := by
  let := h.crossSectionChartedSpace hreg hn
  let := h.coordsChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have := h.isManifold_coords hreg hn
  rw [← h.coe_comp_crossSectionDiffeomorph hreg hn]
  exact isSmoothEmbedding_comp_diffeomorph _ <| isSmoothEmbedding_subtypeVal_comp_iff.2 <|
    isSmoothEmbedding_coe_regularLevel (m := ∞) (f := fun x : U ↦ coords μ S x) (by simp)
      (fun x _ ↦ (h.contMDiff_coords.comp contMDiff_subtypeVal) x) (h.isRegularValue_coords hreg)
      (finrank_sub_finrank_coords hn)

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
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hz := h.isRegularPoint_coords (hreg z z.property.1 z.property.2)
  -- The cross-section lies in the level `μ(x)|_S = 0`, has injective differential and has the
  -- dimension of that level, so its tangent space is the kernel of the coordinates of `μ(x)|_S`.
  have hrange := hz.range_mfderiv_eq_ker_mfderiv
    (.of_forall fun q ↦ coords_eq_zero_iff.2 q.property.2)
    ((h.isSmoothEmbedding_coe_crossSection hreg hn).isImmersion.mfderiv_injective (by simp) z)
    (by have := hz.finrank_ker_mfderiv_add_finrank; simp only [finrank_fin_fun] at this ⊢; omega)
  rw [hrange]
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe, h.mfderiv_coords_eq,
    comp_apply, LinearMap.comp_apply]
  exact (Module.finBasis ℝ S).dualBasis.equivFun.map_eq_zero_iff.trans <|
    LinearMap.mem_ker.symm.trans (SetLike.ext_iff.1 S.dualRestrict_ker_eq_dualAnnihilator _)

/-- **The tangent space of a cross-section is a symplectic complement.** Where `σ` is
nondegenerate, the tangent space of the cross-section `{x ∈ U | μ(x) ∈ S°}` at `x` is the
`σ_x`-orthogonal `(S · x)^σ` of the orbit directions of `S`. -/
theorem range_mfderiv_coe_crossSection_eq_orthogonal (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionChartedSpace hreg hn
    LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M) z).toLinearMap =
      (hσ.symplecticFormAt z).orthogonal (S.map (a.eval z)) := by
  rw [h.range_mfderiv_coe_crossSection hreg hn]
  ext v
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, h.mem_orthogonal_map_eval_iff hσ]

/-- **The torus directions are tangent to the principal cross-section.** Let `𝔤 = t + Σ P_i` be a
root-plane decomposition for an invariant form `B` and let `x` be a point of the cross-section
`{x ∈ U | μ(x) ∈ 𝔪°}`, `𝔪 = ⨆ i, P_i`, at which `μ(x)` is the covector `B p` of a point `p ∈ t` and
the cocycle of `μ` vanishes. Then the orbit directions `t · x` of `t` are tangent to the
cross-section at `x`. -/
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
        (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, P i).dualAnnihilator} → M) z).toLinearMap := by
  rw [h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ]
  exact hσ.map_eval_le_orthogonal_map_eval hcz fun H hH Z hZ ↦ by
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
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential hσ hc fun x hxU hx _ hZ hZ' ↦
        (hp x hxU hx).elim fun _ hq ↦
          hD.eq_zero_of_forall_apply_lie_eq_zero hB hq.2 hZ (hq.1 ▸ hZ')) hn
    hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, P i).dualAnnihilator} → M) :=
  h.isSymplecticSubmanifoldEmbedding_coe_crossSection hσ hc
    (fun x hxU hx _ hZ hZ' ↦ (hp x hxU hx).elim fun _ hq ↦
      hD.eq_zero_of_forall_apply_lie_eq_zero hB hq.2 hZ (hq.1 ▸ hZ')) hn

end Symplectic

end IsMomentMap

end SmoothTwoForm

end TauCeti
