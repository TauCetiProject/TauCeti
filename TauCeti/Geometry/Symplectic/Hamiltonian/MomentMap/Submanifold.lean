/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level

import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel

/-!
# Regular levels of moment maps as embedded submanifolds

Let `μ : M → 𝔤*` be a moment map of an infinitesimal action `Z ↦ Z_M` of a finite-dimensional real
Lie algebra `𝔤` on a boundaryless manifold `M` with a two-form `σ`
(`TauCeti.SmoothTwoForm.IsMomentMap`), and let `c ∈ 𝔤*` be a **regular value** of `μ`: the
differential `dμ_x` (`TauCeti.SmoothTwoForm.IsMomentMap.differential`) is surjective at every
point of the level `μ⁻¹(c)`. For a symplectic form this holds when the action is locally free
along the level (`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff`), in particular
when a Lie group acts freely
(`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_of_stabilizer_eq_bot`).

This file makes the actual level `{x : M // μ x = c}`, with its subspace topology, into an
embedded submanifold of `M` of dimension `dim M - dim 𝔤`, and identifies its tangent spaces and
the null directions of the restricted form. This is the manifold `Z` of Marsden–Weinstein–Meyer
reduction, on which the stabilizer of `c` acts and whose quotient carries the reduced form.

* `TauCeti.SmoothTwoForm.IsMomentMap.componentsLevelChartedSpace`: the shared construction. For a
  finite family `b : ι → 𝔤` and an open set `U`, the points of `U` where the components
  `x ↦ (μ x (b i))ᵢ` take a given value `w` and have a regular point form a level of those
  components on the open submanifold `U`. The dual space `𝔤*` carries no norm, so the atlas is the
  regular-level atlas `TauCeti.regularLevelChartedSpace` of the components, transported along the
  identity of points. For it the level is a smooth manifold
  (`TauCeti.SmoothTwoForm.IsMomentMap.isManifold_componentsLevel`), its inclusion is a smooth
  embedding (`TauCeti.SmoothTwoForm.IsMomentMap.isSmoothEmbedding_coe_componentsLevel`), and its
  tangent space is the kernel of the derivative of the components
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_componentsLevel`). The symplectic
  cross-sections of
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold` are built on it too.
* `TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`: the atlas of the level, modelled on
  `Fin n → ℝ` for `n = dim M - dim 𝔤`: the atlas of the shared construction for the coordinates of
  `μ` in the basis `Module.finBasis ℝ 𝔤`, on all of `M`.
* `TauCeti.SmoothTwoForm.IsMomentMap.isManifold_level` and
  `TauCeti.SmoothTwoForm.IsMomentMap.isSmoothEmbedding_coe_level`: the level is a smooth manifold
  and its inclusion `i` is a smooth embedding.
* `TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_level`: **`T_x Z = ker dμ_x`**, and
  `TauCeti.SmoothTwoForm.IsMomentMap.range_mfderiv_coe_level_eq_orthogonal`: this is the
  `σ_x`-orthogonal `(𝔤 · x)^σ` of the orbit tangent space.
* `TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback_coe_level`: where `σ` is
  nondegenerate and the cocycle of `μ` vanishes, **the kernel of `i^* σ` at `z` consists of the
  tangent vectors that `di_z` sends into `𝔤_c · z`**, the orbit directions of the stabilizer
  `𝔤_c` of `c`. This is the kernel condition for `i^* σ` to descend to the quotient of the level
  by the stabilizer (`TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq`).

For a coadjoint-equivariant moment map of a Lie group action, regularity of `c` propagates to every
point over the coadjoint orbit of `c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_surjective_of_apply_eq`), so the
regular-value hypothesis here holds at every value in that orbit.

## References

* J. Marsden, A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Reports on
  Mathematical Physics 5 (1974), 121–130.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the level `μ⁻¹(c)` in the proof of the Marsden–Weinstein–Meyer
  theorem).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Corollary 5.14 and
  Proposition 5.38 (regular level sets and their tangent spaces).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}
  {c : Module.Dual ℝ 𝔤} {n : ℕ}

/-! ### Levels of the components of a moment map on an open set -/

section ComponentsLevel

omit [FiniteDimensional ℝ 𝔤]

variable {ι : Type*} [Fintype ι] {b : ι → 𝔤} {w : ι → ℝ} {U : TopologicalSpace.Opens M}
  {p : M → Prop}

/-- A set cut out in `U` by the components of `μ` along `b` is the level of those components on the
open submanifold `U`, with the same points. -/
private def componentsLevelHomeomorph (hp : ∀ x, p x ↔ x ∈ U ∧ ∀ i, μ x (b i) = w i) :
    {x : M // p x} ≃ₜ {x : U // (fun i ↦ μ x (b i)) = w} where
  toFun x := ⟨⟨x.val, ((hp x).1 x.property).1⟩, funext ((hp x).1 x.property).2⟩
  invFun y := ⟨y.val.val, (hp y.val).2 ⟨y.val.property, congrFun y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem contMDiffAt_components_restrict (h : σ.IsMomentMap a μ) (x : U) :
    ContMDiffAt I 𝓘(ℝ, ι → ℝ) ∞ (fun x : U ↦ fun i ↦ μ x (b i)) x :=
  ((h.contMDiff_components b).comp contMDiff_subtypeVal) x

omit [IsManifold I ∞ M] in
private theorem isRegularValue_components_restrict
    (hp : ∀ x, p x ↔ x ∈ U ∧ ∀ i, μ x (b i) = w i)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x) :
    IsRegularValue I 𝓘(ℝ, ι → ℝ) (fun x : U ↦ fun i ↦ μ x (b i)) w :=
  isRegularValue_iff.2 fun x hx ↦
    (hreg x ((hp x).2 ⟨x.property, congrFun hx⟩)).comp (isRegularPoint_subtype_val x)

private theorem finrank_sub_finrank_components (hn : finrank ℝ E - Fintype.card ι = n) :
    finrank ℝ E - finrank ℝ (ι → ℝ) = n := by
  rwa [finrank_fintype_fun_eq_card]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The regular-level atlas of the level of the components of `μ` along `b` on `U`. -/
@[instance_reducible]
private def componentsLevelOpensChartedSpace (h : σ.IsMomentMap a μ)
    (hp : ∀ x, p x ↔ x ∈ U ∧ ∀ i, μ x (b i) = w i)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x)
    (hn : finrank ℝ E - Fintype.card ι = n) :
    ChartedSpace (Fin n → ℝ) {x : U // (fun i ↦ μ x (b i)) = w} :=
  regularLevelChartedSpace (f := fun x : U ↦ fun i ↦ μ x (b i))
    (fun x _ ↦ (h.contMDiffAt_components_restrict x).of_le (by simp))
    (isRegularValue_components_restrict hp hreg) (finrank_sub_finrank_components hn)

/-- The **atlas of a level of the components of a moment map** on an open set. Let `b : ι → 𝔤` be
a finite family, `U` an open subset of `M` and `p` a predicate cutting out the points `x ∈ U` with
`μ x (b i) = w i` for every `i`, at which the components `x ↦ (μ x (b i))ᵢ` have a regular point.
This is the regular-level atlas `TauCeti.regularLevelChartedSpace` of those components on the open
submanifold `U`, carried to `{x : M // p x}` along the identity of points, and modelled on
`Fin n → ℝ` for `n = dim M - #ι`. -/
@[instance_reducible]
def componentsLevelChartedSpace (h : σ.IsMomentMap a μ)
    (hp : ∀ x, p x ↔ x ∈ U ∧ ∀ i, μ x (b i) = w i)
    (hreg : ∀ x, p x → IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x)
    (hn : finrank ℝ E - Fintype.card ι = n) :
    ChartedSpace (Fin n → ℝ) {x : M // p x} :=
  letI := h.componentsLevelOpensChartedSpace hp hreg hn
  (componentsLevelHomeomorph hp).pullbackChartedSpace

variable (h : σ.IsMomentMap a μ) (hp : ∀ x, p x ↔ x ∈ U ∧ ∀ i, μ x (b i) = w i)
  (hreg : ∀ x, p x → IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) x)
  (hn : finrank ℝ E - Fintype.card ι = n)

private theorem isManifold_componentsLevelOpens :
    letI := h.componentsLevelOpensChartedSpace hp hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : U // (fun i ↦ μ x (b i)) = w} :=
  isManifold_regularLevel (n := n) (m := ∞) (f := fun x : U ↦ fun i ↦ μ x (b i)) (by simp)
    (fun x _ ↦ h.contMDiffAt_components_restrict x) (isRegularValue_components_restrict hp hreg)
    (finrank_sub_finrank_components hn)

/-- The level of the components of `μ` on `U` is diffeomorphic to `{x : M // p x}` by the identity
of points. -/
private def componentsLevelDiffeomorph :
    letI := h.componentsLevelChartedSpace hp hreg hn
    letI := h.componentsLevelOpensChartedSpace hp hreg hn
    {x : M // p x} ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ {x : U // (fun i ↦ μ x (b i)) = w} :=
  letI := h.componentsLevelOpensChartedSpace hp hreg hn
  (componentsLevelHomeomorph hp).pullbackDiffeomorph _ _

/-- The inclusion of `{x : M // p x}` is the inclusion of the level of the components in `U`,
followed by the inclusion of `U`, after the identification of the two levels. -/
private theorem coe_comp_componentsLevelDiffeomorph :
    letI := h.componentsLevelChartedSpace hp hreg hn
    letI := h.componentsLevelOpensChartedSpace hp hreg hn
    (Subtype.val ∘ Subtype.val) ∘ h.componentsLevelDiffeomorph hp hreg hn =
      (Subtype.val : {x : M // p x} → M) := by
  let := h.componentsLevelChartedSpace hp hreg hn
  let := h.componentsLevelOpensChartedSpace hp hreg hn
  funext x
  rw [Function.comp_apply, componentsLevelDiffeomorph, Homeomorph.coe_pullbackDiffeomorph]
  rfl

/-- **A level of the components of a moment map is a smooth manifold** of dimension `dim M - #ι`,
for the atlas `TauCeti.SmoothTwoForm.IsMomentMap.componentsLevelChartedSpace`. -/
theorem isManifold_componentsLevel :
    letI := h.componentsLevelChartedSpace hp hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // p x} :=
  letI := h.componentsLevelOpensChartedSpace hp hreg hn
  letI := h.isManifold_componentsLevelOpens hp hreg hn
  (componentsLevelHomeomorph hp).pullback_isManifold _ _

/-- **A level of the components of a moment map is an embedded submanifold**: for the atlas
`TauCeti.SmoothTwoForm.IsMomentMap.componentsLevelChartedSpace`, the inclusion of `{x : M // p x}`
into `M` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_componentsLevel :
    letI := h.componentsLevelChartedSpace hp hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // p x} → M) := by
  let := h.componentsLevelChartedSpace hp hreg hn
  let := h.componentsLevelOpensChartedSpace hp hreg hn
  have := h.isManifold_componentsLevel hp hreg hn
  have := h.isManifold_componentsLevelOpens hp hreg hn
  rw [← h.coe_comp_componentsLevelDiffeomorph hp hreg hn]
  exact isSmoothEmbedding_comp_diffeomorph _ <| isSmoothEmbedding_subtypeVal_comp_iff.2 <|
    isSmoothEmbedding_coe_regularLevel (m := ∞) (f := fun x : U ↦ fun i ↦ μ x (b i)) (by simp)
      (fun x _ ↦ h.contMDiffAt_components_restrict x) (isRegularValue_components_restrict hp hreg)
      (finrank_sub_finrank_components hn)

/-- The inclusion of a level of the components of a moment map is smooth. -/
theorem contMDiff_coe_componentsLevel :
    letI := h.componentsLevelChartedSpace hp hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // p x} → M) :=
  letI := h.componentsLevelChartedSpace hp hreg hn
  (h.isSmoothEmbedding_coe_componentsLevel hp hreg hn).contMDiff

/-- **The tangent space of a level of the components of a moment map.** At a point `z` of
`{x : M // p x}`, the differential of the inclusion has range the kernel of the derivative of the
components `x ↦ (μ x (b i))ᵢ`, that is, the tangent vectors `v` with `dμ_z(v)(b i) = 0` for every
`i` (`TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_components_apply`). -/
theorem range_mfderiv_coe_componentsLevel (z : {x : M // p x}) :
    letI := h.componentsLevelChartedSpace hp hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // p x} → M) z).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, ι → ℝ) (fun y i ↦ μ y (b i)) z).toLinearMap := by
  let := h.componentsLevelChartedSpace hp hreg hn
  have := h.isManifold_componentsLevel hp hreg hn
  have hz := hreg z z.property
  -- `{x : M // p x}` lies in the level of the components, has injective differential and has the
  -- dimension of that level, so its tangent space is the kernel of the components.
  exact hz.range_mfderiv_eq_ker_mfderiv (.of_forall fun q ↦ funext ((hp q).1 q.property).2)
    ((h.isSmoothEmbedding_coe_componentsLevel hp hreg hn).isImmersion.mfderiv_injective
      (by simp) z)
    (by
      have := hz.finrank_ker_mfderiv_add_finrank
      simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at this ⊢
      omega)

end ComponentsLevel

/-! ### The atlas of a regular level -/

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A functional is determined by its coordinates in a basis. -/
private theorem eq_iff_forall_finBasis {x : M} :
    μ x = c ↔ x ∈ (⊤ : TopologicalSpace.Opens M) ∧
      ∀ i, μ x (Module.finBasis ℝ 𝔤 i) = c (Module.finBasis ℝ 𝔤 i) :=
  ⟨fun h ↦ ⟨trivial, fun _ ↦ by rw [h]⟩, fun h ↦ (Module.finBasis ℝ 𝔤).ext h.2⟩

private theorem isRegularPoint_components_finBasis (h : σ.IsMomentMap a μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x)) (x : M) (hx : μ x = c) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ 𝔤) → ℝ) (fun y i ↦ μ y (Module.finBasis ℝ 𝔤 i)) x :=
  (h.isRegularPoint_components_iff _).2 (hreg x hx)

omit [FiniteDimensional ℝ 𝔤] in
private theorem finrank_sub_card_fin (hn : finrank ℝ E - finrank ℝ 𝔤 = n) :
    finrank ℝ E - Fintype.card (Fin (finrank ℝ 𝔤)) = n := by
  rwa [Fintype.card_fin]

/-- The derivative of the coordinates of `μ` in a basis has the kernel of `dμ_x`. -/
private theorem ker_mfderiv_components_finBasis (h : σ.IsMomentMap a μ) (x : M) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, Fin (finrank ℝ 𝔤) → ℝ)
        (fun y i ↦ μ y (Module.finBasis ℝ 𝔤 i)) x).toLinearMap =
      LinearMap.ker (h.differential x) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv ↦ (Module.finBasis ℝ 𝔤).ext fun i ↦ ?_, fun hv ↦ funext fun i ↦ ?_⟩
  · exact (h.mfderiv_components_apply _ x v i).symm.trans (congrFun hv i)
  · rw [h.mfderiv_components_apply, hv, LinearMap.zero_apply]
    rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The **atlas of a regular level** `μ⁻¹(c)` of a moment map, modelled on `Fin n → ℝ` for
`n = dim M - dim 𝔤`: the atlas `TauCeti.SmoothTwoForm.IsMomentMap.componentsLevelChartedSpace` of
the level of the coordinates of `μ` in the basis `Module.finBasis ℝ 𝔤`, on all of `M`. -/
@[instance_reducible]
def levelChartedSpace (h : σ.IsMomentMap a μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
    (hn : finrank ℝ E - finrank ℝ 𝔤 = n) :
    ChartedSpace (Fin n → ℝ) {x : M // μ x = c} :=
  h.componentsLevelChartedSpace (fun _ ↦ eq_iff_forall_finBasis)
    (h.isRegularPoint_components_finBasis hreg) (finrank_sub_card_fin hn)

variable (h : σ.IsMomentMap a μ) (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E - finrank ℝ 𝔤 = n)

/-- **A regular level of a moment map is a smooth manifold** of dimension `dim M - dim 𝔤`, for the
atlas `TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`. -/
theorem isManifold_level :
    letI := h.levelChartedSpace hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // μ x = c} :=
  h.isManifold_componentsLevel (fun _ ↦ eq_iff_forall_finBasis)
    (h.isRegularPoint_components_finBasis hreg) (finrank_sub_card_fin hn)

/-- **A regular level of a moment map is an embedded submanifold**: for the atlas
`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`, the inclusion `μ⁻¹(c) → M` is a smooth
embedding. -/
theorem isSmoothEmbedding_coe_level :
    letI := h.levelChartedSpace hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // μ x = c} → M) :=
  h.isSmoothEmbedding_coe_componentsLevel (fun _ ↦ eq_iff_forall_finBasis)
    (h.isRegularPoint_components_finBasis hreg) (finrank_sub_card_fin hn)

/-- The inclusion of a regular level of a moment map is smooth. -/
theorem contMDiff_coe_level :
    letI := h.levelChartedSpace hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ (Subtype.val : {x : M // μ x = c} → M) :=
  letI := h.levelChartedSpace hreg hn
  (h.isSmoothEmbedding_coe_level hreg hn).contMDiff

/-- **The tangent space of a regular level of a moment map is the kernel of `dμ`.** At a point `z`
of a regular level `μ⁻¹(c)`, the differential of the inclusion has range `ker dμ_z`. -/
theorem range_mfderiv_coe_level (z : {x : M // μ x = c}) :
    letI := h.levelChartedSpace hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap =
      LinearMap.ker (h.differential z) :=
  (h.range_mfderiv_coe_componentsLevel (fun _ ↦ eq_iff_forall_finBasis)
    (h.isRegularPoint_components_finBasis hreg) (finrank_sub_card_fin hn) z).trans
    (h.ker_mfderiv_components_finBasis z)

/-- **The tangent space of a regular level is the symplectic complement of the orbit.** At a point
`z` of a regular level `μ⁻¹(c)`, the differential of the inclusion has range the `σ_z`-orthogonal
`(𝔤 · z)^σ` of the orbit tangent space. -/
theorem range_mfderiv_coe_level_eq_orthogonal (z : {x : M // μ x = c}) :
    letI := h.levelChartedSpace hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap =
      (σ.bilinFormAt z).orthogonal (a.orbitTangent z) := by
  rw [h.range_mfderiv_coe_level hreg hn, h.ker_differential]

/-- **The null directions of the form restricted to a regular level.** At a point `z` of a regular
level `μ⁻¹(c)` where `σ` is nondegenerate and the cocycle of `μ` vanishes, the kernel of the
pulled-back form `i^* σ` consists of the tangent vectors that the differential of the inclusion
`i` sends into the orbit tangent space `𝔤_c · z` of the stabilizer `𝔤_c` of `c`. -/
theorem ker_bilinFormAt_mpullback_coe_level (z : {x : M // μ x = c})
    (hσz : (σ.bilinFormAt z).Nondegenerate) (hcz : σ.momentCocycle a μ z = 0) :
    letI := h.levelChartedSpace hreg hn
    letI := h.isManifold_level hreg hn
    LinearMap.ker ((SmoothForm.mpullback Subtype.val (h.contMDiff_coe_level hreg hn) σ).bilinFormAt
        z) =
      ((lieAnnihilator ℝ 𝔤 c).toSubmodule.map (a.eval z)).comap
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : {x : M // μ x = c} → M) z).toLinearMap := by
  let := h.levelChartedSpace hreg hn
  have := h.isManifold_level hreg hn
  rw [h.ker_bilinFormAt_mpullback (h.contMDiff_coe_level hreg hn) hσz hcz
    (h.range_mfderiv_coe_level hreg hn z), z.property]

end IsMomentMap

end SmoothTwoForm

end TauCeti
