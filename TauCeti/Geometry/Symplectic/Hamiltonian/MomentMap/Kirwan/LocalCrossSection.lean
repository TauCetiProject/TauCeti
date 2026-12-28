/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.MinimallyDegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Saturation
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection

/-!
# Local convexity and minimal degeneracy are read on the cross-section at the chamber value

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i`. Fix `X ∈ t` at which no root vanishes, with
closed Weyl chamber `C`. Let `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ`
and a coadjoint-equivariant moment map `μ`, with chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`).

Kirwan's convexity theorem is local-to-global: it needs, near every point `x` of `M`, a convexity
chart of `μ₊` (`TauCeti.IsConvexChart`), and the local cone at `μ₊ x` of the image under `μ₊` of
small neighbourhoods of `x`. Over the open chamber these are known
(`TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_chamberMap`). This file reduces them, at
every point and in particular at points over the walls of `C`, to the symplectic cross-section at
the chamber value. Put `p = μ₊ x ∈ C` and let

`Y_p = {y ∈ M | μ(y) ∈ 𝔪_p°, the Kirillov form of μ(y) is nondegenerate on 𝔪_p}`

be the cross-section along the image `𝔪_p` of `ad p`, a Hamiltonian space of the coadjoint
stabilizer `G_p` of `B p`. Some translate `z = g • x` has `μ(z) = B p` and lies in `Y_p`. For
every `G`-invariant map `f` on `M`, such as `μ₊`:

* **The local image is that of the cross-section.** `f` maps the neighbourhoods of `x` in `M` and
  the neighbourhoods of `z` in `Y_p` to the same filter
  (`TauCeti.IsRootPlaneDecomposition.exists_map_nhds_eq_map_coe_crossSection_range_ad`). So the
  image under `μ₊` of small neighbourhoods of `x` (its local cone at `μ₊ x`) is that of the
  restriction of `μ₊` to `Y_p` near `z`.
* **Convexity charts come from the cross-section.** If the restriction of `f` to `Y_p` has a
  convexity chart around every translate `z` of `x` in `Y_p` with `μ(z) = B p`, then `x` lies in a
  convexity chart of `f` (`exists_isConvexChart_of_forall_isConvexChart_coe_crossSection`, in the
  namespace `TauCeti.IsRootPlaneDecomposition`).
* **Minimal degeneracy is read on the cross-section.** For `f` real-valued and `C²` at `x`, `f` is
  minimally degenerate at `x` (`TauCeti.IsMinimallyDegenerateAt`) exactly when its restriction to
  `Y_p` is minimally degenerate at `z`
  (`exists_isMinimallyDegenerateAt_iff_coe_crossSection`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`). This is how Kirwan reduces the minimal degeneracy of the
  norm square of `μ` at a critical point with noncentral value to the case of a value fixed by
  the acting group.

When `p` lies in the open chamber, `G_p = T` and `Y_p` is a Hamiltonian torus space. When `p` lies
on a wall, `G_p` is a nonabelian compact connected group. Since `μ` vanishes on `𝔪_p` along `Y_p`,
the points `z` with `μ(z) = B p` are those at which the moment map of `Y_p` for `G_p` takes the
value `B p` restricted to the Lie algebra of `G_p`, a value fixed by `G_p`. So local convexity of
`μ₊` at the walls is reduced to local convexity at a value of a moment map fixed by the whole
group.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `exists_smul_mem_crossSection_range_ad_chamberMap`: every orbit meets the cross-section at the
  chamber value in a point `z` with `μ(z) = B (μ₊ x)`.
* `exists_map_nhds_eq_map_coe_crossSection_range_ad`: an invariant map has the same image filter
  at `x` in `M` as at such a `z` in the cross-section.
* `exists_isConvexChart_of_forall_isConvexChart_coe_crossSection`: convexity charts of the
  restriction of an invariant map to the cross-section give a convexity chart at `x`.
* `exists_isMinimallyDegenerateAt_iff_coe_crossSection`: an invariant function, `C²` at `x`, is
  minimally degenerate at `x` exactly when its restriction to the cross-section is at such a
  translate `z = g • x`.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §10 (minimal degeneracy of the norm square).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber and local convexity).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ)
  (hσ : σ.IsNondegenerate)

include hD hT hB hsep hF ht hX in
omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- **Every orbit meets the cross-section at its chamber value.** For every `x ∈ M` some translate
`g • x` has `μ(g • x) = B (μ₊ x)` and lies in the symplectic cross-section `Y_{μ₊ x}` along the
image of `ad (μ₊ x)`. -/
theorem exists_smul_mem_crossSection_range_ad_chamberMap (x : M) :
    ∃ g : G, μ (g • x) = B (hD.chamberMap hT hB hsep hF ht hX μ x : t) ∧
      g • x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
        (hD.chamberMap hT hB hsep hF ht hX μ x : t))) ∧
      μ (g • x) ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
        (hD.chamberMap hT hB hsep hF ht hX μ x : t))).dualAnnihilator := by
  obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul x
  exact ⟨g, hg, h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    hD (lieInvariant_of_isInvariantForm_adjointRepresentation hB) (fun _ hi ↦ hi) hg⟩

include hD hT hB hsep hF ht hX hσ in
/-- **The local image of an invariant map is read on the cross-section at the chamber value.**
Let `f` be a `G`-invariant map on `M` and `x ∈ M`. There is a point `z` of the symplectic
cross-section `Y_{μ₊ x}` along the image of `ad (μ₊ x)`, with `μ(z) = B (μ₊ x)`, such that `f` maps
the neighbourhood filter of `x` in `M` and that of `z` in `Y_{μ₊ x}` to the same filter. -/
theorem exists_map_nhds_eq_map_coe_crossSection_range_ad {Z : Type*} {f : M → Z}
    (hf : ∀ (g : G) y, f (g • y) = f y) (x : M) :
    ∃ z : {y : M //
        y ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))) ∧
        μ y ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))).dualAnnihilator},
      μ z = B (hD.chamberMap hT hB hsep hF ht hX μ x : t) ∧
        map f (𝓝 x) = map (f ∘ Subtype.val) (𝓝 z) := by
  have : ContinuousConstSMul G M :=
    (ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞).continuousConstSMul
  obtain ⟨g, hg, hmem⟩ :=
    hD.exists_smul_mem_crossSection_range_ad_chamberMap hT hB hsep hF ht hX h x
  refine ⟨⟨g • x, hmem⟩, hg, ?_⟩
  rw [← h.map_nhds_eq_map_coe_crossSection_range_ad hσ hB hsep _ hf ⟨g • x, hmem⟩]
  -- `y ↦ g • y` carries the neighbourhoods of `x` to those of `g • x`, and `f` is invariant.
  have hg : map (g • ·) (𝓝 x) = 𝓝 (g • x) := (Homeomorph.smul g).map_nhds_eq x
  rw [Subtype.coe_mk, ← hg, Filter.map_map]
  exact congrArg (map · (𝓝 x)) (funext fun y ↦ (hf g y).symm)

include hD hT hB hsep hF ht hX hσ in
/-- **Convexity charts of an invariant map come from the cross-section at the chamber value.** Let
`f` be a `G`-invariant map from `M` to a real normed space and `x ∈ M`. If the restriction of `f`
to the symplectic cross-section `Y_{μ₊ x}` along the image of `ad (μ₊ x)` has a convexity chart
around every translate `z = g • x` in `Y_{μ₊ x}` with `μ(z) = B (μ₊ x)`, then `x` lies in a
convexity chart of `f`. -/
theorem exists_isConvexChart_of_forall_isConvexChart_coe_crossSection
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : ∀ (g : G) y, f (g • y) = f y) (x : M)
    (hloc : ∀ z : {y : M //
        y ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))) ∧
        μ y ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))).dualAnnihilator},
      (∃ g : G, (z : M) = g • x) → μ z = B (hD.chamberMap hT hB hsep hF ht hX μ x : t) →
        ∃ W, z ∈ W ∧ IsConvexChart (f ∘ Subtype.val) W) :
    ∃ U, x ∈ U ∧ IsConvexChart f U := by
  obtain ⟨g, hg, hmem⟩ :=
    hD.exists_smul_mem_crossSection_range_ad_chamberMap hT hB hsep hF ht hX h x
  obtain ⟨W, hzW, hW⟩ := hloc ⟨g • x, hmem⟩ ⟨g, rfl⟩ hg
  exact ⟨_, mem_univ_smul_iff.mpr ⟨g, mem_image_of_mem Subtype.val hzW⟩,
    h.isConvexChart_univ_smul_image_coe_crossSection_range_ad hσ hB hsep _ hf hW⟩

omit [T2Space M] in
include hD hT hB hsep hF ht hX hσ in
/-- **Minimal degeneracy is read on the cross-section at the chamber value.** Let `f` be a
`G`-invariant function on `M` and `x ∈ M` a point at which `f` is `C²`. There is a translate
`z = g • x` lying in the symplectic cross-section `Y_{μ₊ x}` along the image of `ad (μ₊ x)`, with
`μ(z) = B (μ₊ x)`, such that `f` is minimally degenerate at `x` exactly when its restriction to
`Y_{μ₊ x}` is minimally degenerate at `z`. -/
theorem exists_isMinimallyDegenerateAt_iff_coe_crossSection {f : M → ℝ}
    (x : M) (hf : ContMDiffAt I' 𝓘(ℝ) 2 f x) (hfG : ∀ (g : G) y, f (g • y) = f y) {n : ℕ}
    (hn : finrank ℝ E' - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
      (hD.chamberMap hT hB hsep hF ht hX μ x : t))) = n) :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    ∃ z : {y : M //
        y ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))) ∧
        μ y ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          (hD.chamberMap hT hB hsep hF ht hX μ x : t))).dualAnnihilator},
      (∃ g : G, (z : M) = g • x) ∧ μ z = B (hD.chamberMap hT hB hsep hF ht hX μ x : t) ∧
        (IsMinimallyDegenerateAt I' f x ↔
          IsMinimallyDegenerateAt 𝓘(ℝ, Fin n → ℝ) (f ∘ Subtype.val) z) := by
  let _ := h.crossSectionChartedSpace
    (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
  obtain ⟨g, hg, hmem⟩ :=
    hD.exists_smul_mem_crossSection_range_ad_chamberMap hT hB hsep hF ht hX h x
  refine ⟨⟨g • x, hmem⟩, ⟨g, rfl⟩, hg, ?_⟩
  -- Translating by `g` carries `x` to the point `g • x` of the cross-section and preserves `f`.
  have : ContMDiffConstSMul I' ∞ G M := ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g⟩
  -- Since `f` is invariant, `f = f ∘ (g⁻¹ • ·)` is `C²` at `g • x`.
  have hfgx : ContMDiffAt I' 𝓘(ℝ) 2 f (g • x) := by
    have := (inv_smul_smul g x ▸ hf).comp (g • x)
      ((ContMDiffConstSMul.contMDiff_const_smul (I := I') (n := ∞) g⁻¹).of_le
        (by simp)).contMDiffAt
    simpa [Function.comp_def, hfG] using this
  have hx : IsMinimallyDegenerateAt I' f x ↔ IsMinimallyDegenerateAt I' f (g • x) := by
    have hfg : f ∘ Diffeomorph.constSmul I' ∞ g = f := funext fun y ↦ by simp [hfG]
    have := (Diffeomorph.constSmul I' ∞ g).isMinimallyDegenerateAt_comp_iff (x := x)
      (by simpa using hfgx)
    rwa [hfg, Diffeomorph.constSmul_apply] at this
  exact hx.trans (h.isMinimallyDegenerateAt_coe_crossSection_iff hσ _ hn ⟨g • x, hmem⟩
    ((SmoothTwoForm.IsMomentMap.mem_kirillovOpens _).1 hmem.1) hfG hfgx).symm

end TauCeti.IsRootPlaneDecomposition
