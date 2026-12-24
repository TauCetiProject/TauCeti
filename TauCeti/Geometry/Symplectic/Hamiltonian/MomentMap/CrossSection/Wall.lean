/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Symplectic cross-sections at the walls of a Weyl chamber

Let `μ : M → 𝔤*` be a moment map of an infinitesimal action `Z ↦ Z_M` of a finite-dimensional real
Lie algebra `𝔤` on a manifold `M` with a nondegenerate two-form `σ`, and let `𝔤 = t + Σ P_i` be a
root-plane decomposition (`TauCeti.IsRootPlaneDecomposition`) for an invariant form `B`, with roots
`α_i`, as for a maximal torus of a compact Lie group. The principal cross-section, over the interior
of a Weyl chamber, is the cross-section of `μ` along the sum `𝔪 = ⨆ i, P_i` of all root planes
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). Kirwan's convexity theorem also needs cross-sections at the
points `p ∈ t` on the walls of the chamber, where some roots vanish. This file constructs them,
following Guillemin–Sternberg.

**The Kirillov locus.** For a subspace `S` of `𝔤`, the points `x` at which the Kirillov form
`(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` (`Module.Dual.kirillovForm`) is nondegenerate on `S` form an open set
(`TauCeti.SmoothTwoForm.IsMomentMap.kirillovOpens`), since the entries of its Gram matrix in a
basis of `S` are components of `μ` (`TauCeti.isOpen_setOf_nondegenerate`). The cross-section
`{x | x ∈ kirillovOpens S, μ(x) ∈ S°}` is therefore an embedded symplectic submanifold of dimension
`dim M - dim S` as soon as the cocycle of `μ` vanishes along it
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), with no further hypothesis: it is the largest open part of
the level `μ⁻¹(S°)` along which the symplectic cross-section theorem applies.

**The cross-section at a point of `t`.** Take `p ∈ t` and let
`𝔪_p = ⨆ {P_i | α_i(p) ≠ 0}` be the sum of the planes moved by `p`, which is the image of `ad p`
(`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`), the tangent space of the adjoint orbit of
`p`. The **symplectic cross-section at `p`** is

`Y_p = {x ∈ M | μ(x) ∈ 𝔪_p°, the Kirillov form of μ(x) is nondegenerate on 𝔪_p}`.

* **It contains the fibres over the open star of `p`.** If `μ(x) = B q` for a point `q ∈ t` with
  `α_i(q) ≠ 0` whenever `α_i(p) ≠ 0`, in particular for every `q` in the open star of `p` (the
  open faces of the chamber whose closure contains `p`), then `x ∈ Y_p`
  (`TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`,
  and `mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq` with `𝔪_p` written as
  the image of `ad p`): `B q` vanishes on `𝔪_p`
  (`TauCeti.IsRootPlaneDecomposition.apply_mem_dualAnnihilator_biSup`), and its Kirillov form is
  nondegenerate on the planes of the roots not vanishing at `q`
  (`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup`). In
  particular `Y_p` contains `μ⁻¹(B p)`.
* **It is a symplectic submanifold** of dimension `dim M - dim 𝔪_p`, when the cocycle of `μ`
  vanishes along it, as it does for a coadjoint-equivariant moment map.
* **It is infinitesimally invariant under the centralizer of `p`.** At every point of a
  cross-section of `μ` along `𝔪_p = ⁅p, 𝔤⁆` where the cocycle of `μ` vanishes, the orbit
  directions of `𝔤_p = ker (ad p)` are tangent to the cross-section
  (`TauCeti.SmoothTwoForm.IsMomentMap.map_eval_ker_ad_le_range_mfderiv_coe_crossSection`, stated
  for the image of `ad p` of any `p ∈ 𝔤`): `𝔤_p` preserves the image of `ad p`
  (`TauCeti.LieAlgebra.lie_mem_range_ad_of_lie_eq_zero`), so the Kirillov form of
  `μ(x) ∈ 𝔪_p°` pairs `𝔤_p` with `𝔪_p` to zero. So the infinitesimal action of
  `𝔤_p` is tangent to `Y_p`, on which `μ` takes values in the covectors vanishing on `𝔪_p`.

**Isotropy from constant components.** At a point `z` of the cross-section
`Y = {x ∈ kirillovOpens S | μ(x) ∈ S°}` where the cocycle of `μ` vanishes, the orbit directions of
`S` and the tangent space of `Y` span `T_z M`. So if `ζ` lies in the coadjoint stabilizer of `μ(z)`
and the component `μ_ζ` is constant on `Y` near `z`, then `dμ_z(·) ζ = σ(ζ_M z, ·)` vanishes, and
`ζ_M z = 0` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_of_eventually_apply_eq`).

For a regular `p`, `𝔪_p` is the sum of all root planes, and `Y_p` contains the principal
cross-section `μ⁻¹(B(C°))` over the open chamber `C°`. The group-level comparison for the fibres
of `Y_p` over the open star of `p` is
`TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`: if `μ(y) = B q` for a
point `q` of the closed chamber in the open star of `p`, and an element `g` of `G` carries `y` to a
point with `μ(g • y) = B q'` for `q'` in the closed chamber, then `g` fixes `B p`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsMomentMap.kirillovOpens`: the open set of points at which the Kirillov
  form of `μ` is nondegenerate on a subspace.

## Main results

* `isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: the cross-section of `μ` along `S` in its Kirillov locus is
  a symplectic submanifold.
* `TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_of_eventually_apply_eq`: a generator in the
  coadjoint stabilizer whose component of `μ` is constant along the cross-section vanishes.
* `TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`:
  the cross-section at `p` contains the fibres of `μ` over the open star of `p`.
* `mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`: the same for the cross-section along the image of `ad p`.
* `TauCeti.SmoothTwoForm.IsMomentMap.map_eval_ker_ad_le_range_mfderiv_coe_crossSection`: the orbit
  directions of the centralizer of `p` are tangent to the cross-sections along the image of
  `ad p`.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber).
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {S : Submodule ℝ 𝔤} {n : ℕ}

/-! ### The Kirillov locus of a subspace -/

/-- The **Kirillov locus** of a moment map `μ` along a subspace `S` of `𝔤`: the open set of
points `x` at which the Kirillov form `(Z, Z') ↦ μ(x) ⁅Z, Z'⁆` is nondegenerate on `S`. -/
def kirillovOpens (h : σ.IsMomentMap a μ) (S : Submodule ℝ 𝔤) : TopologicalSpace.Opens M where
  carrier := {x | ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0}
  is_open' := by
    -- The condition is the nondegeneracy of the restriction to `S` of the alternating Kirillov
    -- form of `μ x`, whose Gram matrix has continuous entries.
    convert isOpen_setOf_nondegenerate (B := fun x ↦ (μ x).kirillovForm.restrict S)
      fun Z Z' ↦ by simpa using (h.contMDiff ⁅(Z : 𝔤), (Z' : 𝔤)⁆).continuous using 1
    ext x
    have hrefl : ((μ x).kirillovForm.restrict S).IsRefl :=
      LinearMap.IsAlt.isRefl fun Z ↦ by simp
    refine Iff.trans ?_ hrefl.nondegenerate_iff_separatingLeft.symm
    exact ⟨fun h Z hZ ↦ Subtype.ext (h Z Z.property fun Z' hZ' ↦ by simpa using hZ ⟨Z', hZ'⟩),
      fun h Z hZ hZ' ↦ congrArg Subtype.val (h ⟨Z, hZ⟩ fun Z' ↦ by simpa using hZ' Z' Z'.property)⟩

/-- A point lies in the Kirillov locus along `S` exactly when the Kirillov form of `μ(x)` is
nondegenerate on `S`. -/
@[simp]
theorem mem_kirillovOpens (h : σ.IsMomentMap a μ) {x : M} :
    x ∈ h.kirillovOpens S ↔ ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0 :=
  Iff.rfl

/-- **The symplectic cross-section along a subspace.** Suppose `σ` is nondegenerate, and the cocycle
of `μ` vanishes at every point `x` of the Kirillov locus along `S` with `μ(x) ∈ S°`, as it does for
a coadjoint-equivariant moment map. Then the cross-section `{x ∈ kirillovOpens S | μ(x) ∈ S°}`,
with the atlas `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, is an embedded
symplectic submanifold of `M` of dimension `dim M - dim S`. -/
theorem isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens [FiniteDimensional ℝ E]
    [I.Boundaryless] (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (hc : ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator → σ.momentCocycle a μ x = 0)
    (hn : finrank ℝ E - finrank ℝ S = n) :
    letI := h.crossSectionChartedSpace (h.forall_surjective_dualRestrict_comp_differential hσ hc
      fun _ hx _ ↦ h.mem_kirillovOpens.1 hx) hn
    hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} → M) :=
  h.isSymplecticSubmanifoldEmbedding_coe_crossSection hσ hc
    (fun _ hx _ ↦ h.mem_kirillovOpens.1 hx) hn

/-! ### Isotropy from components constant along the cross-section -/

/-- **A component constant along the cross-section has a vanishing generator.** Suppose `σ` is
nondegenerate and the cocycle of `μ` vanishes along the cross-section
`Y = {x ∈ kirillovOpens S | μ(x) ∈ S°}`. Let `z ∈ Y` and let `ζ` lie in the coadjoint stabilizer
`𝔤_{μ(z)}` of `μ(z)`. If the component `μ_ζ` is constant on `Y` near `z`, then `ζ` lies in the
isotropy algebra of `z`: `ζ_M(z) = 0`.

The differential `dμ_z(v) ζ = σ(ζ_M z, v)` vanishes on the orbit directions `θ_M z`, where it is
`μ(z) ⁅ζ, θ⁆ = 0`, and on the tangent space of `Y`, along which `μ_ζ` is constant. These two spaces
span `T_z M`, since the orbit directions of `S` are a complement of `T_z Y`, so `ζ_M z = 0` by
nondegeneracy. Lerman, Meinrenken, Tolman and Woodward use this on the cross-section over the
principal face of the Weyl chamber, where `μ` takes values fixed by the coadjoint stabilizer of
the face. -/
theorem mem_isotropy_of_eventually_apply_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (hc : ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator → σ.momentCocycle a μ x = 0)
    {z : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator}} {ζ : 𝔤}
    (hζ : ζ ∈ lieAnnihilator ℝ 𝔤 (μ z)) (hconst : ∀ᶠ y in 𝓝 z, μ (Subtype.val y) ζ = μ z ζ) :
    ζ ∈ a.isotropy z := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential hσ hc
    fun _ hx _ ↦ h.mem_kirillovOpens.1 hx
  let := h.crossSectionChartedSpace hreg (n := finrank ℝ E - finrank ℝ S) rfl
  have := h.isManifold_crossSection hreg (n := finrank ℝ E - finrank ℝ S) rfl
  have hcz := hc z z.property.1 z.property.2
  have hdiff (v : TangentSpace I (z : M)) : h.differential z v ζ = 0 := by
    have hv : v ∈ S.map (a.eval z) ⊔ (hσ.symplecticFormAt z).orthogonal (S.map (a.eval z)) :=
      (hσ.isCompl_map_eval hcz (h.mem_kirillovOpens.1 z.property.1)).sup_eq_top ▸
        Submodule.mem_top
    obtain ⟨-, ⟨θ, -, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
    rw [← h.range_mfderiv_coe_crossSection_eq_orthogonal hreg rfl hσ z] at hu
    obtain ⟨u, rfl⟩ := hu
    -- Along the orbit directions, `dμ_z(θ_M z) ζ = ⁅θ, μ(z)⁆ ζ = μ(z) ⁅ζ, θ⁆ = 0`.
    have horb : h.differential z (a.eval z θ) ζ = 0 := by
      rw [InfinitesimalAction.eval_apply, h.differential_apply_of_momentCocycle_eq_zero hcz,
        Module.Dual.lie_apply_eq_apply_lie, ← lie_skew, map_neg,
        ← Module.Dual.lie_apply_eq_apply_lie, (mem_lieAnnihilator ℝ 𝔤).1 hζ, LinearMap.zero_apply,
        neg_zero]
    -- Along `Y`, the component `μ_ζ` is constant.
    have htan : h.differential z (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ S) → ℝ) I
        Subtype.val z u) ζ = 0 := by
      have hconst' : (fun y : M ↦ μ y ζ) ∘ Subtype.val =ᶠ[𝓝 z] fun _ ↦ μ z ζ := hconst
      rw [differential_apply, ← mvfderiv_comp_apply z (h.mdifferentiableAt ζ z)
        ((h.contMDiff_coe_crossSection hreg rfl).mdifferentiableAt (by simp)),
        hconst'.mvfderiv_eq, mvfderiv_const]
      rfl
    rw [map_add, LinearMap.add_apply, horb, zero_add]
    exact htan
  rw [← LieSubalgebra.mem_toSubmodule, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff,
    ← h.range_differential (hσ.nondegenerate_bilinFormAt z)]
  rintro _ ⟨v, rfl⟩
  exact hdiff v

/-! ### The centralizer directions -/

/-- **The centralizer directions are tangent to the cross-section along `⁅p, 𝔤⁆`.** Suppose `σ` is
nondegenerate, and let `p ∈ 𝔤`. At every point `z` of the cross-section `{x ∈ U | μ(x) ∈ ⁅p, 𝔤⁆°}`
at which the cocycle of `μ` vanishes, the orbit directions of the centralizer `ker (ad p)` of `p`
are tangent to the cross-section: the centralizer preserves the image of `ad p`
(`TauCeti.LieAlgebra.lie_mem_range_ad_of_lie_eq_zero`), so the Kirillov form of `μ(z)` pairs it
with `⁅p, 𝔤⁆` to zero. For `p` in a root-plane decomposition `𝔤 = t + Σ P_i`, `⁅p, 𝔤⁆` is the sum
`𝔪_p` of the planes moved by `p` (`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`). -/
theorem map_eval_ker_ad_le_range_mfderiv_coe_crossSection [FiniteDimensional ℝ E]
    [I.Boundaryless] (h : σ.IsMomentMap a μ) {p : 𝔤} {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator →
      Surjective ((LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)) = n)
    (hσ : σ.IsNondegenerate)
    (z : {x : M // x ∈ U ∧ μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator})
    (hcz : σ.momentCocycle a μ z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    (LinearMap.ker (LieAlgebra.ad ℝ 𝔤 p)).map (a.eval z) ≤
      LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I
        (Subtype.val : {x : M // x ∈ U ∧
          μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator} → M) z).toLinearMap :=
  h.map_eval_le_range_mfderiv_coe_crossSection hreg hn hσ z hcz fun Y hY Z hZ ↦
    (Submodule.mem_dualAnnihilator _).1 z.property.2 _
      (LieAlgebra.lie_mem_range_ad_of_lie_eq_zero (by simpa using hY) hZ)

/-! ### The cross-section at a point of `t` -/

section RootPlane

variable {ι : Type*} [Finite ι] {B : LinearMap.BilinForm ℝ 𝔤} {t : Submodule ℝ 𝔤}
  {α : ι → Dual ℝ t} {P : ι → Submodule ℝ 𝔤} {J : ∀ i, Module.End ℝ (P i)}

/-- **The cross-section at `p` contains the fibres over the open star of `p`.** Let
`𝔤 = t + Σ P_i` be a root-plane decomposition for an invariant form `B`, and `s` a set of indices.
If `μ(x) = B q` for a point `q ∈ t` at which no root of `s` vanishes, then `x` lies in the
cross-section `{x ∈ kirillovOpens 𝔪_s | μ(x) ∈ 𝔪_s°}` along `𝔪_s = ⨆ i ∈ s, P_i`. For
`s = {i | α_i(p) ≠ 0}` this is the cross-section at `p`, and `q` ranges over the points of `t` at
which no root moved by `p` vanishes, which include the open star of `p`. -/
theorem mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq (h : σ.IsMomentMap a μ)
    (hD : IsRootPlaneDecomposition B t α P J) (hB : B.lieInvariant 𝔤) {s : Set ι} {q : t}
    (hq : ∀ i ∈ s, α i q ≠ 0) {x : M} (hx : μ x = B q) :
    x ∈ h.kirillovOpens (⨆ i ∈ s, P i) ∧ μ x ∈ (⨆ i ∈ s, P i).dualAnnihilator := by
  rw [mem_kirillovOpens, hx]
  exact ⟨fun _ hZ hZ' ↦ hD.eq_zero_of_forall_apply_lie_eq_zero_of_mem_biSup hB hq hZ hZ',
    hD.apply_mem_dualAnnihilator_biSup hB (fun i hi h0 ↦ hq i hi (by simp [h0])) q⟩

/-- **The cross-section along the image of `ad p` contains the fibres over the open star of `p`.**
Let `𝔤 = t + Σ P_i` be a root-plane decomposition for an invariant form `B`, and `p ∈ t`. If
`μ(x) = B q` for a point `q ∈ t` with `α_i(q) ≠ 0` whenever `α_i(p) ≠ 0`, then `x` lies in the
cross-section `{x ∈ kirillovOpens 𝔪_p | μ(x) ∈ 𝔪_p°}` along the image `𝔪_p = ⁅p, 𝔤⁆` of `ad p`,
which is the sum of the planes of the roots not vanishing at `p`
(`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`). -/
theorem mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    (h : σ.IsMomentMap a μ) (hD : IsRootPlaneDecomposition B t α P J) (hB : B.lieInvariant 𝔤)
    {p q : t} (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) {x : M} (hx : μ x = B q) :
    x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)) ∧
      μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ 𝔤 p)).dualAnnihilator := by
  rw [hD.range_ad_eq_biSup p]
  exact h.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq hD hB (fun i hi ↦ hpq i hi)
    hx

end RootPlane

end IsMomentMap

end SmoothTwoForm

end TauCeti
