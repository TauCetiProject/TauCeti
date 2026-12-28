/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Convexity
public import Mathlib.Analysis.Convex.Extreme

import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
import TauCeti.Analysis.Convex.MinkowskiCaratheodory
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.LocallyFinite
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Curve
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Invariance

/-!
# Kirwan's theorem: the moment polytope of a compact Hamiltonian space

Let a compact connected Lie group `G` act smoothly on a compact connected symplectic manifold
`(M, σ)`, with equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant
form `B` with trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`,
and a regular `X ∈ t`, with closed Weyl chamber `C`. The set

`Δ = {q ∈ C | B q ∈ μ(M)}`,

the intersection `μ(M) ∩ t*₊` read in `t` through `B`, is the image of the chamber map
`μ₊ : M → C` (`TauCeti.IsRootPlaneDecomposition.range_coe_chamberMap`), and it is convex
(`TauCeti.IsRootPlaneDecomposition.convex_range_chamberMap`). This file proves that `Δ` is a
polytope: it has finitely many extreme points, and it is their convex hull.

**The proof.** The moment map moves in the directions which the isotropy algebra does not see.

* **Moving along a line.** Let `p ∈ Δ` and `μ m = B p`, and let `q ∈ t` be a direction such that
  every root vanishing at `p` vanishes at `q`, and `B q` vanishes on the isotropy algebra `𝔤_m`.
  Then `B q` vanishes on `⁅p, 𝔤⁆`, a `G_m`-invariant complement of the coadjoint stabilizer of
  `B p`, so the Marle–Guillemin–Sternberg normal form at `m` gives points near `m` with moment
  value `B p + s B q`, for `s` near `0`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_apply_eq_add_smul`). The roots
  not vanishing at `p` keep their sign near `p`, so `p + s q ∈ Δ` for all `s` near `0`
  (`eventually_add_smul_mem_closedChamber_and_apply_mem_range`). If `p` is an extreme point of `Δ`,
  then `q = 0` (`eq_zero_of_mem_extremePoints`).
* **Finiteness.** The extreme points `p` whose set of vanishing roots is a given set `Z` have
  covectors `B p` with the same coadjoint stabilizer `L`. The group `L` acts on the fibres
  `μ⁻¹(B p)` and contains the stabilizers in `G` of their points, and it has finitely many orbit
  types on `M`
  (`ProperSMul.exists_finite_forall_exists_mem_stabilizer_smul_inf_mem`). So each of these fibres
  has a point whose stabilizer is one of finitely many subgroups `K`. For a fixed `K`, with Lie
  algebra `𝔨`, the restriction of `B p` to `𝔨` is a value of the moment map of `K` on `M^K`, of
  which there are finitely many
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_domRestrict_isotropy`). So finitely many points
  `r` of these fibres represent all of them (`exists_finite_representatives`), and an extreme point
  `p` is determined by its representative: the difference `r - p` is a direction `q` as above,
  hence zero.

By Minkowski's theorem (`IsCompact.convexHull_extremePoints`) the compact convex set `Δ` is the
convex hull of its extreme points. The finiteness does not use that `M` is connected; for
disconnected `M` the set `Δ` need not be convex.

The rationality of the polytope with respect to the weight lattice of `T` is proved in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Rational`. The description of its local
cones is not treated here.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `finite_extremePoints_setOf_mem_closedChamber_apply_mem_range`,
  `finite_extremePoints_range_chamberMap`: for compact `M`, the set `Δ`, the image of the chamber
  map, has finitely many extreme points.
* `convexHull_extremePoints_setOf_mem_closedChamber_apply_mem_range`,
  `convexHull_extremePoints_range_chamberMap`: for compact connected `M`, the set `Δ` is the convex
  hull of its extreme points. With the finiteness, `Δ` is a convex polytope.
* `eventually_add_smul_mem_closedChamber_and_apply_mem_range`: if every root vanishing at `p ∈ Δ`
  vanishes at `q`, and `B q` vanishes on the isotropy algebra of a point `m` with `μ m = B p`, then
  `Δ` contains a segment around `p` in the direction `q`.
* `exists_finite_forall_exists_stabilizer_mem`: finitely many subgroups occur as stabilizers of
  suitable points in the fibres of `μ` over `t`.
* `exists_finite_representatives`: finitely many points of the fibres of `μ` over `t` represent
  all of them, with the same vanishing roots, the same stabilizer, and the same restriction of
  `B p` to the isotropy algebra.

## References

* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 1.1 (arXiv:dg-ga/9603015).
* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91 (the local structure of the moment polytope, through the local normal form).
-/

public section

noncomputable section

open Module (Dual finrank)
open Filter Function Set MulAction
open scoped Manifold ContDiff Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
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
  {X : t} (hX : ∀ i, α i X ≠ 0) {M : Type*} [TopologicalSpace M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [T2Space M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}

include hD hB hsep

omit [T2Space G] in
/-- **Directions in the moment image.** Let `p` be a point of the closed chamber and `μ m = B p`.
Let `q ∈ t` be such that every root vanishing at `p` vanishes at `q` and `B q` vanishes on the
isotropy algebra of `m`. Then for `s` near `0` the point `p + s q` lies in the closed chamber and
its covector is a value of `μ`. -/
theorem eventually_add_smul_mem_closedChamber_and_apply_mem_range
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) {p q : t}
    (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) (hq : ∀ i, α i p = 0 → α i q = 0)
    (hqm : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy m, B q ξ = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), p + s • q ∈ closedChamber α X ∧ B (p + s • q : t) ∈ range μ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  refine Filter.Eventually.and ?_ ?_
  · -- The roots not vanishing at `p` keep their sign, and the others vanish on the whole line.
    simp only [mem_closedChamber] at hp ⊢
    refine Filter.eventually_all.2 fun i ↦ ?_
    rcases (hp i).eq_or_lt with h0 | h0
    · refine .of_forall fun s ↦ ?_
      rcases mul_eq_zero.1 h0.symm with hi | hX
      · simp [hi, hq i hi]
      · simp [hX]
    · have hc : Continuous fun s : ℝ ↦ α i (p + s • q) * α i X := by
        simp only [map_add, map_smul, smul_eq_mul]
        fun_prop
      exact (hc.continuousAt.eventually_const_lt (by simpa using h0)).mono fun _ ↦ le_of_lt
  -- `⁅p, 𝔤⁆` is an invariant complement of the stabilizer of `μ m = B p`, and `B q` vanishes on it.
  have hBL := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  have hstab : stabilizer G m ≤ (coadjointRepresentation ℝ I G).stabilizer (B p) :=
    hm ▸ h.stabilizer_le_stabilizer_coadjointRepresentation m
  let 𝔮 : Subrepresentation ((adjointRepresentation ℝ I G).comp (stabilizer G m).subtype) :=
    { toSubmodule := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)
      apply_mem_toSubmodule := fun g _ hv ↦ by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, adjointRepresentation_apply]
        exact forall_adjointContinuousLinearMap_mem_range_ad hB hsep p g (hstab g.property) _ hv }
  obtain ⟨s, -, -, hs⟩ := h.exists_continuousAt_apply_eq_add_smul hσ
    (fun g ↦ h.toIsMomentMap.mpullback_smul_of_mem_connectedComponent hσ.isClosed
      (PreconnectedSpace.connectedComponent_eq_univ (1 : G) ▸ mem_univ g)) (p := m) (𝔮 := 𝔮)
    (by rw [hm]; exact hD.isCompl_lieAnnihilator_range_ad hBL hsep p) hqm fun ξ hξ ↦
      (Submodule.mem_dualAnnihilator _).1 (hD.apply_mem_dualAnnihilator_biSup hBL
        (s := {i | α i p ≠ 0}) (fun i hi h0 ↦ hi (by simp [h0])) q) ξ (hD.range_ad_eq_biSup p ▸ hξ)
  filter_upwards [hs] with r hr
  exact ⟨s r, by rw [hr, hm]; simp⟩

omit [T2Space G] in
/-- **An extreme point of the moment image has no free direction.** Let `p` be an extreme
point of the set of the points of the closed chamber whose covectors are values of `μ`, and let
`μ m = B p`. If every root vanishing at `p` vanishes at `q ∈ t` and `B q` vanishes on the isotropy
algebra of `m`, then `q = 0`. -/
theorem eq_zero_of_mem_extremePoints
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) {p q : t}
    (hp : p ∈ {q : t | q ∈ closedChamber α X ∧
      B (q : GroupLieAlgebra I G) ∈ range μ}.extremePoints ℝ)
    {m : M} (hm : μ m = B p) (hq : ∀ i, α i p = 0 → α i q = 0)
    (hqm : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy m, B q ξ = 0) : q = 0 := by
  have hev := hD.eventually_add_smul_mem_closedChamber_and_apply_mem_range hB hsep h hσ hp.1.1 hm
    hq hqm
  have hev' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev
  obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ :=
    (((hev.and hev').filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[≠] 0)
  have := hp.2 hs hs' ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.1 (add_eq_left.1 this)).resolve_left hs0

include hF in
/-- **Finitely many stabilizers suffice over `t`.** Let a compact connected Lie group `G` act
smoothly on a compact manifold `M`, with equivariant momentum map `μ`. There is a finite set of
subgroups of `G` such that every fibre `μ⁻¹(B p)` over a point `p ∈ t`, if nonempty, has a point
whose stabilizer is one of them. -/
theorem exists_finite_forall_exists_stabilizer_mem [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) :
    ∃ S : Set (Subgroup G), S.Finite ∧ ∀ p : t, B (p : GroupLieAlgebra I G) ∈ range μ →
      ∃ m : M, μ m = B p ∧ stabilizer G m ∈ S := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  -- It suffices to treat the points whose set of vanishing roots is a given set `Z`.
  suffices hZ : ∀ Z : Set ι, ∃ S : Set (Subgroup G), S.Finite ∧ ∀ p : t, {i | α i p = 0} = Z →
      B (p : GroupLieAlgebra I G) ∈ range μ → ∃ m : M, μ m = B p ∧ stabilizer G m ∈ S by
    choose S hS hSm using hZ
    refine ⟨⋃ Z, S Z, finite_iUnion hS, fun p hp ↦ ?_⟩
    obtain ⟨m, hm, hmS⟩ := hSm _ p rfl hp
    exact ⟨m, hm, mem_iUnion.2 ⟨_, hmS⟩⟩
  intro Z
  by_cases hZ : ∃ p₀ : t, {i | α i p₀ = 0} = Z
  swap
  · exact ⟨∅, finite_empty, fun p hp ↦ (hZ ⟨p, hp⟩).elim⟩
  obtain ⟨p₀, hp₀⟩ := hZ
  -- The covectors of these points have the same coadjoint stabilizer.
  have hL {p : t} (hp : {i | α i p = 0} = Z) :
      (coadjointRepresentation ℝ I G).stabilizer (B p) =
        (coadjointRepresentation ℝ I G).stabilizer (B p₀) := by
    have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
    have hiff (i : ι) : α i p = 0 ↔ α i p₀ = 0 := Set.ext_iff.1 (hp.trans hp₀.symm) i
    exact le_antisymm
      ((stabilizer_coadjointRepresentation_apply_le_iff hD hB hsep hV p p₀).2 fun i ↦ (hiff i).1)
      ((stabilizer_coadjointRepresentation_apply_le_iff hD hB hsep hV p₀ p).2 fun i ↦ (hiff i).2)
  -- It acts on the fibre of `μ` over each of them, with finitely many orbit types, so each fibre
  -- has a point whose stabilizer lies in a finite set `S`.
  obtain ⟨S, hS, hSL⟩ := ProperSMul.exists_finite_forall_exists_mem_stabilizer_smul_inf_mem I I'
    (M := M) (isClosed_stabilizer_coadjointRepresentation I (B p₀))
  refine ⟨S, hS, fun p hp ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨l, hl, hlS⟩ := hSL m
  have hlm : μ (l • m) = B p := h.apply_smul_eq_of_mem_stabilizer (hL hp ▸ hl) hm
  have hle : stabilizer G (l • m) ≤ (coadjointRepresentation ℝ I G).stabilizer (B p₀) :=
    hL hp ▸ hlm ▸ h.stabilizer_le_stabilizer_coadjointRepresentation (l • m)
  rw [inf_eq_left.2 hle] at hlS
  exact ⟨l • m, hlm, hlS⟩

include hF in
/-- **Finitely many points of the fibres over `t` represent all of them.** There is a finite set
`R` of pairs `(p, m)` with `p ∈ t` and `μ m = B p` such that for every `y ∈ t` with `B y ∈ μ(M)`
there are a point `m'` with `μ m' = B y` and a pair `(p, m) ∈ R` such that the same roots vanish at
`p` and `y`, the points `m` and `m'` have the same stabilizer, and `B p = B y` on its Lie
algebra. -/
theorem exists_finite_representatives [CompactSpace M] (h : σ.IsEquivariantMomentMap μ) :
    ∃ R : Set (t × M), R.Finite ∧ (∀ r ∈ R, μ r.2 = B (r.1 : GroupLieAlgebra I G)) ∧
      ∀ y : t, B (y : GroupLieAlgebra I G) ∈ range μ → ∃ m' : M, μ m' = B y ∧ ∃ r ∈ R,
        (∀ i, α i r.1 = 0 ↔ α i y = 0) ∧ stabilizer G r.2 = stabilizer G m' ∧
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy r.2,
          B (r.1 : GroupLieAlgebra I G) ξ = B y ξ := by
  obtain ⟨S, hS, hSm⟩ := hD.exists_finite_forall_exists_stabilizer_mem hB hsep hF h
  -- The pairs with a given set `Z` of vanishing roots and a given stabilizer `K`.
  let A (Z : Set ι) (K : Subgroup G) : Set (t × M) :=
    {r | μ r.2 = B (r.1 : GroupLieAlgebra I G) ∧ {i | α i r.1 = 0} = Z ∧ stabilizer G r.2 = K}
  -- Finitely many of them realize all restrictions of `B p` to the Lie algebra of `K`.
  have key (Z : Set ι) (K : Subgroup G) : ∃ R ⊆ A Z K, R.Finite ∧ ∀ y ∈ A Z K, ∃ r ∈ R,
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy r.2,
        B (r.1 : GroupLieAlgebra I G) ξ = B (y.1 : GroupLieAlgebra I G) ξ := by
    rcases (A Z K).eq_empty_or_nonempty with h0 | ⟨r₁, hr₁⟩
    · exact ⟨∅, empty_subset _, finite_empty, by simp [h0]⟩
    let f : t × M → Dual ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy r₁.2).toSubmodule :=
      fun r ↦ (B (r.1 : GroupLieAlgebra I G)).domRestrict _
    have hfin : (f '' A Z K).Finite :=
      (h.toIsMomentMap.finite_image_domRestrict_isotropy r₁.2).subset <| by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨r.2, (hr₁.2.2.trans hr.2.2.symm).le, by simp only [f, hr.1]⟩
    obtain ⟨R, hRA, hR⟩ := exists_subset_bijOn (A Z K) f
    refine ⟨R, hRA, hR.finite_iff_finite.2 hfin, fun y hy ↦ ?_⟩
    obtain ⟨r, hr, hry⟩ := hR.surjOn (mem_image_of_mem f hy)
    refine ⟨r, hr, fun ξ hξ ↦ ?_⟩
    rw [isotropy_fundamental_eq_of_stabilizer_eq ((hRA hr).2.2.trans hr₁.2.2.symm)] at hξ
    exact LinearMap.congr_fun hry ⟨ξ, hξ⟩
  choose R hRA hR hRy using key
  refine ⟨⋃ Z, ⋃ K ∈ S, R Z K, finite_iUnion fun Z ↦ hS.biUnion fun K _ ↦ hR Z K,
    fun r hr ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨Z, hr⟩ := mem_iUnion.1 hr
    obtain ⟨K, -, hr⟩ := mem_iUnion₂.1 hr
    exact (hRA Z K hr).1
  · obtain ⟨m', hm', hm'S⟩ := hSm y hy
    obtain ⟨r, hr, hry⟩ := hRy {i | α i y = 0} (stabilizer G m') (y, m') ⟨hm', rfl, rfl⟩
    exact ⟨m', hm', r, mem_iUnion.2 ⟨_, mem_biUnion hm'S hr⟩,
      fun i ↦ Set.ext_iff.1 (hRA _ _ hr).2.1 i, (hRA _ _ hr).2.2, hry⟩

include hF in
/-- **The moment image has finitely many extreme points.** Let a compact connected Lie group `G`
act smoothly on a compact symplectic manifold `(M, σ)`, with equivariant momentum map `μ`. Then the
set of the points `q` of the closed Weyl chamber whose covectors `B q` are values of `μ` has
finitely many extreme points. -/
theorem finite_extremePoints_setOf_mem_closedChamber_apply_mem_range [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    ({q : t | q ∈ closedChamber α X ∧
      B (q : GroupLieAlgebra I G) ∈ range μ}.extremePoints ℝ).Finite := by
  -- An extreme point `p` agrees with the first coordinate of its representative `r`, since
  -- `r.1 - p` is a free direction at `p`.
  obtain ⟨R, hR, -, hRy⟩ := hD.exists_finite_representatives hB hsep hF h
  refine (hR.image Prod.fst).subset fun p hp ↦ ?_
  obtain ⟨m', hm', r, hr, hroot, hstab, hry⟩ := hRy p hp.1.2
  have hrp := hD.eq_zero_of_mem_extremePoints hB hsep h hσ hp hm' (q := r.1 - p)
    (fun i hi ↦ by rw [map_sub, hi, (hroot i).2 hi, sub_zero]) fun ξ hξ ↦ by
      rw [← isotropy_fundamental_eq_of_stabilizer_eq hstab] at hξ
      simp [hry ξ hξ]
  exact ⟨r, hr, sub_eq_zero.1 hrp⟩

include hT hF ht hX in
/-- **The image of the chamber map has finitely many extreme points**, for a compact connected Lie
group acting smoothly on a compact symplectic manifold with equivariant momentum map `μ`. -/
theorem finite_extremePoints_range_chamberMap [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    ((range fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)).extremePoints
        ℝ).Finite := by
  rw [hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul]
  exact hD.finite_extremePoints_setOf_mem_closedChamber_apply_mem_range hB hsep hF h hσ

include hT hF ht hX in
/-- **Kirwan's theorem: the image of the chamber map is a polytope.** Let a compact connected Lie
group `G` act smoothly on a compact connected symplectic manifold `(M, σ)`, with equivariant
momentum map `μ`. Then the image of the chamber map of `μ` for a maximal torus `T` is the convex
hull of its extreme points, which are finitely many (`finite_extremePoints_range_chamberMap`). -/
theorem convexHull_extremePoints_range_chamberMap [CompactSpace M] [PreconnectedSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    convexHull ℝ ((range fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)).extremePoints ℝ) =
      range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) := by
  -- The tangent Lie algebra is the tangent space at the identity, definitionally the model space
  -- `E`, whose finite dimension and topology it inherits.
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The continuity of the chamber map is stated for a module topology on `𝔤*`, which carries no
  -- topology instance of its own.
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have hc : Continuous fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) :=
    continuous_subtypeVal.comp
      (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous)
  exact (isCompact_range hc).convexHull_extremePoints
    (hD.convex_range_chamberMap hT hB hsep hF ht hX h hσ hc.isProperMap)

include hT hF ht hX in
/-- **Kirwan's theorem: the moment polytope.** Let a compact connected Lie group `G` act smoothly
on a compact connected symplectic manifold `(M, σ)`, with equivariant momentum map `μ`. Then the set
of the points `q` of the closed Weyl chamber whose covectors `B q` are values of `μ`, the
intersection of `μ(M)` with the closed Weyl chamber in `t*`, is the convex hull of its extreme
points, which are finitely many
(`finite_extremePoints_setOf_mem_closedChamber_apply_mem_range`). -/
theorem convexHull_extremePoints_setOf_mem_closedChamber_apply_mem_range [CompactSpace M]
    [PreconnectedSpace M] (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    convexHull ℝ ({q : t | q ∈ closedChamber α X ∧
      B (q : GroupLieAlgebra I G) ∈ range μ}.extremePoints ℝ) =
      {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} := by
  rw [← hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul]
  exact hD.convexHull_extremePoints_range_chamberMap hT hB hsep hF ht hX h hσ

end TauCeti.IsRootPlaneDecomposition
