/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Convexity
import TauCeti.Analysis.Convex.Polyhedron.FreeDirection
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Coadjoint.RationalNormal
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Polytope

/-!
# Kirwan's theorem: the moment polytope is rational

Let a compact connected Lie group `G` act smoothly on a compact connected symplectic manifold
`(M, σ)`, with equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant
form `B` with trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`,
and a regular `X ∈ t`, with closed Weyl chamber `C`. By Kirwan's theorem the set

`Δ = {q ∈ C | B q ∈ μ(M)}`,

the intersection `μ(M) ∩ t*₊` read in `t` through `B`, is a convex polytope
(`TauCeti.IsRootPlaneDecomposition.convexHull_extremePoints_setOf_mem_closedChamber_apply_mem_range`).
This file proves that `Δ` is **rational**: it is cut out by finitely many inequalities

`c ≤ ⟨B q, ζ⟩`,  `ζ ∈ t` with `exp(2π ζ) = 1`,  `c = min_Δ ⟨B ·, ζ⟩ ∈ ℝ`

(`TauCeti.IsRootPlaneDecomposition.exists_finset_setOf_mem_closedChamber_apply_mem_range_eq`). So
the normal vectors of `Δ` lie in the integral lattice of `T`, the lattice dual to the weight
lattice, and the support constants `c` are real numbers. When `G` is a torus, `t = 𝔤` and there are
no roots, and this is the rationality of the Atiyah–Guillemin–Sternberg polytope.

**The proof.** Let `p ∈ Δ` and `μ m = B p`.

* **Free directions.** Let `D` be the space of the `q ∈ t` such that every root vanishing at `p`
  vanishes at `q` and `B q` vanishes on the isotropy algebra `𝔤_m`. For `q ∈ D` the segment
  `p + s q`, for small `s` of either sign, stays in `Δ`
  (`TauCeti.IsRootPlaneDecomposition.eventually_add_smul_mem_closedChamber_and_apply_mem_range`).
* **They are rational.** The space `D` is cut out by equations `B(q, ζ) = 0` with period vectors
  `ζ ∈ t`: the root walls have integral normal vectors, because the Weyl reflections preserve the
  integral lattice, and `𝔤_m` is conjugate into Lie algebras of closed subgroups of `T` by elements
  fixing `D` (`TauCeti.IsRootPlaneDecomposition.exists_finset_forall_apply_eq_zero_iff`).
* **Finiteness.** Finitely many affine subspaces `p + D` cover `Δ`. For a fixed set `Z` of
  vanishing roots and a fixed stabilizer `K = G_m`, of which finitely many suffice
  (`TauCeti.IsRootPlaneDecomposition.exists_finite_forall_exists_stabilizer_mem`), the subspace
  `p + D` is determined by the restriction of `B p` to the Lie algebra `𝔨` of `K`. This restriction
  is one of the finitely many values of the moment map of `K` on the fixed-point set `M^K`.
* **Convexity.** A closed convex set in which every point has free directions from a finite family
  of affine subspaces is cut out by the functionals cutting out these subspaces, up to sign
  (`Convex.exists_finset_forall_isLeast_and_eq_setOf_forall_le`).

The argument does not describe the local cones of `Δ`.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `exists_finset_setOf_mem_closedChamber_apply_mem_range_eq`: for compact connected `M`, the set `Δ`
  is cut out by finitely many inequalities with integral normal vectors, each attained.
* `exists_finset_range_chamberMap_eq`: for compact connected `M`, the same for the image of the
  chamber map.
* `exists_finset_forall_apply_eq_zero_iff_isotropy`: for any `M` and any `m` with `μ m = B p`, the
  space `D` of free directions at `p` defined by `m` is cut out by finitely many period vectors.

## References

* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping II*, Invent. Math. 77
  (1984), 533–546.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 1.1 (arXiv:dg-ga/9603015).
* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91 (the rationality of the moment polytope, through the local normal form).
-/

public section

noncomputable section

open Module (Dual finrank)
open Filter Function Set MulAction Real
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

include hD hB hsep hF

/-- **Finitely many points of the fibres over `t` represent all of them.** There is a finite set
`R` of pairs `(p, m)` with `p ∈ t` and `μ m = B p` such that for every `y ∈ t` with `B y ∈ μ(M)`
there are a point `m'` with `μ m' = B y` and a pair `(p, m) ∈ R` such that the same roots vanish at
`p` and `y`, the points `m` and `m'` have the same stabilizer, and `B p = B y` on its Lie
algebra. -/
private theorem exists_finite_representatives [CompactSpace M] (h : σ.IsEquivariantMomentMap μ) :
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

include hT ht

omit [FiniteDimensional ℝ E'] in
/-- **The free directions of the moment image are rational.** For `μ m = B p` there are finitely
many `ζ ∈ t` with `exp(2π ζ) = 1` such that `q ∈ t` satisfies `B(q, ζ) = 0` for all of them exactly
when every root vanishing at `p` vanishes at `q` and `B q` vanishes on the isotropy algebra of
`m`. -/
theorem exists_finset_forall_apply_eq_zero_iff_isotropy (hα : ∀ i, α i ≠ 0)
    (h : σ.IsEquivariantMomentMap μ) {p : t} {m : M} (hm : μ m = B p) :
    ∃ N : Finset (GroupLieAlgebra I G),
      (∀ ζ ∈ N, ζ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1) ∧
      ∀ q : t, (∀ ζ ∈ N, B q ζ = 0) ↔ (∀ i, α i p = 0 → α i q = 0) ∧
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy m, B q ξ = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨N, hN, hNq⟩ := hD.exists_finset_forall_apply_eq_zero_iff ht hT hB hsep
    (fun i ↦ Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge))
    hα p
    (isClosed_stabilizer (continuous_id.smul continuous_const) (G := G) (x := m))
    (hm ▸ h.stabilizer_le_stabilizer_coadjointRepresentation m)
  refine ⟨N, hN, fun q ↦ (hNq q).trans (and_congr_right fun _ ↦ ?_)⟩
  rw [lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint m]
  refine ⟨fun hq ξ hξ ↦ ?_, fun hq Y hY ↦ hq _ hY⟩
  have := hq ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).symm ξ) (by simpa using hξ)
  rwa [LieEquiv.apply_symm_apply] at this

include hX

/-- The moment image `Δ` has finitely many families of free directions: there are finitely many
affine subspaces `{q | ∀ a ∈ N k, a q = a (p k)}` of `t`, each cut out by functionals `B(·, ζ)` with
period vectors `ζ`, such that every point of `Δ` lies on one whose directions are free for `Δ` at
this point. -/
private theorem exists_finite_forall_exists_free_directions [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    ∃ (R : Set (t × M)) (_ : R.Finite) (N : R → Finset (GroupLieAlgebra I G)),
      (∀ r, ∀ ζ ∈ N r, ζ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1) ∧
      ∀ y ∈ {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ},
        ∃ r : R, (∀ ζ ∈ N r, B y ζ = B r.val.1 ζ) ∧
          ∀ v : t, (∀ ζ ∈ N r, B v ζ = 0) → ∀ᶠ s in 𝓝 (0 : ℝ), y + s • v ∈
            {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} := by
  obtain ⟨R, hR, hRμ, hRy⟩ := hD.exists_finite_representatives hB hsep hF h
  choose N hN hNq using fun r : R ↦
    hD.exists_finset_forall_apply_eq_zero_iff_isotropy hT hB hsep hF ht
      (ne_zero_of_forall_apply_ne_zero hX) h (hRμ r r.property)
  refine ⟨R, hR, N, hN, fun y hy ↦ ?_⟩
  obtain ⟨m', hm', r, hr, hroot, hstab, hry⟩ := hRy y hy.2
  have hiso := isotropy_fundamental_eq_of_stabilizer_eq (I := I) (I' := I') hstab
  refine ⟨⟨r, hr⟩, fun ζ hζ ↦ ?_, fun v hv ↦ ?_⟩
  · have := (hNq ⟨r, hr⟩ (y - r.1)).2 ⟨fun i hi ↦ by rw [map_sub, hi, (hroot i).1 hi, sub_zero],
      fun ξ hξ ↦ by simp [hry ξ hξ]⟩ ζ hζ
    simpa [sub_eq_zero] using this
  · have hv' := (hNq ⟨r, hr⟩ v).1 hv
    exact hD.eventually_add_smul_mem_closedChamber_and_apply_mem_range hB hsep h hσ hy.1 hm'
      (fun i hi ↦ hv'.1 i ((hroot i).2 hi)) fun ξ hξ ↦ hv'.2 ξ (hiso ▸ hξ)

/-- **Kirwan's theorem: the moment polytope is rational.** Let a compact connected Lie group `G`
act smoothly on a compact connected symplectic manifold `(M, σ)`, with equivariant momentum map
`μ`. Then the set `Δ` of the points `q` of the closed Weyl chamber whose covectors `B q` are values
of `μ`, the intersection of `μ(M)` with the closed Weyl chamber in `t*`, is cut out by finitely many
inequalities `c ≤ ⟨B q, ζ⟩` with `ζ ∈ t` in the integral lattice `exp(2π ζ) = 1` of `T`, where `c`
is the minimum of `⟨B ·, ζ⟩` on `Δ`. -/
theorem exists_finset_setOf_mem_closedChamber_apply_mem_range_eq [CompactSpace M]
    [ConnectedSpace M] (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    ∃ s : Finset (GroupLieAlgebra I G × ℝ),
      (∀ f ∈ s, (f.1 ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • f.1) = 1) ∧
        IsLeast ((fun q : t ↦ B (q : GroupLieAlgebra I G) f.1) ''
          {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ}) f.2) ∧
      {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} =
        {q : t | ∀ f ∈ s, f.2 ≤ B (q : GroupLieAlgebra I G) f.1} := by
  classical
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
  have hΔ := hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul
  obtain ⟨R, hR, N, hN, hNy⟩ :=
    hD.exists_finite_forall_exists_free_directions hT hB hsep hF ht hX h hσ
  have : Finite R := hR
  -- The functional `B(·, ζ)` on `t`.
  let φ (ζ : GroupLieAlgebra I G) : Dual ℝ t := (B.flip ζ).domRestrict t
  have hφ (ζ : GroupLieAlgebra I G) (q : t) : φ ζ q = B (q : GroupLieAlgebra I G) ζ := by simp [φ]
  obtain ⟨s, hs, hsΔ⟩ := (hD.convex_setOf_mem_closedChamber_apply_mem_range hT hB hsep hF ht hX h hσ
    hc.isProperMap).exists_finset_forall_isLeast_and_eq_setOf_forall_le
      (hΔ ▸ (isCompact_range hc).isClosed) (hΔ ▸ range_nonempty _) (fun r : R ↦ r.val.1)
      (fun r ↦ (N r).image φ) (by simpa only [Finset.forall_mem_image, hφ] using hNy)
  -- Read each functional `±B(·, ζ)` as `B(·, ±ζ)`.
  have hsφ : ∀ f ∈ s, ∃ ζ, (ζ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1) ∧
      φ ζ = f.1 := by
    intro f hf
    obtain ⟨r, hr | hr⟩ := (hs f hf).1 <;> obtain ⟨ζ, hζ, hζf⟩ := Finset.mem_image.1 hr
    · exact ⟨ζ, hN r ζ hζ, hζf⟩
    · refine ⟨-ζ, ⟨t.neg_mem (hN r ζ hζ).1, ?_⟩, ?_⟩
      · rw [smul_neg, mulInvariantExp_neg, (hN r ζ hζ).2, inv_one]
      · rw [← neg_neg f.1, ← hζf]
        ext q
        simp [hφ]
  choose! g hg hgφ using hsφ
  refine ⟨s.image fun f ↦ (g f, f.2), ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun f hf ↦ ⟨hg f hf, by simpa only [← hgφ f hf, hφ] using (hs f hf).2⟩
  · refine hsΔ.trans (Set.ext fun q ↦ ?_)
    simp only [Finset.forall_mem_image, mem_ofPred_eq]
    exact forall₂_congr fun f hf ↦ by rw [← hgφ f hf, hφ]

/-- **Kirwan's theorem: the image of the chamber map is a rational polytope.** Let a compact
connected Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)`, with
equivariant momentum map `μ`. Then the image of the chamber map of `μ` for a maximal torus `T` is
cut out by finitely many inequalities `c ≤ ⟨B q, ζ⟩` with `ζ ∈ t` in the integral lattice
`exp(2π ζ) = 1` of `T`, where `c` is the minimum of `⟨B ·, ζ⟩` on the image. -/
theorem exists_finset_range_chamberMap_eq [CompactSpace M] [ConnectedSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) :
    ∃ s : Finset (GroupLieAlgebra I G × ℝ),
      (∀ f ∈ s, (f.1 ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • f.1) = 1) ∧
        IsLeast ((fun q : t ↦ B (q : GroupLieAlgebra I G) f.1) ''
          range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) f.2) ∧
      (range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) =
        {q : t | ∀ f ∈ s, f.2 ≤ B (q : GroupLieAlgebra I G) f.1} := by
  rw [hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul]
  exact hD.exists_finset_setOf_mem_closedChamber_apply_mem_range_eq hT hB hsep hF ht hX h hσ

end TauCeti.IsRootPlaneDecomposition
