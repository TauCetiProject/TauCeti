/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.UnionLift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Regular refinements of geometric simplicial complexes

A regular simplicial complex `K` with heights `ω : E → 𝕜` carries a canonical piecewise-affine
function `K.piecewiseAffine ω` on its underlying space `K.space`, agreeing with `ω` on `K.vertices`
and affine on `convexHull 𝕜 (s : Set E)` for every face `s` of `K`. More generally,
`K.piecewiseAffine ω` is defined for any geometric simplicial complex `K` and any vertex map
`ω : E → F` into a `𝕜`-module `F` over a division ring, without finiteness or topological
hypotheses, and is uniquely determined on `K.space` by its values on `K.vertices`.

For a supporting affine function `g₀ : E →ᵃ[𝕜] 𝕜` of a face `s` of `K` with respect to heights
`ω : E → 𝕜` (so `g₀ = ω` on `s` and `g₀ < ω` at all other vertices of `K`), `g₀` lies below
`K.piecewiseAffine ω` on `K.space` and agrees with it precisely on `convexHull 𝕜 (s : Set E)`.

Consequently, if `K` is regular, `K'` has finitely many faces, and `ω' : E → 𝕜` makes every face
`s'` of `K'` a lower face of `K'.vertices ∩ convexHull 𝕜 (s : Set E)` for some face `s` of `K`,
then the perturbed heights `x ↦ K.piecewiseAffine ω x + ε * ω' x` make every face of `K'` a lower
face of `K'.vertices` for all sufficiently small `ε > 0`
(`Geometry.SimplicialComplex.exists_pos_forall_isLowerFace_of_refines`), so `K'` is regular
(`Geometry.SimplicialComplex.IsRegular.of_refines`).

## Main definitions

* `Geometry.SimplicialComplex.piecewiseAffine`: the simplexwise-affine extension of a vertex map
  `ω : E → F` to the ambient space (matching `ω` on `K.vertices` and affine on each closed
  simplex).

## Main statements

* `Geometry.SimplicialComplex.IsRegular.mono`: every subcomplex of a regular complex is regular.
* `Geometry.SimplicialComplex.eqOn_piecewiseAffine_of_eqOn`: `K.piecewiseAffine ω` agrees on
  `convexHull 𝕜 (s : Set E)` with every affine map agreeing with `ω` on `s`.
* `Geometry.SimplicialComplex.eqOn_piecewiseAffine_of_forall_affine`: uniqueness of the
  simplexwise-affine extension on `K.space`.
* `Geometry.SimplicialComplex.piecewiseAffine_eq_iff_mem_convexHull`: a supporting affine function
  of a face `s` equals `K.piecewiseAffine ω` on `K.space` exactly on `convexHull 𝕜 (s : Set E)`.
* `Geometry.SimplicialComplex.exists_pos_forall_isLowerFace_of_refines`: perturbed heights
  `K.piecewiseAffine ω + ε • ω'` witness regularity of a finite locally regular refinement for all
  sufficiently small `ε > 0`.
* `Geometry.SimplicialComplex.IsRegular.of_refines`: a finite complex refined by a single height
  function into lower faces inside the simplices of a regular complex is regular.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Section 1.1
  and the proof of Theorem 4.11 for regular refinements.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2 (regular
  triangulations and the seven-triangle non-regular triangulation of a triangle).
-/

public section

open Finset Set

namespace Geometry.SimplicialComplex

section Subcomplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K K' : SimplicialComplex 𝕜 E}

/-- Every subcomplex of a regular simplicial complex is regular. -/
theorem IsRegular.mono (hK : K.IsRegular) (h : K' ≤ K) : K'.IsRegular := by
  obtain ⟨ω, hω⟩ := isRegular_iff.mp hK
  exact isRegular_iff.mpr ⟨ω, fun s hs => (hω s (h hs)).mono (vertices_mono h)
    fun _ hx => mem_vertices_of_mem_faces hs hx⟩

end Subcomplex

section PiecewiseAffine

variable {𝕜 E F : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Choose an affine extension of `ω` from the vertices of a face `s` of `K`. -/
private noncomputable def faceAffine (K : SimplicialComplex 𝕜 E) (ω : E → F) (s : K.faces) :
    E →ᵃ[𝕜] F :=
  Classical.choose ((K.indep s.property).exists_affineMap_apply_eq fun x : s.val => ω x.val)

private theorem faceAffine_apply (K : SimplicialComplex 𝕜 E) (ω : E → F) (s : K.faces)
    {x : E} (hx : x ∈ s.val) : faceAffine K ω s x = ω x :=
  Classical.choose_spec ((K.indep s.property).exists_affineMap_apply_eq fun y : s.val => ω y.val)
    ⟨x, hx⟩

private theorem faceAffine_agree (K : SimplicialComplex 𝕜 E) (ω : E → F) (s t : K.faces)
    (x : E) (hxs : x ∈ convexHull 𝕜 (s.val : Set E)) (hxt : x ∈ convexHull 𝕜 (t.val : Set E)) :
    faceAffine K ω s x = faceAffine K ω t x := by
  have heq : EqOn (faceAffine K ω s) (faceAffine K ω t) ((s.val : Set E) ∩ t.val) :=
    fun v hv => (faceAffine_apply K ω s hv.left).trans (faceAffine_apply K ω t hv.right).symm
  exact AffineMap.eqOn_affineSpan heq
    (convexHull_subset_affineSpan _ (K.inter_subset_convexHull s.property t.property ⟨hxs, hxt⟩))

private theorem space_subset_iUnion_faces (K : SimplicialComplex 𝕜 E) :
    K.space ⊆ ⋃ s : K.faces, convexHull 𝕜 (s.val : Set E) := fun _ hx => by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩

open scoped Classical in
/-- The simplexwise-affine extension of `ω : E → F` on a geometric simplicial complex `K`, equal
to `ω` on `K.vertices` and affine on `convexHull 𝕜 (s : Set E)` for every face `s` of `K` (and
extended by `0` outside `K.space`). -/
noncomputable def piecewiseAffine (K : SimplicialComplex 𝕜 E) (ω : E → F) (x : E) : F :=
  if hx : x ∈ K.space then
    iUnionLift (fun s : K.faces => convexHull 𝕜 (s.val : Set E)) (fun s y => faceAffine K ω s y)
      (faceAffine_agree K ω) K.space (space_subset_iUnion_faces K) ⟨x, hx⟩
  else 0

variable {K : SimplicialComplex 𝕜 E} {ω ω' : E → F} {s : Finset E}

private theorem eqOn_piecewiseAffine_faceAffine (hs : s ∈ K.faces) :
    EqOn (K.piecewiseAffine ω) (faceAffine K ω ⟨s, hs⟩) (convexHull 𝕜 (s : Set E)) := by
  intro x hx
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx
  simp only [piecewiseAffine, hxK, ↓reduceDIte]
  exact iUnionLift_of_mem (S := fun t : K.faces => convexHull 𝕜 (t.val : Set E))
    (i := ⟨s, hs⟩) ⟨x, hxK⟩ hx

/-- On the convex hull of a face `s`, `K.piecewiseAffine ω` agrees with every affine map agreeing
with `ω` on `s`. -/
theorem eqOn_piecewiseAffine_of_eqOn (hs : s ∈ K.faces) {g : E →ᵃ[𝕜] F}
    (hg : EqOn g ω (s : Set E)) : EqOn (K.piecewiseAffine ω) g (convexHull 𝕜 (s : Set E)) := by
  have heq : EqOn (faceAffine K ω ⟨s, hs⟩) g (s : Set E) := fun v hv =>
    (faceAffine_apply K ω ⟨s, hs⟩ hv).trans (hg hv).symm
  exact (eqOn_piecewiseAffine_faceAffine hs).trans fun x hx =>
    AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hx)

/-- On every face of `K`, `K.piecewiseAffine ω` agrees with an affine map interpolating `ω`. -/
theorem exists_affineMap_eqOn_piecewiseAffine (hs : s ∈ K.faces) :
    ∃ g : E →ᵃ[𝕜] F, EqOn g ω (s : Set E) ∧
      EqOn (K.piecewiseAffine ω) g (convexHull 𝕜 (s : Set E)) :=
  ⟨faceAffine K ω ⟨s, hs⟩, fun _ hv => faceAffine_apply K ω ⟨s, hs⟩ hv,
    eqOn_piecewiseAffine_faceAffine hs⟩

/-- `K.piecewiseAffine ω` equals `ω` at every vertex of `K`. -/
theorem piecewiseAffine_apply_of_mem_vertices {x : E} (hx : x ∈ K.vertices) :
    K.piecewiseAffine ω x = ω x := by
  have hxs : x ∈ convexHull 𝕜 (({x} : Finset E) : Set E) := subset_convexHull 𝕜 _ (by simp)
  exact (eqOn_piecewiseAffine_faceAffine (mem_vertices.mp hx) hxs).trans
    (faceAffine_apply K ω ⟨{x}, mem_vertices.mp hx⟩ (Finset.mem_singleton_self x))

/-- `K.piecewiseAffine ω` agrees with `ω` on `K.vertices`. -/
theorem eqOn_piecewiseAffine_vertices : EqOn (K.piecewiseAffine ω) ω K.vertices :=
  fun _ hx => piecewiseAffine_apply_of_mem_vertices hx

/-- **Uniqueness on `K.space`.** Any function that is affine on each closed simplex of `K` and
agrees with `ω` at the vertices agrees with `K.piecewiseAffine ω` on `K.space`. -/
theorem eqOn_piecewiseAffine_of_forall_affine {φ : E → F}
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, EqOn φ g (convexHull 𝕜 (s : Set E)))
    (hvert : EqOn φ ω K.vertices) : EqOn φ (K.piecewiseAffine ω) K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨g, hg⟩ := haff s hs
  have hgs : EqOn g ω (s : Set E) := fun v hv =>
    (hg (subset_convexHull 𝕜 _ hv)).symm.trans (hvert (mem_vertices_of_mem_faces hs hv))
  exact (hg hxs).trans (eqOn_piecewiseAffine_of_eqOn hs hgs hxs).symm

/-- On `K.space`, `K.piecewiseAffine ω` depends only on the values of `ω` at the vertices of `K`. -/
theorem piecewiseAffine_congr (h : EqOn ω ω' K.vertices) :
    EqOn (K.piecewiseAffine ω) (K.piecewiseAffine ω') K.space :=
  eqOn_piecewiseAffine_of_forall_affine
    (fun s hs => ⟨faceAffine K ω ⟨s, hs⟩, eqOn_piecewiseAffine_faceAffine hs⟩)
    (eqOn_piecewiseAffine_vertices.trans h)

/-- Evaluating `K.piecewiseAffine ω` on a convex combination of vertices of a face gives the
corresponding convex combination of their values under `ω`. -/
theorem piecewiseAffine_sum_smul {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {K : SimplicialComplex 𝕜 E} {ω : E → F} {s : Finset E} (hs : s ∈ K.faces) {w : E → 𝕜}
    (hw₀ : ∀ v ∈ s, 0 ≤ w v) (hw₁ : ∑ v ∈ s, w v = 1) :
    K.piecewiseAffine ω (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • ω v := by
  have hmem : ∑ v ∈ s, w v • v ∈ convexHull 𝕜 (s : Set E) :=
    (convex_convexHull 𝕜 _).sum_mem hw₀ hw₁ fun v hv => subset_convexHull 𝕜 _ hv
  obtain ⟨g, hgs, hgp⟩ := exists_affineMap_eqOn_piecewiseAffine (ω := ω) hs
  rw [hgp hmem, g.map_sum_smul_of_sum_eq_one s (fun v => v) hw₁]
  exact sum_congr rfl fun v hv => by rw [hgs hv]

end PiecewiseAffine

section SupportingAffine

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {ω : E → 𝕜} {g : E →ᵃ[𝕜] 𝕜} {s : Finset E} {x : E}

/-- An affine function lying at most `ω` on `K.vertices` lies at most `K.piecewiseAffine ω` on
`K.space`. -/
theorem le_piecewiseAffine_of_forall_le (hle : ∀ v ∈ K.vertices, g v ≤ ω v) (hx : x ∈ K.space) :
    g x ≤ K.piecewiseAffine ω x := by
  obtain ⟨τ, hτ, hxτ⟩ := mem_space_iff.mp hx
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hxτ
  rw [piecewiseAffine_sum_smul hτ hw₀ hw₁, g.map_sum_smul_of_sum_eq_one τ (fun v => v) hw₁]
  refine sum_le_sum fun v hv => ?_
  simpa only [smul_eq_mul] using
    mul_le_mul_of_nonneg_left (hle v (mem_vertices_of_mem_faces hτ hv)) (hw₀ v hv)

/-- If an affine function `g` satisfies `g ≤ ω` on `K.vertices` and `g < ω` on `K.vertices \ s`,
then `g` is strictly below `K.piecewiseAffine ω` at every point of `K.space \ convexHull 𝕜 s`. -/
theorem lt_piecewiseAffine_of_notMem_convexHull (hle : ∀ v ∈ K.vertices, g v ≤ ω v)
    (hlt : ∀ v ∈ K.vertices, v ∉ s → g v < ω v) (hx : x ∈ K.space)
    (hxs : x ∉ convexHull 𝕜 (s : Set E)) : g x < K.piecewiseAffine ω x := by
  refine (le_piecewiseAffine_of_forall_le hle hx).lt_of_ne fun hEq => hxs ?_
  obtain ⟨τ, hτ, hxτ⟩ := mem_space_iff.mp hx
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hxτ
  have hnonneg (v : E) (hv : v ∈ τ) : 0 ≤ w v * (ω v - g v) :=
    mul_nonneg (hw₀ v hv) (sub_nonneg.mpr (hle v (mem_vertices_of_mem_faces hτ hv)))
  have hsum : ∑ v ∈ τ, w v * (ω v - g v) = 0 := by
    rw [piecewiseAffine_sum_smul hτ hw₀ hw₁,
      g.map_sum_smul_of_sum_eq_one τ (fun v => v) hw₁] at hEq
    simpa only [mul_sub, sum_sub_distrib, smul_eq_mul, sub_eq_zero] using hEq.symm
  refine (convex_convexHull 𝕜 (s : Set E)).sum_mem_of_ne_zero hw₀ hw₁ fun v hv hwv => ?_
  refine subset_convexHull 𝕜 _ ?_
  by_contra hvs
  have h0 := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsum v hv
  have hpos := sub_pos.mpr (hlt v (mem_vertices_of_mem_faces hτ hv) hvs)
  exact (mul_ne_zero hwv hpos.ne') h0

/-- A supporting affine function of a face `s` agrees with `K.piecewiseAffine ω` on `K.space`
precisely on `convexHull 𝕜 (s : Set E)`. -/
theorem piecewiseAffine_eq_iff_mem_convexHull (hs : s ∈ K.faces) (heq : ∀ v ∈ s, g v = ω v)
    (hlt : ∀ v ∈ K.vertices, v ∉ s → g v < ω v) (hx : x ∈ K.space) :
    K.piecewiseAffine ω x = g x ↔ x ∈ convexHull 𝕜 (s : Set E) := by
  have hle (v : E) (hv : v ∈ K.vertices) : g v ≤ ω v := by
    by_cases hvs : v ∈ s
    · exact (heq v hvs).le
    · exact (hlt v hv hvs).le
  refine ⟨fun h => ?_, fun hxs => eqOn_piecewiseAffine_of_eqOn hs (fun v hv => heq v hv) hxs⟩
  by_contra hxs
  exact (lt_piecewiseAffine_of_notMem_convexHull hle hlt hx hxs).ne' h

/-- Every lower face `s` of `K.vertices` for `ω` has a supporting affine function lying at most
`K.piecewiseAffine ω` on `K.space` and attaining equality on `K.space` exactly on
`convexHull 𝕜 (s : Set E)`. -/
theorem exists_affineMap_le_piecewiseAffine_of_isLowerFace (hs : s ∈ K.faces)
    (hlf : K.vertices.IsLowerFace ω s) :
    ∃ g : E →ᵃ[𝕜] 𝕜, (∀ x ∈ K.space, g x ≤ K.piecewiseAffine ω x) ∧
      ∀ x ∈ K.space, g x = K.piecewiseAffine ω x ↔ x ∈ convexHull 𝕜 (s : Set E) := by
  obtain ⟨-, g, heq, hlt⟩ := Set.isLowerFace_iff.mp hlf
  have hle (v : E) (hv : v ∈ K.vertices) : g v ≤ ω v := by
    by_cases hvs : v ∈ s
    · exact (heq v hvs).le
    · exact (hlt v hv hvs).le
  refine ⟨g, fun x hx => le_piecewiseAffine_of_forall_le hle hx, fun x hx => ?_⟩
  rw [eq_comm]
  exact piecewiseAffine_eq_iff_mem_convexHull hs heq hlt hx

end SupportingAffine

section Refinement

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K K' : SimplicialComplex 𝕜 E} {ω ω' : E → 𝕜}

/-- **Perturbation heights for regular refinements.** Let `ω` witness regularity of `K`, let `K'`
have finitely many faces, and let `ω'` make every face `s'` of `K'` a lower face of
`K'.vertices ∩ convexHull 𝕜 (s : Set E)` for some face `s` of `K` (which in particular implies
`s' ⊆ convexHull 𝕜 (s : Set E)`). Then for every sufficiently small `ε > 0`, the heights
`x ↦ K.piecewiseAffine ω x + ε * ω' x` make every face of `K'` a lower face of `K'.vertices`. -/
theorem exists_pos_forall_isLowerFace_of_refines
    (hω : ∀ s ∈ K.faces, K.vertices.IsLowerFace ω s) (hfin : K'.faces.Finite)
    (href : ∀ s' ∈ K'.faces, ∃ s ∈ K.faces,
      (K'.vertices ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω' s') :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      ∀ s' ∈ K'.faces,
        K'.vertices.IsLowerFace (fun x => K.piecewiseAffine ω x + ε * ω' x) s' := by
  classical
  have hverSub : K'.vertices ⊆ K.space := fun v hv => by
    obtain ⟨s, hs, hlf⟩ := href {v} (mem_vertices.mp hv)
    exact K.convexHull_subset_space hs (hlf.subset (Finset.mem_singleton_self v)).right
  choose σ hσ hlf₁ using fun s' : K'.faces => href s'.val s'.property
  choose g₀ hg₀le hg₀eq using fun s' : K'.faces =>
    exists_affineMap_le_piecewiseAffine_of_isLowerFace (hσ s') (hω (σ s') (hσ s'))
  choose g₁ hg₁eq hg₁lt using fun s' : K'.faces => (Set.isLowerFace_iff.mp (hlf₁ s')).right
  have : Finite K'.faces := hfin.to_subtype
  have : Finite K'.vertices := (K'.finite_vertices hfin).to_subtype
  let Out := {p : K'.faces × K'.vertices // p.snd.val ∉ convexHull 𝕜 (σ p.fst : Set E)}
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun p : Out => g₁ p.val.fst p.val.snd.val - ω' p.val.snd.val)
    (d := fun p : Out => K.piecewiseAffine ω p.val.snd.val - g₀ p.val.fst p.val.snd.val) fun p => by
      have hvK := hverSub p.val.snd.property
      have hne := mt (hg₀eq p.val.fst p.val.snd.val hvK).mp p.property
      exact sub_pos.mpr ((hg₀le p.val.fst p.val.snd.val hvK).lt_of_ne hne)
  refine ⟨δ, hδ, fun ε hε hεδ s' hs' => Set.isLowerFace_iff.mpr ?_⟩
  let f : K'.faces := ⟨s', hs'⟩
  refine ⟨fun _ hx => mem_vertices_of_mem_faces hs' hx, g₀ f + ε • g₁ f, fun x hx => ?_,
    fun v hv hvs => ?_⟩
  · have hxσ : x ∈ convexHull 𝕜 (σ f : Set E) := ((hlf₁ f).subset hx).right
    have hg0 := (hg₀eq f x (K.convexHull_subset_space (hσ f) hxσ)).mpr hxσ
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hg0, hg₁eq f x hx]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hvσ : v ∈ convexHull 𝕜 (σ f : Set E)
    · have hg0 := (hg₀eq f v (hverSub hv)).mpr hvσ
      have hg1 := hg₁lt f v ⟨hv, hvσ⟩ hvs
      linarith [mul_lt_mul_of_pos_left hg1 hε]
    · have hlt := hsmall ε hε hεδ ⟨(f, ⟨v, hv⟩), hvσ⟩
      linarith

/-- **Regular refinements.** If `K` is regular, `K'` has finitely many faces, and `ω' : E → 𝕜`
makes every face `s'` of `K'` a lower face of `K'.vertices ∩ convexHull 𝕜 (s : Set E)` for some
face `s` of `K`, then `K'` is regular. -/
theorem IsRegular.of_refines (hK : K.IsRegular) (hfin : K'.faces.Finite) {ω' : E → 𝕜}
    (href : ∀ s' ∈ K'.faces, ∃ s ∈ K.faces,
      (K'.vertices ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω' s') : K'.IsRegular := by
  obtain ⟨ω, hω⟩ := isRegular_iff.mp hK
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isLowerFace_of_refines hω hfin href
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  exact isRegular_iff.mpr ⟨_, h ε hε hεδ⟩

end Refinement

end Geometry.SimplicialComplex

end

section Examples

open Finset Set Geometry Geometry.SimplicialComplex

section ComplexFromFacets

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

private theorem convexHull_inter_subset_of_sep [DecidableEq E] {s t : Finset E} (ℓ : E →ᵃ[𝕜] 𝕜)
    (hs : ∀ v ∈ s, ℓ v ≤ 0) (ht : ∀ v ∈ t, 0 ≤ ℓ v) (hzero : ∀ v ∈ s, ℓ v = 0 → v ∈ t) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s ∩ t : Finset E) : Set E) := by
  rintro x ⟨hxs, hxt⟩
  obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hxs
  obtain ⟨u, hu₀, hu₁, hux⟩ := Finset.mem_convexHull'.mp hxt
  have hge : 0 ≤ ℓ (∑ v ∈ s, w v • v) := by
    rw [← hux, ℓ.map_sum_smul_of_sum_eq_one t (fun v => v) hu₁]
    exact sum_nonneg fun v hv => by
      simpa only [smul_eq_mul] using mul_nonneg (hu₀ v hv) (ht v hv)
  have hnonneg (v : E) (hv : v ∈ s) : 0 ≤ w v * (-ℓ v) :=
    mul_nonneg (hw₀ v hv) (neg_nonneg.mpr (hs v hv))
  have hsum : ∑ v ∈ s, w v * (-ℓ v) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnonneg)
    rw [ℓ.map_sum_smul_of_sum_eq_one s (fun v => v) hw₁] at hge
    simp only [mul_neg, sum_neg_distrib, neg_nonpos, smul_eq_mul] at hge ⊢
    exact hge
  refine (convex_convexHull 𝕜 _).sum_mem_of_ne_zero hw₀ hw₁ fun v hv hwv => ?_
  have h0 := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsum v hv
  have hℓ0 : ℓ v = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hwv)
  exact subset_convexHull 𝕜 _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hv, hzero v hv hℓ0⟩))

private theorem convexHull_inter_subset_of_affineIndependent [DecidableEq E] {s a b : Finset E}
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (has : a ⊆ s) (hbs : b ⊆ s) :
    convexHull 𝕜 (a : Set E) ∩ convexHull 𝕜 (b : Set E) ⊆
      convexHull 𝕜 ((a ∩ b : Finset E) : Set E) := by
  rintro x ⟨hxa, hxb⟩
  obtain ⟨w₁, hw₁₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hxa
  obtain ⟨w₂, -, hw₂, hwx⟩ := Finset.mem_convexHull'.mp hxb
  let u₁ (v : E) : 𝕜 := if v ∈ a then w₁ v else 0
  let u₂ (v : E) : 𝕜 := if v ∈ b then w₂ v else 0
  have hsum : ∑ v ∈ s, u₁ v = ∑ v ∈ s, u₂ v := by
    simp only [u₁, u₂, Finset.sum_ite_mem, Finset.inter_eq_right.mpr has,
      Finset.inter_eq_right.mpr hbs, hw₁, hw₂]
  have hpt : ∑ v ∈ s, u₁ v • v = ∑ v ∈ s, u₂ v • v := by
    simp only [u₁, u₂, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr has,
      Finset.inter_eq_right.mpr hbs, hwx]
  have heq := hs.eq_of_sum_eq_sum_subtype hsum hpt
  refine (convex_convexHull 𝕜 _).sum_mem_of_ne_zero hw₁₀ hw₁ fun v hv hwv => ?_
  have hvb : v ∈ b := by
    by_contra hnb
    have hv1 := heq v (has hv)
    simp only [u₁, u₂, hv, hnb, ↓reduceIte] at hv1
    exact hwv hv1
  exact subset_convexHull 𝕜 _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hv, hvb⟩))

private def complexOfMaximal [DecidableEq E] (ℱ : Set (Finset E))
    (hind : ∀ s ∈ ℱ, AffineIndependent 𝕜 ((↑) : s → E))
    (hinter : ∀ s ∈ ℱ, ∀ t ∈ ℱ, convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s ∩ t : Finset E) : Set E)) : SimplicialComplex 𝕜 E where
  faces := {a | a.Nonempty ∧ ∃ s ∈ ℱ, a ⊆ s}
  isRelLowerSet_faces _ ha := ⟨ha.left, fun _ hba hb => by
    obtain ⟨s, hs, has⟩ := ha.right
    exact ⟨hb, s, hs, hba.trans has⟩⟩
  indep {a} ha := by
    obtain ⟨s, hs, has⟩ := ha.right
    let emb : a ↪ s := ⟨fun x => ⟨x.val, has x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : s → E) h)⟩
    exact (hind s hs).comp_embedding emb
  inter_subset_convexHull {a b} ha hb := by
    obtain ⟨s, hs, has⟩ := ha.right
    obtain ⟨t, ht, hbt⟩ := hb.right
    rintro x ⟨hxa, hxb⟩
    have hxst : x ∈ convexHull 𝕜 ((s ∩ t : Finset E) : Set E) :=
      hinter s hs t ht ⟨convexHull_mono (Finset.coe_subset.mpr has) hxa,
        convexHull_mono (Finset.coe_subset.mpr hbt) hxb⟩
    have hxat : x ∈ convexHull 𝕜 ((a ∩ t : Finset E) : Set E) := by
      have h := convexHull_inter_subset_of_affineIndependent (hind s hs) has
        Finset.inter_subset_left ⟨hxa, hxst⟩
      rwa [← Finset.inter_assoc, Finset.inter_eq_left.mpr has] at h
    have hxab := convexHull_inter_subset_of_affineIndependent (hind t ht)
      Finset.inter_subset_right hbt ⟨hxat, hxb⟩
    rw [Finset.inter_right_comm, Finset.inter_assoc, Finset.inter_eq_left.mpr hbt] at hxab
    simpa only [Finset.coe_inter] using hxab

omit [IsStrictOrderedRing 𝕜] in
private theorem convexHull_inter_subset_of_affineEquiv [DecidableEq E] (e : E ≃ᵃ[𝕜] E)
    {s t : Finset E} (h : convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s ∩ t : Finset E) : Set E)) :
    convexHull 𝕜 ((s.image e : Finset E) : Set E) ∩
      convexHull 𝕜 ((t.image e : Finset E) : Set E) ⊆
      convexHull 𝕜 (((s.image e) ∩ (t.image e) : Finset E) : Set E) := by
  have himg (r : Finset E) : convexHull 𝕜 ((r.image e : Finset E) : Set E) =
      e '' convexHull 𝕜 (r : Set E) := by
    rw [Finset.coe_image]
    exact (e.toAffineMap.image_convexHull (r : Set E)).symm
  rw [himg s, himg t, ← Set.image_inter e.injective, ← Finset.image_inter _ _ e.injective,
    himg (s ∩ t)]
  exact image_mono h

end ComplexFromFacets

section PlaneHelpers

private def planeAff {𝕜 : Type*} [CommRing 𝕜] (a b c : 𝕜) : (𝕜 × 𝕜) →ᵃ[𝕜] 𝕜 :=
  a • (LinearMap.fst 𝕜 𝕜 𝕜).toAffineMap + b • (LinearMap.snd 𝕜 𝕜 𝕜).toAffineMap +
    AffineMap.const 𝕜 (𝕜 × 𝕜) c

private theorem planeAff_apply {𝕜 : Type*} [CommRing 𝕜] (a b c x y : 𝕜) :
    planeAff a b c (x, y) = a * x + b * y + c := by simp [planeAff]

private def rotEquiv (𝕜 : Type*) [CommRing 𝕜] : (𝕜 × 𝕜) ≃ᵃ[𝕜] (𝕜 × 𝕜) where
  toFun p := (4 - p.fst - p.snd, p.fst)
  invFun p := (p.snd, 4 - p.fst - p.snd)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext (by dsimp; ring) rfl
  linear :=
    { toFun p := (-p.fst - p.snd, p.fst)
      invFun p := (p.snd, -p.fst - p.snd)
      map_add' p q := Prod.ext (by dsimp; ring) rfl
      map_smul' r p := Prod.ext (by dsimp; ring) rfl
      left_inv p := Prod.ext rfl (by dsimp; ring)
      right_inv p := Prod.ext (by dsimp; ring) rfl }
  map_vadd' p v := Prod.ext (by dsimp; ring) rfl

private def rotIdx : Fin 7 → Fin 7
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 1 | 6 => 2

private theorem affineIndependent_triple {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {a b c : 𝕜 × 𝕜}
    (h : (b.fst - a.fst) * (c.snd - a.snd) - (b.snd - a.snd) * (c.fst - a.fst) ≠ 0) :
    AffineIndependent 𝕜 ((↑) : ({a, b, c} : Finset (𝕜 × 𝕜)) → 𝕜 × 𝕜) := by
  have hab : a ≠ b := fun heq => h (by subst heq; ring)
  have hac : a ≠ c := fun heq => h (by subst heq; ring)
  have hbc : b ≠ c := fun heq => h (by subst heq; ring)
  have hli : LinearIndependent 𝕜 ![b - a, c - a] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
    have hf1 : g 0 * (b.fst - a.fst) + g 1 * (c.fst - a.fst) = 0 := by
      simpa using congrArg Prod.fst hg
    have hf2 : g 0 * (b.snd - a.snd) + g 1 * (c.snd - a.snd) = 0 := by
      simpa using congrArg Prod.snd hg
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
      linear_combination (c.snd - a.snd) * hf1 - (c.fst - a.fst) * hf2)).resolve_right h
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
      linear_combination -(b.snd - a.snd) * hf1 + (b.fst - a.fst) * hf2)).resolve_right h
    fin_cases i <;> assumption
  let f : Fin 3 → ({a, b, c} : Finset (𝕜 × 𝕜))
    | 0 => ⟨b, by simp⟩ | 1 => ⟨a, by simp⟩ | 2 => ⟨c, by simp⟩
  let e : Fin 3 ≃ ({a, b, c} : Finset (𝕜 × 𝕜)) := Equiv.ofBijective f
    ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [f],
     fun ⟨x, hx⟩ => by
       simp only [Finset.mem_insert, Finset.mem_singleton] at hx
       rcases hx with rfl | rfl | rfl; exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]⟩
  have hcomp : ((↑) : ({a, b, c} : Finset (𝕜 × 𝕜)) → 𝕜 × 𝕜) ∘ e = ![b, a, c] := by
    funext i; fin_cases i <;> rfl
  rw [← affineIndependent_equiv e, hcomp]
  exact TauCeti.affineIndependent_iff_linearIndependent_vsub_vsub.mpr hli

private def schlegelFacet (𝕜 : Type*) [CommRing 𝕜] [DecidableEq 𝕜] : Fin 7 → Finset (𝕜 × 𝕜)
  | 0 => {(1, 1), (2, 1), (1, 2)} | 1 => {(0, 0), (4, 0), (2, 1)}
  | 2 => {(0, 0), (2, 1), (1, 1)} | 3 => {(4, 0), (0, 4), (1, 2)}
  | 4 => {(4, 0), (1, 2), (2, 1)} | 5 => {(0, 4), (0, 0), (1, 1)}
  | 6 => {(0, 4), (1, 1), (1, 2)}

private theorem image_rotEquiv_schlegelFacet {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (i : Fin 7) :
    (schlegelFacet 𝕜 i).image (rotEquiv 𝕜) = schlegelFacet 𝕜 (rotIdx i) := by
  fin_cases i <;>
    · ext p
      simp only [schlegelFacet, rotIdx, rotEquiv, AffineEquiv.coe_mk, Equiv.coe_fn_mk,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left]
      norm_num; tauto

end PlaneHelpers

section SchlegelSevenTriangles

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private theorem schlegelFacet_indep (i : Fin 7) :
    AffineIndependent 𝕜 ((↑) : (schlegelFacet 𝕜 i) → 𝕜 × 𝕜) := by
  fin_cases i <;> exact affineIndependent_triple (by norm_num)

private def schlegelInter (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] (i j : Fin 7) : Prop :=
  convexHull 𝕜 (schlegelFacet 𝕜 i : Set (𝕜 × 𝕜)) ∩
    convexHull 𝕜 (schlegelFacet 𝕜 j : Set (𝕜 × 𝕜)) ⊆
    convexHull 𝕜 ((schlegelFacet 𝕜 i ∩ schlegelFacet 𝕜 j : Finset (𝕜 × 𝕜)) : Set (𝕜 × 𝕜))

omit [IsStrictOrderedRing 𝕜] in
private theorem schlegelInter_rot {a b : Fin 7} (h : schlegelInter 𝕜 a b) :
    schlegelInter 𝕜 (rotIdx a) (rotIdx b) := by
  simpa only [schlegelInter, image_rotEquiv_schlegelFacet] using
    convexHull_inter_subset_of_affineEquiv (rotEquiv 𝕜) h

omit [IsStrictOrderedRing 𝕜] in
private theorem schlegelInter_symm {a b : Fin 7} (h : schlegelInter 𝕜 a b) :
    schlegelInter 𝕜 b a := by simpa only [schlegelInter, Set.inter_comm, Finset.inter_comm] using h

private theorem schlegel_sep {i j : Fin 7} (a b c : 𝕜)
    (h : (∀ v ∈ schlegelFacet 𝕜 i, planeAff a b c v ≤ 0) ∧
         (∀ v ∈ schlegelFacet 𝕜 j, 0 ≤ planeAff a b c v) ∧
         (∀ v ∈ schlegelFacet 𝕜 i, planeAff a b c v = 0 → v ∈ schlegelFacet 𝕜 j)) :
    schlegelInter 𝕜 i j :=
  convexHull_inter_subset_of_sep (planeAff a b c) h.left h.right.left h.right.right

private theorem schlegelInter_base :
    schlegelInter 𝕜 0 1 ∧ schlegelInter 𝕜 0 2 ∧ schlegelInter 𝕜 2 1 ∧ schlegelInter 𝕜 1 3 ∧
      schlegelInter 𝕜 1 4 ∧ schlegelInter 𝕜 1 6 ∧ schlegelInter 𝕜 2 4 :=
  ⟨schlegel_sep 1 (-2) 0 (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep 0 (-1) 1 (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep 1 (-2) 0 (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep 4 7 (-16) (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep 1 2 (-4) (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep (-2) 4 (-1) (by simp [schlegelFacet, planeAff_apply]; norm_num),
    schlegel_sep 1 2 (-4) (by simp [schlegelFacet, planeAff_apply]; norm_num)⟩

private theorem schlegelFacet_inter (i j : Fin 7) : schlegelInter 𝕜 i j := by
  obtain ⟨b01, b02, b21, b13, b14, b16, b24⟩ := schlegelInter_base (𝕜 := 𝕜)
  have r01 := schlegelInter_rot b01; have rr01 := schlegelInter_rot r01
  have r02 := schlegelInter_rot b02; have rr02 := schlegelInter_rot r02
  have r21 := schlegelInter_rot b21; have rr21 := schlegelInter_rot r21
  have r13 := schlegelInter_rot b13; have rr13 := schlegelInter_rot r13
  have r14 := schlegelInter_rot b14; have rr14 := schlegelInter_rot r14
  have r16 := schlegelInter_rot b16; have rr16 := schlegelInter_rot r16
  have r24 := schlegelInter_rot b24; have rr24 := schlegelInter_rot r24
  have hdiag (a : Fin 7) : schlegelInter 𝕜 a a := by simp [schlegelInter]
  fin_cases i <;> fin_cases j <;> first
    | exact hdiag _ | exact b01 | exact schlegelInter_symm b01 | exact r01
    | exact schlegelInter_symm r01 | exact rr01 | exact schlegelInter_symm rr01 | exact b02
    | exact schlegelInter_symm b02 | exact r02 | exact schlegelInter_symm r02 | exact rr02
    | exact schlegelInter_symm rr02 | exact b21 | exact schlegelInter_symm b21 | exact r21
    | exact schlegelInter_symm r21 | exact rr21 | exact schlegelInter_symm rr21 | exact b13
    | exact schlegelInter_symm b13 | exact r13 | exact schlegelInter_symm r13 | exact rr13
    | exact schlegelInter_symm rr13 | exact b14 | exact schlegelInter_symm b14 | exact r14
    | exact schlegelInter_symm r14 | exact rr14 | exact schlegelInter_symm rr14 | exact b16
    | exact schlegelInter_symm b16 | exact r16 | exact schlegelInter_symm r16 | exact rr16
    | exact schlegelInter_symm rr16 | exact b24 | exact schlegelInter_symm b24 | exact r24
    | exact schlegelInter_symm r24 | exact rr24 | exact schlegelInter_symm rr24

private def schlegelComplex (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    SimplicialComplex 𝕜 (𝕜 × 𝕜) :=
  complexOfMaximal (Set.range (schlegelFacet 𝕜))
    (by rintro _ ⟨i, rfl⟩; exact schlegelFacet_indep i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact schlegelFacet_inter i j)

private theorem schlegelFacet_mem_faces (i : Fin 7) :
    schlegelFacet 𝕜 i ∈ (schlegelComplex 𝕜).faces :=
  ⟨by fin_cases i <;> simp [schlegelFacet], schlegelFacet 𝕜 i, ⟨i, rfl⟩, subset_rfl⟩

private theorem finite_faces_schlegelComplex : (schlegelComplex 𝕜).faces.Finite :=
  (Set.finite_iUnion fun i => (schlegelFacet 𝕜 i).powerset.finite_toSet).subset <| by
    rintro a ⟨-, _, ⟨i, rfl⟩, has⟩
    exact mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Finset.mem_powerset.mpr has)⟩

private theorem schlegel_step {ω : (𝕜 × 𝕜) → 𝕜} {s : Finset (𝕜 × 𝕜)}
    (hs : (schlegelComplex 𝕜).vertices.IsLowerFace ω s) {p₁ p₂ p₃ q : 𝕜 × 𝕜}
    (h1 : p₁ ∈ s) (h2 : p₂ ∈ s) (h3 : p₃ ∈ s) (hqv : q ∈ (schlegelComplex 𝕜).vertices)
    (hqs : q ∉ s) (hcomb : q = (1 / 4 : 𝕜) • p₁ + (-1 / 4 : 𝕜) • p₂ + p₃) :
    (1 / 4 : 𝕜) * ω p₁ - (1 / 4 : 𝕜) * ω p₂ + ω p₃ < ω q := by
  obtain ⟨-, g, hgeq, hglt⟩ := Set.isLowerFace_iff.mp hs
  have hgq : g q = (1 / 4 : 𝕜) * g p₁ - (1 / 4 : 𝕜) * g p₂ + g p₃ := by
    rw [hcomb, g.apply_eq_linear_add_apply_zero, map_add, map_add, map_smul, map_smul,
      g.apply_eq_linear_add_apply_zero p₁, g.apply_eq_linear_add_apply_zero p₂,
      g.apply_eq_linear_add_apply_zero p₃]
    simp only [smul_eq_mul]
    ring
  rw [hgeq p₁ h1, hgeq p₂ h2, hgeq p₃ h3] at hgq
  linarith [hglt q hqv hqs]

private theorem not_isRegular_schlegelComplex : ¬ (schlegelComplex 𝕜).IsRegular := by
  intro hreg
  obtain ⟨ω, hω⟩ := isRegular_iff.mp hreg
  have hv4 : ((1, 1) : 𝕜 × 𝕜) ∈ (schlegelComplex 𝕜).vertices :=
    mem_vertices_of_mem_faces (schlegelFacet_mem_faces 0) (by simp [schlegelFacet])
  have hv5 : ((2, 1) : 𝕜 × 𝕜) ∈ (schlegelComplex 𝕜).vertices :=
    mem_vertices_of_mem_faces (schlegelFacet_mem_faces 0) (by simp [schlegelFacet])
  have hv6 : ((1, 2) : 𝕜 × 𝕜) ∈ (schlegelComplex 𝕜).vertices :=
    mem_vertices_of_mem_faces (schlegelFacet_mem_faces 0) (by simp [schlegelFacet])
  have h1 := schlegel_step (hω _ (schlegelFacet_mem_faces 1)) (p₁ := (0, 0)) (p₂ := (4, 0))
    (p₃ := (2, 1)) (q := (1, 1)) (by simp [schlegelFacet]) (by simp [schlegelFacet])
    (by simp [schlegelFacet]) hv4 (by simp [schlegelFacet]) (by ext <;> norm_num)
  have h3 := schlegel_step (hω _ (schlegelFacet_mem_faces 3)) (p₁ := (4, 0)) (p₂ := (0, 4))
    (p₃ := (1, 2)) (q := (2, 1)) (by simp [schlegelFacet]) (by simp [schlegelFacet])
    (by simp [schlegelFacet]) hv5 (by simp [schlegelFacet]) (by ext <;> norm_num)
  have h5 := schlegel_step (hω _ (schlegelFacet_mem_faces 5)) (p₁ := (0, 4)) (p₂ := (0, 0))
    (p₃ := (1, 1)) (q := (1, 2)) (by simp [schlegelFacet]) (by simp [schlegelFacet])
    (by simp [schlegelFacet]) hv6 (by simp [schlegelFacet]) (by ext <;> norm_num)
  linarith

private theorem schlegelVertex_mem_outer (x : 𝕜 × 𝕜)
    (hx : x ∈ ({(0, 0), (4, 0), (0, 4), (1, 1), (2, 1), (1, 2)} : Finset (𝕜 × 𝕜))) :
    x ∈ convexHull 𝕜 (({(0, 0), (4, 0), (0, 4)} : Finset (𝕜 × 𝕜)) : Set (𝕜 × 𝕜)) := by
  let S : Set (𝕜 × 𝕜) := ({(0, 0), (4, 0), (0, 4)} : Finset (𝕜 × 𝕜))
  have h00 : ((0, 0) : 𝕜 × 𝕜) ∈ convexHull 𝕜 S := subset_convexHull 𝕜 _ (by simp [S])
  have h40 : ((4, 0) : 𝕜 × 𝕜) ∈ convexHull 𝕜 S := subset_convexHull 𝕜 _ (by simp [S])
  have h04 : ((0, 4) : 𝕜 × 𝕜) ∈ convexHull 𝕜 S := subset_convexHull 𝕜 _ (by simp [S])
  have hmid {a b : 𝕜 × 𝕜} (ha : a ∈ convexHull 𝕜 S) (hb : b ∈ convexHull 𝕜 S) :
      (1 / 2 : 𝕜) • a + (1 / 2 : 𝕜) • b ∈ convexHull 𝕜 S :=
    convex_convexHull 𝕜 S ha hb (by norm_num) (by norm_num) (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h00
  · exact h40
  · exact h04
  · convert hmid (hmid h00 h40) (hmid h00 h04) using 1; ext <;> norm_num
  · convert hmid h40 (hmid h00 h04) using 1; ext <;> norm_num
  · convert hmid h04 (hmid h00 h40) using 1; ext <;> norm_num

/-- **Non-regularity of the seven-triangle Schlegel complex.** Over any linearly ordered field `𝕜`,
there is a finite planar simplicial complex on `(0, 0), (4, 0), (0, 4), (1, 1), (2, 1), (1, 2)`
whose maximal faces are the seven triangles `456, 125, 154, 236, 265, 314, 346` and which is not
regular (whereas relaxing `<` to `≤` in `IsLowerFace` is trivially satisfied by `ω = 0, g = 0`). -/
example : ∃ K : SimplicialComplex 𝕜 (𝕜 × 𝕜),
    K.faces.Finite ∧ ¬ K.IsRegular ∧
      ∃ ω : (𝕜 × 𝕜) → 𝕜, ∀ s ∈ K.faces, ∃ g : (𝕜 × 𝕜) →ᵃ[𝕜] 𝕜,
        (∀ x ∈ s, g x = ω x) ∧ ∀ x ∈ K.vertices, x ∉ s → g x ≤ ω x :=
  ⟨schlegelComplex 𝕜, finite_faces_schlegelComplex, not_isRegular_schlegelComplex,
    0, fun _ _ => ⟨0, fun _ _ => rfl, fun _ _ _ => le_rfl⟩⟩

/-- **Sharpness of `K.IsRegular` in `IsRegular.of_refines`.** Taking `K' = K` to be the
seven-triangle non-regular complex and `ω' = 0` satisfies finiteness and the local lower-face
hypothesis on every simplex of `K`, yet `K'` is not regular. -/
example : ∃ K K' : SimplicialComplex 𝕜 (𝕜 × 𝕜), K'.faces.Finite ∧
    (∃ ω' : (𝕜 × 𝕜) → 𝕜, ∀ s' ∈ K'.faces, ∃ s ∈ K.faces,
      (K'.vertices ∩ convexHull 𝕜 (s : Set (𝕜 × 𝕜))).IsLowerFace ω' s') ∧ ¬ K'.IsRegular := by
  refine ⟨schlegelComplex 𝕜, schlegelComplex 𝕜, finite_faces_schlegelComplex,
    ⟨0, fun s' hs' => ⟨s', hs', Set.isLowerFace_iff.mpr ?_⟩⟩, not_isRegular_schlegelComplex⟩
  refine ⟨fun x hx => ⟨mem_vertices_of_mem_faces hs' hx, subset_convexHull 𝕜 _ hx⟩,
    0, fun _ _ => rfl, fun x hx hxs => ?_⟩
  exact absurd (((schlegelComplex 𝕜).vertex_mem_convexHull_iff hx.left hs').mp hx.right) hxs

/-- **Sharpness of the local lower-face hypothesis in `IsRegular.of_refines`.** Refining the
single outer triangle `{(0, 0), (4, 0), (0, 4)}` (which is regular) by the seven-triangle Schlegel
complex keeps `K` regular, `K'` finite, and every face of `K'` inside `convexHull 𝕜 (s : Set _)`,
yet `K'` is not regular. -/
example : ∃ K K' : SimplicialComplex 𝕜 (𝕜 × 𝕜), K.IsRegular ∧ K'.faces.Finite ∧
    (∀ s' ∈ K'.faces, ∃ s ∈ K.faces,
      convexHull 𝕜 (s' : Set (𝕜 × 𝕜)) ⊆ convexHull 𝕜 (s : Set (𝕜 × 𝕜))) ∧ ¬ K'.IsRegular := by
  let outer : Finset (𝕜 × 𝕜) := {(0, 0), (4, 0), (0, 4)}
  have hind : AffineIndependent 𝕜 ((↑) : outer → 𝕜 × 𝕜) :=
    affineIndependent_triple (by norm_num)
  let K : SimplicialComplex 𝕜 (𝕜 × 𝕜) :=
    complexOfMaximal {outer} (by rintro _ rfl; exact hind) (by rintro _ rfl _ rfl; simp)
  have houter : outer ∈ K.faces := ⟨by simp [outer], outer, rfl, subset_rfl⟩
  have hsub : K.vertices ⊆ outer := fun x hx => by
    obtain ⟨-, _, rfl, hs⟩ := mem_vertices.mp hx; exact hs (Finset.mem_singleton_self x)
  have hKreg : K.IsRegular := isRegular_iff.mpr ⟨0, fun s hs => by
    obtain ⟨-, _, rfl, hsout⟩ := hs
    have hlf : K.vertices.IsLowerFace (0 : (𝕜 × 𝕜) → 𝕜) outer := Set.isLowerFace_iff.mpr
      ⟨fun x hx => mem_vertices_of_mem_faces houter hx, 0, fun _ _ => rfl,
        fun x hx hxo => absurd (hsub hx) hxo⟩
    exact hlf.of_subset (outer.finite_toSet.subset hsub) hind hsout⟩
  refine ⟨K, schlegelComplex 𝕜, hKreg, finite_faces_schlegelComplex, fun s' hs' => ?_,
    not_isRegular_schlegelComplex⟩
  obtain ⟨-, _, ⟨i, rfl⟩, hsub⟩ := hs'
  refine ⟨outer, houter, convexHull_min (fun x hx => schlegelVertex_mem_outer x ?_)
    (convex_convexHull 𝕜 _)⟩
  have hxi := hsub hx
  fin_cases i <;> simp_all [schlegelFacet] <;> tauto

end SchlegelSevenTriangles

section InfiniteSharpness

private theorem affineIndependent_pair_rat {a b : ℚ} (hab : a ≠ b) :
    AffineIndependent ℚ ((↑) : ({a, b} : Finset ℚ) → ℚ) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℚ _ ⟨a, by simp⟩, linearIndependent_iff']
  intro s g hg i hi
  have hsub : s ⊆ {⟨⟨b, by simp⟩, by simp [hab.symm]⟩} := fun x _ => by
    rcases Finset.mem_insert.mp x.val.property with hxa | hxb
    · exact absurd (Subtype.ext hxa) x.property
    · exact Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext (Finset.mem_singleton.mp hxb)))
  obtain rfl : s = {⟨⟨b, by simp⟩, by simp [hab.symm]⟩} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨i, hi⟩, fun x hx => Finset.mem_singleton.mp (hsub hx)⟩
  simp only [Finset.sum_singleton, vsub_eq_sub, smul_eq_mul, mul_eq_zero, sub_eq_zero] at hg
  rcases Finset.mem_singleton.mp hi with rfl
  exact hg.resolve_right hab.symm

private theorem convexHull_pair_rat {a b : ℚ} (h : a ≤ b) :
    convexHull ℚ (({a, b} : Finset ℚ) : Set ℚ) = Set.Icc a b := by
  rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc h]

private def infSeq (n : ℕ) : ℚ := 1 + ((n : ℚ) + 1)⁻¹
private theorem infSeq_gt (n : ℕ) : 1 < infSeq n :=
  lt_add_of_pos_right 1 (inv_pos.mpr (by positivity))
private theorem infSeq_le (n : ℕ) : infSeq n ≤ 2 := by
  have h1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
  linarith [inv_le_one_of_one_le₀ h1, show infSeq n = 1 + ((n : ℚ) + 1)⁻¹ from rfl]
private theorem infSeq_injective : Function.Injective infSeq := fun _ _ h =>
  Nat.cast_injective (add_right_cancel (inv_injective (add_left_cancel h)))

private def infCoarse : SimplicialComplex ℚ ℚ :=
  complexOfMaximal {({0, 1} : Finset ℚ), ({1, 2} : Finset ℚ)}
    (by rintro _ (rfl | rfl) <;> exact affineIndependent_pair_rat (by norm_num))
    (by
      have hsep := convexHull_inter_subset_of_sep (s := {0, 1}) (t := {1, 2})
        (AffineMap.id ℚ ℚ - AffineMap.const ℚ ℚ (1 : ℚ)) (by simp) (by simp) (by simp)
      rintro _ (rfl | rfl) _ (rfl | rfl)
      exacts [by simp, hsep, by simpa only [Set.inter_comm, Finset.inter_comm] using hsep, by simp])

private def infFine : SimplicialComplex ℚ ℚ :=
  complexOfMaximal (insert ({0, 1 / 2} : Finset ℚ) (Set.range fun n => ({infSeq n} : Finset ℚ)))
    (by
      rintro _ (rfl | ⟨n, rfl⟩)
      exacts [affineIndependent_pair_rat (by norm_num), affineIndependent_of_subsingleton _ _])
    (by
      have hsep (n : ℕ) := convexHull_inter_subset_of_sep (s := {0, 1 / 2}) (t := {infSeq n})
        (AffineMap.id ℚ ℚ - AffineMap.const ℚ ℚ (1 : ℚ)) (by simp; norm_num)
        (by simp; linarith [infSeq_gt n]) (by simp; norm_num)
      rintro _ (rfl | ⟨m, rfl⟩) _ (rfl | ⟨n, rfl⟩)
      · simp
      · exact hsep n
      · simpa only [Set.inter_comm, Finset.inter_comm] using hsep m
      · by_cases hmn : m = n
        · subst hmn; simp
        · simp only [Finset.coe_singleton, convexHull_singleton]
          rintro x ⟨hxm, hxn⟩; exact absurd (infSeq_injective (hxm.symm.trans hxn)) hmn)

private theorem infCoarse_isLowerFace (s : Finset ℚ) (hs : s ∈ infCoarse.faces) :
    infCoarse.vertices.IsLowerFace (fun x => |x - 1|) s := by
  have hKV : infCoarse.vertices = {0, 1, 2} := by
    ext x
    simp only [mem_vertices, infCoarse, complexOfMaximal, Set.mem_ofPred_eq,
      Finset.singleton_nonempty, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.singleton_subset_iff]
    refine ⟨fun ⟨_, h, hx⟩ => ?_, ?_⟩
    · rcases h with rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
    · rintro (rfl | rfl | rfl)
      exacts [⟨{0, 1}, Or.inl rfl, by simp⟩, ⟨{0, 1}, Or.inl rfl, by simp⟩,
        ⟨{1, 2}, Or.inr rfl, by simp⟩]
  have hfinV : infCoarse.vertices.Finite := by rw [hKV]; simp
  have hsub1 : (∀ x ∈ infCoarse.vertices, x = 0 ∨ x = 1 ∨ x = 2) := fun x hx => by
    rw [hKV] at hx; exact hx
  have hlf01 : infCoarse.vertices.IsLowerFace (fun x => |x - 1|) {0, 1} :=
    Set.isLowerFace_iff.mpr ⟨by rw [hKV]; simp, AffineMap.const ℚ ℚ (1 : ℚ) - AffineMap.id ℚ ℚ,
      by simp, fun x hx hxs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxs
        rcases hsub1 x hx with rfl | rfl | rfl <;> simp_all; norm_num⟩
  have hlf12 : infCoarse.vertices.IsLowerFace (fun x => |x - 1|) {1, 2} :=
    Set.isLowerFace_iff.mpr ⟨by rw [hKV]; simp, AffineMap.id ℚ ℚ - AffineMap.const ℚ ℚ (1 : ℚ),
      by simp; norm_num, fun x hx hxs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxs
        rcases hsub1 x hx with rfl | rfl | rfl <;> simp_all⟩
  obtain ⟨-, _, (rfl | rfl), hsub⟩ := hs
  · exact hlf01.of_subset hfinV (affineIndependent_pair_rat (by norm_num)) hsub
  · exact hlf12.of_subset hfinV (affineIndependent_pair_rat (by norm_num)) hsub

private def infW' (x : ℚ) : ℚ := if x ≤ 1 then 0 else (x - 1) ^ 2 - 1

private theorem infFine_refines (s' : Finset ℚ) (hs' : s' ∈ infFine.faces) :
    ∃ s ∈ infCoarse.faces, (infFine.vertices ∩ convexHull ℚ (s : Set ℚ)).IsLowerFace infW' s' := by
  have hK'V (x : ℚ) (hx : x ∈ infFine.vertices) : x = 0 ∨ x = 1 / 2 ∨ ∃ n, x = infSeq n := by
    obtain ⟨-, _, (rfl | ⟨n, rfl⟩), hsub⟩ := mem_vertices.mp hx
    · have h := hsub (Finset.mem_singleton_self x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact h.imp_right Or.inl
    · exact Or.inr (Or.inr ⟨n, Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self x))⟩)
  obtain ⟨hne, _, (rfl | ⟨n, rfl⟩), hsub⟩ := hs'
  · refine ⟨{0, 1}, ⟨by simp, {0, 1}, by simp, subset_rfl⟩, ?_⟩
    have hA : infFine.vertices ∩ convexHull ℚ (({0, 1} : Finset ℚ) : Set ℚ) = {0, 1 / 2} := by
      ext x; rw [convexHull_pair_rat (by norm_num)]
      refine ⟨fun ⟨hxV, hxI⟩ => ?_, fun hx => ?_⟩
      · rcases hK'V x hxV with rfl | rfl | ⟨n, rfl⟩
        exacts [by simp, by simp, by linarith [infSeq_gt n, hxI.right]]
      · rcases hx with rfl | rfl <;>
          exact ⟨mem_vertices.mpr ⟨by simp, {0, 1 / 2}, by simp, by simp⟩, by norm_num⟩
    rw [hA]
    have hlf0 : ({0, 1 / 2} : Set ℚ).IsLowerFace infW' {0, 1 / 2} :=
      Set.isLowerFace_iff.mpr ⟨by simp, 0, by simp [infW']; norm_num, fun x hx hxs => by simp_all⟩
    exact hlf0.of_subset (by simp) (affineIndependent_pair_rat (by norm_num)) hsub
  · obtain rfl : s' = {infSeq n} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun y hy => Finset.mem_singleton.mp (hsub hy)⟩
    refine ⟨{1, 2}, ⟨by simp, {1, 2}, by simp, subset_rfl⟩, Set.isLowerFace_iff.mpr
      ⟨fun x hx => ?_, (2 * (infSeq n - 1)) • (AffineMap.id ℚ ℚ - AffineMap.const ℚ ℚ (infSeq n)) +
          AffineMap.const ℚ ℚ ((infSeq n - 1) ^ 2 - 1), fun x hx => ?_, fun x ⟨hxV, hxI⟩ hxs => ?_⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      refine ⟨mem_vertices.mpr ⟨by simp, {infSeq n}, by simp, subset_rfl⟩, ?_⟩
      rw [convexHull_pair_rat (by norm_num)]; exact ⟨(infSeq_gt n).le, infSeq_le n⟩
    · obtain rfl := Finset.mem_singleton.mp hx; simp [infW', not_le.mpr (infSeq_gt n)]
    · rw [convexHull_pair_rat (by norm_num)] at hxI
      have hgt : 1 < x := by
        rcases hK'V x hxV with rfl | rfl | ⟨m, rfl⟩
        exacts [by linarith [hxI.left], by linarith [hxI.left], infSeq_gt m]
      have hsq : 0 < (x - infSeq n) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => hxs (Finset.mem_singleton.mpr h))
      simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, AffineMap.id_apply, AffineMap.const_apply, smul_eq_mul, infW',
        not_le.mpr hgt, ↓reduceIte]
      nlinarith

private theorem infCoarse_piecewiseAffine_eq :
    EqOn (infCoarse.piecewiseAffine (fun y => |y - 1|))
      ((AffineMap.const ℚ ℚ (1 : ℚ) - AffineMap.id ℚ ℚ : ℚ →ᵃ[ℚ] ℚ))
      (convexHull ℚ (({0, 1} : Finset ℚ) : Set ℚ)) ∧
    EqOn (infCoarse.piecewiseAffine (fun y => |y - 1|))
      ((AffineMap.id ℚ ℚ - AffineMap.const ℚ ℚ (1 : ℚ) : ℚ →ᵃ[ℚ] ℚ))
      (convexHull ℚ (({1, 2} : Finset ℚ) : Set ℚ)) := by
  have h01 : ({0, 1} : Finset ℚ) ∈ infCoarse.faces := ⟨by simp, {0, 1}, by simp, subset_rfl⟩
  have h12 : ({1, 2} : Finset ℚ) ∈ infCoarse.faces := ⟨by simp, {1, 2}, by simp, subset_rfl⟩
  refine ⟨eqOn_piecewiseAffine_of_eqOn h01 fun v hv => ?_,
    eqOn_piecewiseAffine_of_eqOn h12 fun v hv => ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp; norm_num

private theorem infFine_not_lowerFace_perturb {ε : ℚ} (hε : 0 < ε) :
    ¬ infFine.vertices.IsLowerFace
      (fun x => infCoarse.piecewiseAffine (fun y => |y - 1|) x + ε * infW' x) {0, 1 / 2} := by
  intro hlf
  obtain ⟨-, g, hgeq, hglt⟩ := Set.isLowerFace_iff.mp hlf
  have ⟨hleft, hright⟩ := infCoarse_piecewiseAffine_eq
  have hg_eq : g = AffineMap.const ℚ ℚ (1 : ℚ) - AffineMap.id ℚ ℚ := by
    have hg0 : g 0 = 1 := by
      have h := hgeq 0 (by simp)
      rw [hleft (by rw [convexHull_pair_rat (by norm_num)]; norm_num)] at h; simpa [infW'] using h
    have hg1 : g (1 / 2) = 1 / 2 := by
      have h := hgeq (1 / 2) (by simp)
      rw [hleft (by rw [convexHull_pair_rat (by norm_num)]; norm_num)] at h
      have hle : (1 / 2 : ℚ) ≤ 1 := by norm_num
      simp only [infW', hle, ↓reduceIte, mul_zero, add_zero] at h
      have h' : g (1 / 2) = (1 : ℚ) - 1 / 2 := by simpa using h
      linarith
    exact AffineMap.ext_of_ne (a := (0 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by simp [hg0])
      (by rw [hg1]; simp; norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 / ε) 2)
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by linarith [le_max_right (4 / ε) 2]
  set t : ℚ := ((n : ℚ) + 1)⁻¹
  have ht0 : 0 < t := inv_pos.mpr hpos
  have ht1 : t < ε / 4 := by
    rw [inv_lt_comm₀ hpos (by positivity)]
    simpa [div_eq_mul_inv] using (by linarith [le_max_left (4 / ε) 2] : 4 / ε < (n : ℚ) + 1)
  have ht2 : t < 1 / 2 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]; linarith [le_max_right (4 / ε) 2]
  have hlt := hglt (infSeq n) (mem_vertices.mpr ⟨by simp, {infSeq n}, by simp, subset_rfl⟩)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by linarith [infSeq_gt n], by linarith [infSeq_gt n]⟩)
  have hmem12 : infSeq n ∈ convexHull ℚ (({1, 2} : Finset ℚ) : Set ℚ) := by
    rw [convexHull_pair_rat (by norm_num)]; exact ⟨(infSeq_gt n).le, infSeq_le n⟩
  rw [hg_eq, hright hmem12] at hlt
  simp only [FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, AffineMap.id_apply, infW',
    not_le.mpr (infSeq_gt n), ↓reduceIte] at hlt
  rw [show infSeq n - 1 = t by simp [infSeq, t], show 1 - infSeq n = -t by simp [infSeq, t]] at hlt
  have ht2sq : t ^ 2 < 1 / 4 := by nlinarith
  nlinarith

/-- **Sharpness of `K'.faces.Finite` in `exists_pos_forall_isLowerFace_of_refines`.** For the
regular complex `infCoarse` with edges `{0, 1}` and `{1, 2}` and heights `ω x = |x - 1|`, the
infinite refinement `infFine` with edge `{0, 1/2}` and singletons `{1 + 1 / (n + 1)}` (`n : ℕ`) is
locally regular for `infW'`, yet no `ε > 0` makes `{0, 1/2}` a lower face of `infFine.vertices` for
`infCoarse.piecewiseAffine ω + ε * infW'`. -/
example : ∃ (K K' : SimplicialComplex ℚ ℚ) (ω ω' : ℚ → ℚ),
    (∀ s ∈ K.faces, K.vertices.IsLowerFace ω s) ∧
    (∀ s' ∈ K'.faces, ∃ s ∈ K.faces,
      (K'.vertices ∩ convexHull ℚ (s : Set ℚ)).IsLowerFace ω' s') ∧
    ∀ ε : ℚ, 0 < ε →
      ¬ K'.vertices.IsLowerFace (fun x => K.piecewiseAffine ω x + ε * ω' x) {0, 1 / 2} :=
  ⟨infCoarse, infFine, fun x => |x - 1|, infW', infCoarse_isLowerFace, infFine_refines,
    fun _ hε => infFine_not_lowerFace_perturb hε⟩

end InfiniteSharpness

end Examples
