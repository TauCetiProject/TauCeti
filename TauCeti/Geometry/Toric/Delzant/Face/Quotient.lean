/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Face.Basic
public import TauCeti.LinearAlgebra.LinearIndependent.Quotient

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Faces of Delzant polytopes are Delzant polytopes

Let `Δ = {x ∈ V* | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope (`TauCeti.Toric.IsDelzant`)
for an integral lattice `i : N →+ V`, and let `F_s` be a nonempty face, cut out by a set `s` of
facets (`TauCeti.Toric.facetFace`). In a symplectic toric manifold with moment polytope `Δ`, the
points over the relative interior of `F_s` have isotropy the subtorus `T_s` whose Lie algebra is
spanned by the normals `u j`, `j ∈ s`, and the preimage of `F_s` carries an action of the quotient
torus `T / T_s`. This file proves the polytope side of that picture: `F_s` is itself a Delzant
polytope, for the quotient lattice `N ⧸ span_ℤ {u j | j ∈ s}` of `T / T_s`.

**The facets meeting a face.** Consider the facets `m ∉ s` meeting `F_s`, those for which
`F_(s ∪ {m})` is nonempty (`TauCeti.Toric.faceFacets`). Within the affine subspace
`⟨x, u j⟩ = c j`, `j ∈ s`, the other inequalities are redundant: `F_s` is cut out there by the
inequalities of these facets alone (`TauCeti.Toric.facetFace_eq_setOf_faceFacets`), an instance of
`TauCeti.polyhedron_inter_setOf_subset_activeSet_eq_of_nonempty` for any finite facet presentation.
For a general presentation such a facet may meet `F_s` only in a lower-dimensional face; for a
Delzant polytope the faces `F_(s ∪ {m})` are exactly the facets of `F_s`, as the quotient
presentation below shows.

**The quotient presentation.** Let `f : N →+ N'` be onto with kernel `span_ℤ {u j | j ∈ s}`, and
`g : V →L[ℝ] V'` onto with kernel inside `span_ℝ {i (u j) | j ∈ s}`, compatible with lattice maps,
`g ∘ i = i' ∘ f`. For instance `f` and `g` are the quotient maps by these spans. Dually,
`y ↦ y ∘ g` identifies `V'*` with the covectors of `V` vanishing on the normals in `s`, the
direction of `F_s`. Choose a base point `x₀` with `⟨x₀, u j⟩ = c j` for `j ∈ s`, such as a point
of `F_s`. Then

`F_s = x₀ + {y ∘ g | c m - ⟨x₀, u m⟩ ≤ ⟨y, f (u m)⟩ for every m ∈ faceFacets}`

(`TauCeti.Toric.facetFace_eq_image_facetPolyhedron`), and this presentation, with normals
`f (u m)` and support constants `c m - ⟨x₀, u m⟩`, is Delzant
(`TauCeti.Toric.IsDelzant.isDelzant_face`), for the lattice map `i'`, which is again an integral
lattice (`TauCeti.Toric.IsDelzant.isIntegralLattice_face`). At a vertex `v` of `F_s`, a
vertex of `Δ`, the normals `u j` of the facets through `v` form a basis of `N` containing the
normals in `s`, so the images of the others form a basis of `N'`
(`LinearIndepOn.comp_sdiff_of_ker_le_span`, `Submodule.span_image_comp_sdiff_eq_top`); these are
the normals of the facets of `F_s` through `v`. Each facet `m ∉ s` meeting `F_s` has a point lying
on exactly the facets `s ∪ {m}` of `Δ` (`TauCeti.Toric.IsDelzant.exists_activeSet_eq`), where `m`
is the only active facet of the quotient presentation.

## Main definitions

* `TauCeti.Toric.faceFacets i u c s`: the facets outside `s` meeting the face `F_s`.

## Main results

* `TauCeti.Toric.facetFace_eq_setOf_faceFacets`: within the affine subspace cut out by the facets
  in `s`, a nonempty face is cut out by the facets meeting it.
* `TauCeti.Toric.facetFace_eq_image_facetPolyhedron`: the face is the translate of the polyhedron
  of the quotient presentation.
* `TauCeti.Toric.preimage_facetFace_eq_facetPolyhedron`: that polyhedron is the set of covectors
  `y` with `x₀ + y ∘ g` on the face; this needs no condition on the kernel of `g`.
* `TauCeti.Toric.range_eq_facetPolyhedron_of_add_comp_eq`: a map `ν` with `x₀ + ν ∘ g` onto the
  face, for surjective `g`, maps onto that polyhedron.
* `TauCeti.Toric.image_val_preimage_activeSet`: at a point of the face, the facets meeting the face
  through it are the facets of `Δ` through it outside `s`.
* `TauCeti.Toric.IsDelzant.isDelzant_face`: a nonempty face of a Delzant polytope is a Delzant
  polytope for the quotient lattice.
* `TauCeti.Toric.IsDelzant.isIntegralLattice_face`: the quotient lattice map is an
  integral lattice.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

open Set

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {s : Set ι} {x x₀ : StrongDual ℝ V}

/-! ### The facets meeting a face -/

variable (i u c) in
/-- The facets outside `s` meeting the face `F_s` cut out by a set `s` of facets: the facets
`m ∉ s` for which `F_(s ∪ {m})` is nonempty. For a simple presentation, such as a Delzant
polytope, these index the facets of `F_s`; in general such a facet may meet `F_s` only in a
lower-dimensional face. -/
def faceFacets (s : Set ι) : Set ι :=
  {m | m ∉ s ∧ (facetFace i u c (insert m s)).Nonempty}

@[simp]
theorem mem_faceFacets {m : ι} :
    m ∈ faceFacets i u c s ↔ m ∉ s ∧ (facetFace i u c (insert m s)).Nonempty :=
  Iff.rfl

/-- A facet outside `s` through a point of the face `F_s` meets `F_s`. -/
theorem mem_faceFacets_of_mem_activeSet (hx : x ∈ facetFace i u c s) {m : ι}
    (hm : m ∈ activeSet (facetPairing i u) c x) (hms : m ∉ s) : m ∈ faceFacets i u c s :=
  ⟨hms, x, mem_facetFace.2 ⟨(mem_facetFace.1 hx).1,
    forall_mem_insert.2 ⟨mem_activeSet_facetPairing.1 hm, (mem_facetFace.1 hx).2⟩⟩⟩

/-- The facets meeting `F_s` in `faceFacets i u c s` are not in `s`. -/
theorem notMem_of_mem_faceFacets {m : ι} (hm : m ∈ faceFacets i u c s) : m ∉ s :=
  hm.1

/-- **Faces are cut out by the facets meeting them.** Within the affine subspace of the facets in
`s`, a nonempty face `F_s` of a finite facet presentation is cut out by the inequalities of the
facets `faceFacets i u c s` outside `s` meeting it; the inequalities of the other facets are
redundant there. -/
theorem facetFace_eq_setOf_faceFacets [Finite ι] (hs : (facetFace i u c s).Nonempty) :
    facetFace i u c s =
      {x | (∀ j ∈ s, x (i (u j)) = c j) ∧ ∀ m ∈ faceFacets i u c s, c m ≤ x (i (u m))} := by
  rw [facetFace_def, facetPolyhedron_eq_polyhedron] at hs ⊢
  rw [polyhedron_inter_setOf_subset_activeSet_eq_of_nonempty hs]
  simp [faceFacets, facetFace_def, facetPolyhedron_eq_polyhedron]

/-! ### The quotient presentation of a face -/

section LatticeMap

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'}

/-- An additive map with kernel `span_ℤ (u '' s)` has this kernel as a `ℤ`-linear map. -/
private theorem ker_toIntLinearMap_eq_span
    (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup) :
    LinearMap.ker f.toIntLinearMap = Submodule.span ℤ (u '' s) := by
  rw [AddMonoidHom.coe_toIntLinearMap_ker, hf, Submodule.toAddSubgroup_toIntSubmodule]

/-- An additive map with kernel `span_ℤ (u '' s)` kills the normals in `s`. -/
private theorem map_eq_zero_of_ker_eq_span
    (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup) : ∀ j ∈ s, f (u j) = 0 :=
  fun _ hj ↦ LinearMap.mem_ker.1
    ((ker_toIntLinearMap_eq_span hf).ge (Submodule.subset_span (mem_image_of_mem u hj)))

/-- **The face polyhedron of the quotient presentation.** Let `f : N →+ N'` kill the normals in
`s`, and let `g : V →L[ℝ] V'` satisfy `g ∘ i = i' ∘ f`. For a nonempty face `F_s` and a point `x₀`
on the facets in `s`, the covectors `y` of `V'` with `x₀ + y ∘ g ∈ F_s` form the polyhedron with
normals `f (u m)` and support constants `c m - ⟨x₀, u m⟩`, for the facets `m ∉ s` meeting `F_s`. -/
theorem preimage_facetFace_eq_facetPolyhedron [Finite ι] (hfg : ∀ n, g (i n) = i' (f n))
    (hf : ∀ j ∈ s, f (u j) = 0) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    (fun y : StrongDual ℝ V' ↦ x₀ + y.comp g) ⁻¹' facetFace i u c s =
      facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m)) fun m ↦ c m - x₀ (i (u m)) := by
  rw [facetFace_eq_setOf_faceFacets hs]
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mem_facetPolyhedron, Subtype.forall, add_apply,
    ContinuousLinearMap.comp_apply, hfg]
  refine ⟨fun h m hm ↦ by linarith [h.2 m hm], fun h ↦ ⟨fun j hj ↦ by simp [hf j hj, hx₀ j hj],
    fun m hm ↦ by linarith [h m hm]⟩⟩

/-- **Maps onto a face, read in the quotient presentation.** Let `f : N →+ N'` kill the normals
in `s`, let `g : V →L[ℝ] V'` be surjective with `g ∘ i = i' ∘ f`, and let `x₀` lie on the facets
in `s` of a nonempty face `F_s`. If two maps `μ : Z → V*` and `ν : Z → V'*` satisfy
`μ z = x₀ + ν z ∘ g` and `μ` has image `F_s`, then `ν` has image the polyhedron with normals
`f (u m)` and support constants `c m - ⟨x₀, u m⟩`, for the facets `m ∉ s` meeting `F_s`. -/
theorem range_eq_facetPolyhedron_of_add_comp_eq [Finite ι] {Z : Type*} {μ : Z → StrongDual ℝ V}
    {ν : Z → StrongDual ℝ V'} (hg : Function.Surjective g) (hfg : ∀ n, g (i n) = i' (f n))
    (hf : ∀ j ∈ s, f (u j) = 0) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) (hμ : range μ = facetFace i u c s)
    (hνμ : ∀ z, x₀ + (ν z).comp g = μ z) :
    range ν =
      facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m)) fun m ↦ c m - x₀ (i (u m)) := by
  rw [← preimage_facetFace_eq_facetPolyhedron hfg hf hs hx₀, ← hμ]
  ext y
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨z, ContinuousLinearMap.ext fun w ↦ ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (hνμ z).symm⟩
  · -- `ν z` and `y` agree after composing with the surjection `g`.
    obtain ⟨v, rfl⟩ := hg w
    exact DFunLike.congr_fun (add_left_cancel ((hνμ z).trans hz)) v

/-- **A face as a polyhedron of the quotient.** Let `f : N →+ N'` kill the normals in `s`, and
let `g : V →L[ℝ] V'` map to a finite-dimensional space, with kernel inside the span of the
normals `i (u j)`, `j ∈ s`, and `g ∘ i = i' ∘ f`. For a nonempty face `F_s` and a point `x₀` on
the facets in `s`, the face is the translate by `x₀` of the image under `y ↦ y ∘ g` of the
polyhedron with normals `f (u m)` and support constants `c m - ⟨x₀, u m⟩`, for the facets `m ∉ s`
meeting `F_s`. -/
theorem facetFace_eq_image_facetPolyhedron [Finite ι] [FiniteDimensional ℝ V']
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : ∀ j ∈ s, f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hs : (facetFace i u c s).Nonempty) (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    facetFace i u c s = (fun y : StrongDual ℝ V' ↦ x₀ + y.comp g) ''
      facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m)) fun m ↦ c m - x₀ (i (u m)) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (image_subset_iff.2 (preimage_facetFace_eq_facetPolyhedron hfg hf hs hx₀).ge)
  rw [facetFace_eq_setOf_faceFacets hs] at hx
  obtain ⟨hxs, hxF⟩ := hx
  -- The covector `x - x₀` kills the kernel of `g`, so it factors through `g`.
  have hker : (x - x₀).toLinearMap ∈ (LinearMap.ker g.toLinearMap).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ LinearMap.mem_ker.1 <|
      (Submodule.span_le (p := LinearMap.ker (x - x₀).toLinearMap)).2 ?_ (hg hv)
    rintro _ ⟨j, hj, rfl⟩
    simp [hxs j hj, hx₀ j hj]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨y, hy⟩ := hker
  have hyg (v : V) : y (g v) = (x - x₀) v := LinearMap.congr_fun hy v
  refine ⟨LinearMap.toContinuousLinearMap y, mem_facetPolyhedron.2 fun m ↦ ?_, ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', ← hfg, hyg]
    simpa using hxF m m.property
  · ext v
    simp [hyg]

/-- The facets of the quotient presentation active at `y` are the facets outside `s` meeting `F_s`
that are active at `x₀ + y ∘ g` for the presentation of `Δ`. -/
theorem activeSet_facetPairing_face (hfg : ∀ n, g (i n) = i' (f n)) (y : StrongDual ℝ V') :
    activeSet (facetPairing i' fun m : faceFacets i u c s ↦ f (u m))
        (fun m ↦ c m - x₀ (i (u m))) y =
      Subtype.val ⁻¹' activeSet (facetPairing i u) c (x₀ + y.comp g) := by
  ext m
  simp only [mem_activeSet_facetPairing, mem_preimage, add_apply,
    ContinuousLinearMap.comp_apply, hfg]
  constructor <;> intro h <;> linarith

end LatticeMap

/-- At a point `x` of `F_s`, the facets meeting `F_s` that pass through `x`, read as facets of `Δ`,
are the facets of `Δ` through `x` outside `s`. -/
theorem image_val_preimage_activeSet (hx : x ∈ facetFace i u c s) :
    Subtype.val '' (Subtype.val ⁻¹' activeSet (facetPairing i u) c x : Set (faceFacets i u c s)) =
      activeSet (facetPairing i u) c x \ s := by
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  exact Subset.antisymm (fun _ hm ↦ ⟨hm.1, notMem_of_mem_faceFacets hm.2⟩)
    fun _ hm ↦ ⟨hm.1, mem_faceFacets_of_mem_activeSet hx hm.1 hm.2⟩

/-! ### The face of a Delzant polytope is Delzant -/

namespace IsDelzant

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'}

/-- The polyhedron of the quotient presentation of a nonempty face of a Delzant polytope is
bounded: it is the preimage of the compact face under the closed embedding `y ↦ x₀ + y ∘ g`. -/
private theorem isBounded_face [Finite ι] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (hΔ : IsDelzant i u c)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : ∀ j ∈ s, f (u j) = 0)
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    Bornology.IsBounded (facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m))
      fun m ↦ c m - x₀ (i (u m))) := by
  set L : StrongDual ℝ V' →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V V' ℝ).flip g
  have hL : LinearMap.ker L.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 fun _ _ ↦ (ContinuousLinearMap.cancel_right hgs).1
  have hemb : Topology.IsClosedEmbedding fun y : StrongDual ℝ V' ↦ x₀ + y.comp g :=
    (Homeomorph.addLeft x₀).isClosedEmbedding.comp (LinearMap.isClosedEmbedding_of_injective hL)
  have hF : IsCompact (facetFace i u c s) :=
    hΔ.isCompact.of_isClosed_subset (isClosed_facetFace s) (facetFace_subset_facetPolyhedron s)
  rw [← preimage_facetFace_eq_facetPolyhedron hfg hf hs hx₀]
  exact (hemb.isCompact_preimage hF).isBounded

/-- **Vertices of the quotient presentation.** A vertex `y` of the quotient presentation of a
nonempty face `F_s` of a Delzant polytope gives the vertex `x₀ + y ∘ g` of `Δ`, and the normals of
the facets of `F_s` through it map to a basis of `N'`: `y` is a smooth vertex. -/
private theorem isSmoothVertex_face [Finite ι] [FiniteDimensional ℝ V'] (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup)
    (hfs : Function.Surjective f)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) {y : StrongDual ℝ V'}
    (hy : y ∈ (facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m))
      fun m ↦ c m - x₀ (i (u m))).extremePoints ℝ) :
    IsSmoothVertex i' (fun m : faceFacets i u c s ↦ f (u m)) (fun m ↦ c m - x₀ (i (u m))) y := by
  have := hi.finiteDimensional
  have hf₀ := map_eq_zero_of_ker_eq_span hf
  obtain ⟨hyP, hspan⟩ := mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hy
  set x := x₀ + y.comp g
  have hxF : x ∈ facetFace i u c s :=
    facetFace_eq_image_facetPolyhedron hfg hf₀ hg hs hx₀ ▸ mem_image_of_mem _ hyP
  have hxs : s ⊆ activeSet (facetPairing i u) c x :=
    fun j hj ↦ mem_activeSet_facetPairing.2 ((mem_facetFace.1 hxF).2 j hj)
  -- The facets of `F_s` through `y` are the facets of `Δ` through `x` outside `s`.
  have hT : Subtype.val '' activeSet (facetPairing i' fun m : faceFacets i u c s ↦ f (u m))
      (fun m ↦ c m - x₀ (i (u m))) y = activeSet (facetPairing i u) c x \ s := by
    rw [activeSet_facetPairing_face hfg, image_val_preimage_activeSet hxF]
  -- The point `x` is a vertex of `Δ`: its active normals and the kernel of `g` span `V`.
  have hxv : x ∈ (facetPolyhedron i u c).extremePoints ℝ := by
    refine mem_extremePoints_facetPolyhedron_iff_span_eq_top.2 ⟨(mem_facetFace.1 hxF).1, ?_⟩
    set S := Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (facetPairing i u) c x)
    have hkerS : LinearMap.ker g.toLinearMap ≤ S :=
      hg.trans (Submodule.span_mono (image_mono hxs))
    have hmap : S.map g.toLinearMap = ⊤ := by
      refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨i (u m), Submodule.subset_span ⟨m, ?_, rfl⟩, by simp [hfg]⟩
      exact (Set.ext_iff.1 (activeSet_facetPairing_face hfg y) m).1 hm
    rw [← Submodule.comap_map_eq_self hkerS, hmap, Submodule.comap_top]
  -- The normals at `x` form a basis of `N`; the images of those outside `s` form one of `N'`.
  obtain ⟨hli, hsp⟩ := isSmoothVertex_iff_linearIndepOn.1 (hΔ.isSmoothVertex x hxv)
  refine isSmoothVertex_iff_linearIndepOn.2 ⟨?_, ?_⟩
  · refine LinearIndepOn.comp_of_image (v := fun j ↦ f (u j)) (f := Subtype.val) ?_
      Subtype.val_injective.injOn
    rw [hT]
    exact hli.comp_sdiff_of_ker_le_span (φ := f.toIntLinearMap) hxs
      (ker_toIntLinearMap_eq_span hf).le
  · rw [← image_image (fun j ↦ f (u j)) Subtype.val, hT]
    exact Submodule.span_image_comp_sdiff_eq_top (φ := f.toIntLinearMap) hsp hfs hf₀

/-- **The faces of a Delzant polytope are Delzant.** Let `F_s` be a nonempty face of a Delzant
polytope for an integral lattice `i : N →+ V`. Let `f : N →+ N'` be onto with kernel the span of
the normals `u j`, `j ∈ s`, and `g : V →L[ℝ] V'` onto with kernel inside the real span of the
normals in `s`, with `g ∘ i = i' ∘ f`; for instance the quotient maps by these spans. For a point
`x₀` on the facets in `s`, the presentation of `F_s - x₀` indexed by the facets `m` of `F_s`,
with normals `f (u m)` and support constants `c m - ⟨x₀, u m⟩`, is Delzant for `i'`. -/
theorem isDelzant_face [Finite ι] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup)
    (hfs : Function.Surjective f)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    IsDelzant i' (fun m : faceFacets i u c s ↦ f (u m)) fun m ↦ c m - x₀ (i (u m)) := by
  have := hi.finiteDimensional
  have : FiniteDimensional ℝ V' := Module.Finite.of_surjective g.toLinearMap hgs
  have hf₀ := map_eq_zero_of_ker_eq_span hf
  refine ⟨isBounded_face hΔ hfg hf₀ hgs hs hx₀,
    fun y hy ↦ isSmoothVertex_face hΔ hi hfg hf hfs hg hs hx₀ hy, fun m ↦ ?_⟩
  -- A facet `m ∉ s` meeting `F_s` has a point on exactly the facets `s ∪ {m}` of `Δ`, whose
  -- active facets in the quotient presentation are `{m}`.
  obtain ⟨z, hzP, hz⟩ := hΔ.exists_activeSet_eq hi (mem_faceFacets.1 m.property).2
  have hzF : z ∈ facetFace i u c s := mem_facetFace.2 ⟨hzP, fun j hj ↦
    mem_activeSet_facetPairing.1 (hz ▸ mem_insert_of_mem _ hj)⟩
  obtain ⟨y, hy, rfl⟩ := facetFace_eq_image_facetPolyhedron hfg hf₀ hg hs hx₀ ▸ hzF
  refine ⟨y, hy, ?_⟩
  rw [activeSet_facetPairing_face hfg, hz]
  ext m'
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    or_iff_left_iff_imp]
  exact fun h ↦ absurd h (notMem_of_mem_faceFacets m'.property)

/-- **The quotient of an integral lattice by the normals of a face.** For a nonempty face `F_s`
of a Delzant polytope for an integral lattice `i : N →+ V`, let `f : N →+ N'` be onto with kernel
the span of the normals `u j`, `j ∈ s`, and `g : V →L[ℝ] V'` onto with kernel inside the real
span of the normals in `s`, with `g ∘ i = i' ∘ f`. Then `i'` is an integral lattice: at a vertex
of `F_s`, the images of the normals of the facets through it but not in `s` form a basis of `N'`
whose image is a basis of `V'`. -/
theorem isIntegralLattice_face [Finite ι] (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) (hfg : ∀ n, g (i n) = i' (f n))
    (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup) (hfs : Function.Surjective f)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty) :
    IsIntegralLattice i' := by
  have := hi.finiteDimensional
  obtain ⟨x, hxF⟩ := hs
  -- A vertex `v` of `Δ` on the facets in `s`.
  obtain ⟨v, hv, hxv⟩ :=
    exists_mem_extremePoints_activeSet_subset hΔ.isCompact (mem_facetFace.1 hxF).1
  have hsA : s ⊆ activeSet (facetPairing i u) c v :=
    fun j hj ↦ hxv (mem_activeSet_facetPairing.2 ((mem_facetFace.1 hxF).2 j hj))
  have hf₀ := map_eq_zero_of_ker_eq_span hf
  -- The normals at `v` outside `s` map to an integral basis of `N'` ...
  obtain ⟨hliZ, hspZ⟩ := isSmoothVertex_iff_linearIndepOn.1 (hΔ.isSmoothVertex v hv)
  have hb := hliZ.comp_sdiff_of_ker_le_span (φ := f.toIntLinearMap) hsA
    (ker_toIntLinearMap_eq_span hf).le
  have hbs := Submodule.span_image_comp_sdiff_eq_top (φ := f.toIntLinearMap) hspZ hfs hf₀
  -- ... and to a real basis of `V'`.
  have hc := (hΔ.linearIndepOn_real_activeSet hi hv.1).comp_sdiff_of_ker_le_span
    (φ := g.toLinearMap) hsA hg
  have hcs := Submodule.span_image_comp_sdiff_eq_top (s := s) (φ := g.toLinearMap)
    (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv).2 hgs
    fun j hj ↦ by simp [hfg, hf₀ j hj]
  rw [image_eq_range] at hbs hcs
  exact isIntegralLattice_of_basis (Module.Basis.mk hb hbs.ge) (Module.Basis.mk hc hcs.ge)
    fun k ↦ by simp [hfg]

end IsDelzant

end TauCeti.Toric
