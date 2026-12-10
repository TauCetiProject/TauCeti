/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Face
public import TauCeti.LinearAlgebra.LinearIndependent.Quotient

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Faces of Delzant polytopes are Delzant polytopes

Let `Δ = {x ∈ V* | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope (`TauCeti.Toric.IsDelzant`)
for an integral lattice `i : N →+ V`, and let `F_s` be a nonempty face, cut out by a set `s` of
facets (`TauCeti.Toric.facetFace`). In a symplectic toric manifold with moment polytope `Δ`, the
points over the relative interior of `F_s` have isotropy the subtorus `T_s` whose Lie algebra is
spanned by the normals `u j`, `j ∈ s`, and the preimage of `F_s` carries an action of the quotient
torus `T / T_s`. This file proves the polytope side of that picture: `F_s` is itself a Delzant
polytope, for the quotient lattice `N ⧸ span_ℤ {u j | j ∈ s}` of `T / T_s`.

**The facets of a face.** The facets of `F_s` are the faces `F_(s ∪ {m})` for the facets `m ∉ s`
meeting `F_s` (`TauCeti.Toric.faceFacets`). Within the affine subspace `⟨x, u j⟩ = c j`, `j ∈ s`,
the other inequalities are redundant: `F_s` is cut out there by the inequalities of these facets
alone (`TauCeti.Toric.facetFace_eq_setOf_faceFacets`). This holds for any finite facet
presentation. If a point `x` of that affine subspace violated some inequality, follow the segment
from a point `z` of `F_s` to `x`; the first inequality to become active along the way belongs to a
facet `m` meeting `F_s`, and `x` violates it.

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
lattice (`TauCeti.Toric.IsDelzant.isIntegralLattice_of_nonempty`). At a vertex `v` of `F_s`, a
vertex of `Δ`, the normals `u j` of the facets through `v` form a basis of `N` containing the
normals in `s`, so the images of the others form a basis of `N'`
(`LinearIndepOn.comp_sdiff_of_ker_eq_span`, `Submodule.span_image_comp_sdiff_eq_top`); these are
the normals of the facets of `F_s` through `v`. A facet `m` of `F_s` has a point lying on exactly
the facets `s ∪ {m}` of `Δ` (`TauCeti.Toric.IsDelzant.exists_activeSet_eq`), where `m` is the only
active facet of the quotient presentation.

## Main definitions

* `TauCeti.Toric.faceFacets i u c s`: the facets outside `s` meeting the face `F_s`.

## Main results

* `TauCeti.Toric.facetFace_eq_setOf_faceFacets`: within its affine hull, a nonempty face is cut
  out by the facets meeting it.
* `TauCeti.Toric.facetFace_eq_image_facetPolyhedron`: the face is the translate of the polyhedron
  of the quotient presentation.
* `TauCeti.Toric.IsDelzant.isDelzant_face`: a nonempty face of a Delzant polytope is a Delzant
  polytope for the quotient lattice.
* `TauCeti.Toric.IsDelzant.isIntegralLattice_of_nonempty`: the quotient lattice map is an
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

/-! ### The facets of a face -/

variable (i u c) in
/-- The facets of the face `F_s` cut out by a set `s` of facets: the facets `m ∉ s` meeting
`F_s`, so that `F_(s ∪ {m})` is nonempty. -/
def faceFacets (s : Set ι) : Set ι :=
  {m | m ∉ s ∧ (facetFace i u c (insert m s)).Nonempty}

@[simp]
theorem mem_faceFacets {m : ι} :
    m ∈ faceFacets i u c s ↔ m ∉ s ∧ (facetFace i u c (insert m s)).Nonempty :=
  Iff.rfl

/-- A facet outside `s` through a point of the face `F_s` is a facet of `F_s`. -/
theorem mem_faceFacets_of_mem_activeSet (hx : x ∈ facetFace i u c s) {m : ι}
    (hm : m ∈ activeSet (facetPairing i u) c x) (hms : m ∉ s) : m ∈ faceFacets i u c s :=
  ⟨hms, x, mem_facetFace.2 ⟨(mem_facetFace.1 hx).1,
    forall_mem_insert.2 ⟨mem_activeSet_facetPairing.1 hm, (mem_facetFace.1 hx).2⟩⟩⟩

/-- The facets of `F_s` are not in `s`. -/
theorem notMem_of_mem_faceFacets {m : ι} (hm : m ∈ faceFacets i u c s) : m ∉ s :=
  hm.1

/-- If a point `x` lies on the facets in `s` but violates the inequality of some facet, it
violates the inequality of a facet of the nonempty face `F_s`: following the segment from a point
of `F_s` towards `x`, the first inequality to become active belongs to a facet of `F_s`. -/
private theorem exists_mem_faceFacets_lt [Finite ι] (hs : (facetFace i u c s).Nonempty)
    (hxs : ∀ j ∈ s, x (i (u j)) = c j) {k : ι} (hk : x (i (u k)) < c k) :
    ∃ m ∈ faceFacets i u c s, x (i (u m)) < c m := by
  classical
  obtain ⟨z, hz⟩ := hs
  have hzP := mem_facetPolyhedron.1 (mem_facetFace.1 hz).1
  have hzs := (mem_facetFace.1 hz).2
  -- A violated facet through `z` is a facet of `F_s`.
  by_cases hzB : ∃ m, x (i (u m)) < c m ∧ z (i (u m)) = c m
  · obtain ⟨m, hmx, hmz⟩ := hzB
    exact ⟨m, mem_faceFacets_of_mem_activeSet hz (mem_activeSet_facetPairing.2 hmz)
      fun hm ↦ hmx.ne (hxs m hm), hmx⟩
  push Not at hzB
  -- Otherwise every violated facet is strict at `z`; stop at the first one hit from `z`.
  have := Fintype.ofFinite ι
  set B := Finset.univ.filter fun m ↦ x (i (u m)) < c m
  set t : ι → ℝ := fun m ↦ (z (i (u m)) - c m) / (z (i (u m)) - x (i (u m)))
  obtain ⟨m, hmB, hmin⟩ := B.exists_min_image t ⟨k, by simpa [B] using hk⟩
  have hmx : x (i (u m)) < c m := (Finset.mem_filter.1 hmB).2
  have hmz : c m < z (i (u m)) := (hzP m).lt_of_ne fun h ↦ hzB m hmx h.symm
  have ht₀ : 0 ≤ t m := div_nonneg (by linarith) (by linarith)
  have ht₁ : t m ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set w := z + t m • (x - z)
  have hw (k : ι) : w (i (u k)) = z (i (u k)) + t m * (x (i (u k)) - z (i (u k))) := by
    simp [w]
  refine ⟨m, ⟨fun hm ↦ hmx.ne (hxs m hm), w,
    mem_facetFace.2 ⟨mem_facetPolyhedron.2 fun k ↦ ?_, forall_mem_insert.2 ⟨?_, fun j hj ↦ ?_⟩⟩⟩,
    hmx⟩
  · rw [hw]
    by_cases hkB : x (i (u k)) < c k
    · -- `t m ≤ t k`: the facet `k` is not crossed before time `t k`.
      have hk := (le_div_iff₀ (by linarith [hzP k])).1 (hmin k (by simpa [B] using hkB))
      nlinarith
    · nlinarith [hzP k]
  · have key : t m * (z (i (u m)) - x (i (u m))) = z (i (u m)) - c m :=
      div_mul_cancel₀ _ (by linarith)
    rw [hw]
    linear_combination -key
  · rw [hw, hzs j hj, hxs j hj, sub_self, mul_zero, add_zero]

/-- **Faces are cut out by their facets.** Within the affine subspace of the facets in `s`, a
nonempty face `F_s` of a finite facet presentation is cut out by the inequalities of its own
facets `faceFacets i u c s`; the inequalities of the other facets are redundant there. -/
theorem facetFace_eq_setOf_faceFacets [Finite ι] (hs : (facetFace i u c s).Nonempty) :
    facetFace i u c s =
      {x | (∀ j ∈ s, x (i (u j)) = c j) ∧ ∀ m ∈ faceFacets i u c s, c m ≤ x (i (u m))} := by
  refine Subset.antisymm (fun x hx ↦ ⟨(mem_facetFace.1 hx).2,
    fun m _ ↦ mem_facetPolyhedron.1 (mem_facetFace.1 hx).1 m⟩) ?_
  rintro x ⟨hxs, hxF⟩
  refine mem_facetFace.2 ⟨mem_facetPolyhedron.2 fun k ↦ ?_, hxs⟩
  by_contra! hk
  obtain ⟨m, hm, hmx⟩ := exists_mem_faceFacets_lt hs hxs hk
  exact (hxF m hm).not_gt hmx

/-! ### The quotient presentation of a face -/

section LatticeMap

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'}

/-- **A face as a polyhedron of the quotient.** Let `f : N →+ N'` kill the normals in `s`, and
let `g : V →L[ℝ] V'` map to a finite-dimensional space, with kernel inside the span of the
normals `i (u j)`, `j ∈ s`, and `g ∘ i = i' ∘ f`. For a nonempty face `F_s` and a point `x₀` on
the facets in `s`, the face is the translate by `x₀` of the image under `y ↦ y ∘ g` of the
polyhedron with normals `f (u m)` and support constants `c m - ⟨x₀, u m⟩`, for the facets `m` of
`F_s`. -/
theorem facetFace_eq_image_facetPolyhedron [Finite ι] [FiniteDimensional ℝ V']
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : ∀ j ∈ s, f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hs : (facetFace i u c s).Nonempty) (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    facetFace i u c s = (fun y : StrongDual ℝ V' ↦ x₀ + y.comp g) ''
      facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m)) fun m ↦ c m - x₀ (i (u m)) := by
  rw [facetFace_eq_setOf_faceFacets hs]
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_facetPolyhedron, Subtype.forall]
  constructor
  · rintro ⟨hxs, hxF⟩
    -- The covector `x - x₀` kills the kernel of `g`, so it factors through `g`.
    have hker : (x - x₀).toLinearMap ∈ (LinearMap.ker g.toLinearMap).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ ?_
      refine Submodule.span_induction (p := fun v _ ↦ (x - x₀) v = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) (hg hv)
      rintro _ ⟨j, hj, rfl⟩
      simp [hxs j hj, hx₀ j hj]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
    obtain ⟨y, hy⟩ := hker
    have hyg (v : V) : y (g v) = (x - x₀) v := LinearMap.congr_fun hy v
    refine ⟨LinearMap.toContinuousLinearMap y, fun m hm ↦ ?_, ?_⟩
    · simp only [LinearMap.coe_toContinuousLinearMap', ← hfg, hyg]
      simpa using hxF m hm
    · ext v
      simp [hyg]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j hj ↦ by simp [hfg, hf j hj, hx₀ j hj], fun m hm ↦ ?_⟩
    have := hy m hm
    simp only [add_apply, ContinuousLinearMap.comp_apply, hfg]
    linarith

/-- The facets of the quotient presentation active at `y` are the facets of `F_s` active at
`x₀ + y ∘ g` for the presentation of `Δ`. -/
theorem activeSet_facetPairing_face (hfg : ∀ n, g (i n) = i' (f n)) (y : StrongDual ℝ V') :
    activeSet (facetPairing i' fun m : faceFacets i u c s ↦ f (u m))
        (fun m ↦ c m - x₀ (i (u m))) y =
      Subtype.val ⁻¹' activeSet (facetPairing i u) c (x₀ + y.comp g) := by
  ext m
  simp only [mem_activeSet_facetPairing, mem_preimage, add_apply,
    ContinuousLinearMap.comp_apply, hfg]
  constructor <;> intro h <;> linarith

/-- The face `F_s` lies in the affine subspace through `x₀` of the covectors `x₀ + y ∘ g`: so
`y ↦ x₀ + y ∘ g` maps the quotient polyhedron bijectively onto `F_s`, and the quotient polyhedron
is the preimage of `F_s`. -/
private theorem facetPolyhedron_face_eq_preimage [Finite ι] [FiniteDimensional ℝ V']
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : ∀ j ∈ s, f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m)) (fun m ↦ c m - x₀ (i (u m))) =
      (fun y : StrongDual ℝ V' ↦ x₀ + y.comp g) ⁻¹' facetFace i u c s := by
  have hinj : Function.Injective fun y : StrongDual ℝ V' ↦ x₀ + y.comp g := fun y y' h ↦ by
    ext v
    obtain ⟨w, rfl⟩ := hgs v
    simpa using congr($h w)
  rw [facetFace_eq_image_facetPolyhedron hfg hf hg hs hx₀, hinj.preimage_image]

end LatticeMap

/-! ### The face of a Delzant polytope is Delzant -/

namespace IsDelzant

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'}

/-- The polyhedron of the quotient presentation of a nonempty face of a Delzant polytope is
bounded: it is the preimage of the compact face under the closed embedding `y ↦ x₀ + y ∘ g`. -/
private theorem isBounded_face [Finite ι] [FiniteDimensional ℝ V] (hΔ : IsDelzant i u c)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : ∀ j ∈ s, f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) :
    Bornology.IsBounded (facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m))
      fun m ↦ c m - x₀ (i (u m))) := by
  have : FiniteDimensional ℝ V' := Module.Finite.of_surjective g.toLinearMap hgs
  set L : StrongDual ℝ V' →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V V' ℝ).flip g
  have hL : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 fun y y' h ↦ by
    ext v
    obtain ⟨w, rfl⟩ := hgs v
    simpa [L] using congr($h w)
  have hemb : Topology.IsClosedEmbedding fun y : StrongDual ℝ V' ↦ x₀ + y.comp g :=
    (Homeomorph.addLeft x₀).isClosedEmbedding.comp (LinearMap.isClosedEmbedding_of_injective hL)
  have hF : IsCompact (facetFace i u c s) :=
    hΔ.isCompact.of_isClosed_subset (isClosed_facetFace s) (facetFace_subset_facetPolyhedron s)
  rw [facetPolyhedron_face_eq_preimage hfg hf hg hgs hs hx₀]
  exact (hemb.isCompact_preimage hF).isBounded

/-- At a point `x` of `F_s`, the facets of `F_s` through `x` are the facets of `Δ` through `x`
outside `s`. -/
private theorem activeSet_inter_faceFacets (hx : x ∈ facetFace i u c s) :
    activeSet (facetPairing i u) c x ∩ faceFacets i u c s = activeSet (facetPairing i u) c x \ s :=
  Subset.antisymm (fun _ hm ↦ ⟨hm.1, notMem_of_mem_faceFacets hm.2⟩)
    fun _ hm ↦ ⟨hm.1, mem_faceFacets_of_mem_activeSet hx hm.1 hm.2⟩

/-- **Vertices of the quotient presentation.** A vertex `y` of the quotient presentation of a
nonempty face `F_s` of a Delzant polytope gives the vertex `x₀ + y ∘ g` of `Δ`, and the normals of
the facets of `F_s` through it map to a basis of `N'`: `y` is a smooth vertex. -/
private theorem isSmoothVertex_face [Finite ι] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f.ker = (Submodule.span ℤ (u '' s)).toAddSubgroup)
    (hfs : Function.Surjective f)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun j ↦ i (u j)) '' s))
    (hgs : Function.Surjective g) (hs : (facetFace i u c s).Nonempty)
    (hx₀ : ∀ j ∈ s, x₀ (i (u j)) = c j) {y : StrongDual ℝ V'}
    (hy : y ∈ (facetPolyhedron i' (fun m : faceFacets i u c s ↦ f (u m))
      fun m ↦ c m - x₀ (i (u m))).extremePoints ℝ) :
    IsSmoothVertex i' (fun m : faceFacets i u c s ↦ f (u m)) (fun m ↦ c m - x₀ (i (u m))) y := by
  have := hi.finiteDimensional
  have : FiniteDimensional ℝ V' := Module.Finite.of_surjective g.toLinearMap hgs
  have hf₀ (j : ι) (hj : j ∈ s) : f (u j) = 0 := by
    have : u j ∈ f.ker := hf ▸ Submodule.subset_span (mem_image_of_mem u hj)
    exact this
  obtain ⟨hyP, hspan⟩ := mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hy
  set x := x₀ + y.comp g
  have hxF : x ∈ facetFace i u c s :=
    facetFace_eq_image_facetPolyhedron hfg hf₀ hg hs hx₀ ▸ mem_image_of_mem _ hyP
  have hxs : s ⊆ activeSet (facetPairing i u) c x :=
    fun j hj ↦ mem_activeSet_facetPairing.2 ((mem_facetFace.1 hxF).2 j hj)
  -- The facets of `F_s` through `y` are the facets of `Δ` through `x` outside `s`.
  have hT : Subtype.val '' activeSet (facetPairing i' fun m : faceFacets i u c s ↦ f (u m))
      (fun m ↦ c m - x₀ (i (u m))) y = activeSet (facetPairing i u) c x \ s := by
    rw [activeSet_facetPairing_face hfg, image_preimage_eq_inter_range, Subtype.range_coe,
      activeSet_inter_faceFacets hxF]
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
  have hker : LinearMap.ker f.toIntLinearMap = Submodule.span ℤ (u '' s) := by
    rw [AddMonoidHom.coe_toIntLinearMap_ker, hf, Submodule.toAddSubgroup_toIntSubmodule]
  refine isSmoothVertex_iff_linearIndepOn.2 ⟨?_, ?_⟩
  · refine LinearIndepOn.comp_of_image (v := fun j ↦ f (u j)) (f := Subtype.val) ?_
      Subtype.val_injective.injOn
    rw [hT]
    exact hli.comp_sdiff_of_ker_eq_span (φ := f.toIntLinearMap) hxs hker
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
  have hf₀ (j : ι) (hj : j ∈ s) : f (u j) = 0 := by
    have : u j ∈ f.ker := hf ▸ Submodule.subset_span (mem_image_of_mem u hj)
    exact this
  refine ⟨isBounded_face hΔ hfg hf₀ hg hgs hs hx₀,
    fun y hy ↦ isSmoothVertex_face hΔ hi hfg hf hfs hg hgs hs hx₀ hy, fun m ↦ ?_⟩
  -- A facet `m` of `F_s` has a point on exactly the facets `s ∪ {m}` of `Δ`, whose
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
theorem isIntegralLattice_of_nonempty [Finite ι] (hΔ : IsDelzant i u c)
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
  have hf₀ (j : ι) (hj : j ∈ s) : f (u j) = 0 := by
    have : u j ∈ f.ker := hf ▸ Submodule.subset_span (mem_image_of_mem u hj)
    exact this
  have hkerf : LinearMap.ker f.toIntLinearMap = Submodule.span ℤ (u '' s) := by
    rw [AddMonoidHom.coe_toIntLinearMap_ker, hf, Submodule.toAddSubgroup_toIntSubmodule]
  -- The kernel of `g` is the real span of the normals in `s`.
  have hkerg : LinearMap.ker g.toLinearMap = Submodule.span ℝ ((fun j ↦ i (u j)) '' s) := by
    refine hg.antisymm (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    simp [hfg, hf₀ j hj]
  -- The normals at `v` outside `s` map to an integral basis of `N'` ...
  obtain ⟨hliZ, hspZ⟩ := isSmoothVertex_iff_linearIndepOn.1 (hΔ.isSmoothVertex v hv)
  have hb := hliZ.comp_sdiff_of_ker_eq_span (φ := f.toIntLinearMap) hsA hkerf
  have hbs := Submodule.span_image_comp_sdiff_eq_top (φ := f.toIntLinearMap) hspZ hfs hf₀
  -- ... and to a real basis of `V'`.
  have hc := (hΔ.linearIndepOn_real_activeSet hi hv.1).comp_sdiff_of_ker_eq_span
    (φ := g.toLinearMap) hsA hkerg
  have hcs := Submodule.span_image_comp_sdiff_eq_top (s := s) (φ := g.toLinearMap)
    (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv).2 hgs
    fun j hj ↦ by simp [hfg, hf₀ j hj]
  rw [image_eq_range] at hbs hcs
  exact isIntegralLattice_of_basis (Module.Basis.mk hb hbs.ge) (Module.Basis.mk hc hcs.ge)
    fun k ↦ by simp [hfg]

end IsDelzant

end TauCeti.Toric
