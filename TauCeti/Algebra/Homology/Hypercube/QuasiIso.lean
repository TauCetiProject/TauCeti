/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.HomotopyEquiv
public import TauCeti.Algebra.Homology.Hypercube.MappingCone

/-!
# Quasi-isomorphisms of hypercubes of chain complexes

The total complex of a hypercube of chain complexes is filtered by the size of the vertices, and
the associated graded complex is the direct sum of the vertex complexes. This file proves that
the total complex inherits exactness from the vertex complexes, and that a map of hypercubes
inherits being a quasi-isomorphism from its vertex maps, by induction on the dimension rather
than through the spectral sequence of the filtration.

* **Acyclicity.** If every vertex complex `(C S, D_{S,S})` is exact, so is the total complex
  (`TauCeti.ChainHypercube.ker_total_le_range_total`). The proof is by induction on the number of
  directions: in a direction `a`, the total complex of the hypercube is an extension of the total
  complex of its `0`-face by that of its `1`-face
  (`TauCeti.ChainHypercube.isShortExactDifferential_inclFaceOne_projFaceZero`), and both faces are
  hypercubes in fewer directions with the same vertex complexes.
* **Quasi-isomorphisms.** A map of hypercubes `F : H → H'` whose vertex maps `F_{S,S}` induce
  bijections on homology induces a bijection on the homology of the total complexes
  (`TauCeti.ChainHypercube.Hom.bijective_homologyMap_total`). The vertex complexes of the mapping
  cone `TauCeti.ChainHypercube.Hom.cone` of `F` are the mapping cones of the vertex maps, which
  are exact exactly when the vertex maps are quasi-isomorphisms
  (`LinearMap.ker_le_range_mappingCone_iff`); so the cone is vertexwise exact, its total complex
  is exact, and its total complex is the mapping cone of the total map of `F`
  (`TauCeti.ChainHypercube.Hom.ker_total_cone_le_range_total_cone_iff`).

This is the comparison principle for hypercubes up to quasi-isomorphism: replacing the vertex
complexes of a surgery hypercube by quasi-isomorphic ones, through a map of hypercubes, does not
change the homology of its total complex. Unlike `TauCeti.ChainHypercube.HomotopyEquiv.ofVertex`,
which upgrades vertexwise homotopy equivalences to a homotopy equivalence of hypercubes, it asks
only for bijections on the homology of the vertex complexes. Over rings such as `ℤ` or `𝔽₂[[U]]`
a quasi-isomorphism between complexes of modules that are not projective need not be a homotopy
equivalence, so this is the form that applies to vertex complexes compared only through their
homology.

## Main results

* `TauCeti.ChainHypercube.ker_total_le_range_total`: a hypercube whose vertex complexes are exact
  has an exact total complex.
* `TauCeti.ChainHypercube.Hom.ker_total_cone_le_range_total_cone_iff`: the total complex of the
  mapping cone of a map of hypercubes is exact exactly when the total map induces a bijection on
  homology.
* `TauCeti.ChainHypercube.Hom.bijective_homologyMap_total`: a map of hypercubes whose vertex maps
  are quasi-isomorphisms is a quasi-isomorphism of total complexes.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes and maps between them).
* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, 1994, §1.5 (a chain map is a quasi-isomorphism exactly when its mapping cone is
  exact).
-/

public section

open Finset Function LinearMap

namespace TauCeti.ChainHypercube

/-! ### Exactness of the total complex -/

/-- In a hypercube with no directions, a cycle of the total complex is a boundary when the
complex at the only vertex `∅` is exact. -/
private theorem ker_total_le_range_total_of_isEmpty {R ι : Type*} [Semiring R] [Fintype ι]
    [IsEmpty ι] {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)]
    [∀ S, Module R (C S)] (H : ChainHypercube R C)
    (hH : ker (H.arrow ∅ ∅) ≤ range (H.arrow ∅ ∅)) : ker H.total ≤ range H.total := by
  classical
  have hS (S : Finset ι) : S = ∅ := eq_empty_of_isEmpty S
  intro x hx
  have hx0 : H.arrow ∅ ∅ (x ∅) = 0 := by
    have h := congr_fun (mem_ker.1 hx) ∅
    rwa [total_apply, Fintype.sum_eq_single ∅ fun S hS' ↦ (hS' (hS S)).elim] at h
  obtain ⟨y, hy⟩ := hH hx0
  refine ⟨Pi.single ∅ y, funext fun T ↦ ?_⟩
  obtain rfl := hS T
  rw [total_apply, Fintype.sum_eq_single ∅ fun S hS' ↦ (hS' (hS S)).elim, Pi.single_eq_same, hy]

/-- **A hypercube with exact vertex complexes has an exact total complex**: if every cycle of
each vertex complex `(C S, D_{S,S})` is a boundary, then every cycle of the total complex is a
boundary. -/
theorem ker_total_le_range_total {R ι : Type*} [Semiring R] [Fintype ι] {C : Finset ι → Type*}
    [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)] (H : ChainHypercube R C)
    (hH : ∀ S, ker (H.arrow S S) ≤ range (H.arrow S S)) : ker H.total ≤ range H.total := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
  · exact H.ker_total_le_range_total_of_isEmpty (hH ∅)
  -- Split along a direction `a`: both faces are exact, by induction on the number of directions.
  have h₀ := (H.faceZero a).ker_total_le_range_total fun S ↦ by rw [arrow_faceZero]; exact hH _
  have h₁ := (H.faceOne a).ker_total_le_range_total fun S ↦ by rw [arrow_faceOne]; exact hH _
  have hses := H.isShortExactDifferential_inclFaceOne_projFaceZero a
  intro x hx
  rw [mem_ker] at hx
  -- The `0`-face part of the cycle `x` is a boundary `D⁰ u`.
  have hproj (y) := congr($(H.projFaceZero_comp_total a) y)
  have hincl (y) := congr($(H.inclFaceOne_comp_total a) y)
  simp only [LinearMap.comp_apply] at hproj hincl
  obtain ⟨u, hu⟩ := h₀ (x := projFaceZero R C a x) <| by
    rw [mem_ker, ← hproj, hx, map_zero]
  set w := (vertexEquivProd R C a).symm (u, 0)
  have hw : projFaceZero R C a w = u := funext fun S ↦ by simp [w]
  -- After subtracting `D w`, the cycle lies in the `1`-face, where it is a cycle `n` of `D¹`.
  obtain ⟨n, hn⟩ := (hses.exact (x - H.total w)).1 <| by
    simp only [LinearMap.toAddMonoidHom_coe, map_sub, hproj, hw, hu, sub_self]
  simp only [LinearMap.toAddMonoidHom_coe] at hn
  obtain ⟨v, hv⟩ := h₁ (x := n) <| by
    refine (injective_iff_map_eq_zero _).1 hses.injective _ ?_
    rw [LinearMap.toAddMonoidHom_coe, hincl, hn, map_sub, hx, total_comp_total_apply, sub_zero]
  refine ⟨w + inclFaceOne R C a v, ?_⟩
  rw [map_add, ← hincl, hv, hn, add_sub_cancel]
termination_by Fintype.card ι
decreasing_by
  all_goals classical exact Fintype.card_subtype_lt (p := (· ≠ a)) (x := a) (not_not.2 rfl)

/-! ### Quasi-isomorphisms -/

namespace Hom

variable {R ι : Type*} [Ring R] [Fintype ι] {C C' : Finset ι → Type*} [∀ S, AddCommGroup (C S)]
  [∀ S, Module R (C S)] [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'}

/-- **The comparison cone is exact exactly when the comparison is a quasi-isomorphism**: the total
complex of the mapping cone of a map of hypercubes `F` is exact exactly when the total map of `F`
induces a bijection between the homologies of the total complexes. -/
theorem ker_total_cone_le_range_total_cone_iff (F : Hom H H') :
    ker F.cone.total ≤ range F.cone.total ↔
      Bijective (homologyMap F.total H.total_comp_total H'.total_comp_total F.total_comm.symm) := by
  rw [← ker_le_range_mappingCone_iff]
  -- Splitting `Π S, C S × C' S` into `(Π S, C S) × (Π S, C' S)` carries the total differential of
  -- the cone to the mapping cone of the total map.
  let e := Equiv.arrowProdEquivProdArrow (Finset ι) C C'
  have hcone (x : (S : Finset ι) → C S × C' S) :
      mappingCone H.total H'.total F.total (e x) = e (F.cone.total x) := by
    ext T <;> simp only [e, Equiv.arrowProdEquivProdArrow_apply, mappingCone_apply,
      total_cone_apply, Pi.neg_apply, Pi.add_apply]
  have he0 : e 0 = 0 := by ext <;> simp [e]
  constructor
  · intro h z hz
    obtain ⟨y, hy⟩ := h (x := e.symm z) <| by
      rw [mem_ker] at hz ⊢
      exact e.injective <| by rw [← hcone, Equiv.apply_symm_apply, hz, he0]
    exact ⟨e y, by rw [hcone, hy, Equiv.apply_symm_apply]⟩
  · intro h x hx
    obtain ⟨z, hz⟩ := h (x := e x) <| by
      rw [mem_ker] at hx ⊢
      rw [hcone, hx, he0]
    refine ⟨e.symm z, e.injective ?_⟩
    rw [← hcone, Equiv.apply_symm_apply, hz]

/-- **A vertexwise quasi-isomorphism of hypercubes is a quasi-isomorphism of total complexes**: if
every vertex map `F_{S,S}` of a map of hypercubes `F : H → H'` induces a bijection between the
homologies of the vertex complexes, then the total map of `F` induces a bijection between the
homologies of the total complexes. -/
theorem bijective_homologyMap_total (F : Hom H H')
    (hF : ∀ S, Bijective (homologyMap (F.arrow S S) (H.arrow_comp_arrow_self S)
      (H'.arrow_comp_arrow_self S) (F.arrow_comp_arrow_self S).symm)) :
    Bijective (homologyMap F.total H.total_comp_total H'.total_comp_total F.total_comm.symm) := by
  refine F.ker_total_cone_le_range_total_cone_iff.1 <| F.cone.ker_total_le_range_total fun S ↦ ?_
  rw [arrow_cone_self, ker_le_range_mappingCone_iff _ (H.arrow_comp_arrow_self S)
    (H'.arrow_comp_arrow_self S) (F.arrow_comp_arrow_self S).symm]
  exact hF S

end Hom

end TauCeti.ChainHypercube
