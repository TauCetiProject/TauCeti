/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Mobile
public import TauCeti.Combinatorics.CombinatorialMap.Opening.Distance
import TauCeti.Data.Setoid.Basic
import TauCeti.Logic.Equiv.Set

/-!
# The mobile of a labelled map

Let `Q` be a finite combinatorial map with an integer label `ℓ x` on every dart `x`, constant around
each vertex and changing by exactly `1` along every edge. For instance, `Q` is a connected bipartite
map and `ℓ x` is the distance from the vertex of `x` to a given vertex. Draw a black vertex in each
face of `Q` and, for each edge of `Q`, join the end of larger label to one of the two faces along
this edge. This gives the *mobile* `TauCeti.CombinatorialMap.bdgOpening` of Bouttier, Di Francesco
and Guitter, with the faces of `Q` as black vertices, and the vertices of `Q` that are not local
minima of `ℓ` as white vertices.

The mobile has the same darts and the same edge involution as `Q`. A dart `x` that is not ascending,
with `ℓ x = ℓ (Q.α x) + 1`, starts at a white vertex, and the rotation goes to the next such dart
around its vertex in `Q`. An ascending dart starts at the black vertex in its face, and the rotation
goes to the previous ascending dart along this face.

This is the rule that leads from maps to mobiles in the Bouttier–Di Francesco–Guitter bijection. The
bijection is between the isomorphism classes of rooted pointed planar bipartite maps and the
labelled mobiles equipped with a sign, which records the orientation of the root edge with respect
to the distances to the distinguished vertex. This file only constructs the mobile, from a labelled
map. It does not define the sign or the root that correspond to the root of a map, and it does not
prove the bijection.

The main result `TauCeti.CombinatorialMap.isTree_bdgOpening_iff` holds when the labels have only one
local minimum: the mobile is a tree iff `Q` is planar. Then it is a labelled mobile in the sense of
`TauCeti.CombinatorialMap.IsMobileMap`.

## Main definitions

* `TauCeti.CombinatorialMap.bdgOpening`: the mobile of a labelled map.
* `TauCeti.CombinatorialMap.bdgOpeningColor`, `TauCeti.CombinatorialMap.bdgOpeningLabel`: the
  colours and the labels of the mobile.
* `TauCeti.CombinatorialMap.bdgOpeningVertexEquiv`: the white vertices of the mobile are the
  vertices of `Q` that are not local minima, and its black vertices are the faces of `Q`.
* `TauCeti.CombinatorialMap.bdgOpeningFaceEquiv`: the faces of the mobile are the local minima.

## Main statements

* `TauCeti.CombinatorialMap.bdgOpening_σ_eq_iff`: the rotation of the mobile in terms of the next
  visits to the ascending darts and to the other darts.
* `TauCeti.CombinatorialMap.two_mul_vertexDegree_bdgOpening`: a black vertex of degree `k`
  corresponds to a face of degree `2 * k`.
* `TauCeti.CombinatorialMap.bdgOpening_transport`: the mobile commutes with transport along a
  bijection of the darts.
* `TauCeti.CombinatorialMap.bdgOpeningColor_σ`, `TauCeti.CombinatorialMap.bdgOpeningLabel_σ`: the
  colours and the labels are constant around each vertex of the mobile.
* `TauCeti.CombinatorialMap.bdgOpeningColor_transport`,
  `TauCeti.CombinatorialMap.bdgOpeningLabel_transport`: the colours and the labels commute with
  transport too.
* `TauCeti.CombinatorialMap.eulerChar_bdgOpening`, `TauCeti.CombinatorialMap.genus_bdgOpening`: the
  mobile has the Euler characteristic and the genus of `Q`.
* `TauCeti.CombinatorialMap.isTree_bdgOpening_iff`: if the labels have only one local minimum, then
  the mobile is a tree iff `Q` is planar.
* `TauCeti.CombinatorialMap.IsPlanar.isMobileMap_bdgOpening`,
  `TauCeti.CombinatorialMap.IsPlanar.isMobileMap_bdgOpening_distLabel`: the mobile of a pointed
  planar bipartite map is a labelled mobile.

## References

* J. Bouttier, P. Di Francesco and E. Guitter, *Planar maps as labeled mobiles*, Electron. J.
  Combin. 11 (2004), R69, §2.
* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*,
  Ann. Probab. 35 (2007), 1642–1705, §2.3.
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D]

/-! ### The mobile, its edges and its rotation -/

section Basic

variable (Q : CombinatorialMap D) (ℓ : D → ℤ)

/-- **The mobile of a labelled map**, or its Bouttier–Di Francesco–Guitter opening. It has the darts
and the edges of `Q`. Around a black vertex, the rotation sends an ascending dart to the previous
ascending dart along its face in `Q`. Around a white vertex, it sends a dart that is not ascending
to the next such dart around its vertex in `Q`. -/
noncomputable def bdgOpening : CombinatorialMap D where
  σ := open scoped Classical in
    Perm.subtypeCongr (p := (· ∈ openingDarts Q ℓ))
      ((Perm.bijOn_inducedMap_of_finite Q.facePerm.symm (openingDarts Q ℓ)).equiv _)
      ((Perm.bijOn_inducedMap_of_finite Q.σ (openingDarts Q ℓ)ᶜ).equiv _)
  α := Q.α
  α_involutive := Q.α_involutive
  α_free := Q.α_free

/-- The mobile of a labelled map has the edge involution of the map. -/
@[simp]
theorem bdgOpening_α : (Q.bdgOpening ℓ).α = Q.α := (rfl)

variable {ℓ} {x y : D}

/-- The rotation of the mobile at an ascending dart is the first return to the ascending darts when
one goes backwards along the face. -/
theorem bdgOpening_σ_apply_of_mem (hx : x ∈ openingDarts Q ℓ) :
    (Q.bdgOpening ℓ).σ x = inducedMap Q.facePerm.symm (openingDarts Q ℓ) x := by
  classical
  rw [bdgOpening, Perm.subtypeCongr.left_apply _ _ hx]
  exact BijOn.equiv_apply _ _

/-- The rotation of the mobile at a dart that is not ascending is the first return of the rotation
of `Q` to these darts. -/
theorem bdgOpening_σ_apply_of_notMem (hx : x ∉ openingDarts Q ℓ) :
    (Q.bdgOpening ℓ).σ x = inducedMap Q.σ (openingDarts Q ℓ)ᶜ x := by
  classical
  rw [bdgOpening, Perm.subtypeCongr.right_apply _ _ hx]
  exact BijOn.equiv_apply _ _

/-- The rotation of the mobile preserves the set of ascending darts. -/
theorem bdgOpening_σ_mem_openingDarts_iff :
    (Q.bdgOpening ℓ).σ x ∈ openingDarts Q ℓ ↔ x ∈ openingDarts Q ℓ := by
  by_cases hx : x ∈ openingDarts Q ℓ
  · rw [bdgOpening_σ_apply_of_mem Q hx]
    exact iff_of_true (mapsTo_inducedMap _ _ hx) hx
  · rw [bdgOpening_σ_apply_of_notMem Q hx]
    exact iff_of_false (mapsTo_inducedMap _ (openingDarts Q ℓ)ᶜ hx) hx

/-- After the image of an ascending dart `x` under the rotation of the mobile, the next ascending
dart along the face in `Q` is `x`. -/
theorem nextVisit_facePerm_bdgOpening_σ (hx : x ∈ openingDarts Q ℓ) :
    nextVisit Q.facePerm (openingDarts Q ℓ) ((Q.bdgOpening ℓ).σ x) = some x := by
  rw [← Q.facePerm.nextVisit_symm_eq_some_iff hx ((bdgOpening_σ_mem_openingDarts_iff Q).2 hx),
    bdgOpening_σ_apply_of_mem Q hx]
  exact nextVisit_eq_some_inducedMap_of_mem_periodicPts
    (Q.facePerm.symm.injective.mem_periodicPts x) hx

/-- After a dart `x` that is not ascending, the next such dart around the vertex in `Q` is the image
of `x` under the rotation of the mobile. -/
theorem nextVisit_σ_eq_some_bdgOpening_σ (hx : x ∉ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ x = some ((Q.bdgOpening ℓ).σ x) := by
  rw [bdgOpening_σ_apply_of_notMem Q hx]
  exact nextVisit_eq_some_inducedMap_of_mem_periodicPts (Q.σ.injective.mem_periodicPts x) hx

/-- **The rotation of the mobile, characterized.** The permutation `τ` is the rotation of the mobile
iff `τ x` is the next dart after `x` around its vertex that is not ascending, for every `x` that is
not ascending, and `x` is the next ascending dart after `τ x` along its face, for every ascending
`x`. -/
theorem bdgOpening_σ_eq_iff {τ : Perm D} :
    (Q.bdgOpening ℓ).σ = τ ↔
      (∀ x ∉ openingDarts Q ℓ, nextVisit Q.σ (openingDarts Q ℓ)ᶜ x = some (τ x)) ∧
        ∀ x ∈ openingDarts Q ℓ, nextVisit Q.facePerm (openingDarts Q ℓ) (τ x) = some x := by
  constructor
  · rintro rfl
    exact ⟨fun x ↦ nextVisit_σ_eq_some_bdgOpening_σ Q, fun x ↦ nextVisit_facePerm_bdgOpening_σ Q⟩
  · rintro ⟨h₁, h₂⟩
    ext1 x
    by_cases hx : x ∈ openingDarts Q ℓ
    · -- The permutation `τ` preserves the finite set of the darts that are not ascending, hence
      -- also the set of ascending darts.
      have hτx : τ x ∈ openingDarts Q ℓ := by
        by_contra h
        have hτ : MapsTo τ (openingDarts Q ℓ)ᶜ (openingDarts Q ℓ)ᶜ :=
          fun y hy ↦ mem_of_nextVisit_eq_some (h₁ y hy)
        exact τ.symm_apply_apply x ▸ Perm.perm_symm_mapsTo_of_mapsTo τ hτ h <| hx
      rw [bdgOpening_σ_apply_of_mem Q hx]
      exact inducedMap_eq_of_nextVisit_eq_some
        ((Q.facePerm.nextVisit_symm_eq_some_iff hx hτx).2 (h₂ x hx))
    · rw [bdgOpening_σ_apply_of_notMem Q hx]
      exact inducedMap_eq_of_nextVisit_eq_some (h₁ x hx)

variable (ℓ) in
/-- The mobile has as many edges as the map. -/
@[simp]
theorem edgeCount_bdgOpening : (Q.bdgOpening ℓ).edgeCount = Q.edgeCount := by
  rw [edgeCount_def, edgeCount_def, bdgOpening_α]

/-- The mobile commutes with transport along a bijection of the darts, with the labels read through
the bijection. -/
@[simp]
theorem bdgOpening_transport {D' : Type*} [Finite D'] (e : D ≃ D') (ℓ : D' → ℤ) :
    (Q.transport e).bdgOpening ℓ = (Q.bdgOpening (ℓ ∘ e)).transport e := by
  have hpre : e ⁻¹' openingDarts (Q.transport e) ℓ = openingDarts Q (ℓ ∘ e) := by
    rw [openingDarts_transport, e.preimage_symm_preimage]
  refine (transport_eq_iff.2 fun x ↦ ⟨?_, by simp⟩).symm
  have hmem : e x ∈ openingDarts (Q.transport e) ℓ ↔ x ∈ openingDarts Q (ℓ ∘ e) := by
    rw [← hpre, mem_preimage]
  by_cases hx : x ∈ openingDarts Q (ℓ ∘ e)
  · have h : Semiconj e Q.facePerm.symm (Q.transport e).facePerm.symm := fun z ↦ by simp
    rw [bdgOpening_σ_apply_of_mem _ hx, bdgOpening_σ_apply_of_mem _ (hmem.2 hx),
      ← h.semiconj_inducedMap, hpre]
  · have h : Semiconj e Q.σ (Q.transport e).σ := fun z ↦ by simp
    rw [bdgOpening_σ_apply_of_notMem _ hx, bdgOpening_σ_apply_of_notMem _ (hmem.not.2 hx),
      ← h.semiconj_inducedMap, preimage_compl, hpre]

/-! ### The vertices of the mobile -/

/-- Two ascending darts start at the same black vertex of the mobile iff they lie in the same face
of `Q`. -/
theorem vertexOf_bdgOpening_eq_iff_of_mem (hx : x ∈ openingDarts Q ℓ) (hy : y ∈ openingDarts Q ℓ) :
    (Q.bdgOpening ℓ).vertexOf x = (Q.bdgOpening ℓ).vertexOf y ↔ Q.faceOf x = Q.faceOf y := by
  rw [vertexOf_eq_vertexOf_iff, faceOf_eq_faceOf_iff, ← Perm.sameCycle_inv (f := Q.facePerm),
    Perm.inv_def,
    ← Perm.sameCycle_subtypePerm (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (h := fun _ ↦ bdgOpening_σ_mem_openingDarts_iff Q)]
  exact Perm.sameCycle_inducedMap_iff _ fun z ↦ bdgOpening_σ_apply_of_mem Q z.property

/-- Two darts that are not ascending start at the same white vertex of the mobile iff they start at
the same vertex of `Q`. -/
theorem vertexOf_bdgOpening_eq_iff_of_notMem (hx : x ∉ openingDarts Q ℓ)
    (hy : y ∉ openingDarts Q ℓ) :
    (Q.bdgOpening ℓ).vertexOf x = (Q.bdgOpening ℓ).vertexOf y ↔ Q.vertexOf x = Q.vertexOf y := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff,
    ← Perm.sameCycle_subtypePerm (p := (· ∈ (openingDarts Q ℓ)ᶜ)) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (h := fun _ ↦ (bdgOpening_σ_mem_openingDarts_iff Q).not)]
  exact Perm.sameCycle_inducedMap_iff _ fun z ↦ bdgOpening_σ_apply_of_notMem Q z.property

/-- Two darts that start at the same vertex of the mobile are both ascending, or neither of them
is. -/
theorem mem_openingDarts_iff_of_vertexOf_bdgOpening_eq
    (h : (Q.bdgOpening ℓ).vertexOf x = (Q.bdgOpening ℓ).vertexOf y) :
    x ∈ openingDarts Q ℓ ↔ y ∈ openingDarts Q ℓ :=
  Iff.of_eq <| ((vertexOf_eq_vertexOf_iff _).1 h).apply_eq_of_apply_eq
    (f := (· ∈ openingDarts Q ℓ)) fun _ ↦ propext (bdgOpening_σ_mem_openingDarts_iff Q)

end Basic

variable {Q : CombinatorialMap D} {ℓ : D → ℤ} (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
  (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

include hσ hα in
/-- **The degree of a black vertex of the mobile is half the degree of the face**, if the labels are
constant around each vertex and change by exactly `1` along each edge. The ascending dart `x` starts
at the black vertex in the face of `x`. -/
theorem two_mul_vertexDegree_bdgOpening {x : D} (hx : x ∈ openingDarts Q ℓ) :
    2 * (Q.bdgOpening ℓ).vertexDegree x = Q.faceDegree x := by
  rw [← two_mul_ncard_inter_openingDarts Q ℓ hσ hα (Q.facePerm.injective.mem_periodicPts x),
    ← ncard_preimage_vertexOf]
  congr 2
  ext z
  rw [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, hz⟩ ↦ (vertexOf_bdgOpening_eq_iff_of_mem Q hz hx).2 h⟩
  have hz := (mem_openingDarts_iff_of_vertexOf_bdgOpening_eq Q h).2 hx
  exact ⟨(vertexOf_bdgOpening_eq_iff_of_mem Q hz hx).1 h, hz⟩

open scoped Classical in
variable (Q ℓ) in
/-- The vertex of the mobile at which a dart starts, as a vertex or a face of `Q`. -/
private noncomputable def bdgOpeningVertexOf (x : D) :
    {u : Q.Vertex // ¬ Q.IsLocalMinVertex ℓ u} ⊕ Q.Face :=
  if h : x ∈ openingDarts Q ℓ then .inr (Q.faceOf x)
  else .inl ⟨Q.vertexOf x, fun hu ↦ h (hu.mem_openingDarts rfl)⟩

include hσ hα in
private theorem bdgOpeningVertexOf_surjective : Surjective (bdgOpeningVertexOf Q ℓ) := by
  rintro (⟨u, hu⟩ | f)
  · obtain ⟨x, rfl, hx⟩ := not_isLocalMinVertex_iff.1 hu
    exact ⟨x, by rw [bdgOpeningVertexOf, dite_eq_right hx]⟩
  · obtain ⟨x, rfl⟩ := Q.faceOf_surjective f
    have hper := Q.facePerm.injective.mem_periodicPts x
    have h := two_mul_ncard_inter_openingDarts Q ℓ hσ hα hper
    obtain ⟨y, hyx, hy⟩ := nonempty_of_ncard_ne_zero
      (s := Q.faceOf ⁻¹' {Q.faceOf x} ∩ openingDarts Q ℓ) fun h0 ↦ by
        have := (Q.faceDegree_pos_iff).2 hper
        omega
    exact ⟨y, by rw [bdgOpeningVertexOf, dite_eq_left hy, hyx]⟩

private theorem bdgOpeningVertexOf_eq_iff {x y : D} :
    bdgOpeningVertexOf Q ℓ x = bdgOpeningVertexOf Q ℓ y ↔
      (Q.bdgOpening ℓ).vertexOf x = (Q.bdgOpening ℓ).vertexOf y := by
  have hmem := mem_openingDarts_iff_of_vertexOf_bdgOpening_eq Q (ℓ := ℓ) (x := x) (y := y)
  rw [bdgOpeningVertexOf, bdgOpeningVertexOf]
  by_cases hx : x ∈ openingDarts Q ℓ <;> by_cases hy : y ∈ openingDarts Q ℓ
  · simp [hx, hy, vertexOf_bdgOpening_eq_iff_of_mem]
  · simpa [hx, hy] using hmem
  · simpa [hx, hy] using hmem
  · simp [hx, hy, vertexOf_bdgOpening_eq_iff_of_notMem]

/-- **The vertices of the mobile.** Let the labels be constant around each vertex and change by
exactly `1` along each edge. The white vertices of the mobile are the vertices of `Q` that
are not local minima of the labels, and its black vertices are the faces of `Q`. -/
noncomputable def bdgOpeningVertexEquiv :
    (Q.bdgOpening ℓ).Vertex ≃ {u : Q.Vertex // ¬ Q.IsLocalMinVertex ℓ u} ⊕ Q.Face :=
  Setoid.surjectiveKerEqEquiv _ ⟨bdgOpeningVertexOf Q ℓ, bdgOpeningVertexOf_surjective hσ hα,
    Setoid.ext fun _ _ ↦ bdgOpeningVertexOf_eq_iff.trans (vertexOf_eq_vertexOf_iff _)⟩

/-- The black vertex at which an ascending dart starts corresponds to the face of this dart. -/
@[simp]
theorem bdgOpeningVertexEquiv_vertexOf_of_mem {x : D} (hx : x ∈ openingDarts Q ℓ) :
    bdgOpeningVertexEquiv hσ hα ((Q.bdgOpening ℓ).vertexOf x) = .inr (Q.faceOf x) := by
  rw [bdgOpeningVertexEquiv, vertexOf_def, Setoid.surjectiveKerEqEquiv_apply_mk]
  simp only [bdgOpeningVertexOf, dite_eq_left hx]

/-- The white vertex at which a dart that is not ascending starts corresponds to the vertex of this
dart in `Q`. -/
@[simp]
theorem bdgOpeningVertexEquiv_vertexOf_of_notMem {x : D} (hx : x ∉ openingDarts Q ℓ) :
    bdgOpeningVertexEquiv hσ hα ((Q.bdgOpening ℓ).vertexOf x) =
      .inl ⟨Q.vertexOf x, fun hu ↦ hx (hu.mem_openingDarts rfl)⟩ := by
  rw [bdgOpeningVertexEquiv, vertexOf_def, Setoid.surjectiveKerEqEquiv_apply_mk]
  simp only [bdgOpeningVertexOf, dite_eq_right hx]

/-! ### The faces of the mobile -/

/-- A function that is invariant under the face permutation of the mobile, read at the opposite
darts, is a descent invariant. -/
private theorem isDescentInvariant_comp_α {X : Type*} {g : D → X}
    (hg : ∀ x, g ((Q.bdgOpening ℓ).facePerm x) = g x) : Q.IsDescentInvariant ℓ (g ∘ Q.α) := by
  refine isDescentInvariant_iff.2 fun y w d hy hw hd ↦ ?_
  -- Two face steps of the mobile lead from `α w` to `y` and then to `d`.
  have hwA := mem_of_nextVisit_eq_some hw
  have hy' : (Q.bdgOpening ℓ).σ w = y := by
    rw [bdgOpening_σ_apply_of_mem Q hwA]
    exact inducedMap_eq_of_nextVisit_eq_some ((Q.facePerm.nextVisit_symm_eq_some_iff hwA hy).2 hw)
  have hd' : (Q.bdgOpening ℓ).σ (Q.α y) = d := by
    rw [nextVisit_σ_eq_some_bdgOpening_σ Q (α_notMem_openingDarts_of_mem hy)] at hd
    exact Option.some.inj hd
  have h₁ := hg (Q.α w)
  have h₂ := hg y
  rw [facePerm_apply, bdgOpening_α, Q.α_α, hy'] at h₁
  rw [facePerm_apply, bdgOpening_α, hd'] at h₂
  simp only [comp_apply, Q.α_α, h₂, h₁]

include hα in
/-- A descent invariant takes the same value at two ascending darts whose opposite darts lie in the
same face of the mobile. -/
private theorem IsDescentInvariant.apply_eq_of_faceOf_α_eq {X : Type*} {g : D → X}
    (hg : Q.IsDescentInvariant ℓ g) {x y : D} (hx : x ∈ openingDarts Q ℓ)
    (hy : y ∈ openingDarts Q ℓ)
    (h : (Q.bdgOpening ℓ).faceOf (Q.α x) = (Q.bdgOpening ℓ).faceOf (Q.α y)) : g x = g y := by
  classical
  set M := Q.bdgOpening ℓ
  have hφ (z : D) : M.facePerm z = M.σ (Q.α z) := by rw [facePerm_apply, bdgOpening_α]
  -- Extend `g` to the darts that are not ascending through the opposite dart, and to the others
  -- through the next dart of the face of the mobile.
  let g' : D → X := fun z ↦ if z ∈ openingDarts Q ℓ then g (Q.α (M.facePerm z)) else g (Q.α z)
  have hg' (z : D) : g' (M.facePerm z) = g' z := by
    have hmem : M.facePerm z ∈ openingDarts Q ℓ ↔ z ∉ openingDarts Q ℓ := by
      rw [hφ, bdgOpening_σ_mem_openingDarts_iff, α_mem_openingDarts_iff Q ℓ hα]
    by_cases hz : z ∈ openingDarts Q ℓ
    · simp only [g', hmem, hz, not_true_eq_false, ite_true, ite_false]
    · have hαz := (α_mem_openingDarts_iff Q ℓ hα z).2 hz
      simp only [g', hmem, hz, not_false_eq_true, ite_true, ite_false]
      refine isDescentInvariant_iff.1 hg _ _ _ (hmem.2 hz)
        (hφ z ▸ nextVisit_facePerm_bdgOpening_σ Q hαz) ?_
      rw [hφ (M.facePerm z)]
      exact nextVisit_σ_eq_some_bdgOpening_σ Q (α_notMem_openingDarts_of_mem (hmem.2 hz))
  have hval {z : D} (hz : z ∈ openingDarts Q ℓ) : g' (Q.α z) = g z := by
    simp only [g', α_mem_openingDarts_iff Q ℓ hα, hz, not_true_eq_false, ite_false, Q.α_α]
  rw [← hval hx, ← hval hy]
  exact (M.faceOf_eq_faceOf_iff.1 h).apply_eq_of_apply_eq hg'

include hα in
/-- Every face of the mobile contains a dart that is not ascending. -/
private theorem exists_faceOf_bdgOpening_α_eq (f : (Q.bdgOpening ℓ).Face) :
    ∃ x ∈ openingDarts Q ℓ, ((Q.bdgOpening ℓ).faceOf ∘ Q.α) x = f := by
  obtain ⟨x, rfl⟩ := faceOf_surjective _ f
  by_cases hx : x ∈ openingDarts Q ℓ
  · refine ⟨Q.α ((Q.bdgOpening ℓ).facePerm x), ?_, ?_⟩
    · rw [α_mem_openingDarts_iff Q ℓ hα, facePerm_apply, bdgOpening_α,
        bdgOpening_σ_mem_openingDarts_iff, α_mem_openingDarts_iff Q ℓ hα, not_not]
      exact hx
    · rw [comp_apply, Q.α_α, faceOf_facePerm]
  · exact ⟨Q.α x, (α_mem_openingDarts_iff Q ℓ hα x).2 hx, by rw [comp_apply, Q.α_α]⟩

/-- **The faces of the mobile are the local minima of the labels**, if the labels are constant
around each vertex and change by exactly `1` along each edge. The face that corresponds to a local
minimum is the face of the darts that end at it in `Q`. -/
noncomputable def bdgOpeningFaceEquiv :
    {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ≃ (Q.bdgOpening ℓ).Face :=
  (isDescentInvariant_comp_α (faceOf_facePerm _)).localMinEquiv hσ hα
    (exists_faceOf_bdgOpening_α_eq hα)
    fun _ hg _ hx _ hy h ↦ hg.apply_eq_of_faceOf_α_eq hα hx hy h

/-- The local minimum at which the dart `x` starts in `Q` corresponds to the face of the opposite
dart in the mobile. -/
@[simp]
theorem bdgOpeningFaceEquiv_vertexOf (x : D) (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) :
    bdgOpeningFaceEquiv hσ hα ⟨Q.vertexOf x, hx⟩ = (Q.bdgOpening ℓ).faceOf (Q.α x) := by
  rw [bdgOpeningFaceEquiv, IsDescentInvariant.localMinEquiv_vertexOf, comp_apply]

/-! ### The genus of the mobile -/

include hσ hα

/-- The vertices and the faces of the mobile are together as many as those of `Q`, if the labels are
constant around each vertex and change by exactly `1` along each edge. -/
theorem vertexCount_bdgOpening_add_faceCount :
    (Q.bdgOpening ℓ).vertexCount + (Q.bdgOpening ℓ).faceCount = Q.vertexCount + Q.faceCount := by
  classical
  rw [← natCard_vertex, ← natCard_face, ← natCard_vertex, ← natCard_face,
    Nat.card_congr (bdgOpeningVertexEquiv hσ hα), Nat.card_sum,
    ← Nat.card_congr (bdgOpeningFaceEquiv hσ hα),
    ← Nat.card_congr (Equiv.sumCompl (Q.IsLocalMinVertex ℓ)), Nat.card_sum]
  omega

/-- **The mobile of a labelled map has the Euler characteristic of the map**, if the labels are
constant around each vertex and change by exactly `1` along each edge. -/
@[simp]
theorem eulerChar_bdgOpening : (Q.bdgOpening ℓ).eulerChar = Q.eulerChar := by
  have h := vertexCount_bdgOpening_add_faceCount hσ hα
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, edgeCount_bdgOpening,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  omega

/-- The mobile of a labelled map has the genus of the map, if the labels are constant around each
vertex and change by exactly `1` along each edge. If one of the two maps is not connected, then this
is the value `(2 - χ) / 2`, truncated to a natural number. -/
@[simp]
theorem genus_bdgOpening : (Q.bdgOpening ℓ).genus = Q.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_bdgOpening hσ hα]

/-! ### Labels with one local minimum

In this section, the labels are constant around each vertex and change by exactly `1` along each
edge. -/

section Pointed

variable {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v)

include hv

/-- **The mobile of a pointed map has one face.** Here the labels are constant around each vertex
and change by exactly `1` along each edge, and `v` is their only local minimum. The map can have any
genus. -/
theorem faceCount_bdgOpening : (Q.bdgOpening ℓ).faceCount = 1 := by
  rw [← natCard_face, ← Nat.card_congr (bdgOpeningFaceEquiv hσ hα),
    natCard_isLocalMinVertex_eq_one hσ hα hv]

/-- **The mobile of a pointed map is a tree iff the map is planar.** Here the labels are constant
around each vertex and change by exactly `1` along each edge, and `v` is their only local
minimum. -/
theorem isTree_bdgOpening_iff : (Q.bdgOpening ℓ).IsTree ↔ Q.IsPlanar := by
  have hF := faceCount_bdgOpening hσ hα hv
  simp only [isTree_iff, isPlanar_iff, isConnected_of_faceCount_eq_one hF,
    isConnected_of_forall_isLocalMinVertex_eq hσ hα hv, eulerChar_bdgOpening hσ hα, hF, and_true]

end Pointed

omit hσ hα

/-! ### The colours and the labels of the mobile -/

omit [Finite D] in
variable (Q ℓ) in
/-- The colour of the vertex of the mobile at which a dart starts: `true` for white, if the dart is
not ascending, and `false` for black, if it is ascending. -/
def bdgOpeningColor (x : D) : Bool := !decide (ℓ (Q.α x) = ℓ x + 1)

omit [Finite D] in
/-- A dart starts at a white vertex of the mobile iff it is not ascending. -/
@[simp]
theorem bdgOpeningColor_eq_true_iff {x : D} :
    bdgOpeningColor Q ℓ x = true ↔ x ∉ openingDarts Q ℓ := by
  simp [bdgOpeningColor]

omit [Finite D] in
/-- A dart starts at a black vertex of the mobile iff it is ascending. -/
@[simp]
theorem bdgOpeningColor_eq_false_iff {x : D} :
    bdgOpeningColor Q ℓ x = false ↔ x ∈ openingDarts Q ℓ := by
  simp [bdgOpeningColor]

variable (Q ℓ) in
/-- The colour is constant around each vertex of the mobile. The labels are arbitrary. -/
@[simp]
theorem bdgOpeningColor_σ (x : D) :
    bdgOpeningColor Q ℓ ((Q.bdgOpening ℓ).σ x) = bdgOpeningColor Q ℓ x := by
  rw [Bool.eq_iff_iff, bdgOpeningColor_eq_true_iff, bdgOpeningColor_eq_true_iff,
    bdgOpening_σ_mem_openingDarts_iff]

omit [Finite D] in
variable (Q) in
/-- The colours of the mobile commute with transport along a bijection of the darts, with the labels
and the dart read through the bijection. -/
@[simp]
theorem bdgOpeningColor_transport {D' : Type*} (e : D ≃ D') (ℓ : D' → ℤ) (x : D') :
    bdgOpeningColor (Q.transport e) ℓ x = bdgOpeningColor Q (ℓ ∘ e) (e.symm x) := by
  simp [bdgOpeningColor]

omit [Finite D] in
variable (Q ℓ) in
/-- The labels of the mobile rooted at the dart `r`. A dart that starts at a white vertex has its
label in `Q`, shifted by the label of `r`. A dart that starts at a black vertex has the label
`0`. -/
def bdgOpeningLabel (r x : D) : ℤ := if ℓ (Q.α x) = ℓ x + 1 then 0 else ℓ x - ℓ r

omit [Finite D] in
/-- The labels of the mobile vanish on the darts that start at black vertices. -/
@[simp]
theorem bdgOpeningLabel_of_mem (r : D) {x : D} (hx : x ∈ openingDarts Q ℓ) :
    bdgOpeningLabel Q ℓ r x = 0 := by
  rw [bdgOpeningLabel, ite_eq_left ((mem_openingDarts_iff Q ℓ x).1 hx)]

omit [Finite D] in
/-- The label of the mobile at a dart that starts at a white vertex. -/
@[simp]
theorem bdgOpeningLabel_of_notMem (r : D) {x : D} (hx : x ∉ openingDarts Q ℓ) :
    bdgOpeningLabel Q ℓ r x = ℓ x - ℓ r := by
  rw [bdgOpeningLabel, ite_eq_right ((mem_openingDarts_iff Q ℓ x).not.1 hx)]

include hσ in
/-- If the labels of `Q` are constant around each vertex, then the labels of the mobile are constant
around each vertex of the mobile. -/
@[simp]
theorem bdgOpeningLabel_σ (r x : D) :
    bdgOpeningLabel Q ℓ r ((Q.bdgOpening ℓ).σ x) = bdgOpeningLabel Q ℓ r x := by
  by_cases hx : x ∈ openingDarts Q ℓ
  · rw [bdgOpeningLabel_of_mem r hx,
      bdgOpeningLabel_of_mem r ((bdgOpening_σ_mem_openingDarts_iff Q).2 hx)]
  · rw [bdgOpeningLabel_of_notMem r hx,
      bdgOpeningLabel_of_notMem r ((bdgOpening_σ_mem_openingDarts_iff Q).not.2 hx),
      bdgOpening_σ_apply_of_notMem Q hx, apply_inducedMap_of_comp_eq hσ]

omit [Finite D] in
variable (Q) in
/-- The labels of the mobile commute with transport along a bijection of the darts, with the labels
of the map, the root and the dart read through the bijection. -/
@[simp]
theorem bdgOpeningLabel_transport {D' : Type*} (e : D ≃ D') (ℓ : D' → ℤ) (r x : D') :
    bdgOpeningLabel (Q.transport e) ℓ r x =
      bdgOpeningLabel Q (ℓ ∘ e) (e.symm r) (e.symm x) := by
  simp [bdgOpeningLabel]

include hσ hα in
/-- Let the labels be constant around each vertex and change by exactly `1` along each edge. From a
dart to the next one in the rotation of the mobile, the label in `Q` of the opposite dart goes down
by at most `1`. At the ascending darts, this is the condition on the white neighbours of a black
vertex. At the other darts, the two labels are equal. -/
theorem sub_one_le_apply_α_bdgOpening_σ (x : D) :
    ℓ (Q.α x) - 1 ≤ ℓ (Q.α ((Q.bdgOpening ℓ).σ x)) := by
  by_cases hx : x ∈ openingDarts Q ℓ
  swap
  · have hy := (bdgOpening_σ_mem_openingDarts_iff Q).not.2 hx
    have hxy : ℓ ((Q.bdgOpening ℓ).σ x) = ℓ x := by
      rw [bdgOpening_σ_apply_of_notMem Q hx, apply_inducedMap_of_comp_eq hσ]
    rw [notMem_openingDarts_iff Q ℓ hα] at hx hy
    omega
  have hy := (bdgOpening_σ_mem_openingDarts_iff Q).2 hx
  obtain ⟨n, hn, hnx, -, hno⟩ := nextVisit_eq_some_iff.1 (nextVisit_facePerm_bdgOpening_σ Q hx)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have h := apply_facePerm_iterate_add_of_mem_openingDarts Q ℓ hσ hα (i := n) hy
    fun j hj hjn ↦ hno j hj (Nat.lt_succ_of_le hjn)
  rw [hnx] at h
  rw [mem_openingDarts_iff] at hx hy
  omega

/-- **The mobile of a pointed planar map is a labelled mobile.** Here the labels are constant around
each vertex and change by exactly `1` along each edge, `v` is their only local minimum, and the root
`r` starts at a white vertex, that is, `r` is not ascending. -/
theorem IsPlanar.isMobileMap_bdgOpening (hP : Q.IsPlanar) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v)
    {r : D} (hr : r ∉ openingDarts Q ℓ) :
    (Q.bdgOpening ℓ).IsMobileMap (bdgOpeningColor Q ℓ) (bdgOpeningLabel Q ℓ r) r where
  isTree := (isTree_bdgOpening_iff hσ hα hv).2 hP
  color_σ := bdgOpeningColor_σ Q ℓ
  color_α x := by
    rw [ne_eq, Bool.eq_iff_iff, bdgOpening_α, bdgOpeningColor_eq_true_iff,
      bdgOpeningColor_eq_true_iff, α_mem_openingDarts_iff Q ℓ hα]
    tauto
  color_root := bdgOpeningColor_eq_true_iff.2 hr
  apply_σ x _ := bdgOpeningLabel_σ hσ r x
  apply_black x hx := bdgOpeningLabel_of_mem r (bdgOpeningColor_eq_false_iff.1 hx)
  apply_root := by rw [bdgOpeningLabel_of_notMem r hr, sub_self]
  sub_one_le x hx := by
    rw [bdgOpeningColor_eq_false_iff] at hx
    rw [bdgOpening_α, bdgOpeningLabel_of_notMem r (α_notMem_openingDarts_of_mem hx),
      bdgOpeningLabel_of_notMem r
        (α_notMem_openingDarts_of_mem ((bdgOpening_σ_mem_openingDarts_iff Q).2 hx))]
    have := sub_one_le_apply_α_bdgOpening_σ hσ hα x
    omega

/-- **A pointed planar bipartite map has a labelled mobile.** Label the darts of a planar bipartite
map by the distances to a vertex `v`, and let `r` be a dart that leads to a vertex closer to `v`. By
`TauCeti.CombinatorialMap.bdgOpeningVertexEquiv` and
`TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`, the white vertices of this
mobile are the vertices of the map other than `v`, and its black vertices are the faces. -/
theorem IsPlanar.isMobileMap_bdgOpening_distLabel (hP : Q.IsPlanar) (hB : Q.IsBipartite)
    (v : Q.Vertex) {r : D} (hr : r ∉ openingDarts Q (Q.distLabel v)) :
    (Q.bdgOpening (Q.distLabel v)).IsMobileMap (bdgOpeningColor Q (Q.distLabel v))
      (bdgOpeningLabel Q (Q.distLabel v) r) r :=
  hP.isMobileMap_bdgOpening (Q.distLabel_σ v) (hP.isConnected.abs_distLabel_α_sub hB v)
    (fun _ ↦ hB.isLocalMinVertex_distLabel_iff.1) hr

end CombinatorialMap

end TauCeti
