/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Coarsening
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex

/-!
# Equivalence and compatible refinement of finite wall diagrams

Two finite wall diagrams over the same group are equivalent when their path products agree on all
matching admissible vertex lists, each testing admissibility in its own wall family. Equivalence is
reflexive, symmetric, and transitive (via simultaneous vertex perturbation for three complexes).
Normal reversal with label inversion, deletion of identity-labelled walls, and
compatible refinement on a subdivision produce equivalent diagrams. Equivalence preserves
consistency, commutes with mapping labels, and makes integral affine transport functorial.

Follows Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4), §2. Adapted from
`Mei/Geometry/ScatteringDiagram/{Equivalence,Refinement/Basic,AffineTransport/Basic}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0; original authors: Codex and Claude).
-/

public section

noncomputable section

open Set TauCeti.WallComplement

namespace TauCeti.FiniteWallDiagram

section Equivalence

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}
  {C C' C'' : FinitePolyhedralComplex h} {H K : Type*} [Group H] [Group K]

/-- Two diagrams are equivalent when their path products agree on all matching admissible vertex
lists, with each diagram testing admissibility in its own wall family. -/
def Equivalent (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H) : Prop :=
  ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
    ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      D.pathProduct p = E.pathProduct q

/-- Equivalence compares products on matching vertex lists. -/
theorem equivalent_iff (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H) :
    D.Equivalent E ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄
        (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
        p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
          D.pathProduct p = E.pathProduct q := Iff.rfl

/-- Every finite wall diagram is equivalent to itself. -/
@[refl] theorem Equivalent.refl (D : FiniteWallDiagram C H) : D.Equivalent D :=
  fun {_ _ _ _} p q hpq => D.pathProduct_eq_of_vertices_eq p q hpq

variable {D : FiniteWallDiagram C H} {E : FiniteWallDiagram C' H} {F : FiniteWallDiagram C'' H}

/-- Equivalent diagrams give the same product along matching vertex lists. -/
theorem Equivalent.pathProduct_eq (hDE : D.Equivalent E)
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    {x' y' : WallComplement (fun P : C'.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.pathProduct p = E.pathProduct q :=
  hDE p q hpq

/-- Equivalence can be tested on single affine segments admissible for both diagrams. -/
theorem equivalent_iff_pathProduct_toPath_eq :
    D.Equivalent E ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄
        (e : x ⟶ y) (f : x' ⟶ y'), x.val = x'.val → y.val = y'.val →
          D.pathProduct e.toPath = E.pathProduct f.toPath := by
  constructor
  · intro he x y x' y' e f hx hy
    exact he.pathProduct_eq e.toPath f.toPath (by simp [hx, hy])
  · intro hseg
    rw [equivalent_iff]
    intro x y x' y' p
    induction p generalizing y' with
    | nil =>
      intro q hpq
      cases q with
      | nil => simp
      | cons q f =>
        have hl := congrArg List.length hpq
        simp at hl
    | @cons u v p e ih =>
      intro q hpq
      cases q with
      | nil =>
        have hl := congrArg List.length hpq
        simp at hl
      | @cons u' v' q f =>
        simp only [Quiver.Path.vertices_cons, List.map_concat, List.concat_inj] at hpq
        have hu : u.val = u'.val := by
          have hlast := congrArg List.getLast? hpq.1
          simpa [List.getLast?_eq_some_getLast p.vertices_ne_nil,
            List.getLast?_eq_some_getLast q.vertices_ne_nil] using hlast
        rw [← Quiver.Path.comp_toPath_eq_cons, ← Quiver.Path.comp_toPath_eq_cons,
          pathProduct_comp, pathProduct_comp, hseg e f hu hpq.2, ih q hpq.1]

/-- Two consistent diagrams are equivalent exactly when their transports agree between
any two ambient points allowed in both diagrams. -/
theorem IsConsistent.equivalent_iff_transport_eq (hD : D.IsConsistent) (hE : E.IsConsistent) :
    D.Equivalent E ↔
      ∀ ⦃x y : WallComplement (fun P : C.walls => (P : Set V))⦄
        ⦃x' y' : WallComplement (fun P : C'.walls => (P : Set V))⦄,
        x.val = x'.val → y.val = y'.val → hD.transport x y = hE.transport x' y' := by
  constructor
  · intro he x y x' y' hx hy
    obtain ⟨p, q, hpq⟩ := C.exists_admissiblePLPath_vertices_map_val_eq C' hx hy
    rw [← hD.pathProduct_eq_transport p, ← hE.pathProduct_eq_transport q,
      he.pathProduct_eq p q hpq]
  · intro he
    rw [equivalent_iff_pathProduct_toPath_eq]
    intro x y x' y' e f hx hy
    rw [hD.pathProduct_eq_transport, hE.pathProduct_eq_transport, he hx hy]

/-- Equivalence of finite wall diagrams is symmetric. -/
@[symm] theorem Equivalent.symm (hDE : D.Equivalent E) : E.Equivalent D :=
  fun {_ _ _ _} p q hpq => (hDE.pathProduct_eq q p hpq.symm).symm

/-- Equivalence of finite wall diagrams is transitive across arbitrary wall complexes. -/
@[trans] theorem Equivalent.trans (hDE : D.Equivalent E) (hEF : E.Equivalent F) :
    D.Equivalent F := fun _ _ _ _ p q hpq => by
  let := h.finiteDimensional; let A : Fin 3 → FinitePolyhedralComplex h := ![C, C', C'']
  obtain ⟨ε, hε, hp⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  obtain ⟨η, hη, hq⟩ := F.exists_pos_pathProduct_eq_of_forall₂_dist_lt q
  obtain ⟨n, v, hv, hr⟩ := WallComplement.exists_admissibleChains_forall₂_dist_lt
    (fun j (P : (A j).walls) => (P : Set V))
    (fun j P => (A j).isConvexPolyhedron_wall P)
    (fun j P => (A j).finrank_direction_affineSpan_wall_add_one P)
    (l := p.vertices.map WallComplement.val) (by simpa using p.vertices_ne_nil) (lt_min hε hη)
  obtain ⟨_, _, r₀, hv₀⟩ := WallComplement.exists_path_of_mem_admissibleChains
    (by simpa [A] using hv 0 : v ∈ admissibleChains (fun P : C.walls => (P : Set V)) n)
  obtain ⟨_, _, r₁, hv₁⟩ := WallComplement.exists_path_of_mem_admissibleChains
    (by simpa [A] using hv 1 : v ∈ admissibleChains (fun P : C'.walls => (P : Set V)) n)
  obtain ⟨_, _, r₂, hv₂⟩ := WallComplement.exists_path_of_mem_admissibleChains
    (by simpa [A] using hv 2 : v ∈ admissibleChains (fun P : C''.walls => (P : Set V)) n)
  have hp₀ := hr.imp fun _ _ ht => ht.trans_le (min_le_left ε η)
  have hq₂ := hr.imp fun _ _ ht => ht.trans_le (min_le_right ε η)
  rw [← hv₀] at hp₀; rw [hpq, ← hv₂] at hq₂
  exact (hp r₀ hp₀).symm.trans <| (hDE.pathProduct_eq r₀ r₁ (hv₀.trans hv₁.symm)).trans <|
    (hEF.pathProduct_eq r₁ r₂ (hv₁.trans hv₂.symm)).trans (hq r₂ hq₂)

/-- Applying a homomorphism to both label families preserves equivalence. -/
theorem Equivalent.mapLabels (hDE : D.Equivalent E) (f : H →* K) :
    (D.mapLabels f).Equivalent (E.mapLabels f) :=
  fun _ _ _ _ p q hpq => by
    simpa only [pathProduct_mapLabels] using
      congrArg f (hDE.pathProduct_eq p q hpq)
/-- Reversing normals and inverting their labels preserves equivalence. -/
theorem equivalent_reorient (D : FiniteWallDiagram C H) (s : C.walls → Bool) :
    D.Equivalent (D.reorient s) := fun _ _ _ _ p q hpq => by
  simpa only [pathProduct_reorient] using D.pathProduct_eq_of_vertices_eq p q hpq
/-- Deleting walls with identity labels preserves equivalence. -/
theorem equivalent_restrict (D : FiniteWallDiagram C H) (hW : C'.walls ⊆ C.walls)
    (hlabel : ∀ P : C.walls, P.val ∉ C'.walls → D.label P = 1) :
    D.Equivalent (D.restrict hW) := fun _ _ _ _ p q hpq => by
  rw [← D.pathProduct_restrict hW hlabel p]
  exact (D.restrict hW).pathProduct_eq_of_vertices_eq _ q
    ((WallComplement.vertices_restrictPrefunctor (fun P : C.walls => (P : Set V))
      (fun P : C'.walls => (⟨P.val, hW P.property⟩ : C.walls)) p).trans hpq)

/-- Consistency is preserved by equivalence, even when the complexes differ. -/
theorem Equivalent.isConsistent (hDE : D.Equivalent E) (hc : D.IsConsistent) : E.IsConsistent := by
  let := h.finiteDimensional; let A : Fin 2 → FinitePolyhedralComplex h := ![C, C']
  have hpoly j (P : (A j).walls) :=
    (A j).isConvexPolyhedron_wall P
  have hdim j (P : (A j).walls) := (A j).finrank_direction_affineSpan_wall_add_one P
  obtain ⟨w₀, hw₀⟩ := (WallComplement.dense_iInter_admissibleChains
    (fun j (P : (A j).walls) => (P : Set V)) hpoly hdim 0).nonempty
  have hoff (j : Fin 2) := notMem_of_mem_admissibleChains (Set.mem_iInter.mp hw₀ j) 0
  let bE : WallComplement (fun P : C'.walls => (P : Set V)) := ⟨w₀ 0, hoff 1⟩
  refine (E.isConsistent_iff_pathProduct_eq_one_at bE).mpr fun p => ?_
  cases p with
  | nil => simp
  | cons q last =>
    cases q with
    | nil => simp [pathProduct_def]
    | cons q e =>
      obtain ⟨ε, hε, hst⟩ := E.exists_pos_pathProduct_eq_of_forall₂_dist_lt ((q.cons e).cons last)
      obtain ⟨l, hcl, hp⟩ := exists_admissible_loops_forall₂_dist_lt (b := bE)
        (fun j (P : (A j).walls) => (P : Set V)) hpoly hdim hoff q e last hε
      obtain ⟨qC, hC⟩ := hp 0
      obtain ⟨qE, hE⟩ := hp 1
      rw [← hE] at hcl
      rw [← hst qE hcl, ← hDE.pathProduct_eq qC qE (hC.trans hE.symm)]
      exact D.isConsistent_iff_pathProduct_eq_one.mp hc _ qC

/-- Equivalent diagrams are consistent simultaneously. -/
theorem Equivalent.isConsistent_iff (hDE : D.Equivalent E) : D.IsConsistent ↔ E.IsConsistent :=
  ⟨hDE.isConsistent, hDE.symm.isConsistent⟩

end Equivalence

section Refinement

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C C' : FinitePolyhedralComplex h} {H : Type*}

/-- `E` is a compatible refinement of `D` when its complex subdivides that of `D`, every wall
contained in a wall of `D` inherits that wall's label and its coorientation, and
all remaining walls carry the identity label. -/
structure IsCompatibleRefinement [One H] (E : FiniteWallDiagram C' H)
    (D : FiniteWallDiagram C H) : Prop where
  isSubdivision : C'.IsSubdivision C
  coorientation_eq_of_subset : ∀ (Q : C'.walls) (P : C.walls), (Q : Set V) ⊆ P →
    E.coorientation Q = D.coorientation P
  label_eq_of_subset : ∀ (Q : C'.walls) (P : C.walls), (Q : Set V) ⊆ P → E.label Q = D.label P
  label_eq_one : ∀ Q : C'.walls, (∀ P : C.walls, ¬(Q : Set V) ⊆ P) → E.label Q = 1

namespace IsCompatibleRefinement

/-- A compatible refinement agrees with the original diagram on all matching admissible paths. -/
theorem pathProduct_eq [Group H] {E : FiniteWallDiagram C' H} {D : FiniteWallDiagram C H}
    (hED : E.IsCompatibleRefinement D)
    {x y : WallComplement (fun P : C'.walls => (P : Set V))}
    {x' y' : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    E.pathProduct p = D.pathProduct q := by
  classical
  rw [pathProduct_def, pathProduct_def]
  refine p.lift_crossingWord_eq_of_complex_subdivision hED.isSubdivision E.normal D.normal
    (fun Q => (E.ker_normal Q).le) (fun P => (D.ker_normal P).le) E.label D.label
    (fun Q P hQP => by
      rw [ite_eq_left (E.exists_pos_normal_eq_smul Q (D.normal_ne_zero P)
        ((hED.coorientation_eq_of_subset Q P hQP).trans (D.ray_normal P).symm)),
        hED.label_eq_of_subset Q P hQP]) hED.label_eq_one q hpq

/-- A refinement is equivalent to the original diagram. -/
theorem equivalent [Group H] {E : FiniteWallDiagram C' H} {D : FiniteWallDiagram C H}
    (hED : E.IsCompatibleRefinement D) : E.Equivalent D :=
  fun {_ _ _ _} p q hpq => hED.pathProduct_eq p q hpq
/-- Refinement preserves and reflects consistency. -/
theorem isConsistent_iff [Group H] {E : FiniteWallDiagram C' H} {D : FiniteWallDiagram C H}
    (hED : E.IsCompatibleRefinement D) : E.IsConsistent ↔ D.IsConsistent :=
  hED.equivalent.isConsistent_iff
end IsCompatibleRefinement
end Refinement

section AffineFunctoriality
variable {N N' V V' H : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {C C' : FinitePolyhedralComplex h} [Group H]

/-- Pulling a path back from the image complex computes the transported path product. -/
@[simp] theorem pathProduct_mapPath_imageSymmPrefunctor (D : FiniteWallDiagram C H)
    (e : Toric.IntegralAffineEquiv h h')
    {x' y' : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))}
    (q : AdmissiblePLPath x' y') :
    D.pathProduct ((C.imageSymmPrefunctor e).mapPath q) = (D.image e).pathProduct q := by
  rw [← D.pathProduct_image e ((C.imageSymmPrefunctor e).mapPath q)]
  refine (D.image e).pathProduct_eq_of_vertices_eq _ _ ?_
  rw [C.vertices_mapPath_imagePrefunctor, C.vertices_mapPath_imageSymmPrefunctor, List.map_map]
  simp [Function.comp_def]
/-- Integral affine transport preserves equivalence. -/
theorem Equivalent.image {D : FiniteWallDiagram C H} {E : FiniteWallDiagram C' H}
    (hDE : D.Equivalent E) (e : Toric.IntegralAffineEquiv h h') :
    (D.image e).Equivalent (E.image e) := fun _ _ _ _ p q hpq => by
  rw [← D.pathProduct_mapPath_imageSymmPrefunctor e p,
    ← E.pathProduct_mapPath_imageSymmPrefunctor e q]
  exact hDE.pathProduct_eq _ _ (by
    rw [C.vertices_mapPath_imageSymmPrefunctor, C'.vertices_mapPath_imageSymmPrefunctor, hpq])
/-- Integral affine transport preserves and reflects equivalence. -/
@[simp] theorem equivalent_image_iff (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H)
    (e : Toric.IntegralAffineEquiv h h') : (D.image e).Equivalent (E.image e) ↔ D.Equivalent E :=
  ⟨fun hDE _ _ _ _ p q hpq => by
    rw [← D.pathProduct_image e p, ← E.pathProduct_image e q]
    exact hDE.pathProduct_eq _ _ (by
      rw [C.vertices_mapPath_imagePrefunctor, C'.vertices_mapPath_imagePrefunctor, hpq]),
   fun hDE => hDE.image e⟩
/-- Integral affine transport preserves and reflects consistency. -/
@[simp] theorem isConsistent_image_iff (D : FiniteWallDiagram C H)
    (e : Toric.IntegralAffineEquiv h h') : (D.image e).IsConsistent ↔ D.IsConsistent := by
  rw [isConsistent_iff, isConsistent_iff]
  exact ⟨fun hc _ _ p q => by
      rw [← D.pathProduct_image e p, ← D.pathProduct_image e q]; exact hc _ _,
    fun hc _ _ p q => by
      rw [← D.pathProduct_mapPath_imageSymmPrefunctor e p,
        ← D.pathProduct_mapPath_imageSymmPrefunctor e q]
      exact hc _ _⟩
/-- Transport by the identity acts as the identity up to equivalence. -/
theorem image_refl_equivalent (D : FiniteWallDiagram C H) :
    (D.image (Toric.IntegralAffineEquiv.refl h)).Equivalent D := fun _ _ _ _ p q hpq => by
  rw [← D.pathProduct_image (Toric.IntegralAffineEquiv.refl h) q]
  refine (D.image (Toric.IntegralAffineEquiv.refl h)).pathProduct_eq_of_vertices_eq p _ ?_
  rw [C.vertices_mapPath_imagePrefunctor]; simpa using hpq
/-- Successive transports compose up to equivalence. -/
theorem image_trans_equivalent {N'' V'' : Type*} [AddCommGroup N''] [NormedAddCommGroup V'']
    [NormedSpace ℝ V''] {i'' : N'' →+ V''} {h'' : Toric.IsIntegralLattice i''}
    (D : FiniteWallDiagram C H) (e : Toric.IntegralAffineEquiv h h')
    (f : Toric.IntegralAffineEquiv h' h'') :
    ((D.image e).image f).Equivalent (D.image (e.trans f)) := fun _ _ _ _ p q hpq => by
  rw [← (D.image e).pathProduct_mapPath_imageSymmPrefunctor f p,
    ← D.pathProduct_mapPath_imageSymmPrefunctor e _,
    ← D.pathProduct_mapPath_imageSymmPrefunctor (e.trans f) q]
  refine D.pathProduct_eq_of_vertices_eq _ _ ?_
  rw [C.vertices_mapPath_imageSymmPrefunctor, (C.image e).vertices_mapPath_imageSymmPrefunctor,
    C.vertices_mapPath_imageSymmPrefunctor,
    List.map_map, hpq]
  exact List.map_congr_left fun a _ => (e.toAffineEquiv.trans f.toAffineEquiv).injective (by simp)
/-- Transport by the inverse undoes transport up to equivalence. -/
theorem image_symm_image_equivalent (D : FiniteWallDiagram C H)
    (e : Toric.IntegralAffineEquiv h h') :
    ((D.image e).image e.symm).Equivalent D := by
  have he := D.image_trans_equivalent e e.symm
  rw [Toric.IntegralAffineEquiv.self_trans_symm] at he; exact he.trans D.image_refl_equivalent
end AffineFunctoriality

end TauCeti.FiniteWallDiagram
