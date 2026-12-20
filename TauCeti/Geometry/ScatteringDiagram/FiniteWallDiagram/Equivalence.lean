/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.Subdivision
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Basic
import TauCeti.Data.List.Forall2
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Coarsening
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation
import TauCeti.Geometry.ScatteringDiagram.Path.Perturbation

/-!
# Equivalence and compatible refinement of finite wall diagrams

Two finite wall diagrams over the same group are equivalent when their path products agree on all
matching admissible vertex lists, each testing admissibility in its own wall family. Equivalence is
reflexive, symmetric, and transitive (via simultaneous vertex perturbation for three complexes).
Positive rescaling, normal reversal with label inversion, deletion of identity-labelled walls, and
compatible refinement on a subdivision produce equivalent diagrams. Equivalence preserves
consistency, commutes with relabelling, and makes integral affine transport functorial.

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

/-- Sufficiently small perturbations of all vertices preserve the path product. -/
theorem exists_pos_pathProduct_eq_of_forall₂_dist_lt (D : FiniteWallDiagram C H)
    {x y : WallComplement (fun P : C.walls => (P : Set V))} (p : AdmissiblePLPath x y) :
    ∃ ε > 0, ∀ {x' y' : WallComplement (fun P : C.walls => (P : Set V))}
      (q : AdmissiblePLPath x' y'),
      List.Forall₂ (fun a b => dist a b < ε) (p.vertices.map WallComplement.val)
        (q.vertices.map WallComplement.val) → D.pathProduct q = D.pathProduct p := by
  obtain ⟨ε, hε, hq⟩ := p.exists_pos_crossingWord_eq_of_forall₂_dist_lt D.normal
    fun P => (D.ker_normal P).le
  exact ⟨ε, hε, fun q hdist => by rw [pathProduct_def, pathProduct_def, hq q hdist]⟩

/-- Path products depend only on the ambient vertex list. -/
theorem pathProduct_eq_of_vertices_eq (D : FiniteWallDiagram C H)
    {x y x' y' : WallComplement (fun P : C.walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    D.pathProduct p = D.pathProduct q := by
  obtain ⟨ε, hε, hclose⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  exact (hclose q (hpq ▸ List.forall₂_same.mpr fun _ _ => by simpa using hε)).symm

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

@[refl] theorem Equivalent.refl (D : FiniteWallDiagram C H) : D.Equivalent D :=
  fun {_ _ _ _} p q hpq => D.pathProduct_eq_of_vertices_eq p q hpq

variable {D : FiniteWallDiagram C H} {E : FiniteWallDiagram C' H} {F : FiniteWallDiagram C'' H}

@[symm] theorem Equivalent.symm (hDE : D.Equivalent E) : E.Equivalent D :=
  fun {_ _ _ _} p q hpq => (hDE q p hpq.symm).symm

/-- Equivalence of finite wall diagrams is transitive across arbitrary wall complexes. -/
@[trans] theorem Equivalent.trans (hDE : D.Equivalent E) (hEF : E.Equivalent F) :
    D.Equivalent F := fun _ _ _ _ p q hpq => by
  let := h.finiteDimensional; let A : Fin 3 → FinitePolyhedralComplex h := ![C, C', C'']
  obtain ⟨ε, hε, hp⟩ := D.exists_pos_pathProduct_eq_of_forall₂_dist_lt p
  obtain ⟨η, hη, hq⟩ := F.exists_pos_pathProduct_eq_of_forall₂_dist_lt q
  obtain ⟨n, v, hv, hr⟩ := WallComplement.exists_admissibleChains_forall₂_dist_lt
    (fun j (P : (A j).walls) => (P : Set V))
    (fun j P => (A j).isConvexPolyhedron
      (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1)
    (fun _ P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2)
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
  exact (hp r₀ hp₀).symm.trans <| (hDE r₀ r₁ (hv₀.trans hv₁.symm)).trans <|
    (hEF r₁ r₂ (hv₁.trans hv₂.symm)).trans (hq r₂ hq₂)

/-- Applying a homomorphism to both label families preserves equivalence. -/
theorem Equivalent.relabel (hDE : D.Equivalent E) (f : H →* K) :
    (D.relabel f).Equivalent (E.relabel f) :=
  fun _ _ _ _ p q hpq => by simpa only [pathProduct_relabel] using congrArg f (hDE p q hpq)
/-- Positive scaling of the normals preserves equivalence. -/
theorem equivalent_rescale (D : FiniteWallDiagram C H) (r : C.walls → ℝ) (hr : ∀ P, 0 < r P) :
    D.Equivalent (D.rescale r hr) := fun _ _ _ _ p q hpq => by
  simpa only [pathProduct_rescale] using D.pathProduct_eq_of_vertices_eq p q hpq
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

private theorem exists_common_vertex (C C' : FinitePolyhedralComplex h) :
    ∃ b : WallComplement (fun P : C'.walls => (P : Set V)), ∀ P : C.walls, b.val ∉ (P : Set V) := by
  let := h.finiteDimensional; let A : Fin 2 → FinitePolyhedralComplex h := ![C, C']
  have hpoly j (P : (A j).walls) :=
    (A j).isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
  have hdim j (P : (A j).walls) := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2
  obtain ⟨w₀, hw₀⟩ := (WallComplement.dense_iInter_admissibleChains
    (fun j (P : (A j).walls) => (P : Set V)) hpoly hdim 0).nonempty
  let bC : WallComplement (fun P : C.walls => (P : Set V)) :=
    ⟨w₀ 0, notMem_of_mem_admissibleChains (by simpa [A] using Set.mem_iInter.mp hw₀ 0) 0⟩
  let bE : WallComplement (fun P : C'.walls => (P : Set V)) :=
    ⟨w₀ 0, notMem_of_mem_admissibleChains (by simpa [A] using Set.mem_iInter.mp hw₀ 1) 0⟩
  exact ⟨bE, bC.notMem⟩

private theorem exists_admissible_loops_forall₂_dist_lt
    (bE : WallComplement (fun P : C'.walls => (P : Set V)))
    (hb : ∀ P : C.walls, bE.val ∉ (P : Set V))
    {x y : WallComplement (fun P : C'.walls => (P : Set V))}
    (q : AdmissiblePLPath bE x) (e : x ⟶ y) (last : y ⟶ bE) {ε : ℝ} (hε : 0 < ε) :
    let bC : WallComplement (fun P : C.walls => (P : Set V)) := ⟨bE.val, hb⟩
    ∃ (qC : AdmissiblePLPath bC bC) (qE : AdmissiblePLPath bE bE),
      qC.vertices.map WallComplement.val = qE.vertices.map WallComplement.val ∧
      List.Forall₂ (fun a c => dist a c < ε) (((q.cons e).cons last).vertices.map
        WallComplement.val) (qE.vertices.map WallComplement.val) := by
  intro bC
  let := h.finiteDimensional; let A : Fin 2 → FinitePolyhedralComplex h := ![C, C']
  have hpoly j (P : (A j).walls) :=
    (A j).isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
  have hdim j (P : (A j).walls) := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2
  have hnot : ∀ j (P : (A j).walls), bE.val ∉ (P : Set V) := fun j P => by
    fin_cases j; exacts [bC.notMem P, bE.notMem P]
  let l := (q.vertices.map WallComplement.val).tail.concat (q.cons e).end.val
  have hl : l.length = (q.vertices.map WallComplement.val).tail.length + 1 := by simp [l]
  let v : Fin _ → V := fun j => l.get (Fin.cast hl.symm j)
  have hv : List.ofFn v = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  obtain ⟨w, hw, hdist⟩ := (WallComplement.dense_iInter_admissibleInteriorVertices
    (fun j (P : (A j).walls) => (P : Set V)) hpoly hdim _ hnot hnot).exists_dist_lt v hε
  obtain ⟨qC, hqC⟩ := WallComplement.exists_path_of_mem_admissibleInteriorVertices
    (by simpa [A] using Set.mem_iInter.mp hw 0 :
      w ∈ admissibleInteriorVertices (fun P : C.walls => (P : Set V)) _ bC.val bC.val)
  obtain ⟨qE, hqE⟩ := WallComplement.exists_path_of_mem_admissibleInteriorVertices
    (by simpa [A] using Set.mem_iInter.mp hw 1 :
      w ∈ admissibleInteriorVertices (fun P : C'.walls => (P : Set V)) _ bE.val bE.val)
  have hvw : List.Forall₂ (fun a c => dist a c < ε) (List.ofFn v) (List.ofFn w) :=
    List.forall₂_ofFn_left_iff.mpr ⟨w, (dist_pi_lt_iff hε).mp hdist, rfl⟩
  have hq : q.vertices.map WallComplement.val =
      bE.val :: (q.vertices.map WallComplement.val).tail :=
    (List.cons_head_tail (by simpa using q.vertices_ne_nil)).symm.trans (by simp)
  have hcl : List.Forall₂ (fun a c => dist a c < ε) (((q.cons e).cons last).vertices.map
      WallComplement.val) (qE.vertices.map WallComplement.val) := by
    have hp_eq : (((q.cons e).cons last).vertices.map WallComplement.val) =
        bE.val :: (List.ofFn v).concat bE.val := by
      simp only [Quiver.Path.vertices_cons, List.map_concat, hv, l, Quiver.Path.end_cons]
      rw [hq]; simp only [List.tail_cons, List.concat_eq_append, List.cons_append]
    rw [hp_eq, hqE]; simp only [List.concat_eq_append]
    exact .cons (by simpa using hε) (List.rel_append hvw (.cons (by simpa using hε) .nil))
  exact ⟨qC, qE, by rw [hqC, hqE], hcl⟩

/-- Consistency is preserved by equivalence, even when the complexes differ. -/
theorem Equivalent.isConsistent (hDE : D.Equivalent E) (hc : D.IsConsistent) : E.IsConsistent := by
  obtain ⟨bE, hb⟩ := exists_common_vertex C C'
  refine (E.isConsistent_iff_loops_at bE).mpr fun p => ?_
  cases p with
  | nil => simp
  | cons q last =>
    cases q with
    | nil => simp [pathProduct_def]
    | cons q e =>
      obtain ⟨ε, hε, hst⟩ := E.exists_pos_pathProduct_eq_of_forall₂_dist_lt ((q.cons e).cons last)
      obtain ⟨qC, qE, heq, hcl⟩ := exists_admissible_loops_forall₂_dist_lt bE hb q e last hε
      rw [← hst qE hcl, ← hDE qC qE heq]
      exact D.isConsistent_iff_loops.mp hc _ qC

/-- Equivalent diagrams are consistent simultaneously. -/
theorem Equivalent.isConsistent_iff (hDE : D.Equivalent E) : D.IsConsistent ↔ E.IsConsistent :=
  ⟨hDE.isConsistent, hDE.symm.isConsistent⟩

end Equivalence

section Refinement

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {C C' : FinitePolyhedralComplex h} {H : Type*}

/-- `E` is a compatible refinement of `D` when its complex subdivides that of `D`, every wall
contained in a wall of `D` inherits that wall's label and a positive multiple of its normal, and
all remaining walls carry the identity label. -/
structure IsCompatibleRefinement [One H] (E : FiniteWallDiagram C' H)
    (D : FiniteWallDiagram C H) : Prop where
  isSubdivision : C'.IsSubdivision C
  exists_pos_normal_eq_smul : ∀ (Q : C'.walls) (P : C.walls), (Q : Set V) ⊆ P →
    ∃ c : ℝ, 0 < c ∧ E.normal Q = c • D.normal P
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
    (fun Q P hQP => by rw [ite_eq_left (hED.exists_pos_normal_eq_smul Q P hQP),
      hED.label_eq_of_subset Q P hQP]) hED.label_eq_one q hpq

theorem equivalent [Group H] {E : FiniteWallDiagram C' H} {D : FiniteWallDiagram C H}
    (hED : E.IsCompatibleRefinement D) : E.Equivalent D :=
  fun {_ _ _ _} p q hpq => hED.pathProduct_eq p q hpq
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

@[simp] theorem pathProduct_pathPreimage (D : FiniteWallDiagram C H)
    (e : Toric.IntegralAffineEquiv h h')
    {x' y' : WallComplement (fun Q : (C.image e).walls => (Q : Set V'))}
    (q : AdmissiblePLPath x' y') :
    D.pathProduct ((C.pathPreimage e).mapPath q) = (D.image e).pathProduct q := by
  rw [← D.pathProduct_image e ((C.pathPreimage e).mapPath q)]
  refine (D.image e).pathProduct_eq_of_vertices_eq _ _ ?_
  rw [C.vertices_pathImage, C.vertices_pathPreimage, List.map_map]; simp [Function.comp_def]
/-- Integral affine transport preserves equivalence. -/
theorem Equivalent.image {D : FiniteWallDiagram C H} {E : FiniteWallDiagram C' H}
    (hDE : D.Equivalent E) (e : Toric.IntegralAffineEquiv h h') :
    (D.image e).Equivalent (E.image e) := fun _ _ _ _ p q hpq => by
  rw [← D.pathProduct_pathPreimage e p, ← E.pathProduct_pathPreimage e q]
  exact hDE _ _ (by rw [C.vertices_pathPreimage, C'.vertices_pathPreimage, hpq])
/-- Integral affine transport preserves and reflects equivalence. -/
@[simp] theorem equivalent_image_iff (D : FiniteWallDiagram C H) (E : FiniteWallDiagram C' H)
    (e : Toric.IntegralAffineEquiv h h') : (D.image e).Equivalent (E.image e) ↔ D.Equivalent E :=
  ⟨fun hDE _ _ _ _ p q hpq => by
    rw [← D.pathProduct_image e p, ← E.pathProduct_image e q]
    exact hDE _ _ (by rw [C.vertices_pathImage, C'.vertices_pathImage, hpq]),
   fun hDE => hDE.image e⟩
/-- Integral affine transport preserves and reflects consistency. -/
@[simp] theorem isConsistent_image_iff (D : FiniteWallDiagram C H)
    (e : Toric.IntegralAffineEquiv h h') : (D.image e).IsConsistent ↔ D.IsConsistent := by
  rw [isConsistent_iff, isConsistent_iff]
  exact ⟨fun hc _ _ p q => by
      rw [← D.pathProduct_image e p, ← D.pathProduct_image e q]; exact hc _ _,
    fun hc _ _ p q => by
      rw [← D.pathProduct_pathPreimage e p, ← D.pathProduct_pathPreimage e q]; exact hc _ _⟩
/-- Transport by the identity acts as the identity up to equivalence. -/
theorem image_refl_equivalent (D : FiniteWallDiagram C H) :
    (D.image (Toric.IntegralAffineEquiv.refl h)).Equivalent D := fun _ _ _ _ p q hpq => by
  rw [← D.pathProduct_image (Toric.IntegralAffineEquiv.refl h) q]
  refine (D.image (Toric.IntegralAffineEquiv.refl h)).pathProduct_eq_of_vertices_eq p _ ?_
  rw [C.vertices_pathImage]; simpa using hpq
/-- Successive transports compose up to equivalence. -/
theorem image_trans_equivalent {N'' V'' : Type*} [AddCommGroup N''] [NormedAddCommGroup V'']
    [NormedSpace ℝ V''] {i'' : N'' →+ V''} {h'' : Toric.IsIntegralLattice i''}
    (D : FiniteWallDiagram C H) (e : Toric.IntegralAffineEquiv h h')
    (f : Toric.IntegralAffineEquiv h' h'') :
    ((D.image e).image f).Equivalent (D.image (e.trans f)) := fun _ _ _ _ p q hpq => by
  rw [← (D.image e).pathProduct_pathPreimage f p, ← D.pathProduct_pathPreimage e _,
    ← D.pathProduct_pathPreimage (e.trans f) q]
  refine D.pathProduct_eq_of_vertices_eq _ _ ?_
  rw [C.vertices_pathPreimage, (C.image e).vertices_pathPreimage, C.vertices_pathPreimage,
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
