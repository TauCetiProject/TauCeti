/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Simplicial
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Convex.Cone.Basis
import TauCeti.Geometry.Toric.Algebraic.Cone.Finiteness

/-!
# The faces of a regular cone are indexed by subsets of its rays

A regular cone is the cone hull of the images of its primitive ray generators, and those images
are part of a real basis of the ambient space. The faces of such a cone are therefore exactly the
cones spanned by subfamilies of the primitive ray generators, and the assignment is an order
isomorphism between Mathlib's face lattice of the cone and the powerset of its ray type.

Under this isomorphism a face corresponds to the set of its own rays, so a face of a regular cone
is determined by, and can be prescribed by, the rays of the ambient cone that it contains. This is
the combinatorial input of the orbit description of an affine toric chart: the rays of a regular
cone index the coordinates of the mixed chart, a face is cut out by demanding that the
coordinates of its rays vanish, and the face lattice must match the lattice of such coordinate
conditions.

The subset-of-rays existence theorem is also provided directly for simplicial cones.
Regularity is used only through simpliciality, and simpliciality cannot be dropped: the cone over
a square in `ℝ³`, spanned by `(1, 0, 1)`, `(0, 1, 1)`, `(-1, 0, 1)` and `(0, -1, 1)`, is salient
with four rays, but the cone spanned by two opposite rays is not a face, so its ten faces do not
exhaust the sixteen subsets of its rays.

Counting dimensions of faces also characterizes simplicial cones by their rays: a salient finitely
generated cone is simplicial exactly when it has as many rays as the dimension of its span, that
is, when its primitive ray generators are linearly independent. In the same way a toric cone
spanning the ambient space is regular exactly when its primitive ray generators form an integral
basis of the lattice.

Conversely, the cone spanned by the images of some vectors of an integral basis is regular: its
rays are indexed by those vectors, which are primitive, and the basis extends them.

## Main declarations

* `TauCeti.Toric.toricRayEquivOfLinearIndependent` and
  `TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent`: the rays of the cone hull of a
  linearly independent family are indexed by the family, each ray containing exactly one of its
  members.
* `TauCeti.Toric.ToricRay.isSimplicial_iff_card_eq_finrank_span` and
  `TauCeti.Toric.ToricRay.isSimplicial_iff_linearIndependent`: a salient finitely generated cone is
  simplicial exactly when it has as many rays as the dimension of its span, or equivalently when
  nonzero vectors chosen on its rays are linearly independent.
* `TauCeti.Toric.IsToricCone.isSimplicial_iff_linearIndependent` and
  `TauCeti.Toric.IsToricCone.isSimplicial_iff_card_eq_finrank`: a toric cone is simplicial exactly
  when its primitive ray generators are linearly independent; for a cone spanning the ambient
  space, exactly when it has as many rays as the rank of the lattice.
* `TauCeti.Toric.exists_face_rays_eq_of_isSimplicial`: any subset of the rays of a simplicial
  cone is exactly the set of rays contained in one of its faces.
* `TauCeti.Toric.IsRegularCone.faceOrderIso`: the face lattice of a regular cone is the lattice
  of subsets of its rays.
* `TauCeti.Toric.IsRegularCone.faceOrderIso_apply`: the subset attached to a face is the set of
  rays of that face; for a ray, `TauCeti.Toric.IsRegularCone.faceOrderIso_toricRay`, it is that
  ray alone.
* `TauCeti.Toric.IsRegularCone.faceOrderIso_symm_apply_toPointedCone`: the face attached to a
  subset of rays is the cone spanned by the corresponding primitive ray generators.
* `TauCeti.Toric.isRegularCone_hull_image_basis`: the cone spanned by the images of some vectors
  of an integral basis is regular.
* `TauCeti.Toric.IsExtendingBasis.surjective_of_span_eq_top`: an extending basis of a regular cone
  spanning the ambient space has only ray indices.
* `TauCeti.Toric.IsRegularCone.primitiveGeneratorBasis` and
  `TauCeti.Toric.IsToricCone.isRegularCone_iff_exists_basis`: the primitive ray generators of a
  regular cone spanning the ambient space form an integral basis indexed by the rays, and a toric
  cone spanning the ambient space is regular exactly when they do.
* `TauCeti.Toric.IsRegularCone.exists_basis_eq_hull_of_span_eq_top` and
  `TauCeti.Toric.IsRegularCone.exists_basis_eq_hull_pair_of_finrank_eq_two`: a regular cone
  spanning the ambient space is the cone spanned by the images of an integral basis; in rank two,
  of an integral basis pair.

The cone of a lattice basis is the positive orthant in its scalar extension.
* `IsIntegralLattice.hull_basis_eq_hull_range` identifies the two cones.
* `IsIntegralLattice.mem_hull_basis_iff` tests nonnegativity in all basis coordinates.
* `IsRegularCone.latticePoints_eq_closure`: the lattice points of a regular cone are the
  combinations of its primitive ray generators with natural coefficients.
* `IsIntegralLattice.finrank_span_hull_basis` computes the dimension for a finite basis.
* `IsIntegralLattice.isFaceOf_hull_basis_singleton` gives the coordinate rays as faces.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.2 and 2.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2 and Proposition 1.2.10.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

private theorem exists_faceOrderIsoSet_toricRay_eq_singleton
    {C : PointedCone ℝ V} {ι : Type*} (v : ι → V)
    (hv : LinearIndependent ℝ v) (hcone : C = PointedCone.hull ℝ (Set.range v))
    (ρ : ToricRay C) : ∃ a : ι, PointedCone.faceOrderIsoSet hv hcone ρ.val = {a} := by
  classical
  apply Set.ncard_eq_one.mp
  simpa only [← Nat.card_coe_set_eq] using
    (finrank_span_face_eq_card_faceOrderIsoSet v hv hcone ρ.val).symm.trans ρ.property

/-- The rays of the cone hull of a linearly independent family `v : ι → V` are indexed by
`ι`: each ray is spanned by exactly one member of the family. The member attached to a ray is
characterised by `TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent`. -/
noncomputable def toricRayEquivOfLinearIndependent
    {C : PointedCone ℝ V} {ι : Type*} (v : ι → V)
    (hv : LinearIndependent ℝ v) (hcone : C = PointedCone.hull ℝ (Set.range v)) :
    ToricRay C ≃ ι := by
  classical
  let e := PointedCone.faceOrderIsoSet hv hcone
  have hdim (G : C.Face) :
      Module.finrank ℝ (Submodule.span ℝ (G.toPointedCone : Set V)) =
        Nat.card {a : ι // a ∈ e G} :=
    finrank_span_face_eq_card_faceOrderIsoSet v hv hcone G
  let f : ToricRay C → ι := fun ρ ↦
    Classical.choose (exists_faceOrderIsoSet_toricRay_eq_singleton v hv hcone ρ)
  have hf (ρ : ToricRay C) : e ρ.val = {f ρ} :=
    Classical.choose_spec (exists_faceOrderIsoSet_toricRay_eq_singleton v hv hcone ρ)
  have hfinj : Function.Injective f := by
    intro ρ ν h
    apply Subtype.ext
    exact e.injective (by rw [hf ρ, hf ν, h])
  have hfsurj : Function.Surjective f := by
    intro a
    let G := e.symm {a}
    have hG : Module.finrank ℝ (Submodule.span ℝ (G.toPointedCone : Set V)) = 1 := by
      rw [hdim, e.apply_symm_apply]
      simp
    let ρ : ToricRay C := ⟨G, hG⟩
    refine ⟨ρ, ?_⟩
    have h : e G = {f ρ} := by simpa only [ρ, Subtype.coe_mk] using hf ρ
    rw [e.apply_symm_apply] at h
    exact Set.singleton_injective h.symm
  exact Equiv.ofBijective f ⟨hfinj, hfsurj⟩

private theorem faceOrderIsoSet_toricRay
    {C : PointedCone ℝ V} {ι : Type*} (v : ι → V)
    (hv : LinearIndependent ℝ v) (hcone : C = PointedCone.hull ℝ (Set.range v))
    (ρ : ToricRay C) : PointedCone.faceOrderIsoSet hv hcone ρ.val =
      {toricRayEquivOfLinearIndependent v hv hcone ρ} := by
  classical
  unfold toricRayEquivOfLinearIndependent
  exact Classical.choose_spec (exists_faceOrderIsoSet_toricRay_eq_singleton v hv hcone ρ)

/-- A member of a linearly independent family lies on a ray of the cone it generates
exactly when it is the member indexing that ray. -/
@[simp]
theorem apply_mem_iff_toricRayEquivOfLinearIndependent
    {C : PointedCone ℝ V} {ι : Type*} (v : ι → V)
    (hv : LinearIndependent ℝ v) (hcone : C = PointedCone.hull ℝ (Set.range v))
    (ρ : ToricRay C) (a : ι) :
    v a ∈ ρ ↔ a = toricRayEquivOfLinearIndependent v hv hcone ρ := by
  have h := congrArg (a ∈ ·) (faceOrderIsoSet_toricRay v hv hcone ρ)
  simp only [PointedCone.faceOrderIsoSet_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    eq_iff_iff] at h
  exact h

/-- The real dimension of a face of a simplicial cone is its number of rays. -/
theorem finrank_span_face_eq_card_rays_of_isSimplicial (hσ : σ.IsSimplicial) (F : σ.Face) :
    Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) =
      Nat.card (ToricRay F.toPointedCone) := by
  obtain ⟨s, hs, hli, hsσ⟩ := hσ
  have hF : F.toPointedCone.IsSimplicial := by
    refine ⟨s ∩ (F : Set V), hs.inter_of_left _, hli.mono Set.inter_subset_left, ?_⟩
    exact (F.isFaceOf.eq_hull_inter_of_eq_hull hsσ.symm).symm
  obtain ⟨t, ht, hlt, htF⟩ := hF
  let v : t → V := Subtype.val
  have hv : LinearIndependent ℝ v := linearIndependent_subtype_iff.mpr hlt
  have hcone : F.toPointedCone = PointedCone.hull ℝ (Set.range v) := by
    have hrange : Set.range v = t := by ext x; simp [v]
    rw [hrange]
    exact htF.symm
  let e : F.toPointedCone.Face ≃o Set t := PointedCone.faceOrderIsoSet hv hcone
  classical
  let _ : Fintype t := ht.fintype
  have hdim (G : F.toPointedCone.Face) :
      Module.finrank ℝ (Submodule.span ℝ (G.toPointedCone : Set V)) =
        Nat.card {a : t // a ∈ e G} :=
    finrank_span_face_eq_card_faceOrderIsoSet v hv hcone G
  rw [hdim ⟨F.toPointedCone, PointedCone.IsFaceOf.refl _⟩]
  have he : e ⟨F.toPointedCone, PointedCone.IsFaceOf.refl _⟩ = Set.univ := by
    ext a
    simp only [e, PointedCone.faceOrderIsoSet_apply, Set.mem_univ, iff_true]
    rw [hcone]
    exact PointedCone.subset_hull ⟨a, rfl⟩
  rw [he]
  simpa using (Nat.card_congr (toricRayEquivOfLinearIndependent v hv hcone)).symm

/-- Nonzero vectors chosen on the rays of a salient finitely generated cone are linearly
independent exactly when the cone has as many rays as the dimension of its linear span. -/
private theorem ToricRay.linearIndependent_iff_card_eq_finrank_span (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) {v : ToricRay σ → V} (hv : ∀ ρ, v ρ ∈ ρ)
    (hv0 : ∀ ρ, v ρ ≠ 0) :
    LinearIndependent ℝ v ↔
      Nat.card (ToricRay σ) = Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) := by
  have := ToricRay.finite_of_fg hσ
  let _ := Fintype.ofFinite (ToricRay σ)
  rw [_root_.linearIndependent_iff_card_eq_finrank_span, Fintype.card_eq_nat_card, Set.finrank,
    ToricRay.span_range_eq hσ hsal hv hv0]

/-- A salient finitely generated cone is simplicial exactly when it has as many rays as the
dimension of its linear span. -/
theorem ToricRay.isSimplicial_iff_card_eq_finrank_span (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) :
    σ.IsSimplicial ↔ Nat.card (ToricRay σ) = Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) := by
  refine ⟨fun hs ↦ (finrank_span_face_eq_card_rays_of_isSimplicial hs ⟨σ, .refl σ⟩).symm,
    fun hcard ↦ ?_⟩
  have := ToricRay.finite_of_fg hσ
  choose v hv hv0 using fun ρ : ToricRay σ ↦ ρ.exists_mem_ne_zero
  have hli := (ToricRay.linearIndependent_iff_card_eq_finrank_span hσ hsal hv hv0).2 hcard
  exact ⟨_, Set.finite_range v, (linearIndepOn_id_range_iff hli.injective).2 hli,
    ToricRay.hull_range_eq hσ hsal hv hv0⟩

/-- A salient finitely generated cone is simplicial exactly when a family choosing a nonzero
vector on each of its rays is linearly independent. -/
theorem ToricRay.isSimplicial_iff_linearIndependent (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) {v : ToricRay σ → V} (hv : ∀ ρ, v ρ ∈ ρ)
    (hv0 : ∀ ρ, v ρ ≠ 0) : σ.IsSimplicial ↔ LinearIndependent ℝ v := by
  rw [ToricRay.isSimplicial_iff_card_eq_finrank_span hσ hsal,
    ToricRay.linearIndependent_iff_card_eq_finrank_span hσ hsal hv hv0]

/-- A toric cone is simplicial exactly when the images of its primitive ray generators are
linearly independent. -/
theorem IsToricCone.isSimplicial_iff_linearIndependent (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) :
    σ.IsSimplicial ↔ LinearIndependent ℝ fun ρ : ToricRay σ ↦ i (primitiveGenerator hi hσ ρ) :=
  ToricRay.isSimplicial_iff_linearIndependent hσ.fg hσ.salient (primitiveGenerator_mem hi hσ)
    fun ρ ↦ by simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hσ ρ)

/-- A toric cone spanning the ambient space is simplicial exactly when it has as many rays as the
rank of the lattice. -/
theorem IsToricCone.isSimplicial_iff_card_eq_finrank (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    σ.IsSimplicial ↔ Nat.card (ToricRay σ) = Module.finrank ℤ N := by
  rw [ToricRay.isSimplicial_iff_card_eq_finrank_span hσ.fg hσ.salient, hspan, finrank_top,
    hi.finrank_eq]

/-- Any subset of the rays of a simplicial cone is exactly the set of rays contained in a face.
The empty subset gives the zero face. -/
theorem exists_face_rays_eq_of_isSimplicial (hσ : σ.IsSimplicial) (A : Set (ToricRay σ)) :
    ∃ F : σ.Face, ∀ ρ : ToricRay σ, ρ.toPointedCone ≤ F.toPointedCone ↔ ρ ∈ A := by
  classical
  obtain ⟨s, hs, hli, hsσ⟩ := hσ
  let _ : Fintype s := hs.fintype
  let v : s → V := Subtype.val
  have hv : LinearIndependent ℝ v := linearIndependent_subtype_iff.mpr hli
  have hcone : σ = PointedCone.hull ℝ (Set.range v) := by
    have hrange : Set.range v = s := by ext x; simp [v]
    rw [hrange]
    exact hsσ.symm
  let e := PointedCone.faceOrderIsoSet hv hcone
  let equiv := toricRayEquivOfLinearIndependent v hv hcone
  refine ⟨e.symm (equiv '' A), fun ρ ↦ ?_⟩
  -- The face order is the order of its underlying pointed cones.
  change ρ.val ≤ e.symm (equiv '' A) ↔ ρ ∈ A
  rw [← e.le_iff_le, e.apply_symm_apply, faceOrderIsoSet_toricRay v hv hcone,
    Set.singleton_subset_iff]
  constructor
  · rintro ⟨ν, hν, h⟩
    exact equiv.injective h ▸ hν
  · intro hρ
    exact ⟨ρ, hρ, rfl⟩

namespace IsRegularCone

variable (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)

/-- The face lattice of a regular cone is the lattice of subsets of its rays: a face is recorded
by the set of rays it contains, and a set of rays spans the corresponding face. -/
noncomputable def faceOrderIso : σ.Face ≃o Set (ToricRay σ) :=
  PointedCone.faceOrderIsoSet (hσ.linearIndependent_primitiveGenerator hi) <| by
    have h : (Set.range fun ρ : ToricRay σ ↦ i (primitiveGenerator hi hσ.toIsToricCone ρ)) =
        i '' Set.range (primitiveGenerator hi hσ.toIsToricCone) := Set.range_comp _ _
    rw [h]
    exact (hσ.toIsToricCone.hull_primitiveGenerator hi).symm

/-- A ray of a regular cone lies in the subset attached to a face exactly when the image of its
primitive generator lies in that face. This is not a `simp` lemma: `faceOrderIso_apply` rewrites
the left-hand side, whose `simp` normal form is containment of the ray in the face. -/
theorem mem_faceOrderIso_iff (F : σ.Face) (ρ : ToricRay σ) :
    ρ ∈ faceOrderIso hi hσ F ↔ i (primitiveGenerator hi hσ.toIsToricCone ρ) ∈ F := by
  rw [faceOrderIso, PointedCone.faceOrderIsoSet_apply]
  exact Iff.rfl

/-- The face of a regular cone attached to a subset of its rays is the cone spanned by the images
of the primitive generators of those rays. -/
@[simp]
theorem faceOrderIso_symm_apply_toPointedCone (A : Set (ToricRay σ)) :
    ((faceOrderIso hi hσ).symm A).toPointedCone =
      PointedCone.hull ℝ (i '' (primitiveGenerator hi hσ.toIsToricCone '' A)) := by
  rw [faceOrderIso, PointedCone.faceOrderIsoSet_symm_apply_toPointedCone, Set.image_image]

/-- The subset of rays attached to a face of a regular cone is the set of rays of that face. -/
@[simp]
theorem faceOrderIso_apply (F : σ.Face) :
    faceOrderIso hi hσ F = Set.range (ToricRay.faceEmbedding F.isFaceOf) := by
  rw [ToricRay.range_faceEmbedding]
  ext ρ
  rw [mem_faceOrderIso_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h (primitiveGenerator_mem hi hσ.toIsToricCone ρ)⟩
  exact ρ.toPointedCone_le_of_mem (hσ.salient.anti ρ.val.isFaceOf.le)
    (primitiveGenerator_mem hi hσ.toIsToricCone ρ)
    (by simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hσ.toIsToricCone ρ)) h

/-- A ray of a regular cone, viewed as a face, contains no other ray. This is not a `simp` lemma:
`faceOrderIso_apply` rewrites its left-hand side. -/
theorem faceOrderIso_toricRay (ρ : ToricRay σ) : faceOrderIso hi hσ ρ.val = {ρ} := by
  ext ν
  rw [faceOrderIso_apply, ToricRay.range_faceEmbedding, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ToricRay.toPointedCone_le_toPointedCone_iff hσ.salient

/-- The real dimension of a face of a regular cone is the number of rays it contains. -/
theorem finrank_span_face_eq_card_rays (F : σ.Face) :
    Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) =
      Nat.card {ρ : ToricRay σ // ρ ∈ hσ.faceOrderIso hi F} := by
  rw [finrank_span_face_eq_card_rays_of_isSimplicial (hσ.isSimplicial hi) F,
    hσ.faceOrderIso_apply hi F]
  let e : ToricRay F.toPointedCone ≃
      {ρ : ToricRay σ // ρ ∈ Set.range (ToricRay.faceEmbedding F.isFaceOf)} :=
    Equiv.ofBijective
      (fun ρ ↦ ⟨ToricRay.faceEmbedding F.isFaceOf ρ, Set.mem_range_self ρ⟩) <| by
        constructor
        · intro ρ ν h
          exact (ToricRay.faceEmbedding F.isFaceOf).injective (congrArg Subtype.val h)
        · rintro ⟨ρ, ν, rfl⟩
          exact ⟨ν, rfl⟩
  exact Nat.card_congr e

end IsRegularCone

/-! ### Cones spanned by part of an integral basis -/

/-- The cone spanned by the images of some vectors of an integral basis is regular, the basis
extending its primitive ray generators. The cones of the standard fans, such as the coordinate
cones of affine space and the cones of projective space, are of this form. -/
theorem isRegularCone_hull_image_basis (hi : IsIntegralLattice i) {κ : Type*}
    (b : Module.Basis κ ℤ N) (A : Set κ) :
    IsRegularCone i (PointedCone.hull ℝ (i '' (b '' A))) := by
  classical
  have _ := hi.finite
  have _ : Finite κ := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite κ
  let w : A → V := fun a ↦ i (b a)
  have hw : LinearIndependent ℝ w :=
    (hi.linearIndependent_basis b).comp ((↑) : A → κ) Subtype.val_injective
  have hrange : i '' (b '' A) = Set.range w := by
    rw [Set.image_image, Set.image_eq_range]
  have hcone : PointedCone.hull ℝ (i '' (b '' A)) = PointedCone.hull ℝ (Set.range w) := by
    rw [hrange]
  have hfin : (b '' A).Finite := A.toFinite.image b
  let e := toricRayEquivOfLinearIndependent w hw hcone
  refine ⟨⟨isLatticeRational_iff.2 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩,
      hcone ▸ PointedCone.salient_hull_range hw⟩, Fintype.card κ,
    b.reindex (Fintype.equivFin κ),
    (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))).trans
      (Fintype.equivFin κ).toEmbedding,
    ⟨fun ρ ↦ ?_⟩⟩
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Module.Basis.reindex_apply,
    Equiv.symm_apply_apply]
  exact isPrimitiveGenerator_iff.2
    ⟨(apply_mem_iff_toricRayEquivOfLinearIndependent w hw hcone ρ (e ρ)).2 rfl, b.isPrimitive _⟩

/-- An extending basis of a cone spanning the ambient space has every index a ray index: the
primitive ray generators of a regular cone spanning the ambient space form an integral basis. -/
theorem IsExtendingBasis.surjective_of_span_eq_top (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) {n : ℕ} {b : Module.Basis (Fin n) ℤ N} {r : ToricRay σ ↪ Fin n}
    (hb : IsExtendingBasis i b r) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Function.Surjective r := by
  intro j
  by_contra hj
  have hσle : (σ : Set V) ⊆ Submodule.span ℝ ((fun l ↦ i (b l)) '' Set.range r) := by
    intro x hx
    rw [← hσ.hull_primitiveGenerator hi] at hx
    refine Submodule.span_mono ?_ (PointedCone.hull_le_span ℝ _ hx)
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    exact ⟨r ρ, ⟨ρ, rfl⟩, by rw [← (hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi hσ]⟩
  refine (hi.linearIndependent_basis b).notMem_span_image (s := Set.range r) (x := j)
    (by simpa using hj) ?_
  have hle := Submodule.span_le.2 hσle
  rw [hspan] at hle
  exact hle Submodule.mem_top


/-- The primitive ray generators of a regular cone spanning the ambient space span the lattice. -/
theorem IsRegularCone.span_primitiveGenerator_eq_top (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Submodule.span ℤ (Set.range (primitiveGenerator hi hσ.toIsToricCone)) = ⊤ := by
  obtain ⟨n, b, r, hb⟩ := hσ.exists_basis
  have hgen : primitiveGenerator hi hσ.toIsToricCone = b ∘ r :=
    funext fun ρ ↦ ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi
      hσ.toIsToricCone).symm
  rw [hgen, (hb.surjective_of_span_eq_top hi hσ.toIsToricCone hspan).range_comp, b.span_eq]

/-- The primitive ray generators of a regular cone spanning the ambient space, as an integral
basis of the lattice indexed by the rays. -/
noncomputable def IsRegularCone.primitiveGeneratorBasis (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Module.Basis (ToricRay σ) ℤ N :=
  .mk ((linearIndependent_comp_iff_of_liftBaseChange_injective
      hi.isBaseChange.liftBaseChange_injective).1 (hσ.linearIndependent_primitiveGenerator hi))
    (hσ.span_primitiveGenerator_eq_top hi hspan).ge

/-- The basis vector of `TauCeti.Toric.IsRegularCone.primitiveGeneratorBasis` indexed by a ray
is the primitive generator of that ray. -/
@[simp]
theorem IsRegularCone.coe_primitiveGeneratorBasis (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    ⇑(hσ.primitiveGeneratorBasis hi hspan) = primitiveGenerator hi hσ.toIsToricCone :=
  Module.Basis.coe_mk _ _

/-- A toric cone spanning the ambient space is regular exactly when its primitive ray generators
form an integral basis of the lattice. -/
theorem IsToricCone.isRegularCone_iff_exists_basis (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    IsRegularCone i σ ↔ ∃ b : Module.Basis (ToricRay σ) ℤ N, ⇑b = primitiveGenerator hi hσ := by
  refine ⟨fun h ↦ ⟨h.primitiveGeneratorBasis hi hspan, h.coe_primitiveGeneratorBasis hi hspan⟩,
    fun ⟨b, hb⟩ ↦ ?_⟩
  have h := isRegularCone_hull_image_basis hi b Set.univ
  rwa [Set.image_univ, hb, hσ.hull_primitiveGenerator hi] at h

/-- A regular cone spanning the ambient space is the cone spanned by the images of an integral
basis: its primitive ray generators form such a basis. -/
theorem IsRegularCone.exists_basis_eq_hull_of_span_eq_top (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N,
      σ = PointedCone.hull ℝ (Set.range fun j ↦ i (b j)) := by
  have := ToricRay.finite_of_fg hσ.fg
  let B := hσ.primitiveGeneratorBasis hi hspan
  let e := Finite.equivFinOfCardEq (Module.finrank_eq_nat_card_basis B).symm
  refine ⟨B.reindex e, ?_⟩
  rw [Set.range_comp' i, Module.Basis.range_reindex, coe_primitiveGeneratorBasis,
    hσ.toIsToricCone.hull_primitiveGenerator hi]

/-- In rank two, a two-dimensional regular cone is the cone spanned by the images of an integral
basis pair. -/
theorem IsRegularCone.exists_basis_eq_hull_pair_of_finrank_eq_two (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) (hσ : IsRegularCone i σ)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2) :
    ∃ b : Module.Basis (Fin 2) ℤ N, σ = PointedCone.hull ℝ {i (b 0), i (b 1)} := by
  have _ := hi.finiteDimensional
  obtain ⟨b, hb⟩ := hσ.exists_basis_eq_hull_of_span_eq_top hi
    (Submodule.eq_top_of_finrank_eq (by rw [hdim, ← hi.finrank_eq, hrank]))
  refine ⟨b.reindex (finCongr hrank), ?_⟩
  rw [hb, ← Fin.range_fin_two (fun j ↦ i (b.reindex (finCongr hrank) j))]
  congr 1
  simp only [Module.Basis.reindex_apply]
  exact ((finCongr hrank).symm.surjective.range_comp fun j ↦ i (b j)).symm

variable {ι : Type*}

/-- The cone of an integral basis equals the cone of its scalar extension. -/
theorem IsIntegralLattice.hull_basis_eq_hull_range (hi : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) :
    PointedCone.hull ℝ (Set.range fun j ↦ i (b j)) =
      PointedCone.hull ℝ (Set.range (hi.isBaseChange.basis b)) := by
  congr 2
  funext j
  simp only [IsBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap]

/-- The cone of a finite lattice basis spans a space of dimension equal to the basis size. -/
theorem IsIntegralLattice.finrank_span_hull_basis [Fintype ι] (hi : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) :
    Module.finrank ℝ (Submodule.span ℝ
      (PointedCone.hull ℝ (Set.range fun j ↦ i (b j)) : Set V)) = Fintype.card ι := by
  rw [hi.hull_basis_eq_hull_range b]
  let B := hi.isBaseChange.basis b
  have ht : Submodule.span ℝ (PointedCone.hull ℝ (Set.range B) : Set V) = ⊤ := by
    rw [eq_top_iff, ← B.span_eq]
    exact Submodule.span_mono PointedCone.subset_hull
  rw [ht, finrank_top]
  exact Module.finrank_eq_card_basis B

/-- A lattice point belongs to the basis cone exactly when every coordinate is nonnegative. -/
theorem IsIntegralLattice.mem_hull_basis_iff (hi : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) (w : N) :
    i w ∈ PointedCone.hull ℝ (Set.range fun j ↦ i (b j)) ↔ ∀ j, 0 ≤ b.repr w j := by
  have hr (j : ι) : (hi.isBaseChange.basis b).repr (i w) j = (b.repr w j : ℝ) := by
    simpa using hi.isBaseChange.basis_repr_comp_apply b w j
  rw [hi.hull_basis_eq_hull_range, Module.Basis.mem_pointedCone_hull_range_iff]
  simp only [hr, Int.cast_nonneg_iff]

/-- The lattice points of a regular cone are the combinations of its primitive ray generators with
natural coefficients. -/
theorem IsRegularCone.latticePoints_eq_closure (hi : IsIntegralLattice i)
    (hσ : IsRegularCone i σ) : σ.latticePoints i =
      AddSubmonoid.closure (Set.range (primitiveGenerator hi hσ.toIsToricCone)) := by
  refine le_antisymm (fun p hp ↦ ?_) (AddSubmonoid.closure_le.2 ?_)
  · obtain ⟨m, b, r, hb⟩ := hσ.exists_basis
    have hprim (ρ : ToricRay σ) : primitiveGenerator hi hσ.toIsToricCone ρ = b (r ρ) :=
      ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi _).symm
    rw [PointedCone.mem_latticePoints, ← hσ.hull_primitiveGenerator hi] at hp
    -- The coordinates of `p` are nonnegative, and those off the rays of `σ` vanish.
    have hsub : i '' Set.range (primitiveGenerator hi hσ.toIsToricCone) ⊆
        Set.range fun j ↦ i (b j) := by
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      exact ⟨r ρ, by rw [hprim]⟩
    have h₀ := (hi.mem_hull_basis_iff b p).1 (Submodule.span_mono hsub hp)
    have h₁ (j) (hj : j ∉ Set.range r) : b.repr p j = 0 := by
      refine (h₀ j).antisymm' (neg_nonneg.1 ?_)
      refine hi.apply_nonneg_of_mem_hull_image (u := (-b.coord j).toAddMonoidHom) ?_ hp
      rintro _ ⟨ρ, rfl⟩
      simp [hprim, Finsupp.single_eq_of_ne fun h : j = r ρ ↦ hj ⟨ρ, h.symm⟩]
    rw [← b.sum_repr p]
    refine sum_mem fun j _ ↦ ?_
    by_cases hj : j ∈ Set.range r
    · obtain ⟨ρ, rfl⟩ := hj
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (h₀ (r ρ))
      rw [hk, natCast_zsmul, ← hprim]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self ρ)) k
    · rw [h₁ j hj, zero_smul]
      exact zero_mem _
  · rintro _ ⟨ρ, rfl⟩
    exact PointedCone.mem_latticePoints.2 <|
      ρ.val.isFaceOf.le (isPrimitiveGenerator_primitiveGenerator hi hσ.toIsToricCone ρ).mem

/-- Each basis vector spans a face of the cone of the basis. -/
theorem IsIntegralLattice.isFaceOf_hull_basis_singleton (hi : IsIntegralLattice i)
    (b : Module.Basis ι ℤ N) (j : ι) :
    (PointedCone.hull ℝ {i (b j)}).IsFaceOf
      (PointedCone.hull ℝ (Set.range fun l ↦ i (b l))) := by
  simpa only [Set.image_singleton] using
    PointedCone.isFaceOf_hull_image (hi.linearIndependent_basis b) rfl {j}

end TauCeti.Toric
