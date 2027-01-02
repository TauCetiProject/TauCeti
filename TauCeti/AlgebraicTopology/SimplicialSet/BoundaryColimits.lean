/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# The boundary of a standard simplex as a colimit

The boundary `∂Δ[n + 1]` is the union of the `n + 2` faces of codimension one of `Δ[n + 1]`,
glued along their faces of codimension two. Consequently a map `∂Δ[n + 1] ⟶ X` is the same as a
family of `n + 2` maps `Δ[n] ⟶ X`, its faces, which agree on the common faces: the face of `j`
opposite to its vertex `k - 1` is the face of `k` opposite to its vertex `j`, for `j < k`.
This is the analogue for boundaries of Mathlib's description of horns in
`Mathlib.AlgebraicTopology.SimplicialSet.HornColimits`, and the proofs follow it.

## Main definitions and results

* `SSet.boundary.multicoequalizerDiagram`: `∂Δ[n]` is the multicoequalizer of its faces of
  codimension one along the faces of codimension two.
* `SSet.boundary.IsCompatible`: the compatibility condition on a family of faces.
* `SSet.boundary.IsCompatible.desc`: the map `∂Δ[n + 1] ⟶ X` glued from a compatible family of
  faces, characterised by `SSet.boundary.IsCompatible.ι_desc`.
* `SSet.boundary.IsCompatible.of_hom`: the faces of a map `∂Δ[n + 1] ⟶ X` are compatible.
* `SSet.boundary.isCompatible_edges`: three edges that form a triangle are the faces of a map
  `∂Δ[2] ⟶ X`.
* `SSet.boundary.descOne`: the map `∂Δ[1] ⟶ X` given by two vertices, characterised by
  `SSet.boundary.ι_descOne`, with values `x` and `y` at the two vertices
  (`SSet.boundary.descOne_app_yonedaEquiv_ι_one`, `SSet.boundary.descOne_app_yonedaEquiv_ι_zero`).
* `SSet.boundary.forall_descOne_app`: a property holds at every vertex of `∂Δ[1]` after `descOne`
  exactly when it holds at both points.
* `SSet.boundary.yonedaEquiv_symm_app_yonedaEquiv_ι`: the values of a map `∂Δ[1] ⟶ X` at the two
  vertices are its restrictions to the two faces.
* `SSet.boundary.isPushout_ι_one_ι_zero`: `∂Δ[1]` is the disjoint union of its two faces.
* `SSet.boundary.eq_ι_comp_iff`: a map `∂Δ[n + 1] ⟶ X` is the restriction of a simplex `σ`
  exactly when its faces are the faces of `σ`.
* `SSet.boundary.hom_ext_whiskerRight`: a map `∂Δ[n + 1] ⊗ Z ⟶ X` is determined by its
  restrictions to the products of the faces with `Z`.
* `SSet.boundary.vertex`, `SSet.boundary.vertex_val` and `SSet.boundary.map_const_yonedaEquiv_ι`:
  the vertices of `∂Δ[n + 1]`, their values in `Δ[n + 1]`, and the vertices of its faces.
-/

public section

universe u v

namespace SSet

open CategoryTheory Limits Simplicial MonoidalCategory

namespace boundary

variable {n : ℕ}

/-- The multicoequalizer diagram which expresses `∂Δ[n]` as the gluing of all faces of
codimension one of the standard simplex along the faces of codimension two. -/
lemma multicoequalizerDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (ι := Fin (n + 1)) (fun j ↦ stdSimplex.face {j}ᶜ)
      (fun j k ↦ stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

/-- The boundary is a multicoequalizer of the faces of codimension one of the standard simplex
along the faces of codimension two. -/
noncomputable def isColimit (n : ℕ) :
    IsColimit ((multicoequalizerDiagram.{u} n).multicofork.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  (multicoequalizerDiagram n).isColimit'

variable {X : SSet.{u}}

/-- A family of maps `Δ[n] ⟶ X` indexed by `Fin (n + 2)` is compatible when it consists of the
faces of a map `∂Δ[n + 1] ⟶ X`: for `j < k`, the face of `f j` opposite to the vertex `k - 1`
agrees with the face of `f k` opposite to the vertex `j`. There is no condition for `n = 0`. -/
protected def IsCompatible (f : Fin (n + 2) → (Δ[n] ⟶ X)) : Prop :=
  match n with
  | 0 => True
  | n + 1 => ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k

@[simp]
lemma isCompatible_zero_iff_true (f : Fin 2 → (Δ[0] ⟶ X)) :
    boundary.IsCompatible f ↔ True := Iff.rfl

@[simp]
lemma isCompatible_iff (f : Fin (n + 3) → (Δ[n + 1] ⟶ X)) :
    boundary.IsCompatible f ↔ ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k := Iff.rfl

namespace IsCompatible

/-- The faces of a map out of the boundary are compatible. -/
lemma of_hom (g : (∂Δ[n + 1] : SSet) ⟶ X) :
    boundary.IsCompatible (fun j ↦ ι j ≫ g) := by
  obtain _ | n := n
  · simp
  · rw [isCompatible_iff]
    intro j k hjk
    simp only [← Category.assoc]
    congr 1
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, ι_ι, ι_ι,
      Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.δ_comp_δ (by grind)]

variable {f : Fin (n + 2) → (Δ[n] ⟶ X)}

lemma δ_pred_comp {f : Fin (n + 3) → (Δ[n + 1] ⟶ X)} (hf : boundary.IsCompatible f)
    (j k : Fin (n + 3)) (hjk : j < k := by grind) :
    stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
      stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k :=
  hf j k hjk

/-- Auxiliary definition for `SSet.boundary.IsCompatible.desc`. -/
private noncomputable def multicofork (hf : boundary.IsCompatible f) :
    Multicofork ((multicoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  Multicofork.ofπ _ X (fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (by
    rintro ⟨⟨a, b⟩, hab : a < b⟩
    -- The legs of the multispan diagram are inclusions of faces; `change` exposes them, since the
    -- diagram is indexed by the subtype of pairs `a < b`, which `rw` cannot see through.
    change Subcomplex.homOfLE (show stdSimplex.face {a, b}ᶜ ≤ stdSimplex.face {a}ᶜ by
          simp [stdSimplex.face_le_face_iff]) ≫ (stdSimplex.faceSingletonComplIso a).inv ≫ f a =
      Subcomplex.homOfLE (show stdSimplex.face {a, b}ᶜ ≤ stdSimplex.face {b}ᶜ by
          simp [stdSimplex.face_le_face_iff]) ≫ (stdSimplex.faceSingletonComplIso b).inv ≫ f b
    obtain _ | n := n
    · -- For `n = 0`, the two faces of `∂Δ[1]` meet in the empty face.
      ext ⟨⟨m⟩⟩ ⟨x, hx⟩
      have := (stdSimplex.mem_face_iff _ _).1 hx 0
      revert this hab
      generalize x 0 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    · rw [stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _
          hab, stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc
          _ _ hab, hf.δ_pred_comp a b hab])

lemma exists_desc (hf : boundary.IsCompatible f) :
    ∃ (φ : (∂Δ[n + 1] : SSet) ⟶ X), ∀ (j : Fin (n + 2)), ι j ≫ φ = f j := by
  let φ : (∂Δ[n + 1] : SSet) ⟶ X := (isColimit.{u} (n + 1)).desc hf.multicofork
  have h (j : Fin (n + 2)) :
      boundary.faceι j ≫ φ = (stdSimplex.faceSingletonComplIso j).inv ≫ f j :=
    (isColimit.{u} (n + 1)).fac hf.multicofork (.right j)
  refine ⟨φ, fun j ↦ ?_⟩
  have hj := h j
  rw [← faceSingletonComplIso_inv_ι, Category.assoc] at hj
  have := (stdSimplex.faceSingletonComplIso j).hom ≫= hj
  rwa [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at this

/-- The map `∂Δ[n + 1] ⟶ X` glued from a compatible family of faces `Δ[n] ⟶ X`. -/
noncomputable def desc (hf : boundary.IsCompatible f) : (∂Δ[n + 1] : SSet) ⟶ X :=
  hf.exists_desc.choose

@[reassoc (attr := simp)]
lemma ι_desc (hf : boundary.IsCompatible f) (j : Fin (n + 2)) :
    ι j ≫ hf.desc = f j :=
  hf.exists_desc.choose_spec j

end IsCompatible

/-- The edges of a triangle, not necessarily filled, form a compatible family of faces: the edge
opposite to the vertex `i` is the face `i`. -/
lemma isCompatible_edges {x₀ x₁ x₂ : X _⦋0⦌} (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂)
    (e₀₂ : Edge x₀ x₂) : boundary.IsCompatible
      (fun j ↦ yonedaEquiv.symm ((![e₁₂.edge, e₀₂.edge, e₀₁.edge] : Fin 3 → X _⦋1⦌) j)) := by
  rw [boundary.isCompatible_iff]
  intro j k hjk
  apply yonedaEquiv.injective
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  fin_cases j <;> fin_cases k <;> simp at hjk
  · exact e₁₂.tgt_eq.trans e₀₂.tgt_eq.symm
  · exact e₁₂.src_eq.trans e₀₁.tgt_eq.symm
  · exact e₀₂.src_eq.trans e₀₁.src_eq.symm

/-- The map `∂Δ[1] ⟶ X` sending the vertex `0` to `x` and the vertex `1` to `y`, glued from its
two faces: the face of `∂Δ[1]` opposite to the vertex `i` is its other vertex. -/
noncomputable def descOne (x y : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X :=
  IsCompatible.desc (f := ![const y, const x]) ((isCompatible_zero_iff_true _).2 trivial)

/-- The face of `descOne x y` opposite to the vertex `i` is constant at the other vertex: at `y`
for `i = 0` and at `x` for `i = 1`. -/
@[reassoc (attr := simp)]
lemma ι_descOne (x y : X _⦋0⦌) (i : Fin 2) :
    ι i ≫ descOne x y = ![const y, const x] i :=
  IsCompatible.ι_desc _ _

/-- The face of `∂Δ[1]` opposite to `1` is sent to the first vertex by `SSet.boundary.descOne`. -/
lemma ι_one_comp_descOne (x y : X _⦋0⦌) :
    ι 1 ≫ descOne x y = yonedaEquiv.symm x := by
  rw [ι_descOne, yonedaEquiv_symm_zero]
  -- Evaluate the two-entry vector of constant maps at the selected face.
  rfl

/-- The face of `∂Δ[1]` opposite to `0` is sent to the second vertex by `SSet.boundary.descOne`.
-/
lemma ι_zero_comp_descOne (x y : X _⦋0⦌) :
    ι 0 ≫ descOne x y = yonedaEquiv.symm y := by
  rw [ι_descOne, yonedaEquiv_symm_zero]
  -- Evaluate the two-entry vector of constant maps at the selected face.
  rfl

/-- A map sends the pair of vertices `x`, `y` to the pair of their images. -/
@[reassoc]
lemma descOne_comp (x y : X _⦋0⦌) {Y : SSet.{u}} (f : X ⟶ Y) :
    descOne x y ≫ f = descOne (f.app _ x) (f.app _ y) :=
  boundary.hom_ext fun i ↦ by
    rw [ι_descOne_assoc, ι_descOne]
    fin_cases i <;> simp

/-- The point of `X` classified by the value of `p : ∂Δ[1] ⟶ X` at a vertex of `∂Δ[1]` is the
restriction of `p` to the corresponding face. -/
lemma yonedaEquiv_symm_app_yonedaEquiv_ι (p : (∂Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    yonedaEquiv.symm (p.app _ (yonedaEquiv (ι i))) = ι i ≫ p := by
  rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply]

-- Normalize the subfunctor simplex type in the implicit arguments, for `simp` matching.
/-- `SSet.boundary.descOne x y` sends the vertex `0` of `∂Δ[1]`, the face opposite to `1`,
to `x`. -/
@[simp]
lemma descOne_app_yonedaEquiv_ι_one (x y : X _⦋0⦌) :
    dsimp% only [Subfunctor.toFunctor_obj] (descOne x y).app _ (yonedaEquiv (ι 1)) = x :=
  (yonedaEquiv_comp _ _).symm.trans (by rw [ι_one_comp_descOne, Equiv.apply_symm_apply])

-- Normalize the subfunctor simplex type in the implicit arguments, for `simp` matching.
/-- `SSet.boundary.descOne x y` sends the vertex `1` of `∂Δ[1]`, the face opposite to `0`,
to `y`. -/
@[simp]
lemma descOne_app_yonedaEquiv_ι_zero (x y : X _⦋0⦌) :
    dsimp% only [Subfunctor.toFunctor_obj] (descOne x y).app _ (yonedaEquiv (ι 0)) = y :=
  (yonedaEquiv_comp _ _).symm.trans (by rw [ι_zero_comp_descOne, Equiv.apply_symm_apply])

/-- A property holds at the image of every vertex of `∂Δ[1]` under `SSet.boundary.descOne x y`
exactly when it holds at `x` and at `y`. -/
lemma forall_descOne_app {P : X _⦋0⦌ → Prop} {x y : X _⦋0⦌} :
    (∀ k : (∂Δ[1] : SSet.{u}) _⦋0⦌, P ((descOne x y).app _ k)) ↔ P x ∧ P y := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ k ↦ ?_⟩
  · have h1 := h (yonedaEquiv (ι 1))
    rwa [descOne_app_yonedaEquiv_ι_one] at h1
  · have h0 := h (yonedaEquiv (ι 0))
    rwa [descOne_app_yonedaEquiv_ι_zero] at h0
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, stdSimplex.obj₀Equiv.symm j = k.val :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  fin_cases j
  · have hk : k = yonedaEquiv (ι 1) :=
      Subtype.ext (hj.symm.trans (by ext i; fin_cases i; rfl))
    rwa [hk, descOne_app_yonedaEquiv_ι_one]
  · have hk : k = yonedaEquiv (ι 0) :=
      Subtype.ext (hj.symm.trans (by ext i; fin_cases i; rfl))
    rwa [hk, descOne_app_yonedaEquiv_ι_zero]

/-- The boundary `∂Δ[1]` is the disjoint union of its two faces: it is their pushout over the empty
simplicial set. -/
lemma isPushout_ι_one_ι_zero :
    IsPushout (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (ι (n := 0) 1) (ι 0) :=
  IsPushout.of_isColimit' ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    (PushoutCocone.IsColimit.mk _
      (fun s ↦ IsCompatible.desc (f := ![s.inr, s.inl]) ((isCompatible_zero_iff_true _).2 trivial))
      (fun _ ↦ IsCompatible.ι_desc _ 1) (fun _ ↦ IsCompatible.ι_desc _ 0)
      fun _ _ h₁ h₀ ↦ hom_ext fun j ↦ by
        rw [IsCompatible.ι_desc]
        fin_cases j
        · exact h₀
        · exact h₁)

/-- A map `σ₀ : ∂Δ[n + 1] ⟶ X` is the restriction of `σ : Δ[n + 1] ⟶ X` exactly when every face
of the simplex `σ` is the corresponding face of `σ₀`. -/
lemma eq_ι_comp_iff (σ₀ : (∂Δ[n + 1] : SSet) ⟶ X) (σ : Δ[n + 1] ⟶ X) :
    σ₀ = ∂Δ[n + 1].ι ≫ σ ↔ ∀ j, yonedaEquiv (ι j ≫ σ₀) = X.δ j (yonedaEquiv σ) := by
  refine ⟨?_, fun h ↦ hom_ext fun j ↦ yonedaEquiv.injective ?_⟩
  · rintro rfl j
    rw [ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  · rw [ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, h]

/-- Maps out of `∂Δ[n + 1] ⊗ Z` are determined by their restrictions to the products of the faces
of `∂Δ[n + 1]` with `Z`. -/
lemma hom_ext_whiskerRight {Z : SSet.{u}} {f g : (∂Δ[n + 1] : SSet) ⊗ Z ⟶ X}
    (h : ∀ i : Fin (n + 2), ι i ▷ Z ≫ f = ι i ▷ Z ≫ g) : f = g := by
  ext m ⟨⟨x, hx⟩, z⟩
  simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff, Opposite.op_unop] at hx
  obtain ⟨i, ⟨y, rfl⟩⟩ := hx
  congrm $(h i).app _ ((stdSimplex.objEquiv.symm y, z) : ((Δ[n] : SSet.{u}) ⊗ Z).obj m)

/-- The vertex `i` of the boundary `∂Δ[n + 1]`. -/
def vertex (n : ℕ) (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩

/-- The vertex `i` of `∂Δ[n + 1]` is the vertex `i` of `Δ[n + 1]`. -/
@[simp]
lemma vertex_val (n : ℕ) (i : Fin (n + 2)) :
    (vertex.{u} n i).val = stdSimplex.obj₀Equiv.symm i := by
  rw [vertex]

/-- The vertex `p` of the face `ι l` of the boundary `∂Δ[n + 1]` is its vertex `l.succAbove p`. -/
lemma map_const_yonedaEquiv_ι (l : Fin (n + 2)) (p : Fin (n + 1)) :
    (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ p).op (yonedaEquiv (ι l)) =
      vertex n (l.succAbove p) := by
  apply Subtype.ext
  ext i
  fin_cases i
  rfl

end boundary

/-- A functor preserving the boundary multicoequalizer sends every boundary point to
an image of one of its codimension-one faces. -/
lemma exists_map_stdSimplex_boundary_ι_eq (F : SSet.{u} ⥤ Type v) {n : ℕ}
    [PreservesColimit
      (((boundary.multicoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
        Subcomplex.toSSetFunctor).multispan) F]
    (x : F.obj (∂Δ[n + 1] : SSet.{u})) :
    ∃ (j : Fin (n + 2)) (z : F.obj (Δ[n] : SSet.{u})), F.map (boundary.ι j) z = x := by
  let c := (boundary.multicoequalizerDiagram.{u} (n + 1)).multicofork.toLinearOrder.map
    Subcomplex.toSSetFunctor
  have hc := Multicofork.isColimitMapOfPreserves c F (boundary.isColimit.{u} (n + 1))
  have h := (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨hc⟩
  have hs := (Functor.CoconeTypes.isMulticoequalizer_iff
    (d := (((boundary.multicoequalizerDiagram.{u} (n + 1)).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor).map F)) _).mp h
  obtain ⟨j, y, hy⟩ := hs.2 x
  dsimp only [MultispanShape.ofLinearOrder] at j
  -- Normalize the right-hand object of the mapped multispan to its concrete face.
  change F.obj (stdSimplex.face.{u} {j}ᶜ : SSet.{u}) at y
  refine ⟨j, F.map (stdSimplex.faceSingletonComplIso j).inv y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, boundary.faceSingletonComplIso_inv_ι]
  exact hy

end SSet
