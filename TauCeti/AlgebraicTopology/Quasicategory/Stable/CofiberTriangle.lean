/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.NaturalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# The cofibre triangle of an edge of a stable quasicategory

Let `C` be a stable quasicategory and `f : x ⟶ y` an edge of `C`. A cofibre square `σ` of `f`,
formed with the zero vertex which defines the shift of the homotopy category of `C`, gives a
triangle `x ⟶ y ⟶ cofib f ⟶ x⟦1⟧` in the homotopy category. The connecting map is the class of the
edge from `cofib f` to the cofibre of `y ⟶ cofib f`, followed by the identification of that cofibre
with the suspension of `x`. This identification is given by the outer square of a rectangle on two
successive cofibre squares.

The construction is functorial for natural transformations of cofibre squares. Since natural
transformations of edges extend to cofibre squares, and commutative squares in the homotopy category
are given by natural transformations of edges, a commutative square between the classes of two
edges extends to a morphism between their triangles.

## Main definitions

* `SSet.IsCofiberSquare.toSuspension`: the map from the cofibre of `f : x ⟶ y` to the suspension of
  `x`, for any zero vertex.
* `SSet.IsCofiberSquare.connectingHom`: the connecting map of a cofibre square.
* `SSet.IsCofiberSquare.triangle`: the triangle of a cofibre square.
* `SSet.IsCofiberSquare.triangleMap`: the morphism of triangles given by a natural transformation of
  cofibre squares.
* `SSet.Edge.cofiberTriangle`: the cofibre triangle of an edge.

## Main results

* `SSet.IsCofiberSquare.connectingHom_eq`: the connecting map is computed by any second cofibre
  square and any rectangle.
* `SSet.IsCofiberSquare.connectingHom_comp_shift_map`: the connecting map is natural.
* `SSet.IsCofiberSquare.exists_triangle_hom` and `SSet.Edge.exists_cofiberTriangle_hom`: commutative
  squares extend to morphisms of triangles.
* `SSet.IsCofiberSquare.exists_triangle_iso`: two cofibre squares of an edge have isomorphic
  triangles.
* `SSet.Edge.cofiberTriangle_mor₃`: the connecting map of the cofibre triangle, computed with
  `SSet.Edge.suspensionIsoCofiberToCofiber`.
* `SSet.Edge.isZeroVertex_cofiber_id` and `SSet.Edge.isZero_cofiberTriangle_id_obj₃`: the cofibre of
  a degenerate edge is zero.

## References

* J. Lurie, *Higher Algebra*, Definition 1.1.2.11 and the parts (TR1) and (TR3) of the proof of
  Theorem 1.1.2.14.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Pretriangulated Simplicial

namespace SSet

open HomotopyCategory square

variable {C : SSet.{u}} [Quasicategory C] [IsStable C] {x y x' y' o : C _⦋0⦌}
  {f : C.Edge x y} {f' : C.Edge x' y'} {σ σ' τ : Δ[1] ⊗ Δ[1] ⟶ C}

/-- An edge whose class is an identity up to the names of its endpoints has the class of the
identity. -/
private lemma homMk_ofEq_eq_id {C : SSet.{u}} {a b c : C _⦋0⦌} (e : C.Edge a b) (ha : a = c)
    (hb : b = c) (h : ∀ h' : a = b, homMk e = eqToHom (congrArg HomotopyCategory.mk h')) :
    homMk (e.ofEq ha hb) = 𝟙 (HomotopyCategory.mk c) := by
  subst ha hb
  exact h rfl

namespace IsCofiberSquare

/-! ### The connecting map -/

/-- The map from the cofibre of `f : x ⟶ y` to the suspension of `x`, formed with the zero vertex
`o` of the cofibre square: the class of the edge to the cofibre of `y ⟶ cofib f`, followed by the
identification of that cofibre with the suspension. It is computed by any choice of the second
cofibre square and of the rectangle (`SSet.IsCofiberSquare.toSuspension_eq`). -/
noncomputable def toSuspension (hs : IsCofiberSquare f σ) (ho : C.IsZeroVertex o)
    (h₀ : vertex σ 0 1 = o) :
    HomotopyCategory.mk (vertex σ 1 1) ⟶ (suspension ho).obj (HomotopyCategory.mk x) :=
  have hp := (hs.exists_rectangle (hs.toCofiber.isCofiberSquare_cofiberSquare ho)).choose_spec
  homMk (hs.toCofiber.isCofiberSquare_cofiberSquare ho).toCofiber ≫
    (hs.suspensionIsoOfAdjacentCofiberSquares (hs.toCofiber.isCofiberSquare_cofiberSquare ho) ho h₀
      (hs.toCofiber.vertex_cofiberSquare_zero_one ho) _ hp.1 hp.2).inv

private lemma homMk_vertexComponent_comp_toCofiber_comp_inv {τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hs : IsCofiberSquare f σ) (hs' : IsCofiberSquare f' σ') (ht : IsCofiberSquare hs.toCofiber τ)
    (ht' : IsCofiberSquare hs'.toCofiber τ') (ho : C.IsZeroVertex o)
    (h₀ : vertex σ 0 1 = o) (h₁ : vertex τ 0 1 = o)
    (h₀' : vertex σ' 0 1 = o) (h₁' : vertex τ' 0 1 = o)
    (p p' : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) (hp₁' : rectangle.face 2 ≫ p' = σ')
    (hp₂' : rectangle.face 0 ≫ p' = (β_ _ _).hom ≫ τ') (H : Homotopy σ σ') :
    homMk (H.vertexComponent 1 1) ≫ homMk ht'.toCofiber ≫
        (hs'.suspensionIsoOfAdjacentCofiberSquares ht' ho h₀' h₁' p' hp₁' hp₂').inv =
      (homMk ht.toCofiber ≫
        (hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂).inv) ≫
        (suspension ho).map (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero
          hs'.vertex_zero_zero)) := by
  have he {x y : C _⦋0⦌} {f : C.Edge x y} {σ} (hs : IsCofiberSquare f σ) :
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ≫ σ = yonedaEquiv.symm hs.toCofiber.edge := by
    rw [hs.toCofiber_edge, edgeSnd_edge, Equiv.symm_apply_apply]
  let K := H.precomp (lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]))
  obtain ⟨T, hT, -⟩ := ht.exists_homotopy ht'.edgeFst_zero_edge h₁ h₁'
    (.mk' K.h (K.h₀.trans (he hs)) (K.h₁.trans (he hs')))
  rw [Homotopy.mk'_h, Homotopy.precomp_h] at hT
  have key := suspension_map_comp_suspensionIsoOfAdjacentCofiberSquares_hom hs hs' ht ht' ho
    h₀ h₁ h₀' h₁' p p' hp₁ hp₂ hp₁' hp₂' H T hT
  have hcomm : homMk ht.toCofiber ≫ homMk (T.vertexComponent 1 1) =
      homMk (H.vertexComponent 1 1) ≫ homMk ht'.toCofiber := by
    refine (homMk_comp_homMk_eq_iff_of_edge_eq ht.toCofiber_edge.symm rfl ?_
      ht'.toCofiber_edge.symm).1 (T.homMk_edgeSnd_comp_homMk_vertexComponent 1)
    rw [T.vertexComponent_edge, H.vertexComponent_edge,
      T.component_edge_eq_of_whiskerRight_comp K _ (hT.trans (H.precomp_h _).symm)
        (lift_id_const_app_vertex 1 0),
      H.component_edge_eq_of_whiskerRight_comp K _ (H.precomp_h _).symm
        (lift_const_id_app_vertex 1 1)]
  have key' : homMk (T.vertexComponent 1 1) ≫
      (hs'.suspensionIsoOfAdjacentCofiberSquares ht' ho h₀' h₁' p' hp₁' hp₂').inv =
        (hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂).inv ≫
          (suspension ho).map (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero
            hs'.vertex_zero_zero)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, key]
  rw [← Category.assoc, ← hcomm, Category.assoc, Category.assoc, key']

/-- The map to the suspension is computed by any cofibre square `τ` of the edge to the cofibre and
any rectangle `p` on the two squares. -/
theorem toSuspension_eq (hs : IsCofiberSquare f σ) (ho : C.IsZeroVertex o)
    (h₀ : vertex σ 0 1 = o) (ht : IsCofiberSquare hs.toCofiber τ) (h₁ : vertex τ 0 1 = o)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    hs.toSuspension ho h₀ = homMk ht.toCofiber ≫
      (hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂).inv := by
  -- Compare the two choices along the constant natural transformation of `σ`.
  let H : Homotopy σ σ := .mk' (fst _ _ ≫ σ) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  have hH (a b : Fin 2) : (H.vertexComponent a b).edge = (Edge.id (vertex σ a b)).edge := by
    rw [H.vertexComponent_edge, H.component_edge_of_h_eq (Homotopy.mk'_h _ _ _), app_point]
  have key := homMk_vertexComponent_comp_toCofiber_comp_inv hs hs ht
    (hs.toCofiber.isCofiberSquare_cofiberSquare ho) ho h₀ h₁ h₀
    (hs.toCofiber.vertex_cofiberSquare_zero_one ho) p _ hp₁ hp₂
    (hs.exists_rectangle (hs.toCofiber.isCofiberSquare_cofiberSquare ho)).choose_spec.1
    (hs.exists_rectangle (hs.toCofiber.isCofiberSquare_cofiberSquare ho)).choose_spec.2 H
  rw [show H.vertexComponent 1 1 = .id _ from Edge.ext (hH 1 1), homMk_id, Category.id_comp,
    homMk_ofEq_eq_id _ _ _ fun h ↦ ?_, CategoryTheory.Functor.map_id, Category.comp_id] at key
  · exact key
  · rw [show H.vertexComponent 0 0 = .id _ from Edge.ext (hH 0 0), homMk_id, eqToHom_refl]

/-- **The map to the suspension is natural**: for a natural transformation `H` between cofibre
squares with the same zero vertex, the class of the component of `H` at the cofibre and the
suspension of the class of its component at the source commute with the maps to the suspension. -/
@[reassoc]
theorem homMk_vertexComponent_comp_toSuspension (hs : IsCofiberSquare f σ)
    (hs' : IsCofiberSquare f' σ') (ho : C.IsZeroVertex o) (h₀ : vertex σ 0 1 = o)
    (h₀' : vertex σ' 0 1 = o) (H : Homotopy σ σ') :
    homMk (H.vertexComponent 1 1) ≫ hs'.toSuspension ho h₀' =
      hs.toSuspension ho h₀ ≫ (suspension ho).map
        (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero)) :=
  homMk_vertexComponent_comp_toCofiber_comp_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The **connecting map** of a cofibre square `σ` of `f : x ⟶ y` whose zero vertex is the one
which defines the shift: the map in the homotopy category from the cofibre of `f` to the shift
of `x`. -/
noncomputable def connectingHom (hs : IsCofiberSquare f σ)
    (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) :
    HomotopyCategory.mk (vertex σ 1 1) ⟶ (HomotopyCategory.mk x)⟦(1 : ℤ)⟧ :=
  hs.toSuspension (IsStable.isZeroVertex_zeroVertex C) h₀ ≫ (shiftFunctorOneIso C).inv.app _

/-- The connecting map is the map to the suspension, followed by the identification of the
suspension with the shift. -/
lemma connectingHom_def (hs : IsCofiberSquare f σ) (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) :
    hs.connectingHom h₀ = hs.toSuspension (IsStable.isZeroVertex_zeroVertex C) h₀ ≫
      (shiftFunctorOneIso C).inv.app _ :=
  (rfl)

/-- The connecting map is the class of the edge to the second cofibre, followed by the inverses of
the identifications of this cofibre with the suspension and of the shift with the suspension, for
every cofibre square `τ` of the edge to the cofibre and every rectangle `p` on the two squares. -/
theorem connectingHom_eq (hs : IsCofiberSquare f σ) (h₀ : vertex σ 0 1 = IsStable.zeroVertex C)
    (ht : IsCofiberSquare hs.toCofiber τ) (h₁ : vertex τ 0 1 = IsStable.zeroVertex C)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    hs.connectingHom h₀ = homMk ht.toCofiber ≫
      (hs.suspensionIsoOfAdjacentCofiberSquares ht (IsStable.isZeroVertex_zeroVertex C)
        h₀ h₁ p hp₁ hp₂).inv ≫ (shiftFunctorOneIso C).inv.app _ := by
  rw [connectingHom_def, hs.toSuspension_eq _ h₀ ht h₁ p hp₁ hp₂, Category.assoc]

/-- **The connecting map is natural** for natural transformations of cofibre squares. -/
@[reassoc]
theorem connectingHom_comp_shift_map (hs : IsCofiberSquare f σ) (hs' : IsCofiberSquare f' σ')
    (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) (h₀' : vertex σ' 0 1 = IsStable.zeroVertex C)
    (H : Homotopy σ σ') :
    hs.connectingHom h₀ ≫
        (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero))⟦(1 : ℤ)⟧' =
      homMk (H.vertexComponent 1 1) ≫ hs'.connectingHom h₀' := by
  rw [connectingHom_def, connectingHom_def, homMk_vertexComponent_comp_toSuspension_assoc hs hs',
    Category.assoc]
  exact congrArg _ ((shiftFunctorOneIso C).inv.naturality _).symm

/-! ### The triangle of a cofibre square -/

/-- The **triangle of a cofibre square** `σ` of `f : x ⟶ y`: the triangle
`x ⟶ y ⟶ cofib f ⟶ x⟦1⟧` in the homotopy category. -/
@[expose, simps!]
noncomputable def triangle (hs : IsCofiberSquare f σ) (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) :
    Triangle C.HomotopyCategory :=
  Triangle.mk (homMk f) (homMk hs.toCofiber) (hs.connectingHom h₀)

/-- The morphism of triangles given by a natural transformation of cofibre squares. Its components
are the classes of the components of `H` at the vertices `(0, 0)`, `(1, 0)` and `(1, 1)`. -/
@[expose, simps!]
noncomputable def triangleMap (hs : IsCofiberSquare f σ) (hs' : IsCofiberSquare f' σ')
    (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) (h₀' : vertex σ' 0 1 = IsStable.zeroVertex C)
    (H : Homotopy σ σ') : hs.triangle h₀ ⟶ hs'.triangle h₀' :=
  Triangle.homMk _ _
    (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero))
    (homMk ((H.vertexComponent 1 0).ofEq hs.vertex_one_zero hs'.vertex_one_zero))
    (homMk (H.vertexComponent 1 1))
    ((homMk_comp_homMk_eq_iff_of_edge_eq hs.edgeFst_zero_edge rfl rfl hs'.edgeFst_zero_edge).1
      (H.homMk_edgeFst_comp_homMk_vertexComponent 0))
    ((homMk_comp_homMk_eq_iff_of_edge_eq hs.toCofiber_edge.symm rfl rfl hs'.toCofiber_edge.symm).1
      (H.homMk_edgeSnd_comp_homMk_vertexComponent 1))
    (hs.connectingHom_comp_shift_map hs' h₀ h₀' H)

/-- **Maps of edges extend to maps of triangles**: if `a` and `b` form a commutative square with the
classes of `f` and `f'`, then they are the first two components of a morphism between the triangles
of given cofibre squares of `f` and `f'`. -/
theorem exists_triangle_hom (hs : IsCofiberSquare f σ) (hs' : IsCofiberSquare f' σ')
    (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) (h₀' : vertex σ' 0 1 = IsStable.zeroVertex C)
    {a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x'}
    {b : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y'} (h : homMk f ≫ b = a ≫ homMk f') :
    ∃ φ : hs.triangle h₀ ⟶ hs'.triangle h₀', φ.hom₁ = a ∧ φ.hom₂ = b := by
  obtain ⟨a, rfl⟩ := homMk_surjective a
  obtain ⟨b, rfl⟩ := homMk_surjective b
  obtain ⟨K, hK₀, hK₁⟩ := Edge.exists_homotopy h
  obtain ⟨H, hH, -⟩ := hs.exists_homotopy hs'.edgeFst_zero_edge h₀ h₀' K
  have key (i : Fin 2) : (H.vertexComponent i 0).edge =
      (K.component (yonedaEquiv (stdSimplex.δ i.rev))).edge := by
    rw [H.vertexComponent_edge, yonedaEquiv_δ_rev]
    exact H.component_edge_eq_of_whiskerRight_comp K _ hH (lift_id_const_app_vertex i 0)
  exact ⟨hs.triangleMap hs' h₀ h₀' H,
    congrArg homMk (Edge.ext ((key 0).trans (K.component_edge_of_whiskerRight_comp _ hK₀))),
    congrArg homMk (Edge.ext ((key 1).trans (K.component_edge_of_whiskerRight_comp _ hK₁)))⟩

/-- **The triangle of an edge does not depend on the cofibre square**: two cofibre squares of `f`
have triangles which are isomorphic by an isomorphism whose first two components are
identities. -/
theorem exists_triangle_iso (hs : IsCofiberSquare f σ) (hs' : IsCofiberSquare f σ')
    (h₀ : vertex σ 0 1 = IsStable.zeroVertex C) (h₀' : vertex σ' 0 1 = IsStable.zeroVertex C) :
    ∃ e : hs.triangle h₀ ≅ hs'.triangle h₀', e.hom.hom₁ = 𝟙 _ ∧ e.hom.hom₂ = 𝟙 _ := by
  obtain ⟨H, hH, hi⟩ := hs.isPushoutSquare.exists_homotopy_isIso hs'.isPushoutSquare
    (hs.edgeFst_zero_edge.trans hs'.edgeFst_zero_edge.symm) (h₀.trans h₀'.symm)
    hs.isZeroVertex.isTerminalVertex
  let φ := hs.triangleMap hs' h₀ h₀' H
  have h₁ : φ.hom₁ = 𝟙 _ := homMk_ofEq_eq_id _ _ _ (hH 0)
  have h₂ : φ.hom₂ = 𝟙 _ := homMk_ofEq_eq_id _ _ _ (hH 1)
  have : IsIso φ := Triangle.isIso_of_isIsos φ (by rw [h₁]; exact IsIso.id _)
    (by rw [h₂]; exact IsIso.id _) hi
  exact ⟨asIso φ, h₁, h₂⟩

end IsCofiberSquare

/-! ### The cofibre triangle of an edge -/

namespace Edge

/-- The **cofibre triangle** `x ⟶ y ⟶ cofib f ⟶ x⟦1⟧` of an edge `f : x ⟶ y` of a stable
quasicategory, in the homotopy category: the triangle of the chosen cofibre square of `f`. -/
@[expose, simps! obj₁ obj₂ mor₁]
noncomputable def cofiberTriangle (f : C.Edge x y) : Triangle C.HomotopyCategory :=
  (f.isCofiberSquare_cofiberSquare (IsStable.isZeroVertex_zeroVertex C)).triangle
    (f.vertex_cofiberSquare_zero_one _)

/-- The third object of the cofibre triangle is the class of the cofibre. -/
lemma cofiberTriangle_obj₃ (f : C.Edge x y) : f.cofiberTriangle.obj₃ =
    HomotopyCategory.mk (f.cofiber (IsStable.isZeroVertex_zeroVertex C)) := by
  rw [f.cofiber_def]
  rfl

/-- The second map of the cofibre triangle is the class of the edge to the cofibre. -/
lemma cofiberTriangle_mor₂ (f : C.Edge x y) : f.cofiberTriangle.mor₂ =
    homMk (f.toCofiber (IsStable.isZeroVertex_zeroVertex C)) ≫
      eqToHom f.cofiberTriangle_obj₃.symm := by
  have h := congr_eqToHom_comp_homMk_comp_eqToHom
    (f.isCofiberSquare_cofiberSquare (IsStable.isZeroVertex_zeroVertex C)).toCofiber
    (f.toCofiber (IsStable.isZeroVertex_zeroVertex C))
    ((IsCofiberSquare.toCofiber_edge _).trans (f.toCofiber_edge _).symm) rfl rfl rfl
    f.cofiberTriangle_obj₃.symm
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Category.id_comp] at h
  exact h

/-- The connecting map of the cofibre triangle, computed with the identification of the cofibre of
`y ⟶ cofib f` with the suspension of `x`. -/
theorem cofiberTriangle_mor₃ (f : C.Edge x y) (p : Δ[2] ⊗ Δ[1] ⟶ C)
    (hp₁ : rectangle.face 2 ≫ p = f.cofiberSquare (IsStable.isZeroVertex_zeroVertex C))
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫
      (f.toCofiber (IsStable.isZeroVertex_zeroVertex C)).cofiberSquare
        (IsStable.isZeroVertex_zeroVertex C)) :
    f.cofiberTriangle.mor₃ = eqToHom f.cofiberTriangle_obj₃ ≫
      homMk ((f.toCofiber (IsStable.isZeroVertex_zeroVertex C)).toCofiber
        (IsStable.isZeroVertex_zeroVertex C)) ≫
      (f.suspensionIsoCofiberToCofiber _ p hp₁ hp₂).inv ≫ (shiftFunctorOneIso C).inv.app _ := by
  have ht := f.isCofiberSquare_cofiberSquare_toCofiber (IsStable.isZeroVertex_zeroVertex C)
  refine ((f.isCofiberSquare_cofiberSquare _).connectingHom_eq (f.vertex_cofiberSquare_zero_one _)
    ht ((f.toCofiber _).vertex_cofiberSquare_zero_one _) p hp₁ hp₂).trans ?_
  have hz := congrArg HomotopyCategory.mk
    ((f.toCofiber (IsStable.isZeroVertex_zeroVertex C)).cofiber_def
      (IsStable.isZeroVertex_zeroVertex C))
  have h := congr_eqToHom_comp_homMk_comp_eqToHom ht.toCofiber
    ((f.toCofiber (IsStable.isZeroVertex_zeroVertex C)).toCofiber
      (IsStable.isZeroVertex_zeroVertex C))
    (ht.toCofiber_edge.trans (toCofiber_edge _ _).symm) rfl rfl f.cofiberTriangle_obj₃ hz
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h, suspensionIsoCofiberToCofiber_def, Iso.trans_inv, eqToIso.inv, Category.assoc,
    Category.assoc, Category.assoc]
  rfl

/-- **Functoriality of the cofibre triangle up to choice**: a commutative square in the homotopy
category between the classes of `f` and `f'` extends to a morphism of cofibre triangles. -/
theorem exists_cofiberTriangle_hom {a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x'}
    {b : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y'} (h : homMk f ≫ b = a ≫ homMk f') :
    ∃ φ : f.cofiberTriangle ⟶ f'.cofiberTriangle, φ.hom₁ = a ∧ φ.hom₂ = b :=
  IsCofiberSquare.exists_triangle_hom _ _ _ _ h

end Edge

/-! ### The cofibre of a degenerate edge -/

/-- In a stable quasicategory, a square which is constant in the first direction is a pushout
square. -/
private lemma isPushoutSquare_snd_comp (g : C.Edge x y) :
    IsPushoutSquare (snd Δ[1] Δ[1] ≫ yonedaEquiv.symm g.edge) := by
  obtain ⟨τ, hτ, -⟩ := g.exists_isFiberSquare (IsStable.isZeroVertex_zeroVertex C)
  have hτ' := (IsStable.isPullbackSquare_iff_isPushoutSquare τ).1 hτ.isPullbackSquare
  let p : Δ[2] ⊗ Δ[1] ⟶ C := stdSimplex.σ 1 ▷ Δ[1] ≫ τ
  have hp (i : Fin 3) (hi : stdSimplex.δ i ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u})) :
      rectangle.face i ≫ p = τ := by
    rw [rectangle.face_def, tensorHom_id, ← comp_whiskerRight_assoc, hi, id_whiskerRight,
      Category.id_comp]
  have hp₀ : rectangle.face 0 ≫ p = snd Δ[1] Δ[1] ≫ yonedaEquiv.symm g.edge := by
    have hσ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ stdSimplex.{u}.δ (0 : Fin 2) :=
      stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← hτ.edgeSnd_one_edge, edgeSnd_edge, Equiv.symm_apply_apply, rectangle.face_def,
      tensorHom_id, ← comp_whiskerRight_assoc, hσ, comp_whiskerRight_assoc, ← tensorHom_id _ Δ[1],
      ← tensorHom_id _ Δ[1]]
    refine (congrArg (_ ≫ · ≫ τ) (δ_rev_tensorHom_id 1)).trans ?_
    rw [tensorHom_id, Category.assoc, whiskerRight_snd_assoc]
  have hp₁ := hp 1 (stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)))
  have hp₂ := hp 2 (stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)))
  rw [← hp₀]
  exact (rectangle.isPushoutSquare_paste_horiz_iff p (hp₂.symm ▸ hτ')).2 (hp₁.symm ▸ hτ')

/-- **The cofibre of a degenerate edge is zero**: for every cofibre square of the degenerate edge at
`x`, the vertex `(1, 1)` is a zero vertex. -/
theorem IsCofiberSquare.isZeroVertex_of_id (hs : IsCofiberSquare (Edge.id x) σ) :
    C.IsZeroVertex (vertex σ 1 1) := by
  obtain ⟨g⟩ := hs.isZeroVertex.isTerminalVertex.nonempty_edge x
  let σ₀ := snd Δ[1] Δ[1] ≫ yonedaEquiv.symm g.edge
  have hv (a : Fin 2) : vertex σ₀ a 1 = vertex σ 0 1 := by
    rw [← app_point]
    refine Eq.trans ?_ g.yonedaEquiv_symm_edge_app_one
    rw [NatTrans.comp_app_apply, point_def]
    rfl
  have hs₀ : IsCofiberSquare (Edge.id x) σ₀ := by
    refine ⟨?_, (hv 0).symm ▸ hs.isZeroVertex, isPushoutSquare_snd_comp g⟩
    rw [edgeFst_edge, lift_snd_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    exact congrArg (yonedaEquiv <| const ·) g.yonedaEquiv_symm_edge_app_zero
  obtain ⟨i, -⟩ := hs₀.exists_iso hs (hv 0)
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
  exact (isZeroVertex_iff_of_isEquivalence e he).1 ((hv 1).symm ▸ hs.isZeroVertex)

namespace Edge

/-- The cofibre of the degenerate edge at `x` is a zero vertex. -/
theorem isZeroVertex_cofiber_id (x : C _⦋0⦌) (ho : C.IsZeroVertex o) :
    C.IsZeroVertex ((Edge.id x).cofiber ho) := by
  rw [cofiber_def]
  exact ((Edge.id x).isCofiberSquare_cofiberSquare ho).isZeroVertex_of_id

/-- The third object of the cofibre triangle of a degenerate edge is a zero object. -/
theorem isZero_cofiberTriangle_id_obj₃ (x : C _⦋0⦌) : IsZero (Edge.id x).cofiberTriangle.obj₃ := by
  rw [cofiberTriangle_obj₃]
  exact (isZeroVertex_cofiber_id x _).isZero_mk

/-- For the stable quasicategory `Δ[0]`, every cofibre triangle consists of zero objects. -/
theorem isZero_cofiberTriangle_stdSimplex_zero {x y : (Δ[0] : SSet.{u}) _⦋0⦌}
    (f : (Δ[0] : SSet.{u}).Edge x y) :
    IsZero f.cofiberTriangle.obj₁ ∧ IsZero f.cofiberTriangle.obj₂ ∧
      IsZero f.cofiberTriangle.obj₃ :=
  have h (v : (Δ[0] : SSet.{u}) _⦋0⦌) : IsZero (HomotopyCategory.mk v) :=
    (isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ v).isZero_mk
  ⟨h _, h _, h _⟩

end Edge

end SSet
