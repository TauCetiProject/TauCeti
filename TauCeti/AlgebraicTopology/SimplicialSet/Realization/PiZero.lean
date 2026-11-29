/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence

/-!
# Connected components of geometric realizations

The connected components of a simplicial set `X` are the path components of its geometric
realization `|X|` (`SSet.π₀EquivZerothHomotopy`): the unit `X ⟶ Sing |X|` of the
realization–singular adjunction induces a bijection on connected components
(`SSet.bijective_mapπ₀_unit`), and Mathlib identifies the connected components of `Sing |X|` with
the path components of `|X|` (`TopCat.zerothHomotopyEquiv`). Injectivity comes from the
continuous map from `|X|` to the discrete space `π₀ X` adjoint to `X ⟶ π₀ X`; surjectivity from
writing `|X|` as the colimit of the realizations of the simplices of `X`, each of which is path
connected.

In particular every point of `|X|` is joined by a path to the point of a vertex
(`SSet.exists_joined_toTopPoint`). So `|X|` is empty exactly when `X` has no vertices
(`SSet.isEmpty_toTop`, `SSet.nonempty_toTop`), and has at most one point when `X` has at most
one simplex in each dimension (`SSet.subsingleton_toTop`).

Consequently a weak equivalence of simplicial sets, a map whose realization is a weak homotopy
equivalence, induces a bijection on connected components
(`SSet.bijective_mapπ₀_of_weakEquivalence`), and `|X|` is path-connected exactly when `X` is
connected (`SSet.pathConnectedSpace_toTop_iff`). This is what makes a functor of simplicially
enriched categories that is a weak equivalence on mapping simplicial sets fully faithful on
homotopy categories. We also identify the realization of a constant simplicial set with the
discrete topological space (`SSet.toTopConstIso`).

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section I.11.
-/

public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

namespace TauCeti.TopCat

/-- The connected component of a singular vertex corresponds to the path component of its point.
-/
lemma π₀_mk_eq_zerothHomotopyEquiv_mk {T : TopCat.{u}} (q : (TopCat.toSSet.obj T) _⦋0⦌) :
    SSet.π₀.mk q = TopCat.zerothHomotopyEquiv (.mk (TopCat.toSSetObj₀Equiv q)) := by
  rw [TopCat.zerothHomotopyEquiv_mk, Equiv.symm_apply_apply]

end TauCeti.TopCat

namespace SSet

/-- The point of the geometric realization `|X|` given by a vertex `x` of `X`: the singular vertex
`(sSetTopAdj.unit.app X).app _ x` of `|X|`. -/
noncomputable def toTopPoint {X : SSet.{u}} (x : X _⦋0⦌) : |X| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ x)

/-- The point of a vertex is the point of that `0`-simplex at the unique barycentric coordinate
on `Δ⁰`. -/
lemma toTopPoint_eq_toTopObjMk {X : SSet.{u}} (x : X _⦋0⦌)
    (w : Convexity.StdSimplex ℝ (Fin 1)) : toTopPoint x = toTopObjMk x w := by
  rw [Subsingleton.elim w default, toTopPoint, toTopObjMk_def, TopCat.toSSetObj₀Equiv_apply]

/-- Evaluating `descToTop` at a canonical vertex `toTopPoint x` gives the value of the `0`-simplex
family at `x` and `StdSimplex.single 0`. -/
@[simp] lemma descToTop_toTopPoint {X : SSet.{u}} {T : TopCat.{u}}
    (f : ∀ n : ℕ, X _⦋n⦌ → Convexity.StdSimplex ℝ (Fin (n + 1)) → T)
    (hf_cont : ∀ n (x : X _⦋n⦌), Continuous (f n x))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (w : Convexity.StdSimplex ℝ (Fin (m + 1))),
      f m (X.map θ.op x) w = f n x (Convexity.StdSimplex.map θ w))
    (x : X _⦋0⦌) :
    descToTop f hf_cont hf (toTopPoint x) = f 0 x (Convexity.StdSimplex.single 0) := by
  rw [toTopPoint_eq_toTopObjMk x (Convexity.StdSimplex.single 0), descToTop_toTopObjMk]

/-- The realization of a map sends the point of a vertex to the point of its image. -/
@[simp]
lemma toTop_map_toTopPoint {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    toTop.map f (toTopPoint x) = toTopPoint (f.app _ x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) _) x
  dsimp at h
  rw [toTopPoint, toTopPoint, h, TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app]
/-- The singular simplicial set of a weak homotopy equivalence is bijective on connected
components, these being the path components of the spaces. -/
lemma bijective_mapπ₀_toSSet_map {T T' : TopCat.{u}} (g : T ⟶ T')
    (hg : g.hom.IsWeakHomotopyEquivalence) :
    Function.Bijective (mapπ₀ (TopCat.toSSet.map g)) := by
  -- Connected components of singular simplicial sets are path components via
  -- `TopCat.zerothHomotopyEquiv`.
  have hmk (p : (TopCat.toSSet.obj T) _⦋0⦌) : mapπ₀ (TopCat.toSSet.map g) (π₀.mk p) =
      TopCat.zerothHomotopyEquiv (.mk (g (TopCat.toSSetObj₀Equiv p))) := by
    rw [mapπ₀_mk, TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
      TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app]
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · induction a using π₀.rec with | mk p => ?_
    induction b using π₀.rec with | mk q => ?_
    rw [hmk, hmk] at h
    rw [TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk p,
      TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk q]
    exact congrArg _ (ZerothHomotopy.sound
      (hg.joined_iff.1 (Quotient.exact (TopCat.zerothHomotopyEquiv.injective h))).somePath)
  · induction b using π₀.rec with | mk q => ?_
    obtain ⟨s, hs⟩ := hg.exists_joined (TopCat.toSSetObj₀Equiv q)
    refine ⟨π₀.mk (TopCat.toSSetObj₀Equiv.symm s), ?_⟩
    rw [hmk, Equiv.apply_symm_apply, ZerothHomotopy.sound hs.somePath,
      TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk]

variable (X : SSet.{u})

section Discrete

/-- The continuous map from the realization of the constant simplicial set on `S` to the discrete
space `TopCat.discrete.obj S`, adjoint to the identification on `0`-simplices. -/
private noncomputable def toTopConstHom (S : Type u) :
    |(Functor.const SimplexCategoryᵒᵖ).obj S| ⟶ TopCat.discrete.obj S :=
  (sSetTopAdj.homEquiv _ (TopCat.discrete.obj S)).symm
    ((constHomEquiv S).symm fun s ↦ TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj S).symm s)

/-- `toTopConstHom S` maps the realized vertex `toTopPoint s` back to `s`. -/
private lemma toTopConstHom_toTopPoint (S : Type u) (s : S) :
    toTopConstHom S (toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s) = s := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.homEquiv_unit _ _ (toTopConstHom S)) (Opposite.op ⦋0⦌)) s
  rw [toTopConstHom, Equiv.apply_symm_apply] at h
  dsimp at h
  rw [constHomEquiv_symm_app_zero] at h
  rw [toTopPoint, ← TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app]
  exact (TopCat.toSSetObj₀Equiv.symm_apply_eq.1 h).symm

private noncomputable def toTopConstInv (S : Type u) :
    TopCat.discrete.obj S ⟶ |(Functor.const SimplexCategoryᵒᵖ).obj S| :=
  TopCat.ofHom (X := TopCat.discrete.obj S)
    ⟨fun s ↦ toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s, continuous_bot⟩

private lemma toTopConstInv_apply (S : Type u) (s : S) :
    toTopConstInv S s = toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s := (rfl)

/-- Every point `toTopObjMk s w` in the realization of the constant simplicial set on `S` collapses
to the vertex `toTopPoint s`. -/
@[simp] lemma toTopObjMk_const (S : Type u) {n : ℕ} (s : S)
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s w =
      toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s := by
  have hs : s = ((Functor.const SimplexCategoryᵒᵖ).obj S).map
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op s := by simp
  conv_lhs => rw [hs]
  rw [toTopObjMk_map, ← toTopPoint_eq_toTopObjMk]

/-- The geometric realization of the constant simplicial set on `S` is isomorphic in `TopCat` to
the discrete topological space on `S`. -/
noncomputable def toTopConstIso (S : Type u) :
    |(Functor.const SimplexCategoryᵒᵖ).obj S| ≅ TopCat.discrete.obj S where
  hom := toTopConstHom S
  inv := toTopConstInv S
  hom_inv_id := toTop_hom_ext fun _ _ _ ↦ by
    simp only [ConcreteCategory.comp_apply, TopCat.id_app, toTopObjMk_const,
      toTopConstHom_toTopPoint, toTopConstInv_apply]
  inv_hom_id := by ext s; exact toTopConstHom_toTopPoint S s

@[simp] lemma toTopConstIso_inv_apply (S : Type u) (s : S) :
    (toTopConstIso S).inv s = toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s :=
  toTopConstInv_apply S s

@[simp] lemma toTopConstIso_hom_toTopPoint (S : Type u) (s : S) :
    (toTopConstIso S).hom (toTopPoint (X := (Functor.const SimplexCategoryᵒᵖ).obj S) s) = s :=
  toTopConstHom_toTopPoint S s

end Discrete

/-- The continuous map from `|X|` to the discrete space `π₀ X` adjoint to the map from `X` to the
discrete simplicial set on `π₀ X`. -/
private noncomputable def toTopToπ₀ : |X| ⟶ TopCat.discrete.obj (π₀ X) :=
  toTop.map X.toπ₀ ≫ toTopConstHom (π₀ X)

private lemma toTopToπ₀_toTopPoint (x : X _⦋0⦌) : toTopToπ₀ X (toTopPoint x) = π₀.mk x := by
  rw [toTopToπ₀, ConcreteCategory.comp_apply, toTop_map_toTopPoint, toπ₀_app_zero,
    toTopConstHom_toTopPoint]

/-- The unit `X ⟶ Sing |X|` is injective on connected components: a path in `|X|` between the
points of two vertices stays in one connected component of `X`. -/
lemma injective_mapπ₀_unit : Function.Injective (mapπ₀ (sSetTopAdj.unit.app X)) := by
  -- A left inverse sends a component of `Sing |X|` to the value of `toTopToπ₀ X` on it, which
  -- is constant along paths since its target is discrete.
  let r : π₀ (TopCat.toSSet.obj |X|) → π₀ X := fun z ↦
    ZerothHomotopy.lift (toTopToπ₀ X) (fun a b p ↦ by
      have h := ((ConcreteCategory.hom (toTopToπ₀ X)).continuous.comp
        p.continuous).isConst_of_preconnectedSpace 0 1
      simp only [Function.comp_apply, Path.source, Path.target] at h
      exact h)
      (TopCat.zerothHomotopyEquiv.symm z)
  refine Function.LeftInverse.injective (g := r) fun c ↦ ?_
  induction c using π₀.rec with | mk x => ?_
  simp only [r, mapπ₀_mk, TopCat.zerothHomotopyEquiv_symm_mk]
  exact toTopToπ₀_toTopPoint X x

/-- The unit `X ⟶ Sing |X|` is surjective on connected components: every point of `|X|` lies in
the realization of a simplex of `X`, which is path connected. -/
lemma surjective_mapπ₀_unit : Function.Surjective (mapπ₀ (sSetTopAdj.unit.app X)) := by
  intro z
  induction z using π₀.rec with | mk p => ?_
  -- The point of `p` comes from the realization of some simplex `j.hom : Δ[n] ⟶ X`.
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat) (denseAtUliftYoneda X))
    (TopCat.toSSetObj₀Equiv p)
  dsimp at y hy
  rw [Category.id_comp] at hy
  have : PathConnectedSpace |uliftYoneda.{u}.obj j.left| :=
    inferInstanceAs (PathConnectedSpace |stdSimplex.{u}.obj j.left|)
  let v : (uliftYoneda.{u}.obj j.left) _⦋0⦌ := ULift.up (SimplexCategory.const _ _ 0)
  refine ⟨π₀.mk (j.hom.app _ v), ?_⟩
  rw [mapπ₀_mk, TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
    TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk, ← hy]
  -- The singular vertex of the unit at a vertex is, by definition, the point of that vertex.
  change TopCat.zerothHomotopyEquiv (.mk (toTopPoint (j.hom.app _ v))) = _
  rw [← toTop_map_toTopPoint]
  exact congrArg _ (ZerothHomotopy.sound (((PathConnectedSpace.joined (toTopPoint v) y).map
    (toTop.map j.hom).hom.continuous).somePath))

/-- The unit `X ⟶ Sing |X|` of the realization–singular adjunction is bijective on connected
components. -/
lemma bijective_mapπ₀_unit : Function.Bijective (mapπ₀ (sSetTopAdj.unit.app X)) :=
  ⟨X.injective_mapπ₀_unit, X.surjective_mapπ₀_unit⟩

/-- The connected components of a simplicial set are the path components of its geometric
realization. -/
noncomputable def π₀EquivZerothHomotopy : π₀ X ≃ ZerothHomotopy |X| :=
  (Equiv.ofBijective _ X.bijective_mapπ₀_unit).trans TopCat.zerothHomotopyEquiv.symm

/-- The component of a vertex corresponds to the path component of its point. -/
@[simp]
lemma π₀EquivZerothHomotopy_mk (x : X _⦋0⦌) :
    X.π₀EquivZerothHomotopy (π₀.mk x) = .mk (toTopPoint x) :=
  (rfl)

/-- The geometric realization `|X|` is path-connected if and only if `X` is connected. -/
@[simp] theorem pathConnectedSpace_toTop_iff (X : SSet.{u}) :
    PathConnectedSpace |X| ↔ X.IsConnected := by
  rw [pathConnectedSpace_iff_zerothHomotopy, and_comm, ← unique_iff_subsingleton_and_nonempty,
    SSet.isConnected_iff_nonempty_unique]
  exact ⟨fun ⟨_⟩ ↦ ⟨X.π₀EquivZerothHomotopy.unique⟩,
    fun ⟨_⟩ ↦ ⟨X.π₀EquivZerothHomotopy.symm.unique⟩⟩

instance [X.IsConnected] : PathConnectedSpace |X| :=
  (pathConnectedSpace_toTop_iff X).2 inferInstance

section

variable {X}

/-- Every point of the geometric realization `|X|` is joined by a path to the point of a vertex
of `X`. -/
lemma exists_joined_toTopPoint (p : |X|) : ∃ x : X _⦋0⦌, Joined (toTopPoint x) p := by
  obtain ⟨c, hc⟩ := X.π₀EquivZerothHomotopy.surjective (.mk p)
  induction c using π₀.rec with | mk x => ?_
  rw [π₀EquivZerothHomotopy_mk] at hc
  exact ⟨x, Quotient.exact hc⟩

/-- The geometric realization of a simplicial set without vertices is empty. -/
instance isEmpty_toTop [IsEmpty (X _⦋0⦌)] : IsEmpty |X| :=
  ⟨fun p ↦ IsEmpty.false (exists_joined_toTopPoint p).choose⟩

/-- The geometric realization of a simplicial set with a vertex is nonempty. -/
instance nonempty_toTop [Nonempty (X _⦋0⦌)] : Nonempty |X| :=
  ⟨toTopPoint (Classical.arbitrary _)⟩

/-- The geometric realization of a simplicial set with at most one simplex in each dimension has at
most one point: the point of every simplex is the point of a degeneration of a vertex. -/
lemma subsingleton_toTop (h : ∀ n : ℕ, Subsingleton (X _⦋n⦌)) : Subsingleton |X| := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨v, -⟩ := exists_joined_toTopPoint p
  -- The identity of `|X|` is the constant map at the point of `v`.
  have hid : 𝟙 |X| = TopCat.ofHom (ContinuousMap.const _ (toTopPoint v)) := by
    refine toTop_hom_ext fun n x w ↦ ?_
    rw [Subsingleton.elim x (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v), toTopObjMk_map,
      ← toTopPoint_eq_toTopObjMk]
    simp only [TopCat.hom_id, ContinuousMap.id_apply, TopCat.hom_ofHom, ContinuousMap.const_apply]
  have hp := ConcreteCategory.congr_hom hid p
  have hq := ConcreteCategory.congr_hom hid q
  simp only [TopCat.hom_id, ContinuousMap.id_apply, TopCat.hom_ofHom, ContinuousMap.const_apply]
    at hp hq
  rw [hp, hq]

end

open modelCategoryQuillen in
/-- A weak equivalence of simplicial sets induces a bijection on connected components. -/
theorem bijective_mapπ₀_of_weakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) [WeakEquivalence f] :
    Function.Bijective (mapπ₀ f) := by
  -- Compare with the singular simplicial sets of the realizations through the units.
  have h : mapπ₀ (sSetTopAdj.unit.app Y) ∘ mapπ₀ f =
      mapπ₀ (TopCat.toSSet.map (toTop.map f)) ∘ mapπ₀ (sSetTopAdj.unit.app X) := by
    funext c
    simp only [Function.comp_apply, ← mapπ₀_comp_apply]
    exact congrFun (congrArg mapπ₀ (sSetTopAdj.unit.naturality f)) c
  rw [← (bijective_mapπ₀_unit Y).of_comp_iff', h]
  exact (bijective_mapπ₀_toSSet_map _ ((modelCategoryQuillen.weakEquivalence_iff f).1 ‹_›)).comp
    (bijective_mapπ₀_unit X)

end SSet
