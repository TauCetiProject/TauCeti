/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Full symmetric monoidal subcategories

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `P` a property of the
objects of its underlying quasicategory `C = C_⟨1⟩`. Following J. Lurie, *Higher Algebra*,
Proposition 2.2.1.1 and Remark 2.2.1.2, this file defines the full subcategory `C^⊗_P` of `C^⊗` on
the objects all of whose inert images in `C` have `P`, and studies it when `P` is closed under the
tensor product. The property `P` is arbitrary, except that the results comparing membership in
`C^⊗_P` with `P` itself assume that `P` is closed under equivalences
(`SSet.IsClosedUnderEquivalences P`); see the end of the list of main results.

## Main definitions

* `SSet.SymmetricMonoidal.fullSubcategory q P`: the full subcomplex `C^⊗_P` of `C^⊗`.
* `SSet.SymmetricMonoidal.IsTensorClosed q P`: the target of every `q`-coCartesian edge over an
  active map to `⟨1⟩` with source in `C^⊗_P` has `P`.
* `SSet.SymmetricMonoidal.fullSubcategoryInclusion q P`: the inclusion of `C^⊗_P` as a map of
  `∞`-operads, that is a map over `N(Fin_*)` preserving the coCartesian edges over inert maps, for
  an inner fibration `q` with coCartesian lifts of inert maps. It is a lax symmetric monoidal
  functor when `q` is symmetric monoidal and `P` is closed under the tensor product.
* `SSet.SymmetricMonoidal.IsTensorClosed.inclusion`: the inclusion of `C^⊗_P` as a symmetric
  monoidal functor, that is a map over `N(Fin_*)` preserving all coCartesian edges.

## Main results

* `SSet.SymmetricMonoidal.mem_fullSubcategory_iff_of_isClosedUnderEquivalences` and
  `SSet.SymmetricMonoidal.fiberFullSubcategoryIso`: the fibre of `C^⊗_P` over `⟨1⟩` is the full
  subcategory of `C` on `P`.
* `SSet.SymmetricMonoidal.isTensorClosed_of_unit_of_tensor`: `P` is closed under the tensor product
  as soon as the unit (the active map `⟨0⟩ ⟶ ⟨1⟩`) and the binary tensor product (the active map
  `⟨2⟩ ⟶ ⟨1⟩`) preserve it.
* `SSet.SymmetricMonoidal.hasInertCoCartesianLifts_fullSubcategory_ι_comp`: inert maps have
  coCartesian lifts along the restriction of `q` to `C^⊗_P` when they do along the inner fibration
  `q`, for an arbitrary property `P`.
* `SSet.SymmetricMonoidal.IsTensorClosed.coCartesianFibration` and
  `SSet.SymmetricMonoidal.IsTensorClosed.isCoCartesian_iff`: the restriction of `q` to `C^⊗_P` is a
  coCartesian fibration whose coCartesian edges are the `q`-coCartesian edges of `C^⊗_P`.
* `SSet.SymmetricMonoidal.range_le_fullSubcategory_iff_forall_evalColor`: a map of `∞`-operads to
  `q` factors through `C^⊗_P` exactly when its values at all colors have `P`. For a commutative
  algebra object this says that its underlying object has `P`
  (`SSet.SymmetricMonoidal.range_le_fullSubcategory_iff`).
* `SSet.SymmetricMonoidal.eq_top_of_isTensorClosed_id`: for the symmetric monoidal category with
  one object and one map, the only property closed under the tensor product is the true one.
* `SSet.SymmetricMonoidal.isSegal_fullSubcategory` and
  `SSet.SymmetricMonoidal.IsTensorClosed.symmetricMonoidal`: the Segal equivalences restrict to
  `C^⊗_P`, which is a symmetric monoidal quasicategory when `q` is one and `P` is closed under the
  tensor product.
* `SSet.SymmetricMonoidal.range_map_fullSubcategoryInclusion` and
  `SSet.SymmetricMonoidal.isFullyFaithful_map_fullSubcategoryInclusion`: for every map
  `p : O^⊗ ⟶ N(Fin_*)`, the maps of `∞`-operads from `p` to `C^⊗_P` form the full subcategory of
  those from `p` to `q` with values in `C^⊗_P`. Families of such maps lift by
  `SSet.SymmetricMonoidal.functorsLift`. When inert maps have coCartesian lifts along `p`, for
  instance when `p` is an `∞`-operad, it is enough that the values at the colors of `p` lie in
  `C^⊗_P`
  (`SSet.SymmetricMonoidal.range_map_fullSubcategoryInclusion_of_hasInertCoCartesianLifts`).
* `SSet.SymmetricMonoidal.range_commAlgebras_map_fullSubcategoryInclusion` and
  `SSet.SymmetricMonoidal.commAlgebrasFullSubcategoryIso`: commutative algebras in `C^⊗_P` identify
  with the full subcomplex of those of `q` whose underlying objects lie in `C^⊗_P`, that is, have
  `P` when `P` is closed under equivalences. The identification is compatible with the inclusion
  and the forgetful functors.

Closure of `P` under equivalences is assumed for the description of the fibre over `⟨1⟩`
(`SSet.SymmetricMonoidal.mem_fullSubcategory_iff_of_isClosedUnderEquivalences`,
`SSet.SymmetricMonoidal.fiberFullSubcategoryIso`), for the criteria
`SSet.SymmetricMonoidal.isTensorClosed_of_unit_of_tensor`,
`SSet.SymmetricMonoidal.mem_fullSubcategory_iff_forall_transport`,
`SSet.SymmetricMonoidal.range_le_fullSubcategory_iff_forall_evalColor` and
`SSet.SymmetricMonoidal.range_le_fullSubcategory_iff`, and for
`SSet.SymmetricMonoidal.commAlgebrasFullSubcategoryIso`. The structural results on `C^⊗_P` do not
need it, because membership in `C^⊗_P` is always closed under equivalences
(`SSet.SymmetricMonoidal.isClosedUnderEquivalences_mem_fullSubcategory`) and defines the same full
subcategory (`SSet.SymmetricMonoidal.fullSubcategory_mem_fullSubcategory`).

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.1 and Remark 2.2.1.2.
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti


namespace SSet

namespace SymmetricMonoidal

/-! ### The full subcategory on a property of the underlying objects -/

variable {Y : SSet.{u}} (q : Y ⟶ nerve FinPointed.{u})
  (P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop)

/-- **The full subcategory `C^⊗_P` of `q : C^⊗ ⟶ N(Fin_*)` on a property `P` of the objects of
the underlying quasicategory `C = C_⟨1⟩`**: the full enhanced subcategory of `C^⊗` on the vertices
`y` such that the target of every `q`-coCartesian edge with source `y` lying over an inert map to
`⟨1⟩` has `P`. For a vertex over `⟨n⟩` representing a tuple `(c₁, …, cₙ)` of objects of `C`, these
targets are the `cᵢ`. -/
def fullSubcategory : Y.Subcomplex :=
  Y.fullEnhancedSubcategory fun y ↦ ∀ ⦃z : Y _⦋0⦌⦄ (f : Edge y z), f.IsCoCartesian q →
    FinPointed.inert (f.map q).edge.hom →
      ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz)

lemma fullSubcategory_eq_fullEnhancedSubcategory :
    fullSubcategory q P = Y.fullEnhancedSubcategory fun y ↦
      ∀ ⦃z : Y _⦋0⦌⦄ (f : Edge y z), f.IsCoCartesian q → FinPointed.inert (f.map q).edge.hom →
        ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz) :=
  (rfl)

variable {q P}

/-- A vertex lies in `C^⊗_P` exactly when the targets of the `q`-coCartesian edges starting at it
over inert maps to `⟨1⟩` have `P`. -/
@[simp]
lemma mem_fullSubcategory_obj_zero_iff (y : Y _⦋0⦌) :
    y ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔
      ∀ ⦃z : Y _⦋0⦌⦄ (f : Edge y z), f.IsCoCartesian q → FinPointed.inert (f.map q).edge.hom →
        ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

/-- A map of simplicial sets factors through `C^⊗_P` exactly when it sends every vertex into it. -/
lemma range_le_fullSubcategory_iff_forall_mem {Z : SSet.{u}} (f : Z ⟶ Y) :
    Subcomplex.range f ≤ fullSubcategory q P ↔
      ∀ z : Z _⦋0⦌, f.app _ z ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  simp only [mem_fullSubcategory_obj_zero_iff]
  rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]

/-- A map of `Fin_*` whose edge is an edge of `N(Fin_*)` over an inert map is inert. -/
private lemma isInert_of_edge_eq_edgeMk {x y : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge x y}
    {a b : FinPointed.{u}} {φ : a ⟶ b} (h : e.edge = (nerve.edgeMk φ).edge)
    (hi : FinPointed.inert e.edge.hom) : φ.IsInert :=
  (FinPointed.inert_iff φ).1 ((nerve.morphismProperty_edge_hom_iff FinPointed.inert h).1 hi)

/-- A map of `Fin_*` whose edge is an edge of `N(Fin_*)` over an active map is active. -/
private lemma isActive_of_edge_eq_edgeMk {x y : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge x y}
    {a b : FinPointed.{u}} {φ : a ⟶ b} (h : e.edge = (nerve.edgeMk φ).edge)
    (ha : FinPointed.active e.edge.hom) : φ.IsActive :=
  (FinPointed.active_iff φ).1 ((nerve.morphismProperty_edge_hom_iff FinPointed.active h).1 ha)

/-- A vertex over `⟨0⟩` lies in `C^⊗_P`: there is no inert map `⟨0⟩ ⟶ ⟨1⟩`. -/
lemma mem_fullSubcategory_of_app_eq_zero {y : Y _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 0).vertex) : y ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff y).2 fun z f _ hi hz ↦ ?_
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
  obtain ⟨i, hi, -⟩ :=
    (FinPointed.Hom.isInert_iff φ).1 (isInert_of_edge_eq_edgeMk hφ hi) 1 one_ne_zero
  rw [Subsingleton.elim (α := Fin 1) i 0, FinPointed.Hom.map_zero] at hi
  exact absurd hi zero_ne_one

/-- For the property that always holds, `C^⊗_P` is `C^⊗`. -/
@[simp]
lemma fullSubcategory_top :
    fullSubcategory q (fun _ : (fiber q (FinPointed.mk 1).vertex).obj (op ⦋0⦌) ↦ True) = ⊤ :=
  top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ _ _ _ _ _ ↦ trivial)

/-- **Uniqueness of coCartesian lifts and properties closed under equivalences**: if two
`q`-coCartesian edges with the same source lie over the same edge to `⟨1⟩`, the target of one has
a property of the objects of `C_⟨1⟩` closed under equivalences when the target of the other has
it. -/
lemma _root_.SSet.IsClosedUnderEquivalences.prop_of_isCoCartesian
    (hP : IsClosedUnderEquivalences P) {y z z' : Y _⦋0⦌}
    {f : Edge y z} {f' : Edge y z'} (hf : f.IsCoCartesian q) (hf' : f'.IsCoCartesian q)
    (h : (f.map q).edge = (f'.map q).edge) (hz : q.app _ z = (FinPointed.mk 1).vertex)
    (hz' : q.app _ z' = (FinPointed.mk 1).vertex) (hPz : P (fiber.basePoint q hz)) :
    P (fiber.basePoint q hz') := by
  obtain ⟨g, hg, -⟩ := Edge.IsCoCartesian.exists_isEquivalence (y := fiber.basePoint q hz)
    (y' := fiber.basePoint q hz') (f := f.ofEq rfl (fiber.coe_basePoint q hz).symm)
    (f' := f'.ofEq rfl (fiber.coe_basePoint q hz').symm) (hf.of_edge_eq rfl) (hf'.of_edge_eq rfl)
    h.symm
  exact isClosedUnderEquivalences_iff.1 hP g hg hPz

/-- The source of a `q`-coCartesian edge over the identity of `⟨1⟩` has a property of the objects of
`C_⟨1⟩` closed under equivalences when its target has it: the edge is an equivalence of `C_⟨1⟩`. The
map `q` is arbitrary. -/
private lemma prop_source_of_isCoCartesian_id (hP : IsClosedUnderEquivalences P) {y z : Y _⦋0⦌}
    {f : Edge y z} (hf : f.IsCoCartesian q)
    (h : (f.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge)
    (hy : q.app _ y = (FinPointed.mk 1).vertex) (hz : q.app _ z = (FinPointed.mk 1).vertex)
    (hPz : P (fiber.basePoint q hz)) : P (fiber.basePoint q hy) := by
  let f' : Edge (fiber.basePoint q hy).val (fiber.basePoint q hz).val :=
    f.ofEq (fiber.coe_basePoint q hy).symm (fiber.coe_basePoint q hz).symm
  have hf' : f'.edge = f.edge :=
    f.ofEq_edge (fiber.coe_basePoint q hy).symm (fiber.coe_basePoint q hz).symm
  have hmem : f'.edge ∈ (fiber q (FinPointed.mk 1).vertex).obj _ :=
    mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0) (by
      rw [hf', ← Edge.map_edge, h, nerve.edgeMk_id]
      -- The identity edge of a vertex is its image under `SimplexCategory.σ 0` by definition.
      rfl)
  have he : (f'.toSubcomplex _ hmem).IsEquivalence :=
    Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (hf.of_edge_eq (hf'.symm.trans (by
      rw [Edge.map_edge, Edge.toSubcomplex_edge, Subfunctor.ι_app, TypeCat.ofHom_apply])))
  exact isClosedUnderEquivalences_iff.1 hP _ he.invStruct.invStructInv.isEquivalence hPz

/-- Two composable `q`-coCartesian edges, the second ending over `⟨1⟩`, lie over the edges of
maps `φ` and `ψ` of `Fin_*`, and some `q`-coCartesian edge with the same endpoints lies over the
edge of `φ ≫ ψ`. -/
private lemma exists_isCoCartesian_comp_edgeMk [InnerFibration q] {y v z : Y _⦋0⦌}
    {f : Edge y v} {g : Edge v z} (hf : f.IsCoCartesian q) (hg : g.IsCoCartesian q)
    (hz : q.app _ z = (FinPointed.mk 1).vertex) :
    ∃ (φ : nerveEquiv (q.app _ y) ⟶ nerveEquiv (q.app _ v))
      (ψ : nerveEquiv (q.app _ v) ⟶ FinPointed.mk 1) (h : Edge y z),
      (f.map q).edge = (nerve.edgeMk φ).edge ∧ (g.map q).edge = (nerve.edgeMk ψ).edge ∧
        h.IsCoCartesian q ∧ (h.map q).edge = (nerve.edgeMk (φ ≫ ψ)).edge := by
  have hv' : q.app _ v = (nerveEquiv (q.app _ v)).vertex := (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨φ, hφ⟩ :=
    nerve.exists_edge_eq_edgeMk (f.map q) (nerveEquiv.symm_apply_apply _).symm hv'
  obtain ⟨ψ, hψ⟩ := nerve.exists_edge_eq_edgeMk (g.map q) hv' hz
  obtain ⟨h, hh, hhe⟩ := nerve.exists_isCoCartesian_edgeMk_comp hf hg hφ hψ
  exact ⟨φ, ψ, h, hφ, hψ, hh, hhe⟩

/-- `C^⊗_P` is closed under the `q`-coCartesian edges lying over inert maps. -/
lemma mem_fullSubcategory_of_isCoCartesian_of_inert [InnerFibration q] {y v : Y _⦋0⦌}
    (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌)) (f : Edge y v) (hf : f.IsCoCartesian q)
    (hi : FinPointed.inert (f.map q).edge.hom) : v ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff v).2 fun z g hg hgi hz ↦ ?_
  -- The composite of `f` and `g` is coCartesian over the composite of two inert maps.
  obtain ⟨φ, ψ, h, hφ, hψ, hh, hhe⟩ := exists_isCoCartesian_comp_edgeMk hf hg hz
  refine (mem_fullSubcategory_obj_zero_iff y).1 hy h hh ?_ hz
  rw [nerve.morphismProperty_edge_hom_iff FinPointed.inert hhe]
  exact FinPointed.inert.comp_mem _ _ ((nerve.morphismProperty_edge_hom_iff _ hφ).1 hi)
    ((nerve.morphismProperty_edge_hom_iff _ hψ).1 hgi)

/-- The identity edge of a vertex over `⟨1⟩` lies over the identity of `⟨1⟩`. -/
private lemma map_id_edge_eq_edgeMk_id {z : Y _⦋0⦌} (hz : q.app _ z = (FinPointed.mk 1).vertex) :
    ((Edge.id z).map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge := by
  rw [Edge.map_id, nerve.edgeMk_id]
  exact congrArg (fun x ↦ (Edge.id x).edge) hz

/-- The vertices of `C^⊗_P` over `⟨1⟩` have `P`, for an arbitrary property `P`: the identity of such
a vertex is a coCartesian edge over the identity of `⟨1⟩`. -/
lemma prop_of_mem_fullSubcategory [InnerFibration q] {z : Y _⦋0⦌}
    (h : z ∈ (fullSubcategory q P).obj (op ⦋0⦌)) (hz : q.app _ z = (FinPointed.mk 1).vertex) :
    P (fiber.basePoint q hz) :=
  (mem_fullSubcategory_obj_zero_iff z).1 h _ ((Edge.isEquivalence_id _).isCoCartesian q)
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert (map_id_edge_eq_edgeMk_id hz)).2
      (FinPointed.inert.id_mem _)) hz

/-- **The underlying objects of `C^⊗_P` are the objects with `P`**: for a property `P` closed
under equivalences, an object of the underlying quasicategory lies in `C^⊗_P` exactly when it has
`P`. -/
theorem mem_fullSubcategory_iff_of_isClosedUnderEquivalences [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    y.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔ P y := by
  have hy : q.app _ y.val = (FinPointed.mk 1).vertex := fiber.app_coe_obj₀ q y
  have hby : fiber.basePoint q hy = y := Subtype.ext (fiber.coe_basePoint q hy)
  refine ⟨fun h ↦ hby ▸ prop_of_mem_fullSubcategory h hy,
    fun h ↦ (mem_fullSubcategory_obj_zero_iff _).2 fun z f hf hi hz ↦ ?_⟩
  -- An inert map `⟨1⟩ ⟶ ⟨1⟩` is the identity, over which the identity of `y` is coCartesian.
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
  have hφ' : φ = 𝟙 _ := (isInert_of_edge_eq_edgeMk hφ hi).eq_id
  exact hP.prop_of_isCoCartesian ((Edge.isEquivalence_id _).isCoCartesian q) hf
    ((map_id_edge_eq_edgeMk_id hy).trans (by rw [hφ, hφ'])) hy hz (by rw [hby]; exact h)

variable (q P) in
/-- Membership in `C^⊗_P` is a property of the objects of `C_⟨1⟩` closed under equivalences, for
an arbitrary property `P`: an equivalence is a coCartesian edge over the identity of `⟨1⟩`. -/
lemma isClosedUnderEquivalences_mem_fullSubcategory [InnerFibration q] :
    IsClosedUnderEquivalences (X := (fiber q (FinPointed.mk 1).vertex : SSet)) fun x ↦
      x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine isClosedUnderEquivalences_iff.2 fun x y e he hx ↦ ?_
  have hid : ((e.map (fiber q _).ι).map q).edge =
      (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge := by
    rw [e.map_map_edge_of_comp_eq (fiber.ι_comp q _), Edge.map_edge, const_app_one,
      nerve.edgeMk_id, Edge.id_edge]
  have hy := mem_fullSubcategory_of_isCoCartesian_of_inert (P := P)
    (by rwa [Subfunctor.ι_app, TypeCat.ofHom_apply]) (e.map (fiber q _).ι)
    ((he.map _).isCoCartesian q)
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hid).2 (FinPointed.inert.id_mem _))
  rwa [Subfunctor.ι_app, TypeCat.ofHom_apply] at hy

variable (q P) in
/-- `C^⊗_P` only depends on the objects of `C_⟨1⟩` which it contains. As membership is closed under
equivalences, this reduces statements about `C^⊗_P` to properties closed under equivalences. -/
lemma fullSubcategory_mem_fullSubcategory [InnerFibration q] :
    fullSubcategory q (fun x ↦ x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌)) =
      fullSubcategory q P := by
  rw [fullSubcategory_eq_fullEnhancedSubcategory, fullSubcategory_eq_fullEnhancedSubcategory q P]
  congr 1
  funext y
  refine propext ⟨fun h z f hf hi hz ↦ ?_, fun h z f hf hi _ ↦ ?_⟩
  · have hzP := h f hf hi hz
    rw [fiber.coe_basePoint, ← fullSubcategory_eq_fullEnhancedSubcategory] at hzP
    exact prop_of_mem_fullSubcategory hzP hz
  · rw [fiber.coe_basePoint, ← fullSubcategory_eq_fullEnhancedSubcategory]
    exact mem_fullSubcategory_of_isCoCartesian_of_inert
      ((mem_fullSubcategory_obj_zero_iff y).2 h) f hf hi

variable (q P) in
/-- **The underlying quasicategory of `C^⊗_P` is the full subcategory of `C_⟨1⟩` on `P`**: for a
property `P` closed under equivalences, the fiber over `⟨1⟩` of the restriction of `q` to `C^⊗_P`
is the full enhanced subcategory of the fiber of `q` over `⟨1⟩` on `P`. -/
noncomputable def fiberFullSubcategoryIso [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) :
    (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet) ≅
      ((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P : SSet) where
  hom := Subcomplex.lift (fiber.map (fullSubcategory q P).ι rfl _)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦
      (mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP _).1 (by
        rw [fiber.coe_map_app]
        exact y.val.property))
  inv := fiber.lift (Subcomplex.lift (B := fullSubcategory q P)
    (((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P).ι ≫
      (fiber q (FinPointed.mk 1).vertex).ι)
    (by
      rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
      intro x
      have h : x.val.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) :=
        (mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP x.val).2
          ((mem_fullEnhancedSubcategory_obj_zero_iff P _).1 x.property)
      exact (mem_fullSubcategory_obj_zero_iff _).1 h))
    ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ q) (Subcomplex.lift_ι _ _)).trans ?_
      rw [Category.assoc, fiber.ι_comp, comp_const])
  hom_inv_id := by
    rw [← cancel_mono (fiber _ _).ι, ← cancel_mono (fullSubcategory q P).ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (fiber q _).ι]
    simp

@[reassoc (attr := simp)]
lemma fiberFullSubcategoryIso_hom_ι [InnerFibration q] (hP : IsClosedUnderEquivalences P) :
    (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ =
      fiber.map (fullSubcategory q P).ι rfl _ := by
  dsimp only [fiberFullSubcategoryIso]
  exact Subcomplex.lift_ι _ _

/-- The inverse of `SSet.SymmetricMonoidal.fiberFullSubcategoryIso` is the inclusion of the full
subcategory of `C_⟨1⟩` on `P`. -/
@[reassoc (attr := simp)]
lemma fiberFullSubcategoryIso_inv_ι [InnerFibration q] (hP : IsClosedUnderEquivalences P) :
    (fiberFullSubcategoryIso q P hP).inv ≫ (fiber _ _).ι ≫ (fullSubcategory q P).ι =
      Subcomplex.ι _ ≫ (fiber q _).ι := by
  simp [fiberFullSubcategoryIso]

/-! ### Closure under the tensor product -/

variable (q P) in
/-- **`P` is closed under the tensor product**: the target of every `q`-coCartesian edge over an
active map to `⟨1⟩` with source in `C^⊗_P` has `P`. For an arbitrary `P`, only the tuples in `C^⊗_P`
are tested: those all of whose inert images, for every choice of coCartesian edges, have `P`.

When `q` is symmetric monoidal and `P` is closed under equivalences, a tuple lies in `C^⊗_P` exactly
when its components have `P`. The cases of the active maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` then say that
the unit has `P` and that the tensor product of two objects with `P` has `P`, and they imply the
others (`SSet.SymmetricMonoidal.isTensorClosed_of_unit_of_tensor`). -/
def IsTensorClosed : Prop :=
  ∀ ⦃y z : Y _⦋0⦌⦄, y ∈ (fullSubcategory q P).obj (op ⦋0⦌) → ∀ f : Edge y z, f.IsCoCartesian q →
    FinPointed.active (f.map q).edge.hom →
      ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz)

/-- `P` is closed under the tensor product exactly when the target of every `q`-coCartesian edge
over an active map to `⟨1⟩` with source in `C^⊗_P` has `P`. -/
lemma isTensorClosed_iff : IsTensorClosed q P ↔
    ∀ ⦃y z : Y _⦋0⦌⦄, y ∈ (fullSubcategory q P).obj (op ⦋0⦌) → ∀ f : Edge y z,
      f.IsCoCartesian q → FinPointed.active (f.map q).edge.hom →
        ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz) :=
  Iff.rfl

/-- If `P` is closed under the tensor product, so is membership in `C^⊗_P`. -/
lemma IsTensorClosed.isTensorClosed_mem_fullSubcategory [InnerFibration q]
    (hT : IsTensorClosed q P) :
    IsTensorClosed q fun x ↦ x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine isTensorClosed_iff.2 fun y z hy f hf ha hz ↦ ?_
  rw [fullSubcategory_mem_fullSubcategory] at hy
  rw [fiber.coe_basePoint]
  refine (mem_fullSubcategory_obj_zero_iff z).2 fun w g hg hi hw ↦ ?_
  obtain ⟨φ, ψ, h, hφ, hψ, hh, hhe⟩ := exists_isCoCartesian_comp_edgeMk hf hg hw
  -- An inert map `⟨1⟩ ⟶ ⟨1⟩` is the identity, so it is active.
  obtain ⟨ψ', hψ'⟩ := nerve.exists_edge_eq_edgeMk (g.map q) hz hw
  have hga : FinPointed.active (g.map q).edge.hom := by
    rw [nerve.morphismProperty_edge_hom_iff FinPointed.active hψ',
      (isInert_of_edge_eq_edgeMk hψ' hi).eq_id]
    exact FinPointed.active.id_mem _
  refine isTensorClosed_iff.1 hT hy h hh ?_ hw
  rw [nerve.morphismProperty_edge_hom_iff FinPointed.active hhe]
  exact FinPointed.active.comp_mem _ _ ((nerve.morphismProperty_edge_hom_iff _ hφ).1 ha)
    ((nerve.morphismProperty_edge_hom_iff _ hψ).1 hga)

/-- The target over `⟨1⟩` of a `q`-coCartesian edge over `φ` with source in `C^⊗_P` has `P` as soon
as the targets of the `q`-coCartesian edges over the active part of the inert-active factorization
of `φ` with source in `C^⊗_P` have it: the composite of coCartesian edges over the inert part and
over the active part is a coCartesian edge over `φ`. -/
private lemma prop_of_isCoCartesian_of_active [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) {a : FinPointed.{u}} {φ : a ⟶ FinPointed.mk 1}
    {y z : Y _⦋0⦌} (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌)) (hya : q.app _ y = a.vertex)
    {h : Edge y z} (hh : h.IsCoCartesian q) (hhe : (h.map q).edge = (nerve.edgeMk φ).edge)
    (hz : q.app _ z = (FinPointed.mk 1).vertex)
    (hp : ∀ ⦃v u : Y _⦋0⦌⦄, v ∈ (fullSubcategory q P).obj (op ⦋0⦌) →
      q.app _ v = (FinPointed.inertActiveFactorizationData φ).Z.vertex → ∀ k : Edge v u,
        k.IsCoCartesian q →
          (k.map q).edge = (nerve.edgeMk (FinPointed.inertActiveFactorizationData φ).p).edge →
            ∀ hu : q.app _ u = (FinPointed.mk 1).vertex, P (fiber.basePoint q hu)) :
    P (fiber.basePoint q hz) := by
  let F := FinPointed.inertActiveFactorizationData φ
  obtain ⟨v, k₁, hk₁, hk₁e, hv⟩ := nerve.exists_isCoCartesian_lift_edgeMk hya F.i
  have hvP := mem_fullSubcategory_of_isCoCartesian_of_inert hy k₁ hk₁
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hk₁e).2 F.hi)
  obtain ⟨u, k₂, hk₂, hk₂e, hu⟩ := nerve.exists_isCoCartesian_lift_edgeMk hv F.p
  obtain ⟨h', hh', hh'e⟩ := nerve.exists_isCoCartesian_edgeMk_comp hk₁ hk₂ hk₁e hk₂e
  exact hP.prop_of_isCoCartesian hh' hh (by rw [hh'e, hhe, F.fac]) hu hz (hp hvP hv k₂ hk₂ hk₂e hu)

/-- The active map `⟨n⟩ ⟶ ⟨2⟩` sending `1` to `1` and every other element of `⟨n⟩` other than the
basepoint to `2`. -/
private def splitOne (n : FinPointed.{u}) : n ⟶ FinPointed.mk 2 :=
  ⟨fun j ↦ if j = 0 then 0 else if j = 1 then 1 else 2, by simp⟩

private lemma isActive_splitOne (n : FinPointed.{u}) : (splitOne n).IsActive := by
  rw [FinPointed.Hom.isActive_iff]
  intro j hj
  simp only [splitOne] at hj
  split_ifs at hj with h₀ h₁ <;> simp_all

/-- For `n ≥ 2`, every inert map `⟨2⟩ ⟶ ⟨1⟩` composed with `splitOne` sends an element of `⟨n⟩`
other than the basepoint to the basepoint. -/
private lemma exists_splitOne_comp_eq_zero (k : ℕ) (ψ : FinPointed.mk 2 ⟶ FinPointed.mk 1)
    (hψ : ψ.IsInert) :
    ∃ i : Fin (FinPointed.mk (k + 2)).len, (splitOne _ ≫ ψ).toFun i.succ = 0 := by
  -- `ψ` sends `1` or `2` to the basepoint: `1` has a single preimage.
  have h : ψ.toFun 1 = 0 ∨ ψ.toFun 2 = 0 := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    have h₁' : ψ.toFun 1 = 1 := Fin.eq_one_of_ne_zero _ h₁
    have h₂' : ψ.toFun 2 = 1 := Fin.eq_one_of_ne_zero _ h₂
    exact absurd (((FinPointed.Hom.isInert_iff ψ).1 hψ 1 one_ne_zero).unique h₁' h₂') (by decide)
  obtain h | h := h
  · exact ⟨0, by simpa [splitOne] using h⟩
  · refine ⟨⟨1, by simp⟩, ?_⟩
    simpa [splitOne, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 2 + 1 by omega),
      -Fin.val_eq_zero_iff] using h

variable (q P) in
/-- The target of every `q`-coCartesian edge over the fold map `⟨N⟩ ⟶ ⟨1⟩` with source in `C^⊗_P`
has `P`. -/
private def FoldClosed (N : ℕ) : Prop :=
  ∀ ⦃y z : Y _⦋0⦌⦄, y ∈ (fullSubcategory q P).obj (op ⦋0⦌) →
    q.app _ y = (FinPointed.mk N).vertex → ∀ f : Edge y z, f.IsCoCartesian q →
      (f.map q).edge = (nerve.edgeMk (FinPointed.fold (.mk N))).edge →
        ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz)

/-- The inductive step: if the fold maps of arity less than `k + 3` preserve `P`, the target of a
`q`-coCartesian edge over `splitOne` with source in `C^⊗_P` lies in `C^⊗_P`. Its images under
the inert maps out of `⟨2⟩` are images of the source under inert maps followed by fold maps of
smaller arity. -/
private lemma mem_fullSubcategory_of_splitOne [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) {k : ℕ} (ih : ∀ N < k + 3, FoldClosed q P N) {y w : Y _⦋0⦌}
    (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌))
    (hyN : q.app _ y = (FinPointed.mk (k + 3)).vertex) {g : Edge y w} (hg : g.IsCoCartesian q)
    (hge : (g.map q).edge = (nerve.edgeMk (splitOne (.mk (k + 3)))).edge)
    (hw : q.app _ w = (FinPointed.mk 2).vertex) :
    w ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff w).2 fun z' g' hg' hi hz' ↦ ?_
  obtain ⟨ψ, hψ⟩ := nerve.exists_edge_eq_edgeMk (g'.map q) hw hz'
  have hψi : ψ.IsInert := isInert_of_edge_eq_edgeMk hψ hi
  obtain ⟨h, hh, hhe⟩ := nerve.exists_isCoCartesian_edgeMk_comp hg hg' hge hψ
  -- Factor the composite as an inert map followed by a fold map of smaller arity.
  refine prop_of_isCoCartesian_of_active hP hy hyN hh hhe hz' fun v u hvP hv k₂ hk₂ hk₂e hu ↦ ?_
  let F := FinPointed.inertActiveFactorizationData (splitOne (.mk (k + 3)) ≫ ψ)
  obtain ⟨i, hi0⟩ := exists_splitOne_comp_eq_zero (k + 1) ψ hψi
  have hlt : F.Z.len < k + 3 := ((FinPointed.inert_iff _).1 F.hi).len_lt (i := i)
    ((FinPointed.Hom.isActive_iff _).1 ((FinPointed.active_iff _).1 F.hp) _ (by
      rw [← FinPointed.comp_toFun, F.fac]
      exact hi0))
  have hfold : F.p = FinPointed.fold F.Z :=
    FinPointed.eq_fold_of_isActive F.p ((FinPointed.active_iff _).1 F.hp)
  exact ih F.Z.len hlt hvP hv k₂ hk₂ (hk₂e.trans (by rw [hfold])) hu

/-- **Closure under the tensor product from the unit and the binary tensor product**: if the
targets of the `q`-coCartesian edges over the active maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` with source
in `C^⊗_P` have `P`, then so do those over every active map. -/
theorem isTensorClosed_of_unit_of_tensor [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P)
    (unit : ∀ ⦃y z : Y _⦋0⦌⦄, q.app _ y = (FinPointed.mk 0).vertex → ∀ f : Edge y z,
      f.IsCoCartesian q → (f.map q).edge = (nerve.edgeMk (FinPointed.fold (.mk 0))).edge →
        ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz))
    (tensor : ∀ ⦃y z : Y _⦋0⦌⦄, y ∈ (fullSubcategory q P).obj (op ⦋0⦌) →
      q.app _ y = (FinPointed.mk 2).vertex → ∀ f : Edge y z, f.IsCoCartesian q →
        (f.map q).edge = (nerve.edgeMk (FinPointed.fold (.mk 2))).edge →
          ∀ hz : q.app _ z = (FinPointed.mk 1).vertex, P (fiber.basePoint q hz)) :
    IsTensorClosed q P := by
  -- The statement for the fold map `⟨N⟩ ⟶ ⟨1⟩`, by strong induction on `N`.
  have key (N : ℕ) : FoldClosed q P N := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro y z hy hyN f hf hfe hz
    match N, ih, hyN, hfe with
    | 0, _, hyN, hfe => exact unit hyN f hf hfe hz
    | 1, _, _, hfe =>
      refine (mem_fullSubcategory_obj_zero_iff y).1 hy f hf ?_ hz
      rw [nerve.morphismProperty_edge_hom_iff FinPointed.inert hfe, FinPointed.fold_one]
      exact FinPointed.inert.id_mem _
    | 2, _, hyN, hfe => exact tensor hy hyN f hf hfe hz
    | k + 3, ih, hyN, hfe =>
      -- `⟨k + 3⟩ ⟶ ⟨1⟩` is the active map `splitOne` to `⟨2⟩` followed by the fold map of `⟨2⟩`.
      obtain ⟨w, g, hg, hge, hw⟩ := nerve.exists_isCoCartesian_lift_edgeMk hyN (splitOne _)
      have hwP := mem_fullSubcategory_of_splitOne hP ih hy hyN hg hge hw
      obtain ⟨u, k₂, hk₂, hk₂e, hu⟩ :=
        nerve.exists_isCoCartesian_lift_edgeMk hw (FinPointed.fold (.mk 2))
      have hPu := tensor hwP hw k₂ hk₂ hk₂e hu
      obtain ⟨h, hh, hhe⟩ := nerve.exists_isCoCartesian_edgeMk_comp hg hk₂ hge hk₂e
      refine hP.prop_of_isCoCartesian hh hf ?_ hu hz hPu
      rw [hhe, hfe, FinPointed.eq_fold_of_isActive (splitOne _ ≫ FinPointed.fold _)
        ((FinPointed.active_iff _).1 (FinPointed.active.comp_mem _ _
          ((FinPointed.active_iff _).2 (isActive_splitOne _))
          ((FinPointed.active_iff _).2 (FinPointed.isActive_fold _))))]
  -- Every active map to `⟨1⟩` is a fold map.
  refine isTensorClosed_iff.2 fun y z hy f hf ha hz ↦ ?_
  have hy' : q.app _ y = (FinPointed.mk (nerveEquiv (q.app _ y)).len).vertex :=
    (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy' hz
  refine key _ hy hy' f hf (hφ.trans ?_) hz
  rw [FinPointed.eq_fold_of_isActive φ (isActive_of_edge_eq_edgeMk hφ ha)]

/-! ### The symmetric monoidal structure of the full subcategory -/

/-- The inclusion of `C^⊗_P` is an inner fibration. -/
instance innerFibration_fullSubcategory_ι : InnerFibration (fullSubcategory q P).ι :=
  inferInstanceAs (InnerFibration (Y.fullEnhancedSubcategory _).ι)

/-- The inclusion of `C^⊗_P` is fully faithful. -/
instance isFullyFaithful_fullSubcategory_ι : IsFullyFaithful (fullSubcategory q P).ι :=
  inferInstanceAs (IsFullyFaithful (Y.fullEnhancedSubcategory _).ι)

/-- The restriction of an inner fibration `q` to `C^⊗_P` is an inner fibration. -/
instance innerFibration_fullSubcategory_ι_comp [InnerFibration q] :
    InnerFibration ((fullSubcategory q P).ι ≫ q) where
  mem := innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations q)

/-- **`C^⊗_P` is closed under coCartesian edges** when `P` is closed under the tensor product:
factor the image of a coCartesian edge followed by a coCartesian edge over an inert map to `⟨1⟩`
as an inert map followed by an active one. -/
theorem IsTensorClosed.mem_of_isCoCartesian [CoCartesianFibration q]
    (hT : IsTensorClosed q P) {y v : Y _⦋0⦌} (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌))
    (f : Edge y v) (hf : f.IsCoCartesian q) : v ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  -- Replace `P` by membership in `C^⊗_P`, which is closed under equivalences.
  rw [← fullSubcategory_mem_fullSubcategory] at hy ⊢
  refine (mem_fullSubcategory_obj_zero_iff v).2 fun z g hg _ hz ↦ ?_
  obtain ⟨φ, ψ, h, -, -, hh, hhe⟩ := exists_isCoCartesian_comp_edgeMk hf hg hz
  exact prop_of_isCoCartesian_of_active (isClosedUnderEquivalences_mem_fullSubcategory q P) hy
    (nerveEquiv.symm_apply_apply _).symm hh hhe hz
    fun _ _ hw _ k hk hke hu ↦ isTensorClosed_iff.1 hT.isTensorClosed_mem_fullSubcategory hw k hk
      ((nerve.morphismProperty_edge_hom_iff FinPointed.active hke).2
        (FinPointed.inertActiveFactorizationData (φ ≫ ψ)).hp) hu

/-- Inert maps have coCartesian lifts along the restriction of `q` to `C^⊗_P`, for an arbitrary
property `P`: `C^⊗_P` contains the targets of the `q`-coCartesian edges over inert maps starting at
its vertices. -/
instance hasInertCoCartesianLifts_fullSubcategory_ι_comp [InnerFibration q]
    [HasInertCoCartesianLifts q] : HasInertCoCartesianLifts ((fullSubcategory q P).ι ≫ q) where
  exists_isCoCartesian_lift_of_inert {x _} e he := by
    obtain ⟨z, g, hg, hge⟩ := HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert (p := q)
      (x := x.val) e he
    obtain ⟨y, f, hf, hfe⟩ := hg.exists_lift_fullEnhancedSubcategory
      ((mem_fullSubcategory_obj_zero_iff _).1
        (mem_fullSubcategory_of_isCoCartesian_of_inert x.property g hg (by rwa [hge])))
    exact ⟨y, f, hf, (congrArg (q.app _) hfe).trans hge⟩

/-- **The restriction of `q` to `C^⊗_P` is a coCartesian fibration** when `P` is closed under the
tensor product. -/
theorem IsTensorClosed.coCartesianFibration [CoCartesianFibration q] (hT : IsTensorClosed q P) :
    CoCartesianFibration ((fullSubcategory q P).ι ≫ q) where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨z, g, hg, hge⟩ :=
      CoCartesianFibration.exists_isCoCartesian_lift (p := q) (x := x.val) e
    obtain ⟨y, f, hf, hfe⟩ := hg.exists_lift_fullEnhancedSubcategory
      ((mem_fullSubcategory_obj_zero_iff _).1 (hT.mem_of_isCoCartesian x.property g hg))
    exact ⟨y, f, hf, (congrArg (q.app _) hfe).trans hge⟩

/-- **The coCartesian edges of `C^⊗_P` are the `q`-coCartesian edges** between its vertices, when
`P` is closed under the tensor product. -/
theorem IsTensorClosed.isCoCartesian_iff [CoCartesianFibration q] (hT : IsTensorClosed q P)
    {x y : (fullSubcategory q P : SSet) _⦋0⦌} (f : Edge x y) :
    f.IsCoCartesian ((fullSubcategory q P).ι ≫ q) ↔
      (f.map (fullSubcategory q P).ι).IsCoCartesian q :=
  ⟨fun hf ↦ by
      obtain ⟨_, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q)
        (x := x.val) (f.map ((fullSubcategory q P).ι ≫ q))
      exact hf.map_fullEnhancedSubcategory_ι hg ((mem_fullSubcategory_obj_zero_iff _).1
        (hT.mem_of_isCoCartesian x.property g hg)) hge,
    Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι⟩

variable (q P) in
/-- **The inclusion of `C^⊗_P` as a map of `∞`-operads**, for an arbitrary property `P`: a map over
`N(Fin_*)` preserving the coCartesian edges over inert maps, since `C^⊗_P` contains the targets of
the `q`-coCartesian edges over inert maps starting at its vertices. The map `q` can be an
`∞`-operad or a coCartesian fibration: only the lifts of inert maps are used. When `q` is a
symmetric monoidal quasicategory and `P` is closed under the tensor product, `C^⊗_P` is symmetric
monoidal and this is a lax symmetric monoidal functor. -/
def fullSubcategoryInclusion [InnerFibration q] [HasInertCoCartesianLifts q] :
    InfinityOperad.Hom ((fullSubcategory q P).ι ≫ q) q where
  hom := (fullSubcategory q P).ι
  hom_comp := rfl
  isCoCartesian_map {x _} f hf hi := by
    obtain ⟨_, g, hg, hge⟩ := HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert (p := q)
      (x := x.val) (f.map ((fullSubcategory q P).ι ≫ q)) hi
    exact hf.map_fullEnhancedSubcategory_ι hg ((mem_fullSubcategory_obj_zero_iff _).1
      (mem_fullSubcategory_of_isCoCartesian_of_inert x.property g hg (by rwa [hge]))) hge

variable (q P) in
@[simp]
lemma fullSubcategoryInclusion_hom [InnerFibration q] [HasInertCoCartesianLifts q] :
    (fullSubcategoryInclusion q P).hom = (fullSubcategory q P).ι :=
  (rfl)

variable (q P) in
/-- On the underlying quasicategories, the inclusion of `C^⊗_P` is the map of fibers over `⟨1⟩`
induced by the inclusion of the full subcomplex. -/
lemma fullSubcategoryInclusion_underlying [InnerFibration q] [HasInertCoCartesianLifts q] :
    (fullSubcategoryInclusion q P).underlying = fiber.map (fullSubcategory q P).ι rfl _ :=
  (rfl)

instance mono_fullSubcategoryInclusion_hom [InnerFibration q] [HasInertCoCartesianLifts q] :
    Mono (fullSubcategoryInclusion q P).hom := by
  rw [fullSubcategoryInclusion_hom]
  infer_instance

/-- **The inclusion of `C^⊗_P` is a symmetric monoidal functor** when `P` is closed under the
tensor product. -/
def IsTensorClosed.inclusion [CoCartesianFibration q] (hT : IsTensorClosed q P) :
    SymmetricMonoidalFunctor ((fullSubcategory q P).ι ≫ q) q where
  hom := (fullSubcategory q P).ι
  hom_comp := rfl
  isCoCartesian_map f hf := (hT.isCoCartesian_iff f).1 hf

@[simp]
lemma IsTensorClosed.inclusion_hom [CoCartesianFibration q] (hT : IsTensorClosed q P) :
    hT.inclusion.hom = (fullSubcategory q P).ι :=
  (rfl)

@[simp]
lemma IsTensorClosed.toOperadHom_inclusion [CoCartesianFibration q] (hT : IsTensorClosed q P) :
    hT.inclusion.toOperadHom = fullSubcategoryInclusion q P :=
  InfinityOperad.Hom.ext (by simp)

/-! ### The Segal condition -/

section Segal

open MonoidalCategory CartesianMonoidalCategory Limits CoCartesianTransport

variable {n : FinPointed.{u}}

/-- A vertex over `⟨n⟩` lies in the full subcomplex `C^⊗_P` exactly when each of its
images under the chosen inert transports belongs to `P`. -/
theorem mem_fullSubcategory_iff_forall_transport
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)))
    (x : (fiber q n.vertex : SSet) _⦋0⦌) :
    x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔ ∀ i, P ((T i).functor.app _ x) := by
  refine ⟨fun h i ↦ ?_, fun h ↦
    (mem_fullSubcategory_obj_zero_iff _).2 fun z f hf hi hz ↦ ?_⟩
  · obtain ⟨g, hg, hge, -⟩ := (T i).exists_isCoCartesian x
    have hp := (mem_fullSubcategory_obj_zero_iff _).1 h g hg
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hge).2
        ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ i)))
      (fiber.app_coe_obj₀ q ((T i).functor.app _ x))
    convert hp using 1
    exact Subtype.ext (by simp)
  · obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) (fiber.app_coe_obj₀ q x) hz
    obtain ⟨i, hρ⟩ := (isInert_of_edge_eq_edgeMk hφ hi).exists_eq_ρ
    obtain ⟨g, hg, hge, -⟩ := (T i).exists_isCoCartesian x
    have he : (g.map q).edge = (f.map q).edge := by rw [hge, hφ, hρ]
    apply hP.prop_of_isCoCartesian hg hf he
      (fiber.app_coe_obj₀ q ((T i).functor.app _ x)) hz
    convert h i using 1
    exact Subtype.ext (by simp)

/-- `piFunctor_π` for the transports along the inert projections, whose target fibres are all the
fibre over `⟨1⟩`, so that the product is that of a constant family. -/
@[reassoc]
private lemma piFunctor_projectionTransport_π
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) (i : Fin n.len) :
    piFunctor T ≫ Pi.π (fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)) i =
      (T i).functor :=
  piFunctor_π T i

private lemma fiberSegalPreimage_eq
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    Subfunctor.preimage (fullSubcategory q P) (fiber q n.vertex).ι =
      (fiber q n.vertex : SSet).fullEnhancedSubcategory
        (fun x : (fiber q n.vertex).obj (op ⦋0⦌) ↦ ∀ i : Fin n.len,
          P ((Pi.π (fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _
            ((piFunctor T).app _ x))) := by
  rw [← Subcomplex.preimage_eq_subfunctor_preimage, fullSubcategory_eq_fullEnhancedSubcategory,
    preimage_fullEnhancedSubcategory]
  congr 1
  funext x
  exact propext ((mem_fullSubcategory_obj_zero_iff x.val).symm.trans
    ((mem_fullSubcategory_iff_forall_transport hP T x).trans (forall_congr' fun i ↦ by
      rw [← NatTrans.comp_app_apply, piFunctor_projectionTransport_π])))

/-- The source fibre of the restricted Segal map, identified with the full subcategory
of the ambient fibre on the preimage of the product predicate. -/
private noncomputable def fiberSegalSubcategoryIso
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    (fiber ((fullSubcategory q P).ι ≫ q) n.vertex : SSet) ≅
      ((fiber q n.vertex : SSet).fullEnhancedSubcategory
        (fun x : (fiber q n.vertex).obj (op ⦋0⦌) ↦ ∀ i : Fin n.len,
          P ((Pi.π (fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _
            ((piFunctor T).app _ x))) : SSet) :=
  ((fiber.isPullback_map (fullSubcategory q P).ι rfl n.vertex).flip.isoIsPullback _ _
    (Subfunctor.isPullback_fromPreimage (fullSubcategory q P) (fiber q n.vertex).ι)).trans
      (Subcomplex.eqToIso (fiberSegalPreimage_eq hP T))

@[reassoc (attr := simp)]
private lemma fiberSegalSubcategoryIso_hom_ι
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    (fiberSegalSubcategoryIso hP T).hom ≫ Subcomplex.ι _ =
      fiber.map (fullSubcategory q P).ι rfl n.vertex := by
  rw [fiberSegalSubcategoryIso, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι]
  exact IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The target of an inert transport starting in the full subcategory lies in it. -/
private lemma mem_fullSubcategory_transport_target [InnerFibration q]
    (i : Fin n.len) (T : CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)))
    (x : (fiber q n.vertex : SSet) _⦋0⦌)
    (hx : x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌)) :
    (T.functor.app _ x).val ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  obtain ⟨g, hg, hge, -⟩ := T.exists_isCoCartesian x
  exact mem_fullSubcategory_of_isCoCartesian_of_inert hx g hg
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hge).2
      ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ i)))

/-- The coCartesian homotopy of an inert transport restricts to the full subcomplex,
since both of its endpoint maps take their vertices in the subcomplex. -/
private lemma range_projectionTransport_homotopy_le [InnerFibration q]
    (i : Fin n.len) (T : CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    Subcomplex.range (fiber.map (q' := q) (fullSubcategory q P).ι rfl n.vertex ▷ Δ[1] ≫
      T.homotopy) ≤ fullSubcategory q P := by
  rw [fullSubcategory_eq_fullEnhancedSubcategory, range_cylinder_le_fullEnhancedSubcategory_iff,
    ← fullSubcategory_eq_fullEnhancedSubcategory, ι₀_comp_assoc, ι₁_comp_assoc, T.ι₀_homotopy,
    T.ι₁_homotopy]
  refine ⟨(range_le_fullSubcategory_iff_forall_mem _).2 fun x ↦ ?_,
    (range_le_fullSubcategory_iff_forall_mem _).2 fun x ↦ ?_⟩
  · rw [NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply, fiber.coe_map_app]
    exact x.val.property
  · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]
    refine mem_fullSubcategory_transport_target i T _ ?_
    rw [fiber.coe_map_app]
    exact x.val.property

/-- Restriction of an inert transport to the full subcomplex `C^⊗_P`. -/
private noncomputable def restrictProjectionTransport [InnerFibration q]
    (i : Fin n.len) (T : CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    CoCartesianTransport ((fullSubcategory q P).ι ≫ q) (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)) := by
  let A := fullSubcategory q P
  let r := A.ι ≫ q
  let j := fiber.map (q' := q) A.ι rfl n.vertex
  let h := j ▷ Δ[1] ≫ T.homotopy
  let k := Subcomplex.lift h (range_projectionTransport_homotopy_le (P := P) i T)
  have hk : k ≫ A.ι = h := Subcomplex.lift_ι _ _
  have hb : k ≫ r = snd _ _ ≫ yonedaEquiv.symm (nerve.edgeMk (FinPointed.ρ i)).edge := by
    dsimp only [r]
    rw [← Category.assoc, hk, Category.assoc, T.homotopy_comp, whiskerRight_snd_assoc]
  let F := fiber.lift (ι₁ ≫ k) r (FinPointed.mk 1).vertex (by
    rw [Category.assoc, hb, ι₁_snd_assoc, const_comp]
    exact congrArg const (Edge.yonedaEquiv_symm_edge_app_one _))
  refine ⟨F, k, ?_, (fiber.lift_ι _ _ _ _).symm, hb, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, hk]
    dsimp only [h]
    rw [ι₀_comp_assoc, T.ι₀_homotopy]
    exact fiber.map_ι A.ι rfl _
  · intro x
    have hx : ((Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ k))).map A.ι).IsCoCartesian q := by
      refine (T.isCoCartesian (j.app _ x)).of_edge_eq ?_
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, hk]
      dsimp only [h]
      rw [← Category.assoc, lift_whiskerRight]
      simp [const_comp]
    exact Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι hx

private lemma restrictProjectionTransport_functor_comp [InnerFibration q]
    (i : Fin n.len) (T : CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    (restrictProjectionTransport (P := P) i T).functor ≫
      fiber.map (fullSubcategory q P).ι rfl (FinPointed.mk 1).vertex =
      fiber.map (fullSubcategory q P).ι rfl n.vertex ≫ T.functor := by
  rw [← cancel_mono (fiber q (FinPointed.mk 1).vertex).ι, Category.assoc, fiber.map_ι]
  rw [← Category.assoc, ← (restrictProjectionTransport (P := P) i T).ι₁_homotopy,
    Category.assoc]
  rw [restrictProjectionTransport]
  dsimp only
  rw [Subcomplex.lift_ι, ι₁_comp_assoc, T.ι₁_homotopy, Category.assoc]

/-- The product of the inclusions of the restricted colour fibres has as range the tuples
satisfying `P` coordinatewise. -/
private lemma range_piMap_fiberMap [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (n : FinPointed.{u}) :
    Subcomplex.range (Limits.Pi.map (fun _ : Fin n.len ↦ fiber.map (q' := q)
      (fullSubcategory q P).ι rfl (FinPointed.mk 1).vertex)) =
    (∏ᶜ fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)).fullEnhancedSubcategory
      (fun x ↦ ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦
        (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _ x)) := by
  have : Mono (fiber.map (q' := q) (fullSubcategory q P).ι rfl (FinPointed.mk 1).vertex) :=
    mono_of_mono_fac (fiber.map_ι _ rfl _)
  refine range_eq_fullEnhancedSubcategory_of_lift _ _ (fun x i ↦ ?_)
    (Limits.Pi.lift fun i ↦ fullEnhancedSubcategory.map
      (Pi.π (fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)) i) (fun _ hx ↦ hx i) ≫
      (fiberFullSubcategoryIso q P hP).inv) (Pi.hom_ext _ _ fun i ↦ ?_)
  · rw [← NatTrans.comp_app_apply, Pi.map_π, NatTrans.comp_app_apply]
    refine (mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP _).1 ?_
    rw [fiber.coe_map_app]
    exact ((Pi.π (fun _ : Fin n.len ↦ (fiber ((fullSubcategory q P).ι ≫ q)
      (FinPointed.mk 1).vertex : SSet)) i).app _ x).val.property
  · rw [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Category.assoc,
      ← fiberFullSubcategoryIso_hom_ι hP, Iso.inv_hom_id_assoc]
    exact fullEnhancedSubcategory.map_ι _ _

/-- The product of the restricted colour fibres is the full subcategory of the product of
the ambient colour fibres on tuples satisfying `P` coordinatewise. -/
private noncomputable def fiberPiSubcategoryIso [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (n : FinPointed.{u}) :
    (∏ᶜ fun _ : Fin n.len ↦
      (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet)) ≅
    ((∏ᶜ fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)).fullEnhancedSubcategory
      (fun x ↦ ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦
        (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _ x)) : SSet) :=
  have : Mono (fiber.map (q' := q) (fullSubcategory q P).ι rfl (FinPointed.mk 1).vertex) :=
    mono_of_mono_fac (fiber.map_ι _ rfl _)
  Subcomplex.isoOfRangeEq (Limits.Pi.map fun _ ↦ fiber.map (fullSubcategory q P).ι rfl _)
    (Subcomplex.ι _) ((range_piMap_fiberMap hP n).trans (Subfunctor.range_ι _).symm)

@[reassoc (attr := simp)]
private lemma fiberPiSubcategoryIso_hom_ι [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (n : FinPointed.{u}) :
    (fiberPiSubcategoryIso hP n).hom ≫ Subcomplex.ι _ =
      Limits.Pi.map (fun _ : Fin n.len ↦ fiber.map (q' := q) (fullSubcategory q P).ι rfl
        (FinPointed.mk 1).vertex) := by
  rw [fiberPiSubcategoryIso, Subcomplex.isoOfRangeEq_hom_comp]

/-- The product of the restricted transports commutes with the inclusions of the fibres. -/
private lemma piFunctor_restrictProjectionTransport_comp [InnerFibration q]
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    piFunctor (fun i ↦ restrictProjectionTransport (P := P) i (T i)) ≫
        Limits.Pi.map (fun _ : Fin n.len ↦ fiber.map (q' := q) (fullSubcategory q P).ι rfl
          (FinPointed.mk 1).vertex) =
      fiber.map (fullSubcategory q P).ι rfl n.vertex ≫ piFunctor T := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.map_π, piFunctor_projectionTransport_π_assoc, Category.assoc,
    piFunctor_projectionTransport_π]
  exact restrictProjectionTransport_functor_comp (P := P) i (T i)

/-- `isSegal_fullSubcategory` for a property closed under equivalences. -/
private lemma isSegal_fullSubcategory_of_isClosedUnderEquivalences [InnerFibration q]
    (hq : IsSegal q) (hP : IsClosedUnderEquivalences P) :
    IsSegal ((fullSubcategory q P).ι ≫ q) := by
  refine (isSegal_iff _).2 fun n ↦ ?_
  obtain ⟨T, hT⟩ := (isSegal_iff q).1 hq n
  refine ⟨fun i ↦ restrictProjectionTransport (P := P) i (T i), ?_⟩
  let R := (fiber q (FinPointed.mk 1).vertex : SSet)
  let Q := fun x : (∏ᶜ fun _ : Fin n.len ↦ R) _⦋0⦌ ↦
    ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦ R) i).app _ x)
  have hQ : IsClosedUnderEquivalences Q :=
    isClosedUnderEquivalences_iff.2 fun _ _ e he hx i ↦ (isClosedUnderEquivalences_iff.1 hP)
      (e.map (Pi.π (fun _ : Fin n.len ↦ R) i)) (he.map _) (hx i)
  -- The Segal map of `q` restricts to an equivalence of full subcategories, to which the Segal
  -- map of the restriction is isomorphic.
  refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso (fiberSegalSubcategoryIso hP T)
    (fiberPiSubcategoryIso hP n) ?_).2
    (QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_map
      (X := (fiber q n.vertex : SSet)) (Y := ∏ᶜ fun _ : Fin n.len ↦ R)
      hT Q (isClosedUnderEquivalences_iff.1 hQ))
  apply (cancel_mono (Subcomplex.ι _)).1
  rw [Category.assoc, fiberPiSubcategoryIso_hom_ι, Category.assoc, ObjectProperty.homMk_hom,
    ObjectProperty.homMk_hom, fullEnhancedSubcategory.map_ι]
  exact (piFunctor_restrictProjectionTransport_comp T).trans
    (fiberSegalSubcategoryIso_hom_ι_assoc hP T _).symm

/-- The Segal condition restricts to the full subcomplex `C^⊗_P`, for an arbitrary property `P`.
When `q` is a coCartesian fibration and `P` is closed under the tensor product, the restriction is
also a coCartesian fibration (`SSet.SymmetricMonoidal.IsTensorClosed.coCartesianFibration`); hence
it is a symmetric monoidal quasicategory when `q` is one
(`SSet.SymmetricMonoidal.IsTensorClosed.symmetricMonoidal`). -/
theorem isSegal_fullSubcategory [InnerFibration q] (hq : IsSegal q) :
    IsSegal ((fullSubcategory q P).ι ≫ q) := by
  -- Replace `P` by membership in `C^⊗_P`, which is closed under equivalences.
  have key (A : Y.Subcomplex) (hA : A = fullSubcategory q P) [InnerFibration (A.ι ≫ q)]
      (h : IsSegal (A.ι ≫ q)) : IsSegal ((fullSubcategory q P).ι ≫ q) := by
    subst hA
    exact h
  exact key _ (fullSubcategory_mem_fullSubcategory q P)
    (isSegal_fullSubcategory_of_isClosedUnderEquivalences hq
      (isClosedUnderEquivalences_mem_fullSubcategory q P))

/-- The full subcategory of a symmetric monoidal quasicategory on a property closed under the unit
and the tensor product is a symmetric monoidal quasicategory. -/
theorem IsTensorClosed.symmetricMonoidal [SymmetricMonoidal q] (hT : IsTensorClosed q P) :
    SymmetricMonoidal ((fullSubcategory q P).ι ≫ q) := by
  have hq := ‹SymmetricMonoidal q›
  let : CoCartesianFibration q := hq.toCoCartesianFibration
  let : InnerFibration q := ‹CoCartesianFibration q›.toInnerFibration
  exact { hT.coCartesianFibration with isSegal := isSegal_fullSubcategory hq.isSegal }

end Segal

/-! ### Maps of `∞`-operads and commutative algebra objects -/

section AlgebraComparison

open MonoidalCategory CartesianMonoidalCategory Limits

section Functors

variable {X : SSet.{u}} {p : X ⟶ nerve FinPointed.{u}}

/-- Let inert maps have coCartesian lifts along `p`, for instance let `p` be an `∞`-operad. A map of
`∞`-operads from `p` whose values at all colors have `P` factors through `C^⊗_P`: the inert images
over `⟨1⟩` of its value at an object `x` are, up to equivalence, its values at the inert images of
`x`, the targets of the coCartesian edges starting at `x` over inert maps to `⟨1⟩`. -/
lemma range_le_fullSubcategory_of_forall_evalColor [HasInertCoCartesianLifts p]
    (hP : IsClosedUnderEquivalences P) (f : (InfinityOperad.functors p q : SSet) _⦋0⦌)
    (hf : ∀ x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌,
      P ((InfinityOperad.functors.evalColor p q x).app _ f)) :
    Subcomplex.range (InfinityOperad.functors.obj₀Equiv f).hom ≤ fullSubcategory q P := by
  rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
  intro x z g hg hgi hz
  let F := InfinityOperad.functors.obj₀Equiv f
  -- Lift the edge `b` under `g` to a `p`-coCartesian edge from `x` to a color `y`.
  obtain ⟨b, hb⟩ : ∃ b : Edge (p.app _ x) (FinPointed.mk 1).vertex, b.edge = (g.map q).edge :=
    ⟨(g.map q).ofEq (F.app_hom_app x) hz, Edge.ofEq_edge _ _ _⟩
  obtain ⟨y, e, he, hee⟩ :=
    HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert (p := p) b (by rwa [hb])
  rw [hb] at hee
  have hy : p.app _ y = (FinPointed.mk 1).vertex := by
    rw [← (e.map p).tgt_eq, hee, Edge.tgt_eq, hz]
  have hei : FinPointed.inert (e.map p).edge.hom := by rwa [hee]
  -- The image of that edge under `f` is a coCartesian edge over the same edge as `g`.
  have hFe : ((e.map F.hom).map q).edge = (g.map q).edge :=
    (e.map_map_edge_of_comp_eq F.hom_comp).trans hee
  have hPy := hf (fiber.basePoint p hy)
  simp only [InfinityOperad.functors.evalColor_app_eq_basePoint, fiber.coe_basePoint] at hPy
  exact hP.prop_of_isCoCartesian (F.isCoCartesian_map e he hei) hg hFe
    ((F.app_hom_app y).trans hy) hz hPy

/-- **A map of `∞`-operads from `p` to `q` factors through `C^⊗_P` exactly when its values at all
colors of `p` have `P`**, when inert maps have coCartesian lifts along `p`, for instance when `p` is
an `∞`-operad. -/
theorem range_le_fullSubcategory_iff_forall_evalColor [HasInertCoCartesianLifts p]
    (hP : IsClosedUnderEquivalences P) (f : (InfinityOperad.functors p q : SSet) _⦋0⦌) :
    Subcomplex.range (InfinityOperad.functors.obj₀Equiv f).hom ≤ fullSubcategory q P ↔
      ∀ x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌,
        P ((InfinityOperad.functors.evalColor p q x).app _ f) := by
  refine ⟨fun h x ↦ ?_, range_le_fullSubcategory_of_forall_evalColor hP f⟩
  let F := InfinityOperad.functors.obj₀Equiv f
  have hi {a b : (nerve FinPointed.{u}) _⦋0⦌} {k : Edge a b}
      (hk : k.edge = (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge) : FinPointed.inert k.edge.hom :=
    (nerve.morphismProperty_edge_hom_iff FinPointed.inert hk).2 (FinPointed.inert.id_mem _)
  have hid := map_id_edge_eq_edgeMk_id (fiber.app_coe_obj₀ p x)
  -- Lift the identity of `⟨1⟩` to a `p`-coCartesian edge `e` starting at the color `x`.
  obtain ⟨y, e, he, hee⟩ := HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert (p := p)
    ((Edge.id x.val).map p) (hi hid)
  rw [hid] at hee
  have hy : p.app _ y = (FinPointed.mk 1).vertex := by
    rw [← (e.map p).tgt_eq, hee]
    exact (nerve.edgeMk _).tgt_eq
  -- Its image under `f` is coCartesian over the identity of `⟨1⟩`, and its target has `P`.
  have hFe := (e.map_map_edge_of_comp_eq F.hom_comp).trans hee
  have hF := F.isCoCartesian_map e he (hi hee)
  rw [InfinityOperad.functors.evalColor_app_eq_basePoint]
  exact prop_source_of_isCoCartesian_id hP hF hFe _ ((F.app_hom_app y).trans hy)
    ((mem_fullSubcategory_obj_zero_iff _).1 (h _ ⟨x.val, rfl⟩) _ hF (hi hFe) _)

/-- A family of maps of `∞`-operads from `p` to `q` takes values in the full subcomplex `C^⊗_P`, in
every simplicial degree, exactly when each of its vertices is a map with values in `C^⊗_P`. -/
lemma range_family_le_fullSubcategory_iff {Z : SSet.{u}} (F : Z ⟶ InfinityOperad.functors p q) :
    Subcomplex.range (ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)).val ≤
        fullSubcategory q P ↔
      ∀ z : Z _⦋0⦌, Subcomplex.range (InfinityOperad.functors.obj₀Equiv (F.app _ z)).hom ≤
        fullSubcategory q P := by
  simp only [range_le_fullSubcategory_iff_forall_mem, InfinityOperad.functors.obj₀Equiv_app_hom,
    NatTrans.comp_app_apply, lift_id_const_app_zero]
  exact ⟨fun h z x ↦ h (x, z), fun h a ↦ h a.2 a.1⟩

/-- A family of maps of `∞`-operads from `p` to `q` with values in the full subcomplex `C^⊗_P` lifts
to a family of maps of `∞`-operads from `p` to `C^⊗_P`. The hypothesis can be checked on vertices
(`SSet.SymmetricMonoidal.range_family_le_fullSubcategory_iff`). When inert maps have coCartesian
lifts along `p` and `P` is closed under equivalences, it holds as soon as the values at the colors
of `p` have `P` (`SSet.SymmetricMonoidal.range_le_fullSubcategory_of_forall_evalColor`). -/
noncomputable def functorsLift {Z : SSet.{u}} (F : Z ⟶ InfinityOperad.functors p q)
    (hF : Subcomplex.range (ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)).val ≤
      fullSubcategory q P) :
    Z ⟶ InfinityOperad.functors p ((fullSubcategory q P).ι ≫ q) := by
  let g := ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)
  let k := Subcomplex.lift g.val hF
  let φ : Z ⟶ ihomOver ((fullSubcategory q P).ι ≫ q) p :=
    ihomOver.homEquiv.symm ⟨k, by
      rw [← Category.assoc, Subcomplex.lift_ι]; exact g.property⟩
  refine Subcomplex.lift φ ((InfinityOperad.functors.range_le_iff _).2 fun a ↦ ?_)
  let s := ihomOver.obj₀Equiv (φ.app _ a)
  have hs : s.val ≫ (fullSubcategory q P).ι =
      (InfinityOperad.functors.obj₀Equiv (F.app _ a)).hom := by
    dsimp only [s, φ]
    rw [InfinityOperad.functors.obj₀Equiv_app_hom, ihomOver.obj₀Equiv_app_coe,
      Equiv.apply_symm_apply, Category.assoc, Subcomplex.lift_ι]
  refine ⟨⟨s.val, s.property, fun e he hi ↦ ?_⟩, rfl⟩
  have he' : ((e.map s.val).map (fullSubcategory q P).ι).IsCoCartesian q :=
    ((InfinityOperad.functors.obj₀Equiv (F.app _ a)).isCoCartesian_map e he hi).of_edge_eq
      (e.map_map_edge_of_comp_eq hs).symm
  exact Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι he'

/-- Under the universal property, the uncurried form of the lift of a family of maps of `∞`-operads,
followed by the inclusion of `C^⊗_P`, is the uncurried form of the family. -/
lemma homEquiv_functorsLift_ι_coe {Z : SSet.{u}} (F : Z ⟶ InfinityOperad.functors p q)
    (hF : Subcomplex.range (ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)).val ≤
      fullSubcategory q P) :
    (ihomOver.homEquiv (functorsLift F hF ≫ (InfinityOperad.functors p _).ι)).val ≫
        (fullSubcategory q P).ι =
      (ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)).val := by
  rw [functorsLift, Subcomplex.lift_ι, Equiv.apply_symm_apply, Subcomplex.lift_ι]

variable [InnerFibration q] [HasInertCoCartesianLifts q]

/-- The lift of a family of maps of `∞`-operads recovers the original family under the
inclusion. -/
@[reassoc (attr := simp)]
lemma functorsLift_comp {Z : SSet.{u}} (F : Z ⟶ InfinityOperad.functors p q)
    (hF : Subcomplex.range (ihomOver.homEquiv (F ≫ (InfinityOperad.functors p q).ι)).val ≤
      fullSubcategory q P) :
    functorsLift F hF ≫ InfinityOperad.functors.map p (fullSubcategoryInclusion q P) = F := by
  apply (cancel_mono (InfinityOperad.functors p q).ι).1
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  rw [Category.assoc, InfinityOperad.functors.homEquiv_comp_map_ι_coe,
    fullSubcategoryInclusion_hom, homEquiv_functorsLift_ι_coe]

variable (p q P) in
/-- The maps of `∞`-operads from `p` to `C^⊗_P` are the maps of `∞`-operads from `p` to `q` with
values in `C^⊗_P`, in every simplicial degree. -/
theorem range_map_fullSubcategoryInclusion :
    Subcomplex.range (InfinityOperad.functors.map p (fullSubcategoryInclusion q P)) =
      (InfinityOperad.functors p q : SSet).fullEnhancedSubcategory
        (fun f : (InfinityOperad.functors p q).obj (op ⦋0⦌) ↦
          Subcomplex.range (InfinityOperad.functors.obj₀Equiv f).hom ≤ fullSubcategory q P) := by
  refine range_eq_fullEnhancedSubcategory_of_lift _ _ (fun f ↦ ?_)
    (functorsLift (Subcomplex.ι _) ((range_family_le_fullSubcategory_iff _).2 fun f ↦
      (mem_fullEnhancedSubcategory_obj_zero_iff _ f.val).1 f.property)) (functorsLift_comp _ _)
  rw [InfinityOperad.functors.obj₀Equiv_map_app, InfinityOperad.Hom.comp_hom,
    fullSubcategoryInclusion_hom]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

variable (p q P) in
/-- When inert maps have coCartesian lifts along `p`, for instance when `p` is an `∞`-operad, the
maps of `∞`-operads from `p` to `C^⊗_P` are the maps of `∞`-operads from `p` to `q` whose values at
the colors of `p` lie in `C^⊗_P`, in every simplicial degree. -/
theorem range_map_fullSubcategoryInclusion_of_hasInertCoCartesianLifts
    [HasInertCoCartesianLifts p] :
    Subcomplex.range (InfinityOperad.functors.map p (fullSubcategoryInclusion q P)) =
      (InfinityOperad.functors p q : SSet).fullEnhancedSubcategory
        (fun f : (InfinityOperad.functors p q).obj (op ⦋0⦌) ↦
          ∀ x : (fiber p (FinPointed.mk 1).vertex : SSet) _⦋0⦌,
            ((InfinityOperad.functors.evalColor p q x).app _ f).val ∈
              (fullSubcategory q P).obj (op ⦋0⦌)) := by
  rw [range_map_fullSubcategoryInclusion]
  congr 1
  funext f
  refine propext ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [InfinityOperad.functors.coe_evalColor_app]
    exact h _ ⟨_, rfl⟩
  · -- Replace `P` by membership in `C^⊗_P`, which is closed under equivalences.
    rw [← fullSubcategory_mem_fullSubcategory]
    exact range_le_fullSubcategory_of_forall_evalColor
      (isClosedUnderEquivalences_mem_fullSubcategory q P) f h

/-- The inclusion of the maps of `∞`-operads from `p` to `C^⊗_P` into those from `p` to `q` is fully
faithful. -/
instance isFullyFaithful_map_fullSubcategoryInclusion :
    IsFullyFaithful (InfinityOperad.functors.map p (fullSubcategoryInclusion q P)) := by
  have : IsFullyFaithful (Subcomplex.range
      (InfinityOperad.functors.map p (fullSubcategoryInclusion q P))).ι := by
    rw [range_map_fullSubcategoryInclusion]
    infer_instance
  rw [← Subcomplex.toRange_ι (InfinityOperad.functors.map p (fullSubcategoryInclusion q P))]
  infer_instance

end Functors

/-- **A commutative algebra object of `q` factors through `C^⊗_P` exactly when its underlying
object has `P`**. -/
theorem range_le_fullSubcategory_iff (hP : IsClosedUnderEquivalences P)
    (A : (InfinityOperad.commAlgebras q : SSet) _⦋0⦌) :
    Subcomplex.range (InfinityOperad.functors.obj₀Equiv A).hom ≤ fullSubcategory q P ↔
      P ((InfinityOperad.commAlgebras.forget q).app _ A) :=
  (range_le_fullSubcategory_iff_forall_evalColor hP A).trans
    (InfinityOperad.commAlgebras.forall_evalColor_iff_forget A)

variable [InnerFibration q] [HasInertCoCartesianLifts q]

variable (q P) in
/-- The commutative algebras of `C^⊗_P` are the commutative algebras of `q` whose underlying objects
lie in `C^⊗_P`, in every simplicial degree. -/
theorem range_commAlgebras_map_fullSubcategoryInclusion :
    Subcomplex.range (InfinityOperad.functors.map (𝟙 _) (fullSubcategoryInclusion q P)) =
      (InfinityOperad.commAlgebras q : SSet).fullEnhancedSubcategory
        (fun A : (InfinityOperad.commAlgebras q).obj (op ⦋0⦌) ↦
          ((InfinityOperad.commAlgebras.forget q).app _ A).val ∈
            (fullSubcategory q P).obj (op ⦋0⦌)) := by
  simp only [range_map_fullSubcategoryInclusion_of_hasInertCoCartesianLifts,
    InfinityOperad.commAlgebras.forall_evalColor_iff_forget
      (P := fun x ↦ x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌))]

/-- For a property `P` closed under equivalences, the commutative algebra quasicategory of `C^⊗_P`
is the full subcategory of the ambient commutative algebra quasicategory on the algebras whose
underlying objects satisfy `P`. -/
noncomputable def commAlgebrasFullSubcategoryIso (hP : IsClosedUnderEquivalences P) :
    (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q) : SSet) ≅
      ((InfinityOperad.commAlgebras q : SSet).fullEnhancedSubcategory
        (fun A : (InfinityOperad.commAlgebras q).obj (op ⦋0⦌) ↦
          P ((InfinityOperad.commAlgebras.forget q).app _ A)) : SSet) :=
  Subcomplex.isoOfRangeEq (InfinityOperad.functors.map (𝟙 _) (fullSubcategoryInclusion q P))
    (Subcomplex.ι _) (by
      refine (range_commAlgebras_map_fullSubcategoryInclusion q P).trans
        (Eq.trans ?_ (Subfunctor.range_ι _).symm)
      simp only [mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP])

/-- The algebra identification intertwines the inclusion of the full subcategory
with the induced map on commutative algebras. -/
@[reassoc (attr := simp)]
lemma commAlgebrasFullSubcategoryIso_hom_ι (hP : IsClosedUnderEquivalences P) :
    (commAlgebrasFullSubcategoryIso hP).hom ≫ Subcomplex.ι _ =
      InfinityOperad.functors.map (𝟙 _) (fullSubcategoryInclusion q P) :=
  Subcomplex.isoOfRangeEq_hom_comp _ _ _

/-- The inverse algebra identification followed by inclusion gives the ambient algebra. -/
@[reassoc (attr := simp)]
lemma commAlgebrasFullSubcategoryIso_inv_map (hP : IsClosedUnderEquivalences P) :
    (commAlgebrasFullSubcategoryIso hP).inv ≫
        InfinityOperad.functors.map (𝟙 _) (fullSubcategoryInclusion q P) =
      Subcomplex.ι _ :=
  Subcomplex.isoOfRangeEq_inv_comp _ _ _

/-- Evaluation at the unique color agrees with the identification of the underlying full
subcategory. -/
@[reassoc]
lemma commAlgebrasFullSubcategoryIso_hom_forget (hP : IsClosedUnderEquivalences P) :
    (commAlgebrasFullSubcategoryIso hP).hom ≫
        Subcomplex.ι _ ≫ InfinityOperad.commAlgebras.forget q =
      InfinityOperad.commAlgebras.forget ((fullSubcategory q P).ι ≫ q) ≫
        (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ := by
  rw [commAlgebrasFullSubcategoryIso_hom_ι_assoc, InfinityOperad.commAlgebras.map_forget,
    fullSubcategoryInclusion_underlying, fiberFullSubcategoryIso_hom_ι]

end AlgebraComparison

/-! ### Examples -/

/-- **The unit has `P`**: if `P` is closed under the tensor product, the target of every
`q`-coCartesian edge over the map `⟨0⟩ ⟶ ⟨1⟩` has `P`. -/
lemma IsTensorClosed.prop_of_app_eq_zero (hT : IsTensorClosed q P) {y z : Y _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 0).vertex) (f : Edge y z) (hf : f.IsCoCartesian q)
    (hz : q.app _ z = (FinPointed.mk 1).vertex) : P (fiber.basePoint q hz) := by
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
  refine isTensorClosed_iff.1 hT (mem_fullSubcategory_of_app_eq_zero hy) f hf ?_ hz
  rw [nerve.morphismProperty_edge_hom_iff FinPointed.active hφ, FinPointed.active_iff]
  -- The source `⟨0⟩` has no element other than the basepoint.
  rw [FinPointed.Hom.isActive_iff]
  exact fun i _ ↦ Subsingleton.elim (α := Fin 1) i 0

/-- The property that always holds is closed under the tensor product. -/
lemma isTensorClosed_top : IsTensorClosed q fun _ ↦ True :=
  isTensorClosed_iff.2 fun _ _ _ _ _ _ _ ↦ trivial

/-- **For the symmetric monoidal category with one object and one map, the only property closed
under the tensor product is the one that always holds**: its symmetric monoidal quasicategory is
the identity of `N(Fin_*)`, whose underlying quasicategory has one object, the unit. -/
theorem eq_top_of_isTensorClosed_id
    {P : (fiber (𝟙 (nerve FinPointed.{u})) (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop}
    (hT : IsTensorClosed (𝟙 (nerve FinPointed.{u})) P) : P = fun _ ↦ True := by
  funext x
  refine propext ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h := hT.prop_of_app_eq_zero (y := (FinPointed.mk 0).vertex) rfl
    (nerve.edgeMk (FinPointed.fold _)) (Edge.isCoCartesian_of_isIso _ _) rfl
  -- The fiber of the identity over `⟨1⟩` has a single vertex.
  rwa [(fiber.isTerminalOfIsIso (𝟙 (nerve FinPointed.{u})) _).hom_ext
    (yonedaEquiv.symm x) (yonedaEquiv.symm (fiber.basePoint _ rfl)) |> yonedaEquiv.symm.injective]

end SymmetricMonoidal


end SSet
