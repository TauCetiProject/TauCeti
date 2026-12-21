/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Full symmetric monoidal subcategories

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `P` a property of the
objects of its underlying quasicategory `C = C_⟨1⟩` which is closed under equivalences
(`SSet.IsClosedUnderEquivalences P`). Following J. Lurie, *Higher Algebra*, Proposition 2.2.1.1
and Remark 2.2.1.2, this file defines the full subcategory `C^⊗_P` of `C^⊗` on the objects all of
whose inert images in `C` have `P`, and studies it when `P` is closed under the tensor product.

## Main definitions

* `SSet.SymmetricMonoidal.fullSubcategory q P`: the full subcomplex `C^⊗_P` of `C^⊗`.
* `SSet.SymmetricMonoidal.IsTensorClosed q P`: the target of every `q`-coCartesian edge over an
  active map to `⟨1⟩` with source in `C^⊗_P` has `P`.
* `SSet.SymmetricMonoidal.IsTensorClosed.inclusion`: the inclusion of `C^⊗_P` as a symmetric
  monoidal functor, that is a map over `N(Fin_*)` preserving all coCartesian edges.

## Main results

* `SSet.SymmetricMonoidal.mem_fullSubcategory_iff_of_isClosedUnderEquivalences` and
  `SSet.SymmetricMonoidal.fiberFullSubcategoryIso`: the fibre of `C^⊗_P` over `⟨1⟩` is the full
  subcategory of `C` on `P`.
* `SSet.SymmetricMonoidal.isTensorClosed_of_unit_of_tensor`: `P` is closed under the tensor product
  as soon as the unit (the active map `⟨0⟩ ⟶ ⟨1⟩`) and the binary tensor product (the active map
  `⟨2⟩ ⟶ ⟨1⟩`) preserve it.
* `SSet.SymmetricMonoidal.IsTensorClosed.coCartesianFibration` and
  `SSet.SymmetricMonoidal.IsTensorClosed.isCoCartesian_iff`: the restriction of `q` to `C^⊗_P` is a
  coCartesian fibration whose coCartesian edges are the `q`-coCartesian edges of `C^⊗_P`.
* `SSet.SymmetricMonoidal.range_le_fullSubcategory_iff`: a commutative algebra object of `q`
  factors through `C^⊗_P` exactly when its underlying object has `P`.
* `SSet.SymmetricMonoidal.eq_top_of_isTensorClosed_id`: for the symmetric monoidal category with
  one object and one map, the only property closed under the tensor product is the true one.

* `SSet.SymmetricMonoidal.IsTensorClosed.symmetricMonoidal`: the Segal equivalences restrict
  to the full subcategories, giving a symmetric monoidal quasicategory.
* `SSet.SymmetricMonoidal.IsTensorClosed.commAlgebrasFullSubcategoryIso`: commutative algebras
  in `C^⊗_P` identify with the full subcomplex of those of `q` whose underlying objects have
  `P`, compatibly with the inclusion and the forgetful functors. The proof restricts entire
  families of sections using the universal property of the relative internal hom.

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

/-- **The underlying objects of `C^⊗_P` are the objects with `P`**: for a property `P` closed
under equivalences, an object of the underlying quasicategory lies in `C^⊗_P` exactly when it has
`P`. -/
theorem mem_fullSubcategory_iff_of_isClosedUnderEquivalences [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
    y.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔ P y := by
  have hy : q.app _ y.val = (FinPointed.mk 1).vertex := fiber.app_coe_obj₀ q y
  -- The identity of `y` is a coCartesian edge over the identity of `⟨1⟩`.
  have hid : ((Edge.id y.val).map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge := by
    rw [Edge.map_id, nerve.edgeMk_id]
    exact congrArg (fun x ↦ (Edge.id x).edge) hy
  have hby : fiber.basePoint q hy = y := Subtype.ext (fiber.coe_basePoint q hy)
  have hidc : (Edge.id y.val).IsCoCartesian q := (Edge.isEquivalence_id _).isCoCartesian q
  refine ⟨fun h ↦ ?_, fun h ↦ (mem_fullSubcategory_obj_zero_iff _).2 fun z f hf hi hz ↦ ?_⟩
  · rw [← hby]
    exact (mem_fullSubcategory_obj_zero_iff _).1 h _ hidc
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hid).2 (FinPointed.inert.id_mem _)) hy
  · -- An inert map `⟨1⟩ ⟶ ⟨1⟩` is the identity.
    obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
    have hφ' : φ = 𝟙 _ := (isInert_of_edge_eq_edgeMk hφ hi).eq_id
    exact hP.prop_of_isCoCartesian hidc hf (hid.trans (by rw [hφ, hφ'])) hy hz
      (by rw [hby]; exact h)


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
active map to `⟨1⟩` with source in `C^⊗_P` has `P`. For the active maps `⟨0⟩ ⟶ ⟨1⟩` and
`⟨2⟩ ⟶ ⟨1⟩`, this says that the unit has `P` and that the tensor product of two objects with `P`
has `P`; these two cases imply the others
(`SSet.SymmetricMonoidal.isTensorClosed_of_unit_of_tensor`). -/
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
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P) {y v : Y _⦋0⦌}
    (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌))
    (f : Edge y v) (hf : f.IsCoCartesian q) : v ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff v).2 fun z g hg _ hz ↦ ?_
  obtain ⟨φ, ψ, h, -, -, hh, hhe⟩ := exists_isCoCartesian_comp_edgeMk hf hg hz
  exact prop_of_isCoCartesian_of_active hP hy (nerveEquiv.symm_apply_apply _).symm hh hhe hz
    fun _ _ hw _ k hk hke hu ↦ isTensorClosed_iff.1 hT hw k hk
      ((nerve.morphismProperty_edge_hom_iff FinPointed.active hke).2
        (FinPointed.inertActiveFactorizationData (φ ≫ ψ)).hp) hu

/-- The `q`-coCartesian edge starting at a vertex of `C^⊗_P` over an edge of `N(Fin_*)`, as an edge
of `C^⊗_P`. -/
private lemma IsTensorClosed.exists_isCoCartesian_lift [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P)
    {x : (fullSubcategory q P : SSet) _⦋0⦌}
    {t : (nerve FinPointed.{u}) _⦋0⦌} (e : Edge (q.app _ x.val) t) :
    ∃ (y : (fullSubcategory q P : SSet) _⦋0⦌) (f : Edge x y),
      (f.map (fullSubcategory q P).ι).IsCoCartesian q ∧
        ((f.map (fullSubcategory q P).ι).map q).edge = e.edge := by
  obtain ⟨z, f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) e
  have hz := hT.mem_of_isCoCartesian hP x.property f hf
  have hfP : f.edge ∈ (fullSubcategory q P).obj _ :=
    (Edge.mem_fullEnhancedSubcategory_obj_iff _ f).2
      ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property,
        (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hz⟩
  exact ⟨⟨z, hz⟩, f.toSubcomplex _ hfP, hf.of_edge_eq rfl, hfe⟩

/-- **The restriction of `q` to `C^⊗_P` is a coCartesian fibration** when `P` is closed under the
tensor product. -/
theorem IsTensorClosed.coCartesianFibration [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P) :
    CoCartesianFibration ((fullSubcategory q P).ι ≫ q) where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨y, f, hf, hfe⟩ := hT.exists_isCoCartesian_lift hP e
    exact ⟨y, f, Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι hf, hfe⟩

/-- **The coCartesian edges of `C^⊗_P` are the `q`-coCartesian edges** between its vertices, when
`P` is closed under the tensor product. -/
theorem IsTensorClosed.isCoCartesian_iff [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P)
    {x y : (fullSubcategory q P : SSet) _⦋0⦌} (f : Edge x y) :
    f.IsCoCartesian ((fullSubcategory q P).ι ≫ q) ↔
      (f.map (fullSubcategory q P).ι).IsCoCartesian q := by
  refine ⟨fun hf ↦ ?_, Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι⟩
  have := quasicategory_of_innerFibration q
  -- Compare `f` with a `q`-coCartesian edge of `C^⊗_P` over the same edge of `N(Fin_*)`.
  obtain ⟨y', f', hf', hf'e⟩ :=
    hT.exists_isCoCartesian_lift hP (f.map ((fullSubcategory q P).ι ≫ q))
  let r := (fullSubcategory q P).ι ≫ q
  let t := r.app _ y
  have hy' : r.app _ y' = t :=
    (f'.map r).tgt_eq.symm.trans ((congrArg _ hf'e).trans (f.map r).tgt_eq)
  obtain ⟨g, hg, c, -⟩ := Edge.IsCoCartesian.exists_isEquivalence (p := r)
    (y := fiber.basePoint r hy') (y' := fiber.basePoint r (rfl : r.app _ y = t))
    (f := f'.ofEq rfl (fiber.coe_basePoint r hy').symm)
    (f' := f.ofEq rfl (fiber.coe_basePoint r rfl).symm)
    ((Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι hf').of_edge_eq rfl)
    (hf.of_edge_eq rfl) hf'e.symm
  -- The comparison edge is an equivalence of `C^⊗`, hence `q`-coCartesian.
  have hg' : ((g.map (fiber r t).ι).map (fullSubcategory q P).ι).IsCoCartesian q :=
    ((hg.map _).map _).isCoCartesian q
  have h₁ : ((f'.ofEq rfl (fiber.coe_basePoint r hy').symm).map
      (fullSubcategory q P).ι).IsCoCartesian q := hf'.of_edge_eq rfl
  exact (h₁.of_compStruct hg' (c.map (fullSubcategory q P).ι)).of_edge_eq rfl

/-- **The inclusion of `C^⊗_P` is a symmetric monoidal functor** when `P` is closed under the
tensor product. -/
def IsTensorClosed.inclusion [CoCartesianFibration q] (hP : IsClosedUnderEquivalences P)
    (hT : IsTensorClosed q P) :
    SymmetricMonoidalFunctor ((fullSubcategory q P).ι ≫ q) q where
  hom := (fullSubcategory q P).ι
  hom_comp := rfl
  isCoCartesian_map f hf := (hT.isCoCartesian_iff hP f).1 hf

@[simp]
lemma IsTensorClosed.inclusion_hom [CoCartesianFibration q] (hP : IsClosedUnderEquivalences P)
    (hT : IsTensorClosed q P) : (hT.inclusion hP).hom = (fullSubcategory q P).ι :=
  (rfl)

/-! ### The Segal condition -/

section Segal

open MonoidalCategory CartesianMonoidalCategory Limits CoCartesianTransport

variable {n : FinPointed.{u}}

/-- The values of a chosen transport along an inert projection are targets of coCartesian
edges over that projection. -/
private lemma exists_isCoCartesian_projection
    (i : Fin n.len) (T : CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)))
    (x : (fiber q n.vertex : SSet) _⦋0⦌) :
    ∃ f : Edge x.val (T.functor.app _ x).val, f.IsCoCartesian q ∧
      (f.map q).edge = (nerve.edgeMk (FinPointed.ρ i)).edge := by
  let H := Homotopy.mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy
  let f := ((ihomEdgeEquiv _ _).symm H).map (evalAt x Y)
  let g : Edge x.val (T.functor.app _ x).val := f.ofEq (by simp) (by simp [NatTrans.comp_app])
  have hg : g.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ T.homotopy) := by
    calc
      g.edge = f.edge := rfl
      _ = _ := ihomEdgeEquiv_symm_map_evalAt_edge _ H x
  refine ⟨g, (T.isCoCartesian x).of_edge_eq hg.symm, ?_⟩
  rw [Edge.map_edge, hg, ← yonedaEquiv_comp, Category.assoc, T.homotopy_comp,
    lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- A vertex over `⟨n⟩` belongs to the full monoidal subcategory exactly when each of its
images under the chosen inert transports belongs to `P`. -/
theorem mem_fullSubcategory_iff_forall_transport
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)))
    (x : (fiber q n.vertex : SSet) _⦋0⦌) :
    x.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔ ∀ i, P ((T i).functor.app _ x) := by
  refine ⟨fun h i ↦ ?_, fun h ↦
    (mem_fullSubcategory_obj_zero_iff _).2 fun z f hf hi hz ↦ ?_⟩
  · obtain ⟨g, hg, hge⟩ := exists_isCoCartesian_projection i (T i) x
    have hp := (mem_fullSubcategory_obj_zero_iff _).1 h g hg
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hge).2
        ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ i)))
      (fiber.app_coe_obj₀ q ((T i).functor.app _ x))
    convert hp using 1
    exact Subtype.ext (by simp)
  · obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) (fiber.app_coe_obj₀ q x) hz
    -- An inert map to ⟨1⟩ selects a unique non-basepoint.
    obtain ⟨j, hj, huniq⟩ :=
      (FinPointed.Hom.isInert_iff φ).1 (isInert_of_edge_eq_edgeMk hφ hi) 1 one_ne_zero
    have hj₀ : j ≠ 0 := by rintro rfl; simp at hj
    let i := j.pred hj₀
    have hρ : φ = FinPointed.ρ i := by
      apply FinPointed.Hom.ext
      funext k
      rw [FinPointed.ρ_toFun, Fin.succ_pred]
      split_ifs with hk
      · rwa [hk]
      · by_contra hne
        exact hk (huniq k (Fin.eq_one_of_ne_zero _ hne))
    obtain ⟨g, hg, hge⟩ := exists_isCoCartesian_projection i (T i) x
    have he : (g.map q).edge = (f.map q).edge := by rw [hge, hφ, hρ]
    apply hP.prop_of_isCoCartesian hg hf he
      (fiber.app_coe_obj₀ q ((T i).functor.app _ x)) hz
    convert h i using 1
    exact Subtype.ext (by simp)

private lemma fiberSegalPreimage_eq
    (hP : IsClosedUnderEquivalences P)
    (T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i))) :
    Subfunctor.preimage (fullSubcategory q P) (fiber q n.vertex).ι =
      (fiber q n.vertex : SSet).fullEnhancedSubcategory
        (fun x : (fiber q n.vertex).obj (op ⦋0⦌) ↦ ∀ i : Fin n.len,
          P ((Pi.π (fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _
            ((piFunctor T).app _ x))) := by
  -- Use the simplicial-set preimage formula for this preimage of presheaves.
  change (fullSubcategory q P).preimage (fiber q n.vertex).ι = _
  rw [fullSubcategory_eq_fullEnhancedSubcategory, preimage_fullEnhancedSubcategory]
  congr 1
  funext x
  exact propext ((mem_fullSubcategory_obj_zero_iff x.val).symm.trans
    ((mem_fullSubcategory_iff_forall_transport hP T x).trans (forall_congr' fun i ↦ by
      rw [← NatTrans.comp_app_apply]
      erw [piFunctor_π T i])))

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
  obtain ⟨g, hg, hge⟩ := exists_isCoCartesian_projection i T x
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
  let A := fullSubcategory q P
  let j := fiber.map (q' := q) A.ι rfl n.vertex
  apply (range_le_fullEnhancedSubcategory_iff _ _).2
  rintro ⟨x, z⟩
  refine (mem_fullSubcategory_obj_zero_iff (q := q) (P := P) _).1 ?_
  have hx : (j.app _ x).val ∈ A.obj (op ⦋0⦌) := by
    rw [fiber.coe_map_app]
    exact x.val.property
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  fin_cases a
  · have he := congrArg (fun f ↦ f.app (op ⦋0⦌) (j.app _ x)) T.ι₀_homotopy
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ι₀,
      lift_id_const_app_zero] at he
    -- Evaluate the restricted cylinder on its initial vertex.
    change T.homotopy.app _ (j.app _ x, stdSimplex.obj₀Equiv.symm 0) ∈ A.obj _
    rw [he]
    exact hx
  · have he := congrArg (fun f ↦ f.app (op ⦋0⦌) (j.app _ x)) T.ι₁_homotopy
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ι₁,
      lift_id_const_app_zero] at he
    -- Evaluate the restricted cylinder on its final vertex.
    change T.homotopy.app _ (j.app _ x, stdSimplex.obj₀Equiv.symm 1) ∈ A.obj _
    rw [he]
    exact mem_fullSubcategory_transport_target i T _ hx

/-- Restriction of an inert transport to the full monoidal subcategory. -/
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
    erw [Edge.yonedaEquiv_symm_edge_app_one])
  refine ⟨F, k, ?_, (fiber.lift_ι _ _ _ _).symm, hb, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, hk]
    dsimp only [h]
    rw [ι₀_comp_assoc, T.ι₀_homotopy]
    exact fiber.map_ι A.ι rfl _
  · intro x
    apply Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι
    apply (T.isCoCartesian (j.app _ x)).of_edge_eq
    -- Both edges are the same one-simplex after the inclusion.
    change yonedaEquiv (lift (const (j.app _ x)) (𝟙 _) ≫ T.homotopy) =
      A.ι.app _ (yonedaEquiv (lift (const x) (𝟙 _) ≫ k))
    rw [← yonedaEquiv_comp, Category.assoc, hk]
    dsimp only [h]
    rw [← Category.assoc, lift_whiskerRight]
    simp [const_comp]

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


/-- The product of the restricted colour fibres is the full subcategory of the product of
the ambient colour fibres on tuples satisfying `P` coordinatewise. -/
private noncomputable def fiberPiSubcategoryIso [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (n : FinPointed.{u}) :
    (∏ᶜ fun _ : Fin n.len ↦
      (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet)) ≅
    ((∏ᶜ fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet)).fullEnhancedSubcategory
      (fun x ↦ ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦
        (fiber q (FinPointed.mk 1).vertex : SSet)) i).app _ x)) : SSet) := by
  let R := (fiber q (FinPointed.mk 1).vertex : SSet)
  let R' := (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet)
  let j : R' ⟶ R := fiber.map (fullSubcategory q P).ι rfl _
  let B := (∏ᶜ fun _ : Fin n.len ↦ R).fullEnhancedSubcategory
    (fun x ↦ ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦ R) i).app _ x))
  let m : (∏ᶜ fun _ : Fin n.len ↦ R') ⟶ ∏ᶜ fun _ : Fin n.len ↦ R :=
    Limits.Pi.map fun _ ↦ j
  have hj (x : R' _⦋0⦌) : P (j.app _ x) :=
    (mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP _).1 (by
      rw [fiber.coe_map_app]
      exact x.val.property)
  let g : (∏ᶜ fun _ : Fin n.len ↦ R') ⟶ B :=
    Subcomplex.lift m ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x i ↦ by
      rw [← NatTrans.comp_app_apply, Pi.map_π, NatTrans.comp_app_apply]
      exact hj _)
  let l (i : Fin n.len) : (B : SSet) ⟶ R.fullEnhancedSubcategory P :=
    Subcomplex.lift (B.ι ≫ Pi.π _ i) ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      (mem_fullEnhancedSubcategory_obj_zero_iff
        (fun y ↦ ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦ R) i).app _ y))
        x.val).1 x.property i)
  let k : (B : SSet) ⟶ ∏ᶜ fun _ : Fin n.len ↦ R' :=
    Limits.Pi.lift fun i ↦ l i ≫ (fiberFullSubcategoryIso q P hP).inv
  have hg : g ≫ B.ι = m := Subcomplex.lift_ι _ _
  have hk : k ≫ m = B.ι := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_comp_π]
    have hj' : j = (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ :=
      (fiberFullSubcategoryIso_hom_ι hP).symm
    rw [hj', Category.assoc, Iso.inv_hom_id_assoc]
    exact Subcomplex.lift_ι _ _
  have : Mono j := mono_of_mono_fac (fiber.map_ι (fullSubcategory q P).ι rfl
    (FinPointed.mk 1).vertex)
  have : Mono m := Pi.map_mono _
  refine ⟨g, k, ?_, ?_⟩
  · rw [← cancel_mono m, Category.assoc, hk, hg, Category.id_comp]
  · rw [← cancel_mono B.ι, Category.assoc, hg, hk, Category.id_comp]

@[reassoc (attr := simp)]
private lemma fiberPiSubcategoryIso_hom_ι [InnerFibration q]
    (hP : IsClosedUnderEquivalences P) (n : FinPointed.{u}) :
    (fiberPiSubcategoryIso hP n).hom ≫ Subcomplex.ι _ =
      Limits.Pi.map (fun _ : Fin n.len ↦ fiber.map (q' := q) (fullSubcategory q P).ι rfl
        (FinPointed.mk 1).vertex) := by
  rw [fiberPiSubcategoryIso]
  dsimp only
  apply Subcomplex.lift_ι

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
  rw [Category.assoc, Pi.map_π, ← Category.assoc]
  erw [piFunctor_π (fun j ↦ restrictProjectionTransport (P := P) j (T j)) i]
  rw [Category.assoc]
  erw [piFunctor_π T i]
  exact restrictProjectionTransport_functor_comp (P := P) i (T i)

/-- The Segal condition restricts to the full monoidal subcategory on any predicate closed under
equivalences. The tensor-closure hypothesis supplies the coCartesian-fibration part of the
symmetric monoidal structure. -/
theorem isSegal_fullSubcategory [InnerFibration q] (hq : IsSegal q)
    (hP : IsClosedUnderEquivalences P) : IsSegal ((fullSubcategory q P).ι ≫ q) := by
  apply (isSegal_iff _).2
  intro n
  obtain ⟨T₀, hT₀⟩ := (isSegal_iff q).1 hq n
  let T : ∀ i : Fin n.len, CoCartesianTransport q (s := n.vertex)
      (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)) := T₀
  let U : ∀ i : Fin n.len, CoCartesianTransport ((fullSubcategory q P).ι ≫ q)
      (s := n.vertex) (t := (FinPointed.mk 1).vertex) (nerve.edgeMk (FinPointed.ρ i)) :=
    fun i ↦ restrictProjectionTransport (P := P) i (T i)
  refine ⟨U, ?_⟩
  let R := (fiber q (FinPointed.mk 1).vertex : SSet)
  let Q := fun x : (∏ᶜ fun _ : Fin n.len ↦ R) _⦋0⦌ ↦
    ∀ i : Fin n.len, P ((Pi.π (fun _ : Fin n.len ↦ R) i).app _ x)
  have hQ : IsClosedUnderEquivalences Q :=
    isClosedUnderEquivalences_iff.2 fun _ _ e he hx i ↦ (isClosedUnderEquivalences_iff.1 hP)
      (e.map (Pi.π (fun _ : Fin n.len ↦ R) i)) (he.map _) (hx i)
  let α := fiberSegalSubcategoryIso hP T
  let β := fiberPiSubcategoryIso hP n
  let f := fullEnhancedSubcategory.map (CoCartesianTransport.piFunctor T)
    (P := fun x ↦ Q ((CoCartesianTransport.piFunctor T).app _ x)) (Q := Q) fun _ h ↦ h
  have hf : CoCartesianTransport.piFunctor U ≫ β.hom = α.hom ≫ f := by
    apply (cancel_mono (Subcomplex.ι _)).1
    dsimp only [α, β, f]
    rw [Category.assoc, fiberPiSubcategoryIso_hom_ι, Category.assoc]
    erw [fullEnhancedSubcategory.map_ι, ← Category.assoc, fiberSegalSubcategoryIso_hom_ι]
    exact piFunctor_restrictProjectionTransport_comp (P := P) T
  let A : QCat.{u} := ⟨fiber ((fullSubcategory q P).ι ≫ q) n.vertex, inferInstance⟩
  let A' : QCat.{u} := ⟨(fiber q n.vertex : SSet).fullEnhancedSubcategory
    (fun x ↦ Q ((piFunctor T).app _ x)), inferInstance⟩
  let B : QCat.{u} := ⟨∏ᶜ fun _ : Fin n.len ↦
    (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet), inferInstance⟩
  let B' : QCat.{u} :=
    ⟨(∏ᶜ fun _ : Fin n.len ↦ R).fullEnhancedSubcategory Q, inferInstance⟩
  let a : A ≅ A' := ObjectProperty.isoMk Quasicategory α
  let b : B ≅ B' := ObjectProperty.isoMk Quasicategory β
  have hT : QCat.IsCategoricalEquivalence
      (ObjectProperty.homMk (X := (⟨fiber q n.vertex, inferInstance⟩ : QCat.{u}))
        (Y := (⟨∏ᶜ fun _ : Fin n.len ↦ R, inferInstance⟩ : QCat.{u})) (piFunctor T)) := hT₀
  have hc : QCat.IsCategoricalEquivalence (ObjectProperty.homMk (X := A') (Y := B') f) :=
    QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_map
      (X := (fiber q n.vertex : SSet)) (Y := ∏ᶜ fun _ : Fin n.len ↦ R)
      hT Q (isClosedUnderEquivalences_iff.1 hQ)
  have heq : ObjectProperty.homMk (X := A) (Y := B) (piFunctor U) =
      a.hom ≫ ObjectProperty.homMk f ≫ b.inv := by
    apply ObjectProperty.hom_ext
    -- Compare the underlying maps of simplicial sets using the Segal square.
    change piFunctor U = α.hom ≫ f ≫ β.inv
    rw [← cancel_mono β.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hf
  rw [heq]
  exact (QCat.IsCategoricalEquivalence.of_isIso a.hom).comp
    (hc.comp (QCat.IsCategoricalEquivalence.of_isIso b.inv))

/-- The full monoidal subcategory on a property closed under equivalences, the unit and the
tensor product is a symmetric monoidal quasicategory. -/
theorem IsTensorClosed.symmetricMonoidal [SymmetricMonoidal q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P) :
    SymmetricMonoidal ((fullSubcategory q P).ι ≫ q) := by
  have hq := ‹SymmetricMonoidal q›
  let : CoCartesianFibration q := hq.toCoCartesianFibration
  let : InnerFibration q := ‹CoCartesianFibration q›.toInnerFibration
  exact { hT.coCartesianFibration hP with isSegal := isSegal_fullSubcategory hq.isSegal hP }

end Segal

/-! ### Commutative algebra objects -/

/-- **A commutative algebra object of `q` factors through `C^⊗_P` exactly when its underlying
object has `P`**: its value at `⟨n⟩` is the tuple of `n` copies of the underlying object, through
the coCartesian edges over the inert maps `⟨n⟩ ⟶ ⟨1⟩`. -/
theorem range_le_fullSubcategory_iff [InnerFibration q] (hP : IsClosedUnderEquivalences P)
    (A : (InfinityOperad.commAlgebras q : SSet) _⦋0⦌) :
    Subcomplex.range (InfinityOperad.functors.obj₀Equiv A).hom ≤ fullSubcategory q P ↔
      P ((InfinityOperad.commAlgebras.forget q).app _ A) := by
  let s := (InfinityOperad.functors.obj₀Equiv A).hom
  have hs {k : SimplexCategoryᵒᵖ} (x : (nerve FinPointed.{u}).obj k) : q.app k (s.app k x) = x :=
    (InfinityOperad.Hom.app_hom_app _ x).trans (by simp)
  have hA : (InfinityOperad.commAlgebras.forget q).app _ A = fiber.basePoint q (hs _) :=
    Subtype.ext ((InfinityOperad.commAlgebras.coe_forget_app A).trans
      (fiber.coe_basePoint q _).symm)
  have hrange : Subcomplex.range s ≤ fullSubcategory q P ↔
      ∀ x, s.app _ x ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
    rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    simp only [mem_fullEnhancedSubcategory_obj_zero_iff]
  rw [hA, hrange, ← mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP]
  refine ⟨fun h ↦ (fiber.coe_basePoint q (hs _)).symm ▸ h _, fun h x ↦ ?_⟩
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective x
  refine (mem_fullSubcategory_obj_zero_iff _).2 fun z g hg hgi hz ↦ ?_
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (g.map q) (hs _) hz
  have hφi : FinPointed.inert φ := (nerve.morphismProperty_edge_hom_iff FinPointed.inert hφ).1 hgi
  -- The image under `s` of the edge of `φ` is a coCartesian edge over `φ` to the underlying object.
  have he := (InfinityOperad.functors.obj₀Equiv A).isCoCartesian_map (nerve.edgeMk φ)
    (Edge.isCoCartesian_of_isIso _ _)
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert (f := φ) rfl).2 hφi)
  have hee : (((nerve.edgeMk φ).map s).map q).edge = (nerve.edgeMk φ).edge :=
    (Edge.map_edge _ _).trans ((congrArg (q.app _) (Edge.map_edge _ _)).trans (hs _))
  exact hP.prop_of_isCoCartesian he hg (hee.trans hφ.symm) (hs _) hz
    ((mem_fullSubcategory_iff_of_isClosedUnderEquivalences hP _).1 h)

open MonoidalCategory CartesianMonoidalCategory in
/-- The inclusion of the tensor-closed full subcategory induces a map on commutative
algebra quasicategories by postcomposition. -/
noncomputable def IsTensorClosed.commAlgebrasMap [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P) :
    (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q) : SSet) ⟶
      InfinityOperad.commAlgebras q :=
  lift (𝟙 _) (const (InfinityOperad.functors.obj₀Equiv.symm
    (hT.inclusion hP).toOperadHom)) ≫ InfinityOperad.functors.comp _ _ _

open MonoidalCategory CartesianMonoidalCategory in
/-- The universal family of the included algebras is the original family followed by the
inclusion into the ambient symmetric monoidal quasicategory. -/
lemma IsTensorClosed.homEquiv_commAlgebrasMap_ι_coe [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P) :
    (ihomOver.homEquiv (hT.commAlgebrasMap hP ≫ (InfinityOperad.commAlgebras q).ι)).val =
      (ihomOver.homEquiv
        (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q)).ι).val ≫
        (fullSubcategory q P).ι := by
  rw [IsTensorClosed.commAlgebrasMap, Category.assoc, InfinityOperad.functors.comp_ι,
    ← lift_fst_comp_snd_comp, comp_lift_assoc]
  simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp, const_comp,
    ihomOver.lift_comp, ihomOver.homEquiv_compHom_coe]
  have h : (InfinityOperad.functors ((fullSubcategory q P).ι ≫ q) q).ι.app _
      (InfinityOperad.functors.obj₀Equiv.symm (hT.inclusion hP).toOperadHom) =
        ihomOver.obj₀Equiv.symm ⟨(fullSubcategory q P).ι, rfl⟩ := by
    -- Evaluation of the subcomplex inclusion is the subtype projection.
    change (InfinityOperad.functors.obj₀Equiv.symm (hT.inclusion hP).toOperadHom).val = _
    rw [InfinityOperad.functors.obj₀Equiv_symm_val]
    exact congrArg ihomOver.obj₀Equiv.symm (Subtype.ext (by simp))
  rw [h, ihomOver.homEquiv_const_coe, lift_fst_assoc]

open MonoidalCategory CartesianMonoidalCategory in
/-- On vertices, inclusion of commutative algebras postcomposes their sections with the
inclusion of the full subcategory. -/
lemma IsTensorClosed.obj₀Equiv_commAlgebrasMap_app_hom [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P)
    (A : (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q) : SSet) _⦋0⦌) :
    (InfinityOperad.functors.obj₀Equiv ((hT.commAlgebrasMap hP).app _ A)).hom =
      (InfinityOperad.functors.obj₀Equiv A).hom ≫ (fullSubcategory q P).ι := by
  rw [IsTensorClosed.commAlgebrasMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [lift_id_const_app_zero, InfinityOperad.functors.obj₀Equiv_comp_app, Equiv.apply_symm_apply,
    InfinityOperad.Hom.comp_hom, SymmetricMonoidalFunctor.toOperadHom_hom,
    IsTensorClosed.inclusion_hom]

open MonoidalCategory CartesianMonoidalCategory in
/-- A family of commutative algebras whose underlying objects satisfy `P` takes values in
the full monoidal subcategory on `P`, in every simplicial degree. -/
lemma range_family_le_fullSubcategory [InnerFibration q] (hP : IsClosedUnderEquivalences P)
    {Z : SSet.{u}} (F : Z ⟶ InfinityOperad.commAlgebras q)
    (hF : ∀ z : Z _⦋0⦌, P ((InfinityOperad.commAlgebras.forget q).app _ (F.app _ z))) :
    Subcomplex.range (ihomOver.homEquiv (F ≫ (InfinityOperad.commAlgebras q).ι)).val ≤
      fullSubcategory q P := by
  rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
  rintro ⟨x, z⟩
  have h := (range_le_fullSubcategory_iff hP (F.app _ z)).2 (hF z)
  have he := ihomOver.obj₀Equiv_app_coe (F ≫ (InfinityOperad.commAlgebras q).ι) z
  rw [InfinityOperad.functors.obj₀Equiv_apply_hom] at h
  have he' :
      (ihomOver.obj₀Equiv (F.app _ z).val).val.app _ x =
        (ihomOver.homEquiv (F ≫ (InfinityOperad.commAlgebras q).ι)).val.app _ (x, z) := by
    have hh := congrArg (fun f ↦ f.app (op ⦋0⦌) x) he
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_id_const_app_zero] at hh
    exact hh
  exact (mem_fullSubcategory_obj_zero_iff _).1 (h _ ⟨x, he'⟩)


section AlgebraComparison

open MonoidalCategory CartesianMonoidalCategory Limits

variable [CoCartesianFibration q] (hP : IsClosedUnderEquivalences P) (hT : IsTensorClosed q P)

/-- The induced map on commutative algebras commutes with the forgetful functors. -/
@[reassoc]
lemma IsTensorClosed.commAlgebrasMap_forget :
    hT.commAlgebrasMap hP ≫ InfinityOperad.commAlgebras.forget q =
      InfinityOperad.commAlgebras.forget ((fullSubcategory q P).ι ≫ q) ≫
        fiber.map (fullSubcategory q P).ι rfl _ := by
  rw [← cancel_mono (fiber q _).ι]
  simp only [Category.assoc, fiber.map_ι, InfinityOperad.commAlgebras.forget_ι_assoc,
    InfinityOperad.commAlgebras.forget_ι, comp_lift_assoc, comp_const, Category.comp_id]
  rw [← hT.homEquiv_commAlgebrasMap_ι_coe hP, ihomOver.homEquiv_comp_coe,
    ← Category.assoc, lift_whiskerLeft]
  simp

/-- The inclusion of commutative algebras is a monomorphism. -/
lemma IsTensorClosed.mono_commAlgebrasMap : Mono (hT.commAlgebrasMap hP) := by
  constructor
  intro Z f g h
  apply (cancel_mono (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q)).ι).1
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  apply (cancel_mono (fullSubcategory q P).ι).1
  simpa only [Category.assoc, ihomOver.homEquiv_comp_coe,
    hT.homEquiv_commAlgebrasMap_ι_coe hP] using
      congrArg (fun k ↦ (ihomOver.homEquiv
        (k ≫ (InfinityOperad.commAlgebras q).ι)).val) h

/-- A family of algebras with underlying objects satisfying `P` lifts to a family in the
tensor-closed full subcategory. -/
noncomputable def IsTensorClosed.commAlgebrasLift {Z : SSet.{u}}
    (F : Z ⟶ InfinityOperad.commAlgebras q)
    (hF : ∀ z : Z _⦋0⦌, P ((InfinityOperad.commAlgebras.forget q).app _ (F.app _ z))) :
    Z ⟶ InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q) := by
  let g := ihomOver.homEquiv (F ≫ (InfinityOperad.commAlgebras q).ι)
  let k := Subcomplex.lift g.val (range_family_le_fullSubcategory hP F hF)
  let φ : Z ⟶ ihomOver ((fullSubcategory q P).ι ≫ q) (𝟙 _) :=
    ihomOver.homEquiv.symm ⟨k, by
      rw [← Category.assoc, Subcomplex.lift_ι]; exact g.property⟩
  refine Subcomplex.lift φ ((InfinityOperad.functors.range_le_iff _).2 fun a ↦ ?_)
  let s := ihomOver.obj₀Equiv (φ.app _ a)
  have hs : s.val ≫ (fullSubcategory q P).ι =
      (InfinityOperad.functors.obj₀Equiv (F.app _ a)).hom := by
    rw [InfinityOperad.functors.obj₀Equiv_apply_hom]
    -- The inclusion of an algebra into the relative functor complex is its subtype projection.
    change (ihomOver.obj₀Equiv (φ.app _ a)).val ≫ _ =
      (ihomOver.obj₀Equiv ((F ≫ (InfinityOperad.commAlgebras q).ι).app _ a)).val
    rw [ihomOver.obj₀Equiv_app_coe, ihomOver.obj₀Equiv_app_coe, Category.assoc]
    dsimp only [φ]
    rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]
  refine ⟨⟨s.val, s.property, fun e he hi ↦ ?_⟩, rfl⟩
  apply (hT.isCoCartesian_iff hP _).2
  have he' := (InfinityOperad.functors.obj₀Equiv (F.app _ a)).isCoCartesian_map e he hi
  exact he'.of_edge_eq (by rw [Edge.map_edge, Edge.map_edge, ← hs, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Edge.map_edge])

/-- The lift of a family of algebras recovers the original family under the inclusion. -/
@[reassoc (attr := simp)]
lemma IsTensorClosed.commAlgebrasLift_comp {Z : SSet.{u}}
    (F : Z ⟶ InfinityOperad.commAlgebras q)
    (hF : ∀ z : Z _⦋0⦌, P ((InfinityOperad.commAlgebras.forget q).app _ (F.app _ z))) :
    hT.commAlgebrasLift hP F hF ≫ hT.commAlgebrasMap hP = F := by
  apply (cancel_mono (InfinityOperad.commAlgebras q).ι).1
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  rw [Category.assoc, ihomOver.homEquiv_comp_coe, hT.homEquiv_commAlgebrasMap_ι_coe hP,
    ← Category.assoc, ← ihomOver.homEquiv_comp_coe]
  rw [IsTensorClosed.commAlgebrasLift, Subcomplex.lift_ι, Equiv.apply_symm_apply,
    Subcomplex.lift_ι]

/-- The commutative algebra quasicategory of a tensor-closed full subcategory is the full
subcategory of the ambient commutative algebra quasicategory on the algebras whose underlying
objects satisfy `P`. -/
noncomputable def IsTensorClosed.commAlgebrasFullSubcategoryIso :
    (InfinityOperad.commAlgebras ((fullSubcategory q P).ι ≫ q) : SSet) ≅
      ((InfinityOperad.commAlgebras q : SSet).fullEnhancedSubcategory
        (fun A : (InfinityOperad.commAlgebras q).obj (op ⦋0⦌) ↦
          P ((InfinityOperad.commAlgebras.forget q).app _ A)) : SSet) where
  hom := Subcomplex.lift (hT.commAlgebrasMap hP) ((range_le_fullEnhancedSubcategory_iff _ _).2
    fun A ↦ (range_le_fullSubcategory_iff hP _).1 (by
      rw [hT.obj₀Equiv_commAlgebrasMap_app_hom hP]
      simpa using Subfunctor.range_comp_le (InfinityOperad.functors.obj₀Equiv A).hom
        (fullSubcategory q P).ι))
  inv := hT.commAlgebrasLift hP (Subcomplex.ι _) fun A ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff
      (fun A ↦ P ((InfinityOperad.commAlgebras.forget q).app _ A)) A.val).1 A.property
  hom_inv_id := by
    have := hT.mono_commAlgebrasMap hP
    rw [← cancel_mono (hT.commAlgebrasMap hP), Category.assoc]
    erw [IsTensorClosed.commAlgebrasLift_comp, Subcomplex.lift_ι]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact IsTensorClosed.commAlgebrasLift_comp _ _ _ _

/-- The algebra identification intertwines the inclusion of the full subcategory
with the induced map on commutative algebras. -/
@[reassoc (attr := simp)]
lemma IsTensorClosed.commAlgebrasFullSubcategoryIso_hom_ι :
    (hT.commAlgebrasFullSubcategoryIso hP).hom ≫ Subcomplex.ι _ = hT.commAlgebrasMap hP := by
  simp [IsTensorClosed.commAlgebrasFullSubcategoryIso]

/-- The inverse algebra identification followed by inclusion gives the ambient algebra. -/
@[reassoc (attr := simp)]
lemma IsTensorClosed.commAlgebrasFullSubcategoryIso_inv_commAlgebrasMap :
    (hT.commAlgebrasFullSubcategoryIso hP).inv ≫ hT.commAlgebrasMap hP = Subcomplex.ι _ := by
  rw [← IsTensorClosed.commAlgebrasFullSubcategoryIso_hom_ι, Iso.inv_hom_id_assoc]

/-- Evaluation at the unique color agrees with the identification of the underlying full
subcategory. -/
@[reassoc]
lemma IsTensorClosed.commAlgebrasFullSubcategoryIso_hom_forget :
    (hT.commAlgebrasFullSubcategoryIso hP).hom ≫
        Subcomplex.ι _ ≫ InfinityOperad.commAlgebras.forget q =
      InfinityOperad.commAlgebras.forget ((fullSubcategory q P).ι ≫ q) ≫
        (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ := by
  rw [IsTensorClosed.commAlgebrasFullSubcategoryIso_hom_ι_assoc,
    IsTensorClosed.commAlgebrasMap_forget, fiberFullSubcategoryIso_hom_ι]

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
