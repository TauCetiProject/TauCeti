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
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Full symmetric monoidal subcategories

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `P` a property of the
objects of its underlying quasicategory `C = C_⟨1⟩` which is closed under equivalences. Following
J. Lurie, *Higher Algebra*, Proposition 2.2.1.1 and Remark 2.2.1.2, this file defines the
full subcategory `C^⊗_P` of `C^⊗` on the objects all of whose inert images in `C` have `P`, and
studies it when `P` is closed under the tensor product.

## Main definitions

* `SSet.SymmetricMonoidal.fullSubcategory q P`: the full subcomplex `C^⊗_P` of `C^⊗`.
* `SSet.SymmetricMonoidal.IsClosedUnderEquivalences q P`: `P` is closed under the equivalence
  edges of `C`.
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

## TODO

The Segal condition for the restriction of `q` to `C^⊗_P`, which makes it a symmetric monoidal
quasicategory `SSet.SymmetricMonoidal`, and the identification of its commutative algebra objects
with the full subcomplex of those of `q` on the algebras whose underlying object has `P`.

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

variable (q P) in
/-- A property of the objects of the underlying quasicategory `C_⟨1⟩` which is closed under its
equivalences: it holds at the target of every equivalence whose source has it. -/
def IsClosedUnderEquivalences : Prop :=
  ∀ ⦃x y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌⦄ (e : Edge x y), e.IsEquivalence →
    P x → P y

/-- `P` is closed under equivalences exactly when it holds at the target of every equivalence of
`C_⟨1⟩` whose source has it. -/
lemma isClosedUnderEquivalences_iff : IsClosedUnderEquivalences q P ↔
    ∀ ⦃x y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌⦄ (e : Edge x y), e.IsEquivalence →
      P x → P y :=
  Iff.rfl

/-- **Uniqueness of coCartesian lifts and properties closed under equivalences**: if two
`q`-coCartesian edges with the same source lie over the same edge to `⟨1⟩`, the target of one has
a property closed under equivalences when the target of the other has it. -/
lemma IsClosedUnderEquivalences.prop_of_isCoCartesian (hP : IsClosedUnderEquivalences q P)
    {y z z' : Y _⦋0⦌}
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
    (hP : IsClosedUnderEquivalences q P) (y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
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
    (hP : IsClosedUnderEquivalences q P) :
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
lemma fiberFullSubcategoryIso_hom_ι [InnerFibration q] (hP : IsClosedUnderEquivalences q P) :
    (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ =
      fiber.map (fullSubcategory q P).ι rfl _ := by
  dsimp only [fiberFullSubcategoryIso]
  exact Subcomplex.lift_ι _ _

/-- The inverse of `SSet.SymmetricMonoidal.fiberFullSubcategoryIso` is the inclusion of the full
subcategory of `C_⟨1⟩` on `P`. -/
@[reassoc (attr := simp)]
lemma fiberFullSubcategoryIso_inv_ι [InnerFibration q] (hP : IsClosedUnderEquivalences q P) :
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
    (hP : IsClosedUnderEquivalences q P) {a : FinPointed.{u}} {φ : a ⟶ FinPointed.mk 1}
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
    (hP : IsClosedUnderEquivalences q P) {k : ℕ} (ih : ∀ N < k + 3, FoldClosed q P N) {y w : Y _⦋0⦌}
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
    (hP : IsClosedUnderEquivalences q P)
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
    (hP : IsClosedUnderEquivalences q P) (hT : IsTensorClosed q P) {y v : Y _⦋0⦌}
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
    (hP : IsClosedUnderEquivalences q P) (hT : IsTensorClosed q P)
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
    (hP : IsClosedUnderEquivalences q P) (hT : IsTensorClosed q P) :
    CoCartesianFibration ((fullSubcategory q P).ι ≫ q) where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨y, f, hf, hfe⟩ := hT.exists_isCoCartesian_lift hP e
    exact ⟨y, f, Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι hf, hfe⟩

/-- **The coCartesian edges of `C^⊗_P` are the `q`-coCartesian edges** between its vertices, when
`P` is closed under the tensor product. -/
theorem IsTensorClosed.isCoCartesian_iff [CoCartesianFibration q]
    (hP : IsClosedUnderEquivalences q P) (hT : IsTensorClosed q P)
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
def IsTensorClosed.inclusion [CoCartesianFibration q] (hP : IsClosedUnderEquivalences q P)
    (hT : IsTensorClosed q P) :
    SymmetricMonoidalFunctor ((fullSubcategory q P).ι ≫ q) q where
  hom := (fullSubcategory q P).ι
  hom_comp := rfl
  isCoCartesian_map f hf := (hT.isCoCartesian_iff hP f).1 hf

@[simp]
lemma IsTensorClosed.inclusion_hom [CoCartesianFibration q] (hP : IsClosedUnderEquivalences q P)
    (hT : IsTensorClosed q P) : (hT.inclusion hP).hom = (fullSubcategory q P).ι :=
  (rfl)

/-! ### Commutative algebra objects -/

/-- **A commutative algebra object of `q` factors through `C^⊗_P` exactly when its underlying
object has `P`**: its value at `⟨n⟩` is the tuple of `n` copies of the underlying object, through
the coCartesian edges over the inert maps `⟨n⟩ ⟶ ⟨1⟩`. -/
theorem range_le_fullSubcategory_iff [InnerFibration q] (hP : IsClosedUnderEquivalences q P)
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
