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
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Full symmetric monoidal subcategories

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `P` a property of the
objects of its underlying quasicategory `C = C_⟨1⟩` which is invariant under equivalences. Following
J. Lurie, *Higher Algebra*, Proposition 2.2.1.1 and Remark 2.2.1.2, this file defines the
full subcategory `C^⊗_P` of `C^⊗` on the objects all of whose inert images in `C` have `P`, and
studies it when `P` is closed under the tensor product.

## Main definitions

* `SSet.SymmetricMonoidal.fullSubcategory q P`: the full subcomplex `C^⊗_P` of `C^⊗`.
* `SSet.SymmetricMonoidal.IsInvariant q P`: `P` is invariant under the equivalence edges of `C`.
* `SSet.SymmetricMonoidal.IsTensorClosed q P`: the target of every `q`-coCartesian edge over an
  active map to `⟨1⟩` with source in `C^⊗_P` has `P`.
* `SSet.SymmetricMonoidal.IsTensorClosed.inclusion`: the inclusion of `C^⊗_P` as a symmetric
  monoidal functor, that is a map over `N(Fin_*)` preserving all coCartesian edges.

## Main results

* `SSet.SymmetricMonoidal.mem_fullSubcategory_iff_of_isInvariant` and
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

variable {X S : SSet.{u}}

/-- An edge of a full enhanced subcategory of `X` is coCartesian for the restriction of
`q : X ⟶ S` as soon as its image in `X` is `q`-coCartesian: a horn `Λ[n + 2, 0]` of the
subcategory is filled in `X`, and the filler has all its vertices in the subcategory. -/
lemma Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι {P : X _⦋0⦌ → Prop} {q : X ⟶ S}
    {x y : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌} {f : Edge x y}
    (hf : (f.map (X.fullEnhancedSubcategory P).ι).IsCoCartesian q) :
    f.IsCoCartesian ((X.fullEnhancedSubcategory P).ι ≫ q) := by
  refine isCoCartesian_of_hornFilling_zero f _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨σ, hσ, hστ⟩ := hf.exists_lift_horn_zero (σ₀ ≫ (X.fullEnhancedSubcategory P).ι)
    (by simp [hσ₀]) τ (by simpa using hτ)
  -- Every vertex of `Δ[n + 2]` lies in the horn, so `σ` sends it into the subcategory.
  have hσP : Subcomplex.range σ ≤ X.fullEnhancedSubcategory P := by
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦ ?_
    have hz : z ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (Opposite.op ⦋0⦌) := by simp
    have h : σ.app _ z = (σ₀.app _ ⟨z, hz⟩).val := congr($(hσ).app _ ⟨z, hz⟩)
    rw [h]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (σ₀.app _ ⟨z, hz⟩).property
  refine ⟨Subcomplex.lift σ hσP, ?_, ?_⟩
  · rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι, hσ]
  · rw [← Category.assoc, Subcomplex.lift_ι, hστ]

namespace SymmetricMonoidal

/-! ### Edges of the nerve of `Fin_*` -/

section Nerve

variable {Y : SSet.{u}} {q : Y ⟶ nerve FinPointed.{u}}

/-- A vertex over `⟨n⟩` has a `q`-coCartesian edge over every map `φ : ⟨n⟩ ⟶ ⟨m⟩`. -/
private lemma exists_isCoCartesian_lift_edgeMk [CoCartesianFibration q] {y : Y _⦋0⦌}
    {n m : FinPointed.{u}} (hy : q.app _ y = n.vertex) (φ : n ⟶ m) :
    ∃ (z : Y _⦋0⦌) (f : Edge y z), f.IsCoCartesian q ∧
      (f.map q).edge = (nerve.edgeMk φ).edge ∧ q.app _ z = m.vertex := by
  obtain ⟨z, f, hf, he⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) (x := y)
    ((nerve.edgeMk φ).ofEq hy.symm rfl)
  exact ⟨z, f, hf, he, (f.map q).tgt_eq.symm.trans (by rw [he]; exact (nerve.edgeMk φ).tgt_eq)⟩

/-- Two composable `q`-coCartesian edges over `φ` and `ψ` compose to a `q`-coCartesian edge over
`φ ≫ ψ`. -/
private lemma exists_isCoCartesian_comp [InnerFibration q] {y v z : Y _⦋0⦌} {f : Edge y v}
    {g : Edge v z} (hf : f.IsCoCartesian q) (hg : g.IsCoCartesian q) {a b c : FinPointed.{u}}
    {φ : a ⟶ b} {ψ : b ⟶ c} (hφ : (f.map q).edge = (nerve.edgeMk φ).edge)
    (hψ : (g.map q).edge = (nerve.edgeMk ψ).edge) :
    ∃ h : Edge y z, h.IsCoCartesian q ∧ (h.map q).edge = (nerve.edgeMk (φ ≫ ψ)).edge := by
  have := quasicategory_of_innerFibration q
  obtain ⟨h, ⟨c⟩⟩ := Edge.exists_compStruct f g
  exact ⟨h, hf.of_compStruct hg c, nerve.edge_eq_edgeMk_comp_of_compStruct (c.map q) hφ hψ⟩

end Nerve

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

/-- A vertex over `⟨0⟩` lies in `C^⊗_P`: there is no inert map `⟨0⟩ ⟶ ⟨1⟩`. -/
lemma mem_fullSubcategory_of_app_eq_zero {y : Y _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 0).vertex) : y ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff y).2 fun z f _ hi hz ↦ ?_
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
  obtain ⟨i, hi, -⟩ := (FinPointed.Hom.isInert_iff φ).1 ((FinPointed.inert_iff _).1
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hφ).1 hi)) 1 one_ne_zero
  rw [Subsingleton.elim (α := Fin 1) i 0, FinPointed.Hom.map_zero] at hi
  exact absurd hi zero_ne_one

/-- For the property that always holds, `C^⊗_P` is `C^⊗`. -/
lemma fullSubcategory_top : fullSubcategory q (fun _ ↦ True) = ⊤ :=
  top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ _ _ _ _ _ ↦ trivial)

variable (q P) in
/-- A property of the objects of the underlying quasicategory `C_⟨1⟩` which is invariant under its
equivalences. -/
def IsInvariant : Prop :=
  ∀ ⦃x y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌⦄ (e : Edge x y), e.IsEquivalence →
    P x → P y

/-- **Uniqueness of coCartesian lifts and invariant properties**: if two `q`-coCartesian edges with
the same source lie over the same edge to `⟨1⟩`, the target of one has an invariant property when
the target of the other has it. -/
lemma IsInvariant.of_isCoCartesian (hP : IsInvariant q P) {y z z' : Y _⦋0⦌}
    {f : Edge y z} {f' : Edge y z'} (hf : f.IsCoCartesian q) (hf' : f'.IsCoCartesian q)
    (h : (f.map q).edge = (f'.map q).edge) (hz : q.app _ z = (FinPointed.mk 1).vertex)
    (hz' : q.app _ z' = (FinPointed.mk 1).vertex) (hPz : P (fiber.basePoint q hz)) :
    P (fiber.basePoint q hz') := by
  obtain ⟨g, hg, -⟩ := Edge.IsCoCartesian.exists_isEquivalence (y := fiber.basePoint q hz)
    (y' := fiber.basePoint q hz') (f := f.ofEq rfl (fiber.coe_basePoint q hz).symm)
    (f' := f'.ofEq rfl (fiber.coe_basePoint q hz').symm) (hf.of_edge_eq rfl) (hf'.of_edge_eq rfl)
    h.symm
  exact hP g hg hPz

/-- `C^⊗_P` is closed under the `q`-coCartesian edges lying over inert maps. -/
lemma mem_fullSubcategory_of_isCoCartesian_of_inert [InnerFibration q] {y v : Y _⦋0⦌}
    (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌)) (f : Edge y v) (hf : f.IsCoCartesian q)
    (hi : FinPointed.inert (f.map q).edge.hom) : v ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff v).2 fun z g hg hgi hz ↦ ?_
  have := quasicategory_of_innerFibration q
  -- The composite of `f` and `g` is coCartesian over the composite of two inert maps.
  obtain ⟨h, ⟨c⟩⟩ := Edge.exists_compStruct f g
  refine (mem_fullSubcategory_obj_zero_iff y).1 hy h (hf.of_compStruct hg c) ?_ hz
  rw [← nerve.morphismProperty_homEquiv_iff FinPointed.inert] at hi hgi ⊢
  rw [← nerve.homEquiv_comp (c.map q)]
  exact FinPointed.inert.comp_mem _ _ hi hgi

/-- **The underlying objects of `C^⊗_P` are the objects with `P`**: for an invariant property `P`,
an object of the underlying quasicategory lies in `C^⊗_P` exactly when it has `P`. -/
theorem mem_fullSubcategory_iff_of_isInvariant [InnerFibration q] (hP : IsInvariant q P)
    (y : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌) :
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
    have hφ' : φ = 𝟙 _ := ((FinPointed.inert_iff _).1
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hφ).1 hi)).eq_id
    exact hP.of_isCoCartesian hidc hf (hid.trans (by rw [hφ, hφ'])) hy hz
      (by rw [hby]; exact h)


variable (q P) in
/-- **The underlying quasicategory of `C^⊗_P` is the full subcategory of `C_⟨1⟩` on `P`**: for an
invariant property `P`, the fiber over `⟨1⟩` of the restriction of `q` to `C^⊗_P` is the full
enhanced subcategory of the fiber of `q` over `⟨1⟩` on `P`. -/
noncomputable def fiberFullSubcategoryIso [InnerFibration q] (hP : IsInvariant q P) :
    (fiber ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex : SSet) ≅
      ((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P : SSet) where
  hom := Subcomplex.lift (fiber.map (fullSubcategory q P).ι rfl _)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦
      (mem_fullSubcategory_iff_of_isInvariant hP _).1 (by
        rw [fiber.coe_map_app]
        exact y.val.property))
  inv := fiber.lift (Subcomplex.lift (B := fullSubcategory q P)
    (((fiber q (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory P).ι ≫
      (fiber q (FinPointed.mk 1).vertex).ι)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ by
      have h : x.val.val ∈ (fullSubcategory q P).obj (op ⦋0⦌) :=
        (mem_fullSubcategory_iff_of_isInvariant hP x.val).2
          ((mem_fullEnhancedSubcategory_obj_zero_iff P _).1 x.property)
      exact (mem_fullSubcategory_obj_zero_iff _).1 h))
    ((fullSubcategory q P).ι ≫ q) (FinPointed.mk 1).vertex (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ q) (Subcomplex.lift_ι _ _)).trans ?_
      rw [Category.assoc, fiber.ι_comp, comp_const])
  hom_inv_id := by
    rw [← cancel_mono (fiber _ _).ι, ← cancel_mono (fullSubcategory q P).ι, Category.assoc,
      Category.assoc, Category.id_comp, fiber.lift_ι_assoc]
    refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    exact (Subcomplex.lift_ι_assoc _ _ _).trans (fiber.map_ι _ _ _)
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (fiber q _).ι, Category.assoc,
      Category.assoc, Category.id_comp]
    refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι_assoc _ _ _)).trans ?_
    rw [fiber.map_ι, fiber.lift_ι_assoc]
    exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma fiberFullSubcategoryIso_hom_ι [InnerFibration q] (hP : IsInvariant q P) :
    (fiberFullSubcategoryIso q P hP).hom ≫ Subcomplex.ι _ =
      fiber.map (fullSubcategory q P).ι rfl _ := by
  dsimp only [fiberFullSubcategoryIso]
  exact Subcomplex.lift_ι _ _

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
  · refine ⟨0, ?_⟩
    have h₀ : (splitOne (FinPointed.mk (k + 2))).toFun (0 : Fin (k + 2)).succ = 1 := by
      simp [splitOne, Fin.succ_zero_eq_one]
    rw [FinPointed.comp_toFun, h₀]
    exact h
  · refine ⟨⟨1, by simp⟩, ?_⟩
    have h₁ : (⟨1, by simp⟩ : Fin (k + 2)).succ ≠ 0 := Fin.succ_ne_zero _
    have h₂ : (⟨1, by simp⟩ : Fin (k + 2)).succ ≠ 1 := by
      intro h'
      have h'' := Fin.succ_injective _ (h'.trans Fin.succ_zero_eq_one.symm)
      simp at h''
    have h₀ : (splitOne (FinPointed.mk (k + 2))).toFun (⟨1, by simp⟩ : Fin (k + 2)).succ = 2 := by
      simp only [splitOne, h₁, h₂, ↓reduceIte]
    rw [FinPointed.comp_toFun, h₀]
    exact h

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
private lemma mem_fullSubcategory_of_splitOne [CoCartesianFibration q] (hP : IsInvariant q P)
    {k : ℕ} (ih : ∀ N < k + 3, FoldClosed q P N) {y w : Y _⦋0⦌}
    (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌))
    (hyN : q.app _ y = (FinPointed.mk (k + 3)).vertex) {g : Edge y w} (hg : g.IsCoCartesian q)
    (hge : (g.map q).edge = (nerve.edgeMk (splitOne (.mk (k + 3)))).edge)
    (hw : q.app _ w = (FinPointed.mk 2).vertex) :
    w ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff w).2 fun z' g' hg' hi hz' ↦ ?_
  obtain ⟨ψ, hψ⟩ := nerve.exists_edge_eq_edgeMk (g'.map q) hw hz'
  have hψi : ψ.IsInert := (FinPointed.inert_iff _).1
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hψ).1 hi)
  obtain ⟨h, hh, hhe⟩ := exists_isCoCartesian_comp hg hg' hge hψ
  -- Factor the composite as an inert map followed by a fold map of smaller arity.
  let F := FinPointed.inertActiveFactorizationData (splitOne (.mk (k + 3)) ≫ ψ)
  obtain ⟨i, hi0⟩ := exists_splitOne_comp_eq_zero (k + 1) ψ hψi
  have hlt : F.Z.len < k + 3 := ((FinPointed.inert_iff _).1 F.hi).len_lt (i := i)
    ((FinPointed.Hom.isActive_iff _).1 ((FinPointed.active_iff _).1 F.hp) _ (by
      rw [← FinPointed.comp_toFun, F.fac]
      exact hi0))
  obtain ⟨v, k₁, hk₁, hk₁e, hv⟩ := exists_isCoCartesian_lift_edgeMk hyN F.i
  have hvP := mem_fullSubcategory_of_isCoCartesian_of_inert hy k₁ hk₁
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hk₁e).2 F.hi)
  obtain ⟨u, k₂, hk₂, hk₂e, hu⟩ := exists_isCoCartesian_lift_edgeMk hv (FinPointed.fold F.Z)
  have hPu := ih F.Z.len hlt hvP hv k₂ hk₂ hk₂e hu
  obtain ⟨h', hh', hh'e⟩ := exists_isCoCartesian_comp hk₁ hk₂ hk₁e hk₂e
  refine hP.of_isCoCartesian hh' hh ?_ hu hz' hPu
  rw [hh'e, hhe, ← FinPointed.eq_fold_of_isActive F.p ((FinPointed.active_iff _).1 F.hp), F.fac]

/-- **Closure under the tensor product from the unit and the binary tensor product**: if the
targets of the `q`-coCartesian edges over the active maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` with source
in `C^⊗_P` have `P`, then so do those over every active map. -/
theorem isTensorClosed_of_unit_of_tensor [CoCartesianFibration q] (hP : IsInvariant q P)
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
      obtain ⟨w, g, hg, hge, hw⟩ := exists_isCoCartesian_lift_edgeMk hyN (splitOne _)
      have hwP := mem_fullSubcategory_of_splitOne hP ih hy hyN hg hge hw
      obtain ⟨u, k₂, hk₂, hk₂e, hu⟩ := exists_isCoCartesian_lift_edgeMk hw (FinPointed.fold (.mk 2))
      have hPu := tensor hwP hw k₂ hk₂ hk₂e hu
      obtain ⟨h, hh, hhe⟩ := exists_isCoCartesian_comp hg hk₂ hge hk₂e
      refine hP.of_isCoCartesian hh hf ?_ hu hz hPu
      rw [hhe, hfe, FinPointed.eq_fold_of_isActive (splitOne _ ≫ FinPointed.fold _)
        ((FinPointed.active_iff _).1 (FinPointed.active.comp_mem _ _
          ((FinPointed.active_iff _).2 (isActive_splitOne _))
          ((FinPointed.active_iff _).2 (FinPointed.isActive_fold _))))]
  -- Every active map to `⟨1⟩` is a fold map.
  intro y z hy f hf ha hz
  have hy' : q.app _ y = (FinPointed.mk (nerveEquiv (q.app _ y)).len).vertex :=
    (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy' hz
  refine key _ hy hy' f hf (hφ.trans ?_) hz
  rw [FinPointed.eq_fold_of_isActive φ
    ((FinPointed.active_iff _).1 ((nerve.morphismProperty_edge_hom_iff FinPointed.active hφ).1 ha))]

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
theorem IsTensorClosed.mem_of_isCoCartesian [CoCartesianFibration q] (hP : IsInvariant q P)
    (hT : IsTensorClosed q P) {y v : Y _⦋0⦌} (hy : y ∈ (fullSubcategory q P).obj (op ⦋0⦌))
    (f : Edge y v) (hf : f.IsCoCartesian q) : v ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
  refine (mem_fullSubcategory_obj_zero_iff v).2 fun z g hg _ hz ↦ ?_
  have hy' : q.app _ y = (nerveEquiv (q.app _ y)).vertex := (nerveEquiv.symm_apply_apply _).symm
  have hv' : q.app _ v = (nerveEquiv (q.app _ v)).vertex := (nerveEquiv.symm_apply_apply _).symm
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy' hv'
  obtain ⟨ψ, hψ⟩ := nerve.exists_edge_eq_edgeMk (g.map q) hv' hz
  obtain ⟨h, hh, hhe⟩ := exists_isCoCartesian_comp hf hg hφ hψ
  let F := FinPointed.inertActiveFactorizationData (φ ≫ ψ)
  obtain ⟨w, k₁, hk₁, hk₁e, hw⟩ := exists_isCoCartesian_lift_edgeMk hy' F.i
  have hwP := mem_fullSubcategory_of_isCoCartesian_of_inert hy k₁ hk₁
    ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hk₁e).2 F.hi)
  obtain ⟨u, k₂, hk₂, hk₂e, hu⟩ := exists_isCoCartesian_lift_edgeMk hw F.p
  have hPu := hT hwP k₂ hk₂ ((nerve.morphismProperty_edge_hom_iff FinPointed.active hk₂e).2 F.hp) hu
  obtain ⟨h', hh', hh'e⟩ := exists_isCoCartesian_comp hk₁ hk₂ hk₁e hk₂e
  exact hP.of_isCoCartesian hh' hh (by rw [hh'e, hhe, F.fac]) hu hz hPu

/-- The `q`-coCartesian edge starting at a vertex of `C^⊗_P` over an edge of `N(Fin_*)`, as an edge
of `C^⊗_P`. -/
private lemma IsTensorClosed.exists_isCoCartesian_lift [CoCartesianFibration q]
    (hP : IsInvariant q P) (hT : IsTensorClosed q P) {x : (fullSubcategory q P : SSet) _⦋0⦌}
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
theorem IsTensorClosed.coCartesianFibration [CoCartesianFibration q] (hP : IsInvariant q P)
    (hT : IsTensorClosed q P) : CoCartesianFibration ((fullSubcategory q P).ι ≫ q) where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨y, f, hf, hfe⟩ := hT.exists_isCoCartesian_lift hP e
    exact ⟨y, f, Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι hf, hfe⟩

/-- **The coCartesian edges of `C^⊗_P` are the `q`-coCartesian edges** between its vertices, when
`P` is closed under the tensor product. -/
theorem IsTensorClosed.isCoCartesian_iff [CoCartesianFibration q] (hP : IsInvariant q P)
    (hT : IsTensorClosed q P) {x y : (fullSubcategory q P : SSet) _⦋0⦌} (f : Edge x y) :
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
def IsTensorClosed.inclusion [CoCartesianFibration q] (hP : IsInvariant q P)
    (hT : IsTensorClosed q P) :
    SymmetricMonoidalFunctor ((fullSubcategory q P).ι ≫ q) q where
  hom := (fullSubcategory q P).ι
  hom_comp := rfl
  isCoCartesian_map f hf := (hT.isCoCartesian_iff hP f).1 hf

@[simp]
lemma IsTensorClosed.inclusion_hom [CoCartesianFibration q] (hP : IsInvariant q P)
    (hT : IsTensorClosed q P) : (hT.inclusion hP).hom = (fullSubcategory q P).ι :=
  (rfl)

/-! ### Commutative algebra objects -/

/-- **A commutative algebra object of `q` factors through `C^⊗_P` exactly when its underlying
object has `P`**: its value at `⟨n⟩` is the tuple of `n` copies of the underlying object, through
the coCartesian edges over the inert maps `⟨n⟩ ⟶ ⟨1⟩`. -/
theorem range_le_fullSubcategory_iff [InnerFibration q] (hP : IsInvariant q P)
    (A : (InfinityOperad.commAlgebras q : SSet) _⦋0⦌) :
    Subcomplex.range (InfinityOperad.functors.obj₀Equiv A).hom ≤ fullSubcategory q P ↔
      P ((InfinityOperad.commAlgebras.forget q).app _ A) := by
  let s := (InfinityOperad.functors.obj₀Equiv A).hom
  have hs (x : (nerve FinPointed.{u}) _⦋0⦌) : q.app _ (s.app _ x) = x :=
    (InfinityOperad.Hom.app_hom_app _ x).trans rfl
  have hA : (InfinityOperad.commAlgebras.forget q).app _ A = fiber.basePoint q (hs _) :=
    Subtype.ext ((InfinityOperad.commAlgebras.coe_forget_app A).trans
      (fiber.coe_basePoint q _).symm)
  have hrange : Subcomplex.range s ≤ fullSubcategory q P ↔
      ∀ x, s.app _ x ∈ (fullSubcategory q P).obj (op ⦋0⦌) := by
    rw [fullSubcategory_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    simp only [mem_fullEnhancedSubcategory_obj_zero_iff]
  rw [hA, hrange, ← mem_fullSubcategory_iff_of_isInvariant hP]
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
    congrArg (fun F ↦ F.app _ (nerve.edgeMk φ).edge) (InfinityOperad.Hom.hom_comp _)
  exact hP.of_isCoCartesian he hg (hee.trans hφ.symm) (hs _) hz
    ((mem_fullSubcategory_iff_of_isInvariant hP _).1 h)

/-! ### Examples -/

/-- **The unit has `P`**: if `P` is closed under the tensor product, the target of every
`q`-coCartesian edge over the map `⟨0⟩ ⟶ ⟨1⟩` has `P`. -/
lemma IsTensorClosed.prop_of_app_eq_zero (hT : IsTensorClosed q P) {y z : Y _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 0).vertex) (f : Edge y z) (hf : f.IsCoCartesian q)
    (hz : q.app _ z = (FinPointed.mk 1).vertex) : P (fiber.basePoint q hz) := by
  obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
  refine hT (mem_fullSubcategory_of_app_eq_zero hy) f hf ?_ hz
  rw [nerve.morphismProperty_edge_hom_iff FinPointed.active hφ, FinPointed.active_iff]
  -- The source `⟨0⟩` has no element other than the basepoint.
  rw [FinPointed.Hom.isActive_iff]
  exact fun i _ ↦ Subsingleton.elim (α := Fin 1) i 0

/-- The property that always holds is closed under the tensor product. -/
lemma isTensorClosed_top : IsTensorClosed q fun _ ↦ True :=
  fun _ _ _ _ _ _ _ ↦ trivial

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
