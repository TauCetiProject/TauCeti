/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Weight

/-!
# Coordinates in exact Grothendieck groups from finite flags

When every object is filtered by a family with linearly independent classes, the
classes form an integral basis. The coordinates of an object in this basis are exactly
its flag multiplicities. More generally, to read the coordinates of one filtered
object in a given basis we only need the basis vectors to be the prescribed classes.
For a full abelian subcategory with its abelian exact structure,
`Module.Basis.repr_eq_card_of_isLabeling_ι` also counts the labels of a flag
in the ambient category.
-/

public section

namespace TauCeti.ExactK0

open CategoryTheory CategoryTheory.Limits ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] {E : ExactStructure C} {ι : Type*} {Θ : ι → C} {X : C}

/-- The class of a filtered object belongs to the integral span of its allowed factors. -/
theorem of_mem_span_of_hasFiniteFlag
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    (of X : ExactK0 E) ∈ Submodule.span ℤ (Set.range fun i ↦ (of (Θ i) : ExactK0 E)) := by
  rw [hX.exactK0_of_eq_linearCombination]
  refine Submodule.linearCombination_mem _ ?_ _
  exact fun i ↦ Submodule.subset_span ⟨i, rfl⟩

/-- Classes of a family filtering the whole category generate the exact Grothendieck group. -/
theorem span_eq_top_of_hasFiniteFlag
    (hf : ∀ X, E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    Submodule.span ℤ (Set.range fun i ↦ (of (Θ i) : ExactK0 E)) = ⊤ := by
  refine top_unique fun x hx ↦ ?_
  clear hx
  induction x using ExactK0.induction_on with
  | zero => exact Submodule.zero_mem _
  | of X => exact of_mem_span_of_hasFiniteFlag (hf X)
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | neg _ ha => exact Submodule.neg_mem _ ha

/-- The basis of exact `K₀` supplied by an independent family filtering every object. -/
noncomputable def basisOfFiniteFlags
    (h : LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)))
    (hf : ∀ X, E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    Module.Basis ι ℤ (ExactK0 E) :=
  Module.Basis.mk h (span_eq_top_of_hasFiniteFlag hf).ge

/-- The basis vector of a label is the class of its representative. -/
@[simp]
lemma basisOfFiniteFlags_apply
    (h : LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)))
    (hf : ∀ X, E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) (i : ι) :
    basisOfFiniteFlags h hf i = of (Θ i) :=
  Module.Basis.mk_apply _ _ _

/-- Even if only `X` is known to have a flag, its coordinates in any basis of the
prescribed classes are its natural multiplicities viewed as integers. -/
theorem _root_.Module.Basis.repr_of_hasFiniteFlag (b : Module.Basis ι ℤ (ExactK0 E))
    (hb : ∀ i, b i = of (Θ i))
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) (i : ι) :
    b.repr (of X) i = (hX.multiplicities i : ℤ) := by
  let a : AdditiveInvariant E ℤ :=
    ⟨fun Y ↦ b.repr (of Y) i, fun _ hs ↦ by rw [of_conflation hs, map_add, add_apply]⟩
  have off (j : ι) (hj : j ≠ i) : a.obj (Θ j) = 0 := by
    simp only [a, ← hb, b.repr_self, Finsupp.single_eq_of_ne hj.symm]
  have diag : a.obj (Θ i) = 1 := by simp only [a, ← hb, b.repr_self, Finsupp.single_eq_same]
  exact (hX.obj_eq_nsmul_multiplicities a i off).trans (by rw [diag, nsmul_eq_mul, mul_one])

/-- Suppose the classes of `Θ i` form a basis for the Grothendieck group of a full abelian
subcategory with its abelian exact structure. The coordinate of the class of `X` at `i`
counts the pieces labelled `i` in any labelled flag of `X.obj` in the ambient category.
The images of the basis vectors in the ambient Grothendieck group need not be independent. -/
theorem _root_.Module.Basis.repr_eq_card_of_isLabeling_ι [DecidableEq ι]
    {A : Type*} [Category* A] [Abelian A] {Q : ObjectProperty A}
    [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels] [Q.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w} Q.FullSubcategory]
    {E : ExactStructure Q.FullSubcategory} {Θ : ι → Q.FullSubcategory} {X : Q.FullSubcategory}
    (b : Module.Basis ι ℤ (ExactK0 E)) (hE : E = abelian Q.FullSubcategory)
    (hb : ∀ i, b i = of (Θ i))
    {P : ObjectProperty A} {n : ℕ} {F : FiniteFlag (abelian A) P X.obj n} {l : Fin n → ι}
    (hl : F.IsLabeling (fun i ↦ (Θ i).obj) l) (i : ι) :
    b.repr (of X) i = ((Finset.univ.filter fun k ↦ l k = i).card : ℤ) := by
  subst E
  have e := (FiniteFlag.isLabeling_iff ..).mp hl
  obtain ⟨G, hG⟩ := F.exists_inverseImage_ι fun k ↦
    Q.prop_of_iso (e k).some.symm (Θ (l k)).property
  have hl' : G.IsLabeling Θ l := (FiniteFlag.isLabeling_iff ..).mpr fun k ↦
    ⟨Q.isoMk (eqToIso (hG k) ≪≫ (e k).some)⟩
  have hs := b.linearIndependent.restrict_scalars' ℕ
  rw [funext hb] at hs
  rw [b.repr_of_hasFiniteFlag hb hl'.hasFiniteFlag,
    hl'.hasFiniteFlag.multiplicities_apply_eq_card hs hl']

/-- The basis from the filtration reads off every multiplicity. -/
@[simp]
theorem basisOfFiniteFlags_repr_of
    (h : LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)))
    (hf : ∀ X, E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) (X : C) (i : ι) :
    (basisOfFiniteFlags h hf).repr (of X) i = ((hf X).multiplicities i : ℤ) :=
  (basisOfFiniteFlags h hf).repr_of_hasFiniteFlag (basisOfFiniteFlags_apply h hf) (hf X) i

end TauCeti.ExactK0
