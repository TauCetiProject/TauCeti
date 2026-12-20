/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import TauCeti.Algebra.Homology.Ext.Opposite

/-!
# Ext-orthogonal subcategories of an abelian category

Let `C` be an abelian category and `P` a property of objects of `C`. The objects `X` with
`Extⁿ(X, Y) = 0` for every `Y` satisfying `P` form the `Ext`-left-orthogonal
`P.extLeftOrthogonal n`. The objects `Y` with `Extⁿ(X, Y) = 0` for every `X` satisfying `P` form
`P.extRightOrthogonal n`. Both properties and their intersections over all positive degrees are
closed under extensions, isomorphisms, retracts and finite biproducts. The
positive left orthogonal is closed under kernels of epimorphisms between its objects, and the
positive right orthogonal is closed under cokernels of monomorphisms between its objects.

The degreewise left orthogonal carries the exact structure inherited from `C`. In degree one,
a projective object `Q` of `C` satisfying `P` is both projective and injective for this exact
structure. Every inflation `X ↪ Y` in the orthogonal has a cokernel `Z` with `Ext¹(Z, Q) = 0`,
so morphisms `X ⟶ Q` extend along it. For `P` the projective objects, this is the setting of
complete resolutions by projectives.

## Main definitions

* `CategoryTheory.ObjectProperty.extLeftOrthogonal` and
  `CategoryTheory.ObjectProperty.extRightOrthogonal` are the degreewise orthogonals.
* `CategoryTheory.ObjectProperty.positiveExtLeftOrthogonal` and
  `CategoryTheory.ObjectProperty.positiveExtRightOrthogonal` impose vanishing in all positive
  degrees.
* `CategoryTheory.ObjectProperty.extLeftOrthogonalExactStructure`: its exact structure, inherited
  from the abelian structure of `C`.

## Main results

* `CategoryTheory.ObjectProperty.isExtensionClosed_extLeftOrthogonal`: the orthogonal is closed
  under extensions.
* `CategoryTheory.ObjectProperty.gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal`
  relates the two positive orthogonals by a Galois connection with the opposite order.
* `CategoryTheory.ObjectProperty.positiveExtLeftOrthogonal_kernel` and
  `CategoryTheory.ObjectProperty.positiveExtRightOrthogonal_cokernel` give the kernel and
  cokernel closure of the positive orthogonals.
* `extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi` and
  `extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_exists_mono`
  deduce positive orthogonality from degree one by dimension shifting.
* `CategoryTheory.ObjectProperty.extLeftOrthogonalExactStructure_conflation_iff`: its conflations
  are the short exact sequences of `C`.
* `CategoryTheory.ObjectProperty.isProjective_extLeftOrthogonalExactStructure` and
  `CategoryTheory.ObjectProperty.isInjective_extLeftOrthogonalExactStructure`: in degree one, a
  projective object of `C` satisfying `P` is projective and injective for this exact structure.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti ZeroObject

universe w w' v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- The `Ext`-left-orthogonal of `P` in degree `n`: the objects `X` with `Extⁿ(X, Y) = 0` for every
`Y` satisfying `P`. -/
def extLeftOrthogonal (n : ℕ) : ObjectProperty C :=
  fun X ↦ ∀ ⦃Y : C⦄, P Y → ∀ x : Ext.{w} X Y n, x = 0

/-- The `Ext`-right-orthogonal of `P` in degree `n` consists of the objects `Y` with
`Extⁿ(X, Y) = 0` for every `X` satisfying `P`. -/
def extRightOrthogonal (n : ℕ) : ObjectProperty C :=
  fun Y ↦ ∀ ⦃X : C⦄, P X → ∀ x : Ext.{w} X Y n, x = 0

variable {P} in
/-- An object lies in the `Ext`-left-orthogonal of `P` in degree `n` when it has no `n`-th
extensions by objects satisfying `P`. -/
theorem extLeftOrthogonal_iff {n : ℕ} {X : C} :
    P.extLeftOrthogonal n X ↔ ∀ ⦃Y : C⦄, P Y → ∀ x : Ext.{w} X Y n, x = 0 :=
  Iff.rfl

variable {P} in
/-- An object `Y` lies in the `Ext`-right-orthogonal of `P` in degree `n` exactly when every
`n`-th extension of an object satisfying `P` by `Y` vanishes. -/
theorem extRightOrthogonal_iff {n : ℕ} {Y : C} :
    P.extRightOrthogonal n Y ↔ ∀ ⦃X : C⦄, P X → ∀ x : Ext.{w} X Y n, x = 0 :=
  Iff.rfl

/-- A projective object has no extensions of positive degree, so it lies in every positive
`Ext`-left-orthogonal. -/
theorem extLeftOrthogonal_of_projective (X : C) [Projective X] (n : ℕ) :
    P.extLeftOrthogonal (n + 1) X :=
  fun _ _ x ↦ Ext.eq_zero_of_projective x

/-- An injective object has no extensions of positive degree into it. -/
theorem extRightOrthogonal_of_injective (Y : C) [Injective Y] (n : ℕ) :
    P.extRightOrthogonal (n + 1) Y :=
  fun _ _ x ↦ Ext.eq_zero_of_injective x

/-- **Extension closure**: the `Ext`-left-orthogonal of `P` is closed under extensions. -/
theorem isExtensionClosed_extLeftOrthogonal (n : ℕ) :
    (ExactStructure.abelian C).IsExtensionClosed (P.extLeftOrthogonal n) where
  prop_X₂ {S} hS h₁ h₃ Y hY x := by
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂
      ((ExactStructure.abelian_conflation S).1 hS) Y x (h₁ hY _)
    rw [h₃ hY y, Ext.comp_zero]

instance (n : ℕ) : (P.extLeftOrthogonal n).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).1 (P.isExtensionClosed_extLeftOrthogonal n)

instance (n : ℕ) : (P.extRightOrthogonal n).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ X hX x := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ X hS x (h₃ hX _)
    rw [h₁ hX y, Ext.zero_comp]

instance (n : ℕ) : (P.extLeftOrthogonal n).ContainsZero :=
  ⟨0, isZero_zero C, fun _ _ _ ↦ (subsingleton_ext_of_isZero_left (isZero_zero C) _ n).elim _ _⟩

instance (n : ℕ) : (P.extRightOrthogonal n).ContainsZero :=
  ⟨0, isZero_zero C, fun _ _ _ ↦ (subsingleton_ext_of_isZero_right _ (isZero_zero C) n).elim _ _⟩

instance (n : ℕ) : (P.extLeftOrthogonal n).IsStableUnderRetracts where
  of_retract r h _ hY x := by
    calc
      x = (Ext.mk₀ r.i).comp ((Ext.mk₀ r.r).comp x (zero_add n)) (zero_add n) := by
        rw [Ext.mk₀_comp_mk₀_assoc, r.retract, Ext.mk₀_id_comp]
      _ = 0 := by rw [h hY ((Ext.mk₀ r.r).comp x (zero_add n)), Ext.comp_zero]

instance (n : ℕ) : (P.extRightOrthogonal n).IsStableUnderRetracts where
  of_retract r h _ hX x := by
    calc
      x = (x.comp (Ext.mk₀ r.i) (add_zero n)).comp (Ext.mk₀ r.r) (add_zero n) := by
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, r.retract, Ext.comp_mk₀_id]
      _ = 0 := by rw [h hX (x.comp (Ext.mk₀ r.i) (add_zero n)), Ext.zero_comp]

instance (n : ℕ) : (P.extLeftOrthogonal n).IsClosedUnderIsomorphisms :=
  (P.isExtensionClosed_extLeftOrthogonal n).isClosedUnderIsomorphisms

instance (n : ℕ) : (P.extLeftOrthogonal n).IsClosedUnderBinaryProducts :=
  (P.isExtensionClosed_extLeftOrthogonal n).isClosedUnderBinaryProducts

/-! ### Positive Ext orthogonals -/

/-- The left orthogonal of `P` in all positive `Ext` degrees. -/
def positiveExtLeftOrthogonal : ObjectProperty C :=
  ⨅ n : ℕ, P.extLeftOrthogonal (n + 1)

/-- The right orthogonal of `P` in all positive `Ext` degrees. -/
def positiveExtRightOrthogonal : ObjectProperty C :=
  ⨅ n : ℕ, P.extRightOrthogonal (n + 1)

variable {P} in
/-- An object is in the positive `Ext`-left-orthogonal of `P` exactly when it is in the
degreewise left orthogonal in every positive degree. -/
theorem positiveExtLeftOrthogonal_iff {X : C} :
    P.positiveExtLeftOrthogonal X ↔ ∀ n : ℕ, P.extLeftOrthogonal (n + 1) X := by
  simp only [positiveExtLeftOrthogonal, iInf_apply, iInf_Prop_eq]

variable {P} in
/-- An object is in the positive `Ext`-right-orthogonal of `P` exactly when it is in the
degreewise right orthogonal in every positive degree. -/
theorem positiveExtRightOrthogonal_iff {Y : C} :
    P.positiveExtRightOrthogonal Y ↔ ∀ n : ℕ, P.extRightOrthogonal (n + 1) Y := by
  simp only [positiveExtRightOrthogonal, iInf_apply, iInf_Prop_eq]

/-- Objects satisfying `P` are left orthogonal to its positive `Ext`-right-orthogonal in
every positive degree. -/
theorem le_extLeftOrthogonal_positiveExtRightOrthogonal (n : ℕ) :
    P ≤ P.positiveExtRightOrthogonal.extLeftOrthogonal (n + 1) := by
  intro X hX
  refine extLeftOrthogonal_iff.2 ?_
  intro Y hY x
  exact extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 hY n) hX x

/-- Objects satisfying `P` are right orthogonal to its positive `Ext`-left-orthogonal in
every positive degree. -/
theorem le_extRightOrthogonal_positiveExtLeftOrthogonal (n : ℕ) :
    P ≤ P.positiveExtLeftOrthogonal.extRightOrthogonal (n + 1) := by
  intro Y hY
  refine extRightOrthogonal_iff.2 ?_
  intro X hX x
  exact extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hX n) hY x

/-- An object property is contained in the positive `Ext`-left-orthogonal of its positive
`Ext`-right-orthogonal. -/
theorem le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal :
    P ≤ P.positiveExtRightOrthogonal.positiveExtLeftOrthogonal :=
  le_iInf P.le_extLeftOrthogonal_positiveExtRightOrthogonal

/-- An object property is contained in the positive `Ext`-right-orthogonal of its positive
`Ext`-left-orthogonal. -/
theorem le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal :
    P ≤ P.positiveExtLeftOrthogonal.positiveExtRightOrthogonal :=
  le_iInf P.le_extRightOrthogonal_positiveExtLeftOrthogonal

/-- The positive right and left Ext orthogonals form a Galois connection between object properties
and their opposite order. -/
theorem gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal :
    GaloisConnection (OrderDual.toDual (α := ObjectProperty C) ∘ positiveExtRightOrthogonal.{w})
      (positiveExtLeftOrthogonal.{w} ∘ OrderDual.ofDual) := by
  intro P Q
  simp only [Function.comp_apply, ← OrderDual.ofDual_le_ofDual, OrderDual.ofDual_toDual]
  constructor
  · intro h X hX
    exact positiveExtLeftOrthogonal_iff.2 fun n ↦ extLeftOrthogonal_iff.2 fun Y hY e ↦
      extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 (h Y hY) n) hX e
  · intro h Y hY
    exact positiveExtRightOrthogonal_iff.2 fun n ↦ extRightOrthogonal_iff.2 fun X hX e ↦
      extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 (h X hX) n) hY e

/-- A class is contained in the positive right orthogonal of another class exactly when
the latter is contained in the positive left orthogonal of the former. -/
theorem le_positiveExtRightOrthogonal_iff (Q : ObjectProperty C) :
    Q ≤ P.positiveExtRightOrthogonal.{w} ↔ P ≤ Q.positiveExtLeftOrthogonal.{w} :=
  OrderDual.toDual_le_toDual.symm.trans
    (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal P (OrderDual.toDual Q))

/-- The positive left Ext orthogonal is also a lower adjoint to the positive right
Ext orthogonal when the codomain carries the opposite order. -/
theorem gc_positiveExtLeftOrthogonal_positiveExtRightOrthogonal :
    GaloisConnection (OrderDual.toDual (α := ObjectProperty C) ∘ positiveExtLeftOrthogonal.{w})
      (positiveExtRightOrthogonal.{w} ∘ OrderDual.ofDual) := by
  intro P Q
  simp only [Function.comp_apply, ← OrderDual.ofDual_le_ofDual, OrderDual.ofDual_toDual]
  exact (le_positiveExtRightOrthogonal_iff (OrderDual.ofDual Q) P).symm

section Opposite

variable [HasExt.{w'} Cᵒᵖ]

/-- Opposition exchanges the left and right Ext orthogonals in any fixed degree. -/
theorem extLeftOrthogonal_op (n : ℕ) :
    P.op.extLeftOrthogonal.{w'} n = (P.extRightOrthogonal.{w} n).op := by
  ext M
  rw [extLeftOrthogonal_iff, op_iff, extRightOrthogonal_iff]
  symm
  refine (Opposite.equivToOpposite (α := C)).forall_congr fun X ↦ ?_
  rw [Opposite.equivToOpposite_coe, op_iff, Opposite.unop_op]
  refine forall_congr' fun _ ↦ ?_
  let e := Ext.opAddEquiv X M.unop n
  exact e.toEquiv.forall_congr fun _ ↦ e.map_eq_zero_iff.symm

/-- The positive left Ext orthogonal in the opposite category is the opposite of the
positive right Ext orthogonal. -/
theorem positiveExtLeftOrthogonal_op :
    P.op.positiveExtLeftOrthogonal.{w'} = P.positiveExtRightOrthogonal.{w}.op := by
  ext M
  simp only [positiveExtLeftOrthogonal_iff, extLeftOrthogonal_op.{w, w'}, op_iff,
    positiveExtRightOrthogonal_iff]

/-- Opposing both classes reverses the direction of positive Ext orthogonality. -/
theorem op_le_positiveExtLeftOrthogonal_iff (W : ObjectProperty C) :
    W.op ≤ P.op.positiveExtLeftOrthogonal.{w'} ↔ W ≤ P.positiveExtRightOrthogonal.{w} := by
  rw [positiveExtLeftOrthogonal_op.{w, w'}, op_monotone_iff]

/-- The positive right Ext orthogonal in the opposite category is the opposite of the
positive left Ext orthogonal. -/
theorem positiveExtRightOrthogonal_op :
    P.op.positiveExtRightOrthogonal.{w'} = P.positiveExtLeftOrthogonal.{w}.op := by
  refine eq_of_forall_le_iff fun Q ↦ ?_
  rw [← Q.op_unop, le_positiveExtRightOrthogonal_iff,
    op_le_positiveExtLeftOrthogonal_iff.{w, w'}, op_monotone_iff,
    le_positiveExtRightOrthogonal_iff]

end Opposite

/-- Enlarging an object property shrinks its positive right Ext orthogonal. -/
theorem positiveExtRightOrthogonal_antitone :
    Antitone (positiveExtRightOrthogonal.{w} (C := C)) :=
  gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.monotone_l

/-- Enlarging an object property shrinks its positive left Ext orthogonal. -/
theorem positiveExtLeftOrthogonal_antitone :
    Antitone (positiveExtLeftOrthogonal.{w} (C := C)) :=
  gc_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.monotone_l

/-- The order on right perpendiculars is the reverse of the order on their left
perpendiculars. In particular this compares tilting classes via their resolving classes. -/
theorem positiveExtRightOrthogonal_le_positiveExtRightOrthogonal_iff (Q : ObjectProperty C) :
    P.positiveExtRightOrthogonal.{w} ≤ Q.positiveExtRightOrthogonal ↔
      Q.positiveExtRightOrthogonal.positiveExtLeftOrthogonal ≤
        P.positiveExtRightOrthogonal.positiveExtLeftOrthogonal := by
  refine ⟨fun h ↦ positiveExtLeftOrthogonal_antitone h, fun h ↦ ?_⟩
  exact (le_positiveExtRightOrthogonal_iff _ _).2
    (Q.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.trans h)

/-- Inclusion of left perpendiculars is equivalent to reverse inclusion of their right
perpendiculars, as in the cotilting correspondence. -/
theorem positiveExtLeftOrthogonal_le_positiveExtLeftOrthogonal_iff (Q : ObjectProperty C) :
    P.positiveExtLeftOrthogonal.{w} ≤ Q.positiveExtLeftOrthogonal ↔
      Q.positiveExtLeftOrthogonal.positiveExtRightOrthogonal ≤
        P.positiveExtLeftOrthogonal.positiveExtRightOrthogonal := by
  refine ⟨fun h ↦ positiveExtRightOrthogonal_antitone h, fun h ↦ ?_⟩
  exact (le_positiveExtRightOrthogonal_iff _ _).1
    (Q.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.trans h)

/-- Degree-one right orthogonality implies vanishing in all positive degrees if every
higher extension of an object satisfying `P` pulls back to zero along an epimorphism
whose kernel satisfies `P`. -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi
    (h : ∀ (n : ℕ) {X Y : C}, P X → ∀ e : Ext.{w} X Y (n + 2),
      ∃ (Z : C) (f : Z ⟶ X), Epi f ∧ P (kernel f) ∧ (Ext.mk₀ f).comp e (zero_add _) = 0) :
    P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  apply le_antisymm
  · intro Y hY
    refine positiveExtRightOrthogonal_iff.2 fun n ↦ ?_
    induction n with
    | zero => exact hY
    | succ n ih =>
      intro X hX e
      obtain ⟨Z, f, _, hK, hf⟩ := h n hX e
      let hS := kernelSequence_shortExact f
      have hd : 1 + (n + 1) = n + 2 := Nat.add_comm 1 (n + 1)
      obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS Y e hf hd
      -- The first and last terms of the kernel sequence are `kernel f` and `X`.
      have ha₀ : a = 0 := ih hK (show Ext.{w} (kernel f) Y (n + 1) from a)
      have he₀ : hS.extClass.comp a hd = 0 := by simp only [ha₀, Ext.comp_zero]
      exact ha.symm.trans he₀
  · exact fun Y hY ↦ positiveExtRightOrthogonal_iff.1 hY 0

/-- Degree-one left orthogonality implies vanishing in all positive degrees if every
higher extension by an object satisfying `P` pushes forward to zero along a monomorphism
whose cokernel satisfies `P`. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_exists_mono
    (h : ∀ (n : ℕ) {X Y : C}, P Y → ∀ e : Ext.{w} X Y (n + 2),
      ∃ (Z : C) (f : Y ⟶ Z), Mono f ∧ P (cokernel f) ∧ e.comp (Ext.mk₀ f) (add_zero _) = 0) :
    P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  apply le_antisymm
  · intro X hX
    refine positiveExtLeftOrthogonal_iff.2 fun n ↦ ?_
    induction n with
    | zero => exact hX
    | succ n ih =>
      intro Y hY e
      obtain ⟨Z, f, _, hK, hf⟩ := h n hY e
      let hS := cokernelSequence_shortExact f
      have hd : n + 1 + 1 = n + 2 := Nat.add_assoc n 1 1
      obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hS e hf hd
      -- The first and last terms of the cokernel sequence are `Y` and `cokernel f`.
      have ha₀ : a = 0 := ih hK (show Ext.{w} X (cokernel f) (n + 1) from a)
      have he₀ : a.comp hS.extClass hd = 0 := by simp only [ha₀, Ext.zero_comp]
      exact ha.symm.trans he₀
  · exact fun X hX ↦ positiveExtLeftOrthogonal_iff.1 hX 0

/-- Every projective object lies in the positive `Ext`-left-orthogonal of `P`. -/
theorem positiveExtLeftOrthogonal_of_projective (X : C) [Projective X] :
    P.positiveExtLeftOrthogonal X :=
  positiveExtLeftOrthogonal_iff.2 fun n ↦ P.extLeftOrthogonal_of_projective X n

/-- Every injective object lies in the positive `Ext`-right-orthogonal of `P`. -/
theorem positiveExtRightOrthogonal_of_injective (Y : C) [Injective Y] :
    P.positiveExtRightOrthogonal Y :=
  positiveExtRightOrthogonal_iff.2 fun n ↦ P.extRightOrthogonal_of_injective Y n

instance : P.positiveExtLeftOrthogonal.IsStableUnderRetracts := by
  unfold positiveExtLeftOrthogonal
  infer_instance

instance : P.positiveExtRightOrthogonal.IsStableUnderRetracts := by
  unfold positiveExtRightOrthogonal
  infer_instance

instance : P.positiveExtLeftOrthogonal.ContainsZero where
  exists_zero := ⟨0, isZero_zero C,
    positiveExtLeftOrthogonal_iff.2 fun n ↦ (P.extLeftOrthogonal (n + 1)).prop_zero⟩

instance : P.positiveExtRightOrthogonal.ContainsZero where
  exists_zero := ⟨0, isZero_zero C,
    positiveExtRightOrthogonal_iff.2 fun n ↦ (P.extRightOrthogonal (n + 1)).prop_zero⟩

instance : P.positiveExtLeftOrthogonal.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    simp only [positiveExtLeftOrthogonal_iff] at h₁ h₃ ⊢
    exact fun n ↦ (P.extLeftOrthogonal (n + 1)).prop_X₂_of_shortExact hS (h₁ n) (h₃ n)

instance : P.positiveExtRightOrthogonal.IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    simp only [positiveExtRightOrthogonal_iff] at h₁ h₃ ⊢
    exact fun n ↦ (P.extRightOrthogonal (n + 1)).prop_X₂_of_shortExact hS (h₁ n) (h₃ n)

variable {P} in
/-- In a short exact sequence, left orthogonality of the middle term in degree `n` and of the
last term in degree `n + 1` implies left orthogonality of the first term in degree `n`. -/
theorem extLeftOrthogonal_prop_X₁_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {n : ℕ} (h₂ : P.extLeftOrthogonal n S.X₂) (h₃ : P.extLeftOrthogonal (n + 1) S.X₃) :
    P.extLeftOrthogonal n S.X₁ := by
  intro Y hY x
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x (Nat.one_add n) (h₃ hY _)
  rw [h₂ hY y, Ext.comp_zero]

variable {P} in
/-- In a short exact sequence, right orthogonality of the middle term in degree `n` and of the
first term in degree `n + 1` implies right orthogonality of the last term in degree `n`. -/
theorem extRightOrthogonal_prop_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {n : ℕ} (h₁ : P.extRightOrthogonal (n + 1) S.X₁) (h₂ : P.extRightOrthogonal n S.X₂) :
    P.extRightOrthogonal n S.X₃ := by
  intro X hX x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X hS x rfl (h₁ hX _)
  rw [h₂ hX y, Ext.zero_comp]

variable {P} in
/-- If the middle and last terms of a short exact sequence are in the positive
`Ext`-left-orthogonal, then so is its first term. -/
theorem positiveExtLeftOrthogonal_prop_X₁_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : P.positiveExtLeftOrthogonal S.X₂) (h₃ : P.positiveExtLeftOrthogonal S.X₃) :
    P.positiveExtLeftOrthogonal S.X₁ := by
  simp only [positiveExtLeftOrthogonal_iff] at h₂ h₃ ⊢
  exact fun n ↦ extLeftOrthogonal_prop_X₁_of_shortExact hS (h₂ n) (h₃ (n + 1))

variable {P} in
/-- If the first and middle terms of a short exact sequence are in the positive
`Ext`-right-orthogonal, then so is its last term. -/
theorem positiveExtRightOrthogonal_prop_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : P.positiveExtRightOrthogonal S.X₁) (h₂ : P.positiveExtRightOrthogonal S.X₂) :
    P.positiveExtRightOrthogonal S.X₃ := by
  simp only [positiveExtRightOrthogonal_iff] at h₁ h₂ ⊢
  exact fun n ↦ extRightOrthogonal_prop_X₃_of_shortExact hS (h₁ (n + 1)) (h₂ n)

variable {P} in
/-- The positive `Ext`-left-orthogonal is closed under kernels of epimorphisms between
its objects. -/
theorem positiveExtLeftOrthogonal_kernel {Y Z : C} (p : Y ⟶ Z) [Epi p]
    (hY : P.positiveExtLeftOrthogonal Y) (hZ : P.positiveExtLeftOrthogonal Z) :
    P.positiveExtLeftOrthogonal (kernel p) :=
  positiveExtLeftOrthogonal_prop_X₁_of_shortExact (kernelSequence_shortExact p) hY hZ

variable {P} in
/-- The positive `Ext`-right-orthogonal is closed under cokernels of monomorphisms between
its objects. -/
theorem positiveExtRightOrthogonal_cokernel {X Y : C} (i : X ⟶ Y) [Mono i]
    (hX : P.positiveExtRightOrthogonal X) (hY : P.positiveExtRightOrthogonal Y) :
    P.positiveExtRightOrthogonal (cokernel i) :=
  positiveExtRightOrthogonal_prop_X₃_of_shortExact (cokernelSequence_shortExact i) hX hY

/-! ### Exact structure on the degreewise left orthogonal -/

/-- The exact structure on the `Ext`-left-orthogonal of `P` in degree `n`, inherited from the
abelian structure of `C`. -/
noncomputable abbrev extLeftOrthogonalExactStructure (n : ℕ) :
    ExactStructure (P.extLeftOrthogonal n).FullSubcategory :=
  (ExactStructure.abelian C).fullSubcategory _ (P.isExtensionClosed_extLeftOrthogonal n)

/-- The conflations of `P.extLeftOrthogonalExactStructure n` are the short exact sequences of
`C`. -/
theorem extLeftOrthogonalExactStructure_conflation_iff {n : ℕ}
    (S : ShortComplex (P.extLeftOrthogonal n).FullSubcategory) :
    (P.extLeftOrthogonalExactStructure n).Conflation S ↔
      (S.map (P.extLeftOrthogonal n).ι).ShortExact := by
  rw [ExactStructure.fullSubcategory_conflation_iff, ExactStructure.abelian_conflation]

/-- A projective object of `C` is projective for the exact structure on an `Ext`-left-orthogonal,
by `TauCeti.ExactStructure.isProjective_fullSubcategory_of_isProjective`. -/
theorem isProjective_extLeftOrthogonalExactStructure {n : ℕ} (Q : C) [Projective Q]
    (hQ : P.extLeftOrthogonal n Q) :
    (P.extLeftOrthogonalExactStructure n).isProjective ⟨Q, hQ⟩ :=
  ExactStructure.isProjective_fullSubcategory_of_isProjective _ _
    ((ExactStructure.abelian_isProjective_iff Q).2 inferInstance)

/-- An object of the degree-one `Ext`-left-orthogonal of `P` that satisfies `P` is injective for
its exact structure: the cokernel `Z` of an inflation satisfies `Ext¹(Z, Q) = 0`, so morphisms to
`Q` extend along the inflation. -/
theorem isInjective_extLeftOrthogonalExactStructure (Q : C) (hQ : P.extLeftOrthogonal 1 Q)
    (hPQ : P Q) : (P.extLeftOrthogonalExactStructure 1).isInjective ⟨Q, hQ⟩ := by
  refine ExactStructure.isInjective_iff.2 fun X Y i hi f ↦ ?_
  obtain ⟨Z, p, hz, hc⟩ := (ConflationClass.isInflation_iff _ i).1 hi
  obtain ⟨g, hg⟩ := ((P.extLeftOrthogonalExactStructure_conflation_iff _).1 hc)
    |>.exists_f_comp_eq_of_ext_eq_zero (Z.property hPQ) f.hom
  exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

end CategoryTheory.ObjectProperty
