/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.Abelian

import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Order.WithBot

/-!
# Bounded projective dimension subcategories and small finitistic dimension

This file studies the object properties `𝒫_{≤ n}` and `𝒫_{< ∞}` of objects of bounded or finite
projective dimension in an abelian category `C`, together with their injective duals `ℐ_{≤ n}` and
`ℐ_{< ∞}`, and defines the small finitistic dimension `CategoryTheory.Abelian.finitisticDimension`.

The classes `hasProjectiveDimensionLE C n` and `hasFiniteProjectiveDimension C` are closed under
retracts, extensions, finite products, finite coproducts, and kernels of epimorphisms between their
objects; when `C` has enough projectives, they are Auslander–Reiten resolving. Dually,
`hasInjectiveDimensionLE C n` and `hasFiniteInjectiveDimension C` are closed under retracts,
extensions, finite products, finite coproducts, and cokernels of monomorphisms, and are
Auslander–Reiten coresolving when `C` has enough injectives. Moreover,
`hasFiniteProjectiveDimension` and `hasFiniteInjectiveDimension` are closed classes
(`IsClosedClass`).

The small finitistic dimension `Abelian.finitisticDimension C` is the supremum of
`projectiveDimension X` over objects `X` with `projectiveDimension X < ⊤`. It is bounded above by
`Abelian.globalDimension C`, agrees with it whenever `globalDimension C < ⊤`, is invariant under
equivalences of abelian categories, and satisfies `finitisticDimension Cᵒᵖ = ⨆ X, ...` over objects
of finite injective dimension.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Adv. Math. 86 (1991), 111–152, §3.
-/

public section

open CategoryTheory Limits Opposite ZeroObject

namespace CategoryTheory.ObjectProperty

variable (C : Type*) [Category* C] [Abelian C]

/-- The object property `𝒫_{≤ n}` of objects of projective dimension at most `n`. -/
def hasProjectiveDimensionLE (n : ℕ) : ObjectProperty C :=
  fun X ↦ HasProjectiveDimensionLE X n

/-- The object property `𝒫_{< ∞}` of objects of finite projective dimension. -/
def hasFiniteProjectiveDimension : ObjectProperty C :=
  fun X ↦ projectiveDimension X < ⊤

/-- The object property `ℐ_{≤ n}` of objects of injective dimension at most `n`. -/
def hasInjectiveDimensionLE (n : ℕ) : ObjectProperty C :=
  fun X ↦ HasInjectiveDimensionLE X n

/-- The object property `ℐ_{< ∞}` of objects of finite injective dimension. -/
def hasFiniteInjectiveDimension : ObjectProperty C :=
  fun X ↦ injectiveDimension X < ⊤

variable {C}

/-- Membership in `hasProjectiveDimensionLE C n`. -/
@[simp]
theorem hasProjectiveDimensionLE_iff (n : ℕ) (X : C) :
    hasProjectiveDimensionLE C n X ↔ HasProjectiveDimensionLE X n :=
  (Iff.rfl)

/-- Membership in `hasFiniteProjectiveDimension C`. -/
@[simp]
theorem hasFiniteProjectiveDimension_iff (X : C) :
    hasFiniteProjectiveDimension C X ↔ projectiveDimension X < ⊤ :=
  (Iff.rfl)

/-- An object has finite projective dimension iff it has projective dimension `≤ n` for some
`n : ℕ`. -/
theorem hasFiniteProjectiveDimension_iff_exists (X : C) :
    hasFiniteProjectiveDimension C X ↔ ∃ n : ℕ, HasProjectiveDimensionLE X n :=
  (hasFiniteProjectiveDimension_iff X).trans <|
    lt_top_iff_ne_top.trans (projectiveDimension_ne_top_iff X)

/-- Membership in `hasInjectiveDimensionLE C n`. -/
@[simp]
theorem hasInjectiveDimensionLE_iff (n : ℕ) (X : C) :
    hasInjectiveDimensionLE C n X ↔ HasInjectiveDimensionLE X n :=
  (Iff.rfl)

/-- Membership in `hasFiniteInjectiveDimension C`. -/
@[simp]
theorem hasFiniteInjectiveDimension_iff (X : C) :
    hasFiniteInjectiveDimension C X ↔ injectiveDimension X < ⊤ :=
  (Iff.rfl)

/-- An object has finite injective dimension iff it has injective dimension `≤ n` for some
`n : ℕ`. -/
theorem hasFiniteInjectiveDimension_iff_exists (X : C) :
    hasFiniteInjectiveDimension C X ↔ ∃ n : ℕ, HasInjectiveDimensionLE X n :=
  (hasFiniteInjectiveDimension_iff X).trans <|
    lt_top_iff_ne_top.trans (injectiveDimension_ne_top_iff X)

/-- Objects of projective dimension `≤ 0` are precisely the projective objects. -/
theorem hasProjectiveDimensionLE_zero_eq_isProjective :
    hasProjectiveDimensionLE C 0 = isProjective C := by
  ext X
  rw [hasProjectiveDimensionLE_iff]
  exact (projective_iff_hasProjectiveDimensionLE_zero X).symm

/-- Objects of injective dimension `≤ 0` are precisely the injective objects. -/
theorem hasInjectiveDimensionLE_zero_eq_isInjective :
    hasInjectiveDimensionLE C 0 = isInjective C := by
  ext X
  rw [hasInjectiveDimensionLE_iff]
  exact (injective_iff_hasInjectiveDimensionLE_zero X).symm

section Opposite

/-- The opposite of `ℐ_{≤ n}` on `C` is `𝒫_{≤ n}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasInjectiveDimensionLE (n : ℕ) :
    (hasInjectiveDimensionLE C n).op = hasProjectiveDimensionLE Cᵒᵖ n := by
  ext X
  exact (hasProjectiveDimensionLE_op_iff X.unop n).symm

/-- The opposite of `𝒫_{≤ n}` on `C` is `ℐ_{≤ n}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasProjectiveDimensionLE (n : ℕ) :
    (hasProjectiveDimensionLE C n).op = hasInjectiveDimensionLE Cᵒᵖ n := by
  ext X
  exact (hasInjectiveDimensionLE_op_iff X.unop n).symm

/-- The opposite of `ℐ_{< ∞}` on `C` is `𝒫_{< ∞}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasFiniteInjectiveDimension :
    (hasFiniteInjectiveDimension C).op = hasFiniteProjectiveDimension Cᵒᵖ := by
  ext X
  simp [hasFiniteProjectiveDimension_iff, hasFiniteInjectiveDimension_iff,
    ← projectiveDimension_op X.unop]

/-- The opposite of `𝒫_{< ∞}` on `C` is `ℐ_{< ∞}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasFiniteProjectiveDimension :
    (hasFiniteProjectiveDimension C).op = hasFiniteInjectiveDimension Cᵒᵖ := by
  ext X
  simp [hasFiniteInjectiveDimension_iff, hasFiniteProjectiveDimension_iff,
    ← injectiveDimension_op X.unop]

end Opposite

section Monotonicity

/-- Monotonicity of `𝒫_{≤ n}` in `n`. -/
theorem hasProjectiveDimensionLE_mono {m n : ℕ} (h : m ≤ n) :
    hasProjectiveDimensionLE C m ≤ hasProjectiveDimensionLE C n := by
  intro X hX
  rw [hasProjectiveDimensionLE_iff] at hX ⊢
  have : HasProjectiveDimensionLT X (m + 1) := hX
  exact hasProjectiveDimensionLT_of_ge X (m + 1) (n + 1) (Nat.add_le_add_right h 1)

/-- Monotonicity of `ℐ_{≤ n}` in `n`. -/
theorem hasInjectiveDimensionLE_mono {m n : ℕ} (h : m ≤ n) :
    hasInjectiveDimensionLE C m ≤ hasInjectiveDimensionLE C n := by
  intro X hX
  rw [hasInjectiveDimensionLE_iff] at hX ⊢
  have : HasInjectiveDimensionLT X (m + 1) := hX
  exact hasInjectiveDimensionLT_of_ge X (m + 1) (n + 1) (Nat.add_le_add_right h 1)

/-- Every object of projective dimension `≤ n` has finite projective dimension. -/
theorem hasProjectiveDimensionLE_le_hasFiniteProjectiveDimension (n : ℕ) :
    hasProjectiveDimensionLE C n ≤ hasFiniteProjectiveDimension C :=
  fun X hX ↦ (hasFiniteProjectiveDimension_iff_exists X).2
    ⟨n, (hasProjectiveDimensionLE_iff n X).1 hX⟩

/-- Every object of injective dimension `≤ n` has finite injective dimension. -/
theorem hasInjectiveDimensionLE_le_hasFiniteInjectiveDimension (n : ℕ) :
    hasInjectiveDimensionLE C n ≤ hasFiniteInjectiveDimension C :=
  fun X hX ↦ (hasFiniteInjectiveDimension_iff_exists X).2
    ⟨n, (hasInjectiveDimensionLE_iff n X).1 hX⟩

/-- `𝒫_{< ∞}` is the union of `𝒫_{≤ n}` over all `n : ℕ`. -/
theorem hasFiniteProjectiveDimension_eq_iSup :
    hasFiniteProjectiveDimension C = ⨆ n : ℕ, hasProjectiveDimensionLE C n := by
  ext X
  rw [hasFiniteProjectiveDimension_iff_exists]
  simp only [iSup_apply, iSup_Prop_eq, hasProjectiveDimensionLE_iff]

/-- `ℐ_{< ∞}` is the union of `ℐ_{≤ n}` over all `n : ℕ`. -/
theorem hasFiniteInjectiveDimension_eq_iSup :
    hasFiniteInjectiveDimension C = ⨆ n : ℕ, hasInjectiveDimensionLE C n := by
  ext X
  rw [hasFiniteInjectiveDimension_iff_exists]
  simp only [iSup_apply, iSup_Prop_eq, hasInjectiveDimensionLE_iff]

end Monotonicity

section ClosureProjectiveLE

variable (n : ℕ)

instance : (hasProjectiveDimensionLE C n).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (hasProjectiveDimensionLE_iff n 0).2 <|
    hasProjectiveDimensionLT_of_ge 0 0 (n + 1) (Nat.zero_le _)⟩

instance : (hasProjectiveDimensionLE C n).IsStableUnderRetracts where
  of_retract {_ Y} r h := by
    rw [hasProjectiveDimensionLE_iff] at h ⊢
    have : HasProjectiveDimensionLT Y (n + 1) := h
    exact r.hasProjectiveDimensionLT (n + 1)

instance : (hasProjectiveDimensionLE C n).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [hasProjectiveDimensionLE_iff] at h₁ h₃ ⊢
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) h₁ h₃

instance : (hasProjectiveDimensionLE C n).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isClosedUnderExtensions _

instance : (hasProjectiveDimensionLE C n).IsClosedUnderBinaryCoproducts :=
  isClosedUnderBinaryCoproducts_of_isClosedUnderExtensions _

instance : (hasProjectiveDimensionLE C n).IsClosedUnderFiniteCoproducts :=
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions _

/-- In a short exact sequence, if the middle and right objects have projective dimension `≤ n`,
then so does the left object. -/
theorem hasProjectiveDimensionLE_X₁_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : HasProjectiveDimensionLE S.X₂ n) (h₃ : HasProjectiveDimensionLE S.X₃ n) :
    HasProjectiveDimensionLE S.X₁ n :=
  have := h₃
  hS.hasProjectiveDimensionLT_X₁ (n + 1) h₂ inferInstance

instance [EnoughProjectives C] : (hasProjectiveDimensionLE C n).IsARResolving where
  exists_epi := exists_epi_of_contains_projectives _ fun X _ ↦
    (hasProjectiveDimensionLE_iff n _).2 <|
      hasProjectiveDimensionLT_of_ge X 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  prop_X₁_of_shortExact hS h₂ h₃ := (hasProjectiveDimensionLE_iff n _).2 <|
    hasProjectiveDimensionLE_X₁_of_shortExact n hS
      ((hasProjectiveDimensionLE_iff n _).1 h₂) ((hasProjectiveDimensionLE_iff n _).1 h₃)

end ClosureProjectiveLE

section ClosureFiniteProjective

instance : (hasFiniteProjectiveDimension C).IsClosedClass where
  prop_of_isZero {X} hX := by
    simp [hasFiniteProjectiveDimension_iff, (projectiveDimension_eq_bot_iff X).2 hX]
  prop_X₂_iff_prop_X₃ {S} hS h₁ := by
    rw [hasFiniteProjectiveDimension_iff] at h₁
    simp only [hasFiniteProjectiveDimension_iff]
    refine ⟨fun h₂ ↦ ?_, fun h₃ ↦ ?_⟩
    · have hlt : projectiveDimension S.X₂ ⊔ (projectiveDimension S.X₁ + 1) < ⊤ :=
        sup_lt_iff.2 ⟨h₂, ENat.WithBot.add_lt_top_of_lt_top h₁ (by decide)⟩
      exact hS.projectiveDimension_X₃_le_sup.trans_lt hlt
    · exact hS.projectiveDimension_X₂_le_sup.trans_lt (sup_lt_iff.2 ⟨h₁, h₃⟩)

instance : (hasFiniteProjectiveDimension C).IsStableUnderRetracts where
  of_retract r h := (hasFiniteProjectiveDimension_iff _).2 <|
    r.projectiveDimension_le.trans_lt ((hasFiniteProjectiveDimension_iff _).1 h)

instance : (hasFiniteProjectiveDimension C).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isClosedUnderExtensions _

instance : (hasFiniteProjectiveDimension C).IsClosedUnderBinaryCoproducts :=
  isClosedUnderBinaryCoproducts_of_isClosedUnderExtensions _

instance : (hasFiniteProjectiveDimension C).IsClosedUnderFiniteCoproducts :=
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions _

end ClosureFiniteProjective

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

/-- In a short exact sequence, if the middle and right objects have finite projective dimension,
then so does the left object. -/
theorem hasFiniteProjectiveDimension_X₁ {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : hasFiniteProjectiveDimension C S.X₂) (h₃ : hasFiniteProjectiveDimension C S.X₃) :
    hasFiniteProjectiveDimension C S.X₁ := by
  obtain ⟨n₂, hn₂⟩ := (hasFiniteProjectiveDimension_iff_exists S.X₂).1 h₂
  obtain ⟨n₃, hn₃⟩ := (hasFiniteProjectiveDimension_iff_exists S.X₃).1 h₃
  let n := max n₂ n₃
  have h₂' : HasProjectiveDimensionLE S.X₂ n :=
    (hasProjectiveDimensionLE_iff n S.X₂).1 <|
      hasProjectiveDimensionLE_mono (le_max_left n₂ n₃) _
        ((hasProjectiveDimensionLE_iff n₂ S.X₂).2 hn₂)
  have h₃' : HasProjectiveDimensionLE S.X₃ n :=
    (hasProjectiveDimensionLE_iff n S.X₃).1 <|
      hasProjectiveDimensionLE_mono (le_max_right n₂ n₃) _
        ((hasProjectiveDimensionLE_iff n₃ S.X₃).2 hn₃)
  exact hasProjectiveDimensionLE_le_hasFiniteProjectiveDimension n _
    ((hasProjectiveDimensionLE_iff n S.X₁).2
      (hasProjectiveDimensionLE_X₁_of_shortExact n hS h₂' h₃'))

/-- In a short exact sequence, if the left and middle objects have finite projective dimension,
then so does the right object. -/
theorem hasFiniteProjectiveDimension_X₃ {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : hasFiniteProjectiveDimension C S.X₁) (h₂ : hasFiniteProjectiveDimension C S.X₂) :
    hasFiniteProjectiveDimension C S.X₃ :=
  (IsClosedClass.prop_X₂_iff_prop_X₃ hS h₁).1 h₂

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

instance [EnoughProjectives C] : (hasFiniteProjectiveDimension C).IsARResolving where
  exists_epi := exists_epi_of_contains_projectives _ fun X _ ↦
    hasProjectiveDimensionLE_le_hasFiniteProjectiveDimension 0 X
      ((hasProjectiveDimensionLE_iff 0 X).2
        ((projective_iff_hasProjectiveDimensionLE_zero X).1 inferInstance))
  prop_X₁_of_shortExact hS h₂ h₃ := hS.hasFiniteProjectiveDimension_X₁ h₂ h₃

section ClosureInjective

variable (n : ℕ)

instance : (hasInjectiveDimensionLE C n).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (hasInjectiveDimensionLE_iff n 0).2 <|
    hasInjectiveDimensionLT_of_ge 0 0 (n + 1) (Nat.zero_le _)⟩

instance : (hasInjectiveDimensionLE C n).IsStableUnderRetracts where
  of_retract {_ Y} r h := by
    rw [hasInjectiveDimensionLE_iff] at h ⊢
    have : HasInjectiveDimensionLT Y (n + 1) := h
    exact r.hasInjectiveDimensionLT (n + 1)

instance : (hasInjectiveDimensionLE C n).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [hasInjectiveDimensionLE_iff] at h₁ h₃ ⊢
    exact hS.hasInjectiveDimensionLT_X₂ (n + 1) h₁ h₃

instance : (hasInjectiveDimensionLE C n).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isClosedUnderExtensions _

instance : (hasInjectiveDimensionLE C n).IsClosedUnderBinaryCoproducts :=
  isClosedUnderBinaryCoproducts_of_isClosedUnderExtensions _

instance : (hasInjectiveDimensionLE C n).IsClosedUnderFiniteCoproducts :=
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions _

/-- In a short exact sequence, if the left and middle objects have injective dimension `≤ n`,
then so does the right object. -/
theorem hasInjectiveDimensionLE_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : HasInjectiveDimensionLE S.X₁ n) (h₂ : HasInjectiveDimensionLE S.X₂ n) :
    HasInjectiveDimensionLE S.X₃ n :=
  have := h₁
  hS.hasInjectiveDimensionLT_X₃ (n + 1) h₂ inferInstance

instance [EnoughInjectives C] : (hasInjectiveDimensionLE C n).IsARCoresolving := by
  unfold IsARCoresolving
  rw [op_hasInjectiveDimensionLE]
  infer_instance

instance : (hasFiniteInjectiveDimension C).IsClosedClass where
  prop_of_isZero {X} hX := by
    simp [hasFiniteInjectiveDimension_iff, (injectiveDimension_eq_bot_iff X).2 hX]
  prop_X₂_iff_prop_X₃ {S} hS h₁ := by
    rw [hasFiniteInjectiveDimension_iff] at h₁
    simp only [hasFiniteInjectiveDimension_iff]
    refine ⟨fun h₂ ↦ ?_, fun h₃ ↦ ?_⟩
    · have hlt : (injectiveDimension S.X₂ + 1) ⊔ injectiveDimension S.X₁ < ⊤ :=
        sup_lt_iff.2 ⟨ENat.WithBot.add_lt_top_of_lt_top h₂ (by decide), h₁⟩
      exact (WithBot.le_self_add (by simp : (1 : WithBot ℕ∞) ≠ ⊥) _).trans_lt
        (hS.injectiveDimension_X₃_succ_le_sup.trans_lt hlt)
    · exact hS.injectiveDimension_X₂_le_sup.trans_lt (sup_lt_iff.2 ⟨h₁, h₃⟩)

instance : (hasFiniteInjectiveDimension C).IsStableUnderRetracts where
  of_retract r h := (hasFiniteInjectiveDimension_iff _).2 <|
    r.injectiveDimension_le.trans_lt ((hasFiniteInjectiveDimension_iff _).1 h)

instance : (hasFiniteInjectiveDimension C).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isClosedUnderExtensions _

instance : (hasFiniteInjectiveDimension C).IsClosedUnderBinaryCoproducts :=
  isClosedUnderBinaryCoproducts_of_isClosedUnderExtensions _

instance : (hasFiniteInjectiveDimension C).IsClosedUnderFiniteCoproducts :=
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions _

instance [EnoughInjectives C] : (hasFiniteInjectiveDimension C).IsARCoresolving := by
  unfold IsARCoresolving
  rw [op_hasFiniteInjectiveDimension]
  infer_instance

end ClosureInjective

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

/-- In a short exact sequence, if the middle and right objects have finite injective dimension,
then so does the left object. -/
theorem hasFiniteInjectiveDimension_X₁ {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : hasFiniteInjectiveDimension C S.X₂) (h₃ : hasFiniteInjectiveDimension C S.X₃) :
    hasFiniteInjectiveDimension C S.X₁ := by
  rw [hasFiniteInjectiveDimension_iff] at h₂ h₃ ⊢
  have hlt : injectiveDimension S.X₂ ⊔ (injectiveDimension S.X₃ + 1) < ⊤ :=
    sup_lt_iff.2 ⟨h₂, ENat.WithBot.add_lt_top_of_lt_top h₃ (by decide)⟩
  exact hS.injectiveDimension_X₁_le_sup.trans_lt hlt

/-- In a short exact sequence, if the left and middle objects have finite injective dimension,
then so does the right object. -/
theorem hasFiniteInjectiveDimension_X₃ {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : hasFiniteInjectiveDimension C S.X₁) (h₂ : hasFiniteInjectiveDimension C S.X₂) :
    hasFiniteInjectiveDimension C S.X₃ :=
  (IsClosedClass.prop_X₂_iff_prop_X₃ hS h₁).1 h₂

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Equivalence

open CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Equivalences of abelian categories preserve `𝒫_{≤ n}` via inverse image. -/
@[simp]
theorem inverseImage_hasProjectiveDimensionLE (e : C ≌ D) (n : ℕ) :
    (hasProjectiveDimensionLE D n).inverseImage e.functor = hasProjectiveDimensionLE C n := by
  ext X
  simp only [prop_inverseImage_iff, hasProjectiveDimensionLE_iff]
  exact e.hasProjectiveDimensionLT_functor_obj_iff X (n + 1)

/-- Equivalences of abelian categories preserve `𝒫_{< ∞}` via inverse image. -/
@[simp]
theorem inverseImage_hasFiniteProjectiveDimension (e : C ≌ D) :
    (hasFiniteProjectiveDimension D).inverseImage e.functor = hasFiniteProjectiveDimension C := by
  ext X
  simp [hasFiniteProjectiveDimension_iff, e.projectiveDimension_functor_obj]

/-- Equivalences of abelian categories preserve `ℐ_{≤ n}` via inverse image. -/
@[simp]
theorem inverseImage_hasInjectiveDimensionLE (e : C ≌ D) (n : ℕ) :
    (hasInjectiveDimensionLE D n).inverseImage e.functor = hasInjectiveDimensionLE C n := by
  ext X
  simp only [prop_inverseImage_iff, hasInjectiveDimensionLE_iff]
  exact e.hasInjectiveDimensionLT_functor_obj_iff X (n + 1)

/-- Equivalences of abelian categories preserve `ℐ_{< ∞}` via inverse image. -/
@[simp]
theorem inverseImage_hasFiniteInjectiveDimension (e : C ≌ D) :
    (hasFiniteInjectiveDimension D).inverseImage e.functor = hasFiniteInjectiveDimension C := by
  ext X
  simp [hasFiniteInjectiveDimension_iff, e.injectiveDimension_functor_obj]

end CategoryTheory.Equivalence

namespace CategoryTheory.Abelian

variable (C : Type*) [Category* C] [Abelian C]

/-- The small finitistic dimension of an abelian category is the supremum of the projective
dimensions of its objects of finite projective dimension. -/
noncomputable def finitisticDimension : WithBot ℕ∞ :=
  ⨆ (X : C) (_ : projectiveDimension X < ⊤), projectiveDimension X

/-- The supremum formula for small finitistic dimension. -/
theorem finitisticDimension_def :
    finitisticDimension C = ⨆ (X : C) (_ : projectiveDimension X < ⊤), projectiveDimension X :=
  (rfl)

/-- The finitistic dimension is at most `d` iff every object of finite projective dimension has
projective dimension at most `d`. -/
theorem finitisticDimension_le_iff (d : WithBot ℕ∞) :
    finitisticDimension C ≤ d ↔ ∀ X : C, projectiveDimension X < ⊤ → projectiveDimension X ≤ d := by
  simp only [finitisticDimension_def, iSup_le_iff]

variable {C} in
/-- The projective dimension of an object of finite projective dimension is bounded by the
finitistic dimension. -/
theorem projectiveDimension_le_finitisticDimension_of_lt_top {X : C}
    (hX : projectiveDimension X < ⊤) : projectiveDimension X ≤ finitisticDimension C := by
  rw [finitisticDimension_def]
  exact le_iSup₂ (f := fun X (_ : projectiveDimension X < ⊤) ↦ projectiveDimension X) X hX

/-- The finitistic dimension is bounded above by the global dimension. -/
theorem finitisticDimension_le_globalDimension :
    finitisticDimension C ≤ globalDimension C :=
  (finitisticDimension_le_iff C _).2 fun X _ ↦ projectiveDimension_le_globalDimension X

/-- When the global dimension is finite, it equals the finitistic dimension. -/
theorem finitisticDimension_eq_globalDimension_of_lt_top (h : globalDimension C < ⊤) :
    finitisticDimension C = globalDimension C :=
  le_antisymm (finitisticDimension_le_globalDimension C) <|
    (globalDimension_le_iff C _).2 fun X ↦
      projectiveDimension_le_finitisticDimension_of_lt_top
        ((projectiveDimension_le_globalDimension X).trans_lt h)

/-- The finitistic dimension is at most `n` iff every object of finite projective dimension has
projective dimension at most `n`. -/
theorem finitisticDimension_le_natCast_iff (n : ℕ) :
    finitisticDimension C ≤ n ↔
      ∀ X : C, projectiveDimension X < ⊤ → HasProjectiveDimensionLE X n := by
  simp only [finitisticDimension_le_iff, projectiveDimension_le_iff]

/-- The finitistic dimension is `⊥` iff every object of finite projective dimension is zero. -/
theorem finitisticDimension_eq_bot_iff :
    finitisticDimension C = ⊥ ↔ ∀ X : C, projectiveDimension X < ⊤ → IsZero X := by
  simp only [finitisticDimension_def, iSup_eq_bot, projectiveDimension_eq_bot_iff]

/-- In an abelian category with enough projectives, the finitistic dimension is `⊥` iff every
object is zero. -/
theorem finitisticDimension_eq_bot_iff_of_enoughProjectives [EnoughProjectives C] :
    finitisticDimension C = ⊥ ↔ ∀ X : C, IsZero X := by
  rw [finitisticDimension_eq_bot_iff]
  refine ⟨fun h X ↦ ?_, fun h X _ ↦ h X⟩
  have hP : projectiveDimension (Projective.over X) < ⊤ :=
    (Projective.projectiveDimension_le_zero _).trans_lt (by decide)
  exact (h (Projective.over X) hP).of_epi (Projective.π X)

variable {C} in
/-- A nonzero object of finite projective dimension witnesses `0 ≤ finitisticDimension C`. -/
theorem zero_le_finitisticDimension_of_lt_top {X : C} (hX : projectiveDimension X < ⊤)
    (h0 : ¬ IsZero X) : 0 ≤ finitisticDimension C :=
  ((projectiveDimension_ge_zero_iff X).2 h0).trans
    (projectiveDimension_le_finitisticDimension_of_lt_top hX)

/-- The finitistic dimension of the opposite category is the supremum of injective dimensions of
objects of finite injective dimension. -/
theorem finitisticDimension_op :
    finitisticDimension Cᵒᵖ =
      ⨆ (X : C) (_ : injectiveDimension X < ⊤), injectiveDimension X := by
  rw [finitisticDimension_def]
  calc
    (⨆ (X : Cᵒᵖ) (_ : projectiveDimension X < ⊤), projectiveDimension X) =
        ⨆ (X : C) (_ : projectiveDimension (op X) < ⊤), projectiveDimension (op X) :=
      (op_surjective.iSup_comp _).symm
    _ = ⨆ (X : C) (_ : injectiveDimension X < ⊤), injectiveDimension X := by
      simp only [projectiveDimension_op]

end CategoryTheory.Abelian

namespace CategoryTheory.Equivalence

/-- An equivalence of abelian categories preserves small finitistic dimension. -/
theorem finitisticDimension_eq {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : Abelian.finitisticDimension C = Abelian.finitisticDimension D := by
  refine le_antisymm ((Abelian.finitisticDimension_le_iff C _).2 fun X hX ↦ ?_)
    ((Abelian.finitisticDimension_le_iff D _).2 fun Y hY ↦ ?_)
  · rw [← e.projectiveDimension_functor_obj X] at hX ⊢
    exact Abelian.projectiveDimension_le_finitisticDimension_of_lt_top hX
  · rw [← e.symm.projectiveDimension_functor_obj Y] at hY ⊢
    exact Abelian.projectiveDimension_le_finitisticDimension_of_lt_top hY

end CategoryTheory.Equivalence
