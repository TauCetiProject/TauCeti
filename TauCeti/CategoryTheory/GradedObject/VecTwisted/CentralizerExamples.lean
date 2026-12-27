/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.SubgroupEquivalence
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Subgroup centralizer examples

The cyclic group of order two carries the super-vector-space braiding: its
odd-odd scalar is minus one and its double braiding is trivial. This distinguishes
a full radical from isotropy of the quadratic form.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Example 8.3.6 and §8.4.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

section Ring

variable (k : Type u) [CommRing k]

private theorem c2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The scalar of the super braiding on a pair of parities. -/
def c2Sign (a b : ZMod 2) : kˣ := if a = 1 ∧ b = 1 then -1 else 1

/-- The parity sign is a bicharacter on the additive cyclic group of order two. -/
@[expose]
def c2SignBicharacter : AddChar (ZMod 2) (AddChar (ZMod 2) kˣ) where
  toFun a :=
    { toFun b := c2Sign k a b
      map_zero_eq_one' := by simp [c2Sign]
      map_add_eq_mul' b d := by
        obtain rfl | rfl := c2_cases a <;>
          obtain rfl | rfl := c2_cases b <;>
          obtain rfl | rfl := c2_cases d <;>
          simp [c2Sign, show (1 : ZMod 2) + 1 = 0 from rfl] }
  map_zero_eq_one' := by ext b; simp [c2Sign]
  map_add_eq_mul' a b := by
    ext d : 1
    simp only [AddChar.coe_mk, mul_apply]
    obtain rfl | rfl := c2_cases a <;>
      obtain rfl | rfl := c2_cases b <;>
      obtain rfl | rfl := c2_cases d <;>
      simp [c2Sign, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The additive grading underlying the multiplicative group `C2`. -/
@[expose]
def c2Grading : Additive (Multiplicative (ZMod 2)) →+ ZMod 2 where
  toFun a := a.toMul.toAdd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The actual normalized abelian cocycle for the C2 super braiding. -/
@[expose]
def c2SuperCocycle : GradedObject.AbelianCocycle (Additive (Multiplicative (ZMod 2))) k :=
  (GradedObject.AbelianCocycle.ofBicharacter (c2SignBicharacter k)).comap c2Grading

/-- The nonidentity element of the multiplicatively written cyclic group C2. -/
def c2Odd : Multiplicative (ZMod 2) := .ofAdd 1

/-- The super cocycle has the actual parity sign as its braiding scalar. -/
@[simp]
theorem c2SuperCocycle_c (a b : Additive (Multiplicative (ZMod 2))) :
    (c2SuperCocycle k).c a b = c2Sign k (c2Grading a) (c2Grading b) := by
  simp [c2SuperCocycle, c2SignBicharacter]

/-- The double-braiding bicharacter of sVec is identically one. -/
theorem c2SuperCocycle_bicharacter (a b : Additive (Multiplicative (ZMod 2))) :
    (c2SuperCocycle k).bicharacter a b = 1 := by
  rw [GradedObject.AbelianCocycle.bicharacter_apply_apply, c2SuperCocycle_c, c2SuperCocycle_c]
  by_cases h : c2Grading a = 1 ∧ c2Grading b = 1
  · simp [c2Sign, h.1, h.2]
  · simp [c2Sign, h, and_comm]

/-- The nontrivial degree of sVec has quadratic-form value minus one. -/
@[simp]
theorem c2SuperCocycle_quadratic_odd :
    (c2SuperCocycle k).quadraticForm (.ofMul c2Odd) = (-1 : kˣ) := by
  rw [GradedObject.AbelianCocycle.quadraticForm_apply, c2SuperCocycle_c]
  simp [c2Grading, c2Odd, c2Sign]

/-- The radical in the actual C2 super example is the whole group. -/
@[simp]
theorem c2SuperCocycle_radical :
    (c2SuperCocycle k).orthogonalSubgroup (⊤ : Subgroup (Multiplicative (ZMod 2))) = ⊤ := by
  apply top_unique
  intro g _
  rw [GradedObject.AbelianCocycle.mem_orthogonalSubgroup]
  intro h _
  exact c2SuperCocycle_bicharacter k _ _

/-- The full radical of sVec is not isotropic for its quadratic form in
a ring with two nonzero. -/
theorem c2SuperCocycle_radical_not_isotropic (h2 : (2 : k) ≠ 0) :
    ¬ ∀ g ∈ (c2SuperCocycle k).orthogonalSubgroup ⊤,
      (c2SuperCocycle k).quadraticForm (.ofMul g) = 1 := by
  intro h
  have he := h c2Odd (by rw [c2SuperCocycle_radical]; trivial)
  rw [c2SuperCocycle_quadratic_odd] at he
  have he' : (-1 : k) = 1 := congrArg Units.val he
  apply h2
  have h := congrArg (fun x : k ↦ x + 1) he'
  simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm

end Ring

section OrdinarySubgroups

variable (k : Type u) [Field k]

variable {G : Type u} [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) k)

/-- The ambient braiding used by the ordinary subgroup consumers. -/
local instance ordinaryAmbientBraiding :
    BraidedCategory (VecTwisted k G σ.toTwistingCocycle) := braidedCategory σ

/-- For the trivial subgroup, the supported subcategory centralizes every object. -/
example : (supported σ (⊥ : Subgroup G)).braidedCentralizer = ⊤ := by
  rw [supported_braidedCentralizer, GradedObject.AbelianCocycle.orthogonalSubgroup_bot,
    supported_top]

/-- The whole-group specialization gives the actual radical-supported center. -/
example : transparentCenter (VecTwisted k G σ.toTwistingCocycle) =
    supported σ (σ.orthogonalSubgroup (⊤ : Subgroup G)) :=
  transparentCenter_eq_supported σ

/-- The trivial-subgroup equivalence has the actual strong monoidal structure. -/
example : (subgroupEquivalence σ (⊥ : Subgroup G)).IsMonoidal := inferInstance

/-- The whole-subgroup equivalence has the actual strong monoidal structure. -/
example : (subgroupEquivalence σ (⊤ : Subgroup G)).IsMonoidal := inferInstance

/-- Objects supported at the identity are actual finite biproducts of units. -/
example (X : (supported σ (⊥ : Subgroup G)).FullSubcategory) :
    ∃ N : ℕ, Nonempty (X.obj ≅ ⨁ fun _ : Fin N ↦ 𝟙_ (VecTwisted k G σ.toTwistingCocycle)) :=
  (supported_bot_iff_unitBiproduct σ X.obj).1 X.property

end OrdinarySubgroups

section SuperObjects

variable (k₀ : Type) [CommRing k₀]

/-- The actual parity braiding on finite super graded objects. -/
local instance superAmbientBraiding : BraidedCategory
    (VecTwisted k₀ (Multiplicative (ZMod 2)) (c2SuperCocycle k₀).toTwistingCocycle) :=
  braidedCategory (c2SuperCocycle k₀)

/-- Every finite C2-super graded object, not merely every graded line, is transparent. -/
@[simp]
theorem c2SuperCocycle_transparentCenter :
    transparentCenter (VecTwisted k₀ (Multiplicative (ZMod 2))
      (c2SuperCocycle k₀).toTwistingCocycle) = ⊤ := by
  apply top_le_iff.1
  intro X _
  rw [transparentCenter_iff]
  intro Y
  apply doubleBraiding_eq_id_of_support
  intro i _ j _
  exact c2SuperCocycle_bicharacter k₀ i j

/-- The whole C2-subgroup equivalence preserves the actual super braiding. -/
example :
    letI := braidedCategory ((c2SuperCocycle k₀).comap
      (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype.toAdditive)
    letI := supportedBraidedCategory (c2SuperCocycle k₀) (⊤ : Subgroup (Multiplicative (ZMod 2)))
    (subgroupEquivalence (c2SuperCocycle k₀)
      (⊤ : Subgroup (Multiplicative (ZMod 2)))).functor.Braided :=
  subgroupEquivalenceFunctorBraided (c2SuperCocycle k₀) ⊤

/-- The characteristic-zero consumer supplies exactly the needed nonzero-two condition. -/
example [CharZero k₀] :
    ¬ ∀ g ∈ (c2SuperCocycle k₀).orthogonalSubgroup ⊤,
      (c2SuperCocycle k₀).quadraticForm (.ofMul g) = 1 :=
  c2SuperCocycle_radical_not_isotropic k₀ (by norm_num)

end SuperObjects

end TauCeti.VecTwisted
