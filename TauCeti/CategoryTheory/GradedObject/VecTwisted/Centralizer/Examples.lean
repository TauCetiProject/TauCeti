/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.SubgroupEquivalence
public import TauCeti.Algebra.Group.AddChar.Int
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.ZMod.Two
import Mathlib.Tactic.NormNum

/-!
# Subgroup centralizer examples

Over a commutative ring `k`, the cyclic group of order two carries the Koszul sign braiding of
super-graded `k`-modules: its odd-odd scalar is minus one and its double braiding is trivial.
This distinguishes a full radical from isotropy of the quadratic form.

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

/-- The Koszul sign bicharacter `TauCeti.koszulBichar` of `ZMod 2`, with values in the units
of `k`. -/
@[expose]
def c2SignBicharacter : AddChar (ZMod 2) (AddChar (ZMod 2) kˣ) where
  toFun a :=
    { toFun b := ((koszulBichar k a).val_isUnit b).unit
      map_zero_eq_one' := Units.ext (by simp)
      map_add_eq_mul' b d := Units.ext (by simp [AddChar.map_add_eq_mul]) }
  map_zero_eq_one' := by ext b; simp
  map_add_eq_mul' a b := by ext d; simp [AddChar.map_add_eq_mul]

/-- The sign bicharacter takes the Koszul value in `k`. -/
@[simp]
theorem val_c2SignBicharacter_apply (a b : ZMod 2) :
    (c2SignBicharacter k a b : k) = koszulBichar k a b := rfl

/-- The parity formula: the sign is `-1` exactly on two odd degrees. -/
theorem val_c2SignBicharacter_apply_eq_ite (a b : ZMod 2) :
    (c2SignBicharacter k a b : k) = if a = 1 ∧ b = 1 then -1 else 1 := by
  obtain rfl | rfl := ZMod.eq_zero_or_eq_one a <;> obtain rfl | rfl := ZMod.eq_zero_or_eq_one b <;>
    simp

/-- The actual normalized abelian cocycle for the C2 super braiding. -/
@[expose]
def c2SuperCocycle : GradedObject.AbelianCocycle (Additive (Multiplicative (ZMod 2))) k :=
  (GradedObject.AbelianCocycle.ofBicharacter (c2SignBicharacter k)).comap
    (AddEquiv.additiveMultiplicative (ZMod 2)).toAddMonoidHom

/-- The nonidentity element of the multiplicatively written cyclic group C2. -/
def c2Odd : Multiplicative (ZMod 2) := .ofAdd 1

/-- The braiding scalar of the super cocycle is the Koszul sign of the two parities. -/
@[simp]
theorem c2SuperCocycle_c (a b : Additive (Multiplicative (ZMod 2))) :
    ((c2SuperCocycle k).c a b : k) = koszulBichar k a.toMul.toAdd b.toMul.toAdd := by
  simp [c2SuperCocycle]

/-- The two braiding scalars of the super cocycle multiply to one, since the Koszul sign is
symmetric and squares to one. This is the `simp` normal form of its double braiding. -/
@[simp]
theorem c2SuperCocycle_c_mul_c (a b : Additive (Multiplicative (ZMod 2))) :
    (c2SuperCocycle k).c a b * (c2SuperCocycle k).c b a = 1 := by
  apply Units.ext
  rw [Units.val_mul, c2SuperCocycle_c, c2SuperCocycle_c, koszulBichar_comm k b.toMul.toAdd,
    koszulBichar_apply_mul_self, Units.val_one]

/-- The double-braiding bicharacter of the super cocycle is identically one. It is not a `simp`
lemma, since `simp` unfolds the bicharacter by `bicharacter_apply_apply`; the resulting product
is simplified by `c2SuperCocycle_c_mul_c`. -/
theorem c2SuperCocycle_bicharacter (a b : Additive (Multiplicative (ZMod 2))) :
    (c2SuperCocycle k).bicharacter a b = 1 := by
  rw [GradedObject.AbelianCocycle.bicharacter_apply_apply, c2SuperCocycle_c_mul_c]

/-- The odd degree of the super cocycle has quadratic-form value minus one. -/
@[simp]
theorem c2SuperCocycle_quadraticForm_odd :
    (c2SuperCocycle k).quadraticForm (.ofMul c2Odd) = (-1 : kˣ) := by
  apply Units.ext
  rw [GradedObject.AbelianCocycle.quadraticForm_apply, c2SuperCocycle_c]
  simp [c2Odd]

/-- The radical in the actual C2 super example is the whole group. -/
@[simp]
theorem c2SuperCocycle_radical :
    (c2SuperCocycle k).orthogonalSubgroup (⊤ : Subgroup (Multiplicative (ZMod 2))) = ⊤ := by
  apply top_unique
  intro g _
  rw [GradedObject.AbelianCocycle.mem_orthogonalSubgroup]
  intro h _
  exact c2SuperCocycle_bicharacter k _ _

/-- The full radical of the super cocycle is not isotropic for its quadratic form over a
commutative ring in which two is nonzero. -/
theorem c2SuperCocycle_radical_not_isotropic (h2 : (2 : k) ≠ 0) :
    ¬ ∀ g ∈ (c2SuperCocycle k).orthogonalSubgroup ⊤,
      (c2SuperCocycle k).quadraticForm (.ofMul g) = 1 := by
  intro h
  have he := h c2Odd (by rw [c2SuperCocycle_radical]; trivial)
  rw [c2SuperCocycle_quadraticForm_odd] at he
  exact neg_one_ne_one_of_two_ne_zero h2 (congrArg Units.val he)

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

/-- Objects supported at the identity are sums of units. -/
example (X : (supported σ (⊥ : Subgroup G)).FullSubcategory) : IsSumOfUnits X.obj :=
  (supported_bot_iff_isSumOfUnits σ X.obj).1 X.property

end OrdinarySubgroups

section SuperObjects

variable (k₀ : Type) [CommRing k₀]

/-- The Koszul sign braiding on finite super-graded modules. -/
local instance superAmbientBraiding : BraidedCategory
    (VecTwisted k₀ (Multiplicative (ZMod 2)) (c2SuperCocycle k₀).toTwistingCocycle) :=
  braidedCategory (c2SuperCocycle k₀)

/-- Every finite super-graded module, not merely every graded line, is transparent. -/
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
