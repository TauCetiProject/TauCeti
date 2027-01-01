/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.DeriveFintype
public import TauCeti.GroupTheory.Commutator.Product
public import TauCeti.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Group

/-!
# Surface groups with boundary

For natural numbers `g` and `m`, the orientable surface group `S⁺(g, m)` is the group presented by
generators `a₁, b₁, …, a_g, b_g, p₁, …, p_m` subject to the single relation

`[a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m = 1`,

with the commutator convention `[x, y] = x⁻¹ * y⁻¹ * x * y`. The nonorientable surface group
`S⁻(g, m)` is presented by generators `c₁, …, c_g, p₁, …, p_m` subject to

`c₁ ^ 2 ⋯ c_g ^ 2 p₁ ⋯ p_m = 1`.

These are the fundamental groups of the compact surfaces of genus `g` with `m` boundary
components, orientable and nonorientable respectively. The generators `p_j` are the *peripheral*
elements: each is represented by a loop around one boundary component, and the cyclic subgroups
they generate, with their conjugates, are the boundary subgroups. Closed surfaces are the case
`m = 0`. The nonorientable presentation is meant for `g ≥ 1`; for `g = 0` it agrees with the
orientable one.

The presentations are taken as definitions. The word on the left of each defining relation is
available in an arbitrary group (`TauCeti.SurfaceGroup.orientableWord` and
`TauCeti.SurfaceGroup.nonorientableWord`), so that the universal properties read: homomorphisms
out of a surface group correspond to tuples of elements at which the surface word is trivial.
The product of two orientable surface words is again an orientable surface word once the handle
elements of the second are conjugated (`TauCeti.SurfaceGroup.orientableWord_mul_orientableWord`),
and likewise for nonorientable surface words and crosscap elements
(`TauCeti.SurfaceGroup.nonorientableWord_mul_nonorientableWord`): this is the relation of a
surface glued from two pieces along a boundary curve.

## Main definitions

* `TauCeti.SurfaceGroup.Orientable g m`: the orientable surface group `S⁺(g, m)`, with generators
  `TauCeti.SurfaceGroup.Orientable.a`, `TauCeti.SurfaceGroup.Orientable.b` and peripheral elements
  `TauCeti.SurfaceGroup.Orientable.peripheral`.
* `TauCeti.SurfaceGroup.Nonorientable g m`: the nonorientable surface group `S⁻(g, m)`, with
  generators `TauCeti.SurfaceGroup.Nonorientable.c` and peripheral elements
  `TauCeti.SurfaceGroup.Nonorientable.peripheral`.
* `TauCeti.SurfaceGroup.Orientable.eulerChar` and `TauCeti.SurfaceGroup.Nonorientable.eulerChar`:
  the Euler characteristics `2 - 2g - m` and `2 - g - m` of the underlying surfaces.
* `TauCeti.SurfaceGroup.Orientable.lift` and `TauCeti.SurfaceGroup.Nonorientable.lift`: the
  universal properties, and `TauCeti.SurfaceGroup.Orientable.homEquiv` and
  `TauCeti.SurfaceGroup.Nonorientable.homEquiv`, the bijections between homomorphisms out of a
  surface group and the tuples satisfying its relation.
* `TauCeti.SurfaceGroup.OrientableGenerator.equivSum` and
  `TauCeti.SurfaceGroup.NonorientableGenerator.equivSum`: the generators of the presentations as
  sums of finite types, and `TauCeti.SurfaceGroup.OrientableGenerator.piLinearEquiv`, a family of
  module elements indexed by the generators of `S⁺(g, m)` as its pairs of values at `aᵢ`, `bᵢ`
  and its values at the peripheral generators.
* `TauCeti.SurfaceGroup.OrientableGenerator.castSucc`: the generators of `S⁺(g, m)` among those
  of `S⁺(g + 1, m)`, missing the two generators of the last handle.
* `TauCeti.SurfaceGroup.orientableHandlePrefix g n`: the product of the first `n` handle
  commutators of the relator of `S⁺(g, 0)`.

## Main results

* `TauCeti.SurfaceGroup.card_orientableGenerator`: the presentation of `S⁺(g, m)` has `2g + m`
  generators.
* `TauCeti.SurfaceGroup.orientableWord_inv_eq_commutatorProduct`: the closed orientable surface
  word of the inverses of a tuple of pairs is its ordered commutator product.
* `TauCeti.SurfaceGroup.orientableRelator_mem_commutator`: the relator `[a₁, b₁] ⋯ [a_g, b_g]` of
  the closed orientable surface group `S⁺(g, 0)` lies in the commutator subgroup of the free group.
* `TauCeti.SurfaceGroup.sum_orientableHandlePrefix_sub`: a sum of increments across the handles
  of `S⁺(g, 0)` telescopes to the increment across the relator.
* `TauCeti.SurfaceGroup.Orientable.prod_map_peripheral_eq_one`: under a homomorphism making each
  `aᵢ` commute with `bᵢ`, the ordered product of the images of the peripheral elements is trivial.
* `TauCeti.SurfaceGroup.Orientable.homEquiv_conjAct_smul`: evaluation at the generators of
  `S⁺(g, m)` is equivariant for conjugation in the target.
* `TauCeti.SurfaceGroup.Nonorientable.commute_c_iff`: two generators `cᵢ` and `cⱼ` of `S⁻(g, m)`
  commute only when they are equal.
* `TauCeti.SurfaceGroup.Orientable.not_isMulCommutative_of_eulerChar_neg` and
  `TauCeti.SurfaceGroup.Nonorientable.not_isMulCommutative`: the surface groups of compact surfaces
  of negative Euler characteristic are not abelian, and neither is `S⁻(g, m)` for `g ≥ 2`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Cambridge University Press, 2002, Section 1.2 (the fundamental groups of the closed surfaces
  `M_g` and `N_g` from their polygon presentations).
* V. Guirardel, G. Levitt, *JSJ decompositions of groups*, Astérisque 395 (2017), §5.1
  (fundamental groups of compact surfaces with their boundary subgroups).
-/

public section

namespace TauCeti

namespace SurfaceGroup

open FreeGroup (of)

variable {G H : Type*} [Group G] [Group H]

section Words

variable {g m : ℕ}

/-- The orientable surface word `[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m` in a group, with the commutator
convention `[x, y] = x⁻¹ * y⁻¹ * x * y`. Its vanishing is the defining relation of the orientable
surface group `S⁺(g, m)`. -/
def orientableWord (α β : Fin g → G) (γ : Fin m → G) : G :=
  (List.ofFn fun i ↦ (α i)⁻¹ * (β i)⁻¹ * α i * β i).prod * (List.ofFn γ).prod

theorem orientableWord_def (α β : Fin g → G) (γ : Fin m → G) :
    orientableWord α β γ =
      (List.ofFn fun i ↦ (α i)⁻¹ * (β i)⁻¹ * α i * β i).prod * (List.ofFn γ).prod := (rfl)

/-- If each `α i` commutes with `β i`, the commutators in the orientable surface word are trivial
and only the product of the boundary elements remains. -/
theorem orientableWord_of_commute {α β : Fin g → G} (h : ∀ i, Commute (α i) (β i))
    (γ : Fin m → G) : orientableWord α β γ = (List.ofFn γ).prod := by
  have (i : Fin g) : (α i)⁻¹ * (β i)⁻¹ * α i * β i = 1 := by
    rw [(h i).inv_left.inv_right.eq, inv_mul_cancel_right, inv_mul_cancel]
  simp [orientableWord_def, this, List.ofFn_const]

/-- A homomorphism carries the orientable surface word to the surface word of the images. -/
theorem map_orientableWord (f : G →* H) (α β : Fin g → G) (γ : Fin m → G) :
    f (orientableWord α β γ) =
      orientableWord (fun i ↦ f (α i)) (fun i ↦ f (β i)) fun j ↦ f (γ j) := by
  simp [orientableWord, map_list_prod, List.map_ofFn, Function.comp_def]

open scoped commutatorElement in
/-- The orientable surface word of the inverses `x₁⁻¹, y₁⁻¹, …, x_g⁻¹, y_g⁻¹` of a tuple of pairs,
with no boundary elements, is the ordered commutator product `⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆` of the tuple
in Mathlib's convention `⁅x, y⁆ = x y x⁻¹ y⁻¹`. -/
theorem orientableWord_inv_eq_commutatorProduct (x : Fin g → G × G) :
    orientableWord (fun j ↦ (x j).1⁻¹) (fun j ↦ (x j).2⁻¹) Fin.elim0 = commutatorProduct g x := by
  simp [orientableWord_def, commutatorProduct_apply, commutatorElement_def]

/-- Replacing `βᵢ` by `αᵢ ^ k * βᵢ` does not change the orientable surface word. -/
theorem orientableWord_update_right (α β : Fin g → G) (γ : Fin m → G) (i : Fin g) (k : ℤ) :
    orientableWord α (Function.update β i (α i ^ k * β i)) γ = orientableWord α β γ := by
  simp only [orientableWord_def]
  congr 3
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]
    group
  · rw [Function.update_of_ne hl]

/-- Replacing `αᵢ` by `βᵢ ^ k * αᵢ` does not change the orientable surface word. -/
theorem orientableWord_update_left (α β : Fin g → G) (γ : Fin m → G) (i : Fin g) (k : ℤ) :
    orientableWord (Function.update α i (β i ^ k * α i)) β γ = orientableWord α β γ := by
  simp only [orientableWord_def]
  congr 3
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]
    group
  · rw [Function.update_of_ne hl]

/-- Appending a last boundary element multiplies the orientable surface word by it on the
right. -/
theorem orientableWord_snoc (α β : Fin g → G) (γ : Fin m → G) (x : G) :
    orientableWord α β (Fin.snoc (α := fun _ ↦ G) γ x) = orientableWord α β γ * x := by
  rw [orientableWord_def, List.ofFn_succ', List.prod_concat]
  simp [orientableWord_def, mul_assoc]

/-- **The surface word of a glued surface.** The product of the orientable surface words of two
pieces is the orientable surface word of the concatenated families, once the handle elements of
the second piece are conjugated by the product `P = (List.ofFn γ₁).prod` of the boundary elements
of the first: `W(α₁, β₁, γ₁) * W(α₂, β₂, γ₂) = W(α₁ ++ P α₂ P⁻¹, β₁ ++ P β₂ P⁻¹, γ₁ ++ γ₂)`. -/
theorem orientableWord_mul_orientableWord {g₁ g₂ m₁ m₂ : ℕ} (α₁ β₁ : Fin g₁ → G)
    (γ₁ : Fin m₁ → G) (α₂ β₂ : Fin g₂ → G) (γ₂ : Fin m₂ → G) :
    orientableWord α₁ β₁ γ₁ * orientableWord α₂ β₂ γ₂ =
      orientableWord (Fin.append α₁ fun i ↦ (List.ofFn γ₁).prod * α₂ i * (List.ofFn γ₁).prod⁻¹)
        (Fin.append β₁ fun i ↦ (List.ofFn γ₁).prod * β₂ i * (List.ofFn γ₁).prod⁻¹)
        (Fin.append γ₁ γ₂) := by
  have hconj (P : G) : (List.ofFn fun i ↦ (P * α₂ i * P⁻¹)⁻¹ * (P * β₂ i * P⁻¹)⁻¹ *
      (P * α₂ i * P⁻¹) * (P * β₂ i * P⁻¹)).prod =
        P * (List.ofFn fun i ↦ (α₂ i)⁻¹ * (β₂ i)⁻¹ * α₂ i * β₂ i).prod * P⁻¹ := by
    rw [← MulAut.conj_apply, map_list_prod, List.map_ofFn]
    congr 2
    ext i
    simp only [Function.comp_apply, MulAut.conj_apply]
    group
  simp only [orientableWord_def, List.ofFn_add, List.prod_append, Fin.append_left',
    Fin.append_right, hconj]
  group

section Nonorientable

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The nonorientable surface word `κ₁ ^ 2 ⋯ κ_g ^ 2 γ₁ ⋯ γ_m` in a monoid. Its vanishing is the
defining relation of the nonorientable surface group `S⁻(g, m)`. -/
def nonorientableWord (κ : Fin g → M) (γ : Fin m → M) : M :=
  (List.ofFn fun i ↦ κ i ^ 2).prod * (List.ofFn γ).prod

theorem nonorientableWord_def (κ : Fin g → M) (γ : Fin m → M) :
    nonorientableWord κ γ = (List.ofFn fun i ↦ κ i ^ 2).prod * (List.ofFn γ).prod := (rfl)

/-- In a commutative monoid the nonorientable surface word is the square of the product of the
crosscap elements times the product of the boundary elements. -/
theorem nonorientableWord_eq_pow_two_mul {M : Type*} [CommMonoid M] (κ : Fin g → M)
    (γ : Fin m → M) : nonorientableWord κ γ = (List.ofFn κ).prod ^ 2 * (List.ofFn γ).prod := by
  simp [nonorientableWord_def, List.prod_ofFn, Finset.prod_pow]

/-- A homomorphism carries the nonorientable surface word to the surface word of the images. -/
theorem map_nonorientableWord (f : M →* N) (κ : Fin g → M) (γ : Fin m → M) :
    f (nonorientableWord κ γ) = nonorientableWord (fun i ↦ f (κ i)) fun j ↦ f (γ j) := by
  simp [nonorientableWord, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Appending a last boundary element multiplies the nonorientable surface word by it on the
right. -/
theorem nonorientableWord_snoc (κ : Fin g → M) (γ : Fin m → M) (x : M) :
    nonorientableWord κ (Fin.snoc (α := fun _ ↦ M) γ x) = nonorientableWord κ γ * x := by
  rw [nonorientableWord_def, List.ofFn_succ', List.prod_concat]
  simp [nonorientableWord_def, mul_assoc]

/-- **The nonorientable surface word of a glued surface.** The product of the nonorientable
surface words of two pieces is the nonorientable surface word of the concatenated families, once
the crosscap elements of the second piece are conjugated by the product `P = (List.ofFn γ₁).prod`
of the boundary elements of the first: `W(κ₁, γ₁) * W(κ₂, γ₂) = W(κ₁ ++ P κ₂ P⁻¹, γ₁ ++ γ₂)`. -/
theorem nonorientableWord_mul_nonorientableWord {g₁ g₂ m₁ m₂ : ℕ} (κ₁ : Fin g₁ → G)
    (γ₁ : Fin m₁ → G) (κ₂ : Fin g₂ → G) (γ₂ : Fin m₂ → G) :
    nonorientableWord κ₁ γ₁ * nonorientableWord κ₂ γ₂ =
      nonorientableWord (Fin.append κ₁ fun i ↦ (List.ofFn γ₁).prod * κ₂ i * (List.ofFn γ₁).prod⁻¹)
        (Fin.append γ₁ γ₂) := by
  have hconj (P : G) : (List.ofFn fun i ↦ (P * κ₂ i * P⁻¹) ^ 2).prod =
      P * (List.ofFn fun i ↦ κ₂ i ^ 2).prod * P⁻¹ := by
    rw [← MulAut.conj_apply, map_list_prod, List.map_ofFn]
    simp [Function.comp_def, conj_pow]
  simp only [nonorientableWord_def, List.ofFn_add, List.prod_append, Fin.append_left',
    Fin.append_right, hconj]
  group

end Nonorientable

end Words

/-- The generators `a₁, b₁, …, a_g, b_g, p₁, …, p_m` of the orientable surface group
`S⁺(g, m)`. -/
inductive OrientableGenerator (g m : ℕ) : Type
  /-- The generator `aᵢ`, the first curve of the `i`-th handle. -/
  | a (i : Fin g) : OrientableGenerator g m
  /-- The generator `bᵢ`, the second curve of the `i`-th handle. -/
  | b (i : Fin g) : OrientableGenerator g m
  /-- The peripheral generator `pⱼ`, a loop around the `j`-th boundary component. -/
  | peripheral (j : Fin m) : OrientableGenerator g m
  deriving DecidableEq, Fintype

/-- The generators `c₁, …, c_g, p₁, …, p_m` of the nonorientable surface group `S⁻(g, m)`. -/
inductive NonorientableGenerator (g m : ℕ) : Type
  /-- The generator `cᵢ`, the core of the `i`-th crosscap. -/
  | c (i : Fin g) : NonorientableGenerator g m
  /-- The peripheral generator `pⱼ`, a loop around the `j`-th boundary component. -/
  | peripheral (j : Fin m) : NonorientableGenerator g m
  deriving DecidableEq, Fintype

/-- The generators of `S⁺(g, m)` are the two families `a₁, …, a_g` and `b₁, …, b_g` together with
the peripheral generators `p₁, …, p_m`. -/
def OrientableGenerator.equivSum (g m : ℕ) :
    OrientableGenerator g m ≃ (Fin g ⊕ Fin g) ⊕ Fin m where
  toFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .peripheral j => .inr j
  invFun := Sum.elim (Sum.elim .a .b) .peripheral
  left_inv := by rintro (i | i | j) <;> rfl
  right_inv := by rintro ((i | i) | j) <;> rfl

/-- The generators of `S⁻(g, m)` are the family `c₁, …, c_g` together with the peripheral
generators `p₁, …, p_m`. -/
def NonorientableGenerator.equivSum (g m : ℕ) : NonorientableGenerator g m ≃ Fin g ⊕ Fin m where
  toFun
    | .c i => .inl i
    | .peripheral j => .inr j
  invFun := Sum.elim .c .peripheral
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro (i | j) <;> rfl

namespace OrientableGenerator

variable {g m : ℕ}

@[simp]
theorem equivSum_a (i : Fin g) : equivSum g m (.a i) = .inl (.inl i) := (rfl)

@[simp]
theorem equivSum_b (i : Fin g) : equivSum g m (.b i) = .inl (.inr i) := (rfl)

@[simp]
theorem equivSum_peripheral (j : Fin m) : equivSum g m (.peripheral j) = .inr j := (rfl)

@[simp]
theorem equivSum_symm_inl_inl (i : Fin g) : (equivSum g m).symm (.inl (.inl i)) = .a i := (rfl)

@[simp]
theorem equivSum_symm_inl_inr (i : Fin g) : (equivSum g m).symm (.inl (.inr i)) = .b i := (rfl)

@[simp]
theorem equivSum_symm_inr (j : Fin m) : (equivSum g m).symm (.inr j) = .peripheral j := (rfl)

/-- The generators of `S⁺(g, m)` among those of `S⁺(g + 1, m)`: `aᵢ ↦ aᵢ`, `bᵢ ↦ bᵢ` and
`pⱼ ↦ pⱼ`, missing only the generators `a_(g+1)` and `b_(g+1)` of the last handle. -/
def castSucc : OrientableGenerator g m → OrientableGenerator (g + 1) m
  | .a i => .a i.castSucc
  | .b i => .b i.castSucc
  | .peripheral j => .peripheral j

@[simp]
theorem castSucc_a (i : Fin g) : castSucc (m := m) (.a i) = .a i.castSucc := (rfl)

@[simp]
theorem castSucc_b (i : Fin g) : castSucc (m := m) (.b i) = .b i.castSucc := (rfl)

@[simp]
theorem castSucc_peripheral (j : Fin m) : castSucc (g := g) (.peripheral j) = .peripheral j :=
  (rfl)

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A family of elements of a module indexed by the generators of `S⁺(g, m)` is the tuple of its
pairs of values at `aᵢ` and `bᵢ`, together with its values at the peripheral generators. -/
def piLinearEquiv (g m : ℕ) :
    (OrientableGenerator g m → M) ≃ₗ[R] (Fin g → M × M) × (Fin m → M) where
  toFun v := (fun i ↦ (v (.a i), v (.b i)), fun j ↦ v (.peripheral j))
  invFun w
    | .a i => (w.1 i).1
    | .b i => (w.1 i).2
    | .peripheral j => w.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun
    | .a _ => rfl
    | .b _ => rfl
    | .peripheral _ => rfl
  right_inv _ := rfl

variable {R M}

@[simp]
theorem piLinearEquiv_apply (v : OrientableGenerator g m → M) :
    piLinearEquiv R M g m v = (fun i ↦ (v (.a i), v (.b i)), fun j ↦ v (.peripheral j)) :=
  (rfl)

@[simp]
theorem piLinearEquiv_symm_apply_a (w : (Fin g → M × M) × (Fin m → M)) (i : Fin g) :
    (piLinearEquiv R M g m).symm w (.a i) = (w.1 i).1 :=
  (rfl)

@[simp]
theorem piLinearEquiv_symm_apply_b (w : (Fin g → M × M) × (Fin m → M)) (i : Fin g) :
    (piLinearEquiv R M g m).symm w (.b i) = (w.1 i).2 :=
  (rfl)

@[simp]
theorem piLinearEquiv_symm_apply_peripheral (w : (Fin g → M × M) × (Fin m → M)) (j : Fin m) :
    (piLinearEquiv R M g m).symm w (.peripheral j) = w.2 j :=
  (rfl)

end OrientableGenerator

/-- The presentation of `S⁺(g, m)` has `2g + m` generators. -/
theorem card_orientableGenerator (g m : ℕ) :
    Fintype.card (OrientableGenerator g m) = 2 * g + m := by
  rw [Fintype.card_congr (OrientableGenerator.equivSum g m)]
  simp [two_mul]

namespace NonorientableGenerator

variable {g m : ℕ}

@[simp]
theorem equivSum_c (i : Fin g) : equivSum g m (.c i) = .inl i := (rfl)

@[simp]
theorem equivSum_peripheral (j : Fin m) : equivSum g m (.peripheral j) = .inr j := (rfl)

@[simp]
theorem equivSum_symm_inl (i : Fin g) : (equivSum g m).symm (.inl i) = .c i := (rfl)

@[simp]
theorem equivSum_symm_inr (j : Fin m) : (equivSum g m).symm (.inr j) = .peripheral j := (rfl)

end NonorientableGenerator

/-- The defining relator `[a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m` of `S⁺(g, m)` in the free group on its
generators. -/
def orientableRelator (g m : ℕ) : FreeGroup (OrientableGenerator g m) :=
  orientableWord (fun i ↦ of (.a i)) (fun i ↦ of (.b i)) fun j ↦ of (.peripheral j)

theorem orientableRelator_def (g m : ℕ) :
    orientableRelator g m =
      orientableWord (fun i ↦ of (.a i)) (fun i ↦ of (.b i)) fun j ↦ of (.peripheral j) := (rfl)

/-- The `i`-th handle commutator `aᵢ⁻¹ bᵢ⁻¹ aᵢ bᵢ` of the relator of `S⁺(g, m)`, in the free group
on its generators. -/
def orientableHandle (g m : ℕ) (i : Fin g) : FreeGroup (OrientableGenerator g m) :=
  (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) * of (.b i)

theorem orientableHandle_def (g m : ℕ) (i : Fin g) :
    orientableHandle g m i =
      (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) * of (.b i) := (rfl)

/-- The image of the `i`-th handle commutator under a homomorphism out of the free group. -/
theorem map_orientableHandle {g m : ℕ} (φ : FreeGroup (OrientableGenerator g m) →* G) (i : Fin g) :
    φ (orientableHandle g m i) =
      (φ (of (.a i)))⁻¹ * (φ (of (.b i)))⁻¹ * φ (of (.a i)) * φ (of (.b i)) := by
  simp [orientableHandle_def]

/-- The image of the `i`-th handle commutator under `FreeGroup.lift`. -/
@[simp]
theorem lift_orientableHandle {g m : ℕ} (f : OrientableGenerator g m → G) (i : Fin g) :
    FreeGroup.lift f (orientableHandle g m i) =
      (f (.a i))⁻¹ * (f (.b i))⁻¹ * f (.a i) * f (.b i) := by
  simp [map_orientableHandle]

/-- The generator inclusion `OrientableGenerator.castSucc` sends the `i`-th handle commutator of
`S⁺(g, m)` to the `i`-th handle commutator of `S⁺(g + 1, m)`. -/
@[simp]
theorem map_castSucc_orientableHandle {g m : ℕ} (i : Fin g) :
    FreeGroup.map OrientableGenerator.castSucc (orientableHandle g m i) =
      orientableHandle (g + 1) m i.castSucc := by
  simp [orientableHandle_def]

/-- The relator of `S⁺(g, m)` is the product of its handle commutators, followed by the
peripheral generators. -/
theorem orientableRelator_eq_prod_mul_prod (g m : ℕ) :
    orientableRelator g m =
      (List.ofFn (orientableHandle g m)).prod * (List.ofFn fun j ↦ of (.peripheral j)).prod :=
  (rfl)

/-- The relator of the closed surface group `S⁺(g, 0)` is the product of its handle commutators. -/
theorem orientableRelator_zero_eq_prod (g : ℕ) :
    orientableRelator g 0 = (List.ofFn (orientableHandle g 0)).prod := by
  rw [orientableRelator_eq_prod_mul_prod, List.ofFn_zero, List.prod_nil, mul_one]

/-- The relator `[a₁, b₁] ⋯ [a_g, b_g]` of the closed orientable surface group `S⁺(g, 0)` is a
product of commutators. -/
theorem orientableRelator_mem_commutator (g : ℕ) :
    orientableRelator g 0 ∈ commutator (FreeGroup (OrientableGenerator g 0)) := by
  rw [orientableRelator_zero_eq_prod, commutator_def]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  simpa [orientableHandle_def, commutatorElement_def] using Subgroup.commutator_mem_commutator
    (Subgroup.mem_top (of (OrientableGenerator.a i : OrientableGenerator g 0))⁻¹)
    (Subgroup.mem_top (of (OrientableGenerator.b i : OrientableGenerator g 0))⁻¹)

/-- The product `[a₁, b₁] ⋯ [aₙ, bₙ]` of the first `n` handle commutators of the relator of the
closed surface group `S⁺(g, 0)`, in the free group. -/
def orientableHandlePrefix (g n : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  ((List.ofFn (orientableHandle g 0)).take n).prod

theorem orientableHandlePrefix_def (g n : ℕ) :
    orientableHandlePrefix g n = ((List.ofFn (orientableHandle g 0)).take n).prod := (rfl)

@[simp]
theorem orientableHandlePrefix_zero (g : ℕ) : orientableHandlePrefix g 0 = 1 := by
  simp [orientableHandlePrefix]

theorem orientableHandlePrefix_succ {g : ℕ} (i : Fin g) :
    orientableHandlePrefix g (i + 1) = orientableHandlePrefix g i * orientableHandle g 0 i := by
  rw [orientableHandlePrefix, orientableHandlePrefix, List.prod_take_succ _ _ (by simp),
    List.getElem_ofFn]

/-- The product of all the handle commutators is the relator. -/
@[simp]
theorem orientableHandlePrefix_self (g : ℕ) :
    orientableHandlePrefix g g = orientableRelator g 0 := by
  rw [orientableHandlePrefix, List.take_of_length_le (by simp), orientableRelator_zero_eq_prod]

/-- The product of the first `n ≤ g` handles of `S⁺(g + 1, 0)` is the image of the product of the
first `n` handles of `S⁺(g, 0)`. -/
theorem map_castSucc_orientableHandlePrefix {g n : ℕ} (hn : n ≤ g) :
    FreeGroup.map OrientableGenerator.castSucc (orientableHandlePrefix g n) =
      orientableHandlePrefix (g + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Both prefixes grow by the `n`-th handle, and the generator inclusion maps one to the other.
    have h := orientableHandlePrefix_succ (g := g) ⟨n, hn⟩
    have h' := orientableHandlePrefix_succ (g := g + 1) ⟨n, by omega⟩
    simp only at h h'
    simp [h, h', ih (by omega)]

/-- A sum of increments across the handles telescopes to the increment across the relator. -/
theorem sum_orientableHandlePrefix_sub {g : ℕ} {M : Type*} [AddCommGroup M]
    (F : FreeGroup (OrientableGenerator g 0) → M) :
    ∑ i : Fin g, (F (orientableHandlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) *
        of (.b i)) - F (orientableHandlePrefix g i)) =
      F (orientableRelator g 0) - F 1 := by
  have h (i : Fin g) : orientableHandlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) *
      of (.b i) = orientableHandlePrefix g (i + 1) := by
    simp [orientableHandlePrefix_succ, orientableHandle_def, mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ F (orientableHandlePrefix g (n + 1)) - F (orientableHandlePrefix g n)) g,
    Finset.sum_range_sub (fun n ↦ F (orientableHandlePrefix g n)) g, orientableHandlePrefix_self,
    orientableHandlePrefix_zero]

/-- The defining relator `c₁ ^ 2 ⋯ c_g ^ 2 p₁ ⋯ p_m` of `S⁻(g, m)` in the free group on its
generators. -/
def nonorientableRelator (g m : ℕ) : FreeGroup (NonorientableGenerator g m) :=
  nonorientableWord (fun i ↦ of (.c i)) fun j ↦ of (.peripheral j)

theorem nonorientableRelator_def (g m : ℕ) :
    nonorientableRelator g m =
      nonorientableWord (fun i ↦ of (.c i)) fun j ↦ of (.peripheral j) := (rfl)

/-- The orientable surface group
`S⁺(g, m) = ⟨a₁, b₁, …, a_g, b_g, p₁, …, p_m | [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m⟩`, the fundamental
group of the compact orientable surface of genus `g` with `m` boundary components. -/
abbrev Orientable (g m : ℕ) : Type := PresentedGroup {orientableRelator g m}

/-- The nonorientable surface group
`S⁻(g, m) = ⟨c₁, …, c_g, p₁, …, p_m | c₁ ^ 2 ⋯ c_g ^ 2 p₁ ⋯ p_m⟩`, for `g ≥ 1` the fundamental
group of the compact nonorientable surface of genus `g` with `m` boundary components. -/
abbrev Nonorientable (g m : ℕ) : Type := PresentedGroup {nonorientableRelator g m}

namespace Orientable

variable (g m : ℕ)

/-- The Euler characteristic `χ = 2 - 2g - m` of the compact orientable surface of genus `g` with
`m` boundary components, whose fundamental group is `S⁺(g, m)`. -/
def eulerChar : ℤ := 2 - 2 * g - m

theorem eulerChar_def : eulerChar g m = 2 - 2 * g - m := (rfl)

/-- The generator `aᵢ` of `S⁺(g, m)`. -/
def a (i : Fin g) : Orientable g m := PresentedGroup.of (.a i)

/-- The generator `bᵢ` of `S⁺(g, m)`. -/
def b (i : Fin g) : Orientable g m := PresentedGroup.of (.b i)

/-- The peripheral element `pⱼ` of `S⁺(g, m)`, a loop around the `j`-th boundary component. -/
def peripheral (j : Fin m) : Orientable g m := PresentedGroup.of (.peripheral j)

theorem a_def (i : Fin g) : a g m i = PresentedGroup.of (.a i) := (rfl)

theorem b_def (i : Fin g) : b g m i = PresentedGroup.of (.b i) := (rfl)

theorem peripheral_def (j : Fin m) : peripheral g m j = PresentedGroup.of (.peripheral j) := (rfl)

/-- The image in `S⁺(g, m)` of the `i`-th handle commutator is `aᵢ⁻¹ bᵢ⁻¹ aᵢ bᵢ`. -/
@[simp]
theorem mk_orientableHandle (i : Fin g) :
    PresentedGroup.mk _ (orientableHandle g m i) = (a g m i)⁻¹ * (b g m i)⁻¹ * a g m i * b g m i :=
  map_orientableHandle _ i

/-- The defining relation `[a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m = 1` of `S⁺(g, m)`. -/
@[simp]
theorem orientableWord_a_b_peripheral : orientableWord (a g m) (b g m) (peripheral g m) = 1 :=
  (map_orientableWord (PresentedGroup.mk _) _ _ _).symm.trans <|
    PresentedGroup.one_of_mem (Set.mem_singleton _)

/-- In `S⁺(g, m + 1)` the last peripheral element is determined by the other generators:
`p_{m+1} = ([a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m)⁻¹`. -/
theorem peripheral_last :
    peripheral g (m + 1) (Fin.last m) =
      ((List.ofFn fun i ↦
          (a g (m + 1) i)⁻¹ * (b g (m + 1) i)⁻¹ * a g (m + 1) i * b g (m + 1) i).prod *
        (List.ofFn fun j : Fin m ↦ peripheral g (m + 1) j.castSucc).prod)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := orientableWord_a_b_peripheral g (m + 1)
  rwa [orientableWord, List.ofFn_succ', List.prod_concat, ← mul_assoc] at h

/-- In `S⁺(g, m + 1)` the surface word of the generators other than the last peripheral element is
the inverse of the last peripheral element. -/
theorem orientableWord_peripheral_castSucc :
    orientableWord (a g (m + 1)) (b g (m + 1)) (fun j ↦ peripheral g (m + 1) j.castSucc) =
      (peripheral g (m + 1) (Fin.last m))⁻¹ := by
  rw [peripheral_last, inv_inv, orientableWord_def]

variable {g m}

/-- **The universal property of the orientable surface group.** Families `α β : Fin g → G` and
`γ : Fin m → G` whose surface word is trivial define a homomorphism out of `S⁺(g, m)` sending
`aᵢ, bᵢ, pⱼ` to `α i, β i, γ j`. -/
def lift (α β : Fin g → G) (γ : Fin m → G) (h : orientableWord α β γ = 1) :
    Orientable g m →* G :=
  PresentedGroup.toGroup
    (f := fun | .a i => α i | .b i => β i | .peripheral j => γ j) <| by
      rintro _ rfl
      rw [orientableRelator, map_orientableWord]
      simpa using h

@[simp]
theorem lift_a (α β : Fin g → G) (γ : Fin m → G) (h : orientableWord α β γ = 1) (i : Fin g) :
    lift α β γ h (a g m i) = α i :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_b (α β : Fin g → G) (γ : Fin m → G) (h : orientableWord α β γ = 1) (i : Fin g) :
    lift α β γ h (b g m i) = β i :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_peripheral (α β : Fin g → G) (γ : Fin m → G) (h : orientableWord α β γ = 1)
    (j : Fin m) : lift α β γ h (peripheral g m j) = γ j :=
  PresentedGroup.toGroup.of _

/-- If each image `φ aᵢ` commutes with `φ bᵢ`, for instance if `φ` kills the handle generators, the
ordered product of the images of the peripheral elements of `S⁺(g, m)` is trivial. -/
theorem prod_map_peripheral_eq_one {φ : Orientable g m →* G}
    (h : ∀ i, Commute (φ (a g m i)) (φ (b g m i))) :
    (List.ofFn fun j ↦ φ (peripheral g m j)).prod = 1 := by
  rw [← orientableWord_of_commute h, ← map_orientableWord, orientableWord_a_b_peripheral, map_one]

/-- If each image `φ aᵢ` commutes with `φ bᵢ`, for instance if `φ` kills the handle generators, the
two peripheral elements of `S⁺(g, 2)` have inverse images: `φ p₂ = (φ p₁)⁻¹`. -/
theorem map_peripheral_one_eq_inv {φ : Orientable g 2 →* G}
    (h : ∀ i, Commute (φ (a g 2 i)) (φ (b g 2 i))) :
    φ (peripheral g 2 1) = (φ (peripheral g 2 0))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [List.ofFn_succ] using prod_map_peripheral_eq_one h)

/-- A homomorphism out of `S⁺(g, m)` is determined by its values on the generators. -/
@[ext]
theorem hom_ext {f f' : Orientable g m →* G} (ha : ∀ i, f (a g m i) = f' (a g m i))
    (hb : ∀ i, f (b g m i) = f' (b g m i))
    (hp : ∀ j, f (peripheral g m j) = f' (peripheral g m j)) : f = f' :=
  PresentedGroup.ext fun
    | .a i => ha i
    | .b i => hb i
    | .peripheral j => hp j

/-- Homomorphisms `S⁺(g, m) →* G` correspond to the triples of families `(α, β, γ)` in `G` whose
surface word is trivial, by evaluation at the generators. -/
def homEquiv :
    (Orientable g m →* G) ≃
      {t : (Fin g → G) × (Fin g → G) × (Fin m → G) // orientableWord t.1 t.2.1 t.2.2 = 1} where
  toFun f := ⟨(fun i ↦ f (a g m i), fun i ↦ f (b g m i), fun j ↦ f (peripheral g m j)), by
    rw [← map_orientableWord, orientableWord_a_b_peripheral, map_one]⟩
  invFun t := lift t.val.1 t.val.2.1 t.val.2.2 t.property
  left_inv f := by ext <;> simp
  right_inv t := by ext <;> simp

@[simp]
theorem homEquiv_apply (f : Orientable g m →* G) :
    (homEquiv f : (Fin g → G) × (Fin g → G) × (Fin m → G)) =
      (fun i ↦ f (a g m i), fun i ↦ f (b g m i), fun j ↦ f (peripheral g m j)) := (rfl)

@[simp]
theorem homEquiv_symm_apply
    (t : {t : (Fin g → G) × (Fin g → G) × (Fin m → G) // orientableWord t.1 t.2.1 t.2.2 = 1}) :
    homEquiv.symm t = lift t.val.1 t.val.2.1 t.val.2.2 t.property := (rfl)

/-- Evaluation at the generators of `S⁺(g, m)` is equivariant for conjugation in `G`. -/
theorem homEquiv_conjAct_smul (k : ConjAct G) (f : Orientable g m →* G) :
    (homEquiv (k • f) : (Fin g → G) × (Fin g → G) × (Fin m → G)) =
      k • (homEquiv f : (Fin g → G) × (Fin g → G) × (Fin m → G)) := by
  ext <;> simp [MonoidHom.conjAct_smul_def, ConjAct.smul_def]

open Equiv in
/-- The orientable surface group of a surface of negative Euler characteristic is not
abelian. -/
theorem not_isMulCommutative_of_eulerChar_neg (h : eulerChar g m < 0) :
    ¬IsMulCommutative (Orientable g m) := by
  intro _
  -- A homomorphism to `Perm (Fin 3)`, given by the universal property, sends two generators to
  -- noncommuting permutations.
  have hne : (swap 0 1 * swap 1 2 : Perm (Fin 3)) ≠ swap 1 2 * swap 0 1 := by decide
  rw [eulerChar_def] at h
  rcases g with _ | _ | g
  · -- `p₁ ↦ (01)`, `p₂ ↦ (12)`, `p₃ ↦ ((01)(12))⁻¹`
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by lia⟩
    have hw : orientableWord Fin.elim0 Fin.elim0
        (Fin.cons (swap 0 1) (Fin.cons (swap 1 2) (Fin.cons (swap 0 1 * swap 1 2)⁻¹ 1)) :
          Fin (m + 3) → Perm (Fin 3)) = 1 := by
      simp [orientableWord_def, List.ofFn_succ, mul_assoc]
    have := congrArg (lift _ _ _ hw) (mul_comm' (peripheral 0 (m + 3) 0) (peripheral 0 (m + 3) 1))
    exact hne (by simpa using this)
  · -- `a₁ ↦ (01)`, `b₁ ↦ (12)`, `p₁ ↦ [(01), (12)]⁻¹`
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    have hw : orientableWord (fun _ : Fin 1 ↦ swap 0 1) (fun _ ↦ swap 1 2)
        (Fin.cons (swap 0 1 * swap 1 2 * swap 0 1 * swap 1 2)⁻¹ 1 :
          Fin (m + 1) → Perm (Fin 3)) = 1 := by
      simp [orientableWord_def, List.ofFn_succ, mul_assoc]
    have := congrArg (lift _ _ _ hw) (mul_comm' (a 1 (m + 1) 0) (b 1 (m + 1) 0))
    exact hne (by simpa using this)
  · -- `a₁ ↦ (01)`, `a₂ ↦ (12)`
    have hw : orientableWord (Fin.cons (swap 0 1) (Fin.cons (swap 1 2) 1) :
        Fin (g + 2) → Perm (Fin 3)) 1 (1 : Fin m → Perm (Fin 3)) = 1 := by
      simp [orientableWord_def, Pi.one_def]
    have := congrArg (lift _ _ _ hw) (mul_comm' (a (g + 2) m 0) (a (g + 2) m 1))
    exact hne (by simpa using this)

end Orientable

namespace Nonorientable

variable (g m : ℕ)

/-- The Euler characteristic `χ = 2 - g - m` of the compact nonorientable surface of genus `g`
with `m` boundary components, whose fundamental group is `S⁻(g, m)`. -/
def eulerChar : ℤ := 2 - g - m

theorem eulerChar_def : eulerChar g m = 2 - g - m := (rfl)

/-- The generator `cᵢ` of `S⁻(g, m)`. -/
def c (i : Fin g) : Nonorientable g m := PresentedGroup.of (.c i)

/-- The peripheral element `pⱼ` of `S⁻(g, m)`, a loop around the `j`-th boundary component. -/
def peripheral (j : Fin m) : Nonorientable g m := PresentedGroup.of (.peripheral j)

theorem c_def (i : Fin g) : c g m i = PresentedGroup.of (.c i) := (rfl)

theorem peripheral_def (j : Fin m) : peripheral g m j = PresentedGroup.of (.peripheral j) := (rfl)

/-- The defining relation `c₁ ^ 2 ⋯ c_g ^ 2 p₁ ⋯ p_m = 1` of `S⁻(g, m)`. -/
@[simp]
theorem nonorientableWord_c_peripheral : nonorientableWord (c g m) (peripheral g m) = 1 :=
  (map_nonorientableWord (PresentedGroup.mk _) _ _).symm.trans <|
    PresentedGroup.one_of_mem (Set.mem_singleton _)

/-- In `S⁻(g, m + 1)` the last peripheral element is determined by the other generators:
`p_{m+1} = (c₁ ^ 2 ⋯ c_g ^ 2 p₁ ⋯ p_m)⁻¹`. -/
theorem peripheral_last :
    peripheral g (m + 1) (Fin.last m) =
      ((List.ofFn fun i ↦ c g (m + 1) i ^ 2).prod *
        (List.ofFn fun j : Fin m ↦ peripheral g (m + 1) j.castSucc).prod)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := nonorientableWord_c_peripheral g (m + 1)
  rwa [nonorientableWord, List.ofFn_succ', List.prod_concat, ← mul_assoc] at h

/-- In `S⁻(g, m + 1)` the surface word of the generators other than the last peripheral element is
the inverse of the last peripheral element. -/
theorem nonorientableWord_peripheral_castSucc :
    nonorientableWord (c g (m + 1)) (fun j ↦ peripheral g (m + 1) j.castSucc) =
      (peripheral g (m + 1) (Fin.last m))⁻¹ := by
  rw [peripheral_last, inv_inv, nonorientableWord_def]

variable {g m}

/-- **The universal property of the nonorientable surface group.** Families `κ : Fin g → G` and
`γ : Fin m → G` whose surface word is trivial define a homomorphism out of `S⁻(g, m)` sending
`cᵢ, pⱼ` to `κ i, γ j`. -/
def lift (κ : Fin g → G) (γ : Fin m → G) (h : nonorientableWord κ γ = 1) :
    Nonorientable g m →* G :=
  PresentedGroup.toGroup (f := fun | .c i => κ i | .peripheral j => γ j) <| by
    rintro _ rfl
    rw [nonorientableRelator, map_nonorientableWord]
    simpa using h

@[simp]
theorem lift_c (κ : Fin g → G) (γ : Fin m → G) (h : nonorientableWord κ γ = 1) (i : Fin g) :
    lift κ γ h (c g m i) = κ i :=
  PresentedGroup.toGroup.of _

@[simp]
theorem lift_peripheral (κ : Fin g → G) (γ : Fin m → G) (h : nonorientableWord κ γ = 1)
    (j : Fin m) : lift κ γ h (peripheral g m j) = γ j :=
  PresentedGroup.toGroup.of _

/-- A homomorphism out of `S⁻(g, m)` is determined by its values on the generators. -/
@[ext]
theorem hom_ext {f f' : Nonorientable g m →* G} (hc : ∀ i, f (c g m i) = f' (c g m i))
    (hp : ∀ j, f (peripheral g m j) = f' (peripheral g m j)) : f = f' :=
  PresentedGroup.ext fun
    | .c i => hc i
    | .peripheral j => hp j

/-- Homomorphisms `S⁻(g, m) →* G` correspond to the pairs of families `(κ, γ)` in `G` whose
surface word is trivial, by evaluation at the generators. -/
def homEquiv :
    (Nonorientable g m →* G) ≃
      {t : (Fin g → G) × (Fin m → G) // nonorientableWord t.1 t.2 = 1} where
  toFun f := ⟨(fun i ↦ f (c g m i), fun j ↦ f (peripheral g m j)), by
    rw [← map_nonorientableWord, nonorientableWord_c_peripheral, map_one]⟩
  invFun t := lift t.val.1 t.val.2 t.property
  left_inv f := by ext <;> simp
  right_inv t := by ext <;> simp

@[simp]
theorem homEquiv_apply (f : Nonorientable g m →* G) :
    (homEquiv f : (Fin g → G) × (Fin m → G)) =
      (fun i ↦ f (c g m i), fun j ↦ f (peripheral g m j)) := (rfl)

@[simp]
theorem homEquiv_symm_apply
    (t : {t : (Fin g → G) × (Fin m → G) // nonorientableWord t.1 t.2 = 1}) :
    homEquiv.symm t = lift t.val.1 t.val.2 t.property := (rfl)

/-- Two generators `cᵢ` and `cⱼ` of the nonorientable surface group `S⁻(g, m)` commute only when
they are equal. In particular `S⁻(g, m)` is not commutative for `g ≥ 2`. -/
@[simp]
theorem commute_c_iff {i j : Fin g} : Commute (c g m i) (c g m j) ↔ i = j := by
  classical
  refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ .refl _⟩
  -- Send `cᵢ` and `cⱼ` to two noncommuting reflections of the dihedral group of order `6` and
  -- every other generator to `1`. Reflections square to `1`, so the relator is killed.
  let κ : Fin g → DihedralGroup 3 := fun k ↦
    if k = i then .sr 0 else if k = j then .sr 1 else 1
  have hκ (k : Fin g) : κ k ^ 2 = 1 := by
    simp only [κ]
    split_ifs <;> simp [sq]
  have := (h.map (lift κ (fun _ ↦ 1) (by simp [nonorientableWord_def, hκ, List.ofFn_const]))).eq
  have hne : (DihedralGroup.sr 0 : DihedralGroup 3) * .sr 1 ≠ .sr 1 * .sr 0 := by decide
  exact hne (by simpa [κ, Ne.symm hij] using this)

open Equiv in
/-- The nonorientable surface group `S⁻(g, m)` is not abelian when the surface has negative
Euler characteristic or genus at least two. -/
theorem not_isMulCommutative (h : 2 ≤ g ∨ eulerChar g m < 0) :
    ¬IsMulCommutative (Nonorientable g m) := by
  intro _
  -- A homomorphism to `Perm (Fin 3)`, given by the universal property, sends two generators to
  -- noncommuting permutations.
  have hne : (swap 0 1 * swap 1 2 : Perm (Fin 3)) ≠ swap 1 2 * swap 0 1 := by decide
  rw [eulerChar_def] at h
  rcases g with _ | _ | g
  · -- `p₁ ↦ (01)`, `p₂ ↦ (12)`, `p₃ ↦ ((01)(12))⁻¹`
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by lia⟩
    have hw : nonorientableWord Fin.elim0
        (Fin.cons (swap 0 1) (Fin.cons (swap 1 2) (Fin.cons (swap 0 1 * swap 1 2)⁻¹ 1)) :
          Fin (m + 3) → Perm (Fin 3)) = 1 := by
      simp [nonorientableWord_def, List.ofFn_succ]
    have := congrArg (lift _ _ hw) (mul_comm' (peripheral 0 (m + 3) 0) (peripheral 0 (m + 3) 1))
    exact hne (by simpa using this)
  · -- `c₁ ↦ (01)`, `p₁ ↦ (12)`, `p₂ ↦ (12)`
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by lia⟩
    have hw : nonorientableWord (fun _ : Fin 1 ↦ swap 0 1)
        (Fin.cons (swap 1 2) (Fin.cons (swap 1 2) 1) : Fin (m + 2) → Perm (Fin 3)) = 1 := by
      simp [nonorientableWord_def, List.ofFn_succ, Pi.one_def, pow_two]
    have := congrArg (lift _ _ hw) (mul_comm' (c 1 (m + 2) 0) (peripheral 1 (m + 2) 0))
    exact hne (by simpa using this)
  · -- `c₁ ↦ (01)`, `c₂ ↦ (12)`
    have hw : nonorientableWord (Fin.cons (swap 0 1) (Fin.cons (swap 1 2) 1) :
        Fin (g + 2) → Perm (Fin 3)) (1 : Fin m → Perm (Fin 3)) = 1 := by
      simp [nonorientableWord_def, List.ofFn_succ, Pi.one_def, pow_two]
    have := congrArg (lift _ _ hw) (mul_comm' (c (g + 2) m 0) (c (g + 2) m 1))
    exact hne (by simpa using this)

end Nonorientable

end SurfaceGroup

end TauCeti
