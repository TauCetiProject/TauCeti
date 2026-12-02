/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
import Mathlib.Tactic.Group

/-!
# Twists in the algebraic pure mapping class group

This file constructs explicit elements of the algebraic pure mapping class group
`TauCeti.SurfaceGroup.Orientable.pureMappingClassAut g m` of the orientable surface group
`S⁺(g, m)`, with the commutator convention `[x, y] = x⁻¹ y⁻¹ x y` of
`TauCeti.SurfaceGroup.orientableWord`. Each comes in a one-parameter family `k ↦ φₖ` with
`φₖ φₗ = φₖ₊ₗ`, so its powers are explicit.

* `twistA i k` sends `bᵢ` to `aᵢᵏ bᵢ`. It preserves `[aᵢ, bᵢ]`, and on the abelianization it adds
  `k [aᵢ]` to `[bᵢ]`, which is the effect of a power of a Dehn twist about `aᵢ`.
* `twistB i k` sends `aᵢ` to `bᵢᵏ aᵢ`, and on the abelianization it adds `k [bᵢ]` to `[aᵢ]`.
* In `S⁺(g + 1, m)`, for the last handle `(a, b)` and `j : ℕ`, put
  `t = b⁻¹ a b p₁ ⋯ pⱼ` (`handlePeripheralLoop j`). The automorphism `handlePeripheralTwist j k`
  sends `b` to `b tᵏ`, conjugates `p₁, …, pⱼ` by `tᵏ` and fixes every other generator. It fixes
  `t`, and on the abelianization it adds `k ([a] + [p₁] + ⋯ + [pⱼ])` to `[b]`. For `j ≥ m` all
  peripheral elements are taken. Twists inside a handle act on the abelianization without
  involving the peripheral classes; this twist relates the handle to the boundary components.

The twists inside a handle fix every peripheral element, and `handlePeripheralTwist` sends each
peripheral element to a conjugate, so all of them lie in the algebraic pure mapping class group.

## Main definitions

* `TauCeti.SurfaceGroup.Orientable.twistA`, `TauCeti.SurfaceGroup.Orientable.twistB`: the twists
  inside a handle.
* `TauCeti.SurfaceGroup.Orientable.handlePeripheralLoop`: the element `b⁻¹ a b p₁ ⋯ pⱼ`.
* `TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist`: the twist coupling the last handle to
  the first `j` boundary components.

## Main results

* `TauCeti.SurfaceGroup.Orientable.twistA_mem_pureMappingClassAut`,
  `TauCeti.SurfaceGroup.Orientable.twistB_mem_pureMappingClassAut`,
  `TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist_mem_pureMappingClassAut`: the twists are
  pure.
* `TauCeti.SurfaceGroup.Orientable.twistA_pow` and its analogues: powers of a twist are twists.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  Proposition 6.3, for the action of a Dehn twist on homology.
* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), proof of Lemma 2.3.2, where twists about a nonseparating curve and about a curve in
  the class `a₁ + cⱼ` are used.
-/

public section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

variable {g m : ℕ}

/-! ### Twists inside a handle -/

section Handle

variable {G : Type*} [Group G]

/-- Replacing `βᵢ` by `αᵢ ^ k * βᵢ` does not change the orientable surface word. -/
private theorem orientableWord_update_right (α β : Fin g → G) (γ : Fin m → G) (i : Fin g)
    (k : ℤ) : orientableWord α (Function.update β i (α i ^ k * β i)) γ = orientableWord α β γ := by
  simp only [orientableWord_def]
  congr 3
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]
    group
  · rw [Function.update_of_ne hl]

/-- Replacing `αᵢ` by `βᵢ ^ k * αᵢ` does not change the orientable surface word. -/
private theorem orientableWord_update_left (α β : Fin g → G) (γ : Fin m → G) (i : Fin g)
    (k : ℤ) : orientableWord (Function.update α i (β i ^ k * α i)) β γ = orientableWord α β γ := by
  simp only [orientableWord_def]
  congr 3
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]
    group
  · rw [Function.update_of_ne hl]

end Handle

/-- The endomorphism of `S⁺(g, m)` sending `bᵢ` to `aᵢ ^ k * bᵢ` and fixing the other
generators. -/
private def twistAHom (i : Fin g) (k : ℤ) : Orientable g m →* Orientable g m :=
  lift (a g m) (Function.update (b g m) i (a g m i ^ k * b g m i)) (peripheral g m) <| by
    rw [orientableWord_update_right, orientableWord_a_b_peripheral]

private theorem twistAHom_comp (i : Fin g) (k l : ℤ) :
    (twistAHom (m := m) i k).comp (twistAHom i l) = twistAHom i (k + l) := by
  ext j
  · simp [twistAHom]
  · rcases eq_or_ne j i with rfl | hj
    · simp only [twistAHom, MonoidHom.comp_apply, lift_b, Function.update_self, map_mul,
        map_zpow, lift_a]
      group
    · simp [twistAHom, Function.update_of_ne hj]
  · simp [twistAHom]

private theorem twistAHom_zero (i : Fin g) : twistAHom (m := m) i 0 = MonoidHom.id _ := by
  ext <;> simp [twistAHom]

/-- **The twist about `aᵢ`**: the automorphism of `S⁺(g, m)` sending `bᵢ` to `aᵢ ^ k * bᵢ` and
fixing every other generator. On the abelianization it adds `k [aᵢ]` to `[bᵢ]`. -/
def twistA (i : Fin g) (k : ℤ) : MulAut (Orientable g m) :=
  MonoidHom.toMulEquiv (twistAHom i k) (twistAHom i (-k))
    (by rw [twistAHom_comp, neg_add_cancel, twistAHom_zero])
    (by rw [twistAHom_comp, add_neg_cancel, twistAHom_zero])

@[simp]
theorem twistA_a (i j : Fin g) (k : ℤ) : twistA i k (a g m j) = a g m j := by
  simp [twistA, twistAHom]

@[simp]
theorem twistA_b_self (i : Fin g) (k : ℤ) : twistA i k (b g m i) = a g m i ^ k * b g m i := by
  simp [twistA, twistAHom]

theorem twistA_b_of_ne {i j : Fin g} (h : j ≠ i) (k : ℤ) : twistA i k (b g m j) = b g m j := by
  simp [twistA, twistAHom, Function.update_of_ne h]

@[simp]
theorem twistA_peripheral (i : Fin g) (k : ℤ) (j : Fin m) :
    twistA i k (peripheral g m j) = peripheral g m j := by
  simp [twistA, twistAHom]

@[simp]
theorem twistA_mul (i : Fin g) (k l : ℤ) : twistA (m := m) i k * twistA i l = twistA i (k + l) :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (twistAHom_comp i k l) x

@[simp]
theorem twistA_zero (i : Fin g) : twistA (m := m) i 0 = 1 :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (twistAHom_zero i) x

theorem twistA_pow (i : Fin g) (k : ℤ) (n : ℕ) : twistA (m := m) i k ^ n = twistA i (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, twistA_mul]
    congr 1
    push_cast
    ring

/-- The twist about `aᵢ` fixes every peripheral element, so it is pure. -/
theorem twistA_mem_pureMappingClassAut (i : Fin g) (k : ℤ) :
    twistA i k ∈ pureMappingClassAut g m :=
  mem_pureMappingClassAut.2 fun j ↦ by rw [twistA_peripheral]

/-- The endomorphism of `S⁺(g, m)` sending `aᵢ` to `bᵢ ^ k * aᵢ` and fixing the other
generators. -/
private def twistBHom (i : Fin g) (k : ℤ) : Orientable g m →* Orientable g m :=
  lift (Function.update (a g m) i (b g m i ^ k * a g m i)) (b g m) (peripheral g m) <| by
    rw [orientableWord_update_left, orientableWord_a_b_peripheral]

private theorem twistBHom_comp (i : Fin g) (k l : ℤ) :
    (twistBHom (m := m) i k).comp (twistBHom i l) = twistBHom i (k + l) := by
  ext j
  · rcases eq_or_ne j i with rfl | hj
    · simp only [twistBHom, MonoidHom.comp_apply, lift_a, Function.update_self, map_mul,
        map_zpow, lift_b]
      group
    · simp [twistBHom, Function.update_of_ne hj]
  · simp [twistBHom]
  · simp [twistBHom]

private theorem twistBHom_zero (i : Fin g) : twistBHom (m := m) i 0 = MonoidHom.id _ := by
  ext <;> simp [twistBHom]

/-- **The twist about `bᵢ`**: the automorphism of `S⁺(g, m)` sending `aᵢ` to `bᵢ ^ k * aᵢ` and
fixing every other generator. On the abelianization it adds `k [bᵢ]` to `[aᵢ]`. -/
def twistB (i : Fin g) (k : ℤ) : MulAut (Orientable g m) :=
  MonoidHom.toMulEquiv (twistBHom i k) (twistBHom i (-k))
    (by rw [twistBHom_comp, neg_add_cancel, twistBHom_zero])
    (by rw [twistBHom_comp, add_neg_cancel, twistBHom_zero])

@[simp]
theorem twistB_a_self (i : Fin g) (k : ℤ) : twistB i k (a g m i) = b g m i ^ k * a g m i := by
  simp [twistB, twistBHom]

theorem twistB_a_of_ne {i j : Fin g} (h : j ≠ i) (k : ℤ) : twistB i k (a g m j) = a g m j := by
  simp [twistB, twistBHom, Function.update_of_ne h]

@[simp]
theorem twistB_b (i j : Fin g) (k : ℤ) : twistB i k (b g m j) = b g m j := by
  simp [twistB, twistBHom]

@[simp]
theorem twistB_peripheral (i : Fin g) (k : ℤ) (j : Fin m) :
    twistB i k (peripheral g m j) = peripheral g m j := by
  simp [twistB, twistBHom]

@[simp]
theorem twistB_mul (i : Fin g) (k l : ℤ) : twistB (m := m) i k * twistB i l = twistB i (k + l) :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (twistBHom_comp i k l) x

@[simp]
theorem twistB_zero (i : Fin g) : twistB (m := m) i 0 = 1 :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (twistBHom_zero i) x

theorem twistB_pow (i : Fin g) (k : ℤ) (n : ℕ) : twistB (m := m) i k ^ n = twistB i (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, twistB_mul]
    congr 1
    push_cast
    ring

/-- The twist about `bᵢ` fixes every peripheral element, so it is pure. -/
theorem twistB_mem_pureMappingClassAut (i : Fin g) (k : ℤ) :
    twistB i k ∈ pureMappingClassAut g m :=
  mem_pureMappingClassAut.2 fun j ↦ by rw [twistB_peripheral]

/-! ### Coupling the last handle to the boundary components -/

section Conj

variable {G : Type*} [Group G]

/-- Conjugating the first `j` entries of a list of group elements by `x` conjugates the product
of those entries by `x`. -/
private theorem prod_take_ofFn_conj (γ : Fin m → G) (x : G) (j : ℕ) :
    ((List.ofFn fun l : Fin m ↦ if (l : ℕ) < j then x⁻¹ * γ l * x else γ l).take j).prod =
      x⁻¹ * ((List.ofFn γ).take j).prod * x := by
  have hmap : (List.ofFn fun l : Fin m ↦ if (l : ℕ) < j then x⁻¹ * γ l * x else γ l).take j =
      ((List.ofFn γ).take j).map (MulAut.conj x⁻¹) := by
    refine List.ext_getElem (by simp) fun l h₁ _ ↦ ?_
    simp only [List.length_take, List.length_ofFn, lt_inf_iff] at h₁
    simp [h₁.1]
  rw [hmap, ← map_list_prod, MulAut.conj_apply, inv_inv]

/-- Conjugating the first `j` entries of a list of group elements by `x` replaces the product of
those entries by its conjugate. -/
private theorem prod_ofFn_conj (γ : Fin m → G) (x : G) (j : ℕ) :
    (List.ofFn fun l : Fin m ↦ if (l : ℕ) < j then x⁻¹ * γ l * x else γ l).prod =
      x⁻¹ * ((List.ofFn γ).take j).prod * x * ((List.ofFn γ).drop j).prod := by
  rw [← List.prod_take_mul_prod_drop _ j, prod_take_ofFn_conj]
  congr 2
  exact List.ext_getElem (by simp) fun l _ _ ↦ by simp

end Conj

/-- The element `b⁻¹ a b p₁ ⋯ pⱼ` of `S⁺(g + 1, m)`, for the last handle `(a, b)` and the first `j`
peripheral elements. On the abelianization it is `[a] + [p₁] + ⋯ + [pⱼ]`. -/
def handlePeripheralLoop (j : ℕ) : Orientable (g + 1) m :=
  (b (g + 1) m (Fin.last g))⁻¹ * a (g + 1) m (Fin.last g) * b (g + 1) m (Fin.last g) *
    ((List.ofFn (peripheral (g + 1) m)).take j).prod

theorem handlePeripheralLoop_def (j : ℕ) :
    handlePeripheralLoop (g := g) (m := m) j =
      (b (g + 1) m (Fin.last g))⁻¹ * a (g + 1) m (Fin.last g) * b (g + 1) m (Fin.last g) *
        ((List.ofFn (peripheral (g + 1) m)).take j).prod := (rfl)

private theorem orientableWord_handlePeripheral (j : ℕ) (k : ℤ) :
    orientableWord (a (g + 1) m)
      (Function.update (b (g + 1) m) (Fin.last g)
        (b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k))
      (fun l ↦ if (l : ℕ) < j then
        (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k
        else peripheral (g + 1) m l) = 1 := by
  have h := orientableWord_a_b_peripheral (g + 1) m
  rw [orientableWord_def, List.ofFn_succ', List.prod_concat,
    ← List.prod_take_mul_prod_drop (List.ofFn (peripheral (g + 1) m)) j] at h
  rw [orientableWord_def, List.ofFn_succ', List.prod_concat, prod_ofFn_conj]
  simp only [Function.update_self, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
    Function.update_of_ne]
  -- Write `t = b⁻¹ a b P` for the loop and `x = tᵏ`; the new word is the old one with `t`
  -- replaced by its conjugate `x⁻¹ t x = t`.
  obtain ⟨x, hx⟩ : ∃ x, handlePeripheralLoop (g := g) (m := m) j ^ k = x := ⟨_, rfl⟩
  have hxt : x⁻¹ * handlePeripheralLoop j * x = handlePeripheralLoop j := by
    rw [← hx]
    group
  rw [hx]
  rw [handlePeripheralLoop] at hxt
  set C := (List.ofFn fun i : Fin g ↦ (a (g + 1) m i.castSucc)⁻¹ * (b (g + 1) m i.castSucc)⁻¹ *
    a (g + 1) m i.castSucc * b (g + 1) m i.castSucc).prod
  set A := a (g + 1) m (Fin.last g)
  set B := b (g + 1) m (Fin.last g)
  set P := ((List.ofFn (peripheral (g + 1) m)).take j).prod
  set S := ((List.ofFn (peripheral (g + 1) m)).drop j).prod
  calc C * (A⁻¹ * (B * x)⁻¹ * A * (B * x)) * (x⁻¹ * P * x * S)
      = C * A⁻¹ * (x⁻¹ * (B⁻¹ * A * B * P) * x) * S := by group
    _ = C * (A⁻¹ * B⁻¹ * A * B) * (P * S) := by rw [hxt]; group
    _ = 1 := h

/-- The endomorphism of `S⁺(g + 1, m)` sending `b` to `b tᵏ`, for the last handle `(a, b)` and
`t = b⁻¹ a b p₁ ⋯ pⱼ`, conjugating `p₁, …, pⱼ` by `tᵏ` and fixing the other generators. -/
private def handlePeripheralTwistHom (j : ℕ) (k : ℤ) :
    Orientable (g + 1) m →* Orientable (g + 1) m :=
  lift (a (g + 1) m)
    (Function.update (b (g + 1) m) (Fin.last g)
      (b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k))
    (fun l ↦ if (l : ℕ) < j then
      (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k
      else peripheral (g + 1) m l)
    (orientableWord_handlePeripheral j k)

private theorem handlePeripheralTwistHom_loop (j : ℕ) (k : ℤ) :
    handlePeripheralTwistHom j k (handlePeripheralLoop (g := g) (m := m) j) =
      handlePeripheralLoop j := by
  conv_lhs => rw [handlePeripheralLoop]
  simp only [handlePeripheralTwistHom, map_mul, map_inv, lift_a, lift_b, Function.update_self,
    map_list_prod, List.map_take, List.map_ofFn, Function.comp_def, lift_peripheral]
  rw [prod_take_ofFn_conj]
  obtain ⟨x, hx⟩ : ∃ x, handlePeripheralLoop (g := g) (m := m) j ^ k = x := ⟨_, rfl⟩
  have hxt : x⁻¹ * handlePeripheralLoop j * x = handlePeripheralLoop j := by
    rw [← hx]
    group
  rw [hx]
  conv_rhs => rw [← hxt, handlePeripheralLoop]
  group

private theorem handlePeripheralTwistHom_comp (j : ℕ) (k l : ℤ) :
    (handlePeripheralTwistHom (g := g) (m := m) j k).comp (handlePeripheralTwistHom j l) =
      handlePeripheralTwistHom j (k + l) := by
  ext i
  · simp [handlePeripheralTwistHom]
  · rcases eq_or_ne i (Fin.last g) with rfl | hi
    · simp only [MonoidHom.comp_apply]
      simp only [handlePeripheralTwistHom, lift_b, Function.update_self, map_mul, map_zpow]
      rw [← handlePeripheralTwistHom, handlePeripheralTwistHom_loop, mul_assoc, ← zpow_add]
    · simp [handlePeripheralTwistHom, Function.update_of_ne hi]
  · by_cases hi : (i : ℕ) < j
    · simp only [MonoidHom.comp_apply]
      simp only [handlePeripheralTwistHom, lift_peripheral, hi, ite_true, map_mul, map_inv,
        map_zpow]
      rw [← handlePeripheralTwistHom, handlePeripheralTwistHom_loop]
      group
    · simp [handlePeripheralTwistHom, hi]

private theorem handlePeripheralTwistHom_zero (j : ℕ) :
    handlePeripheralTwistHom (g := g) (m := m) j 0 = MonoidHom.id _ := by
  ext <;> simp [handlePeripheralTwistHom]

/-- **The twist coupling the last handle to the first `j` boundary components**: for the last
handle `(a, b)` of `S⁺(g + 1, m)` and `t = b⁻¹ a b p₁ ⋯ pⱼ` (`handlePeripheralLoop j`), the
automorphism sending `b` to `b tᵏ`, conjugating each of `p₁, …, pⱼ` by `tᵏ` and fixing the other
generators. It fixes `t`, and on the abelianization it adds `k ([a] + [p₁] + ⋯ + [pⱼ])` to `[b]`. -/
def handlePeripheralTwist (j : ℕ) (k : ℤ) : MulAut (Orientable (g + 1) m) :=
  MonoidHom.toMulEquiv (handlePeripheralTwistHom j k) (handlePeripheralTwistHom j (-k))
    (by rw [handlePeripheralTwistHom_comp, neg_add_cancel, handlePeripheralTwistHom_zero])
    (by rw [handlePeripheralTwistHom_comp, add_neg_cancel, handlePeripheralTwistHom_zero])

@[simp]
theorem handlePeripheralTwist_a (j : ℕ) (k : ℤ) (i : Fin (g + 1)) :
    handlePeripheralTwist j k (a (g + 1) m i) = a (g + 1) m i := by
  simp [handlePeripheralTwist, handlePeripheralTwistHom]

@[simp]
theorem handlePeripheralTwist_b_last (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k (b (g + 1) m (Fin.last g)) =
      b (g + 1) m (Fin.last g) * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwist, handlePeripheralTwistHom]

@[simp]
theorem handlePeripheralTwist_b_castSucc (j : ℕ) (k : ℤ) (i : Fin g) :
    handlePeripheralTwist j k (b (g + 1) m i.castSucc) = b (g + 1) m i.castSucc := by
  simp [handlePeripheralTwist, handlePeripheralTwistHom, Fin.castSucc_ne_last]

theorem handlePeripheralTwist_peripheral_of_lt {j : ℕ} (k : ℤ) {l : Fin m} (hl : (l : ℕ) < j) :
    handlePeripheralTwist j k (peripheral (g + 1) m l) =
      (handlePeripheralLoop j ^ k)⁻¹ * peripheral (g + 1) m l * handlePeripheralLoop j ^ k := by
  simp [handlePeripheralTwist, handlePeripheralTwistHom, hl]

theorem handlePeripheralTwist_peripheral_of_le {j : ℕ} (k : ℤ) {l : Fin m} (hl : j ≤ l) :
    handlePeripheralTwist j k (peripheral (g + 1) m l) = peripheral (g + 1) m l := by
  simp [handlePeripheralTwist, handlePeripheralTwistHom, hl.not_gt]

/-- The twist fixes the loop `b⁻¹ a b p₁ ⋯ pⱼ` it is built from. -/
@[simp]
theorem handlePeripheralTwist_handlePeripheralLoop (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k (handlePeripheralLoop (g := g) (m := m) j) =
      handlePeripheralLoop j :=
  handlePeripheralTwistHom_loop j k

@[simp]
theorem handlePeripheralTwist_mul (j : ℕ) (k l : ℤ) :
    handlePeripheralTwist (g := g) (m := m) j k * handlePeripheralTwist j l =
      handlePeripheralTwist j (k + l) :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (handlePeripheralTwistHom_comp j k l) x

@[simp]
theorem handlePeripheralTwist_zero (j : ℕ) : handlePeripheralTwist (g := g) (m := m) j 0 = 1 :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (handlePeripheralTwistHom_zero j) x

theorem handlePeripheralTwist_pow (j : ℕ) (k : ℤ) (n : ℕ) :
    handlePeripheralTwist (g := g) (m := m) j k ^ n = handlePeripheralTwist j (n * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, handlePeripheralTwist_mul]
    congr 1
    push_cast
    ring

/-- The twist coupling the last handle to the boundary components sends each peripheral element
to a conjugate, so it is pure. -/
theorem handlePeripheralTwist_mem_pureMappingClassAut (j : ℕ) (k : ℤ) :
    handlePeripheralTwist j k ∈ pureMappingClassAut (g + 1) m := by
  refine mem_pureMappingClassAut.2 fun l ↦ ?_
  rcases lt_or_ge (l : ℕ) j with hl | hl
  · rw [handlePeripheralTwist_peripheral_of_lt k hl, isConj_comm, isConj_iff]
    exact ⟨(handlePeripheralLoop j ^ k)⁻¹, by group⟩
  · rw [handlePeripheralTwist_peripheral_of_le k hl]

end Orientable

end SurfaceGroup

end TauCeti
