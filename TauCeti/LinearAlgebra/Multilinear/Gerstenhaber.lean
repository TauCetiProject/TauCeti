/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Gerstenhaber's composition of multilinear maps

Let `f` be a multilinear map in `p` arguments from `M` to `N`, and `g` a multilinear map in `q`
arguments from `M` to itself. Inserting the value of `g` as the `i`-th argument of `f` gives the
**partial composition** (`MultilinearMap.compAt`)

`(f ∘ᵢ g)(a₀, …, aₙ₋₁) = f(a₀, …, aᵢ₋₁, g(aᵢ, …, aᵢ₊q₋₁), aᵢ₊q, …, aₙ₋₁)`,

a multilinear map in `n = p + q - 1` arguments. **Gerstenhaber's composition**
(`MultilinearMap.gerstenhaberComp`) is the signed sum

`f ∘ g = ∑_{i < p} (-1)^{i (q - 1)} f ∘ᵢ g`.

For `N = M` these are the operations of Gerstenhaber on the Hochschild cochains of an algebra with
coefficients in itself; they do not use the multiplication.

The number of arguments of the composition is given by a proof of `p + q = n + 1`. For `p = 0`
there is no argument to insert into, and the composition is `0`; for `p = q = 0` it has no
meaningful number of arguments and is not defined. The sign is written `(-1)^{i (q + 1)}`, which
has the same parity and makes sense for `q = 0`.

## Main definitions

* `MultilinearMap.compAt`: the partial composition `f ∘ᵢ g`.
* `MultilinearMap.gerstenhaberComp`: Gerstenhaber's composition `f ∘ g`.
* `MultilinearMap.compAtₗ`, `MultilinearMap.gerstenhaberCompₗ`: the same as bilinear maps in `f`
  and `g`.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

open Function

namespace MultilinearMap

section Tuple

variable {M : Type*} {p q n : ℕ}

/-- The tuple `(a₀, …, aᵢ₋₁, g(aᵢ, …, aᵢ₊q₋₁), aᵢ₊q, …, aₙ₋₁)`. -/
private def compAtTuple (g : (Fin q → M) → M) (h : p + q = n + 1) (i : Fin p) (a : Fin n → M)
    (j : Fin p) : M :=
  if hj : (j : ℕ) < i then a ⟨j, by omega⟩
  else if hj' : (j : ℕ) = i then g fun l ↦ a ⟨i + l, by omega⟩
  else a ⟨j + q - 1, by omega⟩

/-- The entry of `compAtTuple` in which the argument `aₗ` appears. -/
private def compAtPos (h : p + q = n + 1) (i : Fin p) (l : Fin n) : Fin p :=
  ⟨if (l : ℕ) < i then l else if (l : ℕ) < i + q then i else l + 1 - q, by split_ifs <;> omega⟩

private theorem compAtTuple_update [DecidableEq (Fin n)] (g : (Fin q → M) → M)
    (h : p + q = n + 1) (i : Fin p) (a : Fin n → M) (l : Fin n) (x : M) :
    compAtTuple g h i (update a l x) =
      update (compAtTuple g h i a) (compAtPos h i l)
        (compAtTuple g h i (update a l x) (compAtPos h i l)) := by
  funext j
  by_cases hj : j = compAtPos h i l
  · rw [hj, update_self]
  · rw [update_of_ne hj]
    replace hj : (j : ℕ) ≠ if (l : ℕ) < i then (l : ℕ) else if (l : ℕ) < i + q then i
      else l + 1 - q := fun hj' ↦ hj (Fin.ext hj')
    unfold compAtTuple
    split_ifs at hj ⊢ <;>
      first
      | exact update_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _
      | exact congrArg g (funext fun k ↦ update_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _)

/-- The entry of `compAtTuple` in which the argument `aₗ` appears is a linear function of `aₗ`:
the values of `g` with one argument replaced, or that argument. -/
private theorem compAtTuple_update_compAtPos [DecidableEq (Fin n)] (g : (Fin q → M) → M)
    (h : p + q = n + 1) (i : Fin p) (a : Fin n → M) (l : Fin n) :
    (∃ k : Fin q, ∀ x, compAtTuple g h i (update a l x) (compAtPos h i l) =
        g (update (fun k ↦ a ⟨i + k, by omega⟩) k x)) ∨
      ∀ x, compAtTuple g h i (update a l x) (compAtPos h i l) = x := by
  have hval : (compAtPos h i l : ℕ) =
      if (l : ℕ) < i then (l : ℕ) else if (l : ℕ) < i + q then i else l + 1 - q := rfl
  by_cases hl : (i : ℕ) ≤ l ∧ (l : ℕ) < i + q
  · refine .inl ⟨⟨l - i, by omega⟩, fun x ↦ ?_⟩
    have hpos : (compAtPos h i l : ℕ) = i := by rw [hval]; split_ifs <;> omega
    rw [compAtTuple, dite_eq_right (by omega), dite_eq_left hpos]
    refine congrArg g (funext fun k ↦ ?_)
    simp only [update_apply, Fin.ext_iff]
    exact if_congr (by omega) rfl rfl
  · refine .inr fun x ↦ ?_
    unfold compAtTuple
    split_ifs with h₁ h₂
    · rw [Fin.ext (a := ⟨_, _⟩) (b := l) (by simp only [hval] at h₁ ⊢; split_ifs at * <;> omega),
        update_self]
    · rw [hval] at h₂
      split_ifs at h₂ <;> omega
    · rw [Fin.ext (a := ⟨_, _⟩) (b := l) (by simp only [hval] at h₁ h₂ ⊢; split_ifs at * <;> omega),
        update_self]

end Tuple

section CompAt

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {p q n : ℕ}

/-- The **partial composition** `f ∘ᵢ g` of multilinear maps, inserting the value of `g` as the
`i`-th argument of `f`:
`(f ∘ᵢ g)(a₀, …, aₙ₋₁) = f(a₀, …, aᵢ₋₁, g(aᵢ, …, aᵢ₊q₋₁), aᵢ₊q, …, aₙ₋₁)`. -/
def compAt (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) : (Fin n → M) →ₘₗ[R] N where
  toFun a := f (compAtTuple g h i a)
  map_update_add' a l x y := by
    rw [compAtTuple_update, compAtTuple_update (x := x), compAtTuple_update (x := y),
      ← f.map_update_add]
    congr 2
    obtain ⟨k, hk⟩ | hk := compAtTuple_update_compAtPos g h i a l
    · simp only [hk, g.map_update_add]
    · simp only [hk]
  map_update_smul' a l c x := by
    rw [compAtTuple_update, compAtTuple_update (x := x), ← f.map_update_smul]
    congr 2
    obtain ⟨k, hk⟩ | hk := compAtTuple_update_compAtPos g h i a l
    · simp only [hk, g.map_update_smul, RingHom.id_apply]
    · simp only [hk]

/-- The partial composition evaluates `f` with the value of `g` inserted as the `i`-th argument. -/
theorem compAt_apply (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (a : Fin n → M) :
    f.compAt i g h a = f fun j ↦
      if hj : (j : ℕ) < i then a ⟨j, by omega⟩
      else if hj' : (j : ℕ) = i then g fun l ↦ a ⟨i + l, by omega⟩
      else a ⟨j + q - 1, by omega⟩ :=
  (rfl)

end CompAt

section Bilinear

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {p q n : ℕ}

/-- The partial composition is linear in its second argument, being the evaluation of `f` along
its `i`-th argument. -/
private theorem compAt_apply_eq_update (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p)
    (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) (a : Fin n → M) :
    f.compAt i g h a = f (update (compAtTuple 0 h i a) i (g fun l ↦ a ⟨i + l, by omega⟩)) := by
  rw [compAt_apply]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [update_of_ne hj]
    simp [compAtTuple, Fin.val_ne_of_ne hj]

variable (R M N) in
/-- The partial composition `f ∘ᵢ g` as a bilinear map in `f` and `g`. -/
def compAtₗ (i : Fin p) (h : p + q = n + 1) :
    ((Fin p → M) →ₘₗ[R] N) →ₗ[R] ((Fin q → M) →ₘₗ[R] M) →ₗ[R] ((Fin n → M) →ₘₗ[R] N) :=
  LinearMap.mk₂ R (fun f g ↦ f.compAt i g h)
    (fun _ _ _ ↦ by ext; simp [compAt_apply])
    (fun _ _ _ ↦ by ext; simp [compAt_apply])
    (fun _ _ _ ↦ by ext; simp [compAt_apply_eq_update])
    (fun _ _ _ ↦ by ext; simp [compAt_apply_eq_update])

@[simp]
theorem compAtₗ_apply (i : Fin p) (h : p + q = n + 1) (f : (Fin p → M) →ₘₗ[R] N)
    (g : (Fin q → M) →ₘₗ[R] M) : compAtₗ R M N i h f g = f.compAt i g h :=
  (rfl)

end Bilinear

section Gerstenhaber

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] {p q n : ℕ}

variable (R M N) in
/-- Gerstenhaber's composition `f ∘ g` as a bilinear map in `f` and `g`. -/
def gerstenhaberCompₗ (h : p + q = n + 1) :
    ((Fin p → M) →ₘₗ[R] N) →ₗ[R] ((Fin q → M) →ₘₗ[R] M) →ₗ[R] ((Fin n → M) →ₘₗ[R] N) :=
  ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • compAtₗ R M N i h

/-- **Gerstenhaber's composition** `f ∘ g = ∑_{i < p} (-1)^{i (q - 1)} f ∘ᵢ g` of a multilinear map
`f` in `p` arguments and a multilinear map `g` in `q` arguments, a multilinear map in
`n = p + q - 1` arguments. -/
def gerstenhaberComp (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    (Fin n → M) →ₘₗ[R] N :=
  gerstenhaberCompₗ R M N h f g

@[simp]
theorem gerstenhaberCompₗ_apply (h : p + q = n + 1) (f : (Fin p → M) →ₘₗ[R] N)
    (g : (Fin q → M) →ₘₗ[R] M) : gerstenhaberCompₗ R M N h f g = f.gerstenhaberComp g h :=
  (rfl)

/-- Gerstenhaber's composition is the signed sum of the partial compositions. -/
theorem gerstenhaberComp_eq_sum (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) :
    f.gerstenhaberComp g h =
      ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • f.compAt i g h := by
  simp [gerstenhaberComp, gerstenhaberCompₗ, LinearMap.sum_apply]

/-- Gerstenhaber's composition is evaluated as the signed sum of the partial compositions. -/
theorem gerstenhaberComp_apply (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (a : Fin n → M) :
    f.gerstenhaberComp g h a =
      ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • f.compAt i g h a := by
  simp [gerstenhaberComp_eq_sum]

/-- There is no argument of a constant to insert into. -/
@[simp]
theorem gerstenhaberComp_of_arity_zero (f : (Fin 0 → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : 0 + q = n + 1) : f.gerstenhaberComp g h = 0 := by
  simp [gerstenhaberComp_eq_sum]

/-- For maps in one argument, Gerstenhaber's composition is the composition. -/
theorem gerstenhaberComp_one_one_apply (f : (Fin 1 → M) →ₘₗ[R] N) (g : (Fin 1 → M) →ₘₗ[R] M)
    (a : Fin 1 → M) : f.gerstenhaberComp g rfl a = f fun _ ↦ g a := by
  simp only [gerstenhaberComp_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, compAt_apply, Fin.val_zero, zero_mul,
    pow_zero, one_smul]
  refine congrArg f (funext fun j ↦ ?_)
  obtain rfl := Subsingleton.elim j 0
  simp only [Fin.val_zero, lt_irrefl, dite_false, dite_true]
  exact congrArg g (funext fun l ↦ congrArg a (Subsingleton.elim _ _))

/-- For maps in two arguments, `(f ∘ g)(a, b, c) = f(g(a, b), c) - f(a, g(b, c))`. -/
theorem gerstenhaberComp_two_two_apply (f : (Fin 2 → M) →ₘₗ[R] N) (g : (Fin 2 → M) →ₘₗ[R] M)
    (a : Fin 3 → M) :
    f.gerstenhaberComp g rfl a = f ![g ![a 0, a 1], a 2] - f ![a 0, g ![a 1, a 2]] := by
  have h₀ : f.compAt 0 g rfl a = f ![g ![a 0, a 1], a 2] := by
    rw [compAt_apply]
    refine congrArg f (funext fun j ↦ ?_)
    fin_cases j
    · exact congrArg g (funext fun l ↦ by fin_cases l <;> rfl)
    · rfl
  have h₁ : f.compAt 1 g rfl a = f ![a 0, g ![a 1, a 2]] := by
    rw [compAt_apply]
    refine congrArg f (funext fun j ↦ ?_)
    fin_cases j
    · rfl
    · exact congrArg g (funext fun l ↦ by fin_cases l <;> rfl)
  rw [gerstenhaberComp_apply, Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg, pow_succ]

variable (f f' : (Fin p → M) →ₘₗ[R] N) (g g' : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1)

/-- Gerstenhaber's composition vanishes when its first argument does. -/
@[simp]
theorem gerstenhaberComp_zero_left : (0 : (Fin p → M) →ₘₗ[R] N).gerstenhaberComp g h = 0 :=
  LinearMap.map_zero₂ (gerstenhaberCompₗ R M N h) g

/-- Gerstenhaber's composition vanishes when its second argument does. -/
@[simp]
theorem gerstenhaberComp_zero_right : f.gerstenhaberComp (0 : (Fin q → M) →ₘₗ[R] M) h = 0 :=
  _root_.map_zero (gerstenhaberCompₗ R M N h f)

/-- Gerstenhaber's composition is additive in its first argument. -/
@[simp]
theorem gerstenhaberComp_add_left :
    (f + f').gerstenhaberComp g h = f.gerstenhaberComp g h + f'.gerstenhaberComp g h :=
  LinearMap.map_add₂ (gerstenhaberCompₗ R M N h) f f' g

/-- Gerstenhaber's composition is additive in its second argument. -/
@[simp]
theorem gerstenhaberComp_add_right :
    f.gerstenhaberComp (g + g') h = f.gerstenhaberComp g h + f.gerstenhaberComp g' h :=
  map_add (gerstenhaberCompₗ R M N h f) g g'

/-- Gerstenhaber's composition is `R`-linear in its first argument. -/
@[simp]
theorem gerstenhaberComp_smul_left (c : R) :
    (c • f).gerstenhaberComp g h = c • f.gerstenhaberComp g h :=
  LinearMap.map_smul₂ (gerstenhaberCompₗ R M N h) c f g

/-- Gerstenhaber's composition is `R`-linear in its second argument. -/
@[simp]
theorem gerstenhaberComp_smul_right (c : R) :
    f.gerstenhaberComp (c • g) h = c • f.gerstenhaberComp g h :=
  map_smul (gerstenhaberCompₗ R M N h f) c g

end Gerstenhaber

end MultilinearMap
