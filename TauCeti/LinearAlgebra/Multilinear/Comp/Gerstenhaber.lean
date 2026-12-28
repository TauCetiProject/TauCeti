/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Data.Nat.SeqBlock
public import TauCeti.LinearAlgebra.Graded.Insertion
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
coefficients in itself; they do not use the multiplication. Their graded commutator is the
**Gerstenhaber bracket** (`MultilinearMap.gerstenhaberBracket`)

`{f, g} = f ∘ g - (-1)^{(p - 1)(q - 1)} g ∘ f`,

which on maps in one argument is the commutator of linear maps.

The number of arguments of the composition is given by a proof of `p + q = n + 1`. For `p = 0`
there is no argument to insert into, and the composition is `0`; for `p = q = 0` it has no
meaningful number of arguments and is not defined. The sign is written `(-1)^{i (q + 1)}`, which
has the same parity and makes sense for `q = 0`.

## Main definitions

* `MultilinearMap.compAt`: the partial composition `f ∘ᵢ g`.
* `MultilinearMap.gerstenhaberComp`: Gerstenhaber's composition `f ∘ g`.
* `MultilinearMap.gerstenhaberBracket`: the Gerstenhaber bracket `{f, g}`.
* `MultilinearMap.compAtₗ`, `MultilinearMap.gerstenhaberCompₗ`,
  `MultilinearMap.gerstenhaberBracketₗ`: the same as bilinear maps in `f` and `g`, over a
  commutative semiring.

## Main results

* `MultilinearMap.gerstenhaberBracket_swap`: the bracket is graded antisymmetric.
* `MultilinearMap.gerstenhaberBracket_ofSubsingleton`: on linear maps the bracket is the Lie bracket
  of endomorphisms.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

open Function

namespace MultilinearMap

section CompAt

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {p q n : ℕ}

/-- The **partial composition** `f ∘ᵢ g` of multilinear maps, inserting the value of `g` as the
`i`-th argument of `f`:
`(f ∘ᵢ g)(a₀, …, aₙ₋₁) = f(a₀, …, aᵢ₋₁, g(aᵢ, …, aᵢ₊q₋₁), aᵢ₊q, …, aₙ₋₁)`.
It is the one-slot substitution `MultilinearMap.oneSlot`, with the `p` arguments of `f` split
as `i + 1 + (p - 1 - i)` and the `n` arguments of the composite as `i + q + (p - 1 - i)`. -/
def compAt (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) : (Fin n → M) →ₘₗ[R] N :=
  ((f.domDomCongr ((finCongr (by omega : p = i + 1 + (p - 1 - i))).trans
      (Fin.oneSlotEquiv i (p - 1 - i)).symm)).oneSlot g).domDomCongr
    ((Fin.blockEquiv i q (p - 1 - i)).trans (finCongr (by omega)))

/-- The partial composition evaluates `f` with the value of `g` inserted as the `i`-th argument. -/
theorem compAt_apply (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (a : Fin n → M) :
    f.compAt i g h a = f fun j ↦
      if hj : (j : ℕ) < i then a ⟨j, by omega⟩
      else if hj' : (j : ℕ) = i then g fun l ↦ a ⟨i + l, by omega⟩
      else a ⟨j + q - 1, by omega⟩ := by
  rw [compAt, domDomCongr_apply, oneSlot_apply, domDomCongr_apply]
  congr 1
  funext j
  obtain ⟨x, rfl⟩ := ((finCongr (by omega : p = i + 1 + (p - 1 - i))).trans
    (Fin.oneSlotEquiv i (p - 1 - i)).symm).symm.surjective j
  simp only [Equiv.trans_apply, finCongr_apply, Equiv.symm_trans, Equiv.symm_symm, finCongr_symm,
    Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  rcases x with x | (u | x)
  · simp only [Sum.elim_inl, Fin.val_cast, Fin.oneSlotEquiv_inl_val, Fin.is_lt, ↓reduceDIte]
    exact congrArg a (Fin.ext (by simp))
  · cases u
    simp only [Sum.elim_inr, Sum.elim_inl, Fin.val_cast, Fin.oneSlotEquiv_middle_val,
      lt_self_iff_false, ↓reduceDIte]
    exact congrArg g (funext fun l ↦ congrArg a (Fin.ext (by simp)))
  · simp only [Sum.elim_inr, Fin.val_cast, Fin.oneSlotEquiv_suffix_val]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg a (Fin.ext (by simp; omega))

/-- The partial composition on an initial segment of a sequence `s` evaluates `f` on `s` with the
block `(sᵢ, …, sᵢ₊q₋₁)` replaced by the value of `g` on it. -/
theorem compAt_apply_seq (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (s : ℕ → M) :
    f.compAt i g h (fun j ↦ s j) =
      f fun j ↦ TauCeti.replaceBlock s i q (g fun l ↦ s (i + l)) j := by
  rw [compAt_apply]
  refine congrArg f (funext fun j ↦ ?_)
  simp only [TauCeti.replaceBlock_apply, dite_eq_ite]

/-- The partial composition is `f` evaluated at a tuple independent of `g`, updated at `i` by the
value of `g`. So it is linear in `g`. -/
private theorem exists_compAt_apply_eq_update (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p)
    (h : p + q = n + 1) (a : Fin n → M) :
    ∃ b : Fin p → M, ∀ g : (Fin q → M) →ₘₗ[R] M,
      f.compAt i g h a = f (update b i (g fun l ↦ a ⟨i + l, by omega⟩)) := by
  obtain ⟨s, rfl⟩ := Fin.val_injective.surjective_comp_right a
  exact ⟨fun j ↦ TauCeti.replaceBlock s i q 0 j, fun g ↦ (compAt_apply_seq f i g h s).trans
    (congrArg f (TauCeti.replaceBlock_val_eq_update s i.isLt q 0 _))⟩

section

variable (f f' : (Fin p → M) →ₘₗ[R] N) (i : Fin p) (g g' : (Fin q → M) →ₘₗ[R] M)
  (h : p + q = n + 1)

/-- The partial composition vanishes when its first argument does. -/
@[simp]
theorem compAt_zero_left : (0 : (Fin p → M) →ₘₗ[R] N).compAt i g h = 0 := by
  ext a
  simp [compAt_apply]

/-- The partial composition vanishes when its second argument does. -/
@[simp]
theorem compAt_zero_right : f.compAt i (0 : (Fin q → M) →ₘₗ[R] M) h = 0 := by
  ext a
  obtain ⟨b, hb⟩ := exists_compAt_apply_eq_update (q := q) f i h a
  simp [hb]

/-- The partial composition is additive in its first argument. -/
@[simp]
theorem compAt_add_left : (f + f').compAt i g h = f.compAt i g h + f'.compAt i g h := by
  ext a
  simp [compAt_apply]

/-- The partial composition is additive in its second argument. -/
@[simp]
theorem compAt_add_right : f.compAt i (g + g') h = f.compAt i g h + f.compAt i g' h := by
  ext a
  obtain ⟨b, hb⟩ := exists_compAt_apply_eq_update (q := q) f i h a
  simp [hb]

end

end CompAt

section Bilinear

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {p q n : ℕ}

/-- The partial composition is `R`-linear in its first argument. -/
@[simp]
theorem compAt_smul_left (c : R) (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p)
    (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    (c • f).compAt i g h = c • f.compAt i g h := by
  ext a
  simp [compAt_apply]

/-- The partial composition is `R`-linear in its second argument. -/
@[simp]
theorem compAt_smul_right (c : R) (f : (Fin p → M) →ₘₗ[R] N) (i : Fin p)
    (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    f.compAt i (c • g) h = c • f.compAt i g h := by
  ext a
  obtain ⟨b, hb⟩ := exists_compAt_apply_eq_update (q := q) f i h a
  simp [hb]

variable (R M N) in
/-- The partial composition `f ∘ᵢ g` as a bilinear map in `f` and `g`. -/
def compAtₗ (i : Fin p) (h : p + q = n + 1) :
    ((Fin p → M) →ₘₗ[R] N) →ₗ[R] ((Fin q → M) →ₘₗ[R] M) →ₗ[R] ((Fin n → M) →ₘₗ[R] N) :=
  LinearMap.mk₂ R (fun f g ↦ f.compAt i g h)
    (fun f f' g ↦ compAt_add_left f f' i g h) (fun c f g ↦ compAt_smul_left c f i g h)
    (fun f g g' ↦ compAt_add_right f i g g' h) (fun c f g ↦ compAt_smul_right c f i g h)

@[simp]
theorem compAtₗ_apply (i : Fin p) (h : p + q = n + 1) (f : (Fin p → M) →ₘₗ[R] N)
    (g : (Fin q → M) →ₘₗ[R] M) : compAtₗ R M N i h f g = f.compAt i g h :=
  (rfl)

end Bilinear

section Gerstenhaber

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] {p q n : ℕ}

/-- **Gerstenhaber's composition** `f ∘ g = ∑_{i < p} (-1)^{i (q - 1)} f ∘ᵢ g` of a multilinear map
`f` in `p` arguments and a multilinear map `g` in `q` arguments, a multilinear map in
`n = p + q - 1` arguments. -/
def gerstenhaberComp (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    (Fin n → M) →ₘₗ[R] N :=
  ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • f.compAt i g h

/-- Gerstenhaber's composition is the signed sum of the partial compositions. -/
theorem gerstenhaberComp_eq_sum (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) :
    f.gerstenhaberComp g h =
      ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • f.compAt i g h :=
  (rfl)

/-- Gerstenhaber's composition is evaluated as the signed sum of the partial compositions. -/
theorem gerstenhaberComp_apply (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (a : Fin n → M) :
    f.gerstenhaberComp g h a =
      ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) * (q + 1)) • f.compAt i g h a := by
  simp [gerstenhaberComp_eq_sum]

/-- Gerstenhaber's composition on an initial segment of a sequence `s`: the signed sum over `i < p`
of `f` evaluated on `s` with the block `(sᵢ, …, sᵢ₊q₋₁)` replaced by the value of `g` on it. -/
theorem gerstenhaberComp_apply_seq (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) (s : ℕ → M) :
    f.gerstenhaberComp g h (fun j ↦ s j) =
      ∑ i ∈ Finset.range p, (-1 : ℤ) ^ (i * (q + 1)) •
        f (fun j ↦ TauCeti.replaceBlock s i q (g fun l ↦ s (i + l)) j) := by
  rw [gerstenhaberComp_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ (i * (q + 1)) •
    f (fun j ↦ TauCeti.replaceBlock s i q (g fun l ↦ s (i + l)) j))]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) (compAt_apply_seq f i g h s)

/-- There is no argument of a constant to insert into. -/
@[simp]
theorem gerstenhaberComp_of_arity_zero (f : (Fin 0 → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : 0 + q = n + 1) : f.gerstenhaberComp g h = 0 := by
  simp [gerstenhaberComp_eq_sum]

/-- For `f` in one argument, Gerstenhaber's composition with `g` is the composition. -/
@[simp]
theorem gerstenhaberComp_one_apply (f : (Fin 1 → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (a : Fin q → M) : f.gerstenhaberComp g (Nat.add_comm 1 q) a = f fun _ ↦ g a := by
  simp only [gerstenhaberComp_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, compAt_apply, Fin.val_zero, zero_mul,
    pow_zero, one_smul]
  refine congrArg f (funext fun j ↦ ?_)
  obtain rfl := Subsingleton.elim j 0
  simp only [Fin.val_zero, lt_irrefl, dite_false, dite_true]
  exact congrArg g (funext fun l ↦ congrArg a (Fin.ext (Nat.zero_add l)))

/-- For maps in two arguments, `(f ∘ g)(a, b, c) = f(g(a, b), c) - f(a, g(b, c))`. -/
@[simp]
theorem gerstenhaberComp_two_two_apply (f : (Fin 2 → M) →ₘₗ[R] N) (g : (Fin 2 → M) →ₘₗ[R] M)
    (a : Fin 3 → M) :
    f.gerstenhaberComp g rfl a = f ![g ![a 0, a 1], a 2] - f ![a 0, g ![a 1, a 2]] := by
  have h₀ : f.compAt 0 g rfl a = f ![g ![a 0, a 1], a 2] := by
    rw [compAt_apply]
    refine congrArg f (funext fun j ↦ ?_)
    fin_cases j
    · simp only [Fin.zero_eta, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
        Matrix.cons_val_zero]
      exact congrArg g (funext fun l ↦ by fin_cases l <;> simp)
    · simp
  have h₁ : f.compAt 1 g rfl a = f ![a 0, g ![a 1, a 2]] := by
    rw [compAt_apply]
    refine congrArg f (funext fun j ↦ ?_)
    fin_cases j
    · simp
    · simp only [Fin.mk_one, Fin.val_one, lt_self_iff_false, ↓reduceDIte, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact congrArg g (funext fun l ↦ by fin_cases l <;> simp)
  rw [gerstenhaberComp_apply, Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg, pow_succ]

section

variable (f f' : (Fin p → M) →ₘₗ[R] N) (g g' : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1)

/-- Gerstenhaber's composition vanishes when its first argument does. -/
@[simp]
theorem gerstenhaberComp_zero_left : (0 : (Fin p → M) →ₘₗ[R] N).gerstenhaberComp g h = 0 := by
  simp [gerstenhaberComp_eq_sum]

/-- Gerstenhaber's composition vanishes when its second argument does. -/
@[simp]
theorem gerstenhaberComp_zero_right : f.gerstenhaberComp (0 : (Fin q → M) →ₘₗ[R] M) h = 0 := by
  simp [gerstenhaberComp_eq_sum]

/-- Gerstenhaber's composition is additive in its first argument. -/
@[simp]
theorem gerstenhaberComp_add_left :
    (f + f').gerstenhaberComp g h = f.gerstenhaberComp g h + f'.gerstenhaberComp g h := by
  simp [gerstenhaberComp_eq_sum, Finset.sum_add_distrib]

/-- Gerstenhaber's composition is additive in its second argument. -/
@[simp]
theorem gerstenhaberComp_add_right :
    f.gerstenhaberComp (g + g') h = f.gerstenhaberComp g h + f.gerstenhaberComp g' h := by
  simp [gerstenhaberComp_eq_sum, Finset.sum_add_distrib]

end

end Gerstenhaber

section GerstenhaberBilinear

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] {p q n : ℕ}

/-- Gerstenhaber's composition is `R`-linear in its first argument. -/
@[simp]
theorem gerstenhaberComp_smul_left (c : R) (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) : (c • f).gerstenhaberComp g h = c • f.gerstenhaberComp g h := by
  simp [gerstenhaberComp_eq_sum, Finset.smul_sum, smul_comm c]

/-- Gerstenhaber's composition is `R`-linear in its second argument. -/
@[simp]
theorem gerstenhaberComp_smul_right (c : R) (f : (Fin p → M) →ₘₗ[R] N) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) : f.gerstenhaberComp (c • g) h = c • f.gerstenhaberComp g h := by
  simp [gerstenhaberComp_eq_sum, Finset.smul_sum, smul_comm c]

variable (R M N) in
/-- Gerstenhaber's composition `f ∘ g` as a bilinear map in `f` and `g`. -/
def gerstenhaberCompₗ (h : p + q = n + 1) :
    ((Fin p → M) →ₘₗ[R] N) →ₗ[R] ((Fin q → M) →ₘₗ[R] M) →ₗ[R] ((Fin n → M) →ₘₗ[R] N) :=
  LinearMap.mk₂ R (fun f g ↦ f.gerstenhaberComp g h)
    (fun f f' g ↦ gerstenhaberComp_add_left f f' g h)
    (fun c f g ↦ gerstenhaberComp_smul_left c f g h)
    (fun f g g' ↦ gerstenhaberComp_add_right f g g' h)
    (fun c f g ↦ gerstenhaberComp_smul_right c f g h)

@[simp]
theorem gerstenhaberCompₗ_apply (h : p + q = n + 1) (f : (Fin p → M) →ₘₗ[R] N)
    (g : (Fin q → M) →ₘₗ[R] M) : gerstenhaberCompₗ R M N h f g = f.gerstenhaberComp g h :=
  (rfl)

end GerstenhaberBilinear

section GerstenhaberBracket

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {p q n : ℕ}

/-- The **Gerstenhaber bracket** `{f, g} = f ∘ g - (-1)^{(p - 1)(q - 1)} g ∘ f` of multilinear maps
`f` in `p` arguments and `g` in `q` arguments from `M` to itself, a multilinear map in
`n = p + q - 1` arguments. Here `∘` is `MultilinearMap.gerstenhaberComp`. The sign is written
`(-1)^{(p + 1)(q + 1)}`, which has the same parity and makes sense for `p = 0` and `q = 0`. -/
def gerstenhaberBracket (f : (Fin p → M) →ₘₗ[R] M) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) : (Fin n → M) →ₘₗ[R] M :=
  f.gerstenhaberComp g h -
    (-1 : ℤ) ^ ((p + 1) * (q + 1)) • g.gerstenhaberComp f ((Nat.add_comm q p).trans h)

/-- The Gerstenhaber bracket is the graded commutator of Gerstenhaber's composition. -/
theorem gerstenhaberBracket_def (f : (Fin p → M) →ₘₗ[R] M) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) :
    f.gerstenhaberBracket g h = f.gerstenhaberComp g h -
      (-1 : ℤ) ^ ((p + 1) * (q + 1)) • g.gerstenhaberComp f ((Nat.add_comm q p).trans h) :=
  (rfl)

/-- **Graded antisymmetry** of the Gerstenhaber bracket:
`{g, f} = -(-1)^{(p - 1)(q - 1)} {f, g}`. -/
theorem gerstenhaberBracket_swap (f : (Fin p → M) →ₘₗ[R] M) (g : (Fin q → M) →ₘₗ[R] M)
    (h : p + q = n + 1) :
    g.gerstenhaberBracket f ((Nat.add_comm q p).trans h) =
      -((-1 : ℤ) ^ ((p + 1) * (q + 1)) • f.gerstenhaberBracket g h) := by
  rw [gerstenhaberBracket_def, gerstenhaberBracket_def, Nat.mul_comm (q + 1) (p + 1), smul_sub,
    smul_smul, pow_mul_pow_eq_one _ (by norm_num), one_smul, neg_sub]

/-- On maps in one argument the Gerstenhaber bracket is the commutator. -/
@[simp]
theorem gerstenhaberBracket_one_one_apply (f g : (Fin 1 → M) →ₘₗ[R] M) (a : Fin 1 → M) :
    f.gerstenhaberBracket g rfl a = f (fun _ ↦ g a) - g (fun _ ↦ f a) := by
  simp [gerstenhaberBracket_def]

/-- On linear maps, regarded as multilinear maps in one argument, the Gerstenhaber bracket is the
Lie bracket of endomorphisms. -/
theorem gerstenhaberBracket_ofSubsingleton (φ ψ : Module.End R M) :
    (ofSubsingleton (RingHom.id R) M M (0 : Fin 1) φ).gerstenhaberBracket
        (ofSubsingleton (RingHom.id R) M M (0 : Fin 1) ψ) rfl =
      ofSubsingleton (RingHom.id R) M M (0 : Fin 1) ⁅φ, ψ⁆ := by
  ext a
  simp [LieRing.of_associative_ring_bracket]

variable (f f' : (Fin p → M) →ₘₗ[R] M) (g g' : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1)

/-- The Gerstenhaber bracket vanishes when its first argument does. -/
@[simp]
theorem gerstenhaberBracket_zero_left :
    (0 : (Fin p → M) →ₘₗ[R] M).gerstenhaberBracket g h = 0 := by
  simp [gerstenhaberBracket_def]

/-- The Gerstenhaber bracket vanishes when its second argument does. -/
@[simp]
theorem gerstenhaberBracket_zero_right :
    f.gerstenhaberBracket (0 : (Fin q → M) →ₘₗ[R] M) h = 0 := by
  simp [gerstenhaberBracket_def]

/-- The Gerstenhaber bracket is additive in its first argument. -/
@[simp]
theorem gerstenhaberBracket_add_left :
    (f + f').gerstenhaberBracket g h = f.gerstenhaberBracket g h + f'.gerstenhaberBracket g h := by
  simp only [gerstenhaberBracket_def, gerstenhaberComp_add_left, gerstenhaberComp_add_right,
    smul_add]
  abel

/-- The Gerstenhaber bracket is additive in its second argument. -/
@[simp]
theorem gerstenhaberBracket_add_right :
    f.gerstenhaberBracket (g + g') h = f.gerstenhaberBracket g h + f.gerstenhaberBracket g' h := by
  simp only [gerstenhaberBracket_def, gerstenhaberComp_add_left, gerstenhaberComp_add_right,
    smul_add]
  abel

end GerstenhaberBracket

section GerstenhaberBracketBilinear

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] {p q n : ℕ}

/-- The Gerstenhaber bracket is `R`-linear in its first argument. -/
@[simp]
theorem gerstenhaberBracket_smul_left (c : R) (f : (Fin p → M) →ₘₗ[R] M)
    (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    (c • f).gerstenhaberBracket g h = c • f.gerstenhaberBracket g h := by
  simp [gerstenhaberBracket_def, smul_sub, smul_comm c]

/-- The Gerstenhaber bracket is `R`-linear in its second argument. -/
@[simp]
theorem gerstenhaberBracket_smul_right (c : R) (f : (Fin p → M) →ₘₗ[R] M)
    (g : (Fin q → M) →ₘₗ[R] M) (h : p + q = n + 1) :
    f.gerstenhaberBracket (c • g) h = c • f.gerstenhaberBracket g h := by
  simp [gerstenhaberBracket_def, smul_sub, smul_comm c]

variable (R M) in
/-- The Gerstenhaber bracket `{f, g}` as a bilinear map in `f` and `g`. -/
def gerstenhaberBracketₗ (h : p + q = n + 1) :
    ((Fin p → M) →ₘₗ[R] M) →ₗ[R] ((Fin q → M) →ₘₗ[R] M) →ₗ[R] ((Fin n → M) →ₘₗ[R] M) :=
  LinearMap.mk₂ R (fun f g ↦ f.gerstenhaberBracket g h)
    (fun f f' g ↦ gerstenhaberBracket_add_left f f' g h)
    (fun c f g ↦ gerstenhaberBracket_smul_left c f g h)
    (fun f g g' ↦ gerstenhaberBracket_add_right f g g' h)
    (fun c f g ↦ gerstenhaberBracket_smul_right c f g h)

@[simp]
theorem gerstenhaberBracketₗ_apply (h : p + q = n + 1) (f : (Fin p → M) →ₘₗ[R] M)
    (g : (Fin q → M) →ₘₗ[R] M) : gerstenhaberBracketₗ R M h f g = f.gerstenhaberBracket g h :=
  (rfl)

end GerstenhaberBracketBilinear

end MultilinearMap
