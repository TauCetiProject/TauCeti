/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Alternating.LinearDependent

/-!
# Exchanging two blocks of arguments of an alternating map

An alternating map `f` in `a + b + (c + d)` arguments is evaluated on the concatenation
`(x, y, z, w)` of four families of lengths `a`, `b`, `c` and `d`. Exchanging the two middle
blocks `y` and `z` permutes the arguments by a block swap, which has `b * c` inversions; hence
`f (x, z, y, w) = (-1) ^ (b * c) • f (x, y, z, w)`
(`AlternatingMap.map_append_append_comm`). Iterating this exchange on six concatenated blocks
`(x₁, y₁, x₂, y₂, x₃, y₃)` gives `AlternatingMap.map_append_append_append_comm`. These are the
Koszul sign rules for reordering blocks of vectors in a determinant, as in the multiplicativity of
the torsion of chain complexes.

Exchanging the two blocks of a concatenation `(x, y)` of families of lengths `a` and `b` is a
block swap with `a * b` inversions, so `f (y, x) = (-1) ^ (a * b) • f (x, y)`
(`AlternatingMap.map_append_comm`).
Reversing the order of three blocks `(x, y, z)` of lengths `a`, `b` and `c` exchanges every pair of
blocks once, so `f (z, y, x) = (-1) ^ (a * b + a * c + b * c) • f (x, y, z)`
(`AlternatingMap.map_append_append_rev`).

Similarly, multiplying each vector `y l` of the last block of a concatenation `(x, y)` of families
of lengths `a` and `b` by a scalar `r l` multiplies the value of an alternating map by `∏ l, r l`
(`AlternatingMap.map_append_smul_pi`), and so multiplying the whole block by `r` multiplies it by
`r ^ b` (`AlternatingMap.map_append_smul`); for `r = -1` this is the sign `(-1) ^ b` of the
negated differential of a shifted chain complex (`AlternatingMap.map_append_neg`).

Finally, since an alternating map vanishes when one argument is replaced by a linear combination
of the others (`AlternatingMap.map_update_eq_zero_of_mem_span`), adding to the first block `x` of a
concatenation `(x, y)` a family `w` of linear combinations of the second block `y` does not change
its value: `f (x + w, y) = f (x, y)` (`AlternatingMap.map_append_add_of_mem_span`). This is the
invariance of a determinant with a block triangular matrix under the off-diagonal block.
-/

public section

namespace AlternatingMap

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
  {a b c d : ℕ}

/-- Exchanging the two middle blocks of arguments, of lengths `b` and `c`, of an alternating map
evaluated on a concatenation of four families multiplies its value by `(-1) ^ (b * c)`. -/
theorem map_append_append_comm (f : M [⋀^Fin (a + b + (c + d))]→ₗ[R] N) (x : Fin a → M)
    (y : Fin b → M) (z : Fin c → M) (w : Fin d → M) :
    f (Fin.append (Fin.append x z) (Fin.append y w) ∘ Fin.cast (by omega)) =
      (-1 : ℤˣ) ^ (b * c) • f (Fin.append (Fin.append x y) (Fin.append z w)) := by
  -- The block swap `S` of `Fin (c + b)` moves the first `c` indices behind the last `b`; acting
  -- on the middle `c + b` indices of `Fin (a + ((c + b) + d))`, it carries the arguments
  -- `(x, z, y, w)` to `(x, y, z, w)`.
  set S : Equiv.Perm (Fin (c + b)) := finAddFlip.trans (finCongr (add_comm b c))
  set τ : Equiv.Perm (Fin (a + ((c + b) + d))) := finSumFinEquiv.permCongr
    (Equiv.Perm.sumCongr 1 (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr S 1)))
  set e : Fin (a + ((c + b) + d)) ≃ Fin (a + b + (c + d)) := finCongr (by omega)
  have hsign : Equiv.Perm.sign (e.permCongr τ) = (-1) ^ (b * c) := by
    simp only [τ, S, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one,
      one_mul, mul_one, TauCeti.sign_finAddFlip_trans_finCongr, mul_comm c b]
  -- On each of the four blocks, `e.permCongr τ` sends the position of an argument of
  -- `(x, z, y, w)` to the position of the same argument in `(x, y, z, w)`.
  have hp : a + c + (b + d) = a + b + (c + d) := by omega
  have h₁ (i : Fin a) : e.permCongr τ (finCongr hp (Fin.castAdd (b + d) (Fin.castAdd c i))) =
      Fin.castAdd (c + d) (Fin.castAdd b i) := by
    have : e.symm (finCongr hp (Fin.castAdd (b + d) (Fin.castAdd c i))) =
        Fin.castAdd ((c + b) + d) i := Fin.ext rfl
    simp only [Equiv.permCongr_apply, this]
    ext
    simp [τ, e]
  have h₂ (k : Fin c) : e.permCongr τ (finCongr hp (Fin.castAdd (b + d) (Fin.natAdd a k))) =
      Fin.natAdd (a + b) (Fin.castAdd d k) := by
    have : e.symm (finCongr hp (Fin.castAdd (b + d) (Fin.natAdd a k))) =
        Fin.natAdd a (Fin.castAdd d (Fin.castAdd b k)) := Fin.ext rfl
    simp only [Equiv.permCongr_apply, this]
    ext
    simp [τ, S, e, finAddFlip_apply_castAdd]
    omega
  have h₃ (j : Fin b) : e.permCongr τ (finCongr hp (Fin.natAdd (a + c) (Fin.castAdd d j))) =
      Fin.castAdd (c + d) (Fin.natAdd a j) := by
    have : e.symm (finCongr hp (Fin.natAdd (a + c) (Fin.castAdd d j))) =
        Fin.natAdd a (Fin.castAdd d (Fin.natAdd c j)) := Fin.ext (Nat.add_assoc a c j)
    simp only [Equiv.permCongr_apply, this]
    ext
    simp [τ, S, e, finAddFlip_apply_natAdd]
  have h₄ (l : Fin d) : e.permCongr τ (finCongr hp (Fin.natAdd (a + c) (Fin.natAdd b l))) =
      Fin.natAdd (a + b) (Fin.natAdd c l) := by
    have : e.symm (finCongr hp (Fin.natAdd (a + c) (Fin.natAdd b l))) =
        Fin.natAdd a (Fin.natAdd (c + b) l) := Fin.ext (by simp [e]; omega)
    simp only [Equiv.permCongr_apply, this]
    ext
    simp [τ, e]
    omega
  have hv : Fin.append (Fin.append x y) (Fin.append z w) ∘ e.permCongr τ =
      Fin.append (Fin.append x z) (Fin.append y w) ∘ Fin.cast (by omega) := by
    ext p
    obtain ⟨q, rfl⟩ := (finCongr hp).surjective p
    induction q using Fin.addCases with
    | left q => induction q using Fin.addCases <;> simp only [Function.comp_apply, h₁, h₂] <;> simp
    | right q => induction q using Fin.addCases <;> simp only [Function.comp_apply, h₃, h₄] <;> simp
  rw [← hv, f.map_perm, hsign]

/-- Exchanging the two blocks of arguments, of lengths `a` and `b`, of an alternating map
evaluated on a concatenation of two families multiplies its value by `(-1) ^ (a * b)`. -/
theorem map_append_comm (f : M [⋀^Fin (a + b)]→ₗ[R] N) (x : Fin a → M) (y : Fin b → M) :
    f (Fin.append y x ∘ Fin.cast (add_comm a b)) = (-1 : ℤˣ) ^ (a * b) • f (Fin.append x y) := by
  -- The block swap `σ` of `Fin (a + b)` carries the arguments `(y, x)` to `(x, y)`.
  set σ : Equiv.Perm (Fin (a + b)) := (finCongr (add_comm b a)).permCongr
    (finAddFlip.trans (finCongr (add_comm a b)))
  have hsign : Equiv.Perm.sign σ = (-1) ^ (a * b) := by
    rw [Equiv.Perm.sign_permCongr, TauCeti.sign_finAddFlip_trans_finCongr, mul_comm]
  have hv : Fin.append x y ∘ σ = Fin.append y x ∘ Fin.cast (add_comm a b) := by
    ext k
    obtain ⟨j, rfl⟩ := (finCongr (add_comm b a)).surjective k
    induction j using Fin.addCases <;> simp [σ, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  rw [← hv, f.map_perm, hsign]

/-- Reordering six concatenated blocks `(x₁, y₁, x₂, y₂, x₃, y₃)` of lengths `a₁`, `b₁`, `a₂`,
`b₂`, `a₃` and `b₃` into `(x₁, x₂, x₃, y₁, y₂, y₃)` inside an alternating map multiplies its value
by `(-1) ^ (b₁ * a₂ + (b₁ + b₂) * a₃)`: first `x₂` crosses `y₁`, then `x₃` crosses `(y₁, y₂)`. -/
theorem map_append_append_append_comm {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (f : M [⋀^Fin (a₁ + a₂ + a₃ + (b₁ + b₂ + b₃))]→ₗ[R] N)
    (x₁ : Fin a₁ → M) (x₂ : Fin a₂ → M) (x₃ : Fin a₃ → M)
    (y₁ : Fin b₁ → M) (y₂ : Fin b₂ → M) (y₃ : Fin b₃ → M) :
    f (Fin.append (Fin.append (Fin.append x₁ y₁) (Fin.append x₂ y₂)) (Fin.append x₃ y₃) ∘
        Fin.cast (by omega)) =
      (-1 : ℤˣ) ^ (b₁ * a₂ + (b₁ + b₂) * a₃) •
        f (Fin.append (Fin.append (Fin.append x₁ x₂) x₃) (Fin.append (Fin.append y₁ y₂) y₃)) := by
  have heq : a₁ + a₂ + (b₁ + (b₂ + (a₃ + b₃))) = a₁ + a₂ + a₃ + (b₁ + b₂ + b₃) := by omega
  have hsw₁ := (f.domDomCongr (finCongr heq.symm)).map_append_append_comm
    x₁ x₂ y₁ (Fin.append y₂ (Fin.append x₃ y₃))
  simp only [domDomCongr_apply] at hsw₁
  have h₁ : Fin.append (Fin.append (Fin.append x₁ y₁) (Fin.append x₂ y₂)) (Fin.append x₃ y₃) ∘
      Fin.cast (by omega) =
      (Fin.append (Fin.append x₁ y₁) (Fin.append x₂ (Fin.append y₂ (Fin.append x₃ y₃))) ∘
        Fin.cast (by omega)) ∘ (finCongr heq.symm : _ → _) := by
    rw [Fin.append_assoc, Fin.append_assoc x₂ y₂, Fin.append_cast_right]
    rfl
  have h₂ : Fin.append (Fin.append x₁ x₂) (Fin.append y₁ (Fin.append y₂ (Fin.append x₃ y₃))) ∘
      (finCongr heq.symm : _ → _) =
      Fin.append (Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂)) (Fin.append x₃ y₃) ∘
        Fin.cast (by omega) := by
    rw [Fin.append_assoc (Fin.append x₁ x₂), Fin.append_assoc y₁ y₂, Fin.append_cast_right]
    rfl
  rw [h₁, hsw₁, h₂, f.map_append_append_comm (Fin.append x₁ x₂) x₃ (Fin.append y₁ y₂) y₃,
    smul_smul, ← pow_add, mul_comm a₂, mul_comm a₃]

/-- Reversing the order of three concatenated blocks of arguments `(x, y, z)`, of lengths `a`, `b`
and `c`, of an alternating map multiplies its value by `(-1) ^ (a * b + a * c + b * c)`: each pair
of blocks is exchanged once. -/
theorem map_append_append_rev (f : M [⋀^Fin (a + b + c)]→ₗ[R] N) (x : Fin a → M)
    (y : Fin b → M) (z : Fin c → M) :
    f (Fin.append (Fin.append z y) x ∘ Fin.cast (by omega)) =
      (-1 : ℤˣ) ^ (a * b + a * c + b * c) • f (Fin.append (Fin.append x y) z) := by
  -- Move `z` behind `(x, y)`, then exchange `x` and `y` behind `z`.
  have h₁ := f.map_append_comm (Fin.append x y) z
  have hc : a + b + c = c + a + (b + 0) := by omega
  have h₂ := (f.domDomCongr (finCongr hc)).map_append_append_comm z x y Fin.elim0
  have e₁ : Fin.append (Fin.append z y) (Fin.append x (Fin.elim0 : Fin 0 → M)) ∘
      Fin.cast (by omega) ∘ (finCongr hc : _ → _) =
        Fin.append (Fin.append z y) x ∘ Fin.cast (by omega) := by
    simp only [Fin.append_elim0, Fin.append_cast_right]
    rfl
  have e₂ : Fin.append (Fin.append z x) (Fin.append y (Fin.elim0 : Fin 0 → M)) ∘
      (finCongr hc : _ → _) = Fin.append z (Fin.append x y) ∘ Fin.cast (add_comm (a + b) c) := by
    simp only [Fin.append_elim0, Fin.append_cast_right, Fin.append_assoc]
    rfl
  simp only [domDomCongr_apply, Function.comp_assoc] at h₂
  rw [e₁, e₂, h₁, smul_smul, ← pow_add] at h₂
  rw [h₂]
  congr 2
  ring

/-- Multiplying each argument `y l` of the last block of an alternating map evaluated on a
concatenation of two families by a scalar `r l` multiplies its value by `∏ l, r l`. -/
theorem map_append_smul_pi {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {a b : ℕ} (f : M [⋀^Fin (a + b)]→ₗ[R] N) (x : Fin a → M)
    (r : Fin b → R) (y : Fin b → M) :
    f (Fin.append x fun l ↦ r l • y l) = (∏ l, r l) • f (Fin.append x y) := by
  have hv : (Fin.append x fun l ↦ r l • y l) = fun k ↦ Fin.append (1 : Fin a → R) r k •
      Fin.append x y k := by
    ext k
    induction k using Fin.addCases <;> simp
  rw [hv, map_smul_univ, Fin.prod_univ_add]
  simp

/-- Multiplying the last block of arguments, of length `b`, of an alternating map evaluated on a
concatenation of two families by a scalar `r` multiplies its value by `r ^ b`. -/
theorem map_append_smul {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {a b : ℕ} (f : M [⋀^Fin (a + b)]→ₗ[R] N) (x : Fin a → M)
    (r : R) (y : Fin b → M) : f (Fin.append x (r • y)) = r ^ b • f (Fin.append x y) := by
  simpa [Pi.smul_def] using f.map_append_smul_pi x (fun _ ↦ r) y

/-- Negating the last block of arguments, of length `b`, of an alternating map evaluated on a
concatenation of two families multiplies its value by `(-1) ^ b`. -/
theorem map_append_neg {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {a b : ℕ} (f : M [⋀^Fin (a + b)]→ₗ[R] N) (x : Fin a → M)
    (y : Fin b → M) : f (Fin.append x (-y)) = (-1 : R) ^ b • f (Fin.append x y) := by
  rw [← f.map_append_smul, neg_one_smul]

section Span

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Adding to the first block `x` of arguments of an alternating map, evaluated on a concatenation
`(x, y)` of two families, a family `w` of linear combinations of the second block `y` does not
change its value. -/
theorem map_append_add_of_mem_span {a b : ℕ} (f : M [⋀^Fin (a + b)]→ₗ[R] N) (x w : Fin a → M)
    (y : Fin b → M) (hw : ∀ k, w k ∈ Submodule.span R (Set.range y)) :
    f (Fin.append (x + w) y) = f (Fin.append x y) := by
  classical
  -- Add the members of `w` one at a time, over a growing set `s` of indices.
  suffices h : ∀ s : Finset (Fin a), f (Fin.append (x + s.piecewise w 0) y) = f (Fin.append x y) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    set m := Fin.append (x + s.piecewise w 0) y
    have hne (l : Fin b) : Fin.natAdd a l ≠ Fin.castAdd b i := fun h ↦ by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    have hm : Fin.append (x + (insert i s).piecewise w 0) y =
        Function.update m (Fin.castAdd b i) (m (Fin.castAdd b i) + w i) := by
      ext k
      induction k using Fin.addCases with
      | left k =>
        rcases eq_or_ne k i with rfl | hk
        · simp [m, hi]
        · simp [m, hk, Finset.piecewise_insert]
      | right k => simp [m, Function.update_of_ne (hne k)]
    have hw' : w i ∈ Submodule.span R (m '' {Fin.castAdd b i}ᶜ) :=
      Submodule.span_mono (by
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.natAdd a l, hne l, by simp [m]⟩) (hw i)
    rw [hm, f.map_update_add, Function.update_eq_self, f.map_update_eq_zero_of_mem_span m _ hw',
      add_zero, ih]

end Span

end AlternatingMap
