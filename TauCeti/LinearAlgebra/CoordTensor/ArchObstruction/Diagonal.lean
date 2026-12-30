/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ArchObstruction.OfMatrix
import TauCeti.Analysis.Fourier.BooleanCube.Walsh

/-!
# The archimedean obstruction and the height inequality at a diagonal tensor

Let `H` be a local price for the trivial absolute value of a number field `K` at a width function
`W` (`TauCeti.IsLocalPrice`), and let `D_S(c)` be the diagonal tensor with diagonal
`c = (c₁, …, c_q)` on a finite set `S` of sites (`TauCeti.CoordTensor.diagonal`), with entries in
the ring of integers, not all zero. Suppose that two sites `a` and `b` of `S` carry the whole width
of `S`, that is `W S = W {a, b}`. Then:

* `H` has the archimedean obstruction at `D_S(c)` at all rates `α, γ > 0`
  (`TauCeti.IsLocalPrice.hasArchObstruction_diagonal`); in fact no large power of `D_S(c)` has a
  decomposition `E + Z` with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and
  `H(Z) ≤ k (H(D_S(c)) - γ)`
  (`TauCeti.IsLocalPrice.eventually_not_exists_coeff_npowRec_diagonal_eq_add`);
* if `a ≠ b`, `H` satisfies the height inequality at `D_S(c)` with the bound `(1/2) log₂ r`, where
  `r` is the number of nonzero `c_j` (`TauCeti.IsLocalPrice.heightInequality_diagonal`).

For `a = b` the width `W S = W {a}` is `0`, so `H(D_S(c)) = 0`, and the obstruction is that at a
tensor of price `0`
(`TauCeti.IsFlexiblePrice.not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero`). For
`a ≠ b`, both reduce to the matrix case
(`TauCeti.IsLocalPrice.eventually_not_exists_coeff_npowRec_ofMatrix_eq_add`,
`TauCeti.IsLocalPrice.heightInequality_ofMatrix`) at the diagonal matrix `diag(c)` at `a` and `b`,
by contracting the legs at the other sites of `S`. Both sides have the same value of `H`, because
`H(D_S(c)) = W S · log₂ r` and `H(diag(c)) = W {a, b} · log₂ r`
(`TauCeti.IsLocalPrice.apply_diagonal_of_trivial`), and the two widths agree.

* *Height inequality.* The legs at the other sites are contracted with all-ones covectors, which
  turns `D_S(c)` into `diag(c)`, padded to `S`
  (`TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec`). The contraction does not raise
  the archimedean size, since the nonzero coordinates of the contracted tensor are coordinates of
  `D_S(c)` (`TauCeti.CoordTensor.exists_injective_coeff_pad_diagonal_eq_comp`,
  `TauCeti.arch_comp_le`), and its matrices have entries `0` and `1`, so the height inequality
  passes along it
  (`TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec`), as does
  padding (`TauCeti.HeightInequality.pad`).
* *Archimedean obstruction.* Here the all-ones covectors would multiply the error `E` at an
  infinite place by a factor that grows with the power. Instead, the powers of `D_S(c)` are again
  diagonal tensors (`TauCeti.CoordTensor.exists_npowRec_diagonal_eq`), and for each power the legs
  at the sites outside `{a, b}` are contracted with covectors of signs `±1`, chosen independently
  for each site and index; the signs of each diagonal entry are then undone at `b`. Distinct index
  tuples at the contracted sites give orthogonal products of signs
  (`TauCeti.sum_prod_units_mul_prod_units`), so the sum over the infinite places of the squared
  Euclidean norms of the contracted error, averaged over all choices of signs, is that of `E`
  (`NumberField.InfinitePlace.sum_archNorm_map_intCast_mulVec_sq`), and some choice does not
  raise it (`TauCeti.CoordTensor.exists_kroneckerPi_mulVec_diagonal_eq_and_sum_archNorm_sq_le`).
  So the contracted error is at most `√m · 2^(-α k)` at every infinite place, with `m` the number
  of infinite places, which is below `2^(-(α/2) k)` for large `k`, and the obstruction at the
  matrix at the rate `α / 2` applies.

## Main results

* `TauCeti.CoordTensor.exists_kroneckerPi_mulVec_diagonal_eq_and_sum_archNorm_sq_le`: for
  `S ⊆ S'` with `S` nonempty, a restriction of the diagonal tensor on `S'` to the padded diagonal
  tensor on `S` that does not raise the sum of the squared Euclidean norms of a given family at a
  finite set of infinite places.
* `TauCeti.IsLocalPrice.eventually_not_exists_coeff_npowRec_diagonal_eq_add`,
  `TauCeti.IsLocalPrice.hasArchObstruction_diagonal`: the archimedean obstruction at a nonzero
  integral diagonal tensor whose width is carried by two of its sites, which may coincide.
* `TauCeti.IsLocalPrice.heightInequality_diagonal`: the height inequality at such a tensor, with
  the bound `(1/2) log₂ r`, for two distinct sites.
-/

public section

open NumberField Real Filter
open scoped Matrix

namespace TauCeti

variable {K X : Type*} [Field K] [DecidableEq X]

namespace CoordTensor

section SignContraction

variable {S S' : Finset X} {n : ℕ}

/-- The product of the signs `ε (s, x s)` over the sites `s ∉ S`. -/
private def signProd (S : Finset X) (ε : S' × Fin n → ℤˣ) (x : S' → Fin n) : ℤˣ :=
  ∏ s : S', if (s : X) ∈ S then 1 else ε (s, x s)

/-- The sign at a site `s` and an index `j`: `ε (s, j)` at the sites outside `S`, and at `b` also
the product of the signs `ε (t, j)` over the sites `t ∉ S`. -/
private def signFactor (S : Finset X) (b : S') (ε : S' × Fin n → ℤˣ) (s : S') (j : Fin n) : ℤˣ :=
  (if s = b then signProd S ε (fun _ => j) else 1) * if (s : X) ∈ S then 1 else ε (s, j)

private theorem prod_signFactor (b : S') (ε : S' × Fin n → ℤˣ) (x : S' → Fin n) :
    ∏ s, signFactor S b ε s (x s) = signProd S ε (fun _ => x b) * signProd S ε x := by
  simp only [signFactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    signProd]

/-- At a constant index tuple the signs cancel. -/
private theorem prod_signFactor_const (b : S') (ε : S' × Fin n → ℤˣ) (j : Fin n) :
    ∏ s, signFactor S b ε s j = 1 :=
  (prod_signFactor b ε fun _ => j).trans (Int.units_mul_self _)

/-- **Orthogonality of the sign products.** -/
private theorem sum_signProd_mul_signProd (x y : S' → Fin n) :
    ∑ ε : S' × Fin n → ℤˣ, ((signProd S ε x : ℤˣ) : ℤ) * (signProd S ε y : ℤ) =
      if ∀ s : S', (s : X) ∉ S → x s = y s then 2 ^ Fintype.card (S' × Fin n) else 0 := by
  -- The sign products are the products of `ε` over the graphs of `x` and `y` off `S`.
  let F (z : S' → Fin n) : Finset (S' × Fin n) :=
    (Finset.univ.filter fun s : S' => (s : X) ∉ S).map
      ⟨fun s => (s, z s), Function.LeftInverse.injective (g := Prod.fst) fun _ => rfl⟩
  have hF (ε : S' × Fin n → ℤˣ) (z : S' → Fin n) :
      (((signProd S ε z : ℤˣ) : ℤ) : ℝ) = ∏ i ∈ F z, (((ε i : ℤˣ) : ℤ) : ℝ) := by
    simp only [F, signProd, Finset.prod_map, Finset.prod_filter, Units.coe_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hFF : F x = F y ↔ ∀ s : S', (s : X) ∉ S → x s = y s := by
    refine ⟨fun hxy s hs => ?_, fun hxy => ?_⟩
    · have hmem : (s, x s) ∈ F y := hxy ▸ Finset.mem_map_of_mem _ (by simpa using hs)
      obtain ⟨t, -, hts⟩ := Finset.mem_map.1 hmem
      obtain ⟨rfl, h⟩ := Prod.mk.inj hts
      exact h.symm
    · simp only [F, Finset.map_eq_image]
      exact Finset.image_congr fun s hs => by simp [hxy s (by simpa using hs)]
  have := sum_prod_units_mul_prod_units (F x) (F y)
  simp only [← hF, hFF] at this
  exact_mod_cast this

/-- The matrix at the site `s` of the sign contraction: the matrix of
`TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec`, its column `j` multiplied by the
sign `signFactor S b ε s j`. -/
private def signMatrix (h : S ⊆ S') (c : Fin n → K) (b : S') (ε : S' × Fin n → ℤˣ) (s : S') :
    Matrix (Fin ((pad h (diagonal (fun _ => n) c)).dim s))
      (Fin ((diagonal (fun _ : S' => n) c).dim s)) ℤ :=
  Matrix.of fun i j => if (s : X) ∈ S → (i : ℕ) = (j : ℕ) then
    (signFactor S b ε s (Fin.cast (congrFun (dim_diagonal c) s) j) : ℤ) else 0

/-- The sign contraction maps the diagonal tensor on `S'` to the diagonal tensor on `S`, padded. -/
private theorem kroneckerPi_signMatrix_mulVec_coeff_diagonal (h : S ⊆ S') (c : Fin n → K)
    (b : S') (ε : S' × Fin n → ℤˣ) :
    Matrix.kroneckerPi (fun s => (signMatrix h c b ε s).map (Int.castRingHom K)) *ᵥ
      (diagonal (fun _ => n) c).coeff = (pad h (diagonal (fun _ => n) c)).coeff := by
  rw [coeff_pad_diagonal_eq_kroneckerPi_mulVec h c, kroneckerPi_mulVec_coeff_diagonal,
    kroneckerPi_mulVec_coeff_diagonal]
  funext y
  refine Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ?_
  have hsign : ∏ s : S', (((signFactor S b ε s j : ℤˣ) : ℤ) : K) = 1 := by
    rw [← Int.cast_prod, ← Units.coe_prod, prod_signFactor_const, Units.val_one, Int.cast_one]
  simp only [signMatrix, Matrix.map_apply, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self,
    Fin.val_cast]
  have key : (∏ s : S', if (s : X) ∈ S → (y s : ℕ) = (j : ℕ) then (1 : K) else 0) =
      (∏ s : S', if (s : X) ∈ S → (y s : ℕ) = (j : ℕ) then (1 : K) else 0) *
        ∏ s : S', (((signFactor S b ε s j : ℤˣ) : ℤ) : K) := by
    rw [hsign, mul_one]
  rw [key, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The Gram matrix of the matrix at one site. -/
private theorem transpose_signMatrix_mul_apply (h : S ⊆ S') (c : Fin n → K) (b : S')
    (ε : S' × Fin n → ℤˣ) (s : S') (j j' : Fin ((diagonal (fun _ : S' => n) c).dim s)) :
    ((signMatrix h c b ε s)ᵀ * signMatrix h c b ε s) j j' =
      if (s : X) ∈ S → (j : ℕ) = j' then
        (signFactor S b ε s (Fin.cast (congrFun (dim_diagonal c) s) j) : ℤ) *
          signFactor S b ε s (Fin.cast (congrFun (dim_diagonal c) s) j')
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if (s : X) ∈ S → i = (j : ℕ) then
    (signFactor S b ε s (Fin.cast (congrFun (dim_diagonal c) s) j) : ℤ) else 0) *
      if (s : X) ∈ S → i = (j' : ℕ) then
        (signFactor S b ε s (Fin.cast (congrFun (dim_diagonal c) s) j') : ℤ) else 0)]
  by_cases hs : (s : X) ∈ S
  · have hj' : (j' : ℕ) < (pad h (diagonal (fun _ => n) c)).dim s := by
      simpa [dim_pad_of_mem h _ hs] using j'.isLt
    simp only [hs, true_implies, ite_mul, zero_mul, mul_ite, mul_zero]
    simp [Finset.sum_ite_eq', Finset.mem_range.2 hj', eq_comm]
  · simp [hs]

/-- **Averaging over the signs.** Summed over all sign choices, the Gram matrices of the sign
contraction add up to `2 ^ |S' × Fin n|` times the identity. -/
private theorem sum_transpose_kroneckerPi_signMatrix_mul (h : S ⊆ S') (c : Fin n → K) {b : S'}
    (hb : (b : X) ∈ S) :
    ∑ ε : S' × Fin n → ℤˣ, (Matrix.kroneckerPi (signMatrix h c b ε))ᵀ *
      Matrix.kroneckerPi (signMatrix h c b ε) =
        ((2 ^ Fintype.card (S' × Fin n) : ℕ) : Matrix _ _ ℤ) := by
  ext x x'
  simp only [Matrix.transpose_kroneckerPi, ← Matrix.kroneckerPi_mul, Matrix.sum_apply,
    Matrix.kroneckerPi_apply, transpose_signMatrix_mul_apply, Finset.prod_ite_zero,
    Finset.mem_univ, true_implies, Matrix.natCast_apply]
  -- The indices read in `Fin n`.
  set xh : S' → Fin n := fun s => Fin.cast (congrFun (dim_diagonal c) s) (x s)
  set xh' : S' → Fin n := fun s => Fin.cast (congrFun (dim_diagonal c) s) (x' s)
  have hxx' : x = x' ↔ xh = xh' := ⟨fun h' => by simp only [xh, xh', h'], fun h' =>
    funext fun s => Fin.ext (by simpa [xh, xh'] using congrArg Fin.val (congrFun h' s))⟩
  by_cases hS : ∀ s : S', (s : X) ∈ S → (x s : ℕ) = x' s
  · -- Off the sites of `S`, the signs average to the indicator of `x = x'`.
    have hb' : xh b = xh' b := Fin.ext (by simpa [xh, xh'] using hS b hb)
    have hprod (ε : S' × Fin n → ℤˣ) :
        ∏ s, ((signFactor S b ε s (xh s) : ℤˣ) : ℤ) * (signFactor S b ε s (xh' s) : ℤ) =
          (signProd S ε xh : ℤ) * signProd S ε xh' := by
      rw [Finset.prod_mul_distrib, ← Units.coe_prod, ← Units.coe_prod, prod_signFactor,
        prod_signFactor, ← hb', ← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm,
        Int.units_mul_self, one_mul]
    rw [Finset.sum_congr rfl fun ε _ => (ite_eq_left_of_eq_true _ _ (eq_true hS)).trans (hprod ε),
      sum_signProd_mul_signProd]
    push_cast
    refine if_congr ⟨fun h' => hxx'.2 (funext fun s => ?_), fun h' s _ => congrFun (hxx'.1 h') s⟩
      rfl rfl
    by_cases hs : (s : X) ∈ S
    · exact Fin.ext (by simpa [xh, xh'] using hS s hs)
    · exact h' s hs
  · have hne : x ≠ x' := fun hxx => hS fun s _ => by rw [hxx]
    rw [Finset.sum_congr rfl fun ε _ => ite_eq_right_of_eq_false _ _ (eq_false hS),
      Finset.sum_const_zero, ite_eq_right_of_eq_false _ _ (eq_false hne), Nat.cast_zero]

/-- **Contracting a diagonal tensor with random signs.** For `S ⊆ S'` with `S` nonempty, the
diagonal tensor with diagonal `c` on `S'` restricts to the diagonal tensor with diagonal `c` on
`S`, padded to `S'`, by matrices that contract the legs at the sites outside `S` with covectors of
signs `±1` and multiply the indices at one site of `S` by signs. These signs can be chosen so that
the restriction does not increase the sum of the squared Euclidean norms of a given family `E` at
the infinite places in a finite set `P`: averaged over all sign choices, that sum is unchanged. -/
theorem exists_kroneckerPi_mulVec_diagonal_eq_and_sum_archNorm_sq_le (h : S ⊆ S')
    (hS : S.Nonempty) (c : Fin n → K) (P : Finset (InfinitePlace K))
    (E : (∀ s, Fin ((diagonal (fun _ : S' => n) c).dim s)) → K) :
    ∃ A : ∀ s, Matrix (Fin ((pad h (diagonal (fun _ => n) c)).dim s))
        (Fin ((diagonal (fun _ : S' => n) c).dim s)) K,
      Matrix.kroneckerPi A *ᵥ (diagonal (fun _ => n) c).coeff =
          (pad h (diagonal (fun _ => n) c)).coeff ∧
        ∑ w ∈ P, w.archNorm (Matrix.kroneckerPi A *ᵥ E) ^ 2 ≤ ∑ w ∈ P, w.archNorm E ^ 2 := by
  obtain ⟨b, hb⟩ := hS
  set A := fun (ε : S' × Fin n → ℤˣ) (s : S') =>
    (signMatrix h c ⟨b, h hb⟩ ε s).map (Int.castRingHom K)
  -- Averaged over the signs, the sum of squared norms is unchanged.
  have havg (w : InfinitePlace K) : ∑ ε, w.archNorm (Matrix.kroneckerPi (A ε) *ᵥ E) ^ 2 =
      (2 ^ Fintype.card (S' × Fin n) : ℕ) * w.archNorm E ^ 2 := by
    simp only [A, ← Matrix.map_kroneckerPi]
    exact InfinitePlace.sum_archNorm_map_intCast_mulVec_sq w _
      (sum_transpose_kroneckerPi_signMatrix_mul h c (b := ⟨b, h hb⟩) hb) E
  obtain ⟨ε, -, hε⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun ε => ∑ w ∈ P, w.archNorm (Matrix.kroneckerPi (A ε) *ᵥ E) ^ 2)
    (g := fun _ => ∑ w ∈ P, w.archNorm E ^ 2) (by
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_units_int, nsmul_eq_mul, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun w _ => havg w).le)
  exact ⟨A ε, kroneckerPi_signMatrix_mulVec_coeff_diagonal h c _ ε, hε⟩

end SignContraction

end CoordTensor

open CoordTensor

/-- If the sum over the `m` infinite places of the squared Euclidean norms of `f` is at most that
of `g`, and `g` is at most `2^(-t)` at every infinite place, with `m ≤ 2^t`, then `f` is at most
`2^(-t/2)` at every infinite place. -/
private theorem archNorm_le_of_sum_archNorm_sq_le [NumberField K] {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {f : κ → K} {g : κ' → K} {t : ℝ}
    (hfg : ∑ w : InfinitePlace K, w.archNorm f ^ 2 ≤ ∑ w : InfinitePlace K, w.archNorm g ^ 2)
    (hg : ∀ w : InfinitePlace K, w.archNorm g ≤ (2 : ℝ) ^ (-t))
    (hcard : (Fintype.card (InfinitePlace K) : ℝ) ≤ 2 ^ t) (w : InfinitePlace K) :
    w.archNorm f ≤ (2 : ℝ) ^ (-(t / 2)) := by
  refine (pow_le_pow_iff_left₀ (InfinitePlace.archNorm_nonneg _ _) (by positivity)
    two_ne_zero).1 ?_
  calc w.archNorm f ^ 2
      ≤ ∑ w' : InfinitePlace K, w'.archNorm f ^ 2 :=
        Finset.single_le_sum (f := fun w' : InfinitePlace K => w'.archNorm f ^ 2)
          (fun w' _ => sq_nonneg _) (Finset.mem_univ w)
    _ ≤ ∑ _w' : InfinitePlace K, ((2 : ℝ) ^ (-t)) ^ 2 :=
        hfg.trans (Finset.sum_le_sum fun w' _ =>
          pow_le_pow_left₀ (InfinitePlace.archNorm_nonneg _ _) (hg w') 2)
    _ = Fintype.card (InfinitePlace K) * ((2 : ℝ) ^ (-t)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ t * ((2 : ℝ) ^ (-t)) ^ 2 := by gcongr
    _ = ((2 : ℝ) ^ (-(t / 2))) ^ 2 := by
        rw [sq, sq, ← rpow_add two_pos, ← rpow_add two_pos, ← rpow_add two_pos]
        ring_nf

variable [NumberField K] [DecidableEq K] {W : Finset X → ℝ}
  {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X} {a b : X}

namespace IsLocalPrice

/-- **No large power of a diagonal tensor has a cheap approximation.** Let `H` be a local price for
the trivial absolute value of a number field at a width function `W`, let `S` be a finite set of
sites with sites `a` and `b` carrying its whole width, `W S = W {a, b}` (the case `a = b`, where
`W S = 0`, is allowed), and let `c` be a nonzero diagonal with entries in the ring of integers. For
all rates `α, γ > 0` and all large `k`, the power `D_S(c)^⊗k` of the diagonal tensor is not `E + Z`
with `‖E‖_w ≤ 2^(-α k)` at every infinite place `w` and `H(Z) ≤ k (H(D_S(c)) - γ)`. -/
theorem eventually_not_exists_coeff_npowRec_diagonal_eq_add
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (hsub : ({a, b} : Finset X) ⊆ S)
    (hW : W S = W {a, b}) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hci : ∀ j, IsIntegral ℤ (c j)) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ k : ℕ in atTop, ¬ ∃ E Z : (∀ s, Fin ((npowRec k (diagonal (fun _ => q) c)).dim s)) → K,
      (npowRec k (diagonal (fun _ => q) c)).coeff = E + Z ∧
        (∀ w : InfinitePlace K, w.archNorm E ≤ (2 : ℝ) ^ (-(α * k))) ∧
        H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) ≤ k • H S (diagonal (fun _ => q) c) := by
  have ha : a ∈ S := hsub (by simp)
  rcases eq_or_ne a b with rfl | hab
  · -- Here `W S = W {a} = 0`, so the diagonal tensor has the value `0`.
    have hval : H S (diagonal (fun _ => q) c) = 0 := by
      rw [hH.apply_diagonal_of_trivial ⟨a, ha⟩ _ hc0 fun j _ _ => j.isLt, hW]
      simp [hH.width_singleton]
    have hint (x) : IsIntegral ℤ ((diagonal (fun _ : S => q) c).coeff x) := by
      rw [coeff_diagonal]
      exact IsIntegral.sum _ fun j _ => by split_ifs <;> simp [hci j, isIntegral_zero]
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hH.not_exists_coeff_npowRec_eq_add_of_trivial_of_apply_eq_zero hint hval hα hγ hk
  -- The obstruction at the diagonal matrix of `c` at `a` and `b`, at the rate `α / 2`.
  have hmat := hH.eventually_not_exists_coeff_npowRec_ofMatrix_eq_add hab (Matrix.diagonal c)
    (Set.mem_matrix.1 <| (Matrix.diagonal_mem_matrix_iff (S := {x | IsIntegral ℤ x})
      isIntegral_zero).2 hci) (Matrix.diagonal_eq_zero.not.2 hc0) (half_pos hα) hγ
  rw [ofMatrix_diagonal] at hmat
  -- The diagonal tensors of `c` on `S` and on `{a, b}` have the same value.
  have hval : H S (diagonal (fun _ => q) c) = H {a, b} (diagonal (fun _ => q) c) := by
    rw [hH.apply_diagonal_of_trivial ⟨a, ha⟩ _ hc0 fun j _ _ => j.isLt,
      hH.apply_diagonal_of_trivial (Finset.insert_nonempty _ _) _ hc0 fun j _ _ => j.isLt, hW]
  -- For large `k`, the number of infinite places is at most `2 ^ (α k)`.
  have hcard : ∀ᶠ k : ℕ in atTop, (Fintype.card (InfinitePlace K) : ℝ) ≤ 2 ^ (α * k) := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (one_lt_rpow one_lt_two hα)
    filter_upwards [h.eventually_ge_atTop (Fintype.card (InfinitePlace K) : ℝ)] with k hk
    rwa [← rpow_mul_natCast zero_le_two] at hk
  filter_upwards [hmat, hcard] with k hk hkc
  -- The powers of the two diagonal tensors are the diagonal tensors of one diagonal `c'`.
  obtain ⟨n, c', hpow⟩ := exists_npowRec_diagonal_eq c k
  rw [hpow] at hk ⊢
  rintro ⟨E, Z, hEZ, hE, hZ⟩
  -- Contract the legs at the sites of `S` other than `a` and `b` with suitable signs.
  obtain ⟨A, hA, hAE⟩ := exists_kroneckerPi_mulVec_diagonal_eq_and_sum_archNorm_sq_le hsub
    (Finset.insert_nonempty _ _) c' Finset.univ E
  set e := padEquiv hsub (diagonal (fun _ => n) c')
  refine hk ⟨(Matrix.kroneckerPi A *ᵥ E) ∘ e.symm, (Matrix.kroneckerPi A *ᵥ Z) ∘ e.symm, ?_,
    fun w => ?_, ?_⟩
  · funext y
    have h := congrFun hA (e.symm y)
    rw [coeff_pad, Equiv.apply_symm_apply, hEZ, Matrix.mulVec_add] at h
    exact h.symm
  · rw [InfinitePlace.archNorm_comp_equiv, div_mul_eq_mul_div]
    exact archNorm_le_of_sum_archNorm_sq_le hAE hE hkc w
  · calc H {a, b} ⟨_, (Matrix.kroneckerPi A *ᵥ Z) ∘ e.symm⟩ + ((k * γ : ℝ) : WithBot ℝ)
        = H S ⟨_, Matrix.kroneckerPi A *ᵥ Z⟩ + ((k * γ : ℝ) : WithBot ℝ) := by
          rw [← pad_mk_comp_padEquiv_symm, hH.toIsFlexiblePrice.map_pad]
      _ ≤ H S ⟨_, Z⟩ + ((k * γ : ℝ) : WithBot ℝ) :=
          add_le_add (hH.toIsFlexiblePrice.mono_of_trivial (restrictLE_iff.2 ⟨A, rfl⟩)) le_rfl
      _ ≤ k • H {a, b} (diagonal (fun _ => q) c) := hval ▸ hZ

/-- **The archimedean obstruction at a diagonal tensor.** A local price `H` for the trivial
absolute value of a number field has the archimedean obstruction, at all rates `α, γ > 0`, at the
diagonal tensor `D_S(c)` with a nonzero diagonal `c` with entries in the ring of integers, on a
finite set `S` of sites with sites `a` and `b` carrying its whole width, `W S = W {a, b}`; the case
`a = b`, where `W S = 0`, is allowed. -/
theorem hasArchObstruction_diagonal (hH : IsLocalPrice AbsoluteValue.trivial W H)
    (hsub : ({a, b} : Finset X) ⊆ S) (hW : W S = W {a, b}) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hci : ∀ j, IsIntegral ℤ (c j)) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    HasArchObstruction H S (diagonal (fun _ => q) c) α γ :=
  hasArchObstruction_iff.2
    (hH.eventually_not_exists_coeff_npowRec_diagonal_eq_add hsub hW hc0 hci hα hγ).exists

/-- **The height inequality at a diagonal tensor.** Let `H` be a local price for the trivial
absolute value of a number field at a width function `W`, let `S` be a finite set of sites with
two sites `a ≠ b` carrying its whole width, `W S = W {a, b}`, and let `c` be a nonzero diagonal
with entries in the ring of integers. Then `H` satisfies the height inequality at the diagonal
tensor `D_S(c)` with the bound `(1/2) log₂ r`, where `r` is the number of nonzero entries of `c`:
for every finite set `s` of finite places, all reals `β_v` and every `δ > 0`, if for infinitely
many `k` and every `v ∈ s` the power `D_S(c)^⊗k` is within `2^(k β_v)` at `v`, entrywise, of some
tensor `Z_v` with `H(Z_v) ≤ k (H(D_S(c)) - δ)`, then
`∑_(v ∈ s) β_v + arch D_S(c) ≥ (1/2) log₂ r`. -/
theorem heightInequality_diagonal (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b)
    (hsub : ({a, b} : Finset X) ⊆ S) (hW : W S = W {a, b}) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hci : ∀ j, IsIntegral ℤ (c j)) :
    HeightInequality H S (diagonal (fun _ => q) c)
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
  have ha : a ∈ S := hsub (by simp)
  -- The diagonal matrix of `c`, as a tensor at the two sites `a` and `b`.
  have hM0 : Matrix.diagonal c ≠ 0 := Matrix.diagonal_eq_zero.not.2 hc0
  have hrank : (Matrix.diagonal c).rank = (Finset.univ.filter fun j => c j ≠ 0).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
  -- The diagonal matrix of `c` at the two sites is the diagonal tensor of `c` on `{a, b}`.
  have hVdiag : ofMatrix hab (Matrix.diagonal c) = diagonal (fun _ => q) c :=
    ofMatrix_diagonal hab c
  -- The height inequality at the matrix, padded from the two sites to `S`.
  have hpad : HeightInequality H S (pad hsub (diagonal (fun _ => q) c))
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
    rw [← hVdiag, ← hrank]
    have hMi := Set.mem_matrix.1 <| (Matrix.diagonal_mem_matrix_iff (S := {x | IsIntegral ℤ x})
      isIntegral_zero).2 hci
    exact (hH.heightInequality_ofMatrix hab _ hMi hM0).pad hsub
      (hH.toIsFlexiblePrice.map_pad hsub)
  -- Contracting the legs at the sites of `S` other than `a` and `b` with all-ones covectors.
  refine hH.toIsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec
    (A := fun s : S => Matrix.of fun i j =>
      if (s : X) ∈ ({a, b} : Finset X) → (i : ℕ) = (j : ℕ) then (1 : K) else 0)
    (fun s i j => ?_) (coeff_pad_diagonal_eq_kroneckerPi_mulVec hsub c) ?_ ?_ hpad
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · -- The two values agree: both widths are `W {a, b}` and both ranks are `r`.
    refine le_of_eq (Eq.symm ?_)
    rw [hH.toIsFlexiblePrice.map_pad, ← hVdiag, hH.apply_ofMatrix_of_trivial hab hM0, hrank,
      hH.apply_diagonal_of_trivial ⟨a, ha⟩ _ hc0 fun j _ _ => j.isLt, hW]
  · -- The nonzero coordinates of the contraction are coordinates of the diagonal tensor.
    have h0 : (pad hsub (diagonal (fun _ => q) c)).coeff ≠ 0 := by
      rwa [Ne, coeff_pad_eq_zero_iff, ← hVdiag, coeff_ofMatrix_eq_zero_iff]
    obtain ⟨e, he, hcoeff⟩ := exists_injective_coeff_pad_diagonal_eq_comp hsub ⟨a, by simp⟩ c
    rw [hcoeff] at h0 ⊢
    exact arch_comp_le he h0

end IsLocalPrice

end TauCeti
