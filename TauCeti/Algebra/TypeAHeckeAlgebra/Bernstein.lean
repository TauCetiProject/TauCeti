/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Faithful
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import TauCeti.Algebra.MvPolynomial.Laurent.IndependentRenaming
import TauCeti.RingTheory.OrzechProperty

/-!
# The Bernstein basis of the affine Hecke operators, with coefficients on the right

Let `q` be a unit of a commutative ring `R`. The Demazure–Lusztig operators at `t = q²` and the
multiplications by Laurent polynomials generate the algebra
`TauCeti.LaurentRing.demazureLusztigSubalgebra (q ^ 2) n` of operators on
`R[X_1^{±1}, …, X_n^{±1}]`, which is the affine Hecke algebra of `GL_n` in its faithful polynomial
representation. The finite Hecke algebra and the Laurent ring both map to it.

This file proves that every operator in it is `∑ T_w p_w` for exactly one family of Laurent
polynomials `p_w`, indexed by the permutations `w`. So the algebra is free as a right module over
the Laurent polynomials, with basis the `T_w`. This is the form of the Bernstein presentation
which describes modules induced from the lattice part: inducing a character of the Laurent ring
gives a module with basis the `T_w`.

The Laurent polynomials move past `T_w` by a triangular rule: `p T_w` is `T_w (w⁻¹ p)` up to a
combination of `T_v p_v` with `v` shorter than `w`. This gives the spanning statement. For
independence, a regular Laurent multiple of each permutation operator lies in the algebra, and
these multiples are independent over the Laurent ring acting on the right.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.lengthSpan q n k`: the combinations of the operators `T_v p` with `v`
  of length less than `k`.
* `TauCeti.TypeAHeckeAlgebra.bernsteinBasis q n`: the Bernstein basis, that is the `T_w` as a basis
  of the algebra as a right module over the Laurent polynomials.
* `TauCeti.TypeAHeckeAlgebra.bernsteinEquiv q n`: the resulting identification of operators with
  families of Laurent polynomials. It sends a family `p_w` to `∑ T_w p_w`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.T_mul_mem_lengthSpan`: left multiplication by a generator `T_i` sends
  `lengthSpan q n k` to `lengthSpan q n (k + 1)`.
* `TauCeti.TypeAHeckeAlgebra.laurentRing_toDemazureLusztigSubalgebra_mul_Tw_sub_mem_lengthSpan`:
  the triangular rule for moving Laurent polynomials past `T_w`.
* `TauCeti.TypeAHeckeAlgebra.bernsteinEquiv_symm_mul`: the Bernstein coefficients are linear for
  right multiplication by Laurent polynomials.
* `TauCeti.TypeAHeckeAlgebra.mem_lengthSpan_iff`: an operator is a combination of the `T_v p` with
  `v` of length less than `k` if and only if its Bernstein coefficients vanish from length `k` on.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §4.2, (4.2.7)–(4.2.8), for the Bernstein
  decomposition and relation.
-/

public section

namespace TauCeti

open BraidGroup LaurentRing MulOpposite

variable {R : Type*} [CommRing R]

namespace TypeAHeckeAlgebra

variable {q : Rˣ} {n : ℕ}

/-- **The Bernstein relation**, with the Hecke generator moved to the left: `p T_i` is
`T_i (s_i p)` plus a Laurent polynomial. -/
theorem laurentRing_toDemazureLusztigSubalgebra_mul_T (p : LaurentRing R (Fin n))
    (i : Fin (n - 1)) :
    LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n p *
        toDemazureLusztigSubalgebra q n (T q i) =
      toDemazureLusztigSubalgebra q n (T q i) *
          LaurentRing.toDemazureLusztigSubalgebra _ n (rename (transposition i) p) +
        LaurentRing.toDemazureLusztigSubalgebra _ n ((↑q⁻¹ : R) •
          (algebraMap R _ ((q : R) ^ 2 - 1) * X (strandSucc i) *
            LaurentRing.demazure R (strand_ne_strandSucc i) (rename (transposition i) p))) := by
  refine Subtype.ext (LinearMap.ext fun f ↦ ?_)
  have h := LaurentRing.demazureLusztig_mul ((q : R) ^ 2) (strand_ne_strandSucc i)
    (rename (transposition i) p) f
  rw [transposition_eq_swap, rename_rename, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self,
    Equiv.Perm.coe_one, rename_id, AlgHom.id_apply] at h
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, coe_toDemazureLusztigSubalgebra,
    LaurentRing.coe_toDemazureLusztigSubalgebra, laurentRepresentation_T, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, transposition_eq_swap, h,
    smul_mul_assoc, mul_smul_comm, ← smul_add, sub_add_cancel]

/-- The combinations of the operators `T_v p` with `v` of length less than `k`. -/
noncomputable def lengthSpan (q : Rˣ) (n k : ℕ) :
    Submodule R (demazureLusztigSubalgebra ((q : R) ^ 2) n) :=
  Submodule.span R {x | ∃ (v : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)),
    (permCoxeterSystem n).length v < k ∧ toDemazureLusztigSubalgebra q n
      (Tw q (permCoxeterSystem n) v) * LaurentRing.toDemazureLusztigSubalgebra _ n p = x}

/-- The operator `T_v p` belongs to the span for every `k` larger than the length of `v`. -/
theorem Tw_mul_mem_lengthSpan {k : ℕ} {v : Equiv.Perm (Fin n)}
    (hv : (permCoxeterSystem n).length v < k) (p : LaurentRing R (Fin n)) :
    toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) v) *
      LaurentRing.toDemazureLusztigSubalgebra _ n p ∈ lengthSpan q n k :=
  Submodule.subset_span ⟨v, p, hv, rfl⟩

/-- A submodule contains the combinations of the `T_v p` with `v` of length less than `k` if and
only if it contains each of these operators. -/
theorem lengthSpan_le {k : ℕ} {N : Submodule R (demazureLusztigSubalgebra ((q : R) ^ 2) n)} :
    lengthSpan q n k ≤ N ↔ ∀ (v : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)),
      (permCoxeterSystem n).length v < k → toDemazureLusztigSubalgebra q n
        (Tw q (permCoxeterSystem n) v) * LaurentRing.toDemazureLusztigSubalgebra _ n p ∈ N :=
  Submodule.span_le.trans
    ⟨fun h v p hv ↦ h ⟨v, p, hv, rfl⟩, fun h _ ⟨v, p, hv, hx⟩ ↦ hx ▸ h v p hv⟩

/-- The combinations of the `T_v p` with `v` of length less than `k` grow with `k`. -/
theorem lengthSpan_mono : Monotone (lengthSpan q n) := fun _ _ h ↦
  lengthSpan_le.mpr fun _ p hv ↦ Tw_mul_mem_lengthSpan (hv.trans_le h) p

/-- Multiplying by a generator on the left raises the length by at most one: it sends the
combinations of the `T_v p` with `v` of length less than `k` to those with `v` of length less than
`k + 1`. -/
theorem T_mul_mem_lengthSpan {k : ℕ} (i : Fin (n - 1))
    {x : demazureLusztigSubalgebra ((q : R) ^ 2) n} (hx : x ∈ lengthSpan q n k) :
    toDemazureLusztigSubalgebra q n (T q i) * x ∈ lengthSpan q n (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, p, hv, rfl⟩ := hx
    have hl := (permCoxeterSystem n).length_simple_mul v i
    rw [← mul_assoc, ← map_mul]
    by_cases hd : (permCoxeterSystem n).IsLeftDescent v i
    · rw [T_mul_Tw_of_isLeftDescent _ hd, map_add, map_smul, add_mul, smul_mul_assoc]
      exact add_mem (Submodule.smul_mem _ _ (Tw_mul_mem_lengthSpan (by omega) p))
        (Tw_mul_mem_lengthSpan (by omega) p)
    · rw [T_mul_Tw_of_not_isLeftDescent _ hd]
      exact Tw_mul_mem_lengthSpan (by omega) p
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private theorem mul_mul_sub_eq {A : Type*} [Ring A] {p s p' r : A} (h : p * s = s * p' + r)
    (v p'' r' : A) :
    p * (s * v) - s * v * p'' = s * (p' * v - v * p'') + (r * v - v * r' + v * r') := by
  rw [← mul_assoc, h]
  noncomm_ring

/-- **The triangular rule.** Moving a Laurent polynomial `p` past `T_w` replaces it by `w⁻¹ p`,
up to a combination of operators `T_v p'` with `v` shorter than `w`. -/
theorem laurentRing_toDemazureLusztigSubalgebra_mul_Tw_sub_mem_lengthSpan
    (w : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)) :
    LaurentRing.toDemazureLusztigSubalgebra _ n p *
        toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) -
      toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
        LaurentRing.toDemazureLusztigSubalgebra _ n (rename ⇑w⁻¹ p) ∈
      lengthSpan q n ((permCoxeterSystem n).length w) := by
  induction hk : (permCoxeterSystem n).length w generalizing w p with
  | zero =>
    obtain rfl := (permCoxeterSystem n).length_eq_zero_iff.mp hk
    rw [Tw_one, inv_one, Equiv.Perm.coe_one, rename_id, map_one, AlgHom.id_apply, mul_one,
      one_mul]
    exact (sub_self (LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n p)).symm ▸ zero_mem _
  | succ k ih =>
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one (w := w) fun h ↦ by
      simp [h] at hk
    obtain ⟨v, rfl⟩ : ∃ v, w = (permCoxeterSystem n).simple i * v :=
      ⟨(permCoxeterSystem n).simple i * w,
        ((permCoxeterSystem n).simple_mul_simple_cancel_left i).symm⟩
    rw [(permCoxeterSystem n).isLeftDescent_iff, CoxeterSystem.simple_mul_simple_cancel_left] at hi
    have hv : (permCoxeterSystem n).length v = k := by omega
    have hT : (Tw q (permCoxeterSystem n) ((permCoxeterSystem n).simple i * v) :
        TypeAHeckeAlgebra R q n) = T q i * Tw q (permCoxeterSystem n) v :=
      (T_mul_Tw_of_not_isLeftDescent _
        ((permCoxeterSystem n).not_isLeftDescent_iff.mpr (by omega))).symm
    have hren : rename ⇑((permCoxeterSystem n).simple i * v)⁻¹ p =
        rename ⇑v⁻¹ (rename (transposition i) p) := by
      rw [rename_rename, ← Equiv.Perm.coe_mul, mul_inv_rev, CoxeterSystem.inv_simple,
        permCoxeterSystem_simple]
    -- Move `p` past `T_i` by the Bernstein relation and past `T_v` by induction.
    obtain ⟨r, hr⟩ : ∃ r, _ = _ + LaurentRing.toDemazureLusztigSubalgebra _ n r :=
      ⟨_, laurentRing_toDemazureLusztigSubalgebra_mul_T (q := q) p i⟩
    convert add_mem (T_mul_mem_lengthSpan i (ih v (rename (transposition i) p) hv))
      (add_mem (lengthSpan_mono k.le_succ (ih v r hv))
        (Tw_mul_mem_lengthSpan (Nat.lt_succ_of_le hv.le) (rename ⇑v⁻¹ r))) using 1
    rw [hT, hren, map_mul]
    exact mul_mul_sub_eq (A := demazureLusztigSubalgebra ((q : R) ^ 2) n) hr _ _ _

/-! ### The basis -/

variable (q n) in
/-- The operator `∑ T_w c_w` of a family of Laurent polynomials, as a linear map. -/
private noncomputable def sumTwMul : (Equiv.Perm (Fin n) → LaurentRing R (Fin n)) →ₗ[R]
    demazureLusztigSubalgebra ((q : R) ^ 2) n :=
  ∑ w, LinearMap.mulLeft R (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w)) ∘ₗ
    (LaurentRing.toDemazureLusztigSubalgebra _ n).toLinearMap ∘ₗ LinearMap.proj w

private theorem sumTwMul_apply (c : Equiv.Perm (Fin n) → LaurentRing R (Fin n)) :
    sumTwMul q n c = ∑ w, toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
      LaurentRing.toDemazureLusztigSubalgebra _ n (c w) := by
  simp [sumTwMul]

private theorem sumTwMul_single (w : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)) :
    sumTwMul q n (Pi.single w p) = toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
      LaurentRing.toDemazureLusztigSubalgebra _ n p := by
  rw [sumTwMul_apply, Finset.sum_eq_single w (fun v _ hv ↦ by simp [hv]) (by simp),
    Pi.single_eq_same]

private theorem mul_mem_range_sumTwMul (h : TypeAHeckeAlgebra R q n)
    (p : LaurentRing R (Fin n)) :
    toDemazureLusztigSubalgebra q n h * LaurentRing.toDemazureLusztigSubalgebra _ n p ∈
      LinearMap.range (sumTwMul q n) := by
  have hh : h ∈ Submodule.span R (Set.range (Tw q (permCoxeterSystem n))) := by
    rw [span_range_Tw]; trivial
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨Pi.single w p, sumTwMul_single w p⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

private theorem lengthSpan_le_range_sumTwMul (k : ℕ) :
    lengthSpan q n k ≤ LinearMap.range (sumTwMul q n) :=
  lengthSpan_le.mpr fun _ p _ ↦ mul_mem_range_sumTwMul _ p

/-- The combinations of the `T_w p` are stable under right multiplication by Laurent
polynomials. -/
private theorem mul_laurentRing_toDemazureLusztigSubalgebra_mem_range_sumTwMul
    {x : demazureLusztigSubalgebra ((q : R) ^ 2) n} (hx : x ∈ LinearMap.range (sumTwMul q n))
    (p : LaurentRing R (Fin n)) :
    x * LaurentRing.toDemazureLusztigSubalgebra _ n p ∈ LinearMap.range (sumTwMul q n) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun w ↦ c w * p, by simp [sumTwMul_apply, Finset.sum_mul, mul_assoc]⟩

private theorem sumTwMul_surjective : Function.Surjective (sumTwMul (R := R) q n) := by
  -- The range contains `1` and is stable under left multiplication by both generating algebras.
  have hstable (a : demazureLusztigSubalgebra ((q : R) ^ 2) n) :
      ∀ x ∈ LinearMap.range (sumTwMul q n), a * x ∈ LinearMap.range (sumTwMul q n) := by
    have ha : a ∈ Algebra.adjoin R
        (((toDemazureLusztigSubalgebra q n).range : Set _) ∪
          (LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n).range) := by
      rw [← Algebra.sup_def,
        range_toDemazureLusztigSubalgebra_sup_range_laurentRing_toDemazureLusztigSubalgebra]
      trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rintro _ ⟨c, rfl⟩
      rw [sumTwMul_apply, Finset.mul_sum]
      refine Submodule.sum_mem _ fun w _ ↦ ?_
      rw [← mul_assoc]
      rcases ha with ⟨h, rfl⟩ | ⟨p, rfl⟩
      · exact map_mul (toDemazureLusztigSubalgebra q n) h _ ▸
          mul_mem_range_sumTwMul (h * Tw q (permCoxeterSystem n) w) (c w)
      · refine mul_laurentRing_toDemazureLusztigSubalgebra_mem_range_sumTwMul ?_ _
        have h := add_mem (lengthSpan_le_range_sumTwMul _
            (laurentRing_toDemazureLusztigSubalgebra_mul_Tw_sub_mem_lengthSpan w p))
          (mul_mem_range_sumTwMul (Tw q (permCoxeterSystem n) w) (rename ⇑w⁻¹ p))
        convert h using 1
        exact (sub_add_cancel (G := demazureLusztigSubalgebra ((q : R) ^ 2) n) _ _).symm
    | algebraMap r =>
      intro x hx
      simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using
        Submodule.smul_mem _ r hx
    | add a b _ _ ha hb => intro x hx; rw [add_mul]; exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb => intro x hx; rw [mul_assoc]; exact ha _ (hb x hx)
  intro a
  have h := hstable a 1 (by simpa using mul_mem_range_sumTwMul (q := q) (n := n) 1 1)
  rwa [mul_one] at h

private theorem exists_isRegular_smul_rename_mem (w : Equiv.Perm (Fin n)) :
    ∃ d : LaurentRing R (Fin n), IsRegular d ∧
      d • (rename (R := R) w).toLinearMap ∈ demazureLusztigSubalgebra ((q : R) ^ 2) n := by
  obtain ⟨d, hd, hmem⟩ := exists_isRegular_smul_rename_mem_span_laurentRepresentation q w
  refine ⟨d, hd, ?_⟩
  generalize d • (rename (R := R) w).toLinearMap = x at hmem
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact coe_toDemazureLusztigSubalgebra a ▸ (toDemazureLusztigSubalgebra q n a).property
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul p x _ hx => exact mul_mem (mulLeft_mem_demazureLusztigSubalgebra _ p) hx

/-- Operators `d_w w`, with each `d_w` regular, are independent for right multiplication by
Laurent polynomials. -/
private theorem eq_zero_of_sum_smul_rename_mul_eq_zero
    {d : Equiv.Perm (Fin n) → LaurentRing R (Fin n)} (hd : ∀ w, IsRegular (d w))
    {D : Equiv.Perm (Fin n) → demazureLusztigSubalgebra ((q : R) ^ 2) n}
    (hD : ∀ w, (D w : Module.End R (LaurentRing R (Fin n))) =
      d w • (rename (R := R) w).toLinearMap)
    (c : Equiv.Perm (Fin n) → LaurentRing R (Fin n))
    (hc : ∑ w, D w * LaurentRing.toDemazureLusztigSubalgebra _ n (c w) = 0) : c = 0 := by
  have hli := (LaurentRing.linearIndependent_rename_toLinearMap R (Fin n) (Fin n)).comp
    (fun w : Equiv.Perm (Fin n) ↦ (w : Fin n → Fin n)) Equiv.coe_fn_injective
  have h0 := Fintype.linearIndependent_iff.mp hli (fun w ↦ d w * rename w (c w)) (by
    refine LinearMap.ext fun f ↦ ?_
    have hf := LinearMap.congr_fun (congrArg Subtype.val hc) f
    simpa [hD, LinearMap.sum_apply, mul_apply_eq_comp, mul_assoc] using hf)
  exact funext fun w ↦
    (rename_injective w.injective) (by simpa using (hd w).left (by simpa using h0 w))

/-- The identification of the algebra of operators with itself as a right module over the Laurent
polynomials. -/
private noncomputable abbrev ofRight (q : Rˣ) (n : ℕ) :=
  BalancedExtension.Scalars.of (R := LaurentRing R (Fin n))
    (S := demazureLusztigSubalgebra ((q : R) ^ 2) n)
    (LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n)

private theorem ofRight_mul (a : demazureLusztigSubalgebra ((q : R) ^ 2) n)
    (p : LaurentRing R (Fin n)) :
    ofRight q n (a * LaurentRing.toDemazureLusztigSubalgebra _ n p) = op p • ofRight q n a :=
  (BalancedExtension.Scalars.op_smul_of _ p a).symm

private theorem span_range_ofRight_Tw :
    Submodule.span (LaurentRing R (Fin n))ᵐᵒᵖ (Set.range fun w ↦
      ofRight q n (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨a, rfl⟩ := (ofRight q n).surjective x
  obtain ⟨c, rfl⟩ := sumTwMul_surjective a
  rw [sumTwMul_apply, map_sum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rw [ofRight_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

private theorem linearIndependent_ofRight_Tw :
    LinearIndependent (LaurentRing R (Fin n))ᵐᵒᵖ fun w ↦
      ofRight q n (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w)) := by
  choose d hd hmem using exists_isRegular_smul_rename_mem (R := R) (q := q) (n := n)
  -- Compare the `T_w` with the independent regular multiples of the permutation operators.
  have hD : LinearIndependent (LaurentRing R (Fin n))ᵐᵒᵖ fun w ↦ ofRight q n ⟨_, hmem w⟩ := by
    refine Fintype.linearIndependent_iff.mpr fun c hc w ↦ unop_injective ?_
    refine congrFun (eq_zero_of_sum_smul_rename_mul_eq_zero hd (D := fun w ↦ ⟨_, hmem w⟩)
      (fun _ ↦ rfl) (fun w ↦ unop (c w)) ((ofRight q n).injective ?_)) w
    simpa only [map_sum, map_zero, ofRight_mul, op_unop] using hc
  have : Module.Finite (LaurentRing R (Fin n))ᵐᵒᵖ (BalancedExtension.Scalars
      (R := LaurentRing R (Fin n)) (S := demazureLusztigSubalgebra ((q : R) ^ 2) n)
      (LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n)) :=
    ⟨span_range_ofRight_Tw (q := q) ▸ Submodule.fg_span (Set.finite_range _)⟩
  exact OrzechProperty.linearIndependent_of_span_eq_top hD span_range_ofRight_Tw

variable (q n) in
/-- **The Bernstein basis, with coefficients on the right.** The operators `T_w` are a basis of the
algebra generated by the Demazure–Lusztig operators at `t = q²` and the multiplications, as a right
module over the Laurent polynomials. -/
noncomputable def bernsteinBasis : Module.Basis (Equiv.Perm (Fin n)) (LaurentRing R (Fin n))ᵐᵒᵖ
    (BalancedExtension.Scalars (R := LaurentRing R (Fin n))
      (S := demazureLusztigSubalgebra ((q : R) ^ 2) n)
      (LaurentRing.toDemazureLusztigSubalgebra ((q : R) ^ 2) n)) :=
  .mk linearIndependent_ofRight_Tw span_range_ofRight_Tw.ge

@[simp]
theorem bernsteinBasis_apply (w : Equiv.Perm (Fin n)) :
    bernsteinBasis q n w =
      .of _ (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w)) := by
  rw [bernsteinBasis, Module.Basis.mk_apply]

private theorem bernsteinBasis_repr_sumTwMul (c : Equiv.Perm (Fin n) → LaurentRing R (Fin n))
    (w : Equiv.Perm (Fin n)) :
    (bernsteinBasis q n).repr (.of _ (sumTwMul q n c)) w = op (c w) := by
  have h : ofRight q n (sumTwMul q n c) = ∑ v, op (c v) • bernsteinBasis q n v := by
    simp only [sumTwMul_apply, map_sum, ofRight_mul, bernsteinBasis_apply]
  rw [h, Module.Basis.repr_sum_self]

private theorem sumTwMul_injective : Function.Injective (sumTwMul (R := R) q n) := fun c c' h ↦
  funext fun w ↦ op_injective <| by
    rw [← bernsteinBasis_repr_sumTwMul (q := q), h, bernsteinBasis_repr_sumTwMul]

variable (q n) in
/-- Every operator in the algebra generated by the Demazure–Lusztig operators at `t = q²` and the
multiplications is `∑ T_w c_w` for exactly one family of Laurent polynomials `c_w`: its coordinates
in the Bernstein basis `TauCeti.TypeAHeckeAlgebra.bernsteinBasis`. -/
noncomputable def bernsteinEquiv : (Equiv.Perm (Fin n) → LaurentRing R (Fin n)) ≃ₗ[R]
    demazureLusztigSubalgebra ((q : R) ^ 2) n :=
  LinearEquiv.ofBijective (sumTwMul q n) ⟨sumTwMul_injective, sumTwMul_surjective⟩

theorem bernsteinEquiv_apply (c : Equiv.Perm (Fin n) → LaurentRing R (Fin n)) :
    bernsteinEquiv q n c = ∑ w, toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
      LaurentRing.toDemazureLusztigSubalgebra _ n (c w) :=
  sumTwMul_apply c

/-- The operator `T_w p` has the single Bernstein coefficient `p`, at `w`. -/
@[simp]
theorem bernsteinEquiv_single (w : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)) :
    bernsteinEquiv q n (Pi.single w p) =
      toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
        LaurentRing.toDemazureLusztigSubalgebra _ n p :=
  sumTwMul_single w p

/-- The only nonzero Bernstein coefficient of `T_w p` is `p`, at `w`. -/
@[simp]
theorem bernsteinEquiv_symm_Tw_mul (w : Equiv.Perm (Fin n)) (p : LaurentRing R (Fin n)) :
    (bernsteinEquiv q n).symm (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w) *
      LaurentRing.toDemazureLusztigSubalgebra _ n p) = Pi.single w p := by
  rw [LinearEquiv.symm_apply_eq, bernsteinEquiv_single]

/-- The only nonzero Bernstein coefficient of `T_w` is `1`, at `w`. -/
@[simp]
theorem bernsteinEquiv_symm_Tw (w : Equiv.Perm (Fin n)) :
    (bernsteinEquiv q n).symm (toDemazureLusztigSubalgebra q n (Tw q (permCoxeterSystem n) w)) =
      Pi.single w 1 := by
  simpa only [map_one, mul_one] using bernsteinEquiv_symm_Tw_mul (q := q) w 1

/-- The Bernstein coefficients are the coordinates in the Bernstein basis. -/
@[simp]
theorem bernsteinBasis_repr_of (a : demazureLusztigSubalgebra ((q : R) ^ 2) n)
    (w : Equiv.Perm (Fin n)) :
    (bernsteinBasis q n).repr (.of _ a) w = op ((bernsteinEquiv q n).symm a w) := by
  obtain ⟨c, rfl⟩ := (bernsteinEquiv q n).surjective a
  rw [LinearEquiv.symm_apply_apply]
  exact bernsteinBasis_repr_sumTwMul c w

/-- The Bernstein coefficients are linear for right multiplication by Laurent polynomials. -/
@[simp]
theorem bernsteinEquiv_symm_mul (a : demazureLusztigSubalgebra ((q : R) ^ 2) n)
    (p : LaurentRing R (Fin n)) (w : Equiv.Perm (Fin n)) :
    (bernsteinEquiv q n).symm (a * LaurentRing.toDemazureLusztigSubalgebra _ n p) w =
      (bernsteinEquiv q n).symm a w * p := by
  refine op_injective ?_
  rw [← bernsteinBasis_repr_of, ← AlgHom.coe_toRingHom, ← BalancedExtension.Scalars.op_smul_of,
    map_smul, smul_apply, bernsteinBasis_repr_of, smul_eq_mul, op_mul]

/-- An operator is a combination of the `T_v p` with `v` of length less than `k` if and only if its
Bernstein coefficients at the permutations of length at least `k` vanish. -/
theorem mem_lengthSpan_iff {k : ℕ} {a : demazureLusztigSubalgebra ((q : R) ^ 2) n} :
    a ∈ lengthSpan q n k ↔ ∀ w : Equiv.Perm (Fin n), k ≤ (permCoxeterSystem n).length w →
      (bernsteinEquiv q n).symm a w = 0 := by
  refine ⟨fun ha w hw ↦ ?_, fun h ↦ ?_⟩
  · have hle : lengthSpan q n k ≤
        LinearMap.ker (LinearMap.proj w ∘ₗ (bernsteinEquiv q n).symm.toLinearMap) := by
      refine lengthSpan_le.mpr fun v p hv ↦ ?_
      have hvw : w ≠ v := by rintro rfl; omega
      simp [hvw]
    simpa using hle ha
  · rw [← (bernsteinEquiv q n).apply_symm_apply a, bernsteinEquiv_apply]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    obtain hw | hw := lt_or_ge ((permCoxeterSystem n).length w) k
    · exact Tw_mul_mem_lengthSpan hw _
    · simp [h w hw]

/-- The combinations of the `T_v p` with `v` of length less than `k` are stable under right
multiplication by Laurent polynomials. -/
theorem mul_laurentRing_toDemazureLusztigSubalgebra_mem_lengthSpan {k : ℕ}
    {a : demazureLusztigSubalgebra ((q : R) ^ 2) n} (ha : a ∈ lengthSpan q n k)
    (p : LaurentRing R (Fin n)) :
    a * LaurentRing.toDemazureLusztigSubalgebra _ n p ∈ lengthSpan q n k :=
  mem_lengthSpan_iff.mpr fun w hw ↦ by
    rw [bernsteinEquiv_symm_mul, mem_lengthSpan_iff.mp ha w hw, zero_mul]

end TypeAHeckeAlgebra

end TauCeti
