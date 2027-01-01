/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.FieldTheory.Finite.CharpolyMulLeft
public import TauCeti.LinearAlgebra.End.MulGenerator
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Semisimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.FieldTheory.Minpoly.AlgHom
import TauCeti.LinearAlgebra.End.FiniteField
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.Jacobson.FiniteType
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Green's cuspidal functions at multiplication by a field generator, and the torus identity

Let `k` be a finite field, `μ = TauCeti.HallAlgebra.moebius` the inverse of the constant function
`𝟙` in the Hall algebra `TauCeti.HallAlgebra k`, and `C_η = TauCeti.HallAlgebra.greenCuspidal K η`
Green's cuspidal function of `η : K → ℂ`.

Let `z` generate a finite extension `F = k[z]` with `Q` elements, let `V` be an `F`-vector space of
dimension `d`, let `g` be multiplication by `z` on `V` viewed as a `k`-linear map, and let
`N = ∏_{0 ≤ i < d} (X - Q ^ i)`. The `g`-invariant subspaces of `V` are its `F`-subspaces, so the
polynomial `M = ∑_W μ(g|_{V/W}) X ^ {dim_F W}` is monic of degree `d`. Its value at `Q ^ j` counts
the `j`-tuples of vectors of `V`, each weighted by the sum of `μ(g|_{V/W})` over the `W` containing
the span of the tuple, which is `0` as long as that span is not `V`, that is for `j < d`. So
`M = N`, and `μ(g) = M(0) = N(0)` and `C_η(g) = -N'(1) · ∑_α η(α)`, the sum over the roots `α`
in `K` of the minimal polynomial of `z`.

The torus identity is the form in which `C_η` is used: for a finite extension `L` of `k` of degree
`m` and a `k`-algebra map `φ : L → K`, `⟨C_η, B · μ⟩_m` is the mean over `z ∈ Lˣ` of
`conj (η (φ z)) · B(z ·)`. On `GL_m(k)`, `C_η · μ` vanishes off the classes that are semisimple with
characteristic polynomial a power of an irreducible polynomial (by
`TauCeti.HallAlgebra.IsCuspidal.exists_charpoly_eq_pow` and
`Module.End.isSemisimple_of_moebius_ne_zero`), and these are the conjugates of multiplication by
an element `y ∈ Lˣ` (by `Module.End.IsSemisimple.exists_conj_lmul_eq`); there `C_η · μ` is
computed by the first part, applied to the field `k(y)` acting on `L`. So `C_η · μ` is induced
from the subgroup `Lˣ` of `GL_k(L)`.

## Main results

* `TauCeti.HallAlgebra.moebius_ofEnd_lsmul`: `μ(g) = N(0)`; in particular
  `TauCeti.HallAlgebra.moebius_ofEnd_one`: `μ(1) = (-1) ^ d |k| ^ binom(d, 2)`.
* `TauCeti.HallAlgebra.greenCuspidal_ofEnd_lsmul`: `C_η(g) = -N'(1) · ∑_α η(α)`.
* `TauCeti.HallAlgebra.greenCuspidal_mul_moebius_ofEnd_lsmul`:
  `C_η(g) μ(g) (|V| - 1) = ∑_α η(α) · |{h ∈ GL_k(V) : h z = z h}|` for every `z ∈ F` and every
  nonzero finite-dimensional `V`, by applying the generator case to `k(z)`.
* `TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius`: the torus identity
  `⟨C_η, B · μ⟩_m = 𝔼 z : Lˣ, conj (η (φ z)) · B(z ·)`.
* `TauCeti.HallAlgebra.rankInner_greenCuspidal_greenCuspidal`: the inner product of two Green's
  cuspidal functions, `⟨C_η, C_η'⟩_m = 𝔼 z : Lˣ, conj (η (φ z)) · Σ_{i < m} η' (φ z ^ |k| ^ i)`.
  The sum runs over all `m` Frobenius iterates, with repetitions.
* `TauCeti.HallAlgebra.rankInner_greenCuspidal_greenCuspidal_of_forall_minpoly_eq`: if `η'` is
  constant on conjugates over `k`, then `⟨C_η, C_η'⟩_m = m 𝔼 z : Lˣ, conj (η (φ z)) · η' (φ z)`.
* `TauCeti.HallAlgebra.rankInner_greenCuspidal_constOne`:
  `⟨C_η, 𝟙⟩_m = -𝔼 z : Lˣ, conj (η (φ z))`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* R. W. Carter, *Finite groups of Lie type: conjugacy classes and complex characters*, Wiley
  (1985), for the product of the Steinberg character with a cuspidal character.
* Adapted from `src/Lib/LocalGL/Green/CuspidalFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.moebius_and_greenCuspidal_lsmul`, `New.moebius_simClassOf_lsmul`,
  `New.mulMoebius_greenCuspidal_lsmul`, `New.card_GL_eq_prod` and
  `New.rankInner_greenCuspidal_mulMoebius`; the inner products with `C_η'` and with `𝟙` follow the
  first steps of `New.rankInner_greenTau` in `src/Lib/LocalGL/Green/TauFunctions.lean`.
-/

public section

open Module TauCeti.SimilarityClass ComplexConjugate Polynomial Lagrange Finset
open scoped IntermediateField
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-! ### Values at multiplication by a field generator -/

section Generator

variable [Finite k]

open scoped Classical in
/-- For a `g`-invariant subspace `U ≠ V`, the values `μ(g|_{V/W})` at the `g`-invariant subspaces
`W ⊇ U` add up to `0`: they are the values of `μ` at the quotients of `g|_{V/U}`, which add up to
`(𝟙 ∗ μ)(g|_{V/U}) = 1(g|_{V/U}) = 0`. -/
private theorem sum_moebius_invtQuot_ge_eq_zero (g : Module.End k V) [Fintype g.invtSubmodule]
    {U : g.invtSubmodule} (hU : U ≠ ⊤) :
    ∑ W with U ≤ W, moebius (ofEnd (g.invtQuot W.prop)) = 0 := by
  let q := g.invtQuot U.prop
  have := Fintype.ofFinite q.invtSubmodule
  have hp (x : V) : (U : Submodule k V).mkQ (g x) = q ((U : Submodule k V).mkQ x) :=
    (g.invtQuot_mk U.prop x).symm
  have key := LinearMap.sum_invtSubmodule_comap (g := g) (g' := q) _ hp
    fun W ↦ moebius (ofEnd (g.invtQuot W.prop))
  simp only [Submodule.ker_mkQ, Submodule.range_mkQ, le_top, Finset.filter_true] at key
  have h_ne : finrank k (V ⧸ (U : Submodule k V)) ≠ 0 := by
    have h_lt := Submodule.finrank_lt fun h ↦ hU (Subtype.ext h)
    have := Submodule.finrank_quotient_add_finrank (U : Submodule k V)
    omega
  have h_one := mul_ofEnd_eq_sum (g := q) constOne moebius
  rw [constOne_mul_moebius, one_apply, dim_ofEnd] at h_one
  simp only [h_ne, ↓reduceIte, constOne_apply, one_mul] at h_one
  rw [h_one]
  convert key using 1
  exact Finset.sum_congr rfl fun W _ ↦ by
    rw [ofEnd_invtQuot_comap _ hp (Submodule.mkQ_surjective _)]

variable {F : Type*} [Field F] [Algebra k F] [Module F V] [IsScalarTower k F V]
  {z : F}

omit [Finite k] in
/-- On a subspace `W` invariant under multiplication by a generator `z` of `F`, the eigenvalue sum
is `dim_F W` times the sum of `η` over the roots of the minimal polynomial of `z`. -/
private theorem eigenvalueSum_ofEnd_invtRestrict_lsmul (hz : Algebra.adjoin k {z} = ⊤)
    {K : Type*} [Field K] [Algebra k K] (η : K → ℂ) (W : (Algebra.lsmul k k V z).invtSubmodule) :
    eigenvalueSum K η (ofEnd ((Algebra.lsmul k k V z).invtRestrict W.prop)) =
      finrank F (invtSubmoduleLsmulOrderIso V hz W) *
        (((minpoly k z).aroots K).map η).sum := by
  set U := invtSubmoduleLsmulOrderIso V hz W
  have : Module.Finite k U :=
    .of_injective ((U.subtype).restrictScalars k) Subtype.val_injective
  have h : ofEnd ((Algebra.lsmul k k V z).invtRestrict W.prop) =
      ofEnd (Algebra.lsmul k k U z) :=
    ofEnd_eq_of_apply_eq ((LinearEquiv.ofEq _ _
        (restrictScalars_invtSubmoduleLsmulOrderIso hz W).symm).trans
          ((U.restrictScalarsEquiv k F V).restrictScalars k)) fun x ↦
      Subtype.ext (Module.End.coe_invtRestrict_apply _ x)
  rw [h, eigenvalueSum_ofEnd, charpoly_lsmul_eq_minpoly_pow hz, aroots_pow,
    Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

open scoped Classical in
/-- With `g` multiplication by a generator `z` of `F`, the polynomial `∑_W μ(g|_{V/W}) X ^ dim_F W`
over the `g`-invariant subspaces `W` vanishes at `|F| ^ j` for `j < dim_F V`: there
`(|F| ^ j) ^ dim_F W` counts the `j`-tuples of vectors of `W`, and each tuple contributes the sum of
`μ(g|_{V/W})` over the `W` containing its span, which is `0` as that span is not `V`. -/
private theorem eval_sum_monomial_moebius_eq_zero (hz : Algebra.adjoin k {z} = ⊤)
    [Fintype (Algebra.lsmul k k V z).invtSubmodule] {j : ℕ} (hj : j < finrank F V) :
    (∑ W : (Algebra.lsmul k k V z).invtSubmodule,
        monomial (finrank F (invtSubmoduleLsmulOrderIso V hz W))
          (moebius (ofEnd ((Algebra.lsmul k k V z).invtQuot W.prop)))).eval
      ((Nat.card F : ℂ) ^ j) = 0 := by
  set e := invtSubmoduleLsmulOrderIso V hz
  have : Module.Finite F V := .of_restrictScalars_finite k F V
  have : Finite V := Module.finite_of_finite k
  have := Fintype.ofFinite V
  have h_count (W : (Algebra.lsmul k k V z).invtSubmodule) :
      ((Nat.card F : ℂ) ^ j) ^ finrank F (e W) =
      ∑ v : Fin j → V, if Submodule.span F (Set.range v) ≤ e W then 1 else 0 := by
    simp_rw [Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]
    rw [Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_eq_nat_card,
      Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Module.natCard_eq_pow_finrank (K := F) (V := e W)]
    push_cast
    ring
  simp_rw [eval_finsetSum, eval_monomial, h_count, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  -- The span of `v` is an invariant subspace other than `V`.
  have hU : e.symm (Submodule.span F (Set.range v)) ≠ ⊤ := by
    intro h
    have h_top : Submodule.span F (Set.range v) = ⊤ := by
      rw [← e.apply_symm_apply (Submodule.span F _), h, e.map_top]
    have := finrank_le_of_span_eq_top h_top
    rw [Fintype.card_fin] at this
    omega
  rw [← sum_moebius_invtQuot_ge_eq_zero _ hU]
  exact Finset.sum_congr (Finset.filter_congr fun W _ ↦ e.symm_apply_le.symm) fun _ _ ↦ rfl

open scoped Classical in
/-- With `g` multiplication by a generator `z` of `F`, the polynomial `∑_W μ(g|_{V/W}) X ^ dim_F W`
over the `g`-invariant subspaces `W` is `N = ∏_{0 ≤ i < dim_F V} (X - |F| ^ i)`: both are monic of
degree `dim_F V`, and both vanish at `|F| ^ j` for `j < dim_F V`. -/
private theorem sum_monomial_moebius_eq_nodal (hz : Algebra.adjoin k {z} = ⊤)
    [Fintype (Algebra.lsmul k k V z).invtSubmodule] :
    ∑ W : (Algebra.lsmul k k V z).invtSubmodule,
        monomial (finrank F (invtSubmoduleLsmulOrderIso V hz W))
          (moebius (ofEnd ((Algebra.lsmul k k V z).invtQuot W.prop))) =
      nodal (range (finrank F V)) fun i ↦ (Nat.card F : ℂ) ^ i := by
  set e := invtSubmoduleLsmulOrderIso V hz
  set N : ℂ[X] := nodal (range (finrank F V)) fun i ↦ (Nat.card F : ℂ) ^ i
  have : Module.Finite F V := .of_restrictScalars_finite k F V
  set M : ℂ[X] := ∑ W : (Algebra.lsmul k k V z).invtSubmodule,
    monomial (finrank F (e W)) (moebius (ofEnd ((Algebra.lsmul k k V z).invtQuot W.prop))) with hM
  have h_lt (W : (Algebra.lsmul k k V z).invtSubmodule) (hW : W ≠ ⊤) :
      finrank F (e W) < finrank F V :=
    Submodule.finrank_lt fun h ↦ hW (e.injective (h.trans e.map_top.symm))
  have hN : N.natDegree = finrank F V := by simp [N, natDegree_nodal]
  -- In degrees `n ≥ dim_F V` only `W = V` contributes, with `μ(g|_{V/V}) = 1`.
  have h_coeff (n : ℕ) (hn : finrank F V ≤ n) : (N - M).coeff n = 0 := by
    rw [coeff_sub, hM, finsetSum_coeff, Fintype.sum_eq_single ⊤ fun W hW ↦
      coeff_monomial_of_ne _ ((h_lt W hW).trans_le hn).ne', e.map_top, finrank_top]
    have h_one : moebius (ofEnd ((Algebra.lsmul k k V z).invtQuot
        (⊤ : (Algebra.lsmul k k V z).invtSubmodule).prop)) = 1 := by
      refine moebius_eq_one_of_dim_eq_zero ?_
      rw [dim_ofEnd, Subtype.coe_top (Module.End.invtSubmodule.top_mem _)]
      exact finrank_zero_of_subsingleton
    rcases hn.eq_or_lt with rfl | hn
    · rw [coeff_monomial_same, h_one, ← hN, (nodal_monic : N.Monic).coeff_natDegree, sub_self]
    · rw [coeff_monomial_of_ne _ hn.ne', coeff_eq_zero_of_natDegree_lt (hN ▸ hn), sub_zero]
  -- `N` and the sum agree in degrees `≥ dim_F V` and at the `dim_F V` nodes `|F| ^ j`.
  have := finite_of_adjoin_singleton_eq_top hz
  have : Finite F := Module.finite_of_finite k
  have h_card : 1 < Nat.card F := Finite.one_lt_card
  refine (eq_of_degree_sub_lt_of_eval_index_eq (range (finrank F V))
    (v := fun i ↦ (Nat.card F : ℂ) ^ i) ?_ ?_ ?_).symm
  · intro i _ j _ h
    simp only at h
    have h_pow : Nat.card F ^ i = Nat.card F ^ j := by exact_mod_cast h
    exact Nat.pow_right_injective h_card h_pow
  · rw [Finset.card_range, degree_lt_iff_coeff_zero]
    exact h_coeff
  · intro j hj
    rw [eval_nodal_at_node hj, hM, eval_sum_monomial_moebius_eq_zero hz (mem_range.1 hj)]

/-- Let `z` generate the finite extension `F = k[z]`, and let `g` be multiplication by `z` on an
`F`-vector space `V`, viewed as a `k`-linear map. Then `μ(g) = N(0)` for
`N = ∏_{0 ≤ i < dim_F V} (X - |F| ^ i)`. -/
theorem moebius_ofEnd_lsmul (hz : Algebra.adjoin k {z} = ⊤) :
    moebius (ofEnd (Algebra.lsmul k k V z)) =
      (nodal (range (finrank F V)) fun i ↦ (Nat.card F : ℂ) ^ i).eval 0 := by
  classical
  have := Fintype.ofFinite (Algebra.lsmul k k V z).invtSubmodule
  have : Module.Finite F V := .of_restrictScalars_finite k F V
  -- `μ = 1 ∗ μ`; at `g` only `W = 0` contributes to both sides.
  rw [← sum_monomial_moebius_eq_nodal hz, eval_finsetSum, ← one_mul (moebius : HallAlgebra k),
    mul_ofEnd_eq_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have h_zero : finrank F (invtSubmoduleLsmulOrderIso V hz W) = 0 ↔
      finrank k (W : Submodule k V) = 0 := by
    simp only [Submodule.finrank_eq_zero, Submodule.eq_bot_iff,
      mem_invtSubmoduleLsmulOrderIso]
  simp only [one_apply, dim_ofEnd, eval_monomial, zero_pow_eq, h_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]

/-- The Möbius function at the identity of `V`: `μ(1) = (-1) ^ d |k| ^ binom(d, 2)` for
`d = dim_k V`. -/
@[simp]
theorem moebius_ofEnd_one :
    moebius (ofEnd (1 : End k V)) =
      (-1 : ℂ) ^ finrank k V * (Nat.card k : ℂ) ^ (finrank k V).choose 2 := by
  have hz : Algebra.adjoin k {(1 : k)} = ⊤ := eq_top_iff.2 fun x _ ↦ by
    have := (Algebra.adjoin k {(1 : k)}).smul_mem (one_mem _) x; simp_all
  have h := moebius_ofEnd_lsmul (V := V) hz
  rwa [(by ext; simp : Algebra.lsmul k k V (1 : k) = 1), eval_nodal_range_pow_at_zero] at h

/-- Let `z` generate the finite extension `F = k[z]`, and let `g` be multiplication by `z` on an
`F`-vector space `V`, viewed as a `k`-linear map. Then `C_η(g) = -N'(1) · ∑_α η(α)` for
`N = ∏_{0 ≤ i < dim_F V} (X - |F| ^ i)`, the sum over the roots `α` in `K` of the minimal
polynomial of `z`, with multiplicity. -/
theorem greenCuspidal_ofEnd_lsmul (hz : Algebra.adjoin k {z} = ⊤) {K : Type*} [Field K]
    [Algebra k K] (η : K → ℂ) :
    greenCuspidal K η (ofEnd (Algebra.lsmul k k V z)) =
      -(nodal (range (finrank F V)) fun i ↦ (Nat.card F : ℂ) ^ i).derivative.eval 1 *
        (((minpoly k z).aroots K).map η).sum := by
  classical
  have := Fintype.ofFinite (Algebra.lsmul k k V z).invtSubmodule
  -- `C_η = -(β_η ∗ μ)`, and `β_η(g|_W) = dim_F W · ∑_α η(α)`.
  rw [greenCuspidal_eq_neg_moebius_mul, neg_apply, mul_comm, mul_ofEnd_eq_sum,
    ← sum_monomial_moebius_eq_nodal hz, derivative_sum, eval_finsetSum, neg_mul, Finset.sum_mul]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun W _ ↦ ?_)
  rw [eigenvalueSum_ofEnd_invtRestrict_lsmul hz, derivative_monomial, eval_monomial, one_pow,
    mul_one]
  ring

/-- For `N = ∏_{0 ≤ i ≤ n} (X - Q ^ i)`:
`-N'(1) N(0) (Q ^ (n + 1) - 1) = Q ^ binom(n + 1, 2) ∏_{i ≤ n} (Q ^ (i + 1) - 1)`, which is the
order of `GL_{n+1}` over a field with `Q` elements. -/
private theorem neg_derivative_nodal_mul_eval_zero (Q : ℂ) (n : ℕ) :
    -(nodal (range (n + 1)) fun i ↦ Q ^ i).derivative.eval 1 *
        (nodal (range (n + 1)) fun i ↦ Q ^ i).eval 0 * (Q ^ (n + 1) - 1) =
      Q ^ (n + 1).choose 2 * ∏ i ∈ range (n + 1), (Q ^ (i + 1) - 1) := by
  have h_sq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [eval_derivative_nodal_range_pow_at_one, eval_nodal_range_pow_at_zero,
    prod_range_succ (fun i ↦ Q ^ (i + 1) - 1)]
  linear_combination Q ^ (n + 1).choose 2 * (∏ i ∈ range n, (Q ^ (i + 1) - 1)) *
    (Q ^ (n + 1) - 1) * h_sq

/-- `greenCuspidal_mul_moebius_ofEnd_lsmul` when `z` generates `F`: there the centraliser of `z`
is `GL_F(V)`, whose order is compared with the values of `C_η` and `μ` at multiplication by `z`. -/
private theorem greenCuspidal_mul_moebius_ofEnd_lsmul_of_adjoin_eq_top
    (hz : Algebra.adjoin k {z} = ⊤) [Nontrivial V] {K : Type*} [Field K] [Algebra k K]
    (η : K → ℂ) :
    greenCuspidal K η (ofEnd (Algebra.lsmul k k V z)) * moebius (ofEnd (Algebra.lsmul k k V z)) *
        (Nat.card V - 1 : ℕ) =
      (((minpoly k z).aroots K).map η).sum *
        Nat.card {h : V ≃ₗ[k] V // ∀ x, h (z • x) = z • h x} := by
  have : Module.Finite F V := .of_restrictScalars_finite k F V
  have := finite_of_adjoin_singleton_eq_top hz
  have : Finite F := Module.finite_of_finite k
  have := Fintype.ofFinite F
  obtain ⟨n, hn⟩ : ∃ n, finrank F V = n + 1 := Nat.exists_eq_add_one.2 finrank_pos
  -- The centraliser of `z` is `GL_F(V)`, of order
  -- `|F| ^ binom(n + 1, 2) ∏_{i ≤ n} (|F| ^ (i + 1) - 1)`.
  have h_card : Nat.card {h : V ≃ₗ[k] V // ∀ x, h (z • x) = z • h x} =
      Nat.card (GL (Fin (finrank F V)) F) :=
    Nat.card_congr ((linearEquivEquivCommuteGenerator V hz).symm.trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F V).symm.trans
        (Matrix.GeneralLinearGroup.toLin' (finBasis F V)).symm).toEquiv)
  rw [greenCuspidal_ofEnd_lsmul hz, moebius_ofEnd_lsmul hz, h_card, natCast_natCard_GL,
    Fintype.card_fin, Module.natCard_eq_pow_finrank (K := F) (V := V), hn,
    Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)]
  push_cast
  rw [← neg_derivative_nodal_mul_eval_zero]
  ring

/-- Let `z` be an element of a field `F`, and let `g` be multiplication by `z` on a nonzero
`F`-vector space `V`, viewed as a `k`-linear map. Then
`C_η(g) μ(g) (|V| - 1) = ∑_α η(α) · |{h ∈ GL_k(V) : h z = z h}|`, the sum over the roots `α` in
`K` of the minimal polynomial of `z`, with multiplicity. -/
theorem greenCuspidal_mul_moebius_ofEnd_lsmul [Nontrivial V] {K : Type*} [Field K] [Algebra k K]
    (η : K → ℂ) :
    greenCuspidal K η (ofEnd (Algebra.lsmul k k V z)) * moebius (ofEnd (Algebra.lsmul k k V z)) *
        (Nat.card V - 1 : ℕ) =
      (((minpoly k z).aroots K).map η).sum *
        Nat.card {h : V ≃ₗ[k] V // ∀ x, h (z • x) = z • h x} := by
  -- `z` acts faithfully on `V`, which is finite over `k`, so `z` is integral over `k`.
  have h_inj : Function.Injective (Algebra.lsmul k k V : F →ₐ[k] Module.End k V) := fun a b h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact smul_left_injective F hx (LinearMap.congr_fun h x)
  have hz : IsIntegral k z := (isIntegral_algHom_iff _ h_inj).1 (.of_finite k _)
  -- Apply the generator case to the field `k⟮z⟯` acting on `V`.
  have : IsScalarTower k k⟮z⟯ V := ⟨fun a b x ↦ smul_assoc a (b : F) x⟩
  have h := greenCuspidal_mul_moebius_ofEnd_lsmul_of_adjoin_eq_top (V := V)
    (IntermediateField.adjoin.powerBasis hz).adjoin_gen_eq_top η
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen] at h
  -- `AdjoinSimple.gen k z` acts on `V` as `z` does, so `h` is the claim.
  have h_smul (x : V) : IntermediateField.AdjoinSimple.gen k z • x = z • x := by
    rw [IntermediateField.smul_def, IntermediateField.AdjoinSimple.coe_gen]
  have h_lsmul : Algebra.lsmul k k V (IntermediateField.AdjoinSimple.gen k z) =
      Algebra.lsmul k k V z :=
    LinearMap.ext h_smul
  simp only [h_lsmul, h_smul] at h
  exact h

end Generator

/-! ### The torus identity -/

section Torus

variable [Finite k] {K : Type*} [Field K] [Algebra k K] (η : K → ℂ) {L : Type*} [Field L]
  [Finite L] [Algebra k L]

attribute [local instance low] Fintype.ofFinite

omit [Algebra k K] in
private instance : Finite (Module.End k L) := Module.finite_of_finite k

private instance : Finite (L ≃ₗ[k] L) :=
  .of_injective (fun e : L ≃ₗ[k] L ↦ (e : Module.End k L)) LinearEquiv.toLinearMap_injective

/-- At multiplication by `y` on `L`, `|Lˣ| C_η μ` is the sum of `η` over the roots in `K` of the
minimal polynomial of `y`, times the order of the centraliser of `y` in `GL_k(L)`; this is
`greenCuspidal_mul_moebius_ofEnd_lsmul` for `y` acting on `L`. -/
private theorem card_units_mul_greenCuspidal_mul_moebius_lmul (y : L) :
    Nat.card Lˣ * (greenCuspidal K η (ofEnd (Algebra.lmul k L y)) *
      moebius (ofEnd (Algebra.lmul k L y))) =
      (((minpoly k y).aroots K).map η).sum *
        Nat.card {h : L ≃ₗ[k] L // ∀ x, h (y * x) = y * h x} := by
  have h_lmul : Algebra.lmul k L y = Algebra.lsmul k k L y :=
    LinearMap.ext fun x ↦ (smul_eq_mul y x).symm
  have h_card := greenCuspidal_mul_moebius_ofEnd_lsmul (k := k) (V := L) (z := y) η
  simp only [← h_lmul, smul_eq_mul, ← Nat.card_units] at h_card
  rw [mul_comm]
  exact h_card

/-- Multiplication on `L` conjugated by `e`, as a `k`-algebra map `L → End_k(L)`. -/
private noncomputable def conjLmul (e : L ≃ₗ[k] L) : L →ₐ[k] Module.End k L :=
  (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k L)

omit [Finite k] in
private theorem conjLmul_apply (e : L ≃ₗ[k] L) (z : L) :
    conjLmul e z = e.conj (Algebra.lmul k L z) :=
  rfl

omit [Finite k] in
/-- If multiplication by `z` conjugated by `e` is multiplication by `y` conjugated by `a`, then `z`
is a root of the minimal polynomial of `y`. -/
private theorem aeval_minpoly_eq_zero_of_conjLmul_eq {y z : L} {e a : L ≃ₗ[k] L}
    (h : conjLmul e z = conjLmul a y) : aeval z (minpoly k y) = 0 := by
  have h0 : conjLmul e (aeval z (minpoly k y)) = 0 := by
    rw [← aeval_algHom_apply, h, aeval_algHom_apply, minpoly.aeval, map_zero]
  exact (conjLmul e).toRingHom.injective (h0.trans (map_zero _).symm)

open scoped Classical in
/-- `C_η · μ` on `GL_k(L)` is induced from the function `η ∘ φ` on the subgroup `Lˣ`. For an
arbitrary endomorphism `g` of `L`, `|Lˣ| C_η(g) μ(g)` is the sum over all `z ∈ L` of `η(φ z)` times
the number of `e ∈ GL_k(L)` that conjugate multiplication by `z` to `g`; only `z ∈ Lˣ` contribute
when `g` is invertible. -/
private theorem card_units_mul_greenCuspidal_mul_moebius (φ : L →ₐ[k] K) (g : Module.End k L) :
    Nat.card Lˣ * (greenCuspidal K η (ofEnd g) * moebius (ofEnd g)) =
      ∑ z : L, η (φ z) * Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g} := by
  rcases em' (∃ (a : L ≃ₗ[k] L) (y : L), conjLmul a y = g) with h | ⟨a, y, rfl⟩
  · -- Off the conjugates of multiplications both sides vanish.
    have : Fintype k := Fintype.ofFinite k
    have h_zero : greenCuspidal K η (ofEnd g) * moebius (ofEnd g) = 0 := by
      by_contra h_ne
      obtain ⟨hC, hμ⟩ := mul_ne_zero_iff.mp h_ne
      obtain ⟨P, j, hP, hg⟩ := (isCuspidal_greenCuspidal K η).exists_charpoly_eq_pow hC
      obtain ⟨e, y, he⟩ := (Module.End.isSemisimple_of_moebius_ne_zero g hμ).exists_conj_lmul_eq
        rfl hP hg
      exact h ⟨e, y, by
        rw [conjLmul_apply, LinearEquiv.conj_apply, ← he, LinearEquiv.conjAlgEquiv_apply,
          LinearMap.comp_assoc]⟩
    rw [h_zero, mul_zero]
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
    have : IsEmpty {e : L ≃ₗ[k] L // conjLmul e z = g} := ⟨fun e ↦ h ⟨e.val, z, e.property⟩⟩
    simp
  -- At `a (y ·) a⁻¹`, compare with the value at `y ·`, summing over the roots of `minpoly k y`.
  let : Algebra L K := φ.toAlgebra
  have h_nodup : ((minpoly k y).aroots L).Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable k y))
  have h_conj : ofEnd (conjLmul a y) = ofEnd (Algebra.lmul k L y) := by
    rw [conjLmul_apply, ofEnd_conj]
  rw [h_conj, card_units_mul_greenCuspidal_mul_moebius_lmul,
    ← (IsGalois.splits k y).map_aroots_algebraMap, Multiset.map_map,
    ← Finset.sum_mk _ h_nodup, Finset.sum_mul]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun z hz ↦ ?_) fun z hz ↦ ?_
  · -- If `z` is not a root of `minpoly k y`, no conjugate of `z ·` is `a (y ·) a⁻¹`.
    have : IsEmpty {e : L ≃ₗ[k] L // conjLmul e z = conjLmul a y} := ⟨fun e ↦ by
      refine (Finset.mem_sdiff.1 hz).2 ?_
      exact (mem_aroots.2 ⟨minpoly.ne_zero (.of_finite k y),
        aeval_minpoly_eq_zero_of_conjLmul_eq e.property⟩)⟩
    simp
  · -- If `c z = y` for `c ∈ Gal(L/k)`, then `e ↦ a e c` maps the centraliser of `y` onto the `e`
    -- with `e (z ·) e⁻¹ = a (y ·) a⁻¹`.
    obtain ⟨c, rfl⟩ : ∃ c : Gal(L/k), c z = y :=
      minpoly.exists_algEquiv_of_root (mem_aroots.1 hz).2
    let E : (L ≃ₗ[k] L) ≃ (L ≃ₗ[k] L) :=
      (Equiv.mulRight (c.toLinearEquiv : L ≃ₗ[k] L)).trans (Equiv.mulLeft a)
    rw [Function.comp_apply, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Nat.card_congr (E.subtypeEquiv fun h ↦ ?_)]
    have h_iff (v : L) : h (c z * v) = c z * h v ↔
        conjLmul (E h) z ((a * h) v) = conjLmul a (c z) ((a * h) v) := by
      simp [E, conjLmul_apply, LinearEquiv.conj_apply, LinearEquiv.mul_eq_trans]
    rw [LinearMap.ext_iff]
    exact (a * h).toEquiv.forall_congr h_iff

open scoped Classical in
/-- Summing `B` over `GL_k(L)` against the number of `e` conjugating multiplication by `z` to `g`
gives `|GL_k(L)| B(z ·)` for `z ≠ 0`, and `0` for `z = 0`. -/
private theorem sum_card_conjLmul_eq_mul (B : HallAlgebra k) (z : L) :
    ∑ g : (Module.End k L)ˣ, (Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g} : ℂ) *
        B (ofEnd (g : Module.End k L)) =
      if z = 0 then 0 else Nat.card (Module.End k L)ˣ * B (ofEnd (Algebra.lmul k L z)) := by
  split_ifs with hz
  · -- `conjLmul e 0 = 0` is not a unit, so no `e` conjugates multiplication by `0` to `g`.
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have : IsEmpty {e : L ≃ₗ[k] L // conjLmul e z = g} :=
      ⟨fun ⟨e, he⟩ ↦ g.ne_zero (by rw [← he, hz, map_zero])⟩
    simp
  -- For `z ≠ 0`, `conjLmul e z` is the unit `g₀ e`, and the sum runs over the fibres of `g₀`.
  let g₀ (e : L ≃ₗ[k] L) : (Module.End k L)ˣ := Units.map (conjLmul e) (Units.mk0 z hz)
  have hg₀ (e : L ≃ₗ[k] L) : (g₀ e : Module.End k L) = conjLmul e z := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0]
  have h_fiber (g : (Module.End k L)ˣ) :
      (Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g} : ℂ) * B (ofEnd (g : Module.End k L)) =
        ∑ e with g₀ e = g, B (ofEnd (g : Module.End k L)) := by
    rw [Finset.sum_const, nsmul_eq_mul,
      Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ by rw [← hg₀, Units.val_inj]),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl fun g _ ↦ h_fiber g, Finset.sum_fiberwise',
    Finset.sum_congr rfl fun e _ ↦ by rw [hg₀, conjLmul_apply, ofEnd_conj],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv k L).toEquiv]

variable [Fintype k] [DecidableEq k] in
/-- **The torus identity.** Let `L` be a finite extension of the finite field `k` and
`φ : L → K` a `k`-algebra map. For every `B` in the Hall algebra, the inner product in rank
`[L : k]` of Green's cuspidal function `C_η` with the pointwise product `B · μ` is the mean over
`z ∈ Lˣ` of `conj (η (φ z))` times `B` at multiplication by `z` on `L`. -/
theorem rankInner_greenCuspidal_fun_mul_moebius (φ : L →ₐ[k] K) (B : HallAlgebra k) :
    rankInner (finrank k L) (greenCuspidal K η) (fun c ↦ B c * moebius c) =
      𝔼 z : Lˣ, conj (η (φ z)) * B (ofEnd (Algebra.lmul k L z)) := by
  classical
  have h_card : (Nat.card Lˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_cardG : (Nat.card (Module.End k L)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  -- `conj (C_η g) · B g · μ g = conj (C_η g μ g) · B g`, and `C_η μ` is induced from `η ∘ φ`.
  have h_term (g : (Module.End k L)ˣ) :
      conj (greenCuspidal K η (ofEnd (g : Module.End k L))) *
          (B (ofEnd (g : Module.End k L)) * moebius (ofEnd (g : Module.End k L))) =
        (∑ z : L, conj (η (φ z)) *
          (Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g} * B (ofEnd (g : Module.End k L)))) /
            Nat.card Lˣ := by
    have h_sum : ∑ z : L, conj (η (φ z)) *
          (Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g} * B (ofEnd (g : Module.End k L))) =
        conj (∑ z : L, η (φ z) * Nat.card {e : L ≃ₗ[k] L // conjLmul e z = g}) *
          B (ofEnd (g : Module.End k L)) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [map_mul, map_natCast]
      ring
    rw [h_sum, ← card_units_mul_greenCuspidal_mul_moebius η φ g, map_mul, map_mul, map_natCast,
      conj_moebius]
    field_simp
  rw [rankInner_finrank_eq_expect, Finset.expect_congr rfl fun g _ ↦ h_term g]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_card_conjLmul_eq_mul, mul_ite, mul_zero]
  -- Only the units `z` contribute.
  have h_units : ∑ z : L, (if z = 0 then 0 else conj (η (φ z)) *
        (Nat.card (Module.End k L)ˣ * B (ofEnd (Algebra.lmul k L z)))) =
      Nat.card (Module.End k L)ˣ *
        ∑ u : Lˣ, conj (η (φ u)) * B (ofEnd (Algebra.lmul k L u)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.mul_sum,
      Finset.sum_subtype _ (p := fun z : L ↦ z ≠ 0) (fun z ↦ by simp) _,
      ← Fintype.sum_equiv unitsEquivNeZero _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [unitsEquivNeZero_apply_coe]
    ring
  rw [h_units, div_right_comm, mul_div_cancel_left₀ _ h_cardG]
  -- The two sums differ only in their `Fintype Lˣ` instances, one from `classical` and one from
  -- `Fintype.ofFinite`; `Fintype Lˣ` is a subsingleton.
  congr 2
  exact congrArg (@Finset.univ Lˣ) (Subsingleton.elim _ _)

variable [Fintype k] [DecidableEq k] in
/-- **The inner product of two Green's cuspidal functions.** Let `L` be a finite extension of the
finite field `k` of degree `m` and `φ : L → K` a `k`-algebra map. Then `⟨C_η, C_η'⟩_m` is the mean
over `z ∈ Lˣ` of `conj (η (φ z))` times the sum of `η'` over all `m` Frobenius iterates
`φ z ^ |k| ^ i`, `i < m`, of `φ z`, counted with repetitions. -/
theorem rankInner_greenCuspidal_greenCuspidal (φ : L →ₐ[k] K) (η' : K → ℂ) :
    rankInner (finrank k L) (greenCuspidal K η : HallAlgebra k) (greenCuspidal K η') =
      𝔼 z : Lˣ, conj (η (φ z)) *
        ∑ i ∈ Finset.range (finrank k L), η' (φ z ^ Nat.card k ^ i) := by
  let o : SimilarityClass k := ofEnd (0 : Module.End k (Fin 0 → k))
  have ho : o.dim = 0 := by simp [o]
  -- `C_η' = F ∗ 𝟙` for `F = β_η' · μ`, which vanishes in size `0`; by the Leibniz rule for the
  -- cuspidal `C_η`, only `⟨C_η, F⟩` remains, which is the torus identity for `B = β_η'`.
  rw [greenCuspidal_eq_mul_constOne K η' (F := fun c ↦ eigenvalueSum K η' c * moebius c)
      fun _ ↦ rfl, rankInner_mul_of_isCuspidal (isCuspidal_greenCuspidal K η)
      Module.finrank_pos.ne' _ _ ho]
  simp only [eigenvalueSum_eq_zero_of_dim_eq_zero K η' ho, constOne_apply, zero_mul, add_zero,
    mul_one]
  rw [rankInner_greenCuspidal_fun_mul_moebius η φ]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  -- The multiset of eigenvalues of multiplication by `z` consists of the `m` Frobenius iterates
  -- of `φ z`, with repetitions.
  have h_lmul : Algebra.lmul k L z = LinearMap.mulLeft k (z : L) :=
    LinearMap.ext fun v ↦ by simp
  rw [eigenvalueSum_ofEnd, h_lmul, φ.aroots_charpoly_mulLeft, Multiset.map_map,
    Finset.sum_eq_multiset_sum, Finset.range_val, Function.comp_def]

variable [Fintype k] [DecidableEq k] in
/-- Let `L` be a finite extension of the finite field `k` of degree `m` and `φ : L → K` a
`k`-algebra map. If `η'` is constant on conjugates over `k`, then `⟨C_η, C_η'⟩_m` is `m` times the
mean over `z ∈ Lˣ` of `conj (η (φ z)) η' (φ z)`. -/
theorem rankInner_greenCuspidal_greenCuspidal_of_forall_minpoly_eq (φ : L →ₐ[k] K) {η' : K → ℂ}
    (hη' : ∀ x y : K, minpoly k x = minpoly k y → η' x = η' y) :
    rankInner (finrank k L) (greenCuspidal K η : HallAlgebra k) (greenCuspidal K η') =
      finrank k L * 𝔼 z : Lˣ, conj (η (φ z)) * η' (φ z) := by
  rw [rankInner_greenCuspidal_greenCuspidal η φ, Finset.mul_expect]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  have h (i : ℕ) : η' (φ z ^ Nat.card k ^ i) = η' (φ z) := by
    rw [← apply_algHom_algEquiv_eq_of_forall_minpoly_eq hη' φ.injective
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ i),
      AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow,
      Nat.card_eq_fintype_card]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

variable [Fintype k] [DecidableEq k] in
/-- Let `L` be a finite extension of the finite field `k` of degree `m` and `φ : L → K` a
`k`-algebra map. The inner product of Green's cuspidal function `C_η` with the constant function
`𝟙` in rank `m` is minus the mean of `conj (η (φ z))` over `z ∈ Lˣ`. -/
theorem rankInner_greenCuspidal_constOne (φ : L →ₐ[k] K) :
    rankInner (finrank k L) (greenCuspidal K η : HallAlgebra k) constOne =
      -𝔼 z : Lˣ, conj (η (φ z)) := by
  let o : SimilarityClass k := ofEnd (0 : Module.End k (Fin 0 → k))
  have ho : o.dim = 0 := by simp [o]
  have hm : finrank k L ≠ 0 := Module.finrank_pos.ne'
  -- `μ ∗ 𝟙 = 1` lives in size `0`, so by the Leibniz rule `0 = ⟨C_η, μ⟩ + ⟨C_η, 𝟙⟩`, and
  -- `⟨C_η, μ⟩` is the torus identity for `B = 𝟙`.
  have h_leibniz := rankInner_mul_of_isCuspidal (isCuspidal_greenCuspidal K η) hm moebius
    constOne ho
  have h_torus := rankInner_greenCuspidal_fun_mul_moebius η φ constOne
  simp only [constOne_apply, one_mul, mul_one] at h_torus
  rw [moebius_mul_constOne, one_eq_rankPart] at h_leibniz
  simp only [rankInner_rankPart_right, hm, ↓reduceIte, constOne_apply,
    moebius_eq_one_of_dim_eq_zero ho, mul_one, one_mul] at h_leibniz
  rw [← h_torus]
  linear_combination -h_leibniz

end Torus

end TauCeti.HallAlgebra
