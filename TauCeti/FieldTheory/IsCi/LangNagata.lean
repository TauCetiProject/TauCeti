/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IsCi.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.Module.LinearMap.Polynomial
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The Lang–Nagata theorem: systems of forms over `C_i` fields

A field `F` is `C_i` when a single form of degree `d ≥ 1` in more than `dⁱ` variables has a nonzero
zero. The Lang–Nagata theorem upgrades this to systems: `r` forms of the same degree `d ≥ 1` in
more than `r dⁱ` variables have a common nonzero zero. This is what makes the `C_i` property pass to
algebraic extensions, where one form over an extension of degree `r` becomes `r` forms over `F`, and
to rational function fields in the Tsen–Lang theorem.

Over an algebraically closed field this is the dimension theorem. Otherwise `F` has *normic forms*:
anisotropic forms of degree `e` in `e` variables, for arbitrarily large `e`. The norm form of a
finite extension of degree `e ≥ 2` is one, and substituting it into itself gives others, of degree
`e²`, `e³`, and so on. Nagata's argument then substitutes the system, in disjoint sets of
variables, into blocks of `r` variables of a normic form. If the system had no common nonzero zero,
this would give an anisotropic form of degree `d e` in `N ⌊e / r⌋` variables, where `N` is the
number of variables of the system. Iterating `k` times multiplies the degree by `dᵏ` and, up to a
bounded loss from the integer parts, the number of variables by `(N / r)ᵏ`. Since `N / r > dⁱ`, for
a normic form of large degree and large `k` this violates the `C_i` bound.

## Main results

* `TauCeti.IsCi.card_le_pow_of_anisotropic`: over a `C_i` field, an anisotropic form of degree
  `d ≥ 1` has at most `dⁱ` variables.
* `TauCeti.exists_anisotropic_isHomogeneous_finrank`: a finite field extension `E/F` of degree `e`
  has an anisotropic form of degree `e` in `e` variables over `F`, its norm form.
* `TauCeti.exists_anisotropic_isHomogeneous_of_not_isAlgClosed`: a field that is not algebraically
  closed has normic forms of arbitrarily large degree (EKM, Lemma 97.1).
* `TauCeti.IsCi.exists_ne_zero_forall_eval_eq_zero`: the Lang–Nagata theorem (EKM, Theorem 97.2).
* `TauCeti.IsCi.of_isAlgebraic`: an algebraic extension of a `C_i` field is `C_i` (EKM,
  Corollary 97.5).

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  §97, Lemma 97.1, Theorem 97.2 and Corollary 97.5.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
* M. Nagata, *Note on a paper of Lang concerning quasi algebraic closure*, Mem. Coll. Sci. Univ.
  Kyoto Ser. A Math. **30** (1957), 237–241.
-/

public section

open MvPolynomial Module

namespace TauCeti

/-- **Norm forms are anisotropic.** Let `E` be a domain that is an algebra of finite dimension `e`
over a field `F`, such as a finite field extension or a division algebra. Then there is an
anisotropic form of degree `e` in `e` variables over `F`: the norm `N_{E/F}(∑ xₖ bₖ)` of the
generic element in a basis `b` of `E` over `F`. In infinite dimension `finrank F E = 0`, and the
statement holds trivially. -/
theorem exists_anisotropic_isHomogeneous_finrank (F E : Type*) [Field F] [Ring E] [IsDomain E]
    [Algebra F E] :
    ∃ φ : MvPolynomial (Fin (finrank F E)) F, φ.IsHomogeneous (finrank F E) ∧ φ.Anisotropic := by
  classical
  by_cases hfin : FiniteDimensional F E
  · let b := Module.finBasis F E
    refine ⟨LinearMap.detPoly (Algebra.lmul F E).toLinearMap b,
      LinearMap.isHomogeneous_detPoly _ _, anisotropic_iff.mpr fun c hc ↦ ?_⟩
    rw [LinearMap.eval_detPoly_eq_det] at hc
    have h0 : Algebra.norm F (b.equivFun.symm c) = 0 := by rwa [Algebra.norm_apply]
    rw [Algebra.norm_eq_zero_iff] at h0
    exact b.equivFun.symm.map_eq_zero_iff.mp h0
  · rw [finrank_of_not_finite hfin]
    exact ⟨1, isHomogeneous_one _ _, anisotropic_iff.mpr fun x _ ↦ Subsingleton.elim _ _⟩

variable {F : Type*} [Field F] {i : ℕ}

/-- Over a `C_i` field, an anisotropic form of degree `d ≥ 1` has at most `dⁱ` variables. -/
theorem IsCi.card_le_pow_of_anisotropic (hF : IsCi i F) {σ : Type*} [Fintype σ] {d : ℕ}
    (hd : 0 < d) {φ : MvPolynomial σ F} (hφ : φ.IsHomogeneous d) (ha : φ.Anisotropic) :
    Fintype.card σ ≤ d ^ i := by
  by_contra h
  obtain ⟨x, hx0, hx⟩ := hF.exists_ne_zero_eval_eq_zero hd hφ (not_le.mp h)
  exact hx0 (ha.eq_zero hx)

/-- **Nagata's substitution step.** Let `f` be a system of `r` forms of degree `d` in `N` variables
whose only common zero is the origin. From an anisotropic form of degree `D` in `M` variables,
substituting copies of the system into `⌊M / r⌋` disjoint blocks of `r` variables gives an
anisotropic form of degree `d D` in `⌊M / r⌋ N` variables. -/
private theorem exists_anisotropic_aeval_extend {σ ι : Type*} [Fintype σ] [Fintype ι] {d : ℕ}
    {f : ι → MvPolynomial σ F} (hf : ∀ j, (f j).IsHomogeneous d)
    (hz : ∀ x : σ → F, (∀ j, eval x (f j) = 0) → x = 0) {M D : ℕ}
    (h : ∃ φ : MvPolynomial (Fin M) F, φ.IsHomogeneous D ∧ φ.Anisotropic) :
    ∃ ψ : MvPolynomial (Fin (M / Fintype.card ι * Fintype.card σ)) F,
      ψ.IsHomogeneous (d * D) ∧ ψ.Anisotropic := by
  classical
  obtain ⟨φ, hφ, ha⟩ := h
  -- The blocks: `Fin (M / r) × ι` embeds into the variables `Fin M` of `φ`.
  let eι := (Equiv.prodCongr (Equiv.refl (Fin (M / Fintype.card ι))) (Fintype.equivFin ι)).trans
    finProdFinEquiv
  let g : Fin (M / Fintype.card ι) × ι → Fin M := Fin.castLE (Nat.div_mul_le_self _ _) ∘ eι
  have hg : g.Injective := (Fin.castLE_injective _).comp eι.injective
  let eσ := (Equiv.prodCongr (Equiv.refl (Fin (M / Fintype.card ι))) (Fintype.equivFin σ)).trans
    finProdFinEquiv
  refine ⟨rename eσ (aeval (Function.extend g (fun p ↦ rename (Prod.mk p.1) (f p.2)) 0) φ),
    (hφ.aeval _ fun t ↦ ?_).rename_isHomogeneous, by simpa using ha.aeval_extend hg hz⟩
  by_cases ht : ∃ p, g p = t
  · obtain ⟨p, rfl⟩ := ht
    rw [hg.extend_apply]
    exact (hf p.2).rename_isHomogeneous
  · rw [Function.extend_apply' _ _ _ ht]
    exact isHomogeneous_zero _ _ _

/-- **Normic forms.** A field that is not algebraically closed has anisotropic forms of degree `e`
in `e` variables for arbitrarily large `e` (EKM, Lemma 97.1). They are obtained from the norm form
of a finite extension of degree at least two by substituting it into itself. -/
theorem exists_anisotropic_isHomogeneous_of_not_isAlgClosed (hF : ¬IsAlgClosed F) (n : ℕ) :
    ∃ e, n ≤ e ∧ ∃ φ : MvPolynomial (Fin e) F, φ.IsHomogeneous e ∧ φ.Anisotropic := by
  -- As `F` is not algebraically closed, some irreducible polynomial has degree at least two.
  obtain ⟨p, hirr, hp⟩ : ∃ p : Polynomial F, Irreducible p ∧ 2 ≤ p.natDegree := by
    by_contra! h
    refine hF (IsAlgClosed.of_exists_root F fun p _ hirr ↦ Polynomial.exists_root_of_degree_eq_one
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr ?_))
    have := hirr.natDegree_pos
    have := h p hirr
    omega
  have : Fact (Irreducible p) := ⟨hirr⟩
  have := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hfin : finrank F (AdjoinRoot p) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  obtain ⟨φ₀, hφ₀, ha₀⟩ : ∃ φ : MvPolynomial (Fin p.natDegree) F,
      φ.IsHomogeneous p.natDegree ∧ φ.Anisotropic :=
    hfin ▸ exists_anisotropic_isHomogeneous_finrank F (AdjoinRoot p)
  -- Substituting `φ₀` into itself `k` times gives a normic form of degree `(deg p) ^ (k + 1)`.
  have hz : ∀ x : Fin p.natDegree → F, (∀ _ : Unit, eval x φ₀ = 0) → x = 0 :=
    fun x hx ↦ ha₀.eq_zero (hx ())
  have key (k : ℕ) : ∃ φ : MvPolynomial (Fin (p.natDegree ^ (k + 1))) F,
      φ.IsHomogeneous (p.natDegree ^ (k + 1)) ∧ φ.Anisotropic := by
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      exact ⟨φ₀, hφ₀, ha₀⟩
    | succ k ih =>
      have h := exists_anisotropic_aeval_extend (fun _ : Unit ↦ hφ₀) hz ih
      rwa [Fintype.card_unit, Nat.div_one, Fintype.card_fin, ← pow_succ, ← pow_succ'] at h
  refine ⟨p.natDegree ^ (n + 1), ?_, key n⟩
  calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    _ ≤ p.natDegree ^ n := Nat.pow_le_pow_left hp n
    _ ≤ p.natDegree ^ (n + 1) := Nat.pow_le_pow_right (by omega) n.le_succ

/-- The growth of the number of variables in Nagata's iteration. If `r q < N` with `r ≥ 1`,
then the sequence `M, ⌊M / r⌋ N, ⌊⌊M / r⌋ N / r⌋ N, …` grows faster than `D qᵏ` for every `D`,
once its starting value `M` is large enough. -/
private theorem exists_lt_iterate {r N q : ℕ} (hr : 0 < r) (h : r * q < N) :
    ∃ T, ∀ M, T ≤ M → ∀ D, ∃ k, D * q ^ k < (fun m ↦ m / r * N)^[k] M := by
  rcases q.eq_zero_or_pos with rfl | hq
  · -- For `q = 0` one step suffices.
    refine ⟨r, fun M hM D ↦ ⟨1, ?_⟩⟩
    rw [pow_one, mul_zero, Function.iterate_one]
    exact Nat.mul_pos (Nat.div_pos hM hr) (by simpa using h)
  -- With `a = N / r > q ≥ 1` and `C = N / (a - 1)`, the step `m ↦ ⌊m / r⌋ N` satisfies
  -- `m' - C ≥ a (m - C)`, so the `k`-th term exceeds `C + aᵏ (M - C)`.
  set a : ℝ := N / r with ha_def
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hqa : (q : ℝ) < a := by
    rw [ha_def, lt_div_iff₀ hr']
    exact_mod_cast (by linarith : q * r < N)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set C : ℝ := N / (a - 1)
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCa : C * (a - 1) = N := div_mul_cancel₀ _ (by linarith)
  refine ⟨⌊C⌋₊ + 1, fun M hM D ↦ ?_⟩
  have hMC : C < M := Nat.lt_of_floor_lt hM
  have hstep (m : ℕ) : a * m - N ≤ ((m / r * N : ℕ) : ℝ) := by
    have h1 : (m : ℝ) < (m / r : ℕ) * r + r := by exact_mod_cast Nat.lt_div_mul_add hr
    have h2 : a * m = m / r * N := by rw [ha_def]; field_simp
    rw [Nat.cast_mul, h2]
    have h3 : (m : ℝ) / r < (m / r : ℕ) + 1 := by rw [div_lt_iff₀ hr']; linarith
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hgrow (k : ℕ) : a ^ k * (M - C) ≤ ((fun m ↦ m / r * N)^[k] M : ℕ) - C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have ha0 : 0 ≤ a := by linarith
      nlinarith [hstep ((fun m ↦ m / r * N)^[k] M), mul_le_mul_of_nonneg_left ih ha0]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((D : ℝ) / (M - C))
    ((one_lt_div (by linarith)).mpr hqa)
  refine ⟨k, ?_⟩
  have hMC' : 0 < (M : ℝ) - C := by linarith
  have hqk : (0 : ℝ) < q ^ k := by positivity
  rw [div_lt_iff₀ hMC', div_pow, div_mul_eq_mul_div, lt_div_iff₀ hqk] at hk
  have hlt : (D * q ^ k : ℝ) < ((fun m ↦ m / r * N)^[k] M : ℕ) := by nlinarith [hgrow k]
  exact_mod_cast hlt

/-- **The Lang–Nagata theorem** (EKM, Theorem 97.2). Over a `C_i` field, `r` forms of the same
degree `d ≥ 1` in more than `r dⁱ` variables have a common nonzero zero. -/
theorem IsCi.exists_ne_zero_forall_eval_eq_zero (hF : IsCi i F) {σ ι : Type*} [Fintype σ]
    [Fintype ι] {d : ℕ} (hd : 0 < d) {f : ι → MvPolynomial σ F}
    (hf : ∀ j, (f j).IsHomogeneous d) (hσ : Fintype.card ι * d ^ i < Fintype.card σ) :
    ∃ x : σ → F, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  classical
  by_contra hne
  have hz : ∀ x : σ → F, (∀ j, eval x (f j) = 0) → x = 0 := fun x hx ↦ by
    by_contra hx0
    exact hne ⟨x, hx0, hx⟩
  by_cases hac : IsAlgClosed F
  · -- Over an algebraically closed field, this is the dimension theorem, as `r < N`.
    have hcard : (Finset.univ.image f).card < Nat.card σ := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_image_le.trans_lt (lt_of_le_of_lt ?_ hσ)
      simpa using Nat.le_mul_of_pos_right _ (pow_pos hd i)
    obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_aeval_eq_zero (K := F) hcard (by
      simpa using fun j ↦ (hf j).constantCoeff_eq_zero hd.ne')
    exact hx0 (hz x fun j ↦ by simpa using hx (f j) (by simp))
  rcases (Fintype.card ι).eq_zero_or_pos with hr | hr
  · -- Without equations, every nonzero vector is a common zero.
    have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hr
    exact one_ne_zero (hz 1 isEmptyElim)
  -- Iterate Nagata's step, starting from a normic form of large degree `e`.
  obtain ⟨T, hT⟩ := exists_lt_iterate hr hσ
  obtain ⟨e, he, φ, hφ, ha⟩ := exists_anisotropic_isHomogeneous_of_not_isAlgClosed hac (max T 1)
  have hiter (k : ℕ) : ∃ ψ : MvPolynomial
      (Fin ((fun m ↦ m / Fintype.card ι * Fintype.card σ)^[k] e)) F,
      ψ.IsHomogeneous (d ^ k * e) ∧ ψ.Anisotropic := by
    induction k with
    | zero => simpa using ⟨φ, hφ, ha⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact exists_anisotropic_aeval_extend hf hz ih
  obtain ⟨k, hk⟩ := hT e (le_of_max_le_left he) (e ^ i)
  obtain ⟨ψ, hψ, haψ⟩ := hiter k
  have hle := hF.card_le_pow_of_anisotropic
    (Nat.mul_pos (pow_pos hd k) (le_of_max_le_right he)) hψ haψ
  rw [Fintype.card_fin, mul_pow, ← pow_mul, mul_comm k i, pow_mul, mul_comm] at hle
  exact lt_irrefl _ (hk.trans_le hle)

/-- **Algebraic extensions of `C_i` fields are `C_i`** (EKM, Corollary 97.5). The coefficients of a
form over `E` lie in a finite subextension `K` of degree `m`. Writing each variable in a basis of
`K` over `F` turns one form of degree `d` in `N > dⁱ` variables into `m` forms of degree `d` over
`F` in `m N > m dⁱ` variables, and the Lang–Nagata theorem gives them a common nonzero zero. -/
theorem IsCi.of_isAlgebraic (hF : IsCi i F) (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] : IsCi i E := by
  classical
  refine isCi_iff.mpr fun N d f hd hf hN ↦ ?_
  -- The coefficients of `f` lie in a finite subextension `K`.
  let K := IntermediateField.adjoin F (f.coeffs : Set E)
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  obtain ⟨f₀, hf₀f⟩ : f ∈ Set.range (map (algebraMap K E)) :=
    mem_range_map_iff_coeffs_subset.mpr fun c hc ↦
      ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, rfl⟩
  have hf₀ := (hf₀f ▸ hf).of_map (algebraMap K E).injective
  -- Expand the variables in a basis `b` of `K`: the `l`-th coordinate of `f₀ (∑ₗ yₖₗ bₗ)` is a
  -- form `g l` of degree `d` in the variables `yₖₗ`.
  let b := Module.finBasis F K
  let G : MvPolynomial (Fin N × Fin (finrank F K)) K :=
    aeval (fun k ↦ ∑ l, C (b l) * X (k, l)) f₀
  have hG : G.IsHomogeneous d := by
    simpa using hf₀.aeval _ fun k ↦
      IsHomogeneous.sum _ _ _ fun l _ ↦ isHomogeneous_C_mul_X (b l) (k, l)
  let g (l : Fin (finrank F K)) : MvPolynomial (Fin N × Fin (finrank F K)) F :=
    AddMonoidAlgebra.map (b.coord l).toAddMonoidHom G
  have hg (l) : (g l).IsHomogeneous d := hG.addMonoidAlgebra_map _
  have hcard : Fintype.card (Fin (finrank F K)) * d ^ i <
      Fintype.card (Fin N × Fin (finrank F K)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm N]
    exact Nat.mul_lt_mul_of_pos_left hN finrank_pos
  obtain ⟨y, hy0, hy⟩ := hF.exists_ne_zero_forall_eval_eq_zero hd hg hcard
  -- The point `x` with coordinates `xₖ = ∑ₗ yₖₗ bₗ` is a nonzero zero of `f₀`.
  let x : Fin N → K := fun k ↦ ∑ l, y (k, l) • b l
  have hGx : eval (algebraMap F K ∘ y) G = eval x f₀ := by
    rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    refine congrArg (fun z ↦ eval z f₀) (funext fun k ↦ ?_)
    simp [x, Algebra.smul_def, mul_comm]
  have hx : eval x f₀ = 0 := by
    rw [← hGx, ← b.forall_coord_eq_zero_iff]
    intro l
    have h := eval_addMonoidAlgebra_map (b.coord l) G y
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h
    rw [← h]
    exact hy l
  refine ⟨algebraMap K E ∘ x, fun h0 ↦ hy0 ?_, by rw [← hf₀f, ← map_eval, hx, map_zero]⟩
  ext ⟨k, l⟩
  have hk : x k = 0 := (algebraMap K E).injective (by simpa using congrFun h0 k)
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun l ↦ y (k, l)) hk l

end TauCeti
