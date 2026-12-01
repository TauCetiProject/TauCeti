/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import TauCeti.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Hasse derivatives of `q`-th powers, and evaluation, over a finite field

Over a finite field `K` with `q` elements, the Hasse derivatives of `f ^ q` vanish at every
order not divisible by `q` (`Polynomial.hasseDeriv_pow_natCard_eq_zero` with `q = Nat.card K`,
and `Polynomial.hasseDeriv_pow_card_eq_zero` with `q = Fintype.card K`). The `Nat.card` form
also holds over an infinite field, where `Nat.card K = 0`. In particular they vanish
at every order `k` with `0 < k < q`, since `Nat.not_dvd_of_pos_of_lt` shows that `q` does not
divide such a `k`. Mathlib's `FiniteField.card'` writes `q` as a power of the characteristic, which
reduces the claim to `Polynomial.hasseDeriv_pow_expChar_pow_eq_zero`. Consequently a Hasse
derivative of order `k < q` commutes with multiplication by a `q`-th power
(`Polynomial.hasseDeriv_mul_pow_natCard`).

The polynomial `X ^ q ^ n - X` is separable for `n ≠ 0` over any commutative ring with `q`
elements (`Polynomial.separable_X_pow_card_pow_sub_X`).

Over a finite field with `q` elements, `(X - a) ^ q = X ^ q - a` (`Polynomial.X_sub_C_pow_natCard`),
so `(X - a) ^ q` divides `A(X, X ^ q) - A(X, a)` for `A ∈ K[X][Y]`
(`Polynomial.X_sub_C_pow_natCard_dvd_eval_sub_eval`). In particular `f ^ q ≡ f(a)` modulo
`(X - a) ^ q` for `f ∈ K[X]` (`Polynomial.X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval`).

For multivariate polynomials over a field `K` (finite or infinite) in any universe-independent
index type `σ`, evaluation `MvPolynomial.evalₗ K σ` is injective on
`MvPolynomial.restrictDegree σ K (Nat.card K - 1)` (`TauCeti.ker_evalₗ_restrictDegree_eq_bot`),
and every subspace `W` of it contains a polynomial vanishing outside a prescribed finset `S` whose
support in `S` has size at least `Module.finrank K W - #Sᶜ`
(`TauCeti.exists_eval_eq_zero_and_finrank_sub_le_card_filter`).
-/

public section

namespace Polynomial

/-- `X ^ q ^ n - X` is separable over a commutative ring with `q` elements, for `n ≠ 0`: its
derivative is `q ^ n X ^ (q ^ n - 1) - 1 = -1` (Mathlib's `galois_poly_separable`). Over an
infinite ring, where `Nat.card R = 0`, the polynomial is `1 - X`, also separable. -/
theorem separable_X_pow_card_pow_sub_X {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (X ^ Nat.card R ^ n - X : R[X]).Separable := by
  refine galois_poly_separable (ringChar R) _ (dvd_pow ?_ hn)
  rw [← CharP.cast_eq_zero_iff R, ← nsmul_one, card_nsmul_eq_zero']

variable {K : Type*} [Field K]

/-- Over a finite field with `q = Nat.card K` elements, the Hasse derivatives of `f ^ q` vanish at
every order `k` not divisible by `q`, for instance at every `k` with `0 < k < q`. The statement also
holds over an infinite field, where `Nat.card K = 0`, `k ≠ 0` and `f ^ 0 = 1`. -/
@[simp]
theorem hasseDeriv_pow_natCard_eq_zero {k : ℕ} (hk : ¬Nat.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Nat.card K) = 0 := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
    obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card, hcard] at hk ⊢
    exact hasseDeriv_pow_expChar_pow_eq_zero hk f
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hk
    rw [Nat.card_eq_zero_of_infinite, pow_zero, hasseDeriv_apply_one k (Nat.pos_of_ne_zero hk)]

/-- Over a finite field with `q = Nat.card K` elements, a Hasse derivative of order `k < q`
commutes with multiplication by a `q`-th power. -/
@[simp]
theorem hasseDeriv_mul_pow_natCard {k : ℕ} (hk : k < Nat.card K) (f g : K[X]) :
    hasseDeriv k (f * g ^ Nat.card K) = hasseDeriv k f * g ^ Nat.card K := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  -- Mathlib's `FiniteField.card'` writes `q` as a power `p ^ n` of the characteristic.
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have hq : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  -- `g ^ q` is the expansion of `g` by `q = p ^ n`, which `hasseDeriv_expand_mul` pulls out.
  have hg : g ^ Nat.card K = expand K (p ^ (n : ℕ)) g := by
    rw [← hq, Nat.card_eq_fintype_card, FiniteField.Polynomial.expand_card]
  rw [hq] at hk
  simpa only [hg, mul_comm] using hasseDeriv_expand_mul hk g f

/-- Over a finite field with `q = Fintype.card K` elements, the Hasse derivatives of `f ^ q` vanish
at every order `k` not divisible by `q`, for instance at every `k` with `0 < k < q`. -/
@[simp]
theorem hasseDeriv_pow_card_eq_zero [Fintype K] {k : ℕ} (hk : ¬Fintype.card K ∣ k) (f : K[X]) :
    hasseDeriv k (f ^ Fintype.card K) = 0 := by
  rw [← Nat.card_eq_fintype_card] at hk ⊢
  exact hasseDeriv_pow_natCard_eq_zero hk f

/-- Over a finite field with `q` elements, `(X - a) ^ q = X ^ q - a`. -/
theorem X_sub_C_pow_natCard [Finite K] (a : K) :
    (X - C a) ^ Nat.card K = X ^ Nat.card K - C a := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, map_sub, expand_X, expand_C]

/-- Over a finite field with `q` elements, `(X - a) ^ q` divides `A(X, X ^ q) - A(X, a)` for every
`A ∈ K[X][Y]`. Over an infinite field `Nat.card K = 0`, and the statement is `1 ∣ _`. -/
theorem X_sub_C_pow_natCard_dvd_eval_sub_eval (a : K) (A : K[X][X]) :
    (X - C a) ^ Nat.card K ∣ A.eval (X ^ Nat.card K) - A.eval (C a) := by
  cases finite_or_infinite K with
  | inl _ =>
    rw [X_sub_C_pow_natCard]
    exact sub_dvd_eval_sub _ _ _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

/-- Over a finite field with `q` elements, `f ^ q ≡ f(a)` modulo `(X - a) ^ q` for every
`f ∈ K[X]`: `f ^ q = f(X ^ q)` with the coefficients of `f` fixed, so this is
`X_sub_C_pow_natCard_dvd_eval_sub_eval` for `f` read in `K[X][Y]`. Over an infinite field
`Nat.card K = 0`, and the statement is `1 ∣ _`. -/
theorem X_sub_C_pow_natCard_dvd_pow_natCard_sub_C_eval (a : K) (f : K[X]) :
    (X - C a) ^ Nat.card K ∣ f ^ Nat.card K - C (f.eval a) := by
  cases finite_or_infinite K with
  | inl _ =>
    have := Fintype.ofFinite K
    have h : f ^ Nat.card K = (f.map C).eval (X ^ Nat.card K) := by
      rw [eval_map, Nat.card_eq_fintype_card, ← FiniteField.Polynomial.expand_card, coe_expand]
    rw [h, ← eval₂_at_apply, ← eval_map]
    exact X_sub_C_pow_natCard_dvd_eval_sub_eval a _
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite, pow_zero]
    exact one_dvd _

end Polynomial

namespace TauCeti

open MvPolynomial

private lemma ker_evalₗ_restrictDegree_eq_bot_of_finite {σ K : Type*} [Field K] [Finite K]
    [Finite σ] :
    LinearMap.ker ((evalₗ K σ).comp (restrictDegree σ K (Nat.card K - 1)).subtype) = ⊥ := by
  classical
  cases nonempty_fintype K
  cases nonempty_fintype σ
  have hq : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  let R' := restrictDegree σ K (Nat.card K - 1)
  have hrange : LinearMap.range ((evalₗ K σ).comp R'.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    simpa [R', hq] using map_restrict_dom_evalₗ K σ
  have hfin : Module.finrank K R' = Module.finrank K ((σ → K) → K) := by
    let S : Set (σ →₀ ℕ) := {s | ∀ i, s i ≤ Nat.card K - 1}
    have hSfin : S.Finite :=
      ((Set.Finite.pi' fun _ => Set.finite_le_nat (Nat.card K - 1)).preimage
        DFunLike.coe_injective.injOn).subset fun _ hs i => hs i
    let := hSfin.fintype
    have hR : R' = restrictSupport K S := rfl
    rw [hR, finrank_restrictSupport, Module.finrank_fintype_fun_eq_card, Nat.card_coe_set_eq]
    have hcard_pos : 0 < Fintype.card K := Fintype.card_pos
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s => ?_).trans
      ((Equiv.subtypePiEquivPi (p := fun (_ : σ) (k : ℕ) => k ≤ Fintype.card K - 1)).trans
        (Equiv.arrowCongr (Equiv.refl _)
          ((Equiv.subtypeEquivRight fun k => by omega).trans
            (Fin.equivSubtype.symm.trans (Fintype.equivFin K).symm))))
    simp [S]
  exact (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin).mpr hrange

/-- Evaluation `MvPolynomial.evalₗ K σ` is injective on `restrictDegree σ K (Nat.card K - 1)`
for every field `K` and every index type `σ`, without requiring `σ` and `K` to share a universe.
Over an infinite field `Nat.card K = 0` and `restrictDegree σ K 0` consists only of constants. -/
@[simp]
theorem ker_evalₗ_restrictDegree_eq_bot {σ K : Type*} [Field K] :
    LinearMap.ker ((evalₗ K σ).comp (restrictDegree σ K (Nat.card K - 1)).subtype) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro ⟨p, hp⟩ hker
  have heval : ∀ v : σ → K, eval v p = 0 := fun v => congr_fun (LinearMap.mem_ker.mp hker) v
  cases finite_or_infinite K with
  | inl _ =>
    obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
    have hq_mem : q ∈ restrictDegree p.vars K (Nat.card K - 1) := by
      rw [mem_restrictDegree] at hp ⊢
      intro μ hμ i
      have hcoeff : (rename Subtype.val q).coeff (μ.mapDomain Subtype.val) = q.coeff μ :=
        coeff_rename_mapDomain _ Subtype.val_injective q μ
      rw [hq] at hcoeff
      have hm : μ.mapDomain Subtype.val ∈ p.support := by
        rw [mem_support_iff, hcoeff]
        exact mem_support_iff.mp hμ
      have hi := hp _ hm i.val
      simpa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using hi
    have hq_ker : (⟨q, hq_mem⟩ : restrictDegree p.vars K (Nat.card K - 1)) ∈
        LinearMap.ker ((evalₗ K p.vars).comp
          (restrictDegree p.vars K (Nat.card K - 1)).subtype) := by
      rw [LinearMap.mem_ker]; ext w
      have hvw : eval (fun i : σ => if hi : i ∈ p.vars then w ⟨i, hi⟩ else 0)
          (rename Subtype.val q) = eval w q := by
        rw [eval_rename]
        exact congrArg (fun x => eval x q) (funext fun i => by simp [i.prop])
      rw [hq] at hvw
      simpa [← hvw] using heval (fun i : σ => if hi : i ∈ p.vars then w ⟨i, hi⟩ else 0)
    rw [ker_evalₗ_restrictDegree_eq_bot_of_finite, Submodule.mem_bot] at hq_ker
    have hq0 : q = 0 := congrArg Subtype.val hq_ker
    suffices p = 0 from Subtype.ext this
    rw [← hq, hq0, map_zero]
  | inr _ =>
    have hC := p.eq_C_of_mem_restrictDegree_zero (by simpa [Nat.card_eq_zero_of_infinite] using hp)
    have hc0 : p.coeff 0 = 0 := by
      have h0 := heval 0
      rw [hC, eval_C] at h0
      exact h0
    suffices p = 0 from Subtype.ext this
    rw [hC, hc0, map_zero]

/-- In any subspace `W ≤ restrictDegree κ K (Nat.card K - 1)` over a finite field `K`, there
exists `P ∈ W` vanishing outside a prescribed finset `S` whose nonvanishing support on `S` has
cardinality at least `Module.finrank K W - #Sᶜ`. -/
theorem exists_eval_eq_zero_and_finrank_sub_le_card_filter {K κ : Type*} [Field K] [Fintype K]
    [Fintype κ] [DecidableEq κ] [DecidableEq K] {W : Submodule K (MvPolynomial κ K)}
    (hW : W ≤ restrictDegree κ K (Nat.card K - 1)) (S : Finset (κ → K)) :
    ∃ P ∈ W, (∀ x ∉ S, eval x P = 0) ∧
      Module.finrank K W - Sᶜ.card ≤ (S.filter fun x => eval x P ≠ 0).card := by
  classical
  let evalW : W →ₗ[K] ((κ → K) → K) :=
    ((evalₗ K κ).comp (restrictDegree κ K (Nat.card K - 1)).subtype).comp
      (Submodule.inclusion hW)
  have hevalW_inj : Function.Injective evalW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_evalₗ_restrictDegree_eq_bot,
      Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Submodule.inclusion_injective hW
  have : Module.Finite K W := Module.Finite.of_injective evalW hevalW_inj
  let ψ : W →ₗ[K] (↥Sᶜ → K) :=
    { toFun := fun P x => eval x.val P.val
      map_add' := fun P₁ P₂ => by ext x; simp
      map_smul' := fun c P => by ext x; simp }
  have hker_dim : Module.finrank K W - Sᶜ.card ≤ Module.finrank K (LinearMap.ker ψ) := by
    have hsum_dim := ψ.finrank_range_add_finrank_ker
    have hrng : Module.finrank K (LinearMap.range ψ) ≤ Sᶜ.card :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    omega
  obtain ⟨f, hfU, hfsupp⟩ :=
    Submodule.exists_finrank_le_card_filter_ne_zero ((LinearMap.ker ψ).map evalW)
  obtain ⟨P, hPker, rfl⟩ := Submodule.mem_map.mp hfU
  have hvan_out : ∀ x ∉ S, eval x P.val = 0 := fun x hx =>
    congr_fun (LinearMap.mem_ker.mp hPker) ⟨x, Finset.mem_compl.mpr hx⟩
  have hcard_eq : (Finset.univ.filter fun x : κ → K => evalW P x ≠ 0).card ≤
      (S.filter fun x => eval x P.val ≠ 0).card := by
    refine Finset.card_le_card fun x hx => Finset.mem_filter.mpr ?_
    have hxne : eval x P.val ≠ 0 := (Finset.mem_filter.mp hx).2
    exact ⟨by_contra fun h => hxne (hvan_out x h), hxne⟩
  have hU_dim := (Submodule.equivMapOfInjective evalW hevalW_inj (LinearMap.ker ψ)).finrank_eq
  refine ⟨P.val, P.prop, hvan_out, hker_dim.trans ?_⟩
  rw [hU_dim]
  exact hfsupp.trans hcard_eq

end TauCeti
