/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.BigOperators.Fin

/-!
# Changing coefficients as a semilinear map

For a ring homomorphism `f : R →+* S` of commutative semirings, changing the coefficients of the
polynomials in the variables `σ` along `f` with `MvPolynomial.map f` is additive and sends
`r • p` to `f r • map f p`, so it is an `f`-semilinear map
(`MvPolynomial.mapSemilinear`). Changing coefficients along `f` and then along `g` is changing them
along `g.comp f` (`MvPolynomial.map_comp_map`), so along any `h` with `g.comp f = h`
(`MvPolynomial.map_map_of_comp_eq`).

The polynomials with coefficients in the image of `ℕ` are the finite sums of monomials with
coefficient `1`, repetitions allowed (`MvPolynomial.exists_eq_sum_monomial_one_of_mem_range_map`);
over `ℤ` they are the polynomials with nonnegative coefficients
(`MvPolynomial.mem_range_map_natCast_iff`).

Evaluation at coefficient images simplifies to the coefficient image of evaluation, using
Mathlib's `MvPolynomial.eval₂_comp` in reverse.

An automorphism `e` of a `k`-algebra `L` acts on `MvPolynomial σ L` through
`AddMonoidAlgebra.mapAlgAut`; as a ring automorphism it is `MvPolynomial.map e`
(`MvPolynomial.toRingAut_mapAlgAut_apply`).

The value of `map τ p` for a `k`-algebra map `τ`, at a point with coordinates in `k`, is the image
under `τ` of the value of `p` (`MvPolynomial.eval_algebraMap_comp_map`).
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Evaluation at coefficient images is the coefficient image of evaluation.

This is Mathlib's `eval₂_comp` in reverse, with a lambda in place of function composition so
that `simp` can match the expression produced by `eval_map`. -/
@[simp]
theorem eval₂_hom_apply (q : R →+* S) (g : σ → R) (p : MvPolynomial σ R) :
    eval₂ q (fun i => q (g i)) p = q (eval g p) :=
  (eval₂_comp q g p).symm

/-- Changing the coefficients along `f` and then along `g` is changing them along `g.comp f`. -/
@[simp]
theorem map_comp_map {T : Type*} [CommSemiring T] (f : R →+* S) (g : S →+* T) :
    (map (σ := σ) g).comp (map f) = map (g.comp f) :=
  RingHom.ext (map_map f g)

/-- Changing the coefficients along `f` and then along `g` is changing them along `h`, for a
coefficient map `g` compatible with `f` and `h`. Typically `f` and `h` are the algebra maps from a
common ring `R` to `S` and `T`. -/
theorem map_map_of_comp_eq {T : Type*} [CommSemiring T] {f : R →+* S} {g : S →+* T}
    {h : R →+* T} (hfg : g.comp f = h) (p : MvPolynomial σ R) : map g (map f p) = map h p := by
  rw [map_map, hfg]

variable (σ) in
/-- `MvPolynomial.map f` on the polynomials in the variables `σ`, as an `f`-semilinear map. -/
noncomputable def mapSemilinear (f : R →+* S) : MvPolynomial σ R →ₛₗ[f] MvPolynomial σ S where
  toFun := map f
  map_add' := map_add _
  map_smul' r p := by simp [smul_eq_C_mul]

/-- The semilinear change of coefficients applies `MvPolynomial.map f`. -/
@[simp]
theorem mapSemilinear_apply (f : R →+* S) (p : MvPolynomial σ R) :
    mapSemilinear σ f p = map f p :=
  (rfl)

/-- **A polynomial with natural-number coefficients is a sum of monomials with coefficient
`1`**. -/
theorem exists_eq_sum_monomial_one_of_mem_range_map {p : MvPolynomial σ R}
    (hp : p ∈ Set.range (map (Nat.castRingHom R))) :
    ∃ (k : ℕ) (s : Fin k → σ →₀ ℕ), p = ∑ i, monomial (s i) 1 := by
  obtain ⟨q, rfl⟩ := hp
  induction q using induction_on' with
  | monomial u a => exact ⟨a, fun _ => u, by simp [smul_monomial]⟩
  | add q r hq hr =>
    obtain ⟨k, s, hs⟩ := hq
    obtain ⟨l, t, ht⟩ := hr
    exact ⟨k + l, Fin.append s t, by simp [Fin.sum_univ_add, hs, ht]⟩

/-- **An integer polynomial has natural-number coefficients exactly when all of its coefficients
are nonnegative.** -/
theorem mem_range_map_natCast_iff {p : MvPolynomial σ ℤ} :
    p ∈ Set.range (map (Nat.castRingHom ℤ)) ↔ ∀ m, 0 ≤ p.coeff m := by
  rw [mem_range_map_iff_coeffs_subset]
  refine ⟨fun hp m => ?_, fun hp c hc => ?_⟩
  · by_cases hm : p.coeff m = 0
    · rw [hm]
    · obtain ⟨n, hn⟩ := hp (coeff_mem_coeffs m hm)
      rw [← hn]
      exact Int.natCast_nonneg n
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨(p.coeff m).toNat, Int.toNat_of_nonneg (hp m)⟩

/-- An automorphism `e` of a `k`-algebra `L`, acting on the coefficients through
`AddMonoidAlgebra.mapAlgAut`, is the ring automorphism `MvPolynomial.map e`. -/
theorem toRingAut_mapAlgAut_apply {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    (e : L ≃ₐ[k] L) (p : MvPolynomial σ L) :
    (MulSemiringAction.toRingAut (MvPolynomial σ L ≃ₐ[k] MvPolynomial σ L) _).comp
      (AddMonoidAlgebra.mapAlgAut k (σ →₀ ℕ)) e p = map (e.toRingEquiv : L →+* L) p := by
  rw [MonoidHom.comp_apply, MulSemiringAction.toRingAut_apply,
    MulSemiringAction.toRingEquiv_apply_apply, AddMonoidAlgebra.mapAlgAut_apply, AlgEquiv.smul_def]
  -- This step unfolds a definition: `MvPolynomial.mapAlgEquiv σ e` is defined as
  -- `AddMonoidAlgebra.mapAlgEquiv _ _ e`, so the goal is `mapAlgEquiv_apply` after `change`.
  change MvPolynomial.mapAlgEquiv σ e p = _
  exact mapAlgEquiv_apply σ e p

/-- The value of `map τ p` for a `k`-algebra map `τ : K → L`, at a point of `k^σ`, is the image
under `τ` of the value of `p` there. For an automorphism `τ` of `K`, this says that the value of a
conjugate of `p` at a `k`-point is the conjugate of the value. -/
theorem eval_algebraMap_comp_map {k K L F : Type*} [CommSemiring k] [CommSemiring K]
    [CommSemiring L] [Algebra k K] [Algebra k L] [FunLike F K L] [AlgHomClass F k K L] (τ : F)
    (p : MvPolynomial σ K) (x : σ → k) :
    eval (algebraMap k L ∘ x) (map (τ : K →+* L) p) = τ (eval (algebraMap k K ∘ x) p) := by
  have hx : algebraMap k L ∘ x = fun i ↦ (τ : K →+* L) (algebraMap k K (x i)) :=
    funext fun _ ↦ (AlgHomClass.commutes τ _).symm
  rw [eval_map, hx, eval₂_hom_apply, RingHom.coe_coe]
  rfl

end MvPolynomial
