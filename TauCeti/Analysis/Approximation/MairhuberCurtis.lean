/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Approximation.HaarSpace

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Instances.Matrix

/-!
# The Mairhuber–Curtis theorem

A Haar space of dimension `N ≥ 2` exists only on spaces that are essentially one-dimensional:
if `N` distinct points of `K` can be moved continuously, staying distinct, into an odd permutation
of themselves, then `C(K, ℝ)` has no Haar space of dimension `N`. The collocation determinant
of a basis is a continuous function of the points, it changes sign under the permutation, and so
it vanishes at some configuration of distinct points.

## Main results

* `TauCeti.not_isHaarSpace_of_continuous_perm`: the exchange argument. If a continuous family
  `γ t` of injective configurations of `N` points of `K`, over a preconnected parameter space,
  contains a configuration and its composition with an odd permutation, then no subspace of
  `C(K, ℝ)` is a Haar space of dimension `N`.
* `TauCeti.not_isHaarSpace_of_continuous_injective_prod`: a space into which the plane `ℝ × ℝ`
  injects continuously carries no Haar space of dimension `N ≥ 2`.
* `TauCeti.not_isHaarSpace_of_one_lt_rank`: a subset with an interior point of a real topological
  vector space of dimension at least `2` carries no Haar space of dimension `N ≥ 2`.
* `TauCeti.not_isHaarSpace_of_interior_nonempty`, the **Mairhuber–Curtis theorem**: a subset of
  `ℝᵈ`, `d ≥ 2`, with an interior point carries no Haar space of dimension `N ≥ 2`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorem 2.3,
  p. 19.
* J. C. Mairhuber, *On Haar's theorem concerning Chebychev approximation problems having unique
  solutions*, Proc. Amer. Math. Soc. 7 (1956), 609–615.
-/

public section

noncomputable section

open Module Set

namespace TauCeti

variable {K : Type*} [TopologicalSpace K]

/-- **The exchange argument.** Let `γ t`, for `t` in a preconnected space, be a continuous family
of configurations of `N` distinct points of `K`. If one configuration of the family is another one
composed with an odd permutation, then no subspace of `C(K, ℝ)` is a Haar space of dimension
`N`. -/
theorem not_isHaarSpace_of_continuous_perm {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {N : ℕ} {γ : T → Fin N → K} (hγ : ∀ k, Continuous fun t ↦ γ t k)
    (hinj : ∀ t, Function.Injective (γ t)) {σ : Equiv.Perm (Fin N)}
    (hσ : Equiv.Perm.sign σ = -1) {t₀ t₁ : T} (h : γ t₁ = γ t₀ ∘ σ)
    (V : Submodule ℝ C(K, ℝ)) : ¬ IsHaarSpace V N := by
  intro hV
  let b : Basis (Fin N) ℝ V := (Pi.basisFun ℝ (Fin N)).map
    (LinearEquiv.ofBijective _ (isHaarSpace_iff_bijective.1 hV (γ t₀) (hinj t₀))).symm
  let M : T → Matrix (Fin N) (Fin N) ℝ := fun t ↦
    Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (γ t i)
  have hdet (t : T) : (M t).det ≠ 0 := (isHaarSpace_iff_det_ne_zero V b).1 hV (γ t) (hinj t)
  have hcont : Continuous fun t ↦ (M t).det :=
    (continuous_matrix fun i j ↦ (ContinuousMap.continuous _).comp (hγ i)).matrix_det
  -- the odd permutation of the rows changes the sign of the determinant
  have hM : M t₁ = (M t₀).submatrix σ id := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.submatrix_apply, id_eq, h, Function.comp_apply]
  have hneg : (M t₁).det = -(M t₀).det := by
    rw [hM, Matrix.det_permute, hσ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t ↦ (M t).det := by
    rcases le_total (M t₀).det 0 with h0 | h0
    · exact intermediate_value_univ t₀ t₁ hcont ⟨h0, by rw [hneg]; exact neg_nonneg.2 h0⟩
    · exact intermediate_value_univ t₁ t₀ hcont ⟨by rw [hneg]; exact neg_nonpos.2 h0, h0⟩
  exact hdet t ht

/-- A configuration of `n + 2` points of the plane depending on a real parameter `t`: the first
two points move along the two arcs of the parabolas `y = ± (1 - x ^ 2) / 4` between `(1, 0)` and
`(-1, 0)`, in opposite directions, and the others rest at `(0, 1), (0, 2), …`. -/
private def exchangeConfig (n : ℕ) (t : ℝ) : Fin (n + 2) → ℝ × ℝ :=
  Fin.cons (1 - 2 * t, t * (1 - t))
    (Fin.cons (2 * t - 1, -(t * (1 - t))) fun k ↦ (0, (k : ℝ) + 1))

/-- The points of `exchangeConfig n t` are distinct, for every `t`. -/
private theorem exchangeConfig_injective (n : ℕ) (t : ℝ) :
    Function.Injective (exchangeConfig n t) := by
  rw [exchangeConfig, Fin.cons_injective_iff, Fin.cons_injective_iff, Fin.range_cons]
  refine ⟨?_, ?_, fun a b hab ↦ Fin.ext ?_⟩
  · rintro (h | ⟨k, h⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : t = 1 / 2 := by linarith
      norm_num at h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : t = 1 / 2 := by linarith
      have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      linarith [hk, h2]
  · rintro ⟨k, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : t = 1 / 2 := by linarith
    have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    linarith [hk, h2]
  · exact_mod_cast add_left_injective (1 : ℝ) (Prod.mk.inj hab).2

/-- The points of `exchangeConfig n t` depend continuously on `t`. -/
private theorem continuous_exchangeConfig (n : ℕ) (k : Fin (n + 2)) :
    Continuous fun t ↦ exchangeConfig n t k := by
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun k ↦ ?_) k) k <;>
    simp only [exchangeConfig, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- From `t = 0` to `t = 1` the first two points of `exchangeConfig n t` are exchanged. -/
private theorem exchangeConfig_one (n : ℕ) :
    exchangeConfig n 1 = exchangeConfig n 0 ∘ Equiv.swap 0 1 := by
  funext k
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun k ↦ ?_) k) k
  · norm_num [exchangeConfig]
  · norm_num [exchangeConfig]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (by simp [Fin.ext_iff])]
    simp only [exchangeConfig, Fin.cons_succ]

/-- A space into which the plane `ℝ × ℝ` injects continuously carries no Haar space of dimension
`N ≥ 2`: two points of the plane can be exchanged along disjoint paths that avoid `N - 2` further
points. -/
theorem not_isHaarSpace_of_continuous_injective_prod {g : ℝ × ℝ → K} (hg : Continuous g)
    (hinj : Function.Injective g) (V : Submodule ℝ C(K, ℝ)) {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsHaarSpace V N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact not_isHaarSpace_of_continuous_perm (γ := fun t k ↦ g (exchangeConfig n t k))
    (fun k ↦ hg.comp (continuous_exchangeConfig n k))
    (fun t ↦ hinj.comp (exchangeConfig_injective n t))
    (Equiv.Perm.sign_swap zero_ne_one) (t₀ := 0) (t₁ := 1)
    (funext fun k ↦ congrArg g (congrFun (exchangeConfig_one n) k)) V

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A subset with an interior point of a real topological vector space of dimension at least `2`
carries no Haar space of dimension `N ≥ 2`. -/
theorem not_isHaarSpace_of_one_lt_rank (hE : 1 < Module.rank ℝ E) {S : Set E}
    (hS : (interior S).Nonempty) (V : Submodule ℝ C(S, ℝ)) {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsHaarSpace V N := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨u, hu⟩ : ∃ u : E, u ≠ 0 := by
    by_contra! h0
    have : Subsingleton E := ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩
    simp [rank_subsingleton'] at hE
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_rank hE hu
  -- the affine plane through `c` spanned by `u` and `v`
  let f : ℝ × ℝ → E := fun p ↦ c + p.1 • u + p.2 • v
  have hf : Continuous f := by fun_prop
  have hfinj : Function.Injective f := fun p q hpq ↦ by
    have h0 : (p.1 - q.1) • u + (p.2 - q.2) • v = 0 := by
      linear_combination (norm := module) hpq
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 huv _ _ h0
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  -- a ball of the parameter plane about the origin is mapped into the interior of `S`
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hf) 0
    (by simpa [f] using hc)
  have hmem (p : ℝ × ℝ) : f (δ • (Homeomorph.unitBall p : ℝ × ℝ)) ∈ S := by
    refine interior_subset (hball ?_)
    have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall p).property
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  refine not_isHaarSpace_of_continuous_injective_prod
    (g := fun p ↦ (⟨f (δ • (Homeomorph.unitBall p : ℝ × ℝ)), hmem p⟩ : S)) (by fun_prop)
    (fun p q hpq ↦ ?_) V hN
  exact Homeomorph.unitBall.injective (Subtype.val_injective
    (smul_right_injective _ hδ.ne' (hfinj (Subtype.mk.inj hpq))))

end TopologicalVectorSpace

/-- The **Mairhuber–Curtis theorem**: a subset of `ℝᵈ`, `d ≥ 2`, with an interior point carries
no Haar space of dimension `N ≥ 2`. -/
theorem not_isHaarSpace_of_interior_nonempty {d : ℕ} (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : (interior S).Nonempty)
    (V : Submodule ℝ C(S, ℝ)) {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsHaarSpace V N :=
  not_isHaarSpace_of_one_lt_rank
    (by
      have h : 1 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]
        exact hd
      simpa using lt_rank_of_lt_finrank h) hS V hN

end TauCeti
