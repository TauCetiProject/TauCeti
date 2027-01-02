/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Integer submodules bounded away from zero are finitely generated

Let `N` be an additive subgroup of an abelian group `V`, viewed as a `ℤ`-submodule, and let
`φ : V →+ E` be an additive map into a finite-dimensional real normed space. If the nonzero
points of `N` are mapped uniformly away from zero, `ε ≤ ‖φ x‖`, then `φ` embeds `N` as a discrete
subgroup of `E`, so `N` is finitely generated (Mathlib's `instModuleFinite_of_discrete_submodule`).
When `V` is moreover a `ℚ`-vector space, `Submodule.IsLattice.of_fg` makes `N` a lattice in the
sense of `Submodule.IsLattice` over the field of fractions `ℚ` of `ℤ`, hence a free `ℤ`-module
whose rank is the dimension of its rational span.

The bound away from zero is usually obtained from a function `g` that is continuous at zero and
whose values at the images of the nonzero points of `N` stay away from `g 0`. The main instance is
a polynomial with rational coefficients in rational coordinates. This is the lattice step in the
proof that `Hom(A, B)` is a free `ℤ`-module of finite rank for abelian varieties `A` and `B` over a
field: for a finite-dimensional subspace `W` of `End(A) ⊗ ℚ`, the degree is a polynomial function
on `W` vanishing at zero and at least one on the nonzero points of `W ∩ End(A)`, so `W ∩ End(A)`
is finitely generated.

## Main results

* `Submodule.fg_of_forall_le_norm`: a submodule whose nonzero points have images of norm at least
  a fixed `ε > 0` is finitely generated.
* `Submodule.fg_of_continuousAt_of_forall_le_dist`: the same conclusion when a function `g`
  continuous at zero satisfies `δ ≤ dist (g (φ x)) (g 0)` on the nonzero points `x` of `N`, for a
  fixed `δ > 0`.
* `Submodule.fg_of_forall_le_abs_eval_sub_eval_zero`: the same conclusion for a polynomial `p`
  with rational coefficients in rational coordinates `φ : V →+ (ι → ℚ)`, with
  `δ ≤ |p (φ x) - p 0|` on the nonzero points `x` of `N`.
* `AddMonoidHom.eq_zero_of_forall_mem_of_discreteTopology`: an additive map from a divisible
  additive monoid into a discrete subgroup of a seminormed group with `‖n • x‖ = |n| * ‖x‖` is zero.

## References

* J. S. Milne, *Abelian Varieties* (course notes, version 2.0, 2008), proof of Theorem 10.15.
* D. Mumford, *Abelian Varieties*, §19, proof of Theorem 3.
-/

public section

namespace Submodule

variable {V E : Type*} [AddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An integer submodule `N` of `V` is finitely generated if some additive map `φ` into a
finite-dimensional real normed space sends every nonzero point of `N` to a vector of norm at
least a fixed `ε > 0`. No injectivity of `φ` is assumed: the bound forces it on `N`. -/
theorem fg_of_forall_le_norm (N : Submodule ℤ V) (φ : V →+ E) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ N, x ≠ 0 → ε ≤ ‖φ x‖) : N.FG := by
  -- `φ` restricted to `N` is injective, so `N` is isomorphic to its image, which is discrete.
  let f : N →ₗ[ℤ] E := φ.toIntLinearMap.domRestrict N
  have hle (x : N) (hx : x ≠ 0) : ε ≤ ‖f x‖ := h x x.property (by simpa using hx)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    by_contra hx0
    have := hle x hx0
    rw [hx, norm_zero] at this
    linarith
  have : DiscreteTopology (LinearMap.range f) :=
    .of_forall_le_norm hε fun ⟨_, x, hx⟩ hy ↦ by
      subst hx
      exact hle x fun hx0 ↦ hy (by simp [hx0])
  have : Module.Finite ℤ N := Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm
  exact Module.Finite.iff_fg.mp this

/-- An integer submodule `N` of `V` is finitely generated if, for an additive map `φ` into a
finite-dimensional real normed space and a function `g` continuous at zero, the values of `g` at the
images of the nonzero points of `N` stay at distance at least a fixed `δ > 0` from `g 0`. -/
theorem fg_of_continuousAt_of_forall_le_dist (N : Submodule ℤ V) (φ : V →+ E) {F : Type*}
    [PseudoMetricSpace F] {g : E → F} (hg : ContinuousAt g 0) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ N, x ≠ 0 → δ ≤ dist (g (φ x)) (g 0)) : N.FG := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hg δ hδ
  refine N.fg_of_forall_le_norm φ hε fun x hx hx0 ↦ le_of_not_gt fun hlt ↦ ?_
  exact (h x hx hx0).not_gt (hball (by rwa [dist_zero_right]))

/-- An integer submodule `N` of `V` is finitely generated if, for rational coordinates
`φ : V →+ (ι → ℚ)` and a polynomial `p` with rational coefficients, the values of `p` at the
coordinates of the nonzero points of `N` differ from its value at zero by at least a fixed
`δ > 0`. For instance, `p` may vanish at zero and be at least one in absolute value at the
coordinates of every nonzero point of `N`. The index type `ι` may be infinite: only the finitely
many variables of `p` matter. -/
theorem fg_of_forall_le_abs_eval_sub_eval_zero {ι : Type*} (N : Submodule ℤ V)
    (φ : V →+ (ι → ℚ)) (p : MvPolynomial ι ℚ) {δ : ℚ} (hδ : 0 < δ)
    (h : ∀ x ∈ N, x ≠ 0 → δ ≤ |MvPolynomial.eval (φ x) p - MvPolynomial.eval 0 p|) : N.FG := by
  -- Write `p` as a polynomial `p'` in its finitely many variables `s`, then extend the
  -- coordinates in `s` and the coefficients to the real numbers, with the sup norm on `s → ℝ`.
  obtain ⟨s, p', rfl⟩ := p.exists_finset_rename
  let ψ : V →+ (s → ℝ) := (Rat.castHom ℝ).toAddMonoidHom.compLeft s |>.comp <|
    (LinearMap.funLeft ℚ ℚ ((↑) : s → ι)).toAddMonoidHom.comp φ
  let q : MvPolynomial s ℝ := MvPolynomial.map (Rat.castHom ℝ) p'
  have hq' (y : s → ℚ) : MvPolynomial.eval (fun i ↦ (y i : ℝ)) q = MvPolynomial.eval y p' := by
    -- `Rat.castHom ℝ` applies as the cast `Rat.cast` (`Rat.coe_castHom`).
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (Rat.castHom ℝ) y p').symm
  have hq (y : ι → ℚ) : MvPolynomial.eval (fun i : s ↦ (y i : ℝ)) q =
      MvPolynomial.eval y (MvPolynomial.rename (↑) p') := by
    rw [MvPolynomial.eval_rename]
    exact hq' (y ∘ (↑))
  refine N.fg_of_continuousAt_of_forall_le_dist ψ (MvPolynomial.continuous_eval q).continuousAt
    (Rat.cast_pos.mpr hδ) fun x hx hx0 ↦ ?_
  have h0 : (0 : s → ℝ) = fun i : s ↦ ((0 : ι → ℚ) i : ℝ) := by simp [Pi.zero_def]
  have hψ : ψ x = fun i : s ↦ (φ x i : ℝ) := by
    ext i
    simp [ψ, AddMonoidHom.compLeft_apply, LinearMap.funLeft_apply]
  rw [hψ, h0, hq, hq, Real.dist_eq]
  exact_mod_cast h x hx hx0

end Submodule

/-- An additive map from a divisible additive monoid into a discrete subgroup of a seminormed group,
on which `‖n • x‖ = |n| * ‖x‖` for integers `n`, is zero. For instance, the source and the target
may be a real vector space and a real seminormed space. Continuity is not assumed. -/
theorem AddMonoidHom.eq_zero_of_forall_mem_of_discreteTopology {V F : Type*} [AddMonoid V]
    [IsDivisibleBy V ℕ] [SeminormedAddCommGroup F] [NormSMulClass ℤ F] {L : Submodule ℤ F}
    [DiscreteTopology L] (D : V →+ F) (hD : ∀ v, D v ∈ L) : D = 0 := by
  -- If `n • w = v` then `D v = n • D w`, and nonzero elements of `L` are bounded away from `0`.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({0} : Set L))
  refine AddMonoidHom.ext fun v ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (‖D v‖ / ε)
  have hn0 : (0 : ℝ) < n := (div_nonneg (norm_nonneg _) hε.le).trans_lt hn
  obtain ⟨w, rfl⟩ := IsDivisibleBy.exists_div v (Nat.cast_pos.1 hn0).ne'
  have hsmall : ‖D w‖ < ε := by
    rw [div_lt_iff₀ hε, map_nsmul, ← natCast_zsmul, norm_smul, Int.norm_natCast] at hn
    exact lt_of_mul_lt_mul_left hn hn0.le
  have h0 : D w = 0 := congrArg Subtype.val (hball ⟨_, hD w⟩ (by simpa using hsmall))
  rw [map_nsmul, h0, smul_zero, zero_apply]
