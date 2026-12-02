/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.Order

/-!
# The canonical section of the universal divisor of the plane

In the elementary symmetric chart `Sym.coeffEquiv`, the symmetric power `Sym ℂ m` is the space
`ℂᵐ` of lower coefficients `c` of monic polynomials `P_c = TauCeti.Polynomial.monicOfCoeff c` of
degree `m`, collisions of points included. The **universal divisor** of `Sym ℂ m × ℂ` is the set
of pairs `(D, w)` with `w` a point of `D`. In the chart it is the zero set of the
**universal section**

`F(c, w) = P_c(w)`

(`TauCeti.Polynomial.universalSection`), which vanishes exactly at the pairs `(c, w)` with `w` a
root of `P_c` (`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). This file computes
the zero multiplicities of `F`, read through the zero charges of discs
(`ContinuousMap.zeroCharge`), the number of zeros of `F` along a disc counted with their
topological multiplicities.

* **Weighted fibres.** Restricted to the fibre `{c} × ℂ`, the universal section is the polynomial
  `P_c`, so the zero charge of a round disc `z ↦ (c, a + ρ z)` in that fibre is the number of
  roots of `P_c` in the disc `B(a, ρ)`, counted with multiplicity
  (`TauCeti.Polynomial.zeroCharge_universalSection_eq_card_filter_roots`). A disc around a root
  `w₀` containing no other root has zero charge the multiplicity of `w₀`
  (`TauCeti.Polynomial.zeroCharge_universalSection_eq_rootMultiplicity`): along the fibres the
  universal divisor carries the multiplicities of the points of `D`.
* **Multiplicity one.** For `m ≥ 1` the universal section is affine in the constant coefficient,
  `F(c + t e₀, w) = F(c, w) + t` (`TauCeti.Polynomial.universalSection_add_single_zero`), so its
  derivative in the constant coefficient is the identity. At every point of the universal divisor
  the disc moving the constant coefficient has zero charge one
  (`TauCeti.Polynomial.zeroCharge_universalSection_add_single_zero`): the universal divisor is
  reduced, and the multiplicities seen along the fibres come from the tangency of the fibres to it
  at the collisions of points.

Both computations rest on the zero charge of a disc along which the function is a polynomial: it
is the number of roots of that polynomial in the disc
(`ContinuousMap.zeroCharge_eq_card_filter_roots`,
`ContinuousMap.zeroCharge_eq_card_filter_roots_ball`), by the orders of vanishing of holomorphic
functions (`ContinuousMap.zeroCharge_eq_sum_analyticOrderNatAt`).

The universal section is the local model of the canonical section of the line bundle of a weighted
divisor in a family: near a curve along which `m` points of the normal plane move, the divisor of
the family is pulled back from the universal divisor by the map recording the coefficients of
those points, and so is its canonical section. The plane vortex sections over `Sym ℂ m` are
nonvanishing multiples of it
(`TauCeti.Analysis.PDE.Vortex.Divisor.UniversalSection`).

## Main definitions

* `TauCeti.Polynomial.universalSection R m`: the function `(c, w) ↦ P_c(w)` on `Rᵐ × R`.

## Main results

* `TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`: its zero set is the universal
  divisor of `Sym K m × K`.
* `ContinuousMap.zeroCharge_eq_card_filter_roots_ball`: the zero charge of a round disc along which
  a function is a polynomial is the number of its roots in the disc.
* `TauCeti.Polynomial.zeroCharge_universalSection_eq_card_filter_roots`: the zero charges of the
  fibres of the universal section count roots with multiplicity.
* `TauCeti.Polynomial.zeroCharge_universalSection_add_single_zero`: the universal divisor has
  multiplicity one.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (the local ring of `ℂⁿ` and the Weierstrass polynomial of a divisor).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial Metric
open scoped Complex.UnitDisc

/-! ### Zero charges of discs along which a function is a polynomial -/

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y]

/-- **The zero charge of a polynomial disc.** If `f ∘ σ` is the polynomial `q` on the unit disc,
the zero charge of `σ` is the number of roots of `q` in the unit disc, counted with multiplicity.
For `q = 0` both sides vanish: the zeros of `f ∘ σ` fill the noncompact disc. -/
theorem zeroCharge_eq_card_filter_roots {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {q : ℂ[X]}
    (hfq : ∀ z : 𝔻, f (σ z) = q.eval (z : ℂ)) :
    f.zeroCharge σ = (q.roots.filter fun w ↦ ‖w‖ < 1).card := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · rw [roots_zero, Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero]
    refine zeroCharge_of_not_isCompact ?_
    have huniv : σ ⁻¹' (f ⁻¹' {0}) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ by simp [hfq]
    rw [huniv]
    exact noncompact_univ 𝔻
  set S := (q.roots.filter fun w ↦ ‖w‖ < 1).toFinset
  -- The zeros of `f ∘ σ` are the points of the disc at the roots of `q`.
  set s : Finset 𝔻 := S.preimage ((↑) : 𝔻 → ℂ) Complex.UnitDisc.coe_injective.injOn
  have hs : ∀ z, f (σ z) = 0 ↔ z ∈ s := fun z ↦ by
    simp [s, S, hfq, mem_roots hq, z.norm_lt_one]
  rw [zeroCharge_eq_sum_analyticOrderNatAt (φ := fun w ↦ q.eval w) (fun z ↦ (hfq z).symm)
    q.differentiable.differentiableOn s hs]
  -- Each order of vanishing is the multiplicity of the root.
  have horder (w : ℂ) : analyticOrderNatAt (fun w ↦ q.eval w) w = q.roots.count w := by
    rw [analyticOrderNatAt, analyticOrderAt_eval hq, ENat.toNat_natCast, count_roots]
  simp_rw [horder]
  rw [Finset.sum_preimage ((↑) : 𝔻 → ℂ) S _ (fun w : ℂ ↦ ((q.roots.count w : ℕ) : ℤ))
    fun w hw hw' ↦ (hw' ⟨⟨w, by simpa [S] using (Multiset.mem_filter.1
      (Multiset.mem_toFinset.1 hw)).2⟩, rfl⟩).elim, ← Multiset.toFinset_sum_count_eq,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Multiset.count_filter_of_pos (p := fun w : ℂ ↦ ‖w‖ < 1)
    (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hw)).2]

open scoped Classical in
/-- **The zero charge of a round polynomial disc.** If `f ∘ σ` is `z ↦ p (a + ρ z)` for a
polynomial `p` and `ρ > 0`, the zero charge of `σ` is the number of roots of `p` in the disc
`B(a, ρ)`, counted with multiplicity. -/
theorem zeroCharge_eq_card_filter_roots_ball {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {p : ℂ[X]} {a : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hfp : ∀ z : 𝔻, f (σ z) = p.eval (a + ρ * z)) :
    f.zeroCharge σ = (p.roots.filter (· ∈ ball a ρ)).card := by
  classical
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  rw [zeroCharge_eq_card_filter_roots (q := p.comp (Polynomial.C (ρ : ℂ) * X + Polynomial.C a))
    fun z ↦ by simp [hfp, add_comm],
    roots_comp_C_mul_X_add_C p _ a (isUnit_iff_ne_zero.2 hρ'), Multiset.filter_map,
    Multiset.card_map]
  rw [Multiset.filter_congr (q := (· ∈ ball a ρ)) fun w _ ↦ ?_]
  rw [Function.comp_apply, Ring.inverse_eq_inv', norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ, mul_one, mem_ball, dist_eq_norm]

end ContinuousMap

/-! ### The universal section -/

namespace TauCeti.Polynomial

section Semiring

variable (R : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] (m : ℕ)

/-- The **universal section** `(c, w) ↦ P_c(w)` on `Rᵐ × R`, where `P_c = monicOfCoeff c` is the
monic polynomial of degree `m` with lower coefficients `c`. Over an algebraically closed field its
zero set is the universal divisor of `Sym R m × R` in the elementary symmetric chart
(`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). -/
noncomputable def universalSection : C((Fin m → R) × R, R) where
  toFun p := (monicOfCoeff p.1).eval p.2
  continuous_toFun := continuousOn_univ.1 <|
    continuousOn_eval_monicOfCoeff _ continuousOn_fst continuousOn_snd

variable {R m}

@[simp]
theorem universalSection_apply (c : Fin m → R) (w : R) :
    universalSection R m (c, w) = (monicOfCoeff c).eval w :=
  (rfl)

/-- **The universal section is affine in the constant coefficient.** Adding `t` to the constant
coefficient adds `t` to the universal section. -/
theorem universalSection_add_single_zero {n : ℕ} (c : Fin (n + 1) → R) (t w : R) :
    universalSection R (n + 1) (c + Pi.single 0 t, w) = universalSection R (n + 1) (c, w) + t := by
  simp [monicOfCoeff_add_single_zero]

end Semiring

/-- The universal section vanishes at `(c, w)` exactly when `w` is a root of `P_c`. -/
theorem universalSection_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {m : ℕ} {c : Fin m → R} {w : R} :
    universalSection R m (c, w) = 0 ↔ w ∈ (monicOfCoeff c).roots := by
  rw [universalSection_apply, mem_roots (monic_monicOfCoeff c).ne_zero, IsRoot.def]

/-- **The zero set of the universal section is the universal divisor.** In the elementary
symmetric chart of `Sym K m`, the universal section vanishes at `(D, w)` exactly when `w` is a
point of the unordered tuple `D`. -/
theorem universalSection_coeffEquiv_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K]
    [TopologicalSpace K] [IsTopologicalSemiring K] {m : ℕ} {D : Sym K m} {w : K} :
    universalSection K m (Sym.coeffEquiv K m D, w) = 0 ↔ w ∈ D := by
  rw [universalSection_eq_zero_iff, ← Sym.coeffEquiv_symm_apply, Equiv.symm_apply_apply,
    Sym.mem_coe]

/-! ### Zero charges of the universal section -/

section ZeroCharge

variable {m : ℕ}

open scoped Classical in
/-- **The fibres of the universal divisor are weighted by multiplicity.** The zero charge of a
round disc `z ↦ (c, a + ρ z)` in the fibre over `c` is the number of roots of `P_c` in the disc
`B(a, ρ)`, counted with multiplicity. -/
theorem zeroCharge_universalSection_eq_card_filter_roots {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, a + ρ * z)) :
    (universalSection ℂ m).zeroCharge σ =
      ((monicOfCoeff c).roots.filter (· ∈ ball a ρ)).card :=
  ContinuousMap.zeroCharge_eq_card_filter_roots_ball hρ fun z ↦ by
    rw [hσ, universalSection_apply]

/-- **The zero multiplicity of a point of a fibre.** If the disc `B(w₀, ρ)` contains no root of
`P_c` other than `w₀`, the zero charge of the disc `z ↦ (c, w₀ + ρ z)` in the fibre over `c` is the
multiplicity of `w₀` as a root of `P_c`, which is zero when `w₀` is not a root. -/
theorem zeroCharge_universalSection_eq_rootMultiplicity {σ : C(𝔻, (Fin m → ℂ) × ℂ)}
    {c : Fin m → ℂ} {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ z : 𝔻, σ z = (c, w₀ + ρ * z))
    (hroot : ∀ w ∈ ball w₀ ρ, (monicOfCoeff c).IsRoot w → w = w₀) :
    (universalSection ℂ m).zeroCharge σ = (monicOfCoeff c).rootMultiplicity w₀ := by
  classical
  rw [zeroCharge_universalSection_eq_card_filter_roots hρ hσ, ← count_roots,
    ← Multiset.card_replicate ((monicOfCoeff c).roots.count w₀) w₀, ← Multiset.filter_eq']
  congr 2
  refine Multiset.filter_congr fun w hw ↦ ⟨fun h ↦ hroot w h ((mem_roots
    (monic_monicOfCoeff c).ne_zero).1 hw), fun h ↦ h ▸ mem_ball_self hρ⟩

/-- **The universal divisor has multiplicity one.** At a point `(c, w)` of the universal divisor,
`m ≥ 1`, the disc `z ↦ (c + ρ z e₀, w)` moving the constant coefficient, `ρ ≠ 0`, has zero charge
one. -/
theorem zeroCharge_universalSection_add_single_zero {n : ℕ} {σ : C(𝔻, (Fin (n + 1) → ℂ) × ℂ)}
    {c : Fin (n + 1) → ℂ} {w : ℂ} (h : universalSection ℂ (n + 1) (c, w) = 0) {ρ : ℂ}
    (hρ : ρ ≠ 0) (hσ : ∀ z : 𝔻, σ z = (c + Pi.single 0 (ρ * z), w)) :
    (universalSection ℂ (n + 1)).zeroCharge σ = 1 := by
  rw [ContinuousMap.zeroCharge_eq_card_filter_roots (q := Polynomial.C ρ * X) fun z ↦ by
    rw [hσ, universalSection_add_single_zero, h, zero_add, eval_mul, eval_C, eval_X],
    roots_C_mul _ hρ, roots_X]
  simp only [Multiset.filter_singleton, norm_zero, zero_lt_one, ite_true, Multiset.card_singleton,
    Nat.cast_one]

end ZeroCharge

end TauCeti.Polynomial
