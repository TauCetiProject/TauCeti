/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Calculus.FDeriv.Multiset
import TauCeti.Analysis.Complex.Wirtinger.MvPolynomial
import TauCeti.Analysis.Complex.Wirtinger.Root.Multiple
import TauCeti.Data.Multiset.Bind
import TauCeti.RingTheory.MvPolynomial.Symmetric.Substitution
import TauCeti.RingTheory.Polynomial.Vieta.Indexed

/-!
# The differences of the roots of the Newton coefficient equation

Let `S(y)` be multisets of `m` complex numbers depending on a point `y` of a complex normed space,
whose elementary symmetric functions `b_j = e_j(S)` solve the equation

`\bar∂ b_j + j ν b_j + (∑_{w ∈ S} \bar w e_{j-1}(S ∖ w)) μ = 0`,  `1 ≤ j ≤ m`,

satisfied by the elementary symmetric functions of `m` solutions of the real Cauchy–Riemann operator
`D_C = \bar∂ + ν W + μ \bar W`. As `D_C` is real linear, the difference of two solutions is a
solution. This file proves the corresponding statement for the multisets `S`, where the roots may
collide and need not be differentiable functions: the multiset of the `m²` differences `w - w'` of
the elements of `S` has elementary symmetric functions which solve the same equation, for the same
`ν` and `μ`.

The multiplicity of `0` among the differences is the sum of the squares of the multiplicities of the
elements of `S`, so the collisions of the roots of `S` are the zeros of a second multiset solving
the same equation.

## The proof

By the fundamental theorem of symmetric polynomials, the elementary symmetric functions of the
differences are polynomials in those of `S`. So their conjugate Wirtinger derivatives at `x` depend
only on the values and the conjugate Wirtinger derivatives at `x` of the `b_j`. These agree with
those of the affine family `y ↦ {w + δ_w (y - x) | w ∈ S(x)}`, for `δ_w = - w ν - \bar w μ`, whose
members are differentiable, so that the derivative can be computed root by root.

## Main results

* `TauCeti.conjWirtingerDeriv_esymm_map_product_sub`: if the conjugate Wirtinger derivatives of the
  elementary symmetric functions of `S` are those of roots `w` with `\bar∂ w = δ w`, for an additive
  map `δ`, the same holds for the differences of the elements of `S`.
* `TauCeti.conjWirtingerDeriv_esymm_map_product_sub_add_add_eq_zero`: the equation of the elementary
  symmetric functions of solutions of `D_C` passes to the differences.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Complex ComplexConjugate Filter Finset MvPolynomial Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The conjugate Wirtinger derivatives of the elementary symmetric functions of the
differences.** Let `S(y)` be multisets of `m` complex numbers for `y` near `x`, with elementary
symmetric functions real differentiable at `x`. Suppose that these have the conjugate Wirtinger
derivatives at `x` that they would have if each element `w` of `S(x)` were the value of a function
with conjugate Wirtinger derivative `δ w`, for an additive map `δ`:

`\bar∂ e_{j+1}(S) = ∑_{w ∈ S} e_j(S ∖ w) δ(w)`,  `0 ≤ j < m`.

Then the same formula holds, for every `k`, for the multisets of the differences `w - w'` of the
elements of `S(y)`. -/
theorem conjWirtingerDeriv_esymm_map_product_sub {S : V → Multiset ℂ} {x : V} {m : ℕ}
    (hcard : ∀ᶠ y in 𝓝 x, Multiset.card (S y) = m)
    (hS : ∀ j < m, DifferentiableAt ℝ (fun y ↦ (S y).esymm (j + 1)) x) (δ : ℂ →+ (V →L⋆[ℂ] ℂ))
    (hδ : ∀ j < m, conjWirtingerDeriv (fun y ↦ (S y).esymm (j + 1)) x =
      ((S x).map fun w ↦ ((S x).erase w).esymm j • δ w).sum) (k : ℕ) :
    conjWirtingerDeriv (fun y ↦ ((S y ×ˢ S y).map fun p ↦ p.1 - p.2).esymm (k + 1)) x =
      (((S x ×ˢ S x).map fun p ↦ p.1 - p.2).map fun u ↦
        (((S x ×ˢ S x).map fun p ↦ p.1 - p.2).erase u).esymm k • δ u).sum := by
  classical
  obtain ⟨q, hq⟩ := Multiset.exists_esymm_map_product_eq_aeval_esymm
    (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) m (k + 1)
  replace hq (s : Multiset ℂ) (hs : Multiset.card s = m) := hq s hs
  simp only [map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, aeval_eq_eval] at hq
  -- the affine functions `v w` have the value `w` and the derivative `δ w` at `x`
  let v (w : ℂ) (y : V) : ℂ := w + δ w (y - x)
  have hvx (w : ℂ) : v w x = w := by simp [v]
  let L (w : ℂ) : V →L[ℝ] ℂ :=
    { toFun := δ w
      map_add' := map_add _
      map_smul' := fun r u ↦ by simp [← Complex.coe_smul]
      cont := (δ w).continuous }
  have hvL (w : ℂ) : HasFDerivAt (v w) (L w) x :=
    ((L w).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add w
  have hv (w : ℂ) : DifferentiableAt ℝ (v w) x := (hvL w).differentiableAt
  have hv' (w : ℂ) : conjWirtingerDeriv (v w) x = δ w := by
    ext u
    rw [conjWirtingerDeriv_apply, (hvL w).fderiv]
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_smulₛₗ,
      smul_eq_mul, conj_I]
    linear_combination (-(2 : ℂ)⁻¹ * δ w u) * I_mul_I
  have h1 : conjWirtingerDeriv (fun y ↦ ((S y ×ˢ S y).map fun p ↦ p.1 - p.2).esymm (k + 1)) x =
      conjWirtingerDeriv (fun y ↦ (((S x).map (v · y) ×ˢ (S x).map (v · y)).map
        fun p ↦ p.1 - p.2).esymm (k + 1)) x := by
    have hSv (j : ℕ) : DifferentiableAt ℝ (fun y ↦ ((S x).map (v · y)).esymm j) x :=
      DifferentiableAt.fun_multisetEsymm (fun w _ ↦ hv w) j
    rw [Filter.EventuallyEq.conjWirtingerDeriv_eq (hcard.mono fun y hy ↦ hq _ hy),
      _root_.funext fun y ↦ hq ((S x).map (v · y)) (by simpa using hcard.self_of_nhds),
      conjWirtingerDeriv_eval_mvPolynomial (fun j : Fin m ↦ hS j j.isLt),
      conjWirtingerDeriv_eval_mvPolynomial (fun j : Fin m ↦ hSv (j + 1))]
    simp only [hvx, Multiset.map_id']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hδ j j.isLt, Multiset.conjWirtingerDeriv_esymm_map _ fun w _ ↦ hv w]
    simp only [hvx, hv', Multiset.map_id']
  have h2 (y : V) : ((S x).map (v · y) ×ˢ (S x).map (v · y)).map (fun p ↦ p.1 - p.2) =
      (S x ×ˢ S x).map fun p ↦ v p.1 y - v p.2 y := by
    rw [← Multiset.prodMap_map_product, Multiset.map_map]
    rfl
  simp only [h1, h2]
  rw [Multiset.conjWirtingerDeriv_esymm_map _ fun p _ ↦ (hv p.1).sub (hv p.2), Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p hp ↦ ?_)
  simp only [hvx, conjWirtingerDeriv_fun_sub (hv _) (hv _), hv', Function.comp_apply, map_sub]
  rw [Multiset.map_erase_of_mem _ _ hp]

/-- The sum `∑_{w ∈ s} e_k(s ∖ w) (- w ν - \bar w μ)`, in terms of `e_{k+1}(s)`. -/
private theorem sum_map_esymm_erase_smul_eq (s : Multiset ℂ) (ν μ : V →L⋆[ℂ] ℂ) (k : ℕ) :
    (s.map fun w ↦ (s.erase w).esymm k • -(w • ν + conj w • μ)).sum =
      -((((k + 1 : ℕ) : ℂ) * s.esymm (k + 1)) • ν +
        (s.map fun w ↦ conj w * (s.erase w).esymm k).sum • μ) := by
  have h := s.sum_map_mul_esymm_map_erase id k
  simp only [id, Multiset.map_id'] at h
  push_cast
  have hsmul (g : ℂ → ℂ) (c : V →L⋆[ℂ] ℂ) : (s.map g).sum • c = (s.map fun w ↦ g w • c).sum := by
    rw [Multiset.sum_smul (R := ℂ) (M := V →L⋆[ℂ] ℂ), Multiset.map_map, Function.comp_def]
  rw [← h, hsmul, hsmul, ← Multiset.sum_map_add, ← Multiset.sum_map_neg', Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun w _ ↦ by rw [Function.comp_apply]; module)

/-- **The differences of the roots solve the equation of the roots.** Let `S(y)` be multisets of `m`
complex numbers for `y` near `x`, whose elementary symmetric functions are real differentiable at
`x` and satisfy at `x` the equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ e_j(S) + j e_j(S) ν + (∑_{w ∈ S} \bar w e_{j-1}(S ∖ w)) μ = 0`,  `1 ≤ j ≤ m`.

Then the multisets of the `m²` differences of the elements of `S(y)` satisfy this equation at `x`,
for every `j ≥ 1`. -/
theorem conjWirtingerDeriv_esymm_map_product_sub_add_add_eq_zero {S T : V → Multiset ℂ} {x : V}
    {m : ℕ} (hcard : ∀ᶠ y in 𝓝 x, Multiset.card (S y) = m)
    (hS : ∀ j ∈ Icc 1 m, DifferentiableAt ℝ (fun y ↦ (S y).esymm j) x) (ν μ : V →L⋆[ℂ] ℂ)
    (heq : ∀ j ∈ Icc 1 m, conjWirtingerDeriv (fun y ↦ (S y).esymm j) x +
      (j * (S x).esymm j) • ν +
      ((S x).map fun w ↦ conj w * ((S x).erase w).esymm (j - 1)).sum • μ = 0)
    (hT : ∀ᶠ y in 𝓝 x, T y = (S y ×ˢ S y).map fun p ↦ p.1 - p.2) {j : ℕ} (hj : 1 ≤ j) :
    conjWirtingerDeriv (fun y ↦ (T y).esymm j) x + (j * (T x).esymm j) • ν +
      ((T x).map fun w ↦ conj w * ((T x).erase w).esymm (j - 1)).sum • μ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let δ : ℂ →+ (V →L⋆[ℂ] ℂ) := AddMonoidHom.mk' (fun w ↦ -(w • ν + conj w • μ)) fun w w' ↦ by
    rw [map_add]
    module
  have h := conjWirtingerDeriv_esymm_map_product_sub hcard
    (fun i hi ↦ hS (i + 1) (mem_Icc.2 ⟨by omega, hi⟩)) δ (fun i hi ↦ ?_) k
  · rw [Filter.EventuallyEq.conjWirtingerDeriv_eq (hT.mono fun y hy ↦
      congrArg (Multiset.esymm · (k + 1)) hy), h, hT.self_of_nhds]
    simp only [δ, AddMonoidHom.mk'_apply, sum_map_esymm_erase_smul_eq, Nat.add_sub_cancel]
    module
  · have h := heq (i + 1) (mem_Icc.2 ⟨by omega, hi⟩)
    simp only [δ, AddMonoidHom.mk'_apply, sum_map_esymm_erase_smul_eq]
    rw [Nat.add_sub_cancel] at h
    linear_combination (norm := module) h

end TauCeti
