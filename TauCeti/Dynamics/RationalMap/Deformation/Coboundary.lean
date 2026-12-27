/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Dynamics.RationalMap.Deformation.VectorFieldsAlong.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.Polynomial.Wronskian

/-!
# The coboundary of a vector field along a map

For a map `f : 𝕜 → 𝕜` and a function `v : 𝕜 → 𝕜`, standing for the vector field `v(z) ∂/∂z`,
the *coboundary* of `v` along `f` is

```text
(δ_f v)(z) = v(f(z)) - f'(z) v(z).
```

It measures the failure of `v` to be invariant under `f`: `δ_f v = 0` says that `f` maps the
vector field `v` to itself, `f'(z) v(z) = v(f(z))`. If `v` is the infinitesimal generator of a
family of changes of coordinates `φ_t(z) = z + t v(z) + o(t)`, then `δ_f v` is the first-order
variation of the conjugates `g_t = φ_t ∘ f ∘ φ_t⁻¹` of `f`
(`TauCeti.hasDerivAt_coboundary_of_semiconj`). For a rational map `f = P / Q` and a polynomial
vector field `a` of degree at most `2`, a holomorphic vector field on the Riemann sphere, the
coboundary `δ_f a` is a holomorphic vector field along `f`: the restriction of an element of
`RatFunc.vectorFieldsAlong` (`RatFunc.exists_mem_vectorFieldsAlong_coboundary_eq`). The
coboundary is how the infinitesimal deformations of a rational map that come from Möbius
conjugation are recognized among all of them, and how an invariant Beltrami coefficient is turned
into an infinitesimal deformation.

At points where `f` and `g` are differentiable, the coboundary obeys the cocycle rule
`δ_{g ∘ f} v = (δ_g v) ∘ f + (g' ∘ f) · δ_f v` (`TauCeti.coboundary_comp`), so, when `f` is
differentiable along an orbit, `δ_f v = 0` along that orbit implies `δ_{f^[n]} v = 0`
(`TauCeti.coboundary_iterate_eq_zero`). At a periodic point `z` of period `n`, with `f`
differentiable along its orbit, this reads `v(z) = (f^[n])'(z) v(z)`. A field with `δ_f v = 0`
along the orbit vanishes at every periodic point whose multiplier is not `1`, with no
differentiability hypothesis (`TauCeti.apply_eq_zero_of_isPeriodicPt_of_coboundary_eq_zero`);
this is how such fields are shown to vanish on the Julia set, where repelling periodic points are
dense.

## Main definitions

* `TauCeti.coboundary f v`: the coboundary `δ_f v = v ∘ f - f' · v`.

## Main results

* `TauCeti.coboundary_comp`: the cocycle rule, at points where `f` and `g` are differentiable.
* `TauCeti.coboundary_iterate_eq_zero`: when `f` is differentiable along an orbit, `δ_f v = 0`
  along that orbit implies `δ_{f^[n]} v = 0`.
* `TauCeti.apply_eq_zero_of_isPeriodicPt_of_coboundary_eq_zero`: a field with `δ_f v = 0` along
  the orbit of a periodic point whose multiplier is not `1` vanishes there.
* `TauCeti.hasDerivAt_coboundary_of_semiconj`: `δ_f v` is the derivative at `t = 0` of a family
  `g_t` with `g_t ∘ φ_t = φ_t ∘ f`, when `φ_t = id + t v + o(t)`.
* `RatFunc.exists_mem_vectorFieldsAlong_coboundary_eq`: for `f = P / Q` and a polynomial `a` of
  degree at most `2`, `δ_f a` is the restriction of an element of `T_f`.

## Conventions

McMullen writes the coboundary with the opposite sign, `f' v - v ∘ f`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University,
  §5.10.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The coboundary `δ_f v = v ∘ f - f' · v` of the vector field `v(z) ∂/∂z` along the map `f`:
`δ_f v = 0` says that `f` maps the vector field `v` to itself. -/
noncomputable def coboundary (f v : 𝕜 → 𝕜) (z : 𝕜) : 𝕜 :=
  v (f z) - deriv f z * v z

theorem coboundary_apply (f v : 𝕜 → 𝕜) (z : 𝕜) :
    coboundary f v z = v (f z) - deriv f z * v z := (rfl)

/-! ### Linearity in the vector field -/

@[simp]
theorem coboundary_zero_right (f : 𝕜 → 𝕜) : coboundary f 0 = 0 := by
  ext z
  simp [coboundary_apply]

@[simp]
theorem coboundary_add (f v w : 𝕜 → 𝕜) :
    coboundary f (v + w) = coboundary f v + coboundary f w := by
  ext z
  simp only [coboundary_apply, Pi.add_apply]
  ring

@[simp]
theorem coboundary_smul (f v : 𝕜 → 𝕜) (c : 𝕜) :
    coboundary f (c • v) = c • coboundary f v := by
  ext z
  simp only [coboundary_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem coboundary_neg (f v : 𝕜 → 𝕜) : coboundary f (-v) = -coboundary f v := by
  simpa using coboundary_smul f v (-1)

@[simp]
theorem coboundary_sub (f v w : 𝕜 → 𝕜) :
    coboundary f (v - w) = coboundary f v - coboundary f w := by
  rw [sub_eq_add_neg, coboundary_add, coboundary_neg, sub_eq_add_neg]

/-- Every vector field is invariant under the identity. -/
@[simp]
theorem coboundary_id (v : 𝕜 → 𝕜) : coboundary id v = 0 := by
  ext z
  simp [coboundary_apply]

/-- The coboundary `δ_f v` at `z` depends only on the germ of `f` at `z`. -/
theorem _root_.Filter.EventuallyEq.coboundary_eq {f g v : 𝕜 → 𝕜} {z : 𝕜} (h : f =ᶠ[𝓝 z] g) :
    coboundary f v z = coboundary g v z := by
  rw [coboundary_apply, coboundary_apply, h.deriv_eq, h.eq_of_nhds]

/-! ### The cocycle rule and iterates -/

/-- **The cocycle rule** `δ_{g ∘ f} v = (δ_g v) ∘ f + (g' ∘ f) · δ_f v`, at a point `z` where `f`
is differentiable and `g` is differentiable at `f z`. -/
theorem coboundary_comp {f g : 𝕜 → 𝕜} (v : 𝕜 → 𝕜) {z : 𝕜}
    (hg : DifferentiableAt 𝕜 g (f z)) (hf : DifferentiableAt 𝕜 f z) :
    coboundary (g ∘ f) v z = coboundary g v (f z) + deriv g (f z) * coboundary f v z := by
  simp only [coboundary_apply, Function.comp_apply, deriv_comp z hg hf]
  ring

/-- If `f` is differentiable at the points `z, f z, …, f^[n - 1] z` of the orbit of `z`, and
`δ_f v` vanishes at these points, then `δ_{f^[n]} v` vanishes at `z`. -/
theorem coboundary_iterate_eq_zero {f v : 𝕜 → 𝕜} {z : 𝕜} {n : ℕ}
    (hf : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (hv : ∀ k < n, coboundary f v (f^[k] z) = 0) :
    coboundary f^[n] v z = 0 := by
  induction n generalizing z with
  | zero => simp [coboundary_apply]
  | succ n ih =>
    have hf' (k : ℕ) (hk : k < n) : DifferentiableAt 𝕜 f (f^[k] (f z)) := by
      simpa only [Function.iterate_succ_apply] using hf (k + 1) (by omega)
    have hv' (k : ℕ) (hk : k < n) : coboundary f v (f^[k] (f z)) = 0 := by
      simpa only [Function.iterate_succ_apply] using hv (k + 1) (by omega)
    have hv₀ : coboundary f v z = 0 := hv 0 (by omega)
    rw [Function.iterate_succ, coboundary_comp v (differentiableAt_iterate hf') (hf 0 (by omega)),
      ih hf' hv', hv₀, mul_zero, add_zero]

/-- **Invariant vector fields vanish at periodic points of multiplier other than `1`.** If `z` is a
periodic point of `f` of period `n` whose multiplier `(f^[n])'(z)` is not `1`, and `δ_f v`
vanishes along the orbit of `z`, then `v(z) = 0`: where `f` is differentiable along the orbit,
`v(z) = v(f^[n](z)) = (f^[n])'(z) v(z)`. -/
theorem apply_eq_zero_of_isPeriodicPt_of_coboundary_eq_zero {f v : 𝕜 → 𝕜} {z : 𝕜} {n : ℕ}
    (hz : Function.IsPeriodicPt f n z) (hmul : deriv f^[n] z ≠ 1)
    (hv : ∀ k < n, coboundary f v (f^[k] z) = 0) :
    v z = 0 := by
  -- Along the orbit, either `f^[k]` is differentiable at `z` with `v (f^[k] z) = (f^[k])'(z) v z`,
  -- or `v` vanishes at `f^[k] z`: once `f` fails to be differentiable at `f^[k] z`, the value
  -- `f'(f^[k] z)` is `0` and `δ_f v = 0` there gives `v (f^[k + 1] z) = 0`.
  have key (k : ℕ) (hk : k ≤ n) : (DifferentiableAt 𝕜 f^[k] z ∧
      v (f^[k] z) = deriv f^[k] z * v z) ∨ v (f^[k] z) = 0 := by
    induction k with
    | zero => exact Or.inl (by simp)
    | succ k ih =>
      have h := hv k (by omega)
      rw [coboundary_apply] at h
      rw [Function.iterate_succ_apply']
      by_cases hd : DifferentiableAt 𝕜 f (f^[k] z)
      · rcases ih (by omega) with ⟨hk', hvk⟩ | hvk
        · refine Or.inl ⟨?_, ?_⟩
          · rw [Function.iterate_succ']
            exact hd.comp z hk'
          · rw [Function.iterate_succ', deriv_comp z hd hk']
            linear_combination h + deriv f (f^[k] z) * hvk
        · exact Or.inr (by rwa [hvk, mul_zero, sub_zero] at h)
      · exact Or.inr (by rwa [deriv_zero_of_not_differentiableAt hd, zero_mul, sub_zero] at h)
  rcases key n le_rfl with ⟨-, h⟩ | h
  · rw [hz.eq] at h
    have h' : (1 - deriv f^[n] z) * v z = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hmul.symm)
  · rwa [hz.eq] at h

/-! ### The coboundary as the variation of conjugates -/

/-- **The coboundary is the variation of the conjugates.** Let `φ t` be maps with `φ 0 = id`
whose values at `z₀` and at `f z₀` move with velocities `v z₀` and `v (f z₀)` at `t = 0`, as for
`φ t = id + t v + o(t)`. Let `g t` be maps, jointly differentiable in `(t, z)` at `(0, z₀)`, with
`g t ∘ φ t = φ t ∘ f` near `(0, z₀)`. Then `t ↦ g t z₀` has derivative `(δ_f v)(z₀)` at
`t = 0`. -/
theorem hasDerivAt_coboundary_of_semiconj {f v : 𝕜 → 𝕜} {φ g : 𝕜 → 𝕜 → 𝕜} {z₀ : 𝕜}
    (hφ₀ : ∀ z, φ 0 z = z) (hφz₀ : HasDerivAt (fun t ↦ φ t z₀) (v z₀) 0)
    (hφf : HasDerivAt (fun t ↦ φ t (f z₀)) (v (f z₀)) 0)
    (hg : DifferentiableAt 𝕜 (fun p : 𝕜 × 𝕜 ↦ g p.1 p.2) (0, z₀))
    (hconj : ∀ᶠ p in 𝓝 ((0 : 𝕜), z₀), g p.1 (φ p.1 p.2) = φ p.1 (f p.2)) :
    HasDerivAt (fun t ↦ g t z₀) (coboundary f v z₀) 0 := by
  set G : 𝕜 × 𝕜 → 𝕜 := fun p ↦ g p.1 p.2
  set L := fderiv 𝕜 G (0, z₀)
  have hG : HasFDerivAt G L (0, z₀) := hg.hasFDerivAt
  -- The partial derivatives of `G` at `(0, z₀)`.
  have ht : HasDerivAt (fun t ↦ g t z₀) (L (1, 0)) 0 :=
    hG.comp_hasDerivAt (l := G) (x := (0 : 𝕜))
      ((hasDerivAt_id (0 : 𝕜)).prodMk (hasDerivAt_const (0 : 𝕜) z₀))
  have hz : HasDerivAt (fun z ↦ g 0 z) (L (0, 1)) z₀ :=
    hG.comp_hasDerivAt (l := G) (x := z₀)
      ((hasDerivAt_const z₀ (0 : 𝕜)).prodMk (hasDerivAt_id z₀))
  -- Since `φ 0 = id`, the map `g 0` agrees with `f` near `z₀`, so `L (0, 1) = f' z₀`.
  have hgf : (fun z ↦ g 0 z) =ᶠ[𝓝 z₀] f := by
    have := ((continuous_const.prodMk continuous_id).tendsto z₀ :
      Tendsto (fun z : 𝕜 ↦ ((0 : 𝕜), z)) (𝓝 z₀) (𝓝 (0, z₀))).eventually hconj
    filter_upwards [this] with z hz
    simpa [hφ₀] using hz
  have hderiv : deriv f z₀ = L (0, 1) := (hz.congr_of_eventuallyEq hgf.symm).deriv
  -- Differentiating `g t (φ t z₀) = φ t (f z₀)` at `t = 0` gives
  -- `L (1, 0) + L (0, 1) v z₀ = v (f z₀)`.
  have hcomp : HasDerivAt (fun t ↦ g t (φ t z₀)) (L (1, 0) + L (0, 1) * v z₀) 0 := by
    refine (hG.comp_hasDerivAt_of_eq (0 : 𝕜) ((hasDerivAt_id (0 : 𝕜)).prodMk hφz₀)
      (Prod.ext rfl (hφ₀ z₀).symm)).congr_deriv ?_
    rw [show ((1 : 𝕜), v z₀) = (1, 0) + v z₀ • (0, 1) by simp, map_add, map_smul, smul_eq_mul,
      mul_comm]
  have hslice : (fun t ↦ g t (φ t z₀)) =ᶠ[𝓝 0] fun t ↦ φ t (f z₀) :=
    ((continuous_id.prodMk continuous_const).tendsto 0 :
      Tendsto (fun t : 𝕜 ↦ (t, z₀)) (𝓝 0) (𝓝 (0, z₀))).eventually hconj
  have hval : L (1, 0) + L (0, 1) * v z₀ = v (f z₀) :=
    hcomp.unique (hφf.congr_of_eventuallyEq hslice)
  rw [coboundary_apply, hderiv, ← hval]
  convert ht using 1
  ring

end TauCeti

/-! ### Polynomial vector fields along a rational map -/

namespace RatFunc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The coboundary of a polynomial vector field of degree at most `2` along `f = num / denom`
is, off the poles of `f`, the restriction of the element `N / denom²` of `T_f`, where
`N = a₀ denom² + a₁ num denom + a₂ num² - a W(denom, num)`. -/
private theorem exists_mem_vectorFieldsAlong_coboundary_num_div_denom_eq (f : RatFunc 𝕜)
    {a : 𝕜[X]} (ha : a.natDegree ≤ 2) :
    ∃ W ∈ f.vectorFieldsAlong, ∀ z, f.denom.eval z ≠ 0 →
      TauCeti.coboundary (fun z ↦ f.num.eval z / f.denom.eval z) (fun z ↦ a.eval z) z =
        W.eval (RingHom.id 𝕜) z := by
  set P := f.num
  set Q := f.denom
  set d := max P.natDegree Q.natDegree
  set N : 𝕜[X] := Polynomial.C (a.coeff 0) * Q ^ 2 + Polynomial.C (a.coeff 1) * (P * Q) +
    Polynomial.C (a.coeff 2) * P ^ 2 - a * wronskian Q P
  -- The numerator has degree at most `2 d`; the Wronskian has degree at most `2 d - 2`, and it
  -- vanishes when `d = 0`.
  have hW : (a * wronskian Q P).natDegree ≤ 2 * d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have hP0 : P.natDegree = 0 := by omega
      have hQ0 : Q.natDegree = 0 := by omega
      simp [wronskian, derivative_of_natDegree_zero hP0, derivative_of_natDegree_zero hQ0]
    · have := natDegree_wronskian_le (le_max_right P.natDegree Q.natDegree)
        (le_max_left P.natDegree Q.natDegree)
      exact natDegree_mul_le.trans (by omega)
  have hN : N.natDegree ≤ 2 * d := by
    have h₀ : (Polynomial.C (a.coeff 0) * Q ^ 2).natDegree ≤ 2 * d :=
      natDegree_C_mul_le _ _ |>.trans <| natDegree_pow_le.trans <| by
        have := le_max_right P.natDegree Q.natDegree; omega
    have h₁ : (Polynomial.C (a.coeff 1) * (P * Q)).natDegree ≤ 2 * d :=
      natDegree_C_mul_le _ _ |>.trans <| natDegree_mul_le.trans <| by
        have := le_max_left P.natDegree Q.natDegree
        have := le_max_right P.natDegree Q.natDegree
        omega
    have h₂ : (Polynomial.C (a.coeff 2) * P ^ 2).natDegree ≤ 2 * d :=
      natDegree_C_mul_le _ _ |>.trans <| natDegree_pow_le.trans <| by
        have := le_max_left P.natDegree Q.natDegree; omega
    exact (natDegree_sub_le _ _).trans <| max_le
      ((natDegree_add_le _ _).trans <| max_le ((natDegree_add_le _ _).trans <| max_le h₀ h₁) h₂)
      hW
  refine ⟨algebraMap 𝕜[X] (RatFunc 𝕜) N / algebraMap 𝕜[X] (RatFunc 𝕜) (Q ^ 2),
    mem_vectorFieldsAlong_iff.2 ⟨N, hN, rfl⟩, fun z hz ↦ ?_⟩
  rw [RingHom.eval_algebraMap_div_algebraMap _ (by simpa [eval₂_id] using hz),
    TauCeti.coboundary_apply, (hasDerivAt_eval_div_eval hz).deriv,
    eval_eq_sum_range' (n := 3) (by omega)]
  simp only [eval₂_id, N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

/-- **Coboundaries of holomorphic vector fields on the sphere.** Let `f = P / Q` and let `a` be a
polynomial of degree at most `2`, a holomorphic vector field `a(z) ∂/∂z` on the Riemann sphere.
Then the coboundary `δ_f a = a ∘ f - f' a` is, off the zeros of `Q`, the restriction of an element
of `T_f`. -/
theorem exists_mem_vectorFieldsAlong_coboundary_eq {P Q a : 𝕜[X]} (ha : a.natDegree ≤ 2) :
    ∃ W ∈ (algebraMap 𝕜[X] (RatFunc 𝕜) P / algebraMap 𝕜[X] (RatFunc 𝕜) Q).vectorFieldsAlong,
      ∀ z, Q.eval z ≠ 0 →
        TauCeti.coboundary (fun z ↦ P.eval z / Q.eval z) (fun z ↦ a.eval z) z =
          W.eval (RingHom.id 𝕜) z := by
  set f := algebraMap 𝕜[X] (RatFunc 𝕜) P / algebraMap 𝕜[X] (RatFunc 𝕜) Q
  obtain ⟨W, hW, hcob⟩ := exists_mem_vectorFieldsAlong_coboundary_num_div_denom_eq f ha
  refine ⟨W, hW, fun z hz ↦ ?_⟩
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hz
  -- Off the zeros of `Q`, `P / Q` agrees with `num(f) / denom(f)`, the evaluation of `f`.
  have hev : (fun y ↦ P.eval y / Q.eval y) =ᶠ[𝓝 z] fun y ↦ f.num.eval y / f.denom.eval y := by
    filter_upwards [Q.continuous.continuousAt.eventually_ne hz] with y hy
    simpa only [RatFunc.eval, eval₂_id] using
      (RingHom.eval_algebraMap_div_algebraMap (RingHom.id 𝕜) (p := P)
        (by simpa only [eval₂_id] using hy)).symm
  -- `Q = c denom(f)`, so `denom(f)` does not vanish at `z`.
  have hdz : f.denom.eval z ≠ 0 := by
    obtain ⟨c, -, hQc⟩ := TauCeti.RatFunc.exists_eq_mul_num_and_eq_mul_denom hQ rfl (z := f)
    rw [hQc, Polynomial.eval_mul] at hz
    exact right_ne_zero_of_mul hz
  rw [← hcob z hdz, hev.coboundary_eq]

end RatFunc
