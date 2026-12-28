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
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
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

A vector field `v(z) ∂/∂z` is *continuous on the sphere* when `v` is continuous and its expression
`-w² v(1 / w)` in the coordinate `w = 1 / z` at `∞` has a limit `c` as `w → 0`. For such a field
the coboundary `δ_f v` is a continuous section along `f` on the whole sphere: at a pole `z₀` of
`f`, its expression `-δ_f v / f²` in the coordinate `1 / ζ` of the target has a limit as
`z → z₀` (`TauCeti.tendsto_neg_coboundary_div_sq_nhdsNE`); at `z = ∞`, `δ_f v` has a limit when
`f(∞)` is finite (`TauCeti.tendsto_coboundary_cobounded`) and `-δ_f v / f²` has one when
`f(∞) = ∞` (`TauCeti.tendsto_neg_coboundary_div_sq_cobounded`). A rational map `f = P / Q`
satisfies the hypotheses on `f` at each of its poles and at `∞`. These limits give the growth
conditions under which a function holomorphic off the poles of `f` is recognized as an element of
`T_f` (`RatFunc.exists_mem_vectorFieldsAlong_eq_eval_iff`): this is how `δ_f v` is shown to be a
holomorphic vector field along `f` when `v` solves `\bar∂v = μ` for an invariant Beltrami
coefficient `μ`.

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
* `TauCeti.tendsto_neg_coboundary_div_sq_nhdsNE`, `TauCeti.tendsto_coboundary_cobounded`,
  `TauCeti.tendsto_neg_coboundary_div_sq_cobounded`: for `v` continuous on the sphere, `δ_f v`
  extends continuously, in the charts at `∞`, to the poles of `f` and to `z = ∞`.
* `TauCeti.tendsto_neg_coboundary_div_sq_nhdsNE_of_eval_eq_zero`,
  `TauCeti.exists_tendsto_coboundary_cobounded_of_natDegree_le`,
  `TauCeti.exists_tendsto_neg_coboundary_div_sq_cobounded_of_natDegree_lt`: the same for a rational
  map `f = P / Q`.

## Conventions

McMullen writes the coboundary with the opposite sign, `f' v - v ∘ f`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University,
  §5.10.
-/

public section

open Bornology Filter Polynomial Topology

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

/-! ### Vector fields continuous on the sphere

A vector field `v(z) ∂/∂z` on `𝕜` reads `-w² v(1 / w) ∂/∂w` in the coordinate `w = 1 / z` at
`∞`, and it is *continuous on the sphere* when `v` is continuous and `w ↦ -w² v(1 / w)` has a
limit `c` as `w → 0`, the value of the field at `∞` in that coordinate. The coboundary `δ_f v`
is a section along `f`: at a point `z` with `f(z) = ∞` it is read in the coordinate `1 / ζ` of the
target, where it becomes `-δ_f v / f²`, and at `z = ∞` in the coordinate `1 / z` of the source.
If `v` is continuous on the sphere, these expressions have limits: `δ_f v` is a continuous section
along `f` on the whole sphere. For a general `f`, each statement gives the limit in terms of the
derivative of `f` read in the relevant coordinates; for a rational map `f = P / Q` these
hypotheses are discharged at every pole and at `∞`. -/

section Sphere

variable {f v : 𝕜 → 𝕜}

/-- Where `f z ≠ 0` and `1 / f` has derivative `g'` at `z`, the function `-δ_f v / f²` is the
coboundary read in the coordinate `1 / ζ` of the target: the field `-w² v(1 / w)` at `w = 1 / f z`
minus `g' v(z)`. -/
private theorem neg_coboundary_div_sq_eq {z g' : 𝕜} (hz : f z ≠ 0)
    (hg : HasDerivAt (fun z ↦ (f z)⁻¹) g' z) :
    -coboundary f v z / f z ^ 2 = -(f z)⁻¹ ^ 2 * v (f z)⁻¹⁻¹ - g' * v z := by
  have hf : HasDerivAt f (-g' / (f z)⁻¹ ^ 2) z := by
    convert hg.inv (inv_ne_zero hz) using 1
    ext y
    simp
  rw [coboundary_apply, hf.deriv, inv_inv]
  field_simp
  ring

/-- In the coordinate `s = 1 / z` of the source, where `f` reads `s ↦ f (1 / s)` with derivative
`h'` at `s ≠ 0`, the coboundary at `1 / s` is `v(f(1 / s)) - h' · (-s² v(1 / s))`. -/
private theorem coboundary_inv_eq {s h' : 𝕜} (hs : s ≠ 0)
    (hh : HasDerivAt (fun s ↦ f s⁻¹) h' s) :
    coboundary f v s⁻¹ = v (f s⁻¹) - h' * (-s ^ 2 * v s⁻¹) := by
  have hf : HasDerivAt f (h' * -(s⁻¹ ^ 2)⁻¹) s⁻¹ := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_of_eq (x := s⁻¹) hh (hasDerivAt_inv (inv_ne_zero hs)) (inv_inv s).symm
  rw [coboundary_apply, hf.deriv]
  field_simp

/-- In the coordinates `s = 1 / z` of the source and `1 / ζ` of the target, where `f` reads
`k(s) = 1 / f(1 / s)` with derivative `k'` at `s ≠ 0`, the function `-δ_f v / f²` at `1 / s` is
the field `-w² v(1 / w)` at `w = k(s)` minus `k' · (-s² v(1 / s))`. -/
private theorem neg_coboundary_inv_div_sq_eq {s k' : 𝕜} (hs : s ≠ 0) (hk₀ : (f s⁻¹)⁻¹ ≠ 0)
    (hk : HasDerivAt (fun s ↦ (f s⁻¹)⁻¹) k' s) :
    -coboundary f v s⁻¹ / f s⁻¹ ^ 2 =
      -(f s⁻¹)⁻¹ ^ 2 * v (f s⁻¹)⁻¹⁻¹ - k' * (-s ^ 2 * v s⁻¹) := by
  have hg : HasDerivAt (fun z ↦ (f z)⁻¹) (k' * -(s⁻¹ ^ 2)⁻¹) s⁻¹ := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_of_eq (x := s⁻¹) hk (hasDerivAt_inv (inv_ne_zero hs)) (inv_inv s).symm
  rw [neg_coboundary_div_sq_eq (fun h ↦ hk₀ (by simp [h])) hg]
  field_simp

/-- **Coboundaries at a pole.** Let `z₀` be a pole of `f`: on a punctured neighbourhood of `z₀`,
`1 / f` is nonzero, has derivative `g' z` and tends to `0`, and `g'` tends to `g'₀`. If `v` is
continuous at `z₀` and the field `-w² v(1 / w)` tends to `c` as `w → 0`, then `-δ_f v / f²`, the
coboundary read in the coordinate `1 / ζ` of the target, tends to `c - g'₀ v(z₀)` at `z₀`. -/
theorem tendsto_neg_coboundary_div_sq_nhdsNE {z₀ c g'₀ : 𝕜} {g' : 𝕜 → 𝕜}
    (hf : Tendsto (fun z ↦ (f z)⁻¹) (𝓝[≠] z₀) (𝓝[≠] 0))
    (hg : ∀ᶠ z in 𝓝[≠] z₀, HasDerivAt (fun z ↦ (f z)⁻¹) (g' z) z)
    (hg' : Tendsto g' (𝓝[≠] z₀) (𝓝 g'₀)) (hvz₀ : ContinuousAt v z₀)
    (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun z ↦ -coboundary f v z / f z ^ 2) (𝓝[≠] z₀) (𝓝 (c - g'₀ * v z₀)) := by
  refine ((hv.comp hf).sub (hg'.mul (hvz₀.tendsto.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [hf.eventually self_mem_nhdsWithin, hg] with z hz hgz
  exact (neg_coboundary_div_sq_eq (fun h ↦ hz (by simp [h])) hgz).symm

/-- **Coboundaries at `∞`, when `f(∞)` is finite.** Suppose that `h(s) = f(1 / s)`, the map `f`
read in the coordinate `s = 1 / z` of the source, tends to `b` as `s → 0`, and has derivative
`h' s` on a punctured neighbourhood of `0`, with `h'` tending to `h'₀`. If `v` is continuous at
`b` and the field `-w² v(1 / w)` tends to `c` as `w → 0`, then `δ_f v` tends to `v(b) - h'₀ c` at
`∞`. -/
theorem tendsto_coboundary_cobounded {b c h'₀ : 𝕜} {h' : 𝕜 → 𝕜}
    (hf : Tendsto (fun s ↦ f s⁻¹) (𝓝[≠] 0) (𝓝 b))
    (hh : ∀ᶠ s in 𝓝[≠] 0, HasDerivAt (fun s ↦ f s⁻¹) (h' s) s)
    (hh' : Tendsto h' (𝓝[≠] 0) (𝓝 h'₀)) (hvb : ContinuousAt v b)
    (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (coboundary f v) (cobounded 𝕜) (𝓝 (v b - h'₀ * c)) := by
  have h : Tendsto (fun s ↦ coboundary f v s⁻¹) (𝓝[≠] 0) (𝓝 (v b - h'₀ * c)) := by
    refine ((hvb.tendsto.comp hf).sub (hh'.mul hv)).congr' ?_
    filter_upwards [hh, self_mem_nhdsWithin] with s hs hs₀
    exact (coboundary_inv_eq hs₀ hs).symm
  simpa [Function.comp_def] using h.comp tendsto_inv₀_cobounded'

/-- **Coboundaries at `∞`, when `f(∞) = ∞`.** Suppose that `k(s) = 1 / f(1 / s)`, the map `f` read
in the coordinates `1 / z` of the source and `1 / ζ` of the target, is nonzero and tends to `0` on
a punctured neighbourhood of `0`, where it has derivative `k' s`, with `k'` tending to `k'₀`. If
the field `-w² v(1 / w)` tends to `c` as `w → 0`, then `-δ_f v / f²` tends to `c - k'₀ c` at
`∞`. -/
theorem tendsto_neg_coboundary_div_sq_cobounded {c k'₀ : 𝕜} {k' : 𝕜 → 𝕜}
    (hf : Tendsto (fun s ↦ (f s⁻¹)⁻¹) (𝓝[≠] 0) (𝓝[≠] 0))
    (hk : ∀ᶠ s in 𝓝[≠] 0, HasDerivAt (fun s ↦ (f s⁻¹)⁻¹) (k' s) s)
    (hk' : Tendsto k' (𝓝[≠] 0) (𝓝 k'₀)) (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun z ↦ -coboundary f v z / f z ^ 2) (cobounded 𝕜) (𝓝 (c - k'₀ * c)) := by
  have h : Tendsto (fun s ↦ -coboundary f v s⁻¹ / f s⁻¹ ^ 2) (𝓝[≠] 0) (𝓝 (c - k'₀ * c)) := by
    refine ((hv.comp hf).sub (hk'.mul hv)).congr' ?_
    filter_upwards [hf.eventually self_mem_nhdsWithin, hk, self_mem_nhdsWithin] with s hk₀ hs hs₀
    exact (neg_coboundary_inv_div_sq_eq hs₀ hk₀ hs).symm
  simpa [Function.comp_def] using h.comp tendsto_inv₀_cobounded'

end Sphere

/-! ### Rational maps and fields continuous on the sphere -/

section Rational

variable {P Q : 𝕜[X]} {v : 𝕜 → 𝕜} {c : 𝕜}

/-- Near a point where `B` does not vanish, `A / B` has derivative `W(B, A) / B²`, and this
derivative is continuous there. -/
private theorem eventually_hasDerivAt_eval_div_eval {A B : 𝕜[X]} {s₀ : 𝕜} (hB : B.eval s₀ ≠ 0) :
    (∀ᶠ s in 𝓝 s₀, HasDerivAt (fun s ↦ A.eval s / B.eval s)
      ((wronskian B A).eval s / B.eval s ^ 2) s) ∧
      ContinuousAt (fun s ↦ (wronskian B A).eval s / B.eval s ^ 2) s₀ :=
  ⟨(B.continuous.continuousAt.eventually_ne hB).mono fun _ hs ↦ hasDerivAt_eval_div_eval hs,
    (wronskian B A).continuous.continuousAt.div (B.continuous.continuousAt.pow 2)
      (pow_ne_zero 2 hB)⟩

/-- If `A ≠ 0` vanishes at `z₀` and `B` does not, then `A / B` tends to `0` at `z₀` without
reaching it. -/
private theorem tendsto_eval_div_eval_nhdsNE {A B : 𝕜[X]} {z₀ : 𝕜} (hA : A ≠ 0)
    (hAz₀ : A.eval z₀ = 0) (hBz₀ : B.eval z₀ ≠ 0) :
    Tendsto (fun z ↦ A.eval z / B.eval z) (𝓝[≠] z₀) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((A.continuous.tendsto z₀).div (B.continuous.tendsto z₀) hBz₀).mono_left
      (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    rwa [hAz₀, zero_div] at this
  · filter_upwards [(eventually_eval_ne_zero_codiscrete hA).filter_mono (nhdsNE_le_codiscrete z₀),
      (B.continuous.continuousAt.eventually_ne hBz₀).filter_mono nhdsWithin_le_nhds]
      with z hAz hBz
    exact div_ne_zero hAz hBz

/-- For `s ≠ 0` and polynomials of degree at most `n`, `A(1 / s) / B(1 / s)` is the quotient of
the reflected polynomials `X^n A(1 / X)` and `X^n B(1 / X)` at `s`. -/
private theorem eval_inv_div_eval_inv {A B : 𝕜[X]} {n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) {s : 𝕜} (hs : s ≠ 0) :
    A.eval s⁻¹ / B.eval s⁻¹ = (A.reflect n).eval s / (B.reflect n).eval s := by
  let : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have h (p : 𝕜[X]) (hp : p.natDegree ≤ n) : p.eval s⁻¹ = (p.reflect n).eval s * s⁻¹ ^ n := by
    simpa [eval₂_id, invOf_eq_inv] using (eval₂_reflect_mul_pow (RingHom.id 𝕜) s⁻¹ n p hp).symm
  rw [h A hA, h B hB, mul_div_mul_right _ _ (pow_ne_zero n (inv_ne_zero hs))]

/-- **Coboundaries of continuous fields at a pole of a rational map.** Let `f = P / Q` with
`Q ≠ 0`, and let `z₀` be a pole: `Q(z₀) = 0` and `P(z₀) ≠ 0`. If `v` is continuous at `z₀` and the
field `-w² v(1 / w)` tends to `c` as `w → 0`, then `-δ_f v / f²`, the coboundary read in the
coordinate `1 / ζ` of the target, tends to `c - Q'(z₀) v(z₀) / P(z₀)` at `z₀`. -/
theorem tendsto_neg_coboundary_div_sq_nhdsNE_of_eval_eq_zero {z₀ : 𝕜} (hQ : Q ≠ 0)
    (hQz₀ : Q.eval z₀ = 0) (hPz₀ : P.eval z₀ ≠ 0) (hvz₀ : ContinuousAt v z₀)
    (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun z ↦ -coboundary (fun z ↦ P.eval z / Q.eval z) v z / (P.eval z / Q.eval z) ^ 2)
      (𝓝[≠] z₀) (𝓝 (c - (derivative Q).eval z₀ / P.eval z₀ * v z₀)) := by
  have hinv : (fun z ↦ (P.eval z / Q.eval z)⁻¹) = fun z ↦ Q.eval z / P.eval z := by
    ext z
    exact inv_div _ _
  obtain ⟨hd, hcont⟩ := eventually_hasDerivAt_eval_div_eval (A := Q) hPz₀
  have hval : (wronskian P Q).eval z₀ / P.eval z₀ ^ 2 = (derivative Q).eval z₀ / P.eval z₀ := by
    rw [wronskian, eval_sub, eval_mul, eval_mul, hQz₀]
    field_simp
    ring
  rw [← hval]
  refine tendsto_neg_coboundary_div_sq_nhdsNE ?_ (hinv ▸ hd.filter_mono nhdsWithin_le_nhds)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) hvz₀ hv
  rw [hinv]
  exact tendsto_eval_div_eval_nhdsNE hQ hQz₀ hPz₀

/-- **Coboundaries of continuous fields at `∞`, when `f(∞)` is finite.** Let `f = P / Q` with
`deg P ≤ deg Q`, so that `f(∞) = b` with `b` the quotient of the coefficient of `P` in degree
`deg Q` by the leading coefficient of `Q`. If `v` is continuous at `b` and the field
`-w² v(1 / w)` has a limit as `w → 0`, then `δ_f v` has a limit at `∞`. -/
theorem exists_tendsto_coboundary_cobounded_of_natDegree_le (hPQ : P.natDegree ≤ Q.natDegree)
    (hvb : ContinuousAt v (P.coeff Q.natDegree / Q.leadingCoeff))
    (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    ∃ L, Tendsto (coboundary (fun z ↦ P.eval z / Q.eval z) v) (cobounded 𝕜) (𝓝 L) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · exact ⟨v 0, tendsto_const_nhds.congr fun z ↦ by simp [coboundary_apply]⟩
  -- In the coordinate `s = 1 / z`, `f` is the quotient of the reflected polynomials, whose
  -- denominator takes the value `lc Q ≠ 0` at `0`.
  have hQ₀ : (Q.reflect Q.natDegree).eval 0 ≠ 0 := by
    simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using hQ
  obtain ⟨hd, hcont⟩ := eventually_hasDerivAt_eval_div_eval (A := P.reflect Q.natDegree) hQ₀
  have hP₀ : (P.reflect Q.natDegree).eval 0 / (Q.reflect Q.natDegree).eval 0 =
      P.coeff Q.natDegree / Q.leadingCoeff := by
    simp [← coeff_zero_eq_eval_zero, coeff_reflect]
  refine ⟨_, tendsto_coboundary_cobounded (h' := fun s ↦
      (wronskian (Q.reflect Q.natDegree) (P.reflect Q.natDegree)).eval s /
        (Q.reflect Q.natDegree).eval s ^ 2) ?_ ?_
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) (hP₀ ▸ hvb) hv⟩
  · refine (((P.reflect _).continuous.tendsto 0).div ((Q.reflect _).continuous.tendsto 0)
      hQ₀).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (eval_inv_div_eval_inv hPQ le_rfl hs).symm
  · filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs₀
    exact hs.congr_of_eventuallyEq <|
      (eventually_ne_nhds hs₀).mono fun _ ht ↦ eval_inv_div_eval_inv hPQ le_rfl ht

/-- **Coboundaries of continuous fields at `∞`, when `f(∞) = ∞`.** Let `f = P / Q` with
`deg Q < deg P`. If the field `-w² v(1 / w)` has a limit as `w → 0`, then `-δ_f v / f²`, the
coboundary read in the coordinates `1 / z` of the source and `1 / ζ` of the target, has a limit at
`∞`. -/
theorem exists_tendsto_neg_coboundary_div_sq_cobounded_of_natDegree_lt
    (hPQ : Q.natDegree < P.natDegree) (hv : Tendsto (fun w ↦ -w ^ 2 * v w⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    ∃ L, Tendsto
      (fun z ↦ -coboundary (fun z ↦ P.eval z / Q.eval z) v z / (P.eval z / Q.eval z) ^ 2)
      (cobounded 𝕜) (𝓝 L) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · exact ⟨0, tendsto_const_nhds.congr fun z ↦ by simp⟩
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hPQ
  -- In the coordinates `1 / z` and `1 / ζ`, `f` is the quotient `X^n Q(1 / X) / X^n P(1 / X)`,
  -- whose denominator takes the value `lc P ≠ 0` at `0` and whose numerator vanishes there.
  set n := P.natDegree
  have hP₀ : (P.reflect n).eval 0 ≠ 0 := by
    simpa [← coeff_zero_eq_eval_zero, coeff_reflect, n] using hP
  have hQ₀ : (Q.reflect n).eval 0 = 0 := by
    simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using coeff_eq_zero_of_natDegree_lt hPQ
  obtain ⟨hd, hcont⟩ := eventually_hasDerivAt_eval_div_eval (A := Q.reflect n) hP₀
  have hinv (s : 𝕜) (hs : s ≠ 0) : (P.eval s⁻¹ / Q.eval s⁻¹)⁻¹ =
      (Q.reflect n).eval s / (P.reflect n).eval s := by
    rw [inv_div, eval_inv_div_eval_inv hPQ.le le_rfl hs]
  have hinv' {s : 𝕜} (hs : s ≠ 0) : (fun s ↦ (P.eval s⁻¹ / Q.eval s⁻¹)⁻¹) =ᶠ[𝓝 s]
      fun s ↦ (Q.reflect n).eval s / (P.reflect n).eval s :=
    (eventually_ne_nhds hs).mono hinv
  refine ⟨_, tendsto_neg_coboundary_div_sq_cobounded (k' := fun s ↦
      (wronskian (P.reflect n) (Q.reflect n)).eval s / (P.reflect n).eval s ^ 2) ?_ ?_
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) hv⟩
  · refine (tendsto_eval_div_eval_nhdsNE (reflect_eq_zero_iff.not.2 hQ) hQ₀ hP₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hinv s hs).symm
  · filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs₀
    exact hs.congr_of_eventuallyEq (hinv' hs₀)

end Rational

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
