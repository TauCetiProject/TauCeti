/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import TauCeti.Analysis.Calculus.VectorField
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Splitting.Functional

/-!
# Level-adapted coordinates in a slab of regular levels

Let `f : E → ℝ` be a function on a real Banach space with nonzero derivative at `x₀`, and let `V`
be a vector field transverse to the levels of `f`: `α(V) ≠ 0` for the one-form `α = -df`. For
instance `α(V) > 0` when `f` strictly decreases along `V`, as along the negative gradient of `f`
for any metric away from the critical points. This file builds coordinates whose first component
is the level, in which the normalization `V / α(V)` has the form `(1, B)` and so crosses the levels
at unit speed, and in which a modification of the field can be made without changing that
normalization.

* **Level coordinates.** For a continuous linear map `q : E → G` complementing `Df(x₀)`, in the
  sense that `(Df(x₀), q) : E → ℝ × G` is invertible, the map
  `x ↦ (f x₀ - f x, q (x - x₀))` (`TauCeti.levelCoord`) restricts to a chart around `x₀`
  (`ContDiffOn.exists_openPartialHomeomorph_levelCoord`). Its first coordinate `τ = f x₀ - f` is
  the level, increasing along `V` when `α(V) > 0`. When `f` is `C^(k+1)` so are the chart and its
  inverse, without the loss of regularity of a flow box of a `C^k` field. One can take for `q` a
  projection onto the kernel of `Df(x₀)`
  (`ContinuousLinearMap.exists_isInvertible_prod_ker_of_ne_zero`,
  `ContDiffOn.exists_openPartialHomeomorph_levelCoord_ker`).
  Mathlib's `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` is the analogous
  chart `x ↦ (f x, P (x - x₀))` for a projection `P` chosen by choice; here the level is measured
  downwards, the transverse coordinate `q` is arbitrary, so that it can be a coordinate of a model
  space such as the `E × F` of a Euclidean flow box, and the chart and its inverse are `C^n` on
  the whole source and target.
* **Normalization.** The field `Y = V / α(V)` (`TauCeti.levelNormalizedField`) satisfies
  `α(Y) = 1` and is as regular as `V` when `f` is one degree more regular. In level coordinates
  it is `Y = (1, B)`, with transverse coefficient `B = q ∘ Y ∘ Φ⁻¹`
  (`TauCeti.fderiv_levelCoord_apply_levelNormalizedField`), and `V = α(V) • (1, B)`
  (`TauCeti.fderiv_levelCoord_apply_eq_smul`).
* **Transport back.** Conversely, a field of the form `(1, b')` in level coordinates `Φ`, the
  suspension `TauCeti.timeDependentSuspension b'` of a time-dependent field `b' : ℝ → G → G`, is
  carried back to the source by Mathlib's pullback
  `Y' = VectorField.pullback ℝ Φ (timeDependentSuspension b')`, which is `DΦ⁻¹ (1, b' ∘ Φ)`.
  At every point `x` where `(Df(x), q)` is invertible, it satisfies `α(Y') = 1`
  (`TauCeti.fderiv_apply_pullback_levelCoord`), and it agrees with `Y` exactly where `b'` agrees
  with `B` (`TauCeti.pullback_levelCoord_eq_levelNormalizedField_iff`). The field
  `V' = α(V) • Y'` then has `α(V') = α(V)` (`TauCeti.fderiv_apply_smul_pullback_levelCoord`) and
  agrees with `V` exactly where `b'` agrees with `B`
  (`TauCeti.smul_pullback_levelCoord_eq_iff`). On the source of a chart `Φ` the field `Y'` is
  `C^k` when `b'` is `C^k` and `f` is `C^(k+1)`
  (`OpenPartialHomeomorph.contDiffOn_vectorFieldPullback`), and `(Df(x), q)` is invertible
  (`OpenPartialHomeomorph.isInvertible_fderiv_prod_of_coe_eq_levelCoord`).
* **Integral curves.** The integral curves of `Y'` in a chart `Φ`, synchronized with the level,
  are exactly the curves `τ ↦ Φ⁻¹ (τ, z τ)` for the solutions of the time-dependent equation
  `z' = b'(τ, z)`
  (`OpenPartialHomeomorph.isIntegralCurveOn_symm_vectorFieldPullback`,
  `TauCeti.levelCoord_eq_and_isIntegralCurveOn_of_pullback`): the level is the time, and the
  transverse coordinate obeys the time-dependent equation of the coefficient `b'`.

This is the coordinate step of the density of Morse–Smale fields by modifications in slabs of
regular levels: there the transverse coefficient `B` of a `C^k` field is replaced, inside a
smaller slab, by a smooth one with cutoffs that keep the first component `1`, the resulting
Euclidean flow box is steered as in
`TauCeti.Analysis.Calculus.DisplacementIsotopy.Transverse`, and the steered field `(1, b')` is
pulled back along `Φ`. The metric whose negative gradient is `V'` is then a metric with prescribed
dual, as in `TauCeti.Geometry.Manifold.Riemannian.OneForm.PrescribedDual`.

## Main declarations

* `TauCeti.levelCoord`: the level coordinates `x ↦ (f x₀ - f x, q (x - x₀))`.
* `ContDiffOn.exists_openPartialHomeomorph_levelCoord`: the inverse function theorem for them.
* `TauCeti.levelNormalizedField`: the normalization `V / α(V)` of a field against `α = -df`.
* `TauCeti.fderiv_apply_pullback_levelCoord`: the pullback of a suspension `(1, b')` along
  level coordinates is normalized.
* `ContDiffOn.exists_openPartialHomeomorph_levelCoord_vectorFieldPullback`: slab coordinates for a
  field transverse to the levels of `f`, with its `C^k` transverse coefficient and the `C^k`
  pullback of any `C^k` coefficient.

## References

* S. Smale, *On gradient dynamical systems*, Ann. of Math. 74 (1961), 199–206.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer (2014), Section 2.2.
-/

public section

open Set

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

section Coordinates

variable {f : E → ℝ} {q : E →L[ℝ] G} {x₀ x : E} {n : WithTop ℕ∞} {s : Set E}

/-- The **level coordinates** `x ↦ (f x₀ - f x, q (x - x₀))` of a function `f : E → ℝ` around
`x₀`, for a continuous linear map `q : E → G` giving the transverse coordinate. The first
coordinate is the level, measured downwards from `f x₀`. -/
noncomputable def levelCoord (f : E → ℝ) (q : E →L[ℝ] G) (x₀ x : E) : ℝ × G :=
  (f x₀ - f x, q (x - x₀))

theorem levelCoord_apply : levelCoord f q x₀ x = (f x₀ - f x, q (x - x₀)) := (rfl)

@[simp]
theorem levelCoord_fst : (levelCoord f q x₀ x).1 = f x₀ - f x := (rfl)

@[simp]
theorem levelCoord_snd : (levelCoord f q x₀ x).2 = q (x - x₀) := (rfl)

@[simp]
theorem levelCoord_self : levelCoord f q x₀ x₀ = 0 := by
  simp [levelCoord_apply]

/-- The derivative of the level coordinates is `v ↦ (-Df(x) v, q v)`. -/
theorem hasFDerivAt_levelCoord {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (levelCoord f q x₀) ((-f').prod q) x := by
  have h := ((hasFDerivAt_const (f x₀) x).sub hf).prodMk
    (q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))
  exact h.congr_fderiv (by ext v <;> simp)

theorem fderiv_levelCoord (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (levelCoord f q x₀) x = (-fderiv ℝ f x).prod q :=
  (hasFDerivAt_levelCoord hf.hasFDerivAt).fderiv

/-- If `(Df(x), q)` is invertible then `f` is differentiable at `x`, since `Df(x)` is
surjective. -/
private theorem differentiableAt_of_isInvertible_fderiv_prod
    (hq : ((fderiv ℝ f x).prod q).IsInvertible) : DifferentiableAt ℝ f x :=
  differentiableAt_of_fderiv_surjective (Prod.fst_surjective.comp hq.surjective)

/-- The derivative of the level coordinates is invertible at every point `x` where `(Df(x), q)`
is. -/
theorem isInvertible_fderiv_levelCoord (hq : ((fderiv ℝ f x).prod q).IsInvertible) :
    (fderiv ℝ (levelCoord f q x₀) x).IsInvertible := by
  rw [fderiv_levelCoord (differentiableAt_of_isInvertible_fderiv_prod hq)]
  exact ContinuousLinearMap.isInvertible_neg_prod_iff.2 hq

theorem contDiffOn_levelCoord (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (levelCoord f q x₀) s :=
  (contDiffOn_const.sub hf).prodMk (q.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- **Level coordinates are a chart.** Let `f` be `C^n`, with `1 ≤ n`, on an open set `U ∋ x₀`,
and let `q : E → G` be such that `(Df(x₀), q) : E → ℝ × G` is invertible. Then the level
coordinates `x ↦ (f x₀ - f x, q (x - x₀))` restrict to an open partial homeomorphism `Φ` around
`x₀` with source in `U`, which is `C^n` with `C^n` inverse. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_levelCoord [CompleteSpace E] {U : Set E}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    (hq : ((fderiv ℝ f x₀).prod q).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E (ℝ × G), (Φ : E → ℝ × G) = levelCoord f q x₀ ∧
      x₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ n Φ Φ.source ∧
      ContDiffOn ℝ n Φ.symm Φ.target := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_neg_prod_iff.2 hq
  have hd : DifferentiableAt ℝ f x₀ := (hf.differentiableOn hn0).differentiableAt
    (hU.mem_nhds hx₀)
  obtain ⟨Φ, hΦ, hx₀Φ, hΦU, hΦsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (contDiffOn_levelCoord (q := q) (x₀ := x₀) hf) hU hx₀ hn
    (e := e) (by rw [he, fderiv_levelCoord hd])
  exact ⟨Φ, hΦ, hx₀Φ, hΦU, hΦ ▸ (contDiffOn_levelCoord hf).mono hΦU, hΦsymm⟩

end Coordinates

end TauCeti

/-- **Level coordinates at a regular point.** If `f` is `C^n`, `1 ≤ n`, on an open set `U` and
`Df(x₀) ≠ 0`, then for some continuous projection `q` onto the kernel of `Df(x₀)` the level
coordinates `x ↦ (f x₀ - f x, q (x - x₀))` restrict to a `C^n` chart around `x₀`, with source in
`U` and `C^n` inverse. -/
theorem ContDiffOn.exists_openPartialHomeomorph_levelCoord_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {U : Set E} {x₀ : E} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hn : 1 ≤ n)
    (hdf : fderiv ℝ f x₀ ≠ 0) :
    ∃ q : E →L[ℝ] (fderiv ℝ f x₀).ker, (∀ k : (fderiv ℝ f x₀).ker, q k = k) ∧
      ∃ Φ : OpenPartialHomeomorph E (ℝ × (fderiv ℝ f x₀).ker),
        (Φ : E → ℝ × (fderiv ℝ f x₀).ker) = TauCeti.levelCoord f q x₀ ∧ x₀ ∈ Φ.source ∧
        Φ.source ⊆ U ∧ ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target := by
  obtain ⟨q, hqk, hq⟩ := ContinuousLinearMap.exists_isInvertible_prod_ker_of_ne_zero hdf
  exact ⟨q, hqk, hf.exists_openPartialHomeomorph_levelCoord hU hx₀ hn hq⟩

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

section Normalization

variable {f : E → ℝ} {V : E → E} {q : E →L[ℝ] G} {x₀ x : E} {n : WithTop ℕ∞} {U : Set E}

/-- The **normalization** `Y = V / α(V)` of a vector field `V` against the one-form `α = -df`,
where `α(V) = -Df(x) (V x)`. Where `α(V) ≠ 0` it satisfies `α(Y) = 1`
(`TauCeti.fderiv_apply_levelNormalizedField`): its integral curves cross the levels of `f`
downwards at unit speed. -/
noncomputable def levelNormalizedField (f : E → ℝ) (V : E → E) (x : E) : E :=
  (-fderiv ℝ f x (V x))⁻¹ • V x

theorem levelNormalizedField_apply :
    levelNormalizedField f V x = (-fderiv ℝ f x (V x))⁻¹ • V x := (rfl)

/-- The normalized field satisfies `α(Y) = 1`, that is `Df(x) (Y x) = -1`, where `α(V) ≠ 0`. -/
@[simp]
theorem fderiv_apply_levelNormalizedField (h : fderiv ℝ f x (V x) ≠ 0) :
    fderiv ℝ f x (levelNormalizedField f V x) = -1 := by
  rw [levelNormalizedField_apply, map_smul, smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ h]

/-- The field is recovered from its normalization: `V = α(V) • Y` where `α(V) ≠ 0`. -/
theorem smul_levelNormalizedField (h : fderiv ℝ f x (V x) ≠ 0) :
    (-fderiv ℝ f x (V x)) • levelNormalizedField f V x = V x := by
  rw [levelNormalizedField_apply, smul_smul, mul_inv_cancel₀ (neg_ne_zero.2 h), one_smul]

/-- A field already normalized against `α = -df` is its own normalization. -/
theorem levelNormalizedField_of_fderiv_apply_eq_neg_one (h : fderiv ℝ f x (V x) = -1) :
    levelNormalizedField f V x = V x := by
  rw [levelNormalizedField_apply, h, neg_neg, inv_one, one_smul]

/-- The normalization of a `C^n` field against `-df` for a `C^(n+1)` function `f` is `C^n` on any
open set where `α(V)` does not vanish. -/
theorem contDiffOn_levelNormalizedField (hf : ContDiffOn ℝ (n + 1) f U) (hU : IsOpen U)
    (hV : ContDiffOn ℝ n V U) (ha : ∀ x ∈ U, fderiv ℝ f x (V x) ≠ 0) :
    ContDiffOn ℝ n (levelNormalizedField f V) U := by
  have hα : ContDiffOn ℝ n (fun x ↦ -fderiv ℝ f x (V x)) U :=
    ((hf.fderiv_of_isOpen hU le_rfl).clm_apply hV).neg
  exact (hα.inv fun x hx ↦ neg_ne_zero.2 (ha x hx)).smul hV

/-- **The normalized field in level coordinates.** In the level coordinates of `f`, the normalized
field `Y = V / α(V)` has first component `1`: `DΦ(x) (Y x) = (1, q (Y x))`. -/
theorem fderiv_levelCoord_apply_levelNormalizedField (h : fderiv ℝ f x (V x) ≠ 0) :
    fderiv ℝ (levelCoord f q x₀) x (levelNormalizedField f V x) =
      (1, q (levelNormalizedField f V x)) := by
  rw [fderiv_levelCoord (differentiableAt_of_fderiv_ne_zero fun h0 ↦ h (by simp [h0]))]
  ext
  · simp [h]
  · simp

/-- In level coordinates, the field `V` is `α(V) • (1, B)` with transverse coefficient
`B = q (V / α(V))`. -/
theorem fderiv_levelCoord_apply_eq_smul (h : fderiv ℝ f x (V x) ≠ 0) :
    fderiv ℝ (levelCoord f q x₀) x (V x) =
      (-fderiv ℝ f x (V x)) • ((1 : ℝ), q (levelNormalizedField f V x)) := by
  conv_lhs => rw [← smul_levelNormalizedField h]
  rw [map_smul, fderiv_levelCoord_apply_levelNormalizedField h]

end Normalization

section Pullback

variable {f : E → ℝ} {V : E → E} {q : E →L[ℝ] G} {x₀ x : E} {b : ℝ → G → G}

/-- **The pulled-back field is normalized.** The pullback `Y'` along the level coordinates of the
suspension `(1, b)` of any time-dependent field `b` satisfies `α(Y') = 1`, that is
`Df(x) (Y' x) = -1`, where `(Df(x), q)` is invertible. -/
theorem fderiv_apply_pullback_levelCoord (hq : ((fderiv ℝ f x).prod q).IsInvertible) :
    fderiv ℝ f x (VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b) x) =
      -1 := by
  have h := congrArg Prod.fst (VectorField.fderiv_pullback (𝕜 := ℝ) (levelCoord f q x₀)
    (timeDependentSuspension b) x (isInvertible_fderiv_levelCoord hq))
  rw [fderiv_levelCoord (differentiableAt_of_isInvertible_fderiv_prod hq)] at h
  simpa [levelCoord_apply] using congrArg Neg.neg h

/-- The transverse coordinate `q` of the pullback along the level coordinates of the suspension
`(1, b)` of a time-dependent field `b` is `b` at the level coordinates of `x`, where `(Df(x), q)`
is invertible. -/
theorem apply_pullback_levelCoord (hq : ((fderiv ℝ f x).prod q).IsInvertible) :
    q (VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b) x) =
      b (f x₀ - f x) (q (x - x₀)) := by
  have h := congrArg Prod.snd (VectorField.fderiv_pullback (𝕜 := ℝ) (levelCoord f q x₀)
    (timeDependentSuspension b) x (isInvertible_fderiv_levelCoord hq))
  rw [fderiv_levelCoord (differentiableAt_of_isInvertible_fderiv_prod hq)] at h
  simpa [levelCoord_apply] using h

/-- **Recovery.** Where `(Df(x), q)` is invertible, the pullback along the level coordinates of the
suspension `(1, b)` of a time-dependent field `b` agrees at `x` with the normalization `V / α(V)`
exactly when `b` agrees, at the level coordinates of `x`, with the transverse coefficient
`q (V / α(V))` of `V`. -/
theorem pullback_levelCoord_eq_levelNormalizedField_iff
    (hq : ((fderiv ℝ f x).prod q).IsInvertible) (h : fderiv ℝ f x (V x) ≠ 0) :
    VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b) x =
        levelNormalizedField f V x ↔
      b (f x₀ - f x) (q (x - x₀)) = q (levelNormalizedField f V x) := by
  rw [VectorField.pullback_eq_iff (isInvertible_fderiv_levelCoord hq),
    fderiv_levelCoord_apply_levelNormalizedField h, levelCoord_apply,
    timeDependentSuspension_apply, Prod.mk.injEq]
  simp only [true_and]
  exact eq_comm

/-- **The modified field.** Put `V' = α(V) • Y'` for the pullback `Y'` along the level coordinates
of the suspension `(1, b)` of a time-dependent field `b`. Where `(Df(x), q)` is invertible, `V'`
agrees with `V` at `x` exactly when `b` agrees, at the level coordinates of `x`, with the
transverse coefficient of `V`. There the modified field satisfies `α(V') = α(V)`
(`TauCeti.fderiv_apply_smul_pullback_levelCoord`). -/
theorem smul_pullback_levelCoord_eq_iff (hq : ((fderiv ℝ f x).prod q).IsInvertible)
    (h : fderiv ℝ f x (V x) ≠ 0) :
    (-fderiv ℝ f x (V x)) •
        VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b) x = V x ↔
      b (f x₀ - f x) (q (x - x₀)) = q (levelNormalizedField f V x) := by
  rw [← pullback_levelCoord_eq_levelNormalizedField_iff hq h]
  refine ⟨fun h' ↦ smul_right_injective E (neg_ne_zero.2 h)
    (h'.trans (smul_levelNormalizedField h).symm), fun h' ↦ ?_⟩
  rw [h', smul_levelNormalizedField h]

/-- The modified field `V' = α(V) • Y'` of a time-dependent field `b` satisfies `α(V') = α(V)`
where `(Df(x), q)` is invertible. -/
theorem fderiv_apply_smul_pullback_levelCoord (hq : ((fderiv ℝ f x).prod q).IsInvertible) :
    fderiv ℝ f x ((-fderiv ℝ f x (V x)) •
        VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b) x) =
      fderiv ℝ f x (V x) := by
  rw [map_smul, fderiv_apply_pullback_levelCoord hq, smul_eq_mul, mul_neg_one, neg_neg]

/-- **Integral curves are graphs over the level.** Let `γ` be an integral curve, on a preconnected
set `s` of times, of the pullback along the level coordinates of the suspension `(1, b)` of a
time-dependent field `b`, along which `(Df, q)` is invertible, and synchronized with the level at
one time `τ₀ ∈ s`: `f x₀ - f (γ τ₀) = τ₀`. Then it is synchronized at all times, so that in level
coordinates it is the graph `t ↦ (t, z t)` of its transverse coordinate `z t = q (γ t - x₀)`, and
`z` is an integral curve on `s` of `b`. -/
theorem levelCoord_eq_and_isIntegralCurveOn_of_pullback {γ : ℝ → E} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : IsIntegralCurveOn γ
      (fun _ ↦ VectorField.pullback ℝ (levelCoord f q x₀) (timeDependentSuspension b)) s)
    (hq : ∀ t ∈ s, ((fderiv ℝ f (γ t)).prod q).IsInvertible) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hlev : f x₀ - f (γ τ₀) = τ₀) :
    (∀ t ∈ s, levelCoord f q x₀ (γ t) = (t, q (γ t - x₀))) ∧
      IsIntegralCurveOn (fun t ↦ q (γ t - x₀)) b s := by
  -- In level coordinates, the curve has velocity `(1, b)`.
  have hD (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt (fun t ↦ levelCoord f q x₀ (γ t))
      ((1 : ℝ), b (f x₀ - f (γ t)) (q (γ t - x₀))) s t := by
    simpa only [levelCoord_apply, timeDependentSuspension_apply] using
      VectorField.hasDerivWithinAt_comp_of_pullback (hγ t ht)
        (isInvertible_fderiv_levelCoord (hq t ht))
  -- The level minus the time has derivative `0` on `s`, so it is constant, and it vanishes at `τ₀`.
  have hlevel (t : ℝ) (ht : t ∈ s) : f x₀ - f (γ t) = t := by
    have h := hs.eq_of_hasDerivWithinAt_zero (f := fun t ↦ f x₀ - f (γ t) - t)
      (fun t ht ↦ by
        have h₁ : HasDerivWithinAt (fun t ↦ f x₀ - f (γ t)) 1 s t := by
          simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivWithinAt t (hD t ht)
        simpa using h₁.fun_sub (hasDerivWithinAt_id t s)) hτ₀ ht
    linarith
  refine ⟨fun t ht ↦ Prod.ext (hlevel t ht) levelCoord_snd, fun t ht ↦ ?_⟩
  have h := hasFDerivAt_snd.comp_hasDerivWithinAt t (hD t ht)
  simpa [hlevel t ht, Function.comp_def] using h

end Pullback

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
  {f : E → ℝ} {V : E → E} {q : E →L[ℝ] G} {x₀ x : E} {n : WithTop ℕ∞} {U : Set E}
  (Φ : OpenPartialHomeomorph E (ℝ × G)) {b : ℝ → G → G}

/-- On the source of a chart `Φ` whose underlying map is the level coordinates of `f`, the pair
`(Df(x), q)` is invertible wherever `f` and `Φ⁻¹` are differentiable. This is the hypothesis of the
pointwise facts about pullbacks along level coordinates, such as
`TauCeti.fderiv_apply_pullback_levelCoord`. -/
theorem isInvertible_fderiv_prod_of_coe_eq_levelCoord (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    ((fderiv ℝ f x).prod q).IsInvertible := by
  have h := Φ.isInvertible_fderiv hx
    (hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt) hds
  rwa [hΦ, fderiv_levelCoord hf, ContinuousLinearMap.isInvertible_neg_prod_iff] at h

/-- The transverse coefficient `y ↦ q (V / α(V)) (Φ⁻¹ y)` of a `C^n` field `V` in `C^n` level
coordinates of a `C^(n+1)` function is `C^n` on the target, where `α(V)` does not vanish on the
source. -/
theorem contDiffOn_levelNormalizedField_symm (hΦs : ContDiffOn ℝ n Φ.symm Φ.target)
    (hf : ContDiffOn ℝ (n + 1) f Φ.source) (hV : ContDiffOn ℝ n V Φ.source)
    (ha : ∀ x ∈ Φ.source, fderiv ℝ f x (V x) ≠ 0) :
    ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target :=
  q.contDiff.comp_contDiffOn ((contDiffOn_levelNormalizedField hf Φ.open_source hV ha).comp hΦs
    fun _ hy ↦ Φ.map_target hy)

/-- The pullback along level coordinates `Φ` of the suspension `(1, b)` of the transverse
coefficient `b τ w = q (Y (Φ⁻¹ (τ, w)))` of the normalization `Y` is `Y` itself. -/
theorem vectorFieldPullback_levelNormalizedField (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hq : ((fderiv ℝ f x).prod q).IsInvertible)
    (h : fderiv ℝ f x (V x) ≠ 0) :
    VectorField.pullback ℝ Φ
        (timeDependentSuspension fun τ w ↦ q (levelNormalizedField f V (Φ.symm (τ, w)))) x =
      levelNormalizedField f V x := by
  rw [hΦ, pullback_levelCoord_eq_levelNormalizedField_iff hq h, ← levelCoord_apply, ← hΦ,
    Φ.left_inv hx]

/-- **Solutions of the coefficient equation give integral curves.** If `z` is an integral curve on
`s` of the time-dependent field `b` whose graph stays in the target of a chart `Φ`, which is
differentiable on its source with inverse differentiable on its target, then `τ ↦ Φ⁻¹ (τ, z τ)` is
an integral curve on `s` of the pullback along `Φ` of the suspension `(1, b)`. -/
theorem isIntegralCurveOn_symm_vectorFieldPullback {z : ℝ → G} {s : Set ℝ}
    (hz : IsIntegralCurveOn z b s) (hzs : ∀ τ ∈ s, (τ, z τ) ∈ Φ.target)
    (hd : DifferentiableOn ℝ Φ Φ.source) (hds : DifferentiableOn ℝ Φ.symm Φ.target) :
    IsIntegralCurveOn (fun t ↦ Φ.symm (t, z t))
      (fun _ ↦ VectorField.pullback ℝ Φ (timeDependentSuspension b)) s := fun τ hτ ↦
  Φ.hasDerivWithinAt_symm_vectorFieldPullback (z := fun t ↦ (t, z t))
    (timeDependentSuspension_apply b τ (z τ) ▸ (hasDerivWithinAt_id τ s).prodMk (hz τ hτ))
    (hzs τ hτ)
    ((hd _ (Φ.map_target (hzs τ hτ))).differentiableAt
      (Φ.open_source.mem_nhds (Φ.map_target (hzs τ hτ))))
    ((hds _ (hzs τ hτ)).differentiableAt (Φ.open_target.mem_nhds (hzs τ hτ)))

/-- **Slab coordinates for a field transverse to the levels.** Let `f` be `C^(n+1)` and `V` be
`C^n` on an open set `U ∋ x₀` on which `α(V) = -Df (V)` does not vanish (for a field decreasing
`f`, `α(V) > 0`), and let `(Df(x₀), q)` be invertible. Then there are level coordinates `Φ` around
`x₀`, `C^(n+1)` with `C^(n+1)` inverse and source in `U`, such that:

* the transverse coefficient `b τ w = q ((V / α(V)) (Φ⁻¹ (τ, w)))` is `C^n` on the target, and
  the pullback along `Φ` of its suspension `(1, b)` is the normalization `V / α(V)` on the source;
* the pullback `Y'` along `Φ` of the suspension `(1, b')` of any time-dependent field `b'` which
  is jointly `C^n` on the target is `C^n` on the source, with `α(Y') = 1`. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_levelCoord_vectorFieldPullback
    [CompleteSpace E] (hf : ContDiffOn ℝ (n + 1) f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ContDiffOn ℝ n V U) (ha : ∀ x ∈ U, fderiv ℝ f x (V x) ≠ 0)
    (hq : ((fderiv ℝ f x₀).prod q).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E (ℝ × G), (Φ : E → ℝ × G) = levelCoord f q x₀ ∧
      x₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ (n + 1) Φ Φ.source ∧
      ContDiffOn ℝ (n + 1) Φ.symm Φ.target ∧
      ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target ∧
      EqOn (VectorField.pullback ℝ Φ
          (timeDependentSuspension fun τ w ↦ q (levelNormalizedField f V (Φ.symm (τ, w)))))
        (levelNormalizedField f V) Φ.source ∧
      ∀ b' : ℝ → G → G, ContDiffOn ℝ n (fun p ↦ b' p.1 p.2) Φ.target →
        ContDiffOn ℝ n (VectorField.pullback ℝ Φ (timeDependentSuspension b')) Φ.source ∧
          ∀ x ∈ Φ.source,
            fderiv ℝ f x (VectorField.pullback ℝ Φ (timeDependentSuspension b') x) = -1 := by
  obtain ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs⟩ :=
    hf.exists_openPartialHomeomorph_levelCoord hU hx₀ le_add_self hq
  have hqd (x : E) (hx : x ∈ Φ.source) : ((fderiv ℝ f x).prod q).IsInvertible :=
    Φ.isInvertible_fderiv_prod_of_coe_eq_levelCoord hΦ hx
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΦU hx)))
      (Φ.differentiableAt_and_differentiableAt_symm_of_contDiffOn hΦc hΦs (by simp) hx).2
  refine ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs,
    Φ.contDiffOn_levelNormalizedField_symm (hΦs.of_le le_self_add) (hf.mono hΦU) (hV.mono hΦU)
      fun x hx ↦ ha x (hΦU hx),
    fun x hx ↦ Φ.vectorFieldPullback_levelNormalizedField hΦ hx (hqd x hx) (ha x (hΦU hx)),
    fun b' hb' ↦ ⟨Φ.contDiffOn_vectorFieldPullback (hΦc.of_le le_self_add)
      (hΦc.differentiableOn (by simp)) hΦs ((contDiffOn_const.prodMk hb').congr
        fun p _ ↦ timeDependentSuspension_apply b' p.1 p.2),
      fun x hx ↦ hΦ ▸ fderiv_apply_pullback_levelCoord (hqd x hx)⟩⟩

end OpenPartialHomeomorph
