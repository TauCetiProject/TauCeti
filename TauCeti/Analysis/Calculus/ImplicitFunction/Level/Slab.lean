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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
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
* **Transport back.** Conversely, a field of the form `(1, B')` in the coordinates of a chart
  `Φ`, the suspension of the time-dependent field `(τ, w) ↦ B' (τ, w)`, is carried back to the
  source by Mathlib's pullback `Y' = VectorField.pullback ℝ Φ (fun y ↦ (1, B' y))`, which is
  `DΦ⁻¹ (1, B' ∘ Φ)` there (`OpenPartialHomeomorph.vectorFieldPullback_apply`). For level
  coordinates it satisfies `α(Y') = 1`
  (`OpenPartialHomeomorph.fderiv_apply_vectorFieldPullback_eq_neg_one`), it is `C^k` when `B'` is
  `C^k` and `f` is `C^(k+1)` (`OpenPartialHomeomorph.contDiffOn_vectorFieldPullback`), and it
  agrees with `Y` exactly where `B'` agrees with `B`
  (`OpenPartialHomeomorph.vectorFieldPullback_eq_levelNormalizedField_iff`). The field
  `V' = α(V) • Y'` then has `α(V') = α(V)`
  (`OpenPartialHomeomorph.fderiv_apply_smul_vectorFieldPullback`) and agrees with `V` exactly
  where `B'` agrees with `B` (`OpenPartialHomeomorph.smul_vectorFieldPullback_eq_iff`).
* **Integral curves.** The integral curves of `Y'` in the chart, synchronized with the level,
  are exactly the curves `τ ↦ Φ⁻¹ (τ, z τ)` for the solutions of the time-dependent equation
  `z' = B'(τ, z)`
  (`OpenPartialHomeomorph.isIntegralCurveOn_symm_vectorFieldPullback`,
  `OpenPartialHomeomorph.levelCoord_eq_and_isIntegralCurveOn_of_vectorFieldPullback`): the level
  is the time, and the transverse coordinate obeys the time-dependent equation of the coefficient
  `B'`.

This is the coordinate step of the density of Morse–Smale fields by modifications in slabs of
regular levels: there the transverse coefficient `B` of a `C^k` field is replaced, inside a
smaller slab, by a smooth one with cutoffs that keep the first component `1`, the resulting
Euclidean flow box is steered as in
`TauCeti.Analysis.Calculus.DisplacementIsotopy.Transverse`, and the steered field `(1, B')` is
pulled back along `Φ`. The metric whose negative gradient is `V'` is then a metric with prescribed
dual, as in `TauCeti.Geometry.Manifold.Riemannian.OneForm.PrescribedDual`.

## Main declarations

* `TauCeti.levelCoord`: the level coordinates `x ↦ (f x₀ - f x, q (x - x₀))`.
* `ContDiffOn.exists_openPartialHomeomorph_levelCoord`: the inverse function theorem for them.
* `TauCeti.levelNormalizedField`: the normalization `V / α(V)` of a field against `α = -df`.
* `OpenPartialHomeomorph.fderiv_apply_vectorFieldPullback_eq_neg_one`: the pullback of a field
  `(1, B')` along level coordinates is normalized.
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

/-- A function is differentiable wherever some value of its derivative is nonzero, since the
derivative is `0` at points of non-differentiability. -/
private theorem differentiableAt_of_fderiv_apply_ne_zero {v : E} (h : fderiv ℝ f x v ≠ 0) :
    DifferentiableAt ℝ f x := by
  by_contra hf
  simp [fderiv_zero_of_not_differentiableAt hf] at h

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
  rw [fderiv_levelCoord (differentiableAt_of_fderiv_apply_ne_zero h)]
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

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
  {f : E → ℝ} {V : E → E} {q : E →L[ℝ] G} {x₀ x : E} {n : WithTop ℕ∞} {U : Set E}
  {Φ : OpenPartialHomeomorph E (ℝ × G)} {B : ℝ × G → G}

/-- The derivative of a chart whose underlying map is the level coordinates. -/
theorem fderiv_levelCoord_of_coe_eq (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hf : DifferentiableAt ℝ f x) : fderiv ℝ Φ x = (-fderiv ℝ f x).prod q := by
  rw [hΦ, fderiv_levelCoord hf]

/-- A chart whose underlying map is the level coordinates of `f` is differentiable wherever `f`
is. -/
private theorem differentiableAt_of_coe_eq_levelCoord (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ Φ x :=
  hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt

/-- In level coordinates `Φ`, the pullback along `Φ` of a field `(1, B)` is `(1, B)` in the
coordinates of `Φ`, at points where `f` is differentiable. -/
private theorem fderiv_apply_vectorFieldPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ Φ x (VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x) = (1, B (Φ x)) :=
  VectorField.fderiv_pullback _ _ _
    (Φ.isInvertible_fderiv hx (differentiableAt_of_coe_eq_levelCoord hΦ hf) hds)

/-- **The pulled-back field is normalized.** For level coordinates `Φ`, the pullback `Y'` along `Φ`
of the field `(1, B)` of any coefficient `B` satisfies `α(Y') = 1`, that is `Df(x) (Y' x) = -1`. -/
theorem fderiv_apply_vectorFieldPullback_eq_neg_one (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ f x (VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x) = -1 := by
  have h := congrArg Prod.fst (fderiv_apply_vectorFieldPullback (B := B) hΦ hx hf hds)
  rw [fderiv_levelCoord_of_coe_eq hΦ hf] at h
  simpa using congrArg Neg.neg h

/-- For level coordinates `Φ`, the transverse coordinate `q` of the pullback along `Φ` of the
field `(1, B)` is `B`. -/
theorem apply_vectorFieldPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    q (VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x) = B (Φ x) := by
  have h := congrArg Prod.snd (fderiv_apply_vectorFieldPullback (B := B) hΦ hx hf hds)
  rw [fderiv_levelCoord_of_coe_eq hΦ hf] at h
  simpa using h

/-- **Recovery.** For level coordinates `Φ`, the pullback along `Φ` of the field `(1, B)` agrees
at `x` with the normalization `V / α(V)` exactly when `B` agrees at `Φ x` with the transverse
coefficient `q (V / α(V))` of `V`. -/
theorem vectorFieldPullback_eq_levelNormalizedField_iff
    (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀) (hx : x ∈ Φ.source)
    (hds : DifferentiableAt ℝ Φ.symm (Φ x)) (h : fderiv ℝ f x (V x) ≠ 0) :
    VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x = levelNormalizedField f V x ↔
      B (Φ x) = q (levelNormalizedField f V x) := by
  rw [VectorField.pullback_eq_iff (Φ.isInvertible_fderiv hx
      (differentiableAt_of_coe_eq_levelCoord hΦ (differentiableAt_of_fderiv_apply_ne_zero h)) hds),
    hΦ, fderiv_levelCoord_apply_levelNormalizedField h, ← hΦ, Prod.mk.injEq]
  simp only [true_and]
  exact eq_comm

/-- **The modified field.** For level coordinates `Φ`, put `V' = α(V) • Y'` for the pullback `Y'`
along `Φ` of the field `(1, B)`. Then `V'` agrees with `V` at `x` exactly when `B` agrees at `Φ x`
with the transverse coefficient of `V`. The modified field satisfies `α(V') = α(V)` everywhere on
the source (`OpenPartialHomeomorph.fderiv_apply_smul_vectorFieldPullback`). -/
theorem smul_vectorFieldPullback_eq_iff (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) (h : fderiv ℝ f x (V x) ≠ 0) :
    (-fderiv ℝ f x (V x)) • VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x = V x ↔
      B (Φ x) = q (levelNormalizedField f V x) := by
  rw [← vectorFieldPullback_eq_levelNormalizedField_iff hΦ hx hds h]
  refine ⟨fun h' ↦ smul_right_injective E (neg_ne_zero.2 h)
    (h'.trans (smul_levelNormalizedField h).symm), fun h' ↦ ?_⟩
  rw [h', smul_levelNormalizedField h]

/-- For level coordinates `Φ`, the modified field `V' = α(V) • Y'` of a coefficient satisfies
`α(V') = α(V)`. -/
theorem fderiv_apply_smul_vectorFieldPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ f x ((-fderiv ℝ f x (V x)) • VectorField.pullback ℝ Φ (fun y ↦ (1, B y)) x) =
      fderiv ℝ f x (V x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · rw [map_smul, fderiv_apply_vectorFieldPullback_eq_neg_one hΦ hx hf hds, smul_eq_mul,
      mul_neg_one, neg_neg]
  · simp [fderiv_zero_of_not_differentiableAt hf]

/-- The transverse coefficient `y ↦ q (V / α(V)) (Φ⁻¹ y)` of a `C^n` field `V` in `C^n` level
coordinates of a `C^(n+1)` function is `C^n` on the target, where `α(V)` does not vanish on the
source. -/
theorem contDiffOn_levelNormalizedField_symm (hΦs : ContDiffOn ℝ n Φ.symm Φ.target)
    (hf : ContDiffOn ℝ (n + 1) f Φ.source) (hV : ContDiffOn ℝ n V Φ.source)
    (ha : ∀ x ∈ Φ.source, fderiv ℝ f x (V x) ≠ 0) :
    ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target :=
  q.contDiff.comp_contDiffOn ((contDiffOn_levelNormalizedField hf Φ.open_source hV ha).comp hΦs
    fun _ hy ↦ Φ.map_target hy)

/-- The pullback along level coordinates `Φ` of the field `(1, B)` of the transverse coefficient
`B = q ∘ Y ∘ Φ⁻¹` of the normalization `Y` is `Y` itself. -/
theorem vectorFieldPullback_levelNormalizedField (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) (h : fderiv ℝ f x (V x) ≠ 0) :
    VectorField.pullback ℝ Φ (fun y ↦ (1, q (levelNormalizedField f V (Φ.symm y)))) x =
      levelNormalizedField f V x := by
  rw [vectorFieldPullback_eq_levelNormalizedField_iff hΦ hx hds h, Φ.left_inv hx]

/-- **Solutions of the coefficient equation give integral curves.** If `z` is an integral curve on
`s` of the time-dependent field `(τ, w) ↦ B (τ, w)` whose graph stays in the target of a chart
`Φ`, which is differentiable on its source with inverse differentiable on its target, then
`τ ↦ Φ⁻¹ (τ, z τ)` is an integral curve on `s` of the pullback along `Φ` of the field `(1, B)`. -/
theorem isIntegralCurveOn_symm_vectorFieldPullback {z : ℝ → G} {s : Set ℝ}
    (hz : IsIntegralCurveOn z (fun τ w ↦ B (τ, w)) s) (hzs : ∀ τ ∈ s, (τ, z τ) ∈ Φ.target)
    (hd : DifferentiableOn ℝ Φ Φ.source) (hds : DifferentiableOn ℝ Φ.symm Φ.target) :
    IsIntegralCurveOn (fun t ↦ Φ.symm (t, z t))
      (fun _ ↦ VectorField.pullback ℝ Φ fun y ↦ (1, B y)) s := fun τ hτ ↦
  Φ.hasDerivWithinAt_symm_vectorFieldPullback (z := fun t ↦ (t, z t))
    ((hasDerivWithinAt_id τ s).prodMk (hz τ hτ)) (hzs τ hτ)
    ((hd _ (Φ.map_target (hzs τ hτ))).differentiableAt
      (Φ.open_source.mem_nhds (Φ.map_target (hzs τ hτ))))
    ((hds _ (hzs τ hτ)).differentiableAt (Φ.open_target.mem_nhds (hzs τ hτ)))

/-- **Integral curves are graphs over the level.** Let `γ` be an integral curve, on a preconnected
set `s` of times, of the pullback along level coordinates `Φ` of the field `(1, B)`, staying in the
source of `Φ`, and synchronized with the level at one time `τ₀ ∈ s`: `f x₀ - f (γ τ₀) = τ₀`. Then
it is synchronized at all times, so that in the coordinates of `Φ` it is the graph `t ↦ (t, z t)`
of its transverse coordinate `z t = q (γ t - x₀)`, and `z` is an integral curve on `s` of the
time-dependent field `(τ, w) ↦ B (τ, w)`. -/
theorem levelCoord_eq_and_isIntegralCurveOn_of_vectorFieldPullback
    (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀) {γ : ℝ → E} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ VectorField.pullback ℝ Φ fun y ↦ (1, B y)) s)
    (hγs : MapsTo γ s Φ.source) (hf : DifferentiableOn ℝ f Φ.source)
    (hds : DifferentiableOn ℝ Φ.symm Φ.target) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hlev : f x₀ - f (γ τ₀) = τ₀) :
    (∀ t ∈ s, Φ (γ t) = (t, q (γ t - x₀))) ∧
      IsIntegralCurveOn (fun t ↦ q (γ t - x₀)) (fun τ w ↦ B (τ, w)) s := by
  -- In the coordinates of `Φ`, the curve has velocity `(1, B)`.
  have hD (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (fun t ↦ Φ (γ t)) ((1 : ℝ), B (Φ (γ t))) s t :=
    Φ.hasDerivWithinAt_comp_of_vectorFieldPullback (hγ t ht) (hγs ht)
      (differentiableAt_of_coe_eq_levelCoord hΦ
        ((hf _ (hγs ht)).differentiableAt (Φ.open_source.mem_nhds (hγs ht))))
      ((hds _ (Φ.map_source (hγs ht))).differentiableAt
        (Φ.open_target.mem_nhds (Φ.map_source (hγs ht))))
  -- The level minus the time has derivative `0` on the interval `s`, so it is constant, and it
  -- vanishes at `τ₀`.
  have hlevel (t : ℝ) (ht : t ∈ s) : (Φ (γ t)).1 = t := by
    have h := (Real.convex_iff_isPreconnected.2 hs).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ (Φ (γ t)).1 - t) (f' := fun _ ↦ 0) (C := 0)
      (fun t ht ↦ by
        have h₁ : HasDerivWithinAt (fun t ↦ (Φ (γ t)).1) 1 s t :=
          hasFDerivAt_fst.comp_hasDerivWithinAt (f := fun t ↦ Φ (γ t)) t (hD t ht)
        simpa using h₁.fun_sub (hasDerivWithinAt_id t s))
      (fun _ _ ↦ by simp) hτ₀ ht
    have h₀ : (Φ (γ τ₀)).1 = τ₀ := by simp [hΦ, hlev]
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h₀, sub_self, sub_eq_zero] at h
    exact h
  have hgraph (t : ℝ) (ht : t ∈ s) : Φ (γ t) = (t, q (γ t - x₀)) :=
    Prod.ext (hlevel t ht) (by simp [hΦ])
  refine ⟨hgraph, fun t ht ↦ ?_⟩
  have h := hasFDerivAt_snd.comp_hasDerivWithinAt (f := fun t ↦ Φ (γ t)) t (hD t ht)
  simp only [hgraph t ht] at h
  simpa [hΦ, Function.comp_def] using h

/-- **Slab coordinates for a field transverse to the levels.** Let `f` be `C^(n+1)` and `V` be
`C^n` on an open set `U ∋ x₀` on which `α(V) = -Df (V)` does not vanish (for a field decreasing
`f`, `α(V) > 0`), and let `(Df(x₀), q)` be invertible. Then there are level coordinates `Φ` around
`x₀`, `C^(n+1)` with `C^(n+1)` inverse and source in `U`, such that:

* the transverse coefficient `B = q ∘ (V / α(V)) ∘ Φ⁻¹` is `C^n` on the target, and the pullback
  along `Φ` of its field `(1, B)` is the normalization `V / α(V)` on the source;
* the pullback `Y'` along `Φ` of the field `(1, B')` of any coefficient `B'` which is `C^n` on the
  target is `C^n` on the source, with `α(Y') = 1`. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_levelCoord_vectorFieldPullback
    [CompleteSpace E] (hf : ContDiffOn ℝ (n + 1) f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ContDiffOn ℝ n V U) (ha : ∀ x ∈ U, fderiv ℝ f x (V x) ≠ 0)
    (hq : ((fderiv ℝ f x₀).prod q).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E (ℝ × G), (Φ : E → ℝ × G) = levelCoord f q x₀ ∧
      x₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ (n + 1) Φ Φ.source ∧
      ContDiffOn ℝ (n + 1) Φ.symm Φ.target ∧
      ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target ∧
      EqOn (VectorField.pullback ℝ Φ fun y ↦ (1, q (levelNormalizedField f V (Φ.symm y))))
        (levelNormalizedField f V) Φ.source ∧
      ∀ B' : ℝ × G → G, ContDiffOn ℝ n B' Φ.target →
        ContDiffOn ℝ n (VectorField.pullback ℝ Φ fun y ↦ (1, B' y)) Φ.source ∧
          ∀ x ∈ Φ.source, fderiv ℝ f x (VectorField.pullback ℝ Φ (fun y ↦ (1, B' y)) x) = -1 := by
  obtain ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs⟩ :=
    hf.exists_openPartialHomeomorph_levelCoord hU hx₀ le_add_self hq
  have hfd (x : E) (hx : x ∈ Φ.source) : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΦU hx))
  have hsd (x : E) (hx : x ∈ Φ.source) : DifferentiableAt ℝ Φ.symm (Φ x) :=
    (Φ.differentiableAt_and_differentiableAt_symm_of_contDiffOn hΦc hΦs (by simp) hx).2
  refine ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs,
    contDiffOn_levelNormalizedField_symm (hΦs.of_le le_self_add) (hf.mono hΦU) (hV.mono hΦU)
      fun x hx ↦ ha x (hΦU hx),
    fun x hx ↦ vectorFieldPullback_levelNormalizedField hΦ hx (hsd x hx) (ha x (hΦU hx)),
    fun B' hB' ↦ ⟨Φ.contDiffOn_vectorFieldPullback (hΦc.of_le le_self_add)
      (hΦc.differentiableOn (by simp)) hΦs (contDiffOn_const.prodMk hB'),
      fun x hx ↦ fderiv_apply_vectorFieldPullback_eq_neg_one hΦ hx (hfd x hx) (hsd x hx)⟩⟩

end OpenPartialHomeomorph
