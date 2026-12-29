/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Level-adapted coordinates in a slab of regular levels

Let `f : E → ℝ` be a function on a real Banach space with nonzero derivative at `x₀`, and let `V`
be a vector field along which `f` strictly decreases, `α(V) > 0` for the one-form `α = -df`, as
the negative gradient of `f` for any metric does away from the critical points. This file builds
the coordinates in which such a field crosses the levels of `f` at unit speed, and in which a
modification of the field can be made without changing that normalization.

* **Level coordinates.** For a continuous linear map `q : E → G` complementing `Df(x₀)`, in the
  sense that `(Df(x₀), q) : E → ℝ × G` is invertible, the map
  `x ↦ (f x₀ - f x, q (x - x₀))` (`TauCeti.levelCoord`) restricts to a chart around `x₀`
  (`ContDiffOn.exists_openPartialHomeomorph_levelCoord`). Its first coordinate `τ = f x₀ - f` is
  the level, increasing along `V`. When `f` is `C^(k+1)` so are the chart and its inverse,
  without the loss of regularity of a flow box of a `C^k` field. One can take for `q` a projection
  onto the kernel of `Df(x₀)`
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
  (`TauCeti.fderiv_levelCoord_levelNormalizedField`), and `V = α(V) • (1, B)`
  (`TauCeti.fderiv_levelCoord_apply_eq_smul`).
* **Transport back.** Conversely, a field of the form `(1, B')` in the coordinates of a chart
  `Φ` is carried back to the field `Y' = DΦ⁻¹ (1, B' ∘ Φ)` on the source
  (`OpenPartialHomeomorph.levelPullback`). It satisfies `α(Y') = 1`, it is `C^k` when `B'` is
  `C^k` and `f` is `C^(k+1)`, and it agrees with `Y` exactly where `B'` agrees with `B`
  (`OpenPartialHomeomorph.levelPullback_eq_levelNormalizedField_iff`). The field `V' = α(V) • Y'`
  then has `α(V') = α(V)` and agrees with `V` wherever `B'` agrees with `B`
  (`OpenPartialHomeomorph.levelPullback_smul_eq_iff`).
* **Integral curves.** The integral curves of `Y'` in the chart, synchronized with the level,
  are exactly the curves `τ ↦ Φ⁻¹ (τ, z τ)` for the solutions of the time-dependent equation
  `z' = B'(τ, z)`
  (`OpenPartialHomeomorph.isIntegralCurveOn_symm_levelPullback`,
  `OpenPartialHomeomorph.levelCoord_eq_and_isIntegralCurveOn_of_levelPullback`): the level is
  the time, and the transverse coordinate obeys the time-dependent equation of the coefficient
  `B'`.

This is the coordinate step of the density of Morse–Smale fields by modifications in slabs of
regular levels: there the transverse coefficient `B` of a `C^k` field is replaced, inside a
smaller slab, by a smooth one with cutoffs that keep the first component `1`, the resulting
Euclidean flow box is steered as in
`TauCeti.Analysis.Calculus.DisplacementIsotopy.Transverse`, and the steered field `(1, B')` is
transported back by `OpenPartialHomeomorph.levelPullback`. The metric whose negative gradient is
`V'` is then a metric with prescribed dual, as in
`TauCeti.Geometry.Manifold.Riemannian.OneForm.PrescribedDual`.

## Main declarations

* `TauCeti.levelCoord`: the level coordinates `x ↦ (f x₀ - f x, q (x - x₀))`.
* `ContDiffOn.exists_openPartialHomeomorph_levelCoord`: the inverse function theorem for them.
* `TauCeti.levelNormalizedField`: the normalization `V / α(V)` of a field against `α = -df`.
* `OpenPartialHomeomorph.levelPullback`: the field `DΦ⁻¹ (1, B' ∘ Φ)` of a coefficient `B'`.
* `ContDiffOn.exists_openPartialHomeomorph_levelCoord_levelPullback`: slab coordinates for a field
  decreasing `f`, with its `C^k` transverse coefficient and the `C^k` transport of any `C^k`
  coefficient.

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
@[expose] noncomputable def levelCoord (f : E → ℝ) (q : E →L[ℝ] G) (x₀ x : E) : ℝ × G :=
  (f x₀ - f x, q (x - x₀))

@[simp]
theorem levelCoord_fst : (levelCoord f q x₀ x).1 = f x₀ - f x := rfl

@[simp]
theorem levelCoord_snd : (levelCoord f q x₀ x).2 = q (x - x₀) := rfl

@[simp]
theorem levelCoord_self : levelCoord f q x₀ x₀ = 0 := by
  simp [levelCoord]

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

/-- The pair `(-ℓ, q)` is invertible exactly when `(ℓ, q)` is: the two differ by the reflection of
the first factor. -/
theorem isInvertible_neg_prod_iff {ℓ : E →L[ℝ] ℝ} :
    ((-ℓ).prod q).IsInvertible ↔ (ℓ.prod q).IsInvertible := by
  -- The reflection `(t, w) ↦ (-t, w)` of `ℝ × G`.
  set N : (ℝ × G) ≃L[ℝ] ℝ × G :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ G)
  have hN (L : E →L[ℝ] ℝ) : (N : ℝ × G →L[ℝ] ℝ × G).comp (L.prod q) = (-L).prod q := by
    ext v <;> simp [N]
  rw [← hN, ContinuousLinearMap.isInvertible_equiv_comp]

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
  obtain ⟨e, he⟩ := isInvertible_neg_prod_iff.2 hq
  have hd : DifferentiableAt ℝ f x₀ := (hf.differentiableOn hn0).differentiableAt
    (hU.mem_nhds hx₀)
  obtain ⟨Φ, hΦ, hx₀Φ, hΦU, hΦsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (contDiffOn_levelCoord (q := q) (x₀ := x₀) hf) hU hx₀ hn
    (e := e) (by rw [he, fderiv_levelCoord hd])
  exact ⟨Φ, hΦ, hx₀Φ, hΦU, hΦ ▸ (contDiffOn_levelCoord hf).mono hΦU, hΦsymm⟩

end Coordinates

end TauCeti

/-- **A kernel coordinate for a nonzero functional.** A nonzero continuous linear functional `ℓ` on
a normed space has a continuous projection `q` onto its kernel, fixing the kernel pointwise, for
which `(ℓ, q) : E → 𝕜 × ker ℓ` is invertible: for `ℓ e = 1`, take `q v = v - ℓ v • e`, with
inverse `(t, k) ↦ t • e + k`. -/
theorem ContinuousLinearMap.exists_isInvertible_prod_ker_of_ne_zero {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ℓ : E →L[𝕜] 𝕜}
    (hℓ : ℓ ≠ 0) : ∃ q : E →L[𝕜] ℓ.ker, (∀ k : ℓ.ker, q k = k) ∧ (ℓ.prod q).IsInvertible := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  set e := (ℓ v)⁻¹ • v
  have he : ℓ e = 1 := by simp [e, hv]
  have hmem (w : E) : (ContinuousLinearMap.id 𝕜 E - ℓ.smulRight e) w ∈ ℓ.ker := by
    simp [he]
  set q : E →L[𝕜] ℓ.ker := (ContinuousLinearMap.id 𝕜 E - ℓ.smulRight e).codRestrict ℓ.ker hmem
  have hq (w : E) : (q w : E) = w - ℓ w • e := rfl
  refine ⟨q, fun k ↦ Subtype.ext (by simp [hq]), ?_⟩
  -- The inverse `(t, k) ↦ t • e + k`.
  set g : 𝕜 × ℓ.ker →L[𝕜] E := (ContinuousLinearMap.fst 𝕜 𝕜 ℓ.ker).smulRight e +
    ℓ.ker.subtypeL.comp (ContinuousLinearMap.snd 𝕜 𝕜 ℓ.ker)
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ (Subtype.ext ?_)
    · simp [g, he]
    · simp [g, hq, he]
  · ext w
    simp [g, hq]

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
@[expose] noncomputable def levelNormalizedField (f : E → ℝ) (V : E → E) (x : E) : E :=
  (-fderiv ℝ f x (V x))⁻¹ • V x

theorem levelNormalizedField_apply :
    levelNormalizedField f V x = (-fderiv ℝ f x (V x))⁻¹ • V x := rfl

/-- The normalized field satisfies `α(Y) = 1`, that is `Df(x) (Y x) = -1`, where `α(V) ≠ 0`. -/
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
theorem fderiv_levelCoord_levelNormalizedField (hf : DifferentiableAt ℝ f x)
    (h : fderiv ℝ f x (V x) ≠ 0) :
    fderiv ℝ (levelCoord f q x₀) x (levelNormalizedField f V x) =
      (1, q (levelNormalizedField f V x)) := by
  rw [fderiv_levelCoord hf]
  ext
  · simp [fderiv_apply_levelNormalizedField h]
  · simp

/-- In level coordinates, the field `V` is `α(V) • (1, B)` with transverse coefficient
`B = q (V / α(V))`. -/
theorem fderiv_levelCoord_apply_eq_smul (hf : DifferentiableAt ℝ f x)
    (h : fderiv ℝ f x (V x) ≠ 0) :
    fderiv ℝ (levelCoord f q x₀) x (V x) =
      (-fderiv ℝ f x (V x)) • ((1 : ℝ), q (levelNormalizedField f V x)) := by
  conv_lhs => rw [← smul_levelNormalizedField h]
  rw [map_smul, fderiv_levelCoord_levelNormalizedField hf h]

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

/-- The field on the source of a chart `Φ` whose image in the coordinates of `Φ` is the
unit-speed field `(1, B)` of a transverse coefficient `B : ℝ × G → G`:
`Y' x = DΦ⁻¹(Φ x) (1, B (Φ x))`. For level coordinates `Φ`, it satisfies `α(Y') = 1`
(`OpenPartialHomeomorph.fderiv_apply_levelPullback`). -/
@[expose] noncomputable def levelPullback (Φ : OpenPartialHomeomorph E (ℝ × G)) (B : ℝ × G → G)
    (x : E) : E :=
  fderiv ℝ Φ.symm (Φ x) (1, B (Φ x))

theorem levelPullback_apply :
    Φ.levelPullback B x = fderiv ℝ Φ.symm (Φ x) (1, B (Φ x)) := rfl

/-- The field `Y'` of a coefficient `B` is `(1, B)` in the coordinates of `Φ`. -/
theorem fderiv_levelPullback (hx : x ∈ Φ.source) (hd : DifferentiableAt ℝ Φ x)
    (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ Φ x (Φ.levelPullback B x) = (1, B (Φ x)) :=
  Φ.fderiv_apply_fderiv_symm_apply_of_mem_source hx hd hds _

/-- The field of a coefficient is the only one which is `(1, B)` in the coordinates of `Φ`. -/
theorem levelPullback_eq_iff (hx : x ∈ Φ.source) (hd : DifferentiableAt ℝ Φ x)
    (hds : DifferentiableAt ℝ Φ.symm (Φ x)) {v : E} :
    Φ.levelPullback B x = v ↔ fderiv ℝ Φ x v = (1, B (Φ x)) := by
  constructor
  · rintro rfl
    exact fderiv_levelPullback hx hd hds
  · intro h
    rw [levelPullback_apply, ← h, Φ.fderiv_symm_apply_fderiv_apply_of_mem_source hx hd hds]

/-- **The transported field is normalized.** For level coordinates `Φ`, the field `Y'` of any
coefficient satisfies `α(Y') = 1`, that is `Df(x) (Y' x) = -1`. -/
theorem fderiv_apply_levelPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ f x (Φ.levelPullback B x) = -1 := by
  have hd : DifferentiableAt ℝ Φ x := hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt
  have h := congrArg Prod.fst (fderiv_levelPullback (B := B) hx hd hds)
  rw [fderiv_levelCoord_of_coe_eq hΦ hf] at h
  simpa using congrArg Neg.neg h

/-- For level coordinates `Φ`, the transverse coordinate of the field `Y'` of `B` is `B`. -/
theorem levelPullback_snd (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    q (Φ.levelPullback B x) = B (Φ x) := by
  have hd : DifferentiableAt ℝ Φ x := hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt
  have h := congrArg Prod.snd (fderiv_levelPullback (B := B) hx hd hds)
  rw [fderiv_levelCoord_of_coe_eq hΦ hf] at h
  simpa using h

/-- **Recovery.** For level coordinates `Φ`, the field `Y'` of a coefficient `B` agrees at `x` with
the normalization `V / α(V)` exactly when `B` agrees at `Φ x` with the transverse coefficient
`q (V / α(V))` of `V`. -/
theorem levelPullback_eq_levelNormalizedField_iff (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x))
    (h : fderiv ℝ f x (V x) ≠ 0) :
    Φ.levelPullback B x = levelNormalizedField f V x ↔
      B (Φ x) = q (levelNormalizedField f V x) := by
  have hd : DifferentiableAt ℝ Φ x := hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt
  rw [levelPullback_eq_iff hx hd hds, hΦ, fderiv_levelCoord_levelNormalizedField hf h, ← hΦ,
    Prod.mk.injEq]
  simp only [true_and]
  exact eq_comm

/-- **The modified field.** For level coordinates `Φ`, put `V' = α(V) • Y'` for the field `Y'` of
a coefficient `B`. Then `α(V') = α(V)`, and `V'` agrees with `V` at `x` exactly when `B` agrees at
`Φ x` with the transverse coefficient of `V`. -/
theorem levelPullback_smul_eq_iff (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x))
    (h : fderiv ℝ f x (V x) ≠ 0) :
    (-fderiv ℝ f x (V x)) • Φ.levelPullback B x = V x ↔
      B (Φ x) = q (levelNormalizedField f V x) := by
  rw [← levelPullback_eq_levelNormalizedField_iff hΦ hx hf hds h]
  refine ⟨fun h' ↦ smul_right_injective E (neg_ne_zero.2 h)
    (h'.trans (smul_levelNormalizedField h).symm), fun h' ↦ ?_⟩
  rw [h', smul_levelNormalizedField h]

/-- For level coordinates `Φ`, the modified field `V' = α(V) • Y'` of a coefficient satisfies
`α(V') = α(V)`. -/
theorem fderiv_apply_smul_levelPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x)) :
    fderiv ℝ f x ((-fderiv ℝ f x (V x)) • Φ.levelPullback B x) = fderiv ℝ f x (V x) := by
  rw [map_smul, fderiv_apply_levelPullback hΦ hx hf hds, smul_eq_mul, mul_neg_one, neg_neg]

/-- **Regularity of the transported field.** If `Φ` is `C^n` on its source with `C^(n+1)`
inverse, the field `Y'` of a coefficient `B` which is `C^n` on the target of `Φ` is `C^n` on the
source. -/
theorem contDiffOn_levelPullback (hΦ : ContDiffOn ℝ n Φ Φ.source)
    (hΦs : ContDiffOn ℝ (n + 1) Φ.symm Φ.target) (hB : ContDiffOn ℝ n B Φ.target) :
    ContDiffOn ℝ n (Φ.levelPullback B) Φ.source := by
  have hD : ContDiffOn ℝ n (fun x ↦ fderiv ℝ Φ.symm (Φ x)) Φ.source :=
    (hΦs.fderiv_of_isOpen Φ.open_target le_rfl).comp hΦ fun _ hx ↦ Φ.map_source hx
  have hB' : ContDiffOn ℝ n (fun x ↦ ((1 : ℝ), B (Φ x))) Φ.source :=
    contDiffOn_const.prodMk (hB.comp hΦ fun _ hx ↦ Φ.map_source hx)
  exact hD.clm_apply hB'

/-- The transverse coefficient `y ↦ q (V / α(V)) (Φ⁻¹ y)` of a `C^n` field `V` in `C^n` level
coordinates of a `C^(n+1)` function is `C^n` on the target, where `α(V)` does not vanish on the
source. -/
theorem contDiffOn_levelNormalizedField_symm (hΦU : Φ.source ⊆ U) (hU : IsOpen U)
    (hΦs : ContDiffOn ℝ n Φ.symm Φ.target) (hf : ContDiffOn ℝ (n + 1) f U)
    (hV : ContDiffOn ℝ n V U) (ha : ∀ x ∈ U, fderiv ℝ f x (V x) ≠ 0) :
    ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target :=
  q.contDiff.comp_contDiffOn ((contDiffOn_levelNormalizedField hf hU hV ha).comp hΦs
    fun _ hy ↦ hΦU (Φ.map_target hy))

/-- In level coordinates, the normalization `Y = V / α(V)` is carried to the unit-speed field
`(1, B)` of its transverse coefficient `B = q ∘ Y ∘ Φ⁻¹`:
`DΦ⁻¹(y) (1, B y) = Y (Φ⁻¹ y)`. -/
theorem fderiv_symm_apply_levelNormalizedField (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    {y : ℝ × G} (hy : y ∈ Φ.target) (hf : DifferentiableAt ℝ f (Φ.symm y))
    (hds : DifferentiableAt ℝ Φ.symm y) (h : fderiv ℝ f (Φ.symm y) (V (Φ.symm y)) ≠ 0) :
    fderiv ℝ Φ.symm y (1, q (levelNormalizedField f V (Φ.symm y))) =
      levelNormalizedField f V (Φ.symm y) := by
  have hd : DifferentiableAt ℝ Φ (Φ.symm y) :=
    hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt
  conv_lhs => rw [← fderiv_levelCoord_levelNormalizedField (q := q) (x₀ := x₀) hf h, ← hΦ]
  exact Φ.fderiv_symm_apply_fderiv_apply hy hd hds _

/-- The field of the transverse coefficient `B = q ∘ Y ∘ Φ⁻¹` of the normalization `Y` is `Y`
itself. -/
theorem levelPullback_levelNormalizedField (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    (hx : x ∈ Φ.source) (hf : DifferentiableAt ℝ f x) (hds : DifferentiableAt ℝ Φ.symm (Φ x))
    (h : fderiv ℝ f x (V x) ≠ 0) :
    Φ.levelPullback (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) x =
      levelNormalizedField f V x := by
  rw [levelPullback_eq_levelNormalizedField_iff hΦ hx hf hds h, Φ.left_inv hx]

/-- **Solutions of the coefficient equation are integral curves.** Let `z` solve the
time-dependent equation `z' = B(τ, z)` at a time `τ`, within a set `s`, with `(τ, z τ)` in the
target of `Φ`, where `Φ⁻¹` is differentiable. Then the curve `τ ↦ Φ⁻¹ (τ, z τ)` has velocity `Y'`
there, for the field `Y'` of the coefficient `B`. -/
theorem hasDerivWithinAt_symm_levelPullback {z : ℝ → G} {τ : ℝ} {s : Set ℝ}
    (hz : HasDerivWithinAt z (B (τ, z τ)) s τ) (hτ : (τ, z τ) ∈ Φ.target)
    (hds : DifferentiableAt ℝ Φ.symm (τ, z τ)) :
    HasDerivWithinAt (fun t ↦ Φ.symm (t, z t)) (Φ.levelPullback B (Φ.symm (τ, z τ))) s τ := by
  have hc : HasDerivWithinAt (fun t ↦ (t, z t)) ((1 : ℝ), B (τ, z τ)) s τ :=
    (hasDerivWithinAt_id τ s).prodMk hz
  rw [levelPullback_apply, Φ.right_inv hτ]
  exact hds.hasFDerivAt.comp_hasDerivWithinAt τ hc

/-- **Integral curves solve the coefficient equation.** If a curve `γ` has velocity `Y'` at a time
`τ`, within a set `s`, with `γ τ` in the source of level coordinates `Φ`, for the field `Y'` of a
coefficient `B`, then in those coordinates its level advances at unit speed and its transverse
coordinate obeys `z' = B (τ', z)`: the curve `t ↦ Φ (γ t)` has velocity `(1, B (Φ (γ τ)))` at
`τ`. -/
theorem hasDerivWithinAt_levelCoord_levelPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    {γ : ℝ → E} {τ : ℝ} {s : Set ℝ} (hγ : HasDerivWithinAt γ (Φ.levelPullback B (γ τ)) s τ)
    (hτ : γ τ ∈ Φ.source) (hf : DifferentiableAt ℝ f (γ τ))
    (hds : DifferentiableAt ℝ Φ.symm (Φ (γ τ))) :
    HasDerivWithinAt (fun t ↦ Φ (γ t)) ((1 : ℝ), B (Φ (γ τ))) s τ := by
  have hd : DifferentiableAt ℝ Φ (γ τ) :=
    hΦ ▸ (hasFDerivAt_levelCoord hf.hasFDerivAt).differentiableAt
  rw [← fderiv_levelPullback hτ hd hds]
  exact hd.hasFDerivAt.comp_hasDerivWithinAt τ hγ

/-- Along an integral curve of the field `Y'` of a coefficient in level coordinates, `f` decreases
at unit speed. -/
theorem hasDerivWithinAt_comp_of_levelPullback (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀)
    {γ : ℝ → E} {τ : ℝ} {s : Set ℝ} (hγ : HasDerivWithinAt γ (Φ.levelPullback B (γ τ)) s τ)
    (hτ : γ τ ∈ Φ.source) (hf : DifferentiableAt ℝ f (γ τ))
    (hds : DifferentiableAt ℝ Φ.symm (Φ (γ τ))) :
    HasDerivWithinAt (fun t ↦ f (γ t)) (-1) s τ := by
  have h := hf.hasFDerivAt.comp_hasDerivWithinAt τ hγ
  rwa [fderiv_apply_levelPullback hΦ hτ hf hds] at h

/-- **Solutions of the coefficient equation give integral curves.** If `z` is an integral curve on
`s` of the time-dependent field `(τ, w) ↦ B (τ, w)` whose graph stays in the target of `Φ`, on
which `Φ⁻¹` is differentiable, then `τ ↦ Φ⁻¹ (τ, z τ)` is an integral curve on `s` of the field
`Y'` of the coefficient `B`. -/
theorem isIntegralCurveOn_symm_levelPullback {z : ℝ → G} {s : Set ℝ}
    (hz : IsIntegralCurveOn z (fun τ w ↦ B (τ, w)) s) (hzs : ∀ τ ∈ s, (τ, z τ) ∈ Φ.target)
    (hds : DifferentiableOn ℝ Φ.symm Φ.target) :
    IsIntegralCurveOn (fun t ↦ Φ.symm (t, z t)) (fun _ ↦ Φ.levelPullback B) s :=
  fun τ hτ ↦ hasDerivWithinAt_symm_levelPullback (hz τ hτ) (hzs τ hτ)
    ((hds _ (hzs τ hτ)).differentiableAt (Φ.open_target.mem_nhds (hzs τ hτ)))

/-- **Integral curves are graphs over the level.** Let `γ` be an integral curve, on an open
preconnected set `s` of times, of the field `Y'` of a coefficient `B` in level coordinates `Φ`,
staying in the source of `Φ`, and synchronized with the level at one time `τ₀ ∈ s`:
`f x₀ - f (γ τ₀) = τ₀`. Then it is synchronized at all times, so that in the coordinates of `Φ` it
is the graph `t ↦ (t, z t)` of its transverse coordinate `z t = q (γ t - x₀)`, and `z` is an
integral curve on `s` of the time-dependent field `(τ, w) ↦ B (τ, w)`. -/
theorem levelCoord_eq_and_isIntegralCurveOn_of_levelPullback
    (hΦ : (Φ : E → ℝ × G) = levelCoord f q x₀) {γ : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hγ : IsIntegralCurveOn γ (fun _ ↦ Φ.levelPullback B) s)
    (hγs : MapsTo γ s Φ.source) (hf : DifferentiableOn ℝ f Φ.source)
    (hds : DifferentiableOn ℝ Φ.symm Φ.target) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hlev : f x₀ - f (γ τ₀) = τ₀) :
    (∀ t ∈ s, Φ (γ t) = (t, q (γ t - x₀))) ∧
      IsIntegralCurveOn (fun t ↦ q (γ t - x₀)) (fun τ w ↦ B (τ, w)) s := by
  -- In the coordinates of `Φ`, the curve has velocity `(1, B)`.
  have hD (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun t ↦ Φ (γ t)) ((1 : ℝ), B (Φ (γ t))) t :=
    (hasDerivWithinAt_levelCoord_levelPullback hΦ (hγ t ht) (hγs ht)
      ((hf _ (hγs ht)).differentiableAt (Φ.open_source.mem_nhds (hγs ht)))
      ((hds _ (Φ.map_source (hγs ht))).differentiableAt
        (Φ.open_target.mem_nhds (Φ.map_source (hγs ht))))).hasDerivAt (hs.mem_nhds ht)
  have hD₁ (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun t ↦ (Φ (γ t)).1) 1 t :=
    hasFDerivAt_fst.comp_hasDerivAt (f := fun t ↦ Φ (γ t)) t (hD t ht)
  have hD₂ (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun t ↦ (Φ (γ t)).2) (B (Φ (γ t))) t :=
    hasFDerivAt_snd.comp_hasDerivAt (f := fun t ↦ Φ (γ t)) t (hD t ht)
  -- Its level has the same derivative as the time and agrees with it at `τ₀`.
  have hlevel : EqOn (fun t ↦ (Φ (γ t)).1) id s :=
    hs.eqOn_of_deriv_eq hs' (fun t ht ↦ (hD₁ t ht).differentiableAt.differentiableWithinAt)
      differentiableOn_id (fun t ht ↦ by rw [(hD₁ t ht).deriv, deriv_id]) hτ₀
      (by simp [hΦ, hlev])
  have hgraph (t : ℝ) (ht : t ∈ s) : Φ (γ t) = (t, q (γ t - x₀)) :=
    Prod.ext (hlevel ht) (by simp [hΦ])
  refine ⟨hgraph, fun t ht ↦ ?_⟩
  have h := (hD₂ t ht).hasDerivWithinAt (s := s)
  simp only [hgraph t ht] at h
  simpa [hΦ] using h

/-- **Slab coordinates for a field decreasing `f`.** Let `f` be `C^(n+1)` and `V` be `C^n` on an
open set `U ∋ x₀` on which `α(V) = -Df (V)` does not vanish, and let `(Df(x₀), q)` be invertible.
Then there are level coordinates `Φ` around `x₀`, `C^(n+1)` with `C^(n+1)` inverse and source in
`U`, such that:

* the transverse coefficient `B = q ∘ (V / α(V)) ∘ Φ⁻¹` is `C^n` on the target, and its field is
  the normalization `V / α(V)` on the source;
* the field `Y'` of any coefficient `B'` which is `C^n` on the target is `C^n` on the source,
  with `α(Y') = 1`. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_levelCoord_levelPullback [CompleteSpace E]
    (hf : ContDiffOn ℝ (n + 1) f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : ContDiffOn ℝ n V U)
    (ha : ∀ x ∈ U, fderiv ℝ f x (V x) ≠ 0) (hq : ((fderiv ℝ f x₀).prod q).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E (ℝ × G), (Φ : E → ℝ × G) = levelCoord f q x₀ ∧
      x₀ ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ (n + 1) Φ Φ.source ∧
      ContDiffOn ℝ (n + 1) Φ.symm Φ.target ∧
      ContDiffOn ℝ n (fun y ↦ q (levelNormalizedField f V (Φ.symm y))) Φ.target ∧
      EqOn (Φ.levelPullback fun y ↦ q (levelNormalizedField f V (Φ.symm y)))
        (levelNormalizedField f V) Φ.source ∧
      ∀ B' : ℝ × G → G, ContDiffOn ℝ n B' Φ.target →
        ContDiffOn ℝ n (Φ.levelPullback B') Φ.source ∧
          ∀ x ∈ Φ.source, fderiv ℝ f x (Φ.levelPullback B' x) = -1 := by
  obtain ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs⟩ :=
    hf.exists_openPartialHomeomorph_levelCoord hU hx₀ le_add_self hq
  have hfd (x : E) (hx : x ∈ Φ.source) : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΦU hx))
  have hsd (x : E) (hx : x ∈ Φ.source) : DifferentiableAt ℝ Φ.symm (Φ x) :=
    (hΦs.differentiableOn (by simp)).differentiableAt
      (Φ.open_target.mem_nhds (Φ.map_source hx))
  refine ⟨Φ, hΦ, hx₀Φ, hΦU, hΦc, hΦs,
    contDiffOn_levelNormalizedField_symm hΦU hU (hΦs.of_le le_self_add) hf hV ha,
    fun x hx ↦ levelPullback_levelNormalizedField hΦ hx (hfd x hx) (hsd x hx) (ha x (hΦU hx)),
    fun B' hB' ↦ ⟨contDiffOn_levelPullback (hΦc.of_le le_self_add) hΦs hB',
      fun x hx ↦ fderiv_apply_levelPullback hΦ hx (hfd x hx) (hsd x hx)⟩⟩

end OpenPartialHomeomorph
