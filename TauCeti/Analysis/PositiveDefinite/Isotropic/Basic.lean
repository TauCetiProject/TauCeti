/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.TwoVector
import TauCeti.Analysis.PositiveDefinite.CompletelyMonotone
import TauCeti.Analysis.PositiveDefinite.RealValued

/-!
# Isotropic correlation functions

A function `φ` on `[0, ∞)` is an *isotropic correlation function on `ℝ^d`* if it is continuous
on `[0, ∞)`, `φ(0) = 1`, and `x ↦ φ(‖x‖)` is positive definite on `ℝ^d`; these functions form
the class `Φ_d = TauCeti.isotropicClass d`. The class `Φ_∞ = TauCeti.isotropicClassInf` of the
functions valid in every dimension is the intersection of the `Φ_d`, `d ≥ 1`.

A function `φ` with `φ(0) = 1` for which `t ↦ φ(√t)` is continuous and completely monotone on
`[0, ∞)` lies in `Φ_∞`: by Bernstein's theorem `φ(√t)` is a mixture of the exponentials `e^{-rt}`,
so `φ(‖x‖)` is a mixture of the Gaussians `e^{-r‖x‖²}`, positive definite in every dimension.
By Schoenberg's theorem these are all the members of `Φ_∞`. The condition holds for every
continuous completely monotone `φ` with `φ(0) = 1`, since `√·` is a Bernstein function, and for the
powered exponential `e^{-c|t|^α}` (`c ≥ 0`) and the generalized Cauchy family
`(1 + |t|^α)^{-β/α}` (`β ≥ 0`) for `0 < α ≤ 2`, since `t^{α/2}` is a Bernstein function for `α ≤ 2`.

In a fixed dimension, positive definiteness on finitely many points already bounds a member of
`Φ_d` from below. The `d + 1` vertices of a regular simplex with edge `t` give `φ(t) ≥ -1/d`. A
value `φ(t₀) = 1` at `t₀ > 0` means perfect correlation at distance `t₀`, which makes every vector
of norm `t₀` a period of `φ(‖·‖)`; for `d ≥ 2`, isosceles triangles then propagate the value `1`
to every distance, so `φ ≡ 1`. The correlation `cos ∈ Φ_1` shows that `d ≥ 2` is needed.

## Main definitions

* `TauCeti.isotropicClass d`: the class `Φ_d`.
* `TauCeti.isotropicClassInf`: the class `Φ_∞ = ⋂_{d ≥ 1} Φ_d`.

## Main statements

* `TauCeti.isotropicClass_antitone`: `Φ_n ⊆ Φ_m` for `m ≤ n`.
* `TauCeti.mem_isotropicClass_of_completelyMonotone_sqrt`,
  `TauCeti.mem_isotropicClassInf_of_completelyMonotone_sqrt`: `φ(0) = 1` and `t ↦ φ(√t)`
  continuous completely monotone give `φ ∈ Φ_d` for every `d`, and `φ ∈ Φ_∞`.
* `TauCeti.mem_isotropicClassInf_iff_completelyMonotone_sqrt`: Schoenberg's characterization of
  `Φ_∞` by the complete monotonicity of `t ↦ φ(√t)`.
* `TauCeti.mem_isotropicClassInf_of_completelyMonotone`: every continuous completely monotone `φ`
  with `φ(0) = 1` lies in `Φ_∞`.
* `TauCeti.exp_neg_rpow_mem_isotropicClassInf`: the powered exponential family.
* `TauCeti.cauchyType_mem_isotropicClassInf`: the generalized Cauchy family.
* `TauCeti.neg_inv_le_of_mem_isotropicClass`: the simplex bound `φ ≥ -1/d` for `φ ∈ Φ_d`.
* `TauCeti.eq_one_of_mem_isotropicClass`: for `d ≥ 2`, a member of `Φ_d` equal to `1` at some
  `t₀ > 0` is identically `1` on `[0, ∞)`.

## References

* T. Gneiting, *Strictly and non-strictly positive definite functions on spheres*, Bernoulli 19
  (2013), Table 2, p. 1330.
* T. Gneiting, *Nonseparable, stationary covariance functions for space–time data*, Journal of
  the American Statistical Association 97 (2002), (9), p. 593.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, pp. 72–73.
* I. J. Schoenberg, *Metric spaces and completely monotone functions*, Annals of Mathematics 39
  (1938), 811–841.
* B. Matérn, *Spatial Variation*, 2nd ed., Lecture Notes in Statistics 36, Springer, 1986, p. 13.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 5.7.1,
  p. 115.

The definitions and the completely monotone members follow `MSSS/RandomFields/Isotropic.lean`
(`MSSS.isotropicClass`, `MSSS.isotropicClassInf`,
`MSSS.mem_isotropicClassInf_of_completelyMonotone`, `MSSS.exp_neg_rpow_mem_isotropicClassInf`,
`MSSS.cauchyType_mem_isotropicClassInf`) of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), where the two families are proved for `α ≤ 1`.
-/

public section

noncomputable section

open Set
open scoped ComplexOrder

namespace TauCeti

/-- The class `Φ_d` of isotropic correlation functions on `ℝ^d`: the `φ` continuous on `[0, ∞)`
with `φ(0) = 1` for which `x ↦ φ(‖x‖)` is positive definite on `ℝ^d`. -/
def isotropicClass (d : ℕ) : Set (ℝ → ℝ) :=
  {φ | ContinuousOn φ (Ici 0) ∧ φ 0 = 1 ∧
    IsPositiveDefiniteSub fun x : EuclideanSpace ℝ (Fin d) ↦ (φ ‖x‖ : ℂ)}

/-- Membership in `Φ_d` unfolded. -/
theorem mem_isotropicClass {d : ℕ} {φ : ℝ → ℝ} :
    φ ∈ isotropicClass d ↔ ContinuousOn φ (Ici 0) ∧ φ 0 = 1 ∧
      IsPositiveDefiniteSub fun x : EuclideanSpace ℝ (Fin d) ↦ (φ ‖x‖ : ℂ) :=
  Iff.rfl

/-- On the line, membership in `Φ_1` amounts to continuity on `[0, ∞)`, normalization at
zero and positive definiteness of the even extension `x ↦ φ |x|`. -/
theorem mem_isotropicClass_one {φ : ℝ → ℝ} :
    φ ∈ isotropicClass 1 ↔ ContinuousOn φ (Ici 0) ∧ φ 0 = 1 ∧
      IsPositiveDefiniteSub fun x : ℝ ↦ (φ |x| : ℂ) := by
  let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  rw [mem_isotropicClass, ← IsPositiveDefiniteSub.comp_addEquiv_iff e.toLinearEquiv.toAddEquiv]
  have h (x : ℝ) : ‖e.toLinearEquiv.toAddEquiv x‖ = |x| :=
    (e.norm_map x).trans (Real.norm_eq_abs x)
  simp only [h]

/-- A member `φ` of `Φ_d` gives the positive semidefinite real kernel `φ (‖x - y‖)` on `ℝ^d`. -/
theorem posSemidef_of_mem_isotropicClass {d : ℕ} {φ : ℝ → ℝ} (hφ : φ ∈ isotropicClass d) :
    Matrix.PosSemidef fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖ :=
  (isPositiveDefiniteSub_ofReal_iff_posSemidef
    (C := fun x : EuclideanSpace ℝ (Fin d) ↦ φ ‖x‖)).1 hφ.2.2

/-- Membership in `Φ_d` only depends on the values on `[0, ∞)`. -/
theorem mem_isotropicClass_congr {d : ℕ} {φ ψ : ℝ → ℝ} (h : EqOn φ ψ (Ici 0)) :
    φ ∈ isotropicClass d ↔ ψ ∈ isotropicClass d := by
  simp only [mem_isotropicClass, continuousOn_congr h, h self_mem_Ici,
    h (mem_Ici.2 (norm_nonneg (_ : EuclideanSpace ℝ (Fin d))))]

/-- **The classes are nested**: `Φ_n ⊆ Φ_m` for `m ≤ n`, by restriction to `ℝ^m ⊆ ℝ^n`. -/
theorem isotropicClass_antitone : Antitone isotropicClass := by
  intro m n hmn φ hφ
  refine ⟨hφ.1, hφ.2.1, ?_⟩
  let L := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hmn)
  simpa only [LinearIsometry.norm_map, LinearMap.toAddMonoidHom_coe, LinearIsometry.coe_toLinearMap]
    using hφ.2.2.comp_addMonoidHom L.toLinearMap.toAddMonoidHom

/-- The class `Φ_∞ = ⋂_{d ≥ 1} Φ_d` of the isotropic correlation functions valid in every
dimension. -/
def isotropicClassInf : Set (ℝ → ℝ) :=
  ⋂ d : ℕ, isotropicClass (d + 1)

/-- A function lies in `Φ_∞` exactly when it lies in `Φ_{d+1}` for every `d`. -/
theorem mem_isotropicClassInf {φ : ℝ → ℝ} :
    φ ∈ isotropicClassInf ↔ ∀ d : ℕ, φ ∈ isotropicClass (d + 1) :=
  mem_iInter

/-- **The completely monotone criterion, in one dimension `d`.** If `φ(0) = 1` and `t ↦ φ(√t)`
is continuous and completely monotone on `[0, ∞)`, then `φ ∈ Φ_d`. -/
theorem mem_isotropicClass_of_completelyMonotone_sqrt {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi fun t ↦ φ (Real.sqrt t)) (h0 : φ 0 = 1) (d : ℕ) :
    φ ∈ isotropicClass d := by
  -- on `[0, ∞)`, `φ` is `t ↦ φ(√(t²))`
  have hc : ContinuousOn φ (Ici 0) :=
    (hφ.continuousOn.comp (continuous_pow 2).continuousOn fun t _ ↦ mem_Ici.2 (sq_nonneg t)).congr
      fun t ht ↦ by simp [Real.sqrt_sq (mem_Ici.1 ht)]
  refine ⟨hc, h0, ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi
      (E := EuclideanSpace ℝ (Fin d)) hφ

/-- **The completely monotone criterion, sufficiency** (Gneiting (2002), (9)): if `φ(0) = 1`
and `t ↦ φ(√t)` is continuous and completely monotone on `[0, ∞)`, then `φ ∈ Φ_∞`. -/
theorem mem_isotropicClassInf_of_completelyMonotone_sqrt {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi fun t ↦ φ (Real.sqrt t)) (h0 : φ 0 = 1) :
    φ ∈ isotropicClassInf :=
  mem_isotropicClassInf.2 fun d ↦ mem_isotropicClass_of_completelyMonotone_sqrt hφ h0 (d + 1)

/-- **The completely monotone criterion** (Schoenberg): `φ ∈ Φ_∞` exactly when `φ(0) = 1` and
`t ↦ φ(√t)` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`. -/
theorem mem_isotropicClassInf_iff_completelyMonotone_sqrt {φ : ℝ → ℝ} :
    φ ∈ isotropicClassInf ↔
      φ 0 = 1 ∧ IsContinuousCompletelyMonotoneOnIoi fun t ↦ φ (Real.sqrt t) := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_isotropicClassInf_of_completelyMonotone_sqrt h.2 h.1⟩
  rw [mem_isotropicClassInf] at h
  have hc : ContinuousWithinAt (fun t ↦ φ (Real.sqrt t)) (Ici 0) 0 :=
    (h 0).1.comp Real.continuous_sqrt.continuousOn (fun t _ ↦ mem_Ici.2 (Real.sqrt_nonneg t))
      0 self_mem_Ici
  refine ⟨(h 0).2.1,
    ((posSemidef_sq_norm_iff _ hc).1 fun d ↦ ?_).isContinuousCompletelyMonotoneOnIoi hc⟩
  simp only [Real.sqrt_sq (norm_nonneg _)]
  cases d with
  | zero =>
    -- `ℝ^0` is a single point, which embeds isometrically in `ℝ^1`
    refine (congrArg Matrix.PosSemidef ?_).mp
      ((posSemidef_of_mem_isotropicClass (h 0)).submatrix fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0)
    ext x y
    simp [Matrix.submatrix, Subsingleton.elim x y]
  | succ d => exact posSemidef_of_mem_isotropicClass (h d)

/-- **Completely monotone correlations lie in `Φ_∞`.** A function that is continuous and
completely monotone on `[0, ∞)` with `φ(0) = 1` lies in `Φ_∞`, since `t ↦ φ(√t)` is the
composition with the Bernstein function `√·`. -/
theorem mem_isotropicClassInf_of_completelyMonotone {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi φ) (h0 : φ 0 = 1) :
    φ ∈ isotropicClassInf := by
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt ?_ h0
  simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
    hφ.comp_isBernsteinFunction (isBernsteinFunction_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))

/-- **The powered exponential family** (Gneiting (2013), Table 2): `t ↦ e^{-c|t|^α}` lies in
`Φ_∞` for `c ≥ 0` and `0 < α ≤ 2`, since `t ↦ e^{-c t^{α/2}}` is completely monotone. -/
theorem exp_neg_rpow_mem_isotropicClassInf {c α : ℝ} (hc : 0 ≤ c) (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) : (fun t ↦ Real.exp (-c * |t| ^ α)) ∈ isotropicClassInf := by
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt
    ((isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow (s := α / 2) hc (by positivity)
      (by linarith)).congr fun t ht ↦ ?_) ?_
  · simp only [abs_of_nonneg (Real.sqrt_nonneg t), Real.rpow_div_two_eq_sqrt α (mem_Ici.1 ht)]
  · simp [Real.zero_rpow hα₀.ne']

/-- **The generalized Cauchy family** (Gneiting (2013), Table 2): `t ↦ (1 + |t|^α)^{-β/α}` lies
in `Φ_∞` for `0 ≤ α ≤ 2` and `β ≥ 0`, since `t ↦ (1 + t^{α/2})^{-β/α}` is the completely monotone
`u ↦ u^{-β/α}` composed with the Bernstein function `t ↦ 1 + t^{α/2}`. At `α = 0` the exponent
`-β/α` is `0` and the function is the constant `1`. -/
theorem cauchyType_mem_isotropicClassInf {α β : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) (hβ : 0 ≤ β) :
    (fun t ↦ (1 + |t| ^ α) ^ (-β / α)) ∈ isotropicClassInf := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + t ^ (α / 2) := by positivity
  have hcm : IsContinuousCompletelyMonotoneOnIoi fun t ↦ (1 + t ^ (α / 2)) ^ (-(β / α)) :=
    isContinuousCompletelyMonotoneOnIoi_iff.2
      ⟨(continuousOn_const.add (Real.continuous_rpow_const (by positivity)).continuousOn).rpow_const
        fun t ht ↦ Or.inl (hpos t (mem_Ici.1 ht)).ne',
      (isCompletelyMonotoneOnIoi_rpow_neg (div_nonneg hβ hα₀)).comp_isBernsteinFunction
        ((isBernsteinFunction_rpow (by positivity) (by linarith)).const_add zero_le_one)
        fun t ht ↦ hpos t ht.le⟩
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt (hcm.congr fun t ht ↦ ?_) ?_
  · simp only [abs_of_nonneg (Real.sqrt_nonneg t), Real.rpow_div_two_eq_sqrt α (mem_Ici.1 ht),
      neg_div]
  · rcases hα₀.eq_or_lt with rfl | hα
    · simp
    · simp [Real.zero_rpow hα.ne']

/-! ### Lower bounds in a fixed dimension -/

/-- **The simplex bound** (Matérn, p. 13; Adler–Taylor, Theorem 5.7.1): a member of `Φ_d`,
`d ≥ 1`, is at least `-1/d` on `[0, ∞)`. The `d + 1` vertices of a regular simplex with edge `t`
in `ℝ^d` give `(d + 1)(1 + d φ(t)) ≥ 0`. -/
theorem neg_inv_le_of_mem_isotropicClass {d : ℕ} (hd : 1 ≤ d) {φ : ℝ → ℝ}
    (hφ : φ ∈ isotropicClass d) {t : ℝ} (ht : 0 ≤ t) : -(d : ℝ)⁻¹ ≤ φ t := by
  have h := neg_div_le_of_posSemidef_sq_norm hd (ψ := fun s ↦ φ √s) (t := t ^ 2)
    (by simpa only [Real.sqrt_sq (norm_nonneg _)] using posSemidef_of_mem_isotropicClass hφ)
    (sq_nonneg t)
  simpa [hφ.2.1, Real.sqrt_sq ht] using h

/-- Perfect correlation at distance `a` in dimension `d ≥ 2` gives `φ = 1` on `[0, 2a]`:
every `y` with `‖y‖ = a` is a period of `φ(‖·‖)`, and the isosceles triangle with legs `a` and base
`r ≤ 2a` gives `φ(r) = φ(a)`. -/
private theorem eq_one_of_mem_isotropicClass_of_le_two_mul {d : ℕ} (hd : 2 ≤ d) {φ : ℝ → ℝ}
    (hφ : φ ∈ isotropicClass d) {a : ℝ} (hφa : φ a = 1) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r ≤ 2 * a) : φ r = 1 := by
  have ha : 0 ≤ a := by linarith
  set e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have ho : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hnorm (u w : ℝ) :
      ‖u • e ⟨0, by omega⟩ + w • e ⟨1, by omega⟩‖ = √(u ^ 2 + w ^ 2) := by
    have := norm_smul_add_smul_sq (𝕜 := ℝ) (by simpa using ho.2 h01) u w
    rw [← Real.sqrt_sq (norm_nonneg _)]
    simpa [ho.1] using congrArg Real.sqrt this
  set h := √(a ^ 2 - (r / 2) ^ 2)
  have hh : h ^ 2 = a ^ 2 - (r / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the apex `z` and the leg `y` of the isosceles triangle `0, z, z + y = r e₀`
  set z := (r / 2) • e ⟨0, by omega⟩ + h • e ⟨1, by omega⟩
  set y := (r / 2) • e ⟨0, by omega⟩ + (-h) • e ⟨1, by omega⟩
  have hz : ‖z‖ = a := by
    rw [hnorm, hh]
    simpa using Real.sqrt_sq ha
  have hy : ‖y‖ = a := by
    rw [hnorm, neg_sq, hh]
    simpa using Real.sqrt_sq ha
  have hzy : z + y = r • e ⟨0, by omega⟩ + (0 : ℝ) • e ⟨1, by omega⟩ := by
    simp only [z, y, zero_smul, add_zero, neg_smul]
    rw [add_add_add_comm, ← add_smul, add_halves, add_neg_cancel, add_zero]
  have hper := hφ.2.2.periodic (h := y) (by simp [hy, hφa, hφ.2.1])
  have := hper z
  simp only at this
  rw [hzy, hnorm, hz] at this
  simpa [Real.sqrt_sq hr₀, hφa] using this

/-- **Rigidity** (Matérn, p. 13): for `d ≥ 2`, a member of `Φ_d` with `φ(t₀) = 1` at some
`t₀ > 0` is identically `1` on `[0, ∞)`. Perfect correlation at a distance `a > 0` forces
`φ = 1` on `[0, 2a]`, and doubling the distance reaches every `t ≥ 0`. For `d = 1` the
correlation `cos` is a counterexample at `t₀ = 2π`. -/
theorem eq_one_of_mem_isotropicClass {d : ℕ} (hd : 2 ≤ d) {φ : ℝ → ℝ}
    (hφ : φ ∈ isotropicClass d) {t₀ : ℝ} (ht₀ : 0 < t₀) (h1 : φ t₀ = 1) :
    ∀ t, 0 ≤ t → φ t = 1 := by
  have hpow (n : ℕ) : φ (2 ^ n * t₀) = 1 := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      exact eq_one_of_mem_isotropicClass_of_le_two_mul hd hφ ih (by positivity)
        (by rw [pow_succ]; linarith)
  intro t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / t₀) one_lt_two
  refine eq_one_of_mem_isotropicClass_of_le_two_mul hd hφ (hpow n) ht ?_
  have := (div_lt_iff₀ ht₀).1 hn
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

end TauCeti
