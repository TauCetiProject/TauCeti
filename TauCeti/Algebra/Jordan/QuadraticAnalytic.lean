/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.SquareCone
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Regular.SMul
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Quadratic representations, Jordan inversion and the positive cone

Write `P(x)` for `quadratic K x`. For a finite-dimensional formally real unital commutative Jordan
algebra `J` over a real closed field, `P(x)` is invertible exactly when `x` is, and then its inverse
is `P(x⁻¹)`. Over `ℝ` the trace form makes `J` a Euclidean space, in which Jordan inversion is
differentiable at every invertible `z` with derivative `-P(z)⁻¹`, and `P(x)` preserves the cone of
squares.

Invertibility of `x` is written `(0 : K) ∉ spectralEigenvalues K x`, as for `jordanInv`.

## Main definitions

* `TauCeti.Jordan.WithTraceInner J`: a copy of `J` with the inner product `traceForm ℝ`.
* `TauCeti.Jordan.posCone K J`: the elements whose spectral eigenvalues are all positive.
* `TauCeti.Jordan.jordanExp`: the Jordan exponential `spectralMap ℝ Real.exp`.

## Main results

* `TauCeti.Jordan.isProj_quadratic`: for an idempotent `c`, `P(c)` is the projection onto the
  Peirce `1`-space of `c`.
* `TauCeti.Jordan.quadratic_npowRec`: `P(x ^ n) = P(x) ^ n`.
* `TauCeti.Jordan.isUnit_quadratic_iff` and `TauCeti.Jordan.ringInverse_quadratic`: `P(x)` is
  invertible iff `x` is, and then its inverse is `P(x⁻¹)`.
* `TauCeti.Jordan.isUnit_quadratic_apply_iff` and `TauCeti.Jordan.jordanInv_quadratic`: `P(x) y` is
  invertible iff `x` and `y` are, and then `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`.
* `TauCeti.Jordan.hasFDerivAt_jordanInv`: at an invertible `z`, Jordan inversion has Fréchet
  derivative `-P(z)⁻¹`.
* `TauCeti.Jordan.quadratic_jordanExp_half`: `P(exp(u/2)) = exp(L_u)`.
* `TauCeti.Jordan.range_jordanExp`: the exponential maps `J` onto the positive cone.
* `TauCeti.Jordan.quadratic_mem_squareCone`: `P(x)` maps squares to squares, for every `x`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3 and III.2.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

/-! ## Algebraic properties of the quadratic representation -/

section Algebraic

section Idempotent

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] {c : J}

/-- For an idempotent `c`, `P(c)` is the polynomial `peirceOne R c = 2 L_c² - L_c` in left
multiplication by `c`. This needs neither the Jordan identity nor an inverse of `2`. With both,
`P(c)` is a projection, see `isProj_quadratic`. -/
theorem quadratic_eq_peirceOne (hc : IsIdempotentElem c) : quadratic R c = peirceOne R c := by
  ext y
  simp [quadratic_apply, peirceOne_apply, hc.eq]

/-- For an idempotent `c` of a commutative Jordan algebra over a ring in which `2` is invertible,
`P(c)` is the projection onto the Peirce `1`-space of `c`. -/
theorem isProj_quadratic [Invertible (2 : R)] [IsCommJordan J] (hc : IsIdempotentElem c) :
    LinearMap.IsProj (peirceSpace R c 1) (quadratic R c) := by
  simpa only [quadratic_eq_peirceOne hc, peirceProjections_zero, peirceSpaces_zero] using
    isProj_peirceProjections (R := R) hc.eq 0

end Idempotent

/-- A multiplicative linear map intertwines the quadratic representations. -/
theorem map_quadratic {R J J' F : Type*} [CommSemiring R] [NonUnitalNonAssocRing J] [Module R J]
    [SMulCommClass R J J] [NonUnitalNonAssocRing J'] [Module R J'] [SMulCommClass R J' J']
    [FunLike F J J'] [NonUnitalRingHomClass F J J'] [MulActionHomClass F R J J']
    (f : F) (x y : J) : f (quadratic R x y) = quadratic R (f x) (f y) := by
  simp [quadratic_apply]

/-- For a multiplicative linear equivalence `e`, `P(e x) = e ∘ P(x) ∘ e⁻¹`. -/
theorem quadratic_map_equiv {R J J' : Type*} [CommSemiring R] [NonUnitalNonAssocRing J]
    [Module R J] [SMulCommClass R J J] [NonUnitalNonAssocRing J'] [Module R J']
    [SMulCommClass R J' J'] (e : J ≃ₗ[R] J') (hmul : ∀ a b : J, e (a * b) = e a * e b) (x : J) :
    quadratic R (e x) = e.toLinearMap ∘ₗ quadratic R x ∘ₗ e.symm.toLinearMap := by
  ext z
  simp [quadratic_apply, hmul]

section FundamentalFormula

variable {R J : Type*} [CommSemiring R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]
  [IsCommJordan J]

/-- If doubling is injective on `J`, the quadratic representation commutes with powers:
`P(x ^ n) = P(x) ^ n`. Powers in `J` are `npowRec`, since `J` is not associative. -/
theorem quadratic_npowRec (h₂ : IsSMulRegular J (2 : ℕ)) (x : J) (n : ℕ) :
    quadratic R (npowRec n x) = quadratic R x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [npowRec]
  | one => simp [npowRec]
  | more n ih _ =>
    have step : npowRec (n + 2) x = quadratic R x (npowRec n x) := by
      have h : npowRec (n + 2) x = x * x * npowRec n x := by
        rw [Jordan.npowRec_add h₂ x n 2, mul_comm (npowRec n x)]
        simp [npowRec]
      have h' : x * (x * npowRec n x) = npowRec (n + 2) x := by
        rw [mul_comm x (npowRec n x), mul_comm x, npowRec, npowRec]
      rw [quadratic_apply, h', ← h, two_smul, add_sub_cancel_right]
    rw [step, fundamentalFormula R h₂, ih, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      pow_succ, pow_succ' _ n]
    simp only [mul_assoc]

/-- If doubling is injective on `J`, then `P(P(x) y)` is invertible iff both `P(x)` and `P(y)` are.
No finiteness is needed. -/
theorem isUnit_quadratic_apply_iff (h₂ : IsSMulRegular J (2 : ℕ)) (x y : J) :
    IsUnit (quadratic R (quadratic R x y)) ↔ IsUnit (quadratic R x) ∧ IsUnit (quadratic R y) := by
  rw [fundamentalFormula R h₂, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul (hy.mul hx)⟩
  obtain ⟨u, hu⟩ := id h
  have hx : IsUnit (quadratic R x) := isUnit_iff_exists_and_exists.mpr
    ⟨⟨quadratic R y * quadratic R x * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
      ⟨↑u⁻¹ * (quadratic R x * quadratic R y), by
        rw [mul_assoc, mul_assoc, ← hu, Units.inv_mul]⟩⟩
  obtain ⟨v, hv⟩ := id hx
  rw [← hv, Units.isUnit_units_mul, Units.isUnit_mul_units] at h
  exact ⟨hx, h⟩

end FundamentalFormula

section PeirceBlock

variable {ι R J : Type*} [Fintype ι] [CommRing R] [Invertible (2 : R)] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] {p : ι → J}

private theorem linearMap_ext_peirceBlock [DecidableEq ι] (hp : IsCompleteSystem p)
    {f g : J →ₗ[R] J} (hfg : ∀ i j : ι, ∀ y ∈ peirceBlock R p s(i, j), f y = g y) : f = g := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← iSup_peirceBlock_eq_top (R := R) hp]
  refine iSup_le fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j => exact hfg i j

/-- On combinations of one complete system of idempotents, `P` is multiplicative. -/
theorem quadratic_mul_of_same_system (hp : IsCompleteSystem p) (a b : ι → R) :
    quadratic R (∑ k, a k • p k) ∘ₗ quadratic R (∑ k, b k • p k) =
      quadratic R ((∑ k, a k • p k) * (∑ k, b k • p k)) := by
  classical
  rw [hp.sum_smul_mul_sum_smul]
  refine linearMap_ext_peirceBlock hp fun i j y hy ↦ ?_
  rw [LinearMap.comp_apply, quadratic_sum_smul_of_mem_peirceBlock hp b hy, map_smul,
    quadratic_sum_smul_of_mem_peirceBlock hp a hy,
    quadratic_sum_smul_of_mem_peirceBlock hp (fun k ↦ a k * b k) hy, smul_smul]
  congr 1
  ring

end PeirceBlock

section RealClosed

variable {K J : Type*} [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- `P(x) x⁻¹ = x`, also at singular `x`, where `jordanInv` fixes the zero eigenvalue. -/
@[simp]
theorem quadratic_jordanInv_self (x : J) : quadratic K x (jordanInv K x) = x := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  rw [jordanInv_eq_sum_of_isCompleteSystem hp hrep, hrep, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : p i ∈ peirceBlock K p s(i, i) :=
    mem_peirceBlock_diag.mpr (hp.isIdempotentElem i).eq
  rw [map_smul, quadratic_sum_smul_of_mem_peirceBlock hp a hpi, smul_smul]
  by_cases ha : a i = 0
  · simp [ha]
  · simp [inv_mul_cancel_left₀ ha]

/-- `P(x⁻¹) x = x⁻¹`, also at singular `x`. -/
@[simp]
theorem quadratic_jordanInv_apply_self (x : J) :
    quadratic K (jordanInv K x) x = jordanInv K x := by
  simpa only [jordanInv_jordanInv] using quadratic_jordanInv_self (K := K) (jordanInv K x)

/-- For invertible `x`, `P(x⁻¹)` is a left inverse of `P(x)`. -/
theorem quadratic_jordanInv_comp_quadratic {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    quadratic K (jordanInv K x) ∘ₗ quadratic K x = LinearMap.id := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  have hinv : jordanInv K x = ∑ i, (a i)⁻¹ • p i := jordanInv_eq_sum_of_isCompleteSystem hp hrep
  have h1 : jordanInv K x * x = 1 := (mul_comm _ _).trans (mul_jordanInv_eq_one hx)
  rw [hinv, hrep, quadratic_mul_of_same_system hp, ← hinv, ← hrep, h1, quadratic_one]
  rfl

/-- For invertible `x`, `P(x⁻¹)` is a right inverse of `P(x)`. -/
theorem quadratic_comp_quadratic_jordanInv {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    quadratic K x ∘ₗ quadratic K (jordanInv K x) = LinearMap.id := by
  have hinv : (0 : K) ∉ spectralEigenvalues K (jordanInv K x) :=
    zero_notMem_spectralEigenvalues_of_mul_eq_one
      ((mul_comm _ _).trans (mul_jordanInv_eq_one hx))
  simpa only [jordanInv_jordanInv] using quadratic_jordanInv_comp_quadratic hinv

private def quadraticUnit {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) : (Module.End K J)ˣ :=
  ⟨quadratic K x, quadratic K (jordanInv K x),
    quadratic_comp_quadratic_jordanInv hx, quadratic_jordanInv_comp_quadratic hx⟩

/-- `P(x)` is invertible iff `0` is not an eigenvalue of `x`. -/
theorem isUnit_quadratic_iff (x : J) :
    IsUnit (quadratic K x) ↔ (0 : K) ∉ spectralEigenvalues K x := by
  classical
  refine ⟨fun hunit h0 ↦ ?_, fun hx ↦ ⟨quadraticUnit hx, rfl⟩⟩
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  obtain ⟨i, hi⟩ := (mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep).mp h0
  have hpi : p i ∈ peirceBlock K p s(i, i) :=
    mem_peirceBlock_diag.mpr (hp.isIdempotentElem i).eq
  have hzero : quadratic K x (p i) = 0 := by
    rw [hrep, quadratic_sum_smul_of_mem_peirceBlock hp a hpi, hi, mul_zero, zero_smul]
  exact hp.nonzero i
    (((Module.End.isUnit_iff _).mp hunit).injective (hzero.trans (map_zero _).symm))

/-- `P(x)` is invertible iff `x` has a Jordan inverse, that is, some `y` with `x * y = 1` and
`x * x * y = x`. -/
theorem isUnit_quadratic_iff_exists_jordanInv (x : J) :
    IsUnit (quadratic K x) ↔ ∃ y : J, x * y = 1 ∧ x * x * y = x :=
  (isUnit_quadratic_iff x).trans (exists_jordanInv_iff x).symm

/-- For invertible `x`, the inverse of `P(x)` is `P(x⁻¹)`. -/
theorem ringInverse_quadratic {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    Ring.inverse (quadratic K x) = quadratic K (jordanInv K x) :=
  Ring.inverse_unit (quadraticUnit hx)

/-- For invertible `w`, `P(w⁻¹) ∘ L_w = L_(w⁻¹)`. -/
theorem quadratic_jordanInv_comp_mulLeft {w : J} (hw : (0 : K) ∉ spectralEigenvalues K w) :
    quadratic K (jordanInv K w) ∘ₗ LinearMap.mulLeft K w =
      LinearMap.mulLeft K (jordanInv K w) := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K w
  have ha (i : Fin n) : a i ≠ 0 := fun h ↦
    hw ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep).mpr ⟨i, h⟩)
  refine linearMap_ext_peirceBlock hp fun i j y hy ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    jordanInv_eq_sum_of_isCompleteSystem hp hrep, hrep, sum_smul_mul_of_mem_peirceBlock hp a hy,
    map_smul, quadratic_sum_smul_of_mem_peirceBlock hp (fun k ↦ (a k)⁻¹) hy,
    sum_smul_mul_of_mem_peirceBlock hp (fun k ↦ (a k)⁻¹) hy, smul_smul]
  congr 1
  field_simp [ha i, ha j]
  ring

/-- `P(x) y` is invertible iff `x` and `y` are, in terms of eigenvalues. -/
theorem zero_notMem_spectralEigenvalues_quadratic_iff (x y : J) :
    (0 : K) ∉ spectralEigenvalues K (quadratic K x y) ↔
      (0 : K) ∉ spectralEigenvalues K x ∧ (0 : K) ∉ spectralEigenvalues K y := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  simpa only [isUnit_quadratic_iff] using
    isUnit_quadratic_apply_iff (R := K) (TauCeti.isSMulRegular_two K J) x y

variable (K) in
/-- `P(x) y` has a Jordan inverse iff `x` and `y` have one. -/
theorem exists_jordanInv_quadratic_iff (x y : J) :
    (∃ z : J, quadratic K x y * z = 1 ∧ quadratic K x y * quadratic K x y * z = quadratic K x y) ↔
      (∃ u : J, x * u = 1 ∧ x * x * u = x) ∧ (∃ v : J, y * v = 1 ∧ y * y * v = y) := by
  simp only [exists_jordanInv_iff (K := K)]
  exact zero_notMem_spectralEigenvalues_quadratic_iff x y

/-- For invertible `x` and `y`, `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`. -/
theorem jordanInv_quadratic {x y : J} (hx : (0 : K) ∉ spectralEigenvalues K x)
    (hy : (0 : K) ∉ spectralEigenvalues K y) :
    jordanInv K (quadratic K x y) = quadratic K (jordanInv K x) (jordanInv K y) := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- Both sides have the same image `P(x) y` under the injective map `P(P(x) y)`.
  have hunit := (isUnit_quadratic_iff (quadratic K x y)).mpr
    ((zero_notMem_spectralEigenvalues_quadratic_iff x y).mpr ⟨hx, hy⟩)
  refine ((Module.End.isUnit_iff _).mp hunit).injective ?_
  have hxx : quadratic K x (quadratic K (jordanInv K x) (jordanInv K y)) = jordanInv K y :=
    LinearMap.congr_fun (quadratic_comp_quadratic_jordanInv hx) (jordanInv K y)
  rw [quadratic_jordanInv_self, fundamentalFormula K (TauCeti.isSMulRegular_two K J),
    LinearMap.comp_apply, LinearMap.comp_apply, hxx, quadratic_jordanInv_self]

end RealClosed

end Algebraic

/-! ## The positive cone -/

section PosCone

private theorem sum_smul_add_smul_one {ι R J : Type*} [Fintype ι] [CommRing R]
    [NonAssocCommRing J] [Module R J] {p : ι → J} (hp : IsCompleteSystem p) (a : ι → R) (t : R) :
    ∑ i, a i • p i + t • (1 : J) = ∑ i, (a i + t) • p i := by
  simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hp.sum_eq_one]

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [NonAssocCommRing J]
  [Module K J] [SMulCommClass K J J] [IsCommJordan J]

variable (K J) in
/-- The positive cone: the elements whose spectral eigenvalues are all positive. -/
@[expose] def posCone : Set J :=
  {x | ∀ μ ∈ spectralEigenvalues K x, 0 < μ}

/-- A combination of a complete system is in the positive cone iff its coefficients are positive. -/
theorem mem_posCone_iff_pos_of_spectral {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → K}
    (hp : IsCompleteSystem p) {x : J} (hx : x = ∑ i, a i • p i) :
    x ∈ posCone K J ↔ ∀ i, 0 < a i := by
  simp [posCone, mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx]

variable [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J]

/-- Elements of the positive cone are squares. -/
theorem mem_squareCone_of_mem_posCone {x : J} (hx : x ∈ posCone K J) : x ∈ squareCone J := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  rw [hrep]
  exact (hp.sum_smul_mem_squareCone_iff a).mpr fun i ↦
    ((mem_posCone_iff_pos_of_spectral hp hrep).mp hx i).le

/-- A square `y * y` is in the positive cone iff `y` is invertible. -/
theorem mul_self_mem_posCone_iff {y : J} :
    y * y ∈ posCone K J ↔ (0 : K) ∉ spectralEigenvalues K y := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K y
  have hsq : y * y = ∑ i, (a i * a i) • p i := by
    rw [hrep, hp.sum_smul_mul_sum_smul]
  simp [mem_posCone_iff_pos_of_spectral hp hsq,
    mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep]

private theorem mem_posCone_of_mem_squareCone {x : J} (hx : x ∈ squareCone J)
    (h0 : (0 : K) ∉ spectralEigenvalues K x) : x ∈ posCone K J := by
  obtain ⟨n, p, a, hp, ha, hrep⟩ := (mem_squareCone_iff_exists_nonneg_spectral K).mp hx
  refine (mem_posCone_iff_pos_of_spectral hp hrep).mpr fun i ↦ (ha i).lt_of_ne' fun hi ↦ ?_
  exact h0 ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep).mpr ⟨i, hi⟩)

private theorem add_smul_one_mem_posCone {x : J} (hx : x ∈ squareCone J) {t : K} (ht : 0 < t) :
    x + t • (1 : J) ∈ posCone K J := by
  obtain ⟨n, p, a, hp, ha, hrep⟩ := (mem_squareCone_iff_exists_nonneg_spectral K).mp hx
  refine (mem_posCone_iff_pos_of_spectral hp
    (hrep ▸ sum_smul_add_smul_one hp a t)).mpr fun i ↦ ?_
  linarith [ha i]

end PosCone

/-! ## The trace inner product -/

section TraceInner

/-- A copy of `J`. For a finite-dimensional formally real unital commutative Jordan algebra over
`ℝ` it carries the inner product `traceForm ℝ`. -/
@[expose] def WithTraceInner (J : Type*) : Type _ := J

instance instAddCommGroupWithTraceInner {J : Type*} [AddCommGroup J] :
    AddCommGroup (WithTraceInner J) := inferInstanceAs (AddCommGroup J)

instance instModuleWithTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J] :
    Module ℝ (WithTraceInner J) := inferInstanceAs (Module ℝ J)

instance instModuleFiniteWithTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J]
    [Module.Finite ℝ J] : Module.Finite ℝ (WithTraceInner J) := inferInstanceAs (Module.Finite ℝ J)

/-- The linear equivalence from `J` to its copy `WithTraceInner J`. -/
@[expose] def toTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J] : J ≃ₗ[ℝ] WithTraceInner J :=
  LinearEquiv.refl ℝ J

/-- The linear equivalence from `WithTraceInner J` back to `J`. -/
@[expose] def ofTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J] : WithTraceInner J ≃ₗ[ℝ] J :=
  LinearEquiv.refl ℝ J

@[simp]
theorem ofTraceInner_toTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J] (x : J) :
    ofTraceInner (toTraceInner x) = x := (rfl)

@[simp]
theorem toTraceInner_ofTraceInner {J : Type*} [AddCommGroup J] [Module ℝ J]
    (x : WithTraceInner J) : toTraceInner (ofTraceInner x) = x := (rfl)

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

variable (J) in
/-- The trace form as an inner product core on `WithTraceInner J`. -/
@[instance_reducible]
def traceInnerCore : InnerProductSpace.Core ℝ (WithTraceInner J) where
  inner x y := traceForm ℝ (ofTraceInner x) (ofTraceInner y)
  conj_inner_symm _ _ := traceForm_comm ℝ _ _
  re_inner_nonneg _ := (posDef_traceForm ℝ (J := J)).nonneg _
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp
  definite _ hx :=
    ofTraceInner.map_eq_zero_iff.mp ((posDef_traceForm ℝ (J := J)).anisotropic _ hx)

/-- The norm `√(traceForm ℝ x x)` on `WithTraceInner J`. -/
instance instNormedAddCommGroupWithTraceInner : NormedAddCommGroup (WithTraceInner J) where
  toAddCommGroup := instAddCommGroupWithTraceInner
  __ := (traceInnerCore J).toNormedAddCommGroup

instance instNormedSpaceWithTraceInner : NormedSpace ℝ (WithTraceInner J) where
  toModule := instModuleWithTraceInner
  norm_smul_le := (InnerProductSpace.ofCore (traceInnerCore J).toCore).norm_smul_le

/-- The inner product `traceForm ℝ` on `WithTraceInner J`. -/
instance instInnerProductSpaceWithTraceInner : InnerProductSpace ℝ (WithTraceInner J) where
  toNormedSpace := instNormedSpaceWithTraceInner
  __ := InnerProductSpace.ofCore (traceInnerCore J).toCore

@[simp]
theorem inner_withTraceInner (x y : WithTraceInner J) :
    inner ℝ x y = traceForm ℝ (ofTraceInner x) (ofTraceInner y) := (rfl)

theorem norm_withTraceInner (x : WithTraceInner J) :
    ‖x‖ = √(traceForm ℝ (ofTraceInner x) (ofTraceInner x)) := (rfl)

/-- Endomorphisms of `J` as continuous endomorphisms of `WithTraceInner J`. -/
def toTraceInnerCLM : Module.End ℝ J ≃ₐ[ℝ] (WithTraceInner J →L[ℝ] WithTraceInner J) :=
  (toTraceInner.conjAlgEquiv ℝ).trans (Module.End.toContinuousLinearMap (WithTraceInner J))

@[simp]
theorem toTraceInnerCLM_apply (f : Module.End ℝ J) (x : WithTraceInner J) :
    toTraceInnerCLM f x = toTraceInner (f (ofTraceInner x)) := (rfl)

/-- The Jordan product as a continuous bilinear map on `WithTraceInner J`. -/
def traceMulCLM : WithTraceInner J →L[ℝ] WithTraceInner J →L[ℝ] WithTraceInner J :=
  LinearMap.toContinuousLinearMap
    (toTraceInnerCLM.toLinearMap ∘ₗ LinearMap.mul ℝ J ∘ₗ ofTraceInner.toLinearMap)

@[simp]
theorem traceMulCLM_apply (x y : WithTraceInner J) :
    traceMulCLM x y = toTraceInner (ofTraceInner x * ofTraceInner y) := (rfl)

/-! ### Topology of the two cones -/

private theorem mem_posCone_of_ball {x y : WithTraceInner J} {ε : ℝ}
    (hx : ofTraceInner x - ε • (1 : J) ∈ squareCone J) (hxy : ‖y - x‖ < ε) :
    ofTraceInner y ∈ posCone ℝ J := by
  obtain ⟨m, q, b, hq, -, hyrep⟩ := spectralResolution ℝ (ofTraceInner y)
  refine (mem_posCone_iff_pos_of_spectral hq hyrep).mpr fun j ↦ ?_
  have hμ : 1 ≤ mulTrace ℝ (q j) :=
    one_le_mulTrace_of_isIdempotentElem ℝ (hq.isIdempotentElem j) (hq.nonzero j)
  have hx := associativeForm_nonneg_of_mem_squareCone (traceForm_assoc ℝ)
    (posDef_traceForm ℝ).nonneg (hq.isIdempotentElem j).mem_squareCone hx
  rw [map_sub, map_smul, traceForm_apply ℝ (q j) 1, mul_one, smul_eq_mul] at hx
  have hq_norm : ‖toTraceInner (q j)‖ ≤ mulTrace ℝ (q j) := by
    rw [norm_withTraceInner, ofTraceInner_toTraceInner, traceForm_apply,
      (hq.isIdempotentElem j).eq]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdiff : |traceForm ℝ (q j) (ofTraceInner (y - x))| < mulTrace ℝ (q j) * ε := by
    have hin := abs_real_inner_le_norm (toTraceInner (q j)) (y - x)
    rw [inner_withTraceInner, ofTraceInner_toTraceInner] at hin
    calc _ ≤ ‖toTraceInner (q j)‖ * ‖y - x‖ := hin
      _ ≤ mulTrace ℝ (q j) * ‖y - x‖ := by gcongr
      _ < mulTrace ℝ (q j) * ε := by gcongr
  have hy : traceForm ℝ (q j) (ofTraceInner y) = b j * mulTrace ℝ (q j) := by
    rw [hyrep, traceForm_apply, hq.mul_sum_smul, map_smul, smul_eq_mul]
  rw [map_sub, map_sub, hy] at hdiff
  have hpos : 0 < b j * mulTrace ℝ (q j) := by linarith [(abs_lt.mp hdiff).1]
  exact pos_of_mul_pos_left hpos (by linarith)

/-- The positive cone is open in the trace norm. -/
theorem isOpen_posCone_withTraceInner :
    IsOpen (ofTraceInner ⁻¹' posCone ℝ J : Set (WithTraceInner J)) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ (ofTraceInner x)
  -- The smallest eigenvalue of `x` is the radius of a ball in the cone.
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ i, ε ≤ a i := by
    have ha := (mem_posCone_iff_pos_of_spectral hp hrep).mp hx
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min a
      exact ⟨a i, ha i, hi⟩
  refine ⟨ε, hε, fun y hy ↦ mem_posCone_of_ball (J := J) ?_ (mem_ball_iff_norm.mp hy)⟩
  rw [hrep, sub_eq_add_neg, ← neg_smul, sum_smul_add_smul_one hp]
  exact (hp.sum_smul_mem_squareCone_iff _).mpr fun i ↦ by linarith [hle i]

/-- The cone of squares is closed in the trace norm. -/
theorem isClosed_squareCone_withTraceInner :
    IsClosed (ofTraceInner ⁻¹' squareCone J : Set (WithTraceInner J)) := by
  have hEq : (ofTraceInner ⁻¹' squareCone J : Set (WithTraceInner J)) =
      ⋂ z ∈ squareCone J, {x | 0 ≤ inner ℝ (toTraceInner z) x} := by
    ext x
    simpa using mem_squareCone_iff_forall_form_nonneg (traceForm_assoc ℝ (J := J))
      (posDef_traceForm ℝ)
  rw [hEq]
  exact isClosed_biInter fun z _ ↦ isClosed_le continuous_const (by fun_prop)

/-- The set of invertible elements is open in the trace norm. -/
theorem isOpen_invertible_withTraceInner :
    IsOpen {x : WithTraceInner J | (0 : ℝ) ∉ spectralEigenvalues ℝ (ofTraceInner x)} := by
  have hEq : {x : WithTraceInner J | (0 : ℝ) ∉ spectralEigenvalues ℝ (ofTraceInner x)} =
      (fun x ↦ traceMulCLM (J := J) x x) ⁻¹' (ofTraceInner ⁻¹' posCone ℝ J) := by
    ext x
    simp [mul_self_mem_posCone_iff]
  rw [hEq]
  exact isOpen_posCone_withTraceInner.preimage (by fun_prop)

end TraceInner

/-! ## The derivative of Jordan inversion -/

section InvDeriv

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

/-- The quadratic representation as a continuous endomorphism of `WithTraceInner J`. -/
def traceQuadCLM (x : WithTraceInner J) : WithTraceInner J →L[ℝ] WithTraceInner J :=
  toTraceInnerCLM (quadratic ℝ (ofTraceInner x))

theorem traceQuadCLM_def (x : WithTraceInner J) :
    traceQuadCLM x = toTraceInnerCLM (quadratic ℝ (ofTraceInner x)) := (rfl)

@[simp]
theorem traceQuadCLM_apply (x y : WithTraceInner J) :
    traceQuadCLM x y = toTraceInner (quadratic ℝ (ofTraceInner x) (ofTraceInner y)) := (rfl)

/-- `P(x) = 2 L_x² - L_(x²)` as continuous endomorphisms of `WithTraceInner J`. -/
theorem traceQuadCLM_eq (x : WithTraceInner J) :
    traceQuadCLM x = (2 : ℝ) • (traceMulCLM x * traceMulCLM x) - traceMulCLM (traceMulCLM x x) := by
  ext y
  simp [quadratic_apply, ContinuousLinearMap.mul_def]

private def traceQuadDeriv (z : WithTraceInner J) :
    WithTraceInner J →L[ℝ] (WithTraceInner J →L[ℝ] WithTraceInner J) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        (2 : ℝ) • (traceMulCLM h * traceMulCLM z + traceMulCLM z * traceMulCLM h) -
          (2 : ℝ) • traceMulCLM (traceMulCLM z h)
      map_add' := fun h₁ h₂ ↦ by
        ext w
        simp [ContinuousLinearMap.mul_def, add_mul, mul_add]
        abel
      map_smul' := fun r h ↦ by
        ext w
        simp [ContinuousLinearMap.mul_def]
        module }

private theorem hasFDerivAt_traceQuadCLM (z : WithTraceInner J) :
    HasFDerivAt traceQuadCLM (traceQuadDeriv z) z := by
  have h1 : HasFDerivAt (traceMulCLM (J := J)) (traceMulCLM (J := J)) z :=
    (traceMulCLM (J := J)).hasFDerivAt
  have hcompB := (ContinuousLinearMap.compL ℝ (WithTraceInner J) (WithTraceInner J)
    (WithTraceInner J)).isBoundedBilinearMap.hasFDerivAt (traceMulCLM z, traceMulCLM z)
  have hsq := hcompB.comp z (h1.prodMk h1)
  have hxx := h1.clm_apply (hasFDerivAt_id z)
  have hcomp := (traceMulCLM (J := J)).hasFDerivAt.comp z hxx
  have hfn : (fun x : WithTraceInner J ↦ traceQuadCLM x) =ᶠ[𝓝 z]
      (fun x ↦ (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (WithTraceInner J) (WithTraceInner J)
        (WithTraceInner J)) (traceMulCLM x) (traceMulCLM x)) - traceMulCLM (traceMulCLM x x)) :=
    .of_forall fun x ↦ by
      dsimp only
      rw [traceQuadCLM_eq x, ContinuousLinearMap.mul_def, ContinuousLinearMap.compL_apply]
  refine (((hsq.const_smul (2 : ℝ)).sub hcomp).congr_fderiv ?_).congr_of_eventuallyEq hfn
  ext h w
  simp [traceQuadDeriv, ContinuousLinearMap.mul_def, traceMulCLM_apply,
    mul_comm (ofTraceInner h) (ofTraceInner z), two_smul]
  abel

private theorem continuous_traceQuadCLM : Continuous (traceQuadCLM (J := J)) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_traceQuadCLM z).continuousAt

private theorem traceQuadDeriv_apply_jordanInv {z : J} (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z)
    (h : WithTraceInner J) :
    traceQuadDeriv (toTraceInner z) h (toTraceInner (jordanInv ℝ z)) = (2 : ℝ) • h := by
  apply ofTraceInner.injective
  have h1 : z * jordanInv ℝ z = 1 := mul_jordanInv_eq_one hz
  have hcomm : z * (ofTraceInner h * jordanInv ℝ z) = (z * ofTraceInner h) * jordanInv ℝ z := by
    have hc := LinearMap.congr_fun (commute_mulLeft_jordanInv (K := ℝ) z).eq (ofTraceInner h)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hc
    rw [mul_comm (ofTraceInner h) (jordanInv ℝ z), ← hc, mul_comm (jordanInv ℝ z)]
  have hsimp : ofTraceInner
      (traceQuadDeriv (toTraceInner z) h (toTraceInner (jordanInv ℝ z))) =
      (2 : ℝ) • ((ofTraceInner h * (z * jordanInv ℝ z)) +
        (z * (ofTraceInner h * jordanInv ℝ z))) -
        (2 : ℝ) • ((z * ofTraceInner h) * jordanInv ℝ z) := by
    simp [traceQuadDeriv, ContinuousLinearMap.mul_def, traceMulCLM_apply]
  rw [hsimp, h1, mul_one, hcomm, map_smul]
  module

/-- For invertible `x`, the unit `P(x)` with inverse `P(x⁻¹)` on `WithTraceInner J`. -/
def traceQuadUnit {x : WithTraceInner J}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (ofTraceInner x)) :
    (WithTraceInner J →L[ℝ] WithTraceInner J)ˣ :=
  Units.map (toTraceInnerCLM (J := J)).toMonoidHom (quadraticUnit hx)

@[simp]
theorem coe_traceQuadUnit {x : WithTraceInner J}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (ofTraceInner x)) :
    (traceQuadUnit hx : WithTraceInner J →L[ℝ] WithTraceInner J) = traceQuadCLM x := (rfl)

/-- For invertible `x`, `P(x)⁻¹ x = x⁻¹`. -/
theorem ringInverse_traceQuadCLM_apply {x : WithTraceInner J}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (ofTraceInner x)) :
    Ring.inverse (traceQuadCLM x) x = toTraceInner (jordanInv ℝ (ofTraceInner x)) := by
  have h : Ring.inverse (traceQuadCLM x) =
      toTraceInnerCLM (quadratic ℝ (jordanInv ℝ (ofTraceInner x))) :=
    Ring.inverse_unit (traceQuadUnit hx)
  rw [h, toTraceInnerCLM_apply, quadratic_jordanInv_apply_self]

/-- At an invertible `z`, Jordan inversion has Fréchet derivative `-P(z)⁻¹ = -P(z⁻¹)` with respect
to the trace norm. -/
theorem hasFDerivAt_jordanInv {z : J} (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) :
    HasFDerivAt (fun x : WithTraceInner J ↦ toTraceInner (jordanInv ℝ (ofTraceInner x)))
      (-toTraceInnerCLM (quadratic ℝ (jordanInv ℝ z))) (toTraceInner z) := by
  let : CompleteSpace (WithTraceInner J) := FiniteDimensional.completeSpace ℝ (WithTraceInner J)
  let u := traceQuadUnit (x := toTraceInner z) hz
  -- Differentiate `x⁻¹ = P(x)⁻¹ x`, which holds near `z`.
  have hinv := (hasFDerivAt_ringInverse u).comp (toTraceInner z)
    (hasFDerivAt_traceQuadCLM (toTraceInner z))
  have happly := hinv.clm_apply (hasFDerivAt_id (toTraceInner z))
  have heq : (fun x : WithTraceInner J ↦ toTraceInner (jordanInv ℝ (ofTraceInner x))) =ᶠ[
      𝓝 (toTraceInner z)] (fun x ↦ Ring.inverse (traceQuadCLM x) x) := by
    filter_upwards [isOpen_invertible_withTraceInner.mem_nhds hz] with x hx
    exact (ringInverse_traceQuadCLM_apply hx).symm
  refine (happly.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext h
  have huinv : (↑u⁻¹ : WithTraceInner J →L[ℝ] WithTraceInner J) =
      toTraceInnerCLM (quadratic ℝ (jordanInv ℝ z)) := rfl
  have hrinv : Ring.inverse (traceQuadCLM (toTraceInner z)) =
      toTraceInnerCLM (quadratic ℝ (jordanInv ℝ z)) := Ring.inverse_unit u
  have hlhs :
      ((Ring.inverse ∘ traceQuadCLM) (toTraceInner z) ∘SL
          ContinuousLinearMap.id ℝ (WithTraceInner J) +
        ((-((ContinuousLinearMap.mulLeftRight ℝ (WithTraceInner J →L[ℝ] WithTraceInner J)) ↑u⁻¹)
              ↑u⁻¹) ∘SL
            traceQuadDeriv (toTraceInner z)).flip
          (id (toTraceInner z))) h =
      toTraceInnerCLM (quadratic ℝ (jordanInv ℝ z)) h +
        -((2 : ℝ) • toTraceInnerCLM (quadratic ℝ (jordanInv ℝ z)) h) := by
    simp [ContinuousLinearMap.mul_def, hrinv, huinv, traceQuadDeriv_apply_jordanInv hz]
  rw [hlhs, neg_apply]
  module

end InvDeriv

/-! ## The Jordan exponential -/

section JordanExp

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]

/-- The Jordan exponential `spectralMap ℝ Real.exp`. -/
def jordanExp (u : J) : J := spectralMap ℝ Real.exp u

theorem jordanExp_def (u : J) : jordanExp u = spectralMap ℝ Real.exp u := (rfl)

theorem jordanExp_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → ℝ}
    (hp : IsCompleteSystem p) {u : J} (hu : u = ∑ i, a i • p i) :
    jordanExp u = ∑ i, Real.exp (a i) • p i :=
  spectralMap_eq_sum_of_isCompleteSystem hp hu Real.exp

variable [Module.Finite ℝ J] [IsFormallyReal J]

/-- The exponential takes values in the positive cone. -/
theorem jordanExp_mem_posCone (u : J) : jordanExp u ∈ posCone ℝ J := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  exact (mem_posCone_iff_pos_of_spectral hp (jordanExp_eq_sum_of_isCompleteSystem hp hrep)).mpr
    fun i ↦ Real.exp_pos (a i)

/-- The exponential maps onto the positive cone. -/
theorem range_jordanExp : Set.range (jordanExp (J := J)) = posCone ℝ J := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr jordanExp_mem_posCone) fun x hx ↦ ?_
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ x
  have ha := (mem_posCone_iff_pos_of_spectral hp hrep).mp hx
  refine ⟨∑ i, Real.log (a i) • p i, ?_⟩
  rw [jordanExp_eq_sum_of_isCompleteSystem hp rfl, hrep]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_log (ha i)]

/-- `P(exp(u/2)) = exp(L_u)` on `WithTraceInner J`. -/
theorem quadratic_jordanExp_half (u : J) :
    toTraceInnerCLM (quadratic ℝ (jordanExp ((2 : ℝ)⁻¹ • u))) =
      NormedSpace.exp (toTraceInnerCLM (LinearMap.mulLeft ℝ u)) := by
  classical
  let : CompleteSpace (WithTraceInner J) := FiniteDimensional.completeSpace ℝ (WithTraceInner J)
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  have hu2 : (2 : ℝ)⁻¹ • u = ∑ k, ((2 : ℝ)⁻¹ * a k) • p k := by
    simp_rw [hrep, Finset.smul_sum, smul_smul]
  rw [← AlgEquiv.eq_symm_apply]
  -- Both sides act on the `(i, j)` Peirce block of `u` as the scalar `exp((a i + a j) / 2)`.
  refine linearMap_ext_peirceBlock hp fun i j y hy ↦ ?_
  have hLu : toTraceInnerCLM (LinearMap.mulLeft ℝ u) (toTraceInner y) =
      ((a i + a j) * ⅟(2 : ℝ)) • toTraceInner y := by
    rw [toTraceInnerCLM_apply, ofTraceInner_toTraceInner, LinearMap.mulLeft_apply, hrep,
      sum_smul_mul_of_mem_peirceBlock hp a hy, map_smul]
  have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hLu
  rw [← Real.exp_eq_exp_ℝ] at hexp
  rw [jordanExp_eq_sum_of_isCompleteSystem hp hu2, quadratic_sum_smul_of_mem_peirceBlock hp _ hy,
    ← Real.exp_add]
  apply toTraceInner.injective
  have hsymm (T : WithTraceInner J →L[ℝ] WithTraceInner J) :
      toTraceInner (toTraceInnerCLM.symm T y) = T (toTraceInner y) := (rfl)
  rw [hsymm, hexp, map_smul, invOf_eq_inv]
  congr 2
  ring

/-- `exp(L_u) 1 = exp(u)`. Replace `u` by `t • u` for the flow of `L_u` through `1`. -/
theorem exp_mulLeft_apply_one (u : J) :
    NormedSpace.exp (toTraceInnerCLM (LinearMap.mulLeft ℝ u)) (toTraceInner (1 : J)) =
      toTraceInner (jordanExp u) := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  have hu2 : (2 : ℝ)⁻¹ • u = ∑ k, ((2 : ℝ)⁻¹ * a k) • p k := by
    simp_rw [hrep, Finset.smul_sum, smul_smul]
  rw [← quadratic_jordanExp_half, toTraceInnerCLM_apply, ofTraceInner_toTraceInner,
    quadratic_apply_one, jordanExp_eq_sum_of_isCompleteSystem hp hu2, hp.sum_smul_mul_sum_smul,
    jordanExp_eq_sum_of_isCompleteSystem hp hrep]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_add]
  congr 2
  ring

/-- `(exp(L_u) z)⁻¹ = exp(-L_u) z⁻¹` for invertible `z`. Replace `u` by `t • u` for the flow of
`L_u` through `z`. -/
theorem jordanInv_exp_mulLeft (u : J) {z : J} (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) :
    toTraceInner (jordanInv ℝ (ofTraceInner
        (NormedSpace.exp (toTraceInnerCLM (LinearMap.mulLeft ℝ u)) (toTraceInner z)))) =
      NormedSpace.exp (-toTraceInnerCLM (LinearMap.mulLeft ℝ u))
        (toTraceInner (jordanInv ℝ z)) := by
  let : CompleteSpace (WithTraceInner J) := FiniteDimensional.completeSpace ℝ (WithTraceInner J)
  have hv : (0 : ℝ) ∉ spectralEigenvalues ℝ (jordanExp ((2 : ℝ)⁻¹ • u)) :=
    fun h0 ↦ (jordanExp_mem_posCone _ 0 h0).false
  rw [← ContinuousLinearMap.expEquiv_symm_apply, ContinuousLinearEquiv.eq_symm_apply,
    ContinuousLinearMap.expEquiv_apply, ← quadratic_jordanExp_half, toTraceInnerCLM_apply,
    toTraceInnerCLM_apply, ofTraceInner_toTraceInner, ofTraceInner_toTraceInner,
    ofTraceInner_toTraceInner, jordanInv_quadratic hv hz]
  exact congrArg toTraceInner
    (LinearMap.congr_fun (quadratic_comp_quadratic_jordanInv hv) (jordanInv ℝ z))

end JordanExp

/-! ## The quadratic representation preserves the cones -/

section ConePreservation

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

variable (J) in
private theorem one_mem_posCone : (1 : J) ∈ posCone ℝ J := by
  simpa using mul_self_mem_posCone_iff (K := ℝ).mpr
    (zero_notMem_spectralEigenvalues_of_mul_eq_one (mul_one (1 : J)))

private theorem isPreconnected_posCone_withTraceInner :
    IsPreconnected (ofTraceInner ⁻¹' posCone ℝ J : Set (WithTraceInner J)) := by
  suffices h : StarConvex ℝ (toTraceInner (1 : J)) (ofTraceInner ⁻¹' posCone ℝ J) from
    (h.isPathConnected (one_mem_posCone J)).isConnected.isPreconnected
  intro y hy a b ha hb hab
  obtain ⟨n, p, c, hp, -, hrep⟩ := spectralResolution ℝ (ofTraceInner y)
  have hc := (mem_posCone_iff_pos_of_spectral hp hrep).mp hy
  have hsum : ofTraceInner (a • toTraceInner (1 : J) + b • y) = ∑ i, (b * c i + a) • p i := by
    rw [← sum_smul_add_smul_one hp]
    simp [hrep, Finset.smul_sum, smul_smul, add_comm]
  refine (mem_posCone_iff_pos_of_spectral hp hsum).mpr fun i ↦ ?_
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos hb (hc i)) ha

/-- For invertible `x`, `P(x)` maps the positive cone into itself. -/
theorem quadratic_mem_posCone_of_invertible {x y : J} (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ x)
    (hy : y ∈ posCone ℝ J) : quadratic ℝ x y ∈ posCone ℝ J := by
  -- The image of the cone under `P(x)` is connected, contains `x * x` and consists of invertible
  -- elements, so it stays in the open cone and never meets the open complement of the squares.
  have hsub : traceQuadCLM (toTraceInner x) '' (ofTraceInner ⁻¹' posCone ℝ J) ⊆
      ofTraceInner ⁻¹' posCone ℝ J := by
    refine (isPreconnected_posCone_withTraceInner.image _
      (traceQuadCLM (toTraceInner x)).continuous.continuousOn).subset_left_of_subset_union
      isOpen_posCone_withTraceInner isClosed_squareCone_withTraceInner.isOpen_compl
      (Set.disjoint_left.mpr fun z hz hz' ↦ hz' (mem_squareCone_of_mem_posCone (J := J) hz)) ?_
      ⟨_, ⟨toTraceInner (1 : J), one_mem_posCone J, rfl⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, traceQuadCLM_apply,
        ofTraceInner_toTraceInner]
      refine or_iff_not_imp_right.mpr fun h ↦ mem_posCone_of_mem_squareCone (not_not.mp h) ?_
      exact (zero_notMem_spectralEigenvalues_quadratic_iff x (ofTraceInner z)).mpr
        ⟨hx, fun h0 ↦ (hz 0 h0).false⟩
    · simpa using (mul_self_mem_posCone_iff (K := ℝ)).mpr hx
  exact hsub ⟨toTraceInner y, hy, rfl⟩

private theorem eventually_zero_notMem_spectralEigenvalues (x : J) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∉ spectralEigenvalues ℝ (x + t • (1 : J)) := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ x
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, a i + t ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases eq_or_ne (a i) 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h, zero_add]
      exact ht.ne'
    · refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) ?_)
      simpa using h
  filter_upwards [hev] with t ht
  rw [mem_spectralEigenvalues_iff_of_isCompleteSystem hp (hrep ▸ sum_smul_add_smul_one hp a t)]
  exact fun ⟨i, hi⟩ ↦ ht i hi

/-- `P(x)` maps the cone of squares into itself, also for singular `x`. -/
theorem quadratic_mem_squareCone (x : J) {y : J} (hy : y ∈ squareCone J) :
    quadratic ℝ x y ∈ squareCone J := by
  -- Approximate `x` and `y` by `x + t` and `y + t` for small `t > 0`.
  let e : WithTraceInner J := toTraceInner (1 : J)
  let f : ℝ → WithTraceInner J := fun t ↦
    traceQuadCLM (toTraceInner x + t • e) (toTraceInner y + t • e)
  have hf : Continuous f :=
    (continuous_traceQuadCLM.comp (by fun_prop)).clm_apply (by fun_prop)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ ofTraceInner ⁻¹' squareCone J := by
    filter_upwards [eventually_zero_notMem_spectralEigenvalues x, self_mem_nhdsWithin] with t hx ht
    simpa [f, e] using mem_squareCone_of_mem_posCone
      (quadratic_mem_posCone_of_invertible hx (add_smul_one_mem_posCone hy ht))
  have hlim := isClosed_squareCone_withTraceInner.mem_of_tendsto
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hmem
  simpa [f] using hlim

end ConePreservation

end TauCeti.Jordan
