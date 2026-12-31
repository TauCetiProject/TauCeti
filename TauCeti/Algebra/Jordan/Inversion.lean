/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.SquareCone
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Regular.SMul

/-!
# Jordan inversion, quadratic invertibility and the positive cone

Write `P(x)` for `quadratic K x`. Over any commutative ring `R`, `P(c)` for an idempotent `c`
equals the Peirce polynomial `2 L_c² - L_c`, and when `2` is invertible in a commutative Jordan
algebra it is the projection onto the Peirce `1`-space of `c`. If doubling is injective, `P`
commutes with powers (`P(x ^ n) = P(x) ^ n`) and `P(P(x) y)` is invertible iff `P(x)` and `P(y)`
are.

In a finite-dimensional formally real unital commutative Jordan algebra `J` over a real closed
field `K`, `P(x)` is invertible iff `0` is not an eigenvalue of `x`, and then its inverse is
`P(x⁻¹)`. The positive cone `posCone K J` consists of the elements whose spectral eigenvalues are
all positive; it is characterized as the invertible elements of `squareCone J`.

Invertibility of `x` is written `(0 : K) ∉ spectralEigenvalues K x`, as for `jordanInv`.

## Main definitions

* `TauCeti.Jordan.posCone K J`: the elements whose spectral eigenvalues are all positive.

## Main results

* `TauCeti.Jordan.quadratic_eq_peirceOne` and `TauCeti.Jordan.isProj_quadratic`: for an idempotent
  `c`, `P(c)` equals `peirceOne R c` and projects onto the Peirce `1`-space of `c`.
* `TauCeti.Jordan.quadratic_npowRec`: `P(x ^ n) = P(x) ^ n`.
* `TauCeti.Jordan.isUnit_quadratic_iff` and `TauCeti.Jordan.ringInverse_quadratic`: `P(x)` is
  invertible iff `x` is, and then its inverse is `P(x⁻¹)`.
* `TauCeti.Jordan.isUnit_quadratic_apply_iff` and `TauCeti.Jordan.jordanInv_quadratic`: `P(x) y` is
  invertible iff `x` and `y` are, and then `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`.
* `TauCeti.Jordan.mem_posCone_iff_mem_squareCone_and_zero_notMem`: `x` lies in `posCone K J` iff it
  is a square with `0` not an eigenvalue.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3 and III.2.
-/

public section

noncomputable section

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
def posCone : Set J :=
  {x | ∀ μ ∈ spectralEigenvalues K x, 0 < μ}

/-- Membership in the positive cone means every spectral eigenvalue is positive. -/
@[simp]
theorem mem_posCone {x : J} : x ∈ posCone K J ↔ ∀ μ ∈ spectralEigenvalues K x, 0 < μ :=
  Iff.rfl

/-- A combination of a complete system is in the positive cone iff its coefficients are positive. -/
theorem mem_posCone_iff_pos_of_spectral {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → K}
    (hp : IsCompleteSystem p) {x : J} (hx : x = ∑ i, a i • p i) :
    x ∈ posCone K J ↔ ∀ i, 0 < a i := by
  simp [mem_posCone, mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx]

variable (K J) in
/-- The unit lies in the positive cone. -/
theorem one_mem_posCone : (1 : J) ∈ posCone K J := by
  rcases subsingleton_or_nontrivial J with h | h
  · have hp : IsCompleteSystem (Fin.elim0 : Fin 0 → J) :=
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, Subsingleton.elim _ _⟩
    exact (mem_posCone_iff_pos_of_spectral (a := Fin.elim0) hp (Subsingleton.elim _ _)).mpr
      fun i ↦ i.elim0
  · simp [mem_posCone]

variable [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J]

/-- An element lies in the positive cone iff it is a square and `0` is not an eigenvalue. -/
theorem mem_posCone_iff_mem_squareCone_and_zero_notMem {x : J} :
    x ∈ posCone K J ↔ x ∈ squareCone J ∧ (0 : K) ∉ spectralEigenvalues K x := by
  rw [mem_posCone, mem_squareCone, isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := K)]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).le, fun h0 ↦ (h 0 h0).false⟩,
    fun ⟨hsq, h0⟩ μ hμ ↦ (hsq μ hμ).lt_of_ne' fun h ↦ h0 (h ▸ hμ)⟩

/-- Elements of the positive cone are squares. -/
theorem mem_squareCone_of_mem_posCone {x : J} (hx : x ∈ posCone K J) : x ∈ squareCone J :=
  (mem_posCone_iff_mem_squareCone_and_zero_notMem.mp hx).1

/-- A square `y * y` is in the positive cone iff `y` is invertible. -/
theorem mul_self_mem_posCone_iff {y : J} :
    y * y ∈ posCone K J ↔ (0 : K) ∉ spectralEigenvalues K y := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K y
  have hsq : y * y = ∑ i, (a i * a i) • p i := by
    rw [hrep, hp.sum_smul_mul_sum_smul]
  simp [mem_posCone_iff_pos_of_spectral hp hsq,
    mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep]

/-- Adding a positive scalar multiple of `1` to a square lands in the positive cone. -/
theorem add_smul_one_mem_posCone {x : J} (hx : x ∈ squareCone J) {t : K} (ht : 0 < t) :
    x + t • (1 : J) ∈ posCone K J := by
  obtain ⟨n, p, a, hp, ha, hrep⟩ := (mem_squareCone_iff_exists_nonneg_spectral K).mp hx
  refine (mem_posCone_iff_pos_of_spectral hp
    (hrep ▸ sum_smul_add_smul_one hp a t)).mpr fun i ↦ ?_
  linarith [ha i]

end PosCone

end TauCeti.Jordan
