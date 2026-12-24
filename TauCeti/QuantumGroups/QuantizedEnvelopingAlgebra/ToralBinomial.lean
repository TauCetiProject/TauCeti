/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Polynomial

/-!
# Toral binomials of the quantized enveloping algebra

For a parameter `u` in a field `K`, an integer `c` and `m : ℕ`, the toral binomial
`[K_y; c choose m]_u` of Lusztig's integral form is

`[K_y; c choose m]_u = ∏_{s=1}^m (K_y u^(c-s+1) - K_y⁻¹ u^(-c+s-1)) / (u^s - u^(-s))`.

This file defines it in `TauCeti.QuantizedEnvelopingAlgebra D q` as the value at the unit `K_y` of
the Laurent polynomial `TauCeti.toralBinomialPolynomial u c m` in `K[T;T⁻¹]` given by the same
product with `T` in place of `K_y`, defined in `ToralBinomial/Polynomial.lean`. Two families
enter the integral form: the simple-coroot binomials `[Kᵢ; 0 choose m]` in the parameter
`qᵢ = q^(dᵢ)`, with `Kᵢ = K_(dᵢhᵢ)` (`simpleToralBinomial`), and the full-lattice binomials
`[K_y; c choose m]` in the parameter `q` itself, for every `y ∈ Y` and `c ∈ ℤ`
(`toralBinomial D q q y c m`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial D q u y c m`: its value at `T = K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial D q i m`: `[Kᵢ; 0 choose m]` in `qᵢ`.

## Main results

* `toralBinomial_succ`: the product formula, one factor at a time.
* `simpleToralBinomial_one`, `e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial`:
  `[Kᵢ; 0 choose 1] = (Kᵢ - Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹) = EᵢFᵢ - FᵢEᵢ`.
* `toralBinomial_add_zero_one`: `[K_(y+z); 0 choose 1] = K_z [K_y; 0 choose 1] +
  K_y⁻¹ [K_z; 0 choose 1]`.
* `k_eq_toralBinomial_sub`: `K_y = [K_(-y); 1 choose 1]_u - u [K_(-y); 0 choose 1]_u`.
* `toralBinomial_add_one`: the shift `[K; c+1 choose t+1] = u^(t+1) [K; c choose t+1] +
  u^(t-c) K⁻¹ [K; c choose t]`.
* `toralBinomial_neg`: `[K⁻¹; c choose m] = (-1)^m [K; m-1-c choose m]`.
* `map_toralBinomial_of_map_k`, `map_toralBinomial_of_map_k_eq_op`: the image of `[K_y; c choose m]`
  under a homomorphism to `U` or to its opposite is determined by the image of `K_y`.
* `antipodeLinearEquiv_toralBinomial`, `chevalleyInvolution_toralBinomial`: both send
  `[K_y; c choose m]` to `[K_(-y); c choose m]`.
* `rescale_toralBinomial`, `rescale_simpleToralBinomial`: rescaling the `Eᵢ` and `Fᵢ` fixes the
  toral binomials.
* `map_toralBinomial`: the map of a morphism `φ` of Cartan data sends `[K_y; c choose m]` to
  `[K_(φ y); c choose m]`.
* `counitAlgHom_toralBinomial`: the counit value
  `∏_{s=1}^m (u^(c-s+1) - u^(-c+s-1))/(u^s - u^(-s))`.
* `toralBinomial_smul_of_k_smul`: on a vector on which `K_y` acts by a unit `a`, the binomial acts
  by the value of `toralBinomialPolynomial u c m` at `a`.
* `toralBinomial_mul_of_k_mul`: if `K_y x = u^N x K_y`, then
  `[K_y; c choose m]_u x = x [K_y; c + N choose m]_u`, with the shifts past `Fⱼ^(n)` and `Eⱼ^(n)`
  (`toralBinomial_mul_quantumDividedPower_f`, `quantumDividedPower_e_mul_toralBinomial` and their
  simple-coroot versions).
* `toralBinomial_one_mul_of_k_mul`: in that case
  `[K_y; 0 choose 1]_u x = u^N x [K_y; 0 choose 1]_u + [N]_u x K_y⁻¹`.
* `quantumInteger_smul_toralBinomial_succ`: `[b+1] [K_y; c choose s+1] =
  [b-s] [K_y; c-1 choose s+1] + [K_y; c-1 choose s] [K_y; c+b-s choose 1]`, when
  `u^(s+1) ≠ u^(-(s+1))`.
* `toralBinomial_smul_of_k_smul_zpow`: for `a = v^N`, `[K_y; c choose m]` acts by the signed
  Gaussian `[N + c choose m]_v`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §2.3.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), Definition 3.6.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- The toral binomial `[K_y; c choose m]_u = ∏_{s=1}^m (K_y u^(c-s+1) - K_y⁻¹ u^(-c+s-1)) /
(u^s - u^(-s))` in `QuantizedEnvelopingAlgebra D q`, the value of `toralBinomialPolynomial u c m`
at the unit `K_y`. Lusztig's full-lattice binomials are the case `u = q`; the simple-coroot
binomials `simpleToralBinomial` use `u = qᵢ`. -/
noncomputable def toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m)

theorem toralBinomial_def (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m =
      laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m) := (rfl)

/-- The simple-coroot toral binomial `[Kᵢ; 0 choose m] = ∏_{s=1}^m (Kᵢ qᵢ^(-s+1) - Kᵢ⁻¹ qᵢ^(s-1)) /
(qᵢ^s - qᵢ^(-s))`, with `qᵢ = q^(dᵢ)` and `Kᵢ = K_(dᵢhᵢ)`. -/
noncomputable def simpleToralBinomial (i : ι) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m

theorem simpleToralBinomial_def (i : ι) (m : ℕ) :
    simpleToralBinomial D q i m = toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m :=
  (rfl)

@[simp] theorem toralBinomial_zero (u : K) (y : Y) (c : ℤ) : toralBinomial D q u y c 0 = 1 := by
  simp [toralBinomial]

@[simp] theorem simpleToralBinomial_zero (i : ι) : simpleToralBinomial D q i 0 = 1 :=
  toralBinomial_zero D q _ _ _

/-- The product formula for `[K_y; c choose m]_u`, one factor at a time. -/
theorem toralBinomial_succ (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c (m + 1) = toralBinomial D q u y c m *
      ((u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
        (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y))) := by
  simpa [← toralBinomial_def] using
    laurentEval_toralBinomialPolynomial_succ u c m (kUnitsHom D q (.ofAdd y))

theorem toralBinomial_one (u : K) (y : Y) (c : ℤ) :
    toralBinomial D q u y c 1 = (u - u⁻¹)⁻¹ • (u ^ c • k D q y - u ^ (-c) • k D q (-y)) := by
  simp [toralBinomial_succ]

/-- `[K_(y+z); 0 choose 1]_u = K_z [K_y; 0 choose 1]_u + K_y⁻¹ [K_z; 0 choose 1]_u`. -/
theorem toralBinomial_add_zero_one (u : K) (y z : Y) :
    toralBinomial D q u (y + z) 0 1 =
      k D q z * toralBinomial D q u y 0 1 + k D q (-y) * toralBinomial D q u z 0 1 := by
  simp only [toralBinomial_one, zpow_zero, neg_zero, one_smul, mul_smul_comm, mul_sub, k_mul_k]
  rw [← smul_add, add_comm z y, neg_add, add_comm z (-y)]
  congr 1
  abel

/-- `K_y = [K_(-y); 1 choose 1]_u - u [K_(-y); 0 choose 1]_u` when `u - u⁻¹ ≠ 0`: the toral
generators are combinations of toral binomials. -/
theorem k_eq_toralBinomial_sub {u : K} (hu : u - u⁻¹ ≠ 0) (y : Y) :
    k D q y = toralBinomial D q u (-y) 1 1 - u • toralBinomial D q u (-y) 0 1 := by
  rw [toralBinomial_one, toralBinomial_one, neg_neg, smul_comm u, ← smul_sub,
    eq_inv_smul_iff₀ hu, sub_smul]
  simp only [zpow_one, zpow_neg, zpow_zero, inv_one, one_smul, smul_sub]
  abel

/-- `[Kᵢ; 0 choose 1] = (Kᵢ - Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹)`. -/
theorem simpleToralBinomial_one (i : ι) :
    simpleToralBinomial D q i 1 =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (simpleK D q i - simpleKInv D q i) := by
  simp [simpleToralBinomial_def, toralBinomial_one, simpleK_def, simpleKInv_def]

/-- The commutator `EᵢFᵢ - FᵢEᵢ` is the simple-coroot binomial `[Kᵢ; 0 choose 1]`. -/
theorem e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial (i : ι) :
    e D q i * f D q i - f D q i * e D q i = simpleToralBinomial D q i 1 := by
  rw [e_mul_f_sub_f_mul_e_self, simpleToralBinomial_one]

/-- The toral binomial vanishes as soon as one of its denominators does. -/
theorem toralBinomial_eq_zero_of_lt {u : K} {s m : ℕ} (hs : s < m)
    (h : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) = 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y c m = 0 := by
  rw [toralBinomial_def, toralBinomialPolynomial_eq_zero_of_lt hs h, map_zero]

/-- The toral binomial `[K_y; c choose m]_u` vanishes when `[m]_u! = 0`. -/
theorem toralBinomial_eq_zero_of_quantumFactorial_eq_zero {u : K} {m : ℕ}
    (hm : quantumFactorial u m = 0) (y : Y) (c : ℤ) : toralBinomial D q u y c m = 0 := by
  rw [toralBinomial_def, toralBinomialPolynomial_eq_zero_of_quantumFactorial_eq_zero hm, map_zero]

/-- The values of Laurent polynomials at toral units commute. -/
theorem commute_laurentEval_kUnitsHom (y z : Y) (p p' : K[T;T⁻¹]) :
    Commute (laurentEval (kUnitsHom D q (.ofAdd y)) p)
      (laurentEval (kUnitsHom D q (.ofAdd z)) p') := by
  have key (n m : ℤ) (a b : K) : Commute (laurentEval (kUnitsHom D q (.ofAdd y)) (C a * T n))
      (laurentEval (kUnitsHom D q (.ofAdd z)) (C b * T m)) := by
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom]
    exact (Algebra.commute_algebraMap_left a _).mul_left
      ((Algebra.commute_algebraMap_left b _).symm.mul_right (commute_k_k D q _ _))
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | C_mul_T n a =>
    induction p' using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | C_mul_T m b => exact key n m a b

theorem commute_k_toralBinomial (z : Y) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    Commute (k D q z) (toralBinomial D q u y c m) := by
  simpa [toralBinomial] using commute_laurentEval_kUnitsHom D q z y (T 1) _

theorem commute_toralBinomial_toralBinomial (u u' : K) (y y' : Y) (c c' : ℤ) (m m' : ℕ) :
    Commute (toralBinomial D q u y c m) (toralBinomial D q u' y' c' m') :=
  commute_laurentEval_kUnitsHom D q y y' _ _

/-- `[K_y; c+1 choose t+1]_u = u^(t+1) [K_y; c choose t+1]_u + u^(t-c) K_(-y) [K_y; c choose t]_u`,
provided `u^(t+1) ≠ u^(-(t+1))`. -/
theorem toralBinomial_add_one {u : K} {t : ℕ}
    (ht : u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y (c + 1) (t + 1) =
      u ^ ((t : ℤ) + 1) • toralBinomial D q u y c (t + 1) +
        u ^ ((t : ℤ) - c) • (k D q (-y) * toralBinomial D q u y c t) := by
  rw [toralBinomial_def, toralBinomialPolynomial_add_one ht]
  simp only [map_add, map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, zpow_neg_one,
    val_inv_kUnitsHom, Algebra.smul_def, mul_assoc, ← toralBinomial_def]

/-- `[K_(-y); c choose m]_u = (-1)^m [K_y; m-1-c choose m]_u`. -/
theorem toralBinomial_neg (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u (-y) c m = (-1) ^ m * toralBinomial D q u y (m - 1 - c) m := by
  have hx : kUnitsHom D q (.ofAdd (-y)) = (kUnitsHom D q (.ofAdd y))⁻¹ := by
    rw [ofAdd_neg, map_inv]
  rw [toralBinomial_def, hx, ← laurentEval_invert, invert_toralBinomialPolynomial, map_mul,
    ← toralBinomial_def]
  simp

section Map

variable {D q} {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι']
  {D' : CartanDatum ι' X' Y'} {q' : K}

/-- An algebra homomorphism sending `K_y` to `K_(y')` sends `[K_y; c choose m]_u` to
`[K_(y'); c choose m]_u`. -/
theorem map_toralBinomial_of_map_k
    (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D' q') {y : Y} {y' : Y'}
    (h : φ (k D q y) = k D' q' y') (u : K) (c : ℤ) (m : ℕ) :
    φ (toralBinomial D q u y c m) = toralBinomial D' q' u y' c m := by
  have hu : Units.map (φ : _ →* _) (kUnitsHom D q (.ofAdd y)) = kUnitsHom D' q' (.ofAdd y') :=
    Units.ext (by simpa using h)
  rw [toralBinomial_def, toralBinomial_def, ← hu, ← comp_laurentEval, AlgHom.comp_apply]

open MulOpposite in
/-- An algebra homomorphism to the opposite algebra sending `K_y` to `K_(y')` sends
`[K_y; c choose m]_u` to `[K_(y'); c choose m]_u`. -/
theorem map_toralBinomial_of_map_k_eq_op
    (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] (QuantizedEnvelopingAlgebra D' q')ᵐᵒᵖ) {y : Y}
    {y' : Y'} (h : φ (k D q y) = op (k D' q' y')) (u : K) (c : ℤ) (m : ℕ) :
    φ (toralBinomial D q u y c m) = op (toralBinomial D' q' u y' c m) := by
  have hφ : φ.comp (laurentEval (kUnitsHom D q (.ofAdd y))) =
      (laurentEval (kUnitsHom D' q' (.ofAdd y'))).toOpposite
        (commute_laurentEval_kUnitsHom D' q' _ _) := by
    rw [comp_laurentEval]
    exact (laurentEval_unique _ _ (by simp [h])).symm
  rw [toralBinomial_def, ← AlgHom.comp_apply, hφ, AlgHom.toOpposite_apply, Function.comp_apply,
    toralBinomial_def]

end Map

/-- Rescaling the generators fixes the toral binomials. -/
@[simp] theorem rescale_toralBinomial (s : ι → Kˣ) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    rescale D q s (toralBinomial D q u y c m) = toralBinomial D q u y c m :=
  map_toralBinomial_of_map_k (rescale D q s).toAlgHom (by simp) u c m

/-- Rescaling the generators fixes the simple-coroot binomials. -/
@[simp] theorem rescale_simpleToralBinomial (s : ι → Kˣ) (i : ι) (m : ℕ) :
    rescale D q s (simpleToralBinomial D q i m) = simpleToralBinomial D q i m := by
  simp [simpleToralBinomial_def]

/-- The Chevalley involution sends `[K_y; c choose m]_u` to `[K_(-y); c choose m]_u`. -/
@[simp] theorem chevalleyInvolution_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    chevalleyInvolution D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m :=
  map_toralBinomial_of_map_k (chevalleyInvolution D q).toAlgHom (by simp) u c m

/-- The antipode sends `[K_y; c choose m]_u` to `[K_(-y); c choose m]_u`. -/
@[simp] theorem antipodeLinearEquiv_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    antipodeLinearEquiv D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  rw [antipodeLinearEquiv_apply,
    map_toralBinomial_of_map_k_eq_op (antipodeOp D q) (y' := -y) (by simp), MulOpposite.unop_op]

/-- The anti-involution `reverse` sends `[K_y; c choose m]_u` to `[K_(-y); c choose m]_u`. -/
@[simp] theorem reverse_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    reverse D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  rw [reverse_apply, ← AlgEquiv.coe_toAlgHom,
    map_toralBinomial_of_map_k_eq_op (reverseOpEquiv D q).toAlgHom (y' := -y) (by simp),
    MulOpposite.unop_op]

section Map

variable {D} {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {D' : CartanDatum ι X' Y'}

/-- The map of a morphism `φ` of Cartan data sends `[K_y; c choose m]` to
`[K_(φ y); c choose m]`. -/
@[simp] theorem map_toralBinomial (φ : CartanDatum.Hom D D') (q u : K) (y : Y) (c : ℤ) (m : ℕ) :
    map φ q (toralBinomial D q u y c m) = toralBinomial D' q u (φ.toLinearMap y) c m := by
  rw [toralBinomial_def, toralBinomial_def]
  refine (DFunLike.congr_fun (comp_laurentEval (map φ q) (kUnitsHom D q (.ofAdd y))) _).trans
    (congrArg (laurentEval · _) (Units.ext ?_))
  simp

/-- The map of a morphism of Cartan data sends `[Kᵢ; 0 choose m]` to `[Kᵢ; 0 choose m]`. -/
@[simp] theorem map_simpleToralBinomial (φ : CartanDatum.Hom D D') (q : K) (i : ι) (m : ℕ) :
    map φ q (simpleToralBinomial D q i m) = simpleToralBinomial D' q i m := by
  rw [simpleToralBinomial_def, simpleToralBinomial_def, map_toralBinomial, φ.map_simpleTorus,
    φ.symmetrizer_eq]

end Map

/-- The counit of `[K_y; c choose m]_u` is
`∏_{s=1}^m (u^(c-s+1) - u^(-c+s-1)) / (u^s - u^(-s))`. -/
@[simp] theorem counitAlgHom_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    counitAlgHom D q (toralBinomial D q u y c m) =
      ∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (u ^ (c - s) - u ^ ((s : ℤ) - c)) := by
  have hu : Units.map ((counitAlgHom D q : _ →ₐ[K] K) : _ →* K) (kUnitsHom D q (.ofAdd y)) = 1 :=
    Units.ext (by simp)
  rw [toralBinomial_def, ← AlgHom.comp_apply, comp_laurentEval, hu,
    laurentEval_toralBinomialPolynomial]
  simp

/-- On a vector `w` of a module on which `K_y` acts by a unit `a`, the toral binomial
`[K_y; c choose m]_u` acts by the value of `toralBinomialPolynomial u c m` at `a`. -/
theorem toralBinomial_smul_of_k_smul {M : Type*} [AddCommMonoid M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
    {y : Y} {a : Kˣ} {w : M} (hw : k D q y • w = (a : K) • w) (u : K) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m • w = laurentEval a (toralBinomialPolynomial u c m) • w := by
  have hneg : k D q (-y) • w = ((a⁻¹ : Kˣ) : K) • w := by
    have h : (a : K) • (k D q (-y) • w) = w := by
      rw [smul_comm, ← hw, smul_smul, k_neg_mul_k, one_smul]
    rw [← h, smul_smul, Units.inv_mul, one_smul, h]
  have hpow (n : ℤ) : k D q (n • y) • w = ((a ^ n : Kˣ) : K) • w := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, k_add, mul_smul, hw, smul_comm, ih, smul_smul,
        ← Units.val_mul, mul_comm, ← zpow_add_one]
    | pred n ih => rw [sub_smul, one_smul, sub_eq_neg_add, k_add, mul_smul, ih, smul_comm, hneg,
        smul_smul, ← Units.val_mul, zpow_sub_one, mul_comm]
  rw [toralBinomial_def]
  induction toralBinomialPolynomial u c m using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, add_smul, add_smul, hp, hr]
  | C_mul_T n b =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom, Algebra.algebraMap_self_apply, mul_smul, algebraMap_smul, hpow]

variable [Algebra ℤ[T;T⁻¹] K] in
/-- On a vector `w` on which `K_y` acts by `v^N`, `v = laurentParameter K`, the full-lattice
binomial `[K_y; c choose m]` acts by the signed Gaussian `[N + c choose m]_v`, provided
`[m]_v! ≠ 0`. On a vector of weight `λ` this is `[⟨λ, y⟩ + c choose m]_v`. -/
theorem toralBinomial_smul_of_k_smul_zpow {M : Type*} [AddCommMonoid M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {y : Y} {N : ℤ}
    {w : M} (hw : k D (laurentParameter K) y • w = laurentParameter K ^ N • w) (c : ℤ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K) m ≠ 0) :
    toralBinomial D (laurentParameter K) (laurentParameter K) y c m • w =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial (N + c) m) • w := by
  have hw' : k D (laurentParameter K) y • w =
      ((laurentParameterUnit K ^ N : Kˣ) : K) • w := by
    rw [Units.val_zpow_eq_zpow_val, val_laurentParameterUnit, hw]
  rw [toralBinomial_smul_of_k_smul D _ hw',
    laurentEval_zpow_toralBinomialPolynomial_laurentParameter N c hm]

/-! ### Moving toral binomials past eigenvectors of `K_y` -/

section Shift

variable {D q} {i : ι}

/-- If `K_y x = u^N x K_y`, then `[K_y; c choose m]_u x = x [K_y; c + N choose m]_u`. -/
theorem toralBinomial_mul_of_k_mul {u : K} {y : Y} {N : ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (h : k D q y * x = u ^ N • (x * k D q y)) (c : ℤ)
    (m : ℕ) : toralBinomial D q u y c m * x = x * toralBinomial D q u y (c + N) m := by
  rcases eq_or_ne u 0 with rfl | hu
  · cases m with
    | zero => simp
    | succ m =>
      have h0 : (0 : K) ^ (((0 : ℕ) : ℤ) + 1) - 0 ^ (-(((0 : ℕ) : ℤ) + 1)) = 0 := by simp
      rw [toralBinomial_eq_zero_of_lt D q m.succ_pos h0,
        toralBinomial_eq_zero_of_lt D q m.succ_pos h0, zero_mul, mul_zero]
  have h' : k D q (-y) * x = u ^ (-N) • (x * k D q (-y)) := by
    have := congrArg (fun z => k D q (-y) * z * k D q (-y)) h
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, k_neg_mul_k, one_mul] at this
    rw [mul_assoc, k_mul_k_neg, mul_one] at this
    rw [this, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hu), one_smul]
  have hf (c : ℤ) (m : ℕ) : (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y)) * x =
      x * (u ^ (c + N - m) • k D q y - u ^ ((m : ℤ) - (c + N)) • k D q (-y)) := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h, h', smul_smul, smul_smul, mul_sub,
      mul_smul_comm, mul_smul_comm, ← zpow_add₀ hu, ← zpow_add₀ hu]
    congr 3 <;> ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [toralBinomial_succ, toralBinomial_succ, mul_assoc, smul_mul_assoc, hf, ← mul_smul_comm,
      ← mul_assoc, ih, mul_assoc]

/-- If `K_y x = u^N x K_y`, then
`[K_y; 0 choose 1]_u x = u^N x [K_y; 0 choose 1]_u + [N]_u x K_y⁻¹`. -/
theorem toralBinomial_one_mul_of_k_mul {u : K} {y : Y} {N : ℤ} {x : QuantizedEnvelopingAlgebra D q}
    (h : k D q y * x = u ^ N • (x * k D q y)) :
    toralBinomial D q u y 0 1 * x =
      u ^ N • (x * toralBinomial D q u y 0 1) + quantumInteger u N • (x * k D q (-y)) := by
  rw [toralBinomial_mul_of_k_mul h, zero_add, toralBinomial_one, toralBinomial_one,
    quantumInteger_def]
  simp only [zpow_zero, neg_zero, one_smul, mul_smul_comm, mul_sub]
  module

/-- `[K_y; c choose m] Fⱼ^(n) = Fⱼ^(n) [K_y; c - n⟨αⱼ, y⟩ choose m]`, in the parameter `q`. -/
theorem toralBinomial_mul_quantumDividedPower_f (q' : K) (y : Y) (c : ℤ) (m : ℕ)
    (j : ι) (n : ℕ) :
    toralBinomial D q q y c m * quantumDividedPower q' (f D q j) n =
      quantumDividedPower q' (f D q j) n *
        toralBinomial D q q y (c - n * D.pairing (D.root j) y) m := by
  rw [sub_eq_add_neg]
  refine toralBinomial_mul_of_k_mul ?_ c m
  rw [k_mul_quantumDividedPower_f, ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm]

/-- `Eⱼ^(n) [K_y; c choose m] = [K_y; c - n⟨αⱼ, y⟩ choose m] Eⱼ^(n)`, in the parameter `q`. -/
theorem quantumDividedPower_e_mul_toralBinomial (q' : K) (y : Y) (c : ℤ) (m : ℕ)
    (j : ι) (n : ℕ) :
    quantumDividedPower q' (e D q j) n * toralBinomial D q q y c m =
      toralBinomial D q q y (c - n * D.pairing (D.root j) y) m *
        quantumDividedPower q' (e D q j) n := by
  have hk : k D q y * quantumDividedPower q' (e D q j) n =
      q ^ ((n : ℤ) * D.pairing (D.root j) y) • (quantumDividedPower q' (e D q j) n * k D q y) := by
    rw [k_mul_quantumDividedPower_e, ← zpow_natCast, ← zpow_mul, mul_comm]
  have h := toralBinomial_mul_of_k_mul hk (c - n * D.pairing (D.root j) y) m
  rwa [sub_add_cancel, eq_comm] at h

/-- `[Kᵢ; c choose m] Fⱼ^(n) = Fⱼ^(n) [Kᵢ; c - n aᵢⱼ choose m]`, in the parameter
`qᵢ = q^(dᵢ)`. -/
theorem toralBinomial_simpleTorus_mul_quantumDividedPower_f (q' : K) (c : ℤ) (m : ℕ) (j : ι)
    (n : ℕ) :
    toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) c m *
        quantumDividedPower q' (f D q j) n =
      quantumDividedPower q' (f D q j) n *
        toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) (c - n * D.cartan i j) m := by
  rw [sub_eq_add_neg]
  refine toralBinomial_mul_of_k_mul ?_ c m
  rw [k_mul_quantumDividedPower_f, zpow_neg, zpow_pairing_simpleTorus, ← zpow_neg,
    ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm]

/-- `Eⱼ^(n) [Kᵢ; c choose m] = [Kᵢ; c - n aᵢⱼ choose m] Eⱼ^(n)`, in the parameter
`qᵢ = q^(dᵢ)`. -/
theorem quantumDividedPower_e_mul_toralBinomial_simpleTorus (q' : K) (c : ℤ) (m : ℕ) (j : ι)
    (n : ℕ) :
    quantumDividedPower q' (e D q j) n *
        toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) c m =
      toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) (c - n * D.cartan i j) m *
        quantumDividedPower q' (e D q j) n := by
  have hk : k D q (D.simpleTorus i) * quantumDividedPower q' (e D q j) n =
      (q ^ D.symmetrizer i) ^ ((n : ℤ) * D.cartan i j) •
        (quantumDividedPower q' (e D q j) n * k D q (D.simpleTorus i)) := by
    rw [k_mul_quantumDividedPower_e, zpow_pairing_simpleTorus, ← zpow_natCast, ← zpow_mul,
      mul_comm]
  have h := toralBinomial_mul_of_k_mul hk (c - n * D.cartan i j) m
  rwa [sub_add_cancel, eq_comm] at h

/-- The toral binomial identity of `C_quantumInteger_mul_toralBinomialPolynomial_succ` in `U`:
`[b+1] [K_y; c choose s+1] = [b-s] [K_y; c-1 choose s+1] +
[K_y; c-1 choose s] [K_y; c+b-s choose 1]` for integers `b`, `c`, when `u^(s+1) ≠ u^(-(s+1))`. -/
theorem quantumInteger_smul_toralBinomial_succ {u : K} {s : ℕ}
    (hs : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (y : Y) (b c : ℤ) :
    quantumInteger u (b + 1) • toralBinomial D q u y c (s + 1) =
      quantumInteger u (b - s) • toralBinomial D q u y (c - 1) (s + 1) +
        toralBinomial D q u y (c - 1) s * toralBinomial D q u y (c + b - s) 1 := by
  have h := congrArg (laurentEval (kUnitsHom D q (.ofAdd y)))
    (C_quantumInteger_mul_toralBinomialPolynomial_succ hs b c)
  simpa only [map_add, map_mul, AlgHom.apply_laurentPolynomial_C, ← Algebra.smul_def,
    ← toralBinomial_def] using h

end Shift

end QuantizedEnvelopingAlgebra

end TauCeti
