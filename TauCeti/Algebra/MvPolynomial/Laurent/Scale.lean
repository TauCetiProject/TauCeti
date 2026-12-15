/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Scaling the variables of a Laurent ring

For a commutative semiring `R` and a family of units `t : K → Rˣ`, the substitution
`X i ↦ t i • X i` is an `R`-algebra automorphism `TauCeti.LaurentRing.scale t` of the Laurent ring
`R[X_i^{±1} : i ∈ K]`. It multiplies the monomial with exponent `m` by `∏ᵢ (t i) ^ (m i)`, so it
is the twist of the group algebra by the character of `K →₀ ℤ` with values `t` on the standard
generators (`AddMonoidAlgebra.charTwist`). Geometrically it is translation by the `R`-point `t` of
the split torus `G_m^K`. The scalings compose like the families of units, so `scale` is a group
homomorphism from `(Rˣ)^K` to the automorphism group of the Laurent ring, and it is injective.

For a unit `q` and an integer vector `a : K → ℤ`, the **integer coordinate scaling**
`TauCeti.LaurentRing.torusScale q a` is the scaling by the family `i ↦ q ^ a i`: it sends the
monomial `x^m` to `q ^ ⟨a, m⟩ x^m`, where `⟨a, m⟩ = ∑ᵢ a i * m i`. The integer vectors act this
way by algebra automorphisms: `torusScale q 0` is the identity,
`torusScale q (a + b) = torusScale q a * torusScale q b` and
`torusScale q (-a) = (torusScale q a)⁻¹`. For `K = Fin d` this is the action of the lattice `ℤ^d`
on the Laurent torus `R[x_1^{±1}, …, x_d^{±1}]` underlying the `q`-difference operators: the
automorphism `torusScale q (Pi.single i 1)` is the `q`-shift `x_i ↦ q x_i` of the `i`-th
coordinate. An integer vector acts trivially exactly when `q ^ a i = 1` for every `i`, so at a
parameter `q` of finite order `N` the stabilizer of the action is `N ℤ^K`, and at `q = 1` it is the
whole lattice.

## Main definitions

* `TauCeti.LaurentRing.scale`: the homomorphism from families of units to algebra automorphisms
  of the Laurent ring, `scale t (X i) = t i • X i`.
* `TauCeti.LaurentRing.torusScale`: the integer coordinate scaling by a unit `q` and an integer
  vector `a`.
* `TauCeti.LaurentRing.qShift q i`: the `q`-shift `x_i ↦ q x_i` of the `i`-th coordinate, the
  scaling `torusScale q (Pi.single i 1)` as a ring automorphism of the Laurent ring.

## Main results

* `TauCeti.LaurentRing.scale_single`, `TauCeti.LaurentRing.coeff_scale`: the effect of a scaling
  on monomials and on coefficients.
* `TauCeti.LaurentRing.eq_scale`: an algebra endomorphism with `f (X i) = t i • X i` for every
  `i` is the scaling by `t`.
* `TauCeti.LaurentRing.scale_eq_one_iff`: only the trivial family scales trivially.
* `TauCeti.LaurentRing.torusScale_single`, `TauCeti.LaurentRing.coeff_torusScale`:
  `torusScale q a` multiplies the monomial with exponent `m` by `q ^ ⟨a, m⟩`.
* `TauCeti.LaurentRing.torusScale_zero`, `TauCeti.LaurentRing.torusScale_add`,
  `TauCeti.LaurentRing.torusScale_torusScale`,
  `TauCeti.LaurentRing.torusScale_neg`, `TauCeti.LaurentRing.torusScale_zsmul`: the action laws.
* `TauCeti.LaurentRing.torusScale_exists_unique`: `torusScale q a` is the only algebra
  automorphism with this formula on monomials.
* `TauCeti.LaurentRing.torusScale_eq_one_iff`: the stabilizer of the action.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, §§7–8: the coordinate scalings `x_i ↦ q x_i` of a torus and the
  `q`-connections they define.
-/

public section

open AddMonoidAlgebra

namespace TauCeti

namespace LaurentRing

variable {R K K' : Type*} [CommSemiring R]

/-! ### Scaling by a family of units -/

/-- The **scaling** of the variables of a Laurent ring by a family of units: `scale t` is the
algebra automorphism with `X i ↦ t i • X i`, and `t ↦ scale t` is a group homomorphism from
`(Rˣ)^K` to the automorphism group of the Laurent ring. It is the twist of the group algebra by
the character of the exponent group `K →₀ ℤ` with values `t` on the standard generators. -/
noncomputable def scale : (K → Rˣ) →* (LaurentRing R K ≃ₐ[R] LaurentRing R K) where
  toFun t := charTwist (freeAbelianCharEquiv.symm t)
  map_one' := by rw [map_one, charTwist_one, AlgEquiv.aut_one]
  map_mul' s t := AlgEquiv.ext fun p ↦ by rw [AlgEquiv.mul_apply, charTwist_charTwist, map_mul]

/-- The scaling by `t` multiplies the monomial with exponent `m` by `∏ᵢ (t i) ^ (m i)`. -/
@[simp]
theorem scale_single (t : K → Rˣ) (m : K →₀ ℤ) (r : R) :
    scale t (single m r) = single m (((m.prod fun i n ↦ t i ^ n : Rˣ) : R) * r) := by
  simp [scale]

/-- The coefficients of a scaled Laurent polynomial are the coefficients of the original one,
multiplied by the corresponding product of powers of the units. -/
@[simp]
theorem coeff_scale (t : K → Rˣ) (p : LaurentRing R K) (m : K →₀ ℤ) :
    (scale t p).coeff m = ((m.prod fun i n ↦ t i ^ n : Rˣ) : R) * p.coeff m := by
  simp [scale]

/-- The scaling by `t` sends the variable `X i` to `t i • X i`. -/
@[simp]
theorem scale_X (t : K → Rˣ) (i : K) : scale t (X i : LaurentRing R K) = (t i : R) • X i := by
  simp [X_def, smul_single]

/-- Scaling by `t` and then by `s` is scaling by `s * t`. -/
theorem scale_scale (s t : K → Rˣ) (p : LaurentRing R K) :
    scale s (scale t p) = scale (s * t) p := by
  rw [map_mul, AlgEquiv.mul_apply]

/-- The inverse of the scaling by `t` is the scaling by `t⁻¹`. -/
@[simp]
theorem scale_symm (t : K → Rˣ) : (scale t).symm = scale (R := R) t⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- **Uniqueness of the scaling**: an algebra endomorphism of the Laurent ring sending each
variable `X i` to `t i • X i` is the scaling by `t`. -/
theorem eq_scale (f : LaurentRing R K →ₐ[R] LaurentRing R K) (t : K → Rˣ)
    (h : ∀ i, f (X i) = (t i : R) • X i) : f = (scale t : LaurentRing R K →ₐ[R] LaurentRing R K) :=
  algHom_ext fun i ↦ by rw [h, AlgEquiv.coe_toAlgHom, scale_X]

/-- The scaling by `t` is the identity exactly for the trivial family. -/
@[simp]
theorem scale_eq_one_iff {t : K → Rˣ} : scale t = 1 ↔ t = 1 := by
  refine ⟨fun h ↦ funext fun i ↦ Units.ext ?_, fun h ↦ h ▸ map_one _⟩
  have hX := congr((($h) (X i : LaurentRing R K)).coeff (Finsupp.single i 1))
  simpa [X_def, smul_single] using hX

/-- Distinct families of units scale differently. -/
theorem scale_injective : Function.Injective (scale : (K → Rˣ) → _) :=
  (injective_iff_map_eq_one' (scale (R := R) (K := K))).2 fun _ ↦ scale_eq_one_iff

/-- Scaling commutes with renaming the variables: scaling after renaming along `f` is renaming
after scaling by the pulled back family. -/
theorem scale_rename (f : K → K') (t : K' → Rˣ) (p : LaurentRing R K) :
    scale t (rename f p) = rename f (scale (t ∘ f) p) := by
  have h : ((scale t : LaurentRing R K' →ₐ[R] LaurentRing R K').comp (rename f)) =
      (rename f).comp (scale (t ∘ f) : LaurentRing R K →ₐ[R] LaurentRing R K) :=
    algHom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h p

/-! ### Integer coordinate scaling -/

/-- The **integer coordinate scaling** of the Laurent ring by a unit `q` and an integer vector
`a`: the algebra automorphism `x_i ↦ q ^ (a i) x_i`, which multiplies the monomial with exponent
`m` by `q ^ ⟨a, m⟩` (`torusScale_single`). The integer vectors act through these automorphisms
(`torusScale_zero`, `torusScale_add`). -/
noncomputable def torusScale (q : Rˣ) (a : K → ℤ) : LaurentRing R K ≃ₐ[R] LaurentRing R K :=
  scale fun i ↦ q ^ a i

/-- The integer coordinate scaling by `a` is the scaling by the family of units `i ↦ q ^ a i`. -/
theorem torusScale_def (q : Rˣ) (a : K → ℤ) :
    torusScale q a = scale (R := R) (K := K) fun i ↦ q ^ a i :=
  (rfl)

/-- `torusScale q a` multiplies the monomial with exponent `m` by `q ^ ⟨a, m⟩`, where
`⟨a, m⟩ = ∑ᵢ a i * m i`. -/
@[simp]
theorem torusScale_single (q : Rˣ) (a : K → ℤ) (m : K →₀ ℤ) (r : R) :
    torusScale q a (single m r) = single m (((q ^ m.sum fun i n ↦ a i * n : Rˣ) : R) * r) := by
  rw [torusScale_def, scale_single, Finsupp.prod, Finsupp.sum]
  congr 3
  simpa only [← zpow_mul] using Finset.prod_zpow_eq_zpow_sum m.support q fun i ↦ a i * m i

/-- The coefficients of a Laurent polynomial after the integer coordinate scaling by `a` are the
original coefficients multiplied by `q ^ ⟨a, m⟩`. -/
@[simp]
theorem coeff_torusScale (q : Rˣ) (a : K → ℤ) (p : LaurentRing R K) (m : K →₀ ℤ) :
    (torusScale q a p).coeff m = ((q ^ m.sum fun i n ↦ a i * n : Rˣ) : R) * p.coeff m := by
  simp only [torusScale_def, coeff_scale, Finsupp.prod, Finsupp.sum, ← zpow_mul,
    Finset.prod_zpow_eq_zpow_sum]

/-- The integer coordinate scaling by `a` sends the variable `X i` to `q ^ (a i) • X i`. -/
@[simp]
theorem torusScale_X (q : Rˣ) (a : K → ℤ) (i : K) :
    torusScale q a (X i : LaurentRing R K) = ((q ^ a i : Rˣ) : R) • X i :=
  scale_X _ i

/-- The zero vector acts as the identity. -/
@[simp]
theorem torusScale_zero (q : Rˣ) : torusScale q (0 : K → ℤ) = (1 : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, Pi.zero_apply, zpow_zero, ← Pi.one_def, map_one]

/-- The action law: the scaling by `a + b` is the composite of the scalings by `a` and by `b`. -/
theorem torusScale_add (q : Rˣ) (a b : K → ℤ) :
    torusScale q (a + b) = (torusScale q a * torusScale q b : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, Pi.add_apply, zpow_add, ← Pi.mul_def, map_mul]

/-- Scaling by `b` and then by `a` is scaling by `a + b`. -/
@[simp]
theorem torusScale_torusScale (q : Rˣ) (a b : K → ℤ) (p : LaurentRing R K) :
    torusScale q a (torusScale q b p) = torusScale q (a + b) p := by
  rw [torusScale_add, AlgEquiv.mul_apply]

/-- The scaling by `-a` is the inverse of the scaling by `a`. -/
theorem torusScale_neg (q : Rˣ) (a : K → ℤ) :
    torusScale q (-a) = ((torusScale q a)⁻¹ : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, Pi.neg_apply, zpow_neg, ← Pi.inv_def, map_inv]

/-- The scaling by `n • a` is the `n`-th power of the scaling by `a`. -/
theorem torusScale_zsmul (q : Rˣ) (n : ℤ) (a : K → ℤ) :
    torusScale q (n • a) = (torusScale q a ^ n : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, Pi.smul_apply, smul_eq_mul, mul_comm n, zpow_mul, ← Pi.pow_def,
    map_zpow]

/-- The inverse of the scaling by `a` is the scaling by `-a`. -/
@[simp]
theorem torusScale_symm (q : Rˣ) (a : K → ℤ) :
    (torusScale q a).symm = (torusScale q (-a) : LaurentRing R K ≃ₐ[R] _) := by
  rw [torusScale_neg, AlgEquiv.aut_inv]

/-- At the parameter `q = 1` every integer vector acts as the identity. -/
@[simp]
theorem torusScale_one_left (a : K → ℤ) :
    torusScale (1 : Rˣ) a = (1 : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, one_zpow, ← Pi.one_def, map_one]

/-- Replacing `q` by `q⁻¹` reverses the direction of the action. -/
theorem torusScale_inv_left (q : Rˣ) (a : K → ℤ) :
    torusScale q⁻¹ a = (torusScale q (-a) : LaurentRing R K ≃ₐ[R] _) := by
  simp only [torusScale_def, inv_zpow', Pi.neg_apply]

/-- **Uniqueness of the integer coordinate scaling**: `torusScale q a` is the only algebra
automorphism of the Laurent ring multiplying each monomial `x^m` by `q ^ ⟨a, m⟩`. -/
theorem torusScale_exists_unique (q : Rˣ) (a : K → ℤ) :
    ∃! e : LaurentRing R K ≃ₐ[R] LaurentRing R K, ∀ m : K →₀ ℤ,
      e (single m 1) = single m ((q ^ m.sum fun i n ↦ a i * n : Rˣ) : R) := by
  refine ⟨torusScale q a, fun m ↦ by simp, fun e he ↦ AlgEquiv.coe_toAlgHom_injective ?_⟩
  refine eq_scale _ _ fun i ↦ ?_
  simp [X_def, he, smul_single]

/-- The integer vector `a` acts trivially exactly when `q ^ a i = 1` for every coordinate `i`. -/
@[simp]
theorem torusScale_eq_one_iff {q : Rˣ} {a : K → ℤ} :
    torusScale q a = 1 ↔ ∀ i, q ^ a i = 1 := by
  simp only [torusScale_def, scale_eq_one_iff, funext_iff, Pi.one_apply]

/-! ### Coordinate `q`-shifts -/

section QShift

variable [DecidableEq K]

/-- The **`q`-shift of the `i`-th coordinate**, `σ_i : x_i ↦ q x_i`, fixing the other
coordinates and the coefficients, as a ring automorphism of the Laurent ring. It is the integer
coordinate scaling `TauCeti.LaurentRing.torusScale q` by the `i`-th standard basis vector,
regarded as a ring automorphism so that it can twist the scalars of a semilinear map. -/
noncomputable def qShift (q : Rˣ) (i : K) : LaurentRing R K ≃+* LaurentRing R K :=
  (torusScale q (Pi.single i 1)).toRingEquiv

instance (q : Rˣ) (i : K) :
    RingHomInvPair (qShift q i : LaurentRing R K →+* LaurentRing R K) (qShift q i).symm :=
  RingHomInvPair.of_ringEquiv _

instance (q : Rˣ) (i : K) :
    RingHomInvPair ((qShift q i).symm : LaurentRing R K →+* LaurentRing R K) (qShift q i) :=
  RingHomInvPair.of_ringEquiv_symm _

/-- The `q`-shift of the `i`-th coordinate is the integer coordinate scaling by the `i`-th
standard basis vector. -/
theorem qShift_apply (q : Rˣ) (i : K) (f : LaurentRing R K) :
    qShift q i f = torusScale q (Pi.single i 1) f :=
  (rfl)

/-- The `q`-shift of the `i`-th coordinate multiplies the monomial with exponent `m` by
`q ^ m i`. -/
@[simp]
theorem qShift_single (q : Rˣ) (i : K) (m : K →₀ ℤ) (r : R) :
    qShift q i (single m r) = single m (((q ^ m i : Rˣ) : R) * r) := by
  rw [qShift_apply, torusScale_single]
  congr 4
  simp +contextual [Pi.single_apply]

/-- The `q`-shift of the `i`-th coordinate fixes the coefficients. -/
theorem qShift_algebraMap (q : Rˣ) (i : K) (b : R) :
    qShift q i (algebraMap R (LaurentRing R K) b) = algebraMap R (LaurentRing R K) b :=
  (torusScale q (Pi.single i 1)).commutes b

/-- The `q`-shift of the `i`-th coordinate sends `x_i` to `q x_i`. -/
@[simp]
theorem qShift_X_self (q : Rˣ) (i : K) : qShift q i (X i : LaurentRing R K) = (q : R) • X i := by
  simp [qShift_apply]

/-- The `q`-shift of the `i`-th coordinate fixes the other variables. -/
@[simp]
theorem qShift_X_of_ne (q : Rˣ) {i j : K} (h : j ≠ i) :
    qShift q i (X j : LaurentRing R K) = X j := by
  simp [qShift_apply, h]

/-- The `q`-shift of the `i`-th coordinate fixes the inverse of every other variable. -/
theorem qShift_inv_unitX_of_ne (q : Rˣ) {i j : K} (h : j ≠ i) :
    qShift q i ((unitX j)⁻¹ : (LaurentRing R K)ˣ) = ((unitX j)⁻¹ : (LaurentRing R K)ˣ) := by
  simp [h]

/-- The `q`-shifts of two coordinates commute. -/
theorem qShift_qShift_comm (q : Rˣ) (i j : K) (f : LaurentRing R K) :
    qShift q i (qShift q j f) = qShift q j (qShift q i f) := by
  simp only [qShift_apply, torusScale_torusScale, add_comm]

/-- The inverse of the `q`-shift by `q` is the `q`-shift by `q⁻¹`. -/
@[simp]
theorem qShift_symm (q : Rˣ) (i : K) :
    (qShift q i).symm = (qShift q⁻¹ i : LaurentRing R K ≃+* LaurentRing R K) := by
  ext f
  simp [qShift, torusScale_inv_left]

/-- At the parameter `q = 1` the coordinate shifts are the identity. -/
@[simp]
theorem qShift_one (i : K) : qShift (1 : Rˣ) i = RingEquiv.refl (LaurentRing R K) := by
  ext f
  simp [qShift_apply]

end QShift

/-! ### Checks -/

/-- With no variables every scaling is the identity. -/
example [IsEmpty K] (q : Rˣ) (a : K → ℤ) : torusScale q a = (1 : LaurentRing R K ≃ₐ[R] _) := by
  rw [torusScale_def, Subsingleton.elim (fun i ↦ q ^ a i) 1, map_one]

/-- In one variable, the shift by `a = 1` sends `x⁻¹` to `q⁻¹ x⁻¹`. -/
example (q : Rˣ) :
    torusScale q (fun _ : Unit ↦ 1) (single (Finsupp.single () (-1)) 1 : LaurentRing R Unit) =
      single (Finsupp.single () (-1)) ((q⁻¹ : Rˣ) : R) := by
  rw [torusScale_single, Finsupp.sum_single_index (by simp)]
  simp

/-- In two variables, the scaling by `a = (2, -1)` sends `x^(-1) y^3` to `q⁻⁵ x^(-1) y^3`. -/
example (q : Rˣ) :
    torusScale q (fun i : Fin 2 ↦ if i = 0 then 2 else -1)
        (single (Finsupp.single 0 (-1) + Finsupp.single 1 3) 1 : LaurentRing R (Fin 2)) =
      single (Finsupp.single 0 (-1) + Finsupp.single 1 3) ((q ^ (-5 : ℤ) : Rˣ) : R) := by
  rw [torusScale_single, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- Over `ℤ` at `q = -1`, the shift `x ↦ q x` is not the identity, but its square is: the
stabilizer of the action is `2ℤ`. -/
example : torusScale (-1 : ℤˣ) (fun _ : Unit ↦ 1) ≠ (1 : LaurentRing ℤ Unit ≃ₐ[ℤ] _) ∧
    torusScale (-1 : ℤˣ) (fun _ : Unit ↦ 2) = (1 : LaurentRing ℤ Unit ≃ₐ[ℤ] _) := by
  refine ⟨fun h ↦ ?_, torusScale_eq_one_iff.2 fun _ ↦ by decide⟩
  exact absurd (torusScale_eq_one_iff.1 h ()) (by decide)

end LaurentRing

end TauCeti
