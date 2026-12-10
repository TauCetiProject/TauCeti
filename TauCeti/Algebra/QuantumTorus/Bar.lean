/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.ZMod.Basic

/-!
# Bar involutions on based quantum tori

Given a scalar ring endomorphism `σ : R →+* R` satisfying `σ (u ^ Λ a b) = u ^ Λ b a`
for all exponents `a, b` (for example `σ u = u⁻¹` when `Λ` is alternating), the
normalized monomials `Xᵃ` of `TauCeti.QuantumTorus R L u Λ` satisfy the opposite
multiplication law under `σ`:

`(σ r • Xᵃ) * (σ s • Xᵇ) = σ (r * s) • σ (u ^ Λ b a) • Xᵃ⁺ᵇ`.

Consequently `Σ rₐ Xᵃ ↦ Σ σ(rₐ) Xᵃ` defines a `σ`-semilinear anti-homomorphism
`QuantumTorus.barHom : QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ`, packaged
also as the unopped map `QuantumTorus.bar` and, when `σ` is a ring automorphism, the
ring anti-automorphism `QuantumTorus.barRingEquiv`. It is involutive whenever `σ` is
involutive, and fixes every normalized monomial `Xᵃ`.

In the generic quantum torus over `LaurentPolynomial A` with unit parameter `T`, the
inversion automorphism `T ↦ T⁻¹` induces the usual involutive bar anti-automorphism
`QuantumTorus.laurentBarRingEquiv` whenever `Λ` is alternating.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.1)–(6.2).
-/

public section

namespace TauCeti.QuantumTorus

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L}

section Condition

/-- For an alternating form `Λ`, a scalar map sending `u` to `u⁻¹` satisfies the bar
compatibility condition `σ (u ^ Λ a b) = u ^ Λ b a`. -/
theorem barCondition_of_map_eq_inv (hΛ : Λ.IsAlt) {σ : R →+* R}
    (hu : σ (u : R) = ((u⁻¹ : Rˣ) : R)) (a b : L) :
    σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R) := by
  have hunit : Units.map σ.toMonoidHom u = u⁻¹ := Units.ext hu
  have hz : Units.map σ.toMonoidHom (u ^ Λ a b) = u ^ Λ b a := by
    rw [map_zpow, hunit, inv_zpow, ← zpow_neg, hΛ.neg_eq a b]
  have hval := congrArg Units.val hz
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hval
  exact hval

/-- The inverse of a bar-compatible scalar automorphism also satisfies the bar
compatibility condition. -/
theorem barCondition_symm {σ : R ≃+* R}
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) (a b : L) :
    σ.symm ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R) := by
  apply σ.injective
  rw [RingEquiv.apply_symm_apply, hσu b a]

end Condition

section BarHom

variable (σ : R →+* R)

/-- The `σ`-semilinear map `Σ rₐ Xᵃ ↦ Σ σ(rₐ) Xᵃ` underlying the bar involution. -/
private noncomputable def barLinear : QuantumTorus R L u Λ →ₛₗ[σ] QuantumTorus R L u Λ where
  toFun f := ((basis u Λ).repr f).sum fun a r ↦ σ r • monomial u Λ a
  map_add' f g := by
    rw [map_add]
    exact Finsupp.sum_add_index' (by simp) (by simp [add_smul])
  map_smul' r f := by
    rw [map_smul, Finsupp.sum_smul_index' (by simp)]
    simp [Finsupp.smul_sum, mul_smul]

private theorem barLinear_monomial (a : L) :
    barLinear σ (monomial u Λ a) = monomial u Λ a := by
  simp [barLinear]

private theorem barLinear_mul
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f g : QuantumTorus R L u Λ) :
    barLinear σ (f * g) = barLinear σ g * barLinear σ f := by
  have hL (a : L) :
      (barLinear σ).comp (LinearMap.mulLeft R (monomial u Λ a)) =
        ((LinearMap.mulRight R (monomial u Λ a)).comp (barLinear σ)).comp
          (LinearMap.id : QuantumTorus R L u Λ →ₗ[R] _) := by
    apply (basis u Λ).ext
    intro b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, basis_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, monomial_mul_monomial, map_smulₛₗ, barLinear_monomial,
      hσu a b, add_comm a b]
  have key :
      (barLinear σ).comp (LinearMap.mulRight R g) =
        (LinearMap.mulLeft R (barLinear σ g)).comp (barLinear σ) := by
    apply (basis u Λ).ext
    intro a
    simpa [barLinear_monomial] using LinearMap.congr_fun (hL a) g
  simpa using LinearMap.congr_fun key f

/-- The `σ`-semilinear bar anti-homomorphism `QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ`,
sending `Σ rₐ Xᵃ` to `op (Σ σ(rₐ) Xᵃ)`. -/
noncomputable def barHom
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ where
  toFun f := MulOpposite.op (barLinear σ f)
  map_one' := by
    rw [← monomial_zero, barLinear_monomial, monomial_zero, MulOpposite.op_one]
  map_mul' f g := by
    rw [barLinear_mul σ hσu, MulOpposite.op_mul]
  map_zero' := by
    rw [map_zero, MulOpposite.op_zero]
  map_add' f g := by
    rw [map_add, MulOpposite.op_add]

/-- The unopped `σ`-semilinear bar anti-endomorphism `Σ rₐ Xᵃ ↦ Σ σ(rₐ) Xᵃ` on
`QuantumTorus R L u Λ`. -/
noncomputable def bar
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f : QuantumTorus R L u Λ) : QuantumTorus R L u Λ :=
  MulOpposite.unop (barHom σ hσu f)

variable {σ} (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))

theorem bar_def (f : QuantumTorus R L u Λ) :
    bar σ hσu f = MulOpposite.unop (barHom σ hσu f) :=
  (rfl)

@[simp]
theorem unop_barHom (f : QuantumTorus R L u Λ) :
    MulOpposite.unop (barHom σ hσu f) = bar σ hσu f :=
  (rfl)

@[simp]
theorem op_bar (f : QuantumTorus R L u Λ) :
    MulOpposite.op (bar σ hσu f) = barHom σ hσu f :=
  MulOpposite.op_unop _

@[simp]
theorem bar_monomial (a : L) :
    bar σ hσu (monomial u Λ a) = monomial u Λ a :=
  barLinear_monomial σ a

@[simp]
theorem bar_one : bar σ hσu (1 : QuantumTorus R L u Λ) = 1 :=
  congrArg MulOpposite.unop (barHom σ hσu).map_one

@[simp]
theorem bar_zero : bar σ hσu (0 : QuantumTorus R L u Λ) = 0 :=
  congrArg MulOpposite.unop (barHom σ hσu).map_zero

@[simp]
theorem bar_add (f g : QuantumTorus R L u Λ) :
    bar σ hσu (f + g) = bar σ hσu f + bar σ hσu g :=
  congrArg MulOpposite.unop ((barHom σ hσu).map_add f g)

@[simp]
theorem bar_mul (f g : QuantumTorus R L u Λ) :
    bar σ hσu (f * g) = bar σ hσu g * bar σ hσu f := by
  rw [bar_def, map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem bar_smul (r : R) (f : QuantumTorus R L u Λ) :
    bar σ hσu (r • f) = σ r • bar σ hσu f :=
  (barLinear σ).map_smulₛₗ r f

@[simp]
theorem bar_algebraMap (r : R) :
    bar σ hσu (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap R (QuantumTorus R L u Λ) (σ r) := by
  simp only [Algebra.algebraMap_eq_smul_one, bar_smul, bar_one]

@[simp]
theorem barHom_algebraMap (r : R) :
    barHom σ hσu (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap R (QuantumTorus R L u Λ)ᵐᵒᵖ (σ r) := by
  rw [← op_bar, bar_algebraMap, MulOpposite.algebraMap_apply]

@[simp]
theorem basis_repr_bar (f : QuantumTorus R L u Λ) (a : L) :
    (basis u Λ).repr (bar σ hσu f) a = σ ((basis u Λ).repr f a) := by
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective f
  induction c using Finsupp.induction with
  | zero => simp
  | single_add b r c _ _ hc =>
    have hsingle : (basis u Λ).repr.symm (Finsupp.single b r) = r • monomial u Λ b := by
      rw [← basis_apply, Module.Basis.repr_symm_single]
    simp only [map_add, bar_add, hsingle, bar_smul, bar_monomial, map_smul,
      basis_repr_monomial, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, LinearEquiv.apply_symm_apply, hc]
    by_cases hba : b = a <;> simp [hba]

@[simp]
theorem bar_neg {R : Type*} [CommRing R] {u : Rˣ} (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f : QuantumTorus R L u Λ) :
    bar σ hσu (-f) = -bar σ hσu f :=
  (barLinear σ).map_neg f

@[simp]
theorem bar_sub {R : Type*} [CommRing R] {u : Rˣ} (σ : R →+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f g : QuantumTorus R L u Λ) :
    bar σ hσu (f - g) = bar σ hσu f - bar σ hσu g :=
  (barLinear σ).map_sub f g

/-- Composing two bar maps composes their scalar endomorphisms on coefficients. -/
theorem basis_repr_bar_bar {τ : R →+* R}
    (hτu : ∀ a b, τ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f : QuantumTorus R L u Λ) (a : L) :
    (basis u Λ).repr (bar τ hτu (bar σ hσu f)) a = τ (σ ((basis u Λ).repr f a)) := by
  simp

/-- If `τ ∘ σ = id`, then `bar τ ∘ bar σ = id`. -/
theorem bar_bar_of_comp {τ : R →+* R}
    (hτu : ∀ a b, τ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (hcomp : ∀ r, τ (σ r) = r) (f : QuantumTorus R L u Λ) :
    bar τ hτu (bar σ hσu f) = f := by
  apply (basis u Λ).repr.injective
  ext a
  simp [hcomp]

/-- When `σ` is involutive, `bar σ` is an involution. -/
@[simp]
theorem bar_bar (hσ : Function.Involutive σ) (f : QuantumTorus R L u Λ) :
    bar σ hσu (bar σ hσu f) = f :=
  bar_bar_of_comp hσu hσu hσ f

/-- When `σ` is injective, `bar σ` is injective. -/
theorem bar_injective (hσ : Function.Injective σ) :
    Function.Injective (bar (u := u) (Λ := Λ) σ hσu) := by
  intro f g hfg
  apply (basis u Λ).repr.injective
  ext a
  exact hσ (by simpa using congrArg (fun x ↦ (basis u Λ).repr x a) hfg)

/-- A ring map into the opposite torus that acts as `σ` on scalars and fixes every
normalized monomial equals `barHom σ hσu`. -/
theorem eq_barHom_of_map_monomial
    {φ : QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ}
    (hscal : ∀ r, φ (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap R (QuantumTorus R L u Λ)ᵐᵒᵖ (σ r))
    (hmon : ∀ a, φ (monomial u Λ a) = MulOpposite.op (monomial u Λ a)) :
    φ = barHom σ hσu := by
  ext f
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective f
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a r c _ _ hc =>
    have hsmul : (basis u Λ).repr.symm (Finsupp.single a r) =
        algebraMap R (QuantumTorus R L u Λ) r * monomial u Λ a := by
      rw [← Algebra.smul_def, ← basis_apply, Module.Basis.repr_symm_single]
    simp only [map_add, hsmul, map_mul, hscal, hmon, ← op_bar, bar_monomial, bar_algebraMap,
      MulOpposite.algebraMap_apply, hc]

end BarHom

section BarRingEquiv

/-- When `σ` is a scalar ring automorphism satisfying the bar condition, `barHom` upgrades
to a ring equivalence `QuantumTorus R L u Λ ≃+* (QuantumTorus R L u Λ)ᵐᵒᵖ`. -/
noncomputable def barRingEquiv (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    QuantumTorus R L u Λ ≃+* (QuantumTorus R L u Λ)ᵐᵒᵖ where
  toFun := barHom σ.toRingHom hσu
  invFun x := bar σ.symm.toRingHom (barCondition_symm hσu) (MulOpposite.unop x)
  left_inv f := bar_bar_of_comp hσu (barCondition_symm hσu) (fun r ↦ σ.left_inv r) f
  right_inv x := by
    obtain ⟨f, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op <|
      bar_bar_of_comp (barCondition_symm hσu) hσu (fun r ↦ σ.right_inv r) f
  map_mul' f g := (barHom σ.toRingHom hσu).map_mul f g
  map_add' f g := (barHom σ.toRingHom hσu).map_add f g

@[simp]
theorem toRingHom_barRingEquiv (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R)) :
    (barRingEquiv (u := u) (Λ := Λ) σ hσu :
      QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ) =
      barHom σ.toRingHom hσu :=
  (rfl)

@[simp]
theorem barRingEquiv_apply (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f : QuantumTorus R L u Λ) :
    barRingEquiv σ hσu f = MulOpposite.op (bar σ.toRingHom hσu f) :=
  (op_bar hσu f).symm

@[simp]
theorem barRingEquiv_symm_op (σ : R ≃+* R)
    (hσu : ∀ a b, σ ((u ^ Λ a b : Rˣ) : R) = ((u ^ Λ b a : Rˣ) : R))
    (f : QuantumTorus R L u Λ) :
    (barRingEquiv σ hσu).symm (MulOpposite.op f) =
      bar σ.symm.toRingHom (barCondition_symm hσu) f :=
  (rfl)

end BarRingEquiv

section GenericLaurent

variable {A : Type*} [CommSemiring A]

/-- In `LaurentPolynomial A`, the inversion `T ↦ T⁻¹` satisfies the bar compatibility
condition for every alternating form `Λ`. -/
theorem laurentBarCondition (hΛ : Λ.IsAlt) (a b : L) :
    (LaurentPolynomial.invert (R := A))
      ((LaurentPolynomial.genericUnit A ^ Λ a b : (LaurentPolynomial A)ˣ) :
        LaurentPolynomial A) =
      ((LaurentPolynomial.genericUnit A ^ Λ b a : (LaurentPolynomial A)ˣ) :
        LaurentPolynomial A) := by
  refine barCondition_of_map_eq_inv hΛ (σ := (LaurentPolynomial.invert (R := A)).toRingHom) ?_ a b
  simp

/-- The canonical involutive bar anti-automorphism on a quantum torus over `A[T;T⁻¹]`
with alternating form `Λ`, twisting scalars by `T ↦ T⁻¹`. -/
noncomputable def laurentBarRingEquiv (hΛ : Λ.IsAlt) :
    QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ ≃+*
      (QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ)ᵐᵒᵖ :=
  barRingEquiv (LaurentPolynomial.invert (R := A)).toRingEquiv (laurentBarCondition hΛ)

/-- The canonical involutive bar map on a quantum torus over `A[T;T⁻¹]` with
alternating form `Λ`. -/
noncomputable def laurentBar (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ :=
  bar (LaurentPolynomial.invert (R := A)).toRingHom (laurentBarCondition hΛ) f

@[simp]
theorem laurentBar_monomial (hΛ : Λ.IsAlt) (a : L) :
    laurentBar (A := A) hΛ (monomial (LaurentPolynomial.genericUnit A) Λ a) =
      monomial (LaurentPolynomial.genericUnit A) Λ a :=
  bar_monomial (laurentBarCondition hΛ) a

@[simp]
theorem laurentBar_laurentBar (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (laurentBar hΛ f) = f :=
  bar_bar (laurentBarCondition hΛ) LaurentPolynomial.involutive_invert f

@[simp]
theorem laurentBar_mul (hΛ : Λ.IsAlt)
    (f g : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (f * g) = laurentBar hΛ g * laurentBar hΛ f :=
  bar_mul (laurentBarCondition hΛ) f g

@[simp]
theorem laurentBar_smul (hΛ : Λ.IsAlt) (r : LaurentPolynomial A)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (r • f) = LaurentPolynomial.invert r • laurentBar hΛ f :=
  bar_smul (laurentBarCondition hΛ) r f

end GenericLaurent

section ZModSevenCheck

/-- The scalar parameter `u = 2` in `𝔽₇ = ZMod 7`. -/
def twoUnitZMod7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

@[simp]
theorem val_twoUnitZMod7 : (twoUnitZMod7 : ZMod 7) = 2 := (rfl)

/-- Over `𝔽₇`, `u = 2` has multiplicative order `3`. -/
theorem orderOf_twoUnitZMod7 : orderOf twoUnitZMod7 = 3 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by rw [Units.ext_iff]; simp only [Units.val_pow_eq_pow_val, val_twoUnitZMod7,
      Units.val_one]; decide, fun m hm0 hm3 ↦ ?_⟩
  intro hm
  rw [Units.ext_iff] at hm
  simp only [Units.val_pow_eq_pow_val, val_twoUnitZMod7, Units.val_one] at hm
  interval_cases m <;> exact absurd hm (by decide)

/-- The adjacent-chart cubic identity `(1 + 2X)(1 + X)(1 + 4X) = 1 + X^3` over `𝔽₇`. -/
theorem zmod_seven_exchange_product :
    ((1 + 2 * Polynomial.X) * (1 + Polynomial.X) * (1 + 4 * Polynomial.X) :
      Polynomial (ZMod 7)) = 1 + Polynomial.X ^ 3 := by
  have h7 : (7 : Polynomial (ZMod 7)) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 7 →+* Polynomial (ZMod 7)) 7,
      (by decide : (7 : ZMod 7) = 0), Polynomial.C_0]
  have h14 : (14 : Polynomial (ZMod 7)) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 7 →+* Polynomial (ZMod 7)) 14,
      (by decide : (14 : ZMod 7) = 0), Polynomial.C_0]
  have h8 : (8 : Polynomial (ZMod 7)) = 1 := by
    rw [← map_ofNat (Polynomial.C : ZMod 7 →+* Polynomial (ZMod 7)) 8,
      (by decide : (8 : ZMod 7) = 1), Polynomial.C_1]
  calc
    ((1 + 2 * Polynomial.X) * (1 + Polynomial.X) * (1 + 4 * Polynomial.X) : Polynomial (ZMod 7))
      = 1 + 7 * Polynomial.X + 14 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 := by ring
    _ = 1 + Polynomial.X ^ 3 := by
        rw [h7, h14, h8]
        ring

/-- Over `𝔽₇`, no ring endomorphism sends `u = 2` to `u⁻¹ = 4`, so the bar compatibility
condition fails whenever `Λ a b = 1` and `Λ b a = -1`. -/
theorem not_exists_barCondition_zmod_seven {L : Type*} [AddCommGroup L]
    (Λ : LinearMap.BilinForm ℤ L) {a b : L} (hab : Λ a b = 1) (hba : Λ b a = -1) :
    ¬ ∃ σ : ZMod 7 →+* ZMod 7,
      ∀ x y, σ ((twoUnitZMod7 ^ Λ x y : (ZMod 7)ˣ) : ZMod 7) =
        ((twoUnitZMod7 ^ Λ y x : (ZMod 7)ˣ) : ZMod 7) := by
  rintro ⟨σ, hσ⟩
  have h := hσ a b
  rw [hab, hba, zpow_one, zpow_neg_one, val_twoUnitZMod7] at h
  have hinv : ((twoUnitZMod7⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 4 := (rfl)
  have h2 : (2 : ZMod 7) = 1 + 1 := rfl
  rw [hinv, h2, map_add, map_one] at h
  exact absurd h (by decide)

end ZModSevenCheck

end TauCeti.QuantumTorus
