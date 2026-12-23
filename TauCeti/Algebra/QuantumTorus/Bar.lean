/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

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
inversion automorphism `T ↦ T⁻¹` satisfies `QuantumTorus.BarCondition` whenever `Λ` is
alternating, so the general construction gives the usual involutive bar anti-automorphism.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.1)–(6.2).
-/

public section

namespace TauCeti.QuantumTorus

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L}

section Condition

/-- Scalar compatibility for the bar map: applying `σ` to a multiplication coefficient
gives the coefficient with the arguments of the bilinear form exchanged. -/
abbrev BarCondition (σ : R → R) (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) : Prop :=
  ∀ a b, σ ↑(u ^ Λ a b) = ↑(u ^ Λ b a)

/-- For an alternating form `Λ`, a scalar map sending `u` to `u⁻¹` satisfies the bar
compatibility condition `σ (u ^ Λ a b) = u ^ Λ b a`. -/
theorem barCondition_of_map_eq_inv (hΛ : Λ.IsAlt) {σ : R →* R}
    (hu : σ (u : R) = ((u⁻¹ : Rˣ) : R)) : BarCondition σ u Λ := by
  intro a b
  have hunit : Units.map σ u = u⁻¹ := Units.ext hu
  have hz : Units.map σ (u ^ Λ a b) = u ^ Λ b a := by
    rw [map_zpow, hunit, inv_zpow, ← zpow_neg, hΛ.neg_eq a b]
  have hval := congrArg Units.val hz
  simpa only [Units.coe_map] using hval

/-- The inverse of a bar-compatible scalar automorphism also satisfies the bar
compatibility condition. -/
theorem barCondition_symm {σ : R ≃+* R}
    (hσu : BarCondition σ u Λ) : BarCondition σ.symm.toRingHom u Λ := by
  intro a b
  apply σ.injective
  exact (σ.apply_symm_apply _).trans (hσu b a).symm

end Condition

section BarHom

variable (σ : R →+* R)

-- Use the scalar action obtained by composing the usual algebra map with `σ`.
private noncomputable abbrev barAlgebra : Algebra R (QuantumTorus R L u Λ)ᵐᵒᵖ :=
  ((algebraMap R (QuantumTorus R L u Λ)ᵐᵒᵖ).comp σ).toAlgebra'
    (fun r x ↦ Algebra.commutes (σ r) x)

private noncomputable def barAlgHom (hσu : BarCondition σ u Λ) :
    letI := barAlgebra (L := L) (u := u) (Λ := Λ) σ
    QuantumTorus R L u Λ →ₐ[R] (QuantumTorus R L u Λ)ᵐᵒᵖ := by
  letI := barAlgebra (L := L) (u := u) (Λ := Λ) σ
  refine lift u Λ (fun a ↦ MulOpposite.op (monomial u Λ a))
    (by rw [monomial_zero, MulOpposite.op_one]) fun a b ↦ ?_
  rw [RingHom.smul_toAlgebra', RingHom.comp_apply]
  rw [← MulOpposite.op_mul, monomial_mul_monomial, Algebra.smul_def, hσu a b,
    add_comm b a, MulOpposite.algebraMap_apply, ← MulOpposite.op_mul, Algebra.commutes]

/-- The `σ`-semilinear bar anti-homomorphism `QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ`,
sending `Σ rₐ Xᵃ` to `op (Σ σ(rₐ) Xᵃ)`. -/
noncomputable def barHom (hσu : BarCondition σ u Λ) :
    QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ :=
  @AlgHom.toRingHom _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom σ hσu)

/-- The unopped `σ`-semilinear bar anti-endomorphism `Σ rₐ Xᵃ ↦ Σ σ(rₐ) Xᵃ` on
`QuantumTorus R L u Λ`. -/
noncomputable def bar
    (hσu : BarCondition σ u Λ)
    (f : QuantumTorus R L u Λ) : QuantumTorus R L u Λ :=
  MulOpposite.unop (barHom σ hσu f)

variable {σ} (hσu : BarCondition σ u Λ)

@[simp]
theorem unop_barHom (f : QuantumTorus R L u Λ) :
    MulOpposite.unop (barHom σ hσu f) = bar σ hσu f :=
  (rfl)

@[simp]
theorem op_bar (f : QuantumTorus R L u Λ) :
    MulOpposite.op (bar σ hσu f) = barHom σ hσu f :=
  MulOpposite.op_unop _

/-- The bundled torus bar sends each normalized monomial to its opposite. -/
@[simp]
theorem barHom_monomial (a : L) :
    barHom σ hσu (monomial u Λ a) = MulOpposite.op (monomial u Λ a) := by
  let _ : Algebra R (QuantumTorus R L u Λ)ᵐᵒᵖ := barAlgebra σ
  unfold barHom barAlgHom
  exact lift_monomial (fun b ↦ MulOpposite.op (monomial u Λ b)) _ _ a

/-- The torus bar fixes every normalized monomial. -/
@[simp]
theorem bar_monomial (a : L) :
    bar σ hσu (monomial u Λ a) = monomial u Λ a :=
  congrArg MulOpposite.unop (barHom_monomial hσu a)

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
  simp only [← unop_barHom, map_mul, MulOpposite.unop_mul]

@[simp]
theorem barHom_algebraMap (r : R) :
    barHom σ hσu (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap R (QuantumTorus R L u Λ)ᵐᵒᵖ (σ r) :=
  @AlgHom.commutes _ _ _ _ _ _ _ (barAlgebra σ) (barAlgHom σ hσu) r

@[simp]
theorem bar_algebraMap (r : R) :
    bar σ hσu (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap R (QuantumTorus R L u Λ) (σ r) := by
  simpa only [unop_barHom, MulOpposite.algebraMap_apply, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (barHom_algebraMap hσu r)

@[simp]
theorem bar_smul (r : R) (f : QuantumTorus R L u Λ) :
    bar σ hσu (r • f) = σ r • bar σ hσu f := by
  rw [Algebra.smul_def, bar_mul, bar_algebraMap, Algebra.smul_def, Algebra.commutes]

/-- The bar applies `σ` coefficientwise in the normalized monomial basis. -/
@[simp]
theorem basis_repr_bar (f : QuantumTorus R L u Λ) (a : L) :
    (basis u Λ).repr (bar σ hσu f) a = σ ((basis u Λ).repr f a) := by
  let g : QuantumTorus R L u Λ →ₛₗ[σ] QuantumTorus R L u Λ :=
    { toFun := bar σ hσu
      map_add' := bar_add hσu
      map_smul' := bar_smul hσu }
  have h : (basis u Λ).repr.toLinearMap.comp g =
      (Finsupp.mapRange.linearMap σ.toSemilinearMap).comp (basis u Λ).repr.toLinearMap := by
    apply (basis u Λ).ext
    intro b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.mapRange.linearMap_apply,
      RingHom.toSemilinearMap_apply, g, LinearMap.coe_mk, AddHom.coe_mk, basis_apply,
      bar_monomial, basis_repr_monomial, Finsupp.mapRange_single, RingHom.toFun_eq_coe, map_one]
  exact congrArg (· a) (LinearMap.congr_fun h f)

@[simp]
theorem bar_neg {R : Type*} [CommRing R] {u : Rˣ} (σ : R →+* R)
    (hσu : BarCondition σ u Λ)
    (f : QuantumTorus R L u Λ) :
    bar σ hσu (-f) = -bar σ hσu f :=
  congrArg MulOpposite.unop (map_neg (barHom σ hσu) f)

@[simp]
theorem bar_sub {R : Type*} [CommRing R] {u : Rˣ} (σ : R →+* R)
    (hσu : BarCondition σ u Λ)
    (f g : QuantumTorus R L u Λ) :
    bar σ hσu (f - g) = bar σ hσu f - bar σ hσu g :=
  congrArg MulOpposite.unop (map_sub (barHom σ hσu) f g)

/-- If `τ ∘ σ = id`, then `bar τ ∘ bar σ = id`. -/
theorem bar_bar_of_comp {τ : R →+* R}
    (hτu : BarCondition τ u Λ)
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
  let _ : Algebra R (QuantumTorus R L u Λ)ᵐᵒᵖ := barAlgebra σ
  let φ' : QuantumTorus R L u Λ →ₐ[R] (QuantumTorus R L u Λ)ᵐᵒᵖ :=
    { φ with commutes' := hscal }
  have h : φ' = barAlgHom σ hσu := by
    apply algHom_ext
    intro a
    -- Use the underlying ring homomorphisms to apply the monomial formulas.
    change φ (monomial u Λ a) = barHom σ hσu (monomial u Λ a)
    rw [hmon, barHom_monomial]
  exact congrArg AlgHom.toRingHom h

end BarHom

section BarRingEquiv

/-- When `σ` is a scalar ring automorphism satisfying the bar condition, `barHom` upgrades
to a ring equivalence `QuantumTorus R L u Λ ≃+* (QuantumTorus R L u Λ)ᵐᵒᵖ`. -/
noncomputable def barRingEquiv (σ : R ≃+* R)
    (hσu : BarCondition σ u Λ) :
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
    (hσu : BarCondition σ u Λ) :
    (barRingEquiv (u := u) (Λ := Λ) σ hσu :
      QuantumTorus R L u Λ →+* (QuantumTorus R L u Λ)ᵐᵒᵖ) =
      barHom σ.toRingHom hσu :=
  (rfl)

@[simp]
theorem barRingEquiv_apply (σ : R ≃+* R)
    (hσu : BarCondition σ u Λ)
    (f : QuantumTorus R L u Λ) :
    barRingEquiv σ hσu f = MulOpposite.op (bar σ.toRingHom hσu f) :=
  (op_bar hσu f).symm

@[simp]
theorem barRingEquiv_symm_op (σ : R ≃+* R)
    (hσu : BarCondition σ u Λ)
    (f : QuantumTorus R L u Λ) :
    (barRingEquiv σ hσu).symm (MulOpposite.op f) =
      bar σ.symm.toRingHom (barCondition_symm hσu) f :=
  (rfl)

end BarRingEquiv

section GenericLaurent

variable {A : Type*} [CommSemiring A]

/-- In `LaurentPolynomial A`, the inversion `T ↦ T⁻¹` satisfies the bar compatibility
condition for every alternating form `Λ`. -/
theorem barCondition_invert_genericUnit (hΛ : Λ.IsAlt) :
    BarCondition (LaurentPolynomial.invert (R := A)) (LaurentPolynomial.genericUnit A) Λ := by
  apply barCondition_of_map_eq_inv hΛ
    (σ := (LaurentPolynomial.invert (R := A)).toRingHom.toMonoidHom)
  simp

end GenericLaurent

end TauCeti.QuantumTorus
