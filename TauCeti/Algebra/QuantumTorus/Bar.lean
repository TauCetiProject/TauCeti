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
    (hσu : BarCondition σ u Λ) : BarCondition σ.symm u Λ := by
  intro a b
  apply σ.injective
  rw [RingEquiv.apply_symm_apply, hσu b a]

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
  let scalar := algebraMap R (QuantumTorus R L u Λ)ᵐᵒᵖ
  letI := barAlgebra (L := L) (u := u) (Λ := Λ) σ
  refine lift u Λ (fun a ↦ MulOpposite.op (monomial u Λ a))
    (by rw [monomial_zero, MulOpposite.op_one]) fun a b ↦ ?_
  -- Express the twisted scalar multiplication using the usual algebra map.
  change MulOpposite.op (monomial u Λ a) * MulOpposite.op (monomial u Λ b) =
    scalar (σ ↑(u ^ Λ a b)) * MulOpposite.op (monomial u Λ (a + b))
  dsimp only [scalar]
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

/-- The torus bar fixes every normalized monomial. -/
@[simp]
theorem bar_monomial (a : L) :
    bar σ hσu (monomial u Λ a) = monomial u Λ a := by
  have h : barHom σ hσu (monomial u Λ a) = MulOpposite.op (monomial u Λ a) := by
    let _ : Algebra R (QuantumTorus R L u Λ)ᵐᵒᵖ := barAlgebra σ
    unfold barHom barAlgHom
    exact lift_monomial _ _ _ a
  exact congrArg MulOpposite.unop h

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
    -- Evaluate the composed maps on a basis vector.
    change (basis u Λ).repr (bar σ hσu (basis u Λ b)) =
      Finsupp.mapRange σ (map_zero σ) ((basis u Λ).repr (basis u Λ b))
    rw [basis_apply, bar_monomial, basis_repr_monomial, Finsupp.mapRange_single, map_one]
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
    rw [hmon, ← op_bar, bar_monomial]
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

/-- The canonical involutive bar anti-automorphism on a quantum torus over `A[T;T⁻¹]`
with alternating form `Λ`, twisting scalars by `T ↦ T⁻¹`. -/
noncomputable def laurentBarRingEquiv (hΛ : Λ.IsAlt) :
    QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ ≃+*
      (QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ)ᵐᵒᵖ :=
  barRingEquiv (LaurentPolynomial.invert (R := A)).toRingEquiv (barCondition_invert_genericUnit hΛ)

/-- The canonical involutive bar map on a quantum torus over `A[T;T⁻¹]` with
alternating form `Λ`. -/
noncomputable def laurentBar (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ :=
  bar (LaurentPolynomial.invert (R := A)).toRingHom (barCondition_invert_genericUnit hΛ) f

theorem laurentBar_def (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ f =
      bar (LaurentPolynomial.invert (R := A)).toRingHom (barCondition_invert_genericUnit hΛ) f :=
  (rfl)

@[simp]
theorem laurentBarRingEquiv_apply (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBarRingEquiv hΛ f = MulOpposite.op (laurentBar hΛ f) :=
  barRingEquiv_apply ..

@[simp]
theorem laurentBar_one (hΛ : Λ.IsAlt) :
    laurentBar hΛ (1 : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) =
      1 :=
  bar_one (barCondition_invert_genericUnit hΛ)

@[simp]
theorem laurentBar_zero (hΛ : Λ.IsAlt) :
    laurentBar hΛ (0 : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) =
      0 :=
  bar_zero (barCondition_invert_genericUnit hΛ)

@[simp]
theorem laurentBar_add (hΛ : Λ.IsAlt)
    (f g : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (f + g) = laurentBar hΛ f + laurentBar hΛ g :=
  bar_add (barCondition_invert_genericUnit hΛ) f g

@[simp]
theorem laurentBar_algebraMap (hΛ : Λ.IsAlt) (r : LaurentPolynomial A) :
    laurentBar hΛ (algebraMap (LaurentPolynomial A)
        (QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) r) =
      algebraMap (LaurentPolynomial A)
        (QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ)
        (LaurentPolynomial.invert r) :=
  bar_algebraMap (barCondition_invert_genericUnit hΛ) r

/-- The Laurent inversion bar fixes every normalized monomial. -/
@[simp]
theorem laurentBar_monomial (hΛ : Λ.IsAlt) (a : L) :
    laurentBar (A := A) hΛ (monomial (LaurentPolynomial.genericUnit A) Λ a) =
      monomial (LaurentPolynomial.genericUnit A) Λ a :=
  bar_monomial (barCondition_invert_genericUnit hΛ) a

/-- Laurent inversion gives an involutive bar. -/
@[simp]
theorem laurentBar_laurentBar (hΛ : Λ.IsAlt)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (laurentBar hΛ f) = f :=
  bar_bar (barCondition_invert_genericUnit hΛ) LaurentPolynomial.involutive_invert f

@[simp]
theorem laurentBar_mul (hΛ : Λ.IsAlt)
    (f g : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (f * g) = laurentBar hΛ g * laurentBar hΛ f :=
  bar_mul (barCondition_invert_genericUnit hΛ) f g

@[simp]
theorem laurentBar_smul (hΛ : Λ.IsAlt) (r : LaurentPolynomial A)
    (f : QuantumTorus (LaurentPolynomial A) L (LaurentPolynomial.genericUnit A) Λ) :
    laurentBar hΛ (r • f) = LaurentPolynomial.invert r • laurentBar hΛ f :=
  bar_smul (barCondition_invert_genericUnit hΛ) r f

end GenericLaurent

end TauCeti.QuantumTorus
