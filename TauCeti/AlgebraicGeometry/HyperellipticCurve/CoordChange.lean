/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Model
public import Mathlib.Algebra.Group.MinimalAxioms
import TauCeti.RingTheory.Polynomial.Resultant.Covariance

/-!
# Changes of coordinates of hyperelliptic Weierstrass models

A change of coordinates of genus `g` over a commutative ring `R` is a triple `(M, e, t)` with
`M = [[a, b], [c, d]] ∈ GL₂(R)`, `e ∈ Rˣ` and `t ∈ R[X]` of degree at most `g + 1`. It substitutes
`x = (a x' + b) / (c x' + d)` and `y = (e y' + t(x')) / (c x' + d) ^ (g + 1)` into the equation
`y² + h(x) y = f(x)` of a model `W : Model R g`, and clearing denominators gives the new model
`h' = e⁻¹ (2t + H)`, `f' = e⁻² (F - t² - H t)`, where `F = f ∘_{2g+2} M` and `H = h ∘_{g+1} M` are
the homogeneous substitutions `Polynomial.homogSubst` (division-free, so that this makes sense over
every ring). These are the changes of coordinates preserving the shape of a Weierstrass model,
parallel to Mathlib's `WeierstrassCurve.VariableChange` in genus one.

The composition law `(M₁, e₁, t₁) * (M₂, e₂, t₂) = (M₂ M₁, e₁ e₂, e₂ t₁ + t₂ ∘_{g+1} M₁)` makes
the triples a group for which the substitution is a left action on models; the matrices multiply
in the opposite order, so the Möbius part is a homomorphism to `GL₂(R)ᵐᵒᵖ`. The scalar triples
`(λ, λ ^ (g + 1), 0)` are central and act trivially on every model, and the hyperelliptic involution
`(1, -1, -h)` fixes its model.

## Main definitions

* `TauCeti.HyperellipticCurve.CoordChange R g`: the group of changes of coordinates.
* `CoordChange.map`: applying a ring homomorphism to a change of coordinates.
* `CoordChange.toGL`: the Möbius part, a homomorphism to `(GL (Fin 2) R)ᵐᵒᵖ`.
* `CoordChange.scalar`: the central scalar triples `(λ, λ ^ (g + 1), 0)`.
* `CoordChange.rescale`: the rescaling `x = x' / u`, `y = y' / u` by a unit `u`.
* `Model.involution`: the hyperelliptic involution `(1, -1, -h)` of a model.
* `Model.transform`: the substitution formula for an arbitrary matrix, scalar and shear.
* The left action `γ • W` of `CoordChange R g` on `Model R g`.

## Main results

* `CoordChange.weierstrassForm_smul`: `4f' + h'² = e⁻² · (4f + h²) ∘_{2g+2} M`.
* `CoordChange.map_smul`: the action commutes with ring homomorphisms.
* `CoordChange.Δ_smul`: **the transformation law of the discriminant**,
  `Δ(γ • W) = e^{-4(2g+1)} det(M)^{(2g+1)(2g+2)} Δ(W)`, valid in every characteristic.
* `Model.weierstrassForm_transform`, `Model.map_transform`, `Model.Δ_transform`: the same results
  for `Model.transform` with an arbitrary matrix and scalar.
* `Model.exists_map_transform`: every `Model.transform` is the image under a ring homomorphism of
  one over a domain of characteristic zero.
* `CoordChange.scalar_smul`, `Model.involution_smul`: these changes of coordinates fix the model.
* `CoordChange.two_mul_t_add_homogSubst_h`: if `(M, e, t)` fixes the model, then
  `2t + h ∘_{g+1} M = e h`.
* `Model.commute_involution`: the hyperelliptic involution commutes with every change of
  coordinates fixing the model.

## Implementation notes

The transformation law is first proved for arbitrary `M`, `u` in place of `e⁻¹`, and `t` over a
domain of characteristic zero, where it follows from the covariance of the binary-form
discriminant (`Polynomial.formDiscr_homogSubst`) after cancelling the power of `2` relating `Δ` to
`disc_{2g+2}(4f + h²)`. It is then specialised from the polynomial ring over `ℤ` in all the
coefficients, which reaches characteristic `2` as well; `Model.exists_map_transform` packages this
specialisation step for reuse.

## References

* Q. Liu, *Global Weierstrass equations of hyperelliptic curves*, arXiv:2109.07318, Remark 3.6.
* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.3.
* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342
  (1994).
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

/-- A **change of coordinates** of genus `g` over `R`: a triple `(M, e, t)` with
`M = [[a, b], [c, d]] ∈ GL₂(R)`, `e ∈ Rˣ` and `t ∈ R[X]` of degree at most `g + 1`. It acts on the
coordinates of a model `y² + h(x) y = f(x)` by `x = (a x' + b) / (c x' + d)` and
`y = (e y' + t(x')) / (c x' + d) ^ (g + 1)`. -/
@[ext]
structure CoordChange (R : Type*) [CommRing R] (g : ℕ) where
  /-- The Möbius part `[[a, b], [c, d]]`, substituting `x = (a x' + b) / (c x' + d)`. -/
  M : GL (Fin 2) R
  /-- The scaling of `y`. -/
  e : Rˣ
  /-- The shear of `y`, a polynomial in `x'`. -/
  t : R[X]
  natDegree_t_le : t.natDegree ≤ g + 1

namespace CoordChange

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] {g : ℕ}

/-! ### The group of changes of coordinates -/

noncomputable instance : One (CoordChange R g) :=
  ⟨⟨1, 1, 0, by simp⟩⟩

/-- The composition `(M₁, e₁, t₁) * (M₂, e₂, t₂) = (M₂ M₁, e₁ e₂, e₂ t₁ + t₂ ∘_{g+1} M₁)`: acting
by the product is acting by the second factor first. -/
noncomputable instance : Mul (CoordChange R g) :=
  ⟨fun γ₁ γ₂ ↦ ⟨γ₂.M * γ₁.M, γ₁.e * γ₂.e, C (γ₂.e : R) * γ₁.t + γ₂.t.homogSubst (g + 1) γ₁.M,
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans γ₁.natDegree_t_le)
      (natDegree_homogSubst_le _ _ _))⟩⟩

/-- The inverse `(M, e, t)⁻¹ = (M⁻¹, e⁻¹, -e⁻¹ (t ∘_{g+1} M⁻¹))`. -/
noncomputable instance : Inv (CoordChange R g) :=
  ⟨fun γ ↦ ⟨γ.M⁻¹, γ.e⁻¹, -(C ((γ.e⁻¹ : Rˣ) : R) * γ.t.homogSubst (g + 1) γ.M⁻¹), by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans (natDegree_homogSubst_le _ _ _)⟩⟩

@[simp]
theorem one_M : (1 : CoordChange R g).M = 1 :=
  (rfl)

@[simp]
theorem one_e : (1 : CoordChange R g).e = 1 :=
  (rfl)

@[simp]
theorem one_t : (1 : CoordChange R g).t = 0 :=
  (rfl)

@[simp]
theorem mul_M (γ₁ γ₂ : CoordChange R g) : (γ₁ * γ₂).M = γ₂.M * γ₁.M :=
  (rfl)

@[simp]
theorem mul_e (γ₁ γ₂ : CoordChange R g) : (γ₁ * γ₂).e = γ₁.e * γ₂.e :=
  (rfl)

@[simp]
theorem mul_t (γ₁ γ₂ : CoordChange R g) :
    (γ₁ * γ₂).t = C (γ₂.e : R) * γ₁.t + γ₂.t.homogSubst (g + 1) γ₁.M :=
  (rfl)

@[simp]
theorem inv_M (γ : CoordChange R g) : γ⁻¹.M = γ.M⁻¹ :=
  (rfl)

@[simp]
theorem inv_e (γ : CoordChange R g) : γ⁻¹.e = γ.e⁻¹ :=
  (rfl)

@[simp]
theorem inv_t (γ : CoordChange R g) :
    γ⁻¹.t = -(C ((γ.e⁻¹ : Rˣ) : R) * γ.t.homogSubst (g + 1) γ.M⁻¹) :=
  (rfl)

noncomputable instance : Group (CoordChange R g) :=
  Group.ofLeftAxioms
    (fun γ₁ γ₂ γ₃ ↦ by
      ext : 1
      · simp [mul_assoc]
      · simp [mul_assoc]
      · simp only [mul_t, mul_M, mul_e, Units.val_mul, homogSubst_mul_matrix, add_homogSubst,
          C_mul_homogSubst, map_mul]
        ring)
    (fun γ ↦ by ext : 1 <;> simp [homogSubst_one _ γ.natDegree_t_le])
    (fun γ ↦ by
      ext : 1
      · simp
      · simp
      · simp [← mul_assoc, ← C_mul])

/-! ### The Möbius part -/

/-- The Möbius part `(M, e, t) ↦ M` of a change of coordinates, a homomorphism to the opposite of
`GL₂(R)`: the matrices of a composition multiply in the reverse order. -/
noncomputable def toGL : CoordChange R g →* (GL (Fin 2) R)ᵐᵒᵖ where
  toFun γ := MulOpposite.op γ.M
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toGL_apply (γ : CoordChange R g) : toGL γ = MulOpposite.op γ.M :=
  (rfl)

theorem toGL_surjective : Function.Surjective (toGL : CoordChange R g →* _) :=
  fun M ↦ ⟨⟨M.unop, 1, 0, by simp⟩, rfl⟩

/-- The kernel of the Möbius part consists of the triples `(1, e, t)`. -/
theorem mem_ker_toGL {γ : CoordChange R g} : γ ∈ (toGL : CoordChange R g →* _).ker ↔ γ.M = 1 := by
  simp [MonoidHom.mem_ker]

/-! ### Base change -/

/-- The change of coordinates obtained by applying a ring homomorphism to `M`, `e` and `t`. -/
noncomputable def map (φ : R →+* S) : CoordChange R g →* CoordChange S g where
  toFun γ := ⟨Matrix.GeneralLinearGroup.map φ γ.M, Units.map φ γ.e, γ.t.map φ,
    natDegree_map_le.trans γ.natDegree_t_le⟩
  map_one' := by ext : 1 <;> simp
  map_mul' γ₁ γ₂ := by
    ext : 1 <;> simp [Polynomial.map_add, Polynomial.map_mul, map_homogSubst]

@[simp]
theorem map_M (φ : R →+* S) (γ : CoordChange R g) :
    (map φ γ).M = Matrix.GeneralLinearGroup.map φ γ.M :=
  (rfl)

@[simp]
theorem map_e (φ : R →+* S) (γ : CoordChange R g) : (map φ γ).e = Units.map φ γ.e :=
  (rfl)

@[simp]
theorem map_t (φ : R →+* S) (γ : CoordChange R g) : (map φ γ).t = γ.t.map φ :=
  (rfl)

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (CoordChange R g) := by
  ext γ : 2 <;> simp

theorem map_comp (φ : R →+* S) (ψ : S →+* A) :
    map (ψ.comp φ) = (map ψ).comp (map φ : CoordChange R g →* _) := by
  ext γ : 2
  · ext i j
    simp
  · ext
    simp
  · simp [Polynomial.map_map]

/-! ### The scalar triples -/

/-- The **scalar triple** `(λ, λ ^ (g + 1), 0)`, the change of coordinates `x = x'`, `y = y'`
written with the scalar matrix `λ · 1`. These form a central subgroup acting trivially on every
model (`CoordChange.scalar_mem_center`, `CoordChange.scalar_smul`). -/
noncomputable def scalar : Rˣ →* CoordChange R g where
  toFun l := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) l, l ^ (g + 1), 0, by simp⟩
  map_one' := by ext : 1 <;> simp
  map_mul' l m := by
    ext : 1
    · simp only [map_mul, mul_M]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    · simp [mul_pow]
    · simp

@[simp]
theorem scalar_M (l : Rˣ) :
    (scalar l : CoordChange R g).M = Matrix.GeneralLinearGroup.scalar (Fin 2) l :=
  (rfl)

@[simp]
theorem scalar_e (l : Rˣ) : (scalar l : CoordChange R g).e = l ^ (g + 1) :=
  (rfl)

@[simp]
theorem scalar_t (l : Rˣ) : (scalar l : CoordChange R g).t = 0 :=
  (rfl)

@[simp]
theorem map_scalar (φ : R →+* S) (l : Rˣ) :
    map φ (scalar l : CoordChange R g) = scalar (Units.map φ l) := by
  ext : 1
  · ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite φ]
  · simp
  · simp

/-- The scalar triples are central. -/
theorem scalar_mem_center (l : Rˣ) :
    (scalar l : CoordChange R g) ∈ Subgroup.center (CoordChange R g) := by
  refine Subgroup.mem_center_iff.mpr fun γ ↦ ?_
  ext : 1
  · simp only [mul_M, scalar_M]
    exact Matrix.GeneralLinearGroup.scalar_commute l γ.M
  · simp [mul_comm]
  · simp only [mul_t, scalar_M, scalar_t, scalar_e]
    rw [Matrix.GeneralLinearGroup.coe_scalar, homogSubst_scalar _ γ.natDegree_t_le]
    simp

/-- The scalar triples form a normal subgroup, since they are central. -/
instance normal_range_scalar : (scalar : Rˣ →* CoordChange R g).range.Normal :=
  Subgroup.normal_of_le_center (by rintro _ ⟨l, rfl⟩; exact scalar_mem_center l)

/-! ### Rescaling -/

/-- The **rescaling** `([[1, 0], [0, u]], u ^ g, 0)` by a unit `u`, the change of coordinates
`x = x' / u`, `y = y' / u` (`CoordChange.rescale_smul_f`, `CoordChange.rescale_smul_h`). -/
noncomputable def rescale : Rˣ →* CoordChange R g where
  toFun u := ⟨Matrix.GeneralLinearGroup.mk'' !![1, 0; 0, (u : R)] (by simp [Matrix.det_fin_two]),
    u ^ g, 0, by simp⟩
  map_one' := by
    ext : 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp
    · simp
  map_mul' u v := by
    ext : 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · simp [mul_pow]
    · simp

@[simp]
theorem coe_rescale_M (u : Rˣ) :
    ((rescale u : CoordChange R g).M : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 0, (u : R)] :=
  (rfl)

/-- Up to the scalar `u`, the matrix `[[1, 0], [0, u]]` of a rescaling is `[[u⁻¹, 0], [0, 1]]`,
which substitutes `x = u⁻¹ x'`. -/
private theorem rescale_M_eq_smul (u : Rˣ) :
    ((rescale u : CoordChange R g).M : Matrix (Fin 2) (Fin 2) R) =
      (u : R) • !![((u⁻¹ : Rˣ) : R), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rescale]

@[simp]
theorem rescale_e (u : Rˣ) : (rescale u : CoordChange R g).e = u ^ g :=
  (rfl)

@[simp]
theorem rescale_t (u : Rˣ) : (rescale u : CoordChange R g).t = 0 :=
  (rfl)

@[simp]
theorem map_rescale (φ : R →+* S) (u : Rˣ) :
    map φ (rescale u : CoordChange R g) = rescale (Units.map φ u) := by
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp
  · simp

end CoordChange

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-! ### Transforming a model -/

/-- The model `(u² (F - t² - H t), u (2t + H))` with `F = f ∘_{2g+2} M`, `H = h ∘_{g+1} M`, for an
arbitrary matrix `M`, scalar `u` and polynomial `t` of degree at most `g + 1`. The action of a
change of coordinates `(M, e, t)` is this model with `u = e⁻¹` (`CoordChange.smul_eq_transform`). -/
noncomputable def transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ g + 1) (W : Model R g) : Model R g where
  f := C u ^ 2 * (W.f.homogSubst (2 * g + 2) M - t ^ 2 - W.h.homogSubst (g + 1) M * t)
  h := C u * (2 * t + W.h.homogSubst (g + 1) M)
  natDegree_f_le := by
    have hF := natDegree_homogSubst_le W.f (2 * g + 2) M
    have hH := natDegree_homogSubst_le W.h (g + 1) M
    rw [← C_pow]
    refine (natDegree_C_mul_le _ _).trans <| (natDegree_sub_le _ _).trans <| max_le
      ((natDegree_sub_le _ _).trans (max_le hF (natDegree_pow_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega))
  natDegree_h_le := by
    refine (natDegree_C_mul_le _ _).trans <| (natDegree_add_le _ _).trans <| max_le ?_
      (natDegree_homogSubst_le _ _ _)
    exact natDegree_mul_le.trans (by simpa using ht)

@[simp]
theorem transform_f (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X]) (ht : t.natDegree ≤ g + 1)
    (W : Model R g) : (W.transform M u t ht).f =
      C u ^ 2 * (W.f.homogSubst (2 * g + 2) M - t ^ 2 - W.h.homogSubst (g + 1) M * t) :=
  (rfl)

@[simp]
theorem transform_h (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X]) (ht : t.natDegree ≤ g + 1)
    (W : Model R g) : (W.transform M u t ht).h = C u * (2 * t + W.h.homogSubst (g + 1) M) :=
  (rfl)

/-- **The Weierstrass form of a transformed model.** The form `4f' + h'²` of
`W.transform M u t ht` is `u² · (4f + h²) ∘_{2g+2} M`; in particular the shear `t` does not
change it. -/
theorem weierstrassForm_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ g + 1) (W : Model R g) :
    (W.transform M u t ht).weierstrassForm =
      C u ^ 2 * W.weierstrassForm.homogSubst (2 * g + 2) M := by
  simp only [weierstrassForm_def, transform_f, transform_h, add_homogSubst, ofNat_mul_homogSubst]
  rw [← mul_add_one 2 g, sq_homogSubst W.h W.natDegree_h_le]
  ring

/-- Transforming a model commutes with ring homomorphisms. -/
theorem map_transform (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ g + 1) (W : Model R g) :
    (W.transform M u t ht).map φ =
      (W.map φ).transform (M.map φ) (φ u) (t.map φ) (natDegree_map_le.trans ht) := by
  ext : 1 <;> simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    map_homogSubst]

/-! ### The transformation law of the discriminant -/

/-- The transformation law for `transform` over a domain of characteristic zero, where the power
of `2` relating `Δ` to the binary-form discriminant of the Weierstrass form can be cancelled. -/
private theorem Δ_transform_of_charZero [IsDomain R] [CharZero R] (M : Matrix (Fin 2) (Fin 2) R)
    (u : R) (t : R[X]) (ht : t.natDegree ≤ g + 1) (W : Model R g) :
    (W.transform M u t ht).Δ =
      u ^ (4 * (2 * g + 1)) * M.det ^ ((2 * g + 1) * (2 * g + 2)) * W.Δ := by
  refine mul_left_cancel₀ (pow_ne_zero (4 * (g + 1)) (two_ne_zero (α := R))) ?_
  rw [two_pow_mul_Δ, weierstrassForm_transform, mul_left_comm, two_pow_mul_Δ, ← C_pow,
    formDiscr_C_mul, formDiscr_homogSubst, ← pow_mul,
    show 2 * (2 * (2 * g + 2) - 2) = 4 * (2 * g + 1) by omega,
    show (2 * g + 2) * (2 * g + 2 - 1) = (2 * g + 1) * (2 * g + 2) by
      rw [show 2 * g + 2 - 1 = 2 * g + 1 by omega, mul_comm]]
  ring

/-- The ring of universal coefficients for `transform`: polynomials in the entries of `M`, in `u`
and in the coefficients of `t`, over the coefficient ring of the universal model. -/
private abbrev UnivRing (g : ℕ) : Type :=
  MvPolynomial ((Fin 2 × Fin 2) ⊕ Option (Fin (g + 2)))
    (MvPolynomial (Fin (2 * g + 3) ⊕ Fin (g + 2)) ℤ)

/-- **Every `transform` is specialised from one over a characteristic-zero domain.** For an
arbitrary model `W`, matrix `M`, scalar `u` and shear `t` over `R` there are a domain `A` of
characteristic zero, data `W₀`, `M₀`, `u₀`, `t₀` over `A` and a ring homomorphism `φ : A →+* R`
mapping them to `W`, `M`, `u`, `t`, and hence `W₀.transform M₀ u₀ t₀ ht₀` to
`W.transform M u t ht`. An identity for `transform` proved over domains of characteristic zero and
compatible with ring homomorphisms therefore holds over every commutative ring. -/
theorem exists_map_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ g + 1) (W : Model R g) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (φ : A →+* R)
      (M₀ : Matrix (Fin 2) (Fin 2) A) (u₀ : A) (t₀ : A[X]) (ht₀ : t₀.natDegree ≤ g + 1)
      (W₀ : Model A g),
      W₀.map φ = W ∧ M₀.map φ = M ∧ φ u₀ = u ∧ t₀.map φ = t ∧
        (W₀.transform M₀ u₀ t₀ ht₀).map φ = W.transform M u t ht := by
  -- The universal data: the universal model, and indeterminates for the entries of `M`, for `u`
  -- and for the coefficients of `t`.
  let M₀ : Matrix (Fin 2) (Fin 2) (UnivRing g) := Matrix.of fun i j ↦ MvPolynomial.X (.inl (i, j))
  let u₀ : UnivRing g := MvPolynomial.X (.inr none)
  let ψ : MvPolynomial (Fin (g + 1 + 1)) ℤ →+* UnivRing g :=
    (MvPolynomial.aeval fun j : Fin (g + 2) ↦
      (MvPolynomial.X (.inr (some j)) : UnivRing g)).toRingHom
  let t₀ : (UnivRing g)[X] := (universalPoly (g + 1)).map ψ
  have ht₀ : t₀.natDegree ≤ g + 1 := natDegree_map_le.trans (natDegree_universalPoly _).le
  let W₀ : Model (UnivRing g) g := (universal g).map MvPolynomial.C
  -- The specialisation at the coefficients of `W`, the entries of `M`, `u` and the coefficients
  -- of `t`.
  let φ : UnivRing g →+* R :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := ℤ) W.coeffs : _ →+* R)
      (Sum.elim (fun ij ↦ M ij.1 ij.2) fun o ↦ o.elim u fun j ↦ t.coeff j)
  have hW : W₀.map φ = W := by
    rw [map_map, MvPolynomial.eval₂Hom_comp_C, map_universal]
  have hM : M₀.map φ = M := by
    ext i j
    simp [M₀, φ]
  have hu : φ u₀ = u := by simp [u₀, φ]
  have ht' : t₀.map φ = t := by
    have hψ : φ.comp ψ = (MvPolynomial.aeval fun j : Fin (g + 2) ↦ t.coeff j).toRingHom :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ, φ]) fun _ ↦ by simp [ψ, φ]
    rw [Polynomial.map_map, hψ, map_universalPoly_of_natDegree_le ht]
  refine ⟨UnivRing g, inferInstance, inferInstance, inferInstance, φ, M₀, u₀, t₀, ht₀, W₀, hW, hM,
    hu, ht', ?_⟩
  simp only [map_transform, hW, hM, hu, ht']

/-- **The transformation law of the discriminant for `transform`.** For an arbitrary matrix `M`,
scalar `u` and shear `t`, `Δ(W.transform M u t ht) = u^{4(2g+1)} det(M)^{(2g+1)(2g+2)} Δ(W)`, in
every characteristic. -/
theorem Δ_transform (M : Matrix (Fin 2) (Fin 2) R) (u : R) (t : R[X])
    (ht : t.natDegree ≤ g + 1) (W : Model R g) :
    (W.transform M u t ht).Δ =
      u ^ (4 * (2 * g + 1)) * M.det ^ ((2 * g + 1) * (2 * g + 2)) * W.Δ := by
  obtain ⟨A, _, _, _, φ, M₀, u₀, t₀, ht₀, W₀, hW, hM, hu, -, hT⟩ := exists_map_transform M u t ht W
  have h₀ := congrArg φ (Δ_transform_of_charZero M₀ u₀ t₀ ht₀ W₀)
  rw [← map_Δ, hT] at h₀
  simpa only [map_mul, map_pow, ← map_Δ, hW, hu, RingHom.map_det, RingHom.mapMatrix_apply,
    hM] using h₀

end Model

namespace CoordChange

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] {g : ℕ}

/-! ### The action on models -/

/-- A change of coordinates `γ = (M, e, t)` sends the model `y² + h y = f` to
`y² + e⁻¹ (2t + H) y = e⁻² (F - t² - H t)` with `F = f ∘_{2g+2} M` and `H = h ∘_{g+1} M`. -/
noncomputable instance : SMul (CoordChange R g) (Model R g) :=
  ⟨fun γ W ↦ W.transform γ.M ((γ.e⁻¹ : Rˣ) : R) γ.t γ.natDegree_t_le⟩

theorem smul_eq_transform (γ : CoordChange R g) (W : Model R g) :
    γ • W = W.transform γ.M ((γ.e⁻¹ : Rˣ) : R) γ.t γ.natDegree_t_le :=
  (rfl)

@[simp]
theorem smul_f (γ : CoordChange R g) (W : Model R g) :
    (γ • W).f = C ((γ.e⁻¹ : Rˣ) : R) ^ 2 * (W.f.homogSubst (2 * g + 2) γ.M - γ.t ^ 2 -
      W.h.homogSubst (g + 1) γ.M * γ.t) :=
  (rfl)

@[simp]
theorem smul_h (γ : CoordChange R g) (W : Model R g) :
    (γ • W).h = C ((γ.e⁻¹ : Rˣ) : R) * (2 * γ.t + W.h.homogSubst (g + 1) γ.M) :=
  (rfl)

/-- Changes of coordinates act on models on the left. -/
noncomputable instance : MulAction (CoordChange R g) (Model R g) where
  one_smul W := by
    ext : 1 <;> simp [homogSubst_one _ W.natDegree_f_le, homogSubst_one _ W.natDegree_h_le]
  mul_smul γ₁ γ₂ W := by
    -- Both sides are computed in terms of `F = f ∘ M₂M₁`, `H = h ∘ M₂M₁`, `T = t₂ ∘ M₁` and
    -- `t₁`; they agree modulo `e₂⁻¹ e₂ = 1`.
    have h2 : 2 * g + 2 = (g + 1) + (g + 1) := by ring
    have hsq : (γ₂.t ^ 2).homogSubst (2 * g + 2) γ₁.M = (γ₂.t.homogSubst (g + 1) γ₁.M) ^ 2 := by
      rw [← mul_add_one 2 g, sq_homogSubst _ γ₂.natDegree_t_le]
    have hHt : (W.h.homogSubst (g + 1) γ₂.M * γ₂.t).homogSubst (2 * g + 2) γ₁.M =
        (W.h.homogSubst (g + 1) γ₂.M).homogSubst (g + 1) γ₁.M *
          γ₂.t.homogSubst (g + 1) γ₁.M := by
      rw [h2, mul_homogSubst _ _ (natDegree_homogSubst_le _ _ _) γ₂.natDegree_t_le]
    have hu : C ((γ₂.e⁻¹ : Rˣ) : R) * C (γ₂.e : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    ext : 1
    · simp only [smul_f, smul_h, mul_t, mul_M, mul_e, mul_inv, Units.val_mul, map_mul,
        ← homogSubst_mul_matrix, sub_homogSubst, ← C_pow, C_mul_homogSubst, hsq, hHt,
        ofNat_mul_homogSubst, add_homogSubst]
      simp only [homogSubst_mul_matrix, C_pow]
      linear_combination (-(C ((γ₁.e⁻¹ : Rˣ) : R)) ^ 2 * γ₁.t *
        ((C ((γ₂.e⁻¹ : Rˣ) : R) * C (γ₂.e : R) + 1) * γ₁.t + C ((γ₂.e⁻¹ : Rˣ) : R) *
          (2 * γ₂.t.homogSubst (g + 1) γ₁.M +
            (W.h.homogSubst (g + 1) γ₂.M).homogSubst (g + 1) γ₁.M))) * hu
    · simp only [smul_h, mul_t, mul_M, mul_e, mul_inv, Units.val_mul, map_mul,
        homogSubst_mul_matrix, add_homogSubst, ofNat_mul_homogSubst, C_mul_homogSubst]
      linear_combination (2 * C ((γ₁.e⁻¹ : Rˣ) : R) * γ₁.t) * hu

/-! ### The substitution identity -/

/-- For a change of coordinates in any `R`-algebra, if
`a x' + b = D m` and `D ^ (g + 1) Y = e y' + t(x')` for `D = c x' + d`, then substituting
`x = m`, `y = Y` into the equation of `W` gives, after multiplying by `D ^ (2g + 2)`, the
equation of `γ • W` at `(x', y')` multiplied by `e²`. -/
theorem pow_mul_equation_eq (γ : CoordChange R g) (W : Model R g) {L : Type*}
    [CommRing L] [Algebra R L] {x' y' m Y : L}
    (hm : algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 0 0) * x' +
        algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 0 1) =
      (algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 0) * x' +
        algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 1)) * m)
    (hY : (algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 0) * x' +
        algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 1)) ^ (g + 1) * Y =
      algebraMap R L γ.e * y' + aeval x' γ.t) :
    (algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 0) * x' +
        algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 1)) ^ (2 * g + 2) *
        (Y ^ 2 + aeval m W.h * Y - aeval m W.f) =
      algebraMap R L γ.e ^ 2 * (y' ^ 2 + aeval x' (γ • W).h * y' - aeval x' (γ • W).f) := by
  have hF := aeval_homogSubst_of_eq_mul W.natDegree_f_le _ hm
  have hH := aeval_homogSubst_of_eq_mul W.natDegree_h_le _ hm
  set D := algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 0) * x' +
    algebraMap R L ((γ.M : Matrix (Fin 2) (Fin 2) R) 1 1)
  set E := algebraMap R L γ.e
  set I := algebraMap R L ((γ.e⁻¹ : Rˣ) : R)
  set T := aeval x' γ.t
  set F := aeval x' (W.f.homogSubst (2 * g + 2) γ.M)
  set H := aeval x' (W.h.homogSubst (g + 1) γ.M)
  have hEI : E * I = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hh : aeval x' (γ • W).h = I * (2 * T + H) := by simp [smul_h, I, T, H, map_ofNat]
  have hf : aeval x' (γ • W).f = I ^ 2 * (F - T ^ 2 - H * T) := by simp [smul_f, I, T, H, F]
  clear_value D E I T F H
  rw [hh, hf]
  linear_combination (D ^ (g + 1) * Y + E * y' + T + H) * hY -
    D ^ (g + 1) * Y * hH + hF + (-(E * (2 * T + H) * y') + (E * I + 1) * (F - T ^ 2 - H * T)) * hEI

/-! ### The Weierstrass form and base change -/

/-- **The Weierstrass form after a change of coordinates.** The form `4f' + h'²` of `γ • W` is
`e⁻² · (4f + h²) ∘_{2g+2} M`; in particular the shear `t` does not change it. -/
theorem weierstrassForm_smul (γ : CoordChange R g) (W : Model R g) :
    (γ • W).weierstrassForm =
      C ((γ.e⁻¹ : Rˣ) : R) ^ 2 * W.weierstrassForm.homogSubst (2 * g + 2) γ.M := by
  rw [smul_eq_transform, Model.weierstrassForm_transform]

/-- Changes of coordinates commute with ring homomorphisms. -/
theorem map_smul (φ : R →+* S) (γ : CoordChange R g) (W : Model R g) :
    (γ • W).map φ = map φ γ • W.map φ := by
  rw [smul_eq_transform, Model.map_transform, smul_eq_transform]
  ext : 1 <;> simp

/-! ### The transformation law of the discriminant -/

/-- **The transformation law of the discriminant.** For `γ = (M, e, t)`,
`Δ(γ • W) = e^{-4(2g+1)} det(M)^{(2g+1)(2g+2)} Δ(W)`, in every characteristic. -/
theorem Δ_smul (γ : CoordChange R g) (W : Model R g) :
    (γ • W).Δ = ((γ.e⁻¹ : Rˣ) : R) ^ (4 * (2 * g + 1)) *
      (γ.M : Matrix (Fin 2) (Fin 2) R).det ^ ((2 * g + 1) * (2 * g + 2)) * W.Δ := by
  rw [smul_eq_transform, Model.Δ_transform]

/-- A change of coordinates preserves the property that the discriminant is a unit. -/
@[simp]
theorem isUnit_Δ_smul_iff (γ : CoordChange R g) (W : Model R g) :
    IsUnit (γ • W).Δ ↔ IsUnit W.Δ := by
  have hdet : IsUnit (γ.M : Matrix (Fin 2) (Fin 2) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.M.isUnit
  rw [Δ_smul, IsUnit.mul_iff, IsUnit.mul_iff]
  simp [(γ.e⁻¹).isUnit.pow _, hdet.pow _]

/-! ### The action of a rescaling -/

/-- The rescaling `x = x' / u`, `y = y' / u` sends `f(x)` to `u² f(x / u)`. -/
theorem rescale_smul_f (u : Rˣ) (W : Model R g) :
    ((rescale u : CoordChange R g) • W).f =
      C ((u : R) ^ 2) * W.f.comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  have hu : (((u ^ g)⁻¹ : Rˣ) : R) ^ 2 * (u : R) ^ (2 * g + 2) = (u : R) ^ 2 := by
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    group
  rw [smul_f, rescale_t, rescale_e, rescale_M_eq_smul, homogSubst_smul_matrix,
    homogSubst_eq_comp _ W.natDegree_f_le, smul_eq_C_mul, ← hu]
  simp only [map_mul, map_pow, map_zero, add_zero]
  ring

/-- The rescaling `x = x' / u`, `y = y' / u` sends `h(x)` to `u h(x / u)`. -/
theorem rescale_smul_h (u : Rˣ) (W : Model R g) :
    ((rescale u : CoordChange R g) • W).h = C (u : R) * W.h.comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  have hu : (((u ^ g)⁻¹ : Rˣ) : R) * (u : R) ^ (g + 1) = u := by
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    group
  rw [smul_h, rescale_t, rescale_e, rescale_M_eq_smul, homogSubst_smul_matrix,
    homogSubst_eq_comp _ W.natDegree_h_le, smul_eq_C_mul]
  simp only [mul_zero, zero_add, map_zero, add_zero]
  rw [← mul_assoc, ← C_mul, hu]

/-! ### Changes of coordinates fixing a model -/

/-- The scalar triples `(λ, λ ^ (g + 1), 0)` act trivially on every model, so the action of
`CoordChange R g` on models is not faithful as soon as `R` has a unit `λ ≠ 1`. -/
@[simp]
theorem scalar_smul (l : Rˣ) (W : Model R g) : (scalar l : CoordChange R g) • W = W := by
  have hl : C (((l ^ (g + 1))⁻¹ : Rˣ) : R) * C (l : R) ^ (g + 1) = 1 := by
    rw [← C_pow, ← C_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, C_1]
  ext : 1
  · simp only [smul_f, scalar_M, scalar_e, scalar_t, Matrix.GeneralLinearGroup.coe_scalar,
      homogSubst_scalar W.f W.natDegree_f_le, homogSubst_scalar W.h W.natDegree_h_le, C_pow]
    linear_combination (C (((l ^ (g + 1))⁻¹ : Rˣ) : R) * C (l : R) ^ (g + 1) + 1) * W.f * hl
  · simp only [smul_h, scalar_M, scalar_e, scalar_t, Matrix.GeneralLinearGroup.coe_scalar,
      homogSubst_scalar W.h W.natDegree_h_le, C_pow]
    linear_combination W.h * hl

/-- A change of coordinates `(M, e, t)` fixing the model fixes `h`, which reads
`2t + h ∘_{g+1} M = e h`. -/
theorem two_mul_t_add_homogSubst_h {W : Model R g} {γ : CoordChange R g} (hγ : γ • W = W) :
    2 * γ.t + W.h.homogSubst (g + 1) γ.M = C (γ.e : R) * W.h := by
  have hh := congrArg Model.h hγ
  rw [smul_h] at hh
  have hu : C (γ.e : R) * C ((γ.e⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
  linear_combination C (γ.e : R) * hh - (2 * γ.t + W.h.homogSubst (g + 1) γ.M) * hu

end CoordChange

namespace Model

variable {R : Type*} [CommRing R] {g : ℕ}

/-- The **hyperelliptic involution** `(x, y) ↦ (x, -y - h(x))` of a model `y² + h(x) y = f(x)`, as
the change of coordinates `(1, -1, -h)`. It fixes the model (`Model.involution_smul`) and is its
own inverse (`Model.involution_mul_involution`). -/
noncomputable def involution (W : Model R g) : CoordChange R g :=
  ⟨1, -1, -W.h, by simpa using W.natDegree_h_le⟩

@[simp]
theorem involution_M (W : Model R g) : W.involution.M = 1 :=
  (rfl)

@[simp]
theorem involution_e (W : Model R g) : W.involution.e = -1 :=
  (rfl)

@[simp]
theorem involution_t (W : Model R g) : W.involution.t = -W.h :=
  (rfl)

@[simp]
theorem map_involution {S : Type*} [CommRing S] (W : Model R g) (φ : R →+* S) :
    CoordChange.map φ W.involution = (W.map φ).involution := by
  ext : 1 <;> simp

/-- The hyperelliptic involution fixes its model. -/
@[simp]
theorem involution_smul (W : Model R g) : W.involution • W = W := by
  ext : 1 <;> simp [homogSubst_one _ W.natDegree_f_le, homogSubst_one _ W.natDegree_h_le] <;> ring

/-- The hyperelliptic involution is an involution. -/
@[simp]
theorem involution_mul_involution (W : Model R g) : W.involution * W.involution = 1 := by
  ext : 1 <;> simp [homogSubst_one _ W.natDegree_h_le]

/-- **The hyperelliptic involution commutes with every change of coordinates fixing the model.** -/
theorem commute_involution (W : Model R g) {γ : CoordChange R g} (hγ : γ • W = W) :
    Commute W.involution γ := by
  -- Both products are `(M, -e, t')`; the two shears `t - e h` and `-t - h ∘ M` agree because `γ`
  -- fixes `h` (`CoordChange.two_mul_t_add_homogSubst_h`).
  ext : 1
  · simp
  · simp [mul_comm]
  · simp only [CoordChange.mul_t, involution_t, involution_e, involution_M, Units.val_neg,
      Units.val_one, map_neg, map_one, homogSubst_one _ γ.natDegree_t_le, neg_homogSubst]
    linear_combination CoordChange.two_mul_t_add_homogSubst_h hγ

end Model

end TauCeti.HyperellipticCurve
