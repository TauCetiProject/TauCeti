/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

/-!
# Genus-one models of degree five

A genus-one model of degree five over a commutative ring `R` is a `5 × 5` alternating matrix `Φ`
(`Φᵀ = -Φ` with zero diagonal) whose entries are linear forms in five variables; when it is
non-singular over a field, the `4 × 4` Pfaffians of `Φ` cut out a curve of genus one in `ℙ⁴` with
a divisor of degree five, its hyperplane section. The group `𝒢₅(R) = GL₅(R) × GL₅(R)` acts on
such matrices: `[A, B]` sends `Φ` to `A Φ Aᵀ` and substitutes `xⱼ ← ∑ᵢ bᵢⱼ xᵢ`. Its determinant
is `(det A)² det B`; it is the character for which the invariants `c₄`, `c₆` and `Δ` of a
genus-one model of degree five are relative invariants of weights four, six and twelve
(Fisher, §4).

The central torus `t ↦ [t I₅, t⁻² I₅]` lies in the kernel of the determinant and acts trivially on
alternating matrices of linear forms, since `A Φ Aᵀ = t² Φ` for `A = t I₅` while substituting
`t⁻² x` multiplies a linear form by `t⁻²`.

The action is a representation `AlternatingMatrix.rep` of `𝒢₅(R)` on all `5 × 5` matrices of
polynomials in five variables, and the alternating matrices of linear forms form the
subrepresentation `AlternatingMatrix.models`.

## Main definitions

* `TauCeti.GenusOneModel.AlternatingMatrix.rep`: the representation
  `[A, B] ↦ (Φ ↦ A Φ(Bᵀx) Aᵀ)` of `GL₅(R) × GL₅(R)`.
* `TauCeti.GenusOneModel.AlternatingMatrix.models`: the subrepresentation of alternating matrices
  of linear forms.
* `TauCeti.GenusOneModel.AlternatingMatrix.det`: the determinant character
  `[A, B] ↦ (det A)² det B`.
* `TauCeti.GenusOneModel.AlternatingMatrix.scalar`: the central torus `t ↦ [t I₅, t⁻² I₅]`.

## Main results

* `TauCeti.GenusOneModel.AlternatingMatrix.det_scalar`: the central torus has determinant one.
* `TauCeti.GenusOneModel.AlternatingMatrix.rep_scalar_apply`: the central torus fixes every
  alternating matrix of linear forms.
* `TauCeti.GenusOneModel.AlternatingMatrix.scalar_mem_center`,
  `TauCeti.GenusOneModel.AlternatingMatrix.scalar_injective`: it is a central copy of `Rˣ`.
* `TauCeti.GenusOneModel.AlternatingMatrix.map_rep`,
  `TauCeti.GenusOneModel.AlternatingMatrix.det_map`,
  `TauCeti.GenusOneModel.AlternatingMatrix.map_mem_models`: the action, the determinant and the
  models commute with base change along a ring homomorphism.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §§3–4.
* T. Fisher, *Minimisation and reduction of 5-coverings of elliptic curves*, Algebra Number
  Theory 7 (2013), 1179–1205, §1.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GenusOneModel.AlternatingMatrix

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The action of `𝒢₅(R) = GL₅(R) × GL₅(R)` on `5 × 5` matrices of polynomials in five
variables: `[A, B]` substitutes `xⱼ ← ∑ᵢ bᵢⱼ xᵢ` in every entry of `Φ` and then sends it to
`A Φ Aᵀ`. -/
noncomputable def rep : Representation R (GL (Fin 5) R × GL (Fin 5) R)
    (Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)) where
  toFun g :=
    { toFun Φ := (g.1 : Matrix (Fin 5) (Fin 5) R).map C *
        Φ.map (polynomialAction (g.2 : Matrix (Fin 5) (Fin 5) R)) *
          ((g.1 : Matrix (Fin 5) (Fin 5) R).map C)ᵀ
      map_add' Φ Φ' := by rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
      map_smul' c Φ := by
        rw [Matrix.map_smul _ c fun p ↦ map_smul _ c p, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply] }
  map_one' := LinearMap.ext fun Φ ↦ by simp [Matrix.map_one _ (map_zero C) (map_one C)]
  map_mul' g h := LinearMap.ext fun Φ ↦ by
    have hC (N A : Matrix (Fin 5) (Fin 5) R) : (A.map C).map (polynomialAction N) = A.map C := by
      ext
      simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, Prod.fst_mul, Prod.snd_mul,
      Units.val_mul, Matrix.map_mul, transpose_mul, polynomialAction_mul, AlgHom.coe_comp,
      ← Matrix.map_map, transpose_map, hC, Matrix.mul_assoc]

variable {R}

@[simp]
theorem rep_apply (g : GL (Fin 5) R × GL (Fin 5) R)
    (Φ : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)) :
    rep R g Φ =
      (g.1 : Matrix (Fin 5) (Fin 5) R).map C *
        Φ.map (polynomialAction (g.2 : Matrix (Fin 5) (Fin 5) R)) *
          ((g.1 : Matrix (Fin 5) (Fin 5) R).map C)ᵀ :=
  (rfl)

variable (R) in
/-- The **central torus** `t ↦ [t I₅, t⁻² I₅]` of `𝒢₅(R)`. It fixes every alternating matrix of
linear forms (`AlternatingMatrix.rep_scalar_apply`). -/
noncomputable def scalar : Rˣ →* GL (Fin 5) R × GL (Fin 5) R :=
  (GeneralLinearGroup.scalar (Fin 5)).prod
    ((GeneralLinearGroup.scalar (Fin 5)).comp ((powMonoidHom 2).comp (MonoidHom.id Rˣ)⁻¹))

@[simp]
theorem scalar_apply (t : Rˣ) :
    scalar R t =
      (GeneralLinearGroup.scalar (Fin 5) t, GeneralLinearGroup.scalar (Fin 5) (t⁻¹ ^ 2)) :=
  (rfl)

/-- The central torus is a copy of `Rˣ` in `𝒢₅(R)`. -/
theorem scalar_injective : Function.Injective (scalar R) := fun s t h ↦ by
  have h := congrArg (fun g : GL (Fin 5) R × GL (Fin 5) R ↦ (g.1 : Matrix (Fin 5) (Fin 5) R) 0 0) h
  simpa [Units.ext_iff] using h

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

variable (R) in
/-- The **genus-one models of degree five**, the `5 × 5` alternating matrices of linear forms in
five variables, as a subrepresentation of `AlternatingMatrix.rep`. -/
noncomputable def models : Subrepresentation (rep R) where
  toSubmodule :=
    { carrier := {Φ | Φᵀ = -Φ ∧ (∀ i, Φ i i = 0) ∧ ∀ i j, (Φ i j).IsHomogeneous 1}
      add_mem' {Φ Φ'} hΦ hΦ' :=
        ⟨by rw [transpose_add, hΦ.1, hΦ'.1, neg_add], fun i ↦ by simp [hΦ.2.1, hΦ'.2.1],
          fun i j ↦ (hΦ.2.2 i j).add (hΦ'.2.2 i j)⟩
      zero_mem' := ⟨by simp, fun _ ↦ rfl, fun _ _ ↦ isHomogeneous_zero _ _ _⟩
      smul_mem' c Φ hΦ :=
        ⟨by rw [transpose_smul, hΦ.1, smul_neg], fun i ↦ by simp [hΦ.2.1],
          fun i j ↦ by
            simpa [smul_eq_C_mul] using (isHomogeneous_C (Fin 5) c).mul (hΦ.2.2 i j)⟩ }
  apply_mem_toSubmodule g Φ hΦ := by
    obtain ⟨hΦt, hΦd, hΦh⟩ := hΦ
    set Ψ := Φ.map (polynomialAction (g.2 : Matrix (Fin 5) (Fin 5) R))
    have hΨt : Ψᵀ = -Ψ := transpose_map_of_transpose_eq_neg _ hΦt
    have hΨd (i : Fin 5) : Ψ i i = 0 := by simp [Ψ, hΦd]
    refine ⟨transpose_mul_mul_transpose_eq_neg _ hΨt, mul_mul_transpose_apply_self _ hΨt hΨd,
      fun i j ↦ ?_⟩
    rw [rep_apply, Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa using ((isHomogeneous_C (Fin 5) _).mul (((hΦh k l).polynomialAction _))).mul
      (isHomogeneous_C (Fin 5) _)

@[simp]
theorem mem_models_iff {Φ : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)} :
    Φ ∈ models R ↔ Φᵀ = -Φ ∧ (∀ i, Φ i i = 0) ∧ ∀ i j, (Φ i j).IsHomogeneous 1 :=
  Iff.rfl

variable (R) in
/-- The **determinant character** `[A, B] ↦ (det A)² det B` of `𝒢₅(R)`. -/
noncomputable def det : GL (Fin 5) R × GL (Fin 5) R →* Rˣ :=
  GeneralLinearGroup.det.comp (MonoidHom.fst _ _) ^ 2 *
    GeneralLinearGroup.det.comp (MonoidHom.snd _ _)

@[simp]
theorem det_apply (g : GL (Fin 5) R × GL (Fin 5) R) :
    det R g = GeneralLinearGroup.det g.1 ^ 2 * GeneralLinearGroup.det g.2 :=
  (rfl)

/-- The central torus has determinant one: `det(t I₅)² det(t⁻² I₅) = t¹⁰ t⁻¹⁰ = 1`. -/
theorem det_scalar (t : Rˣ) : det R (scalar R t) = 1 := by
  simp [← pow_mul]

/-- The central torus `[t I₅, t⁻² I₅]` fixes every alternating matrix of linear forms. -/
theorem rep_scalar_apply (t : Rˣ) {Φ : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)}
    (hΦ : Φ ∈ models R) : rep R (scalar R t) Φ = Φ := by
  obtain ⟨-, -, hΦh⟩ := mem_models_iff.mp hΦ
  have ht : C (t : R) * C ((t⁻¹ ^ 2 : Rˣ) : R) * C (t : R) = (1 : MvPolynomial (Fin 5) R) := by
    rw [← C_mul, ← C_mul, ← Units.val_mul, ← Units.val_mul, ← C_1, ← Units.val_one]
    congr 2
    group
  refine Matrix.ext fun i j ↦ ?_
  simp only [rep_apply, scalar_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero C), Matrix.diagonal_transpose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.map_apply]
  rw [← Matrix.scalar_apply, (hΦh i j).polynomialAction_scalar, pow_one, smul_eq_C_mul]
  calc _ = C (t : R) * C ((t⁻¹ ^ 2 : Rˣ) : R) * C (t : R) * Φ i j := by ring
    _ = Φ i j := by rw [ht, one_mul]

/-- The central torus is central in `𝒢₅(R)`. -/
theorem scalar_mem_center (t : Rˣ) :
    scalar R t ∈ Subgroup.center (GL (Fin 5) R × GL (Fin 5) R) :=
  Subgroup.mem_center_iff.mpr fun g ↦
    Prod.ext (GeneralLinearGroup.scalar_commute t g.1).symm
      (GeneralLinearGroup.scalar_commute _ g.2).symm

section BaseChange

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- Base change along a ring homomorphism commutes with the action of `𝒢₅`. -/
theorem map_rep (g : GL (Fin 5) R × GL (Fin 5) R)
    (Φ : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)) :
    (rep R g Φ).map (MvPolynomial.map φ) =
      rep S (GeneralLinearGroup.map φ g.1, GeneralLinearGroup.map φ g.2)
        (Φ.map (MvPolynomial.map φ)) := by
  simp [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, Function.comp_def,
    map_polynomialAction]

/-- Base change along a ring homomorphism sends alternating matrices of linear forms to
alternating matrices of linear forms. -/
theorem map_mem_models {Φ : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) R)}
    (hΦ : Φ ∈ models R) : Φ.map (MvPolynomial.map φ) ∈ models S := by
  obtain ⟨hΦt, hΦd, hΦh⟩ := mem_models_iff.mp hΦ
  exact mem_models_iff.mpr ⟨transpose_map_of_transpose_eq_neg _ hΦt, fun i ↦ by simp [hΦd],
    fun i j ↦ (hΦh i j).map φ⟩

/-- Base change along a ring homomorphism commutes with the determinant character. -/
theorem det_map (g : GL (Fin 5) R × GL (Fin 5) R) :
    det S (GeneralLinearGroup.map φ g.1, GeneralLinearGroup.map φ g.2) =
      Units.map (φ : R →* S) (det R g) := by
  ext
  simp [RingHom.map_det]

end BaseChange

end CommRing

end TauCeti.GenusOneModel.AlternatingMatrix
