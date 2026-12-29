/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Relabeling
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.CategoryTheory.Monoidal.FSymbols.InversePentagon

/-!
# The contragredient of a system of F-symbols

The contragredient of F-symbols `P` with fusion rules `N` has the same fusion rules, the matrices
`((F^{abc}_d)⁻¹)ᵀ` and the inverse matrices `(F^{abc}_d)ᵀ`. If a table of associativity matrices is
recorded in bases of the splitting spaces `Hom(c, a ⊗ b)` instead of the dual bases of the fusion
spaces `Hom(a ⊗ b, c)`, then it is the contragredient of the table in fusion bases.

The pentagon of the contragredient is the entrywise pentagon for the inverse matrices. So at each
choice of outer indices the contragredient satisfies the pentagon exactly when `P` does. The
construction is an involution. It commutes with base change and relabeling, and it intertwines the
action of a gauge with the action of the inverse transpose gauge.

## Main definitions

* `TauCeti.PreFSymbols.contragredient` and `TauCeti.FSymbols.contragredient`: the contragredient.
* `TauCeti.FusionRules.gaugeGroup.inverseTranspose`: the automorphism `g ↦ (g⁻¹)ᵀ` of the group of
  normalized gauges.

## Main results

* `TauCeti.PreFSymbols.pentagonAt_contragredient_iff`: the pentagon of the contragredient at fixed
  outer indices is equivalent to the pentagon of the original matrices.
* `TauCeti.FSymbols.contragredient_contragredient`: the contragredient is an involution.
* `TauCeti.FSymbols.contragredient_map` and `TauCeti.FSymbols.contragredient_reindex`: it commutes
  with base change and with relabeling.
* `TauCeti.FSymbols.contragredient_smul`: the contragredient of `g • P` is the contragredient of
  `P`, changed by the inverse transpose of `g`.
* `TauCeti.FSymbols.contragredient_ofMulOfCocycle`: for the F-symbols of a normalized
  3-cocycle on a monoid, the contragredient belongs to the inverse cocycle.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, for F-symbols and their gauges.
-/

public section

open Matrix

namespace TauCeti

universe u u' v v'

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ι' : Type u'} [Fintype ι'] [DecidableEq ι']
  {R : Type v} [CommSemiring R] {S : Type v'} [CommSemiring S]
  {N : FusionRules ι} {N' : FusionRules ι'}

namespace PreFSymbols

/-- The **contragredient** of pre-F-symbols: the F-matrices are the transposes of the inverse
F-matrices, and the inverse F-matrices are the transposes of the F-matrices. -/
def contragredient (P : PreFSymbols R N) : PreFSymbols R N where
  F a b c d := (P.Finv a b c d)ᵀ
  Finv a b c d := (P.F a b c d)ᵀ
  F_mul_Finv a b c d := by rw [← transpose_mul, P.F_mul_Finv, transpose_one]
  Finv_mul_F a b c d := by rw [← transpose_mul, P.Finv_mul_F, transpose_one]
  triangle a c d j l := by simp [P.Finv_triangle, eq_comm]

@[simp]
theorem contragredient_F (P : PreFSymbols R N) (a b c d : ι) :
    P.contragredient.F a b c d = (P.Finv a b c d)ᵀ := (rfl)

@[simp]
theorem contragredient_Finv (P : PreFSymbols R N) (a b c d : ι) :
    P.contragredient.Finv a b c d = (P.F a b c d)ᵀ := (rfl)

/-- The contragredient is an involution. -/
@[simp]
theorem contragredient_contragredient (P : PreFSymbols R N) :
    P.contragredient.contragredient = P := by
  ext
  simp

/-- The contragredient satisfies the pentagon at given outer indices exactly when the original
pre-F-symbols do. -/
@[simp]
theorem pentagonAt_contragredient_iff (P : PreFSymbols R N) (A B C D E : ι) :
    P.contragredient.PentagonAt A B C D E ↔ P.PentagonAt A B C D E := by
  rw [pentagonAt_iff_inv P, pentagonAt_iff]
  -- the products of entries agree up to the order of the factors
  have h (x y z : R) : x * y * z = z * y * x := by ring
  refine forall₄_congr fun p q r s ↦ forall₃_congr fun i₁ i₂ i₃ ↦ forall₃_congr fun k m n ↦
    Eq.congr (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _) <|
      Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ h _ _ _

/-- The contragredient commutes with base change. -/
@[simp]
theorem contragredient_map (f : R →+* S) (P : PreFSymbols R N) :
    (P.map f).contragredient = P.contragredient.map f := by
  ext
  simp

end PreFSymbols

namespace FusionRules.gaugeGroup

/-- **Inverse transpose of a normalized gauge**: the automorphism `g ↦ (g⁻¹)ᵀ` of the gauge group,
applied to the invertible matrix on each fusion space. -/
def inverseTranspose {ι : Type u} {N : FusionRules ι} : N.gaugeGroup R ≃* N.gaugeGroup R where
  toFun g := ⟨fun a b c ↦ GeneralLinearGroup.inverseTranspose (g.val a b c),
    (mem_gaugeGroup _).mpr fun a ↦ by simp⟩
  invFun g := ⟨fun a b c ↦ GeneralLinearGroup.inverseTranspose (g.val a b c),
    (mem_gaugeGroup _).mpr fun a ↦ by simp⟩
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ map_mul _ _ _

/-- The invertible matrices of the inverse transpose of a gauge. -/
@[simp]
theorem inverseTranspose_apply {ι : Type u} {N : FusionRules ι} (g : N.gaugeGroup R)
    (a b c : ι) :
    (inverseTranspose g).val a b c = GeneralLinearGroup.inverseTranspose (g.val a b c) := (rfl)

/-- Inverse transpose of gauges is an involution. -/
@[simp]
theorem inverseTranspose_inverseTranspose {ι : Type u} {N : FusionRules ι} (g : N.gaugeGroup R) :
    inverseTranspose (inverseTranspose g) = g :=
  inverseTranspose.left_inv g

/-- Inverse transpose of gauges commutes with transport along an isomorphism of fusion rules. -/
theorem inverseTranspose_reindex {ι : Type u} {ι' : Type u'} {N : FusionRules ι}
    {N' : FusionRules ι'} (σ : N.Equiv N') (g : N.gaugeGroup R) :
    inverseTranspose (reindex σ g) = reindex σ (inverseTranspose g) := by
  refine Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ ?_
  simp only [inverseTranspose_apply, reindex_apply, GeneralLinearGroup.inverseTranspose_reindexGL]

/-- The change of the left composite basis by the inverse transpose of `g` is the inverse
transpose of the change by `g`. -/
@[simp]
theorem left_inverseTranspose (g : N.gaugeGroup R) (a b c d : ι) :
    left (inverseTranspose g) a b c d = GeneralLinearGroup.inverseTranspose (left g a b c d) := by
  ext1
  simp [blockDiagonal'_transpose, kroneckerMap_transpose]

/-- The change of the right composite basis by the inverse transpose of `g` is the inverse
transpose of the change by `g`. -/
@[simp]
theorem right_inverseTranspose (g : N.gaugeGroup R) (a b c d : ι) :
    right (inverseTranspose g) a b c d =
      GeneralLinearGroup.inverseTranspose (right g a b c d) := by
  ext1
  simp [blockDiagonal'_transpose, kroneckerMap_transpose]

end FusionRules.gaugeGroup

open FusionRules

/-- The contragredient of the change of `P` by a gauge `g` is the change of the contragredient of
`P` by the inverse transpose of `g`. -/
@[simp]
theorem PreFSymbols.contragredient_smul (g : N.gaugeGroup R) (P : PreFSymbols R N) :
    (g • P).contragredient = gaugeGroup.inverseTranspose g • P.contragredient := by
  refine PreFSymbols.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦ ?_
  rw [contragredient_F, gaugeGroup.smul_preFSymbols_Finv, gaugeGroup.smul_preFSymbols_F,
    gaugeGroup.change_def, gaugeGroup.left_inverseTranspose, gaugeGroup.right_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.coe_inv_inverseTranspose,
    contragredient_F, transpose_mul, transpose_mul, Matrix.mul_assoc]

namespace FSymbols

/-- The **contragredient** of F-symbols: the F-matrices are `((F^{abc}_d)⁻¹)ᵀ`, for the same fusion
rules. -/
def contragredient (P : FSymbols R N) : FSymbols R N where
  toPreFSymbols := P.toPreFSymbols.contragredient
  pentagon A B C D E :=
    (P.toPreFSymbols.pentagonAt_contragredient_iff A B C D E).mpr (P.pentagon A B C D E)

@[simp]
theorem toPreFSymbols_contragredient (P : FSymbols R N) :
    P.contragredient.toPreFSymbols = P.toPreFSymbols.contragredient := (rfl)

/-- The contragredient is an involution. -/
@[simp]
theorem contragredient_contragredient (P : FSymbols R N) :
    P.contragredient.contragredient = P := by
  apply toPreFSymbols_injective
  simp

/-- The contragredient commutes with base change. -/
@[simp]
theorem contragredient_map (f : R →+* S) (P : FSymbols R N) :
    (P.map f).contragredient = P.contragredient.map f := by
  apply toPreFSymbols_injective
  simp

/-- The contragredient commutes with relabeling. -/
@[simp]
theorem contragredient_reindex (σ : N.Equiv N') (P : FSymbols R N) :
    (P.reindex σ).contragredient = P.contragredient.reindex σ := by
  ext
  simp

/-- The contragredient of the change of `P` by a gauge `g` is the change of the contragredient of
`P` by the inverse transpose of `g`. In particular the contragredients of gauge equivalent
F-symbols are gauge equivalent. -/
@[simp]
theorem contragredient_smul (g : N.gaugeGroup R) (P : FSymbols R N) :
    (g • P).contragredient = gaugeGroup.inverseTranspose g • P.contragredient := by
  apply toPreFSymbols_injective
  simp

section ofMul

variable {M : Type u} [Monoid M] [Fintype M] [DecidableEq M]

/-- The contragredient of the F-symbols of a normalized 3-cocycle on a monoid is given by the
inverse cocycle. -/
theorem contragredient_ofMulOfCocycle (w : M → M → M → Rˣ)
    (hw : ∀ g h l k, w (g * h) l k * w g h (l * k) = w h l k * w g (h * l) k * w g h l)
    (hw₁ : ∀ g h, w g 1 h = 1) :
    (ofMulOfCocycle w hw hw₁).contragredient = ofMulOfCocycle (fun g h l ↦ (w g h l)⁻¹)
      (fun g h l k ↦ by simpa only [mul_inv] using congrArg (·⁻¹) (hw g h l k))
      fun g h ↦ by simp [hw₁] := by
  ext
  simp

/-- The F-symbols with all entries `1` are their own contragredient. -/
@[simp]
theorem contragredient_ofMul : (ofMul R M).contragredient = ofMul R M := by
  ext
  simp

end ofMul

end FSymbols

end TauCeti
