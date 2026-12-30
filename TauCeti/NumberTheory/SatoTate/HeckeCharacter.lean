/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.DetPowKer
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.SatoTate.Ambient

/-!
# The Sato–Tate group of a determinant character

Let `π` be a cuspidal automorphic representation of `GL₂` over a CM field `F` that is regular
algebraic and not CM, with central character `|·|^{-w} ψ` for a unitary Hecke character `ψ`. Its
Sato–Tate group is the group of all `g ∈ U(2)` with `det g ^ a = 1` if `ψ` has finite order `a`, and
all of `U(2)` if `ψ` has infinite order. It depends only on `ψ`, and this file constructs it, in any
degree `d`, as the closed subgroup `TauCeti.SatoTate.ofHeckeCharacter d ψ` of `U(d)`. With Mathlib's
convention that an element of infinite order has order `0`, both cases are `det g ^ orderOf ψ = 1`.

The classes to be equidistributed in this group come from the finite places `v` where `π` is
unramified and essentially tempered. There the normalized Frobenius matrix
`M = q_v ^ (-w / 2) • rec(π_v)(Frob_v)` is semisimple, has eigenvalues of modulus one, and has
determinant `ψ(ϖ_v)`, so that `det M ^ orderOf ψ = 1`. For every semisimple `M` in `GL_d(ℂ)` with
eigenvalues of modulus one and `det M ^ orderOf ψ = 1`, `TauCeti.SatoTate.frobeniusClass` is the
unique conjugacy class of the Sato–Tate group whose elements are conjugate to `M`.

## Main definitions

* `TauCeti.SatoTate.ofHeckeCharacter`: the closed subgroup `{g | det g ^ orderOf ψ = 1}` of `U(d)`.
* `TauCeti.SatoTate.frobeniusClass`: the conjugacy class in this group of a semisimple matrix with
  eigenvalues of modulus one and `det M ^ orderOf ψ = 1`.

## Main results

* `TauCeti.SatoTate.toSubgroup_ofHeckeCharacter_of_not_isFiniteOrder`: the group is `U(d)` if `ψ`
  has infinite order.
* `TauCeti.SatoTate.ofHeckeCharacter_two_one`: for `d = 2` and trivial `ψ` it is `USp(2) = SU(2)`.
* `TauCeti.SatoTate.isConj_toUnits_coe_iff`: conjugacy in the group is conjugacy in `GL_d(ℂ)`.
* `TauCeti.SatoTate.det_pow_orderOf_eq_one`: a matrix whose determinant is a value of `ψ` satisfies
  the determinant condition of the group.
* `TauCeti.SatoTate.mk_eq_frobeniusClass_iff`: the elements of the Frobenius class are the elements
  of the group that are conjugate to the given matrix in `GL_d(ℂ)`.
* `TauCeti.SatoTate.frobeniusClass_eq_frobeniusClass_iff`: two Frobenius classes agree exactly when
  the matrices have the same characteristic polynomial.

## References

* G. Boxer, F. Calegari, T. Gee, J. Newton, J. A. Thorne, *The Ramanujan and Sato–Tate conjectures
  for Bianchi modular forms*, §7.2 (the definition of `ST(π)` and Lemma 7.2.2).
-/

public section

open Matrix NumberField

namespace TauCeti.SatoTate

open GlobalNumberFields

variable {F : Type*} [Field F] [NumberField F] {d : ℕ} {ψ : HeckeCharacter F}

variable (d ψ) in
/-- The Sato–Tate group attached to a Hecke character `ψ`: the closed subgroup of `U(d)` of the
matrices `g` with `det g ^ a = 1` if `ψ` has finite order `a`, and all of `U(d)` if `ψ` has infinite
order. For `d = 2` it is the Sato–Tate group of a regular algebraic cuspidal automorphic
representation of `GL₂` that is not CM and has central character `|·|^{-w} ψ`. -/
noncomputable def ofHeckeCharacter : ClosedSubgroup (U d) :=
  UnitaryGroup.detPowKer (Fin d) (orderOf ψ)

theorem ofHeckeCharacter_def :
    ofHeckeCharacter d ψ = UnitaryGroup.detPowKer (Fin d) (orderOf ψ) :=
  (rfl)

@[simp]
theorem mem_ofHeckeCharacter_iff {g : U d} :
    g ∈ ofHeckeCharacter d ψ ↔ (g : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1 :=
  UnitaryGroup.mem_detPowKer_iff

/-- Membership in the underlying subgroup of the Sato–Tate group, the form carried by the elements
of the type `(ofHeckeCharacter d ψ).toSubgroup`. -/
@[simp]
theorem mem_toSubgroup_ofHeckeCharacter_iff {g : U d} :
    g ∈ (ofHeckeCharacter d ψ).toSubgroup ↔
      (g : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1 := by
  rw [ofHeckeCharacter_def, UnitaryGroup.mem_toSubgroup_detPowKer_iff]

/-- The Sato–Tate group of a Hecke character of infinite order is the whole unitary group. -/
theorem toSubgroup_ofHeckeCharacter_of_not_isFiniteOrder (hψ : ¬ψ.IsFiniteOrder) :
    (ofHeckeCharacter d ψ).toSubgroup = ⊤ := by
  rw [ofHeckeCharacter_def, orderOf_eq_zero hψ, UnitaryGroup.toSubgroup_detPowKer_zero]

/-- The Sato–Tate group of the trivial character in degree two is `USp(2) = SU(2)`. -/
@[simp]
theorem ofHeckeCharacter_two_one : ofHeckeCharacter 2 (1 : HeckeCharacter F) = uSpClosed 2 := by
  refine ClosedSubgroup.toSubgroup_injective <| SetLike.ext fun g ↦ ?_
  rw [ofHeckeCharacter_def, orderOf_one, UnitaryGroup.toSubgroup_detPowKer_one,
    toSubgroup_uSpClosed, mem_USp_two_iff, UnitaryGroup.mem_ker_detCircle_iff]

/-- The Sato–Tate group of a Hecke character contains `SU(d)`. -/
theorem ker_detCircle_le_toSubgroup_ofHeckeCharacter :
    (UnitaryGroup.detCircle : U d →* Circle).ker ≤ (ofHeckeCharacter d ψ).toSubgroup := by
  rw [ofHeckeCharacter_def]
  exact UnitaryGroup.ker_detCircle_le_toSubgroup_detPowKer _

instance normal_toSubgroup_ofHeckeCharacter : (ofHeckeCharacter d ψ).toSubgroup.Normal := by
  rw [ofHeckeCharacter_def]
  infer_instance

/-- Two elements of the Sato–Tate group of a Hecke character are conjugate in that group exactly
when they are conjugate in `GL_d(ℂ)`. -/
theorem isConj_toUnits_coe_iff {g h : (ofHeckeCharacter d ψ).toSubgroup} :
    IsConj (Unitary.toUnits (g : U d)) (Unitary.toUnits (h : U d)) ↔ IsConj g h :=
  UnitaryGroup.isConj_toUnits_iff.trans <|
    UnitaryGroup.isConj_coe_iff_of_ker_detCircle_le ker_detCircle_le_toSubgroup_ofHeckeCharacter

/-! ### The conjugacy class of a normalized Frobenius matrix -/

variable {M N : GL (Fin d) ℂ}

/-- A matrix whose determinant is a value of `ψ` satisfies the determinant condition of the
Sato–Tate group of `ψ`. -/
theorem det_pow_orderOf_eq_one {x : IdeleClassGroup (𝓞 F) F}
    (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det = (ψ x : ℂ)) :
    (M : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1 := by
  have h := DFunLike.congr_fun (pow_orderOf_eq_one ψ) x
  rw [pow_apply, one_apply] at h
  rw [hdet, ← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- Let `M` be a semisimple element of `GL_d(ℂ)` whose eigenvalues have modulus one and whose
determinant satisfies `det M ^ orderOf ψ = 1`, for instance because it is a value of the Hecke
character `ψ` (`TauCeti.SatoTate.det_pow_orderOf_eq_one`). Its **Frobenius class** is the conjugacy
class of the Sato–Tate group of `ψ` consisting of the elements conjugate to `M` in `GL_d(ℂ)`. -/
noncomputable def frobeniusClass
    (hss : Module.End.IsSemisimple (M : Matrix (Fin d) (Fin d) ℂ).toLin')
    (hroots : ∀ μ ∈ (M : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1) :
    ConjClasses (ofHeckeCharacter d ψ).toSubgroup :=
  UnitaryGroup.detPowKerConjClass hss hroots hdet

section frobeniusClass

variable (hss : Module.End.IsSemisimple (M : Matrix (Fin d) (Fin d) ℂ).toLin')
  (hroots : ∀ μ ∈ (M : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
  (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1)

/-- An element of the Sato–Tate group lies in the Frobenius class of `M` exactly when it is
conjugate to `M` in `GL_d(ℂ)`. -/
theorem mk_eq_frobeniusClass_iff {g : (ofHeckeCharacter d ψ).toSubgroup} :
    ConjClasses.mk g = frobeniusClass hss hroots hdet ↔
      IsConj (Unitary.toUnits (g : U d)) M :=
  UnitaryGroup.mk_eq_detPowKerConjClass_iff hss hroots hdet

/-- An element of the Sato–Tate group lies in the Frobenius class of `M` exactly when it has the
characteristic polynomial of `M`. -/
theorem mk_eq_frobeniusClass_iff_charpoly_eq {g : (ofHeckeCharacter d ψ).toSubgroup} :
    ConjClasses.mk g = frobeniusClass hss hroots hdet ↔
      ((g : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
        (M : Matrix (Fin d) (Fin d) ℂ).charpoly :=
  UnitaryGroup.mk_eq_detPowKerConjClass_iff_charpoly_eq hss hroots hdet

/-- Two Frobenius classes for the same Hecke character agree exactly when the matrices have the same
characteristic polynomial. -/
theorem frobeniusClass_eq_frobeniusClass_iff
    (hss' : Module.End.IsSemisimple (N : Matrix (Fin d) (Fin d) ℂ).toLin')
    (hroots' : ∀ μ ∈ (N : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet' : (N : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1) :
    frobeniusClass hss hroots hdet = frobeniusClass hss' hroots' hdet' ↔
      (M : Matrix (Fin d) (Fin d) ℂ).charpoly = (N : Matrix (Fin d) (Fin d) ℂ).charpoly :=
  UnitaryGroup.detPowKerConjClass_eq_detPowKerConjClass_iff hss hroots hdet hss' hroots' hdet'

end frobeniusClass

end TauCeti.SatoTate
