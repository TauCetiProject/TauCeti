/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.DetPowKer
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.SatoTate.Ambient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple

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
determinant `ψ(ϖ_v)`. For every `M` in `GL_d(ℂ)` with these properties,
`TauCeti.SatoTate.frobeniusClass` is the unique conjugacy class of the Sato–Tate group whose
elements are conjugate to `M`.

## Main definitions

* `TauCeti.SatoTate.ofHeckeCharacter`: the closed subgroup `{g | det g ^ orderOf ψ = 1}` of `U(d)`.
* `TauCeti.SatoTate.frobeniusClass`: the conjugacy class in this group of a semisimple matrix with
  eigenvalues of modulus one and determinant a value of `ψ`.

## Main results

* `TauCeti.SatoTate.toSubgroup_ofHeckeCharacter_of_not_isFiniteOrder`: the group is `U(d)` if `ψ`
  has infinite order.
* `TauCeti.SatoTate.ofHeckeCharacter_two_one`: for `d = 2` and trivial `ψ` it is `USp(2) = SU(2)`.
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

variable {F : Type} [Field F] [NumberField F] {d : ℕ} {ψ : HeckeCharacter F}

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

/-- The Sato–Tate group of a Hecke character of infinite order is the whole unitary group. -/
theorem toSubgroup_ofHeckeCharacter_of_not_isFiniteOrder (hψ : ¬ψ.IsFiniteOrder) :
    (ofHeckeCharacter d ψ).toSubgroup = ⊤ := by
  rw [ofHeckeCharacter_def, orderOf_eq_zero hψ, UnitaryGroup.toSubgroup_detPowKer_zero]

/-- The Sato–Tate group of the trivial character in degree two is `USp(2) = SU(2)`. -/
@[simp]
theorem ofHeckeCharacter_two_one : ofHeckeCharacter 2 (1 : HeckeCharacter F) = uSpClosed 2 := by
  refine ClosedSubgroup.toSubgroup_injective <| SetLike.ext fun g ↦ ?_
  rw [toSubgroup_uSpClosed, mem_USp_two_iff, ← pow_one (g : Matrix (Fin 2) (Fin 2) ℂ).det,
    ← orderOf_one (G := HeckeCharacter F)]
  exact mem_ofHeckeCharacter_iff

/-! ### The conjugacy class of a normalized Frobenius matrix -/

variable {M N : GL (Fin d) ℂ} {x y : IdeleClassGroup (𝓞 F) F}

/-- A matrix whose determinant is a value of `ψ` satisfies the determinant condition of the
Sato–Tate group of `ψ`. -/
theorem det_pow_orderOf_eq_one (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det = (ψ x : ℂ)) :
    (M : Matrix (Fin d) (Fin d) ℂ).det ^ orderOf ψ = 1 := by
  have h := DFunLike.congr_fun (pow_orderOf_eq_one ψ) x
  rw [pow_apply, one_apply] at h
  rw [hdet, ← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- Let `M` be a semisimple element of `GL_d(ℂ)` whose eigenvalues have modulus one and whose
determinant is a value of the Hecke character `ψ`. Its **Frobenius class** is the conjugacy class of
the Sato–Tate group of `ψ` consisting of the elements conjugate to `M` in `GL_d(ℂ)`. -/
noncomputable def frobeniusClass
    (hss : Module.End.IsSemisimple (M : Matrix (Fin d) (Fin d) ℂ).toLin')
    (hroots : ∀ μ ∈ (M : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det = (ψ x : ℂ)) :
    ConjClasses (ofHeckeCharacter d ψ).toSubgroup :=
  (UnitaryGroup.existsUnique_conjClasses_detPowKer hss hroots (det_pow_orderOf_eq_one hdet)).choose

section frobeniusClass

variable (hss : Module.End.IsSemisimple (M : Matrix (Fin d) (Fin d) ℂ).toLin')
  (hroots : ∀ μ ∈ (M : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
  (hdet : (M : Matrix (Fin d) (Fin d) ℂ).det = (ψ x : ℂ))

/-- An element of the Sato–Tate group lies in the Frobenius class of `M` exactly when it is
conjugate to `M` in `GL_d(ℂ)`. -/
theorem mk_eq_frobeniusClass_iff {g : (ofHeckeCharacter d ψ).toSubgroup} :
    ConjClasses.mk g = frobeniusClass hss hroots hdet ↔
      IsConj (Unitary.toUnits (g : U d)) M :=
  (UnitaryGroup.existsUnique_conjClasses_detPowKer hss hroots
    (det_pow_orderOf_eq_one hdet)).choose_spec.1 g

/-- An element of the Sato–Tate group lies in the Frobenius class of `M` exactly when it has the
characteristic polynomial of `M`. -/
theorem mk_eq_frobeniusClass_iff_charpoly_eq {g : (ofHeckeCharacter d ψ).toSubgroup} :
    ConjClasses.mk g = frobeniusClass hss hroots hdet ↔
      ((g : U d) : Matrix (Fin d) (Fin d) ℂ).charpoly =
        (M : Matrix (Fin d) (Fin d) ℂ).charpoly := by
  rw [mk_eq_frobeniusClass_iff, ← IsConj.units_val_iff, Unitary.val_toUnits_apply,
    isConj_iff_charpoly_eq_of_isSemisimple _ (UnitaryGroup.isSemisimple_toLin' _) hss]

/-- Two Frobenius classes for the same Hecke character agree exactly when the matrices have the same
characteristic polynomial. -/
theorem frobeniusClass_eq_frobeniusClass_iff
    (hss' : Module.End.IsSemisimple (N : Matrix (Fin d) (Fin d) ℂ).toLin')
    (hroots' : ∀ μ ∈ (N : Matrix (Fin d) (Fin d) ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet' : (N : Matrix (Fin d) (Fin d) ℂ).det = (ψ y : ℂ)) :
    frobeniusClass hss hroots hdet = frobeniusClass hss' hroots' hdet' ↔
      (M : Matrix (Fin d) (Fin d) ℂ).charpoly = (N : Matrix (Fin d) (Fin d) ℂ).charpoly := by
  obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (frobeniusClass hss hroots hdet)
  rw [← (mk_eq_frobeniusClass_iff_charpoly_eq hss hroots hdet).mp hg, ← hg,
    mk_eq_frobeniusClass_iff_charpoly_eq]

end frobeniusClass

end TauCeti.SatoTate
