/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
primary_roadmap_path: TauCetiRoadmap/ModularFormsPartII/README.md
accepted_roadmap_pr: 2434
accepted_pr_files_packet_sha256:
07af49ecab9ff5439b071c6110b8e71961f2cce15d0c77798e01f11d82065e32
Contribution aided by Muse Spark and Codex.
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Polynomial.BigOperators

/-!
# Algebraic coordinate packets for prescribed interior-pole data

This module develops finite algebraic packets for possible interior poles of rational functions
in the level-one modular invariant `j`.  It proves polynomial numerator reconstruction,
partial-fraction uniqueness, local cancellation and factorization statements, and meromorphicity
after substituting `j`.  It also records a finite product of interior coefficients with a selected
block of coefficients from a supplied Laurent series.

The data here do not by themselves construct a meromorphic level-one function from arbitrary
interior and cusp coordinates, nor identify this finite product with a function space.  Those
analytic reconstruction and cusp-transport statements belong to downstream modules.

The motivating boundary in `TauCetiRoadmap/ModularFormsPartII/README.md` is that §1.1 excludes
interior poles from weak forms, while §6.5 studies algebraic functions over the `j`-line.  This
file supplies algebraic decomposition infrastructure at that boundary; it does not prove either
roadmap target by itself.
-/

public section

open scoped Polynomial UpperHalfPlane

namespace TauCeti
namespace ModularForm

noncomputable section

open Finset Polynomial
open _root_.UpperHalfPlane (I ofComplex)

/-- A finite collection of distinct candidate `j`-values together with positive allowed pole
orders.  A particular numerator may cancel some or all of these candidate poles. -/
structure InteriorPoleData where
  /-- The allowed `j`-values. -/
  support : Finset ℂ
  /-- The allowed order at each value in `support`. -/
  multiplicity : ℂ → ℕ
  multiplicity_pos : ∀ a ∈ support, 0 < multiplicity a

namespace InteriorPoleData

variable (A : InteriorPoleData)

/-- The degree of the pole divisor encoded by `A`. -/
@[expose] def totalMultiplicity : ℕ := ∑ a ∈ A.support, A.multiplicity a

/-- The monic polynomial which clears precisely the allowed interior poles. -/
@[expose] def denominator : ℂ[X] :=
  ∏ a ∈ A.support, (X - C a) ^ A.multiplicity a

/-- After translating the allowed value `a` to zero, all other pole factors form a unit at
zero. -/
def localUnitPolynomial (a : ↑A.support) : ℂ[X] :=
  ∏ b ∈ A.support.erase a.val, (X + C (a.val - b)) ^ A.multiplicity b

theorem localUnitPolynomial_eval_zero_ne_zero (a : ↑A.support) :
    (A.localUnitPolynomial a).eval 0 ≠ 0 := by
  rw [localUnitPolynomial, eval_prod]
  simp only [eval_pow, eval_add, eval_X, eval_C, zero_add]
  exact Finset.prod_ne_zero_iff.mpr fun b hb ↦
    pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)

/-- Multiplication by a polynomial unit at zero cannot hide a nonzero polynomial of degree
below `m` inside the ideal `(X^m)`.  This is the local algebra kernel used for uniqueness. -/
theorem eq_zero_of_X_pow_dvd_mul_of_natDegree_lt {B U : ℂ[X]} {m : ℕ}
    (hU : U.eval 0 ≠ 0) (hBdeg : B.natDegree < m) (hdiv : X ^ m ∣ B * U) :
    B = 0 := by
  have hnotdvd : ¬ (X : ℂ[X]) ∣ U := by
    intro hdivU
    apply hU
    simpa only [coeff_zero_eq_eval_zero] using Polynomial.X_dvd_iff.mp hdivU
  have hpowDiv : (X : ℂ[X]) ^ m ∣ B :=
    Polynomial.prime_X.pow_dvd_of_dvd_mul_right m hnotdvd hdiv
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hpowDiv
    (by simpa only [Polynomial.natDegree_X_pow] using hBdeg)

/-- An index for one coefficient in the intrinsic principal part at an allowed value.  The
index `h : Fin (multiplicity a)` represents the coefficient of `(X - a)⁻⁽ʰ⁺¹⁾`. -/
abbrev PrincipalIndex := (a : ↑A.support) × Fin (A.multiplicity a)

/-- There are exactly `totalMultiplicity` intrinsic principal coefficients. -/
theorem card_principalIndex : Fintype.card A.PrincipalIndex = A.totalMultiplicity := by
  rw [show Fintype.card A.PrincipalIndex =
      ∑ a : ↑A.support, A.multiplicity a by simp [PrincipalIndex]]
  simpa [totalMultiplicity] using
    (Finset.sum_attach A.support A.multiplicity)

theorem multiplicity_ne_zero (a : ↑A.support) : A.multiplicity a ≠ 0 :=
  Nat.ne_of_gt (A.multiplicity_pos a a.property)

@[simp]
theorem denominator_empty (h : A.support = ∅) : A.denominator = 1 := by
  simp [denominator, h]

theorem denominator_monic : A.denominator.Monic := by
  simpa only [denominator, id_eq] using
    Polynomial.monic_prod_X_sub_C_pow A.support id A.multiplicity

theorem denominator_ne_zero : A.denominator ≠ 0 := A.denominator_monic.ne_zero

/-- The clearing denominator has degree equal to the total allowed multiplicity. -/
@[simp]
theorem denominator_natDegree : A.denominator.natDegree = A.totalMultiplicity := by
  simpa only [denominator, totalMultiplicity, id_eq] using
    Polynomial.natDegree_prod_X_sub_C_pow A.support id A.multiplicity

@[simp]
theorem denominator_eval (z : ℂ) :
    A.denominator.eval z = ∏ a ∈ A.support, (z - a) ^ A.multiplicity a := by
  rw [denominator, eval_prod]
  simp

theorem denominator_eval_ne_zero {z : ℂ} (hz : z ∉ A.support) :
    A.denominator.eval z ≠ 0 := by
  rw [denominator_eval]
  exact prod_ne_zero_iff.mpr fun a ha ↦
    pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h.symm ▸ ha))

/-- The uncancelled multiplicity of an allowed denominator factor in `P / D`.  Restricting
`a` to the support prevents this API from reporting poles where the denominator has no factor.
The zero numerator is treated separately, so the zero function has no poles. -/
def remainingMultiplicity (P : ℂ[X]) (a : ↑A.support) : ℕ :=
  if P = 0 then 0 else A.multiplicity a.val - P.rootMultiplicity a.val

@[simp]
theorem remainingMultiplicity_zero (a : ↑A.support) : A.remainingMultiplicity 0 a = 0 := by
  simp [remainingMultiplicity]

theorem remainingMultiplicity_le (P : ℂ[X]) (a : ↑A.support) :
    A.remainingMultiplicity P a ≤ A.multiplicity a.val := by
  simp only [remainingMultiplicity]
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

theorem remainingMultiplicity_eq_zero_iff {P : ℂ[X]} (hP : P ≠ 0)
    (a : ↑A.support) :
    A.remainingMultiplicity P a = 0 ↔
      A.multiplicity a.val ≤ P.rootMultiplicity a.val := by
  simp [remainingMultiplicity, hP, Nat.sub_eq_zero_iff_le]

/-- For a nonzero numerator, an allowed denominator factor remains an actual pole exactly when
the numerator does not cancel its full multiplicity. -/
theorem remainingMultiplicity_pos_iff {P : ℂ[X]} (hP : P ≠ 0)
    (a : ↑A.support) :
    0 < A.remainingMultiplicity P a ↔
      P.rootMultiplicity a.val < A.multiplicity a.val := by
  simp [remainingMultiplicity, hP]

/-- Complete cancellation and survival of a pole are complementary for a nonzero numerator. -/
theorem remainingMultiplicity_eq_zero_or_pos {P : ℂ[X]} (hP : P ≠ 0)
    (a : ↑A.support) :
    (A.multiplicity a.val ≤ P.rootMultiplicity a.val ∧ A.remainingMultiplicity P a = 0) ∨
      (P.rootMultiplicity a.val < A.multiplicity a.val ∧
        0 < A.remainingMultiplicity P a) := by
  rcases lt_or_ge (P.rootMultiplicity a.val) (A.multiplicity a.val) with hlt | hge
  · exact Or.inr ⟨hlt, (A.remainingMultiplicity_pos_iff hP a).mpr hlt⟩
  · exact Or.inl ⟨hge, (A.remainingMultiplicity_eq_zero_iff hP a).mpr hge⟩

/-- The polynomial cofactor obtained by removing `(X - a)^(h+1)` from the clearing
denominator.  It is defined without polynomial division, so its evaluation is computational. -/
@[expose] def principalNumerator (i : A.PrincipalIndex) : ℂ[X] :=
  (X - C i.fst.val) ^ (A.multiplicity i.fst.val - (i.snd.val + 1)) *
    ∏ b ∈ A.support.erase i.fst.val, (X - C b) ^ A.multiplicity b

/-- In the translated coordinate at `a`, the clearing denominator is `X^m` times a polynomial
unit at zero. -/
theorem taylor_denominator (a : ↑A.support) :
    Polynomial.taylor a.val A.denominator =
      X ^ A.multiplicity a.val * A.localUnitPolynomial a := by
  have hsplit : A.denominator =
      (∏ b ∈ A.support.erase a.val, (X - C b) ^ A.multiplicity b) *
        (X - C a.val) ^ A.multiplicity a.val := by
    simpa [denominator] using
      (Finset.prod_erase_mul (s := A.support)
        (f := fun b ↦ (X - C b) ^ A.multiplicity b) a.property).symm
  rw [hsplit, Polynomial.taylor_mul, Polynomial.taylor_pow,
    Polynomial.taylor_X_sub_C]
  simp [localUnitPolynomial, Polynomial.taylor_apply, Polynomial.prod_comp, mul_comm]
  congr 1
  ring_nf

/-- A principal cofactor based at `a` has translated X-adic order exactly
`m - (h + 1)`, with the same local unit factor. -/
theorem taylor_principalNumerator (a : ↑A.support)
    (h : Fin (A.multiplicity a.val)) :
    Polynomial.taylor a.val (A.principalNumerator ⟨a, h⟩) =
      X ^ (A.multiplicity a.val - (h.val + 1)) * A.localUnitPolynomial a := by
  simp [principalNumerator, localUnitPolynomial, Polynomial.taylor_apply, Polynomial.prod_comp]
  congr 1
  ring_nf

/-- A cofactor based at a different allowed value remains divisible by the full local power
`X^m` after translating `a` to zero. -/
theorem exists_taylor_principalNumerator_eq_X_pow_mul_of_ne
    (a : ↑A.support) (i : A.PrincipalIndex) (hia : i.fst.val ≠ a.val) :
    ∃ R : ℂ[X], Polynomial.taylor a.val (A.principalNumerator i) =
      X ^ A.multiplicity a.val * R := by
  have ha : a.val ∈ A.support.erase i.fst.val := Finset.mem_erase.mpr ⟨hia.symm, a.property⟩
  have hsplit :
      (∏ b ∈ A.support.erase i.fst.val, (X - C b) ^ A.multiplicity b) =
        (∏ b ∈ (A.support.erase i.fst.val).erase a.val,
          (X - C b) ^ A.multiplicity b) *
            (X - C a.val) ^ A.multiplicity a.val := by
    exact (Finset.prod_erase_mul (s := A.support.erase i.fst.val)
      (f := fun b ↦ (X - C b) ^ A.multiplicity b) ha).symm
  rw [principalNumerator, hsplit]
  refine ⟨Polynomial.taylor a.val
      ((X - C i.fst.val) ^ (A.multiplicity i.fst.val - (i.snd.val + 1)) *
        ∏ b ∈ (A.support.erase i.fst.val).erase a.val,
          (X - C b) ^ A.multiplicity b), ?_⟩
  simp [Polynomial.taylor_apply]
  ring

/-- The cofactor is an exact factor of the clearing denominator. -/
theorem denominator_eq_pow_mul_principalNumerator (i : A.PrincipalIndex) :
    A.denominator = (X - C i.fst.val) ^ (i.snd.val + 1) * A.principalNumerator i := by
  have hi : i.snd.val + 1 ≤ A.multiplicity i.fst.val := i.snd.isLt
  have hm : A.multiplicity i.fst.val =
      (i.snd.val + 1) + (A.multiplicity i.fst.val - (i.snd.val + 1)) := by omega
  have hpow : (X - C i.fst.val) ^ A.multiplicity i.fst.val =
      (X - C i.fst.val) ^ (i.snd.val + 1) *
        (X - C i.fst.val) ^ (A.multiplicity i.fst.val - (i.snd.val + 1)) := by
    calc
      (X - C i.fst.val) ^ A.multiplicity i.fst.val =
          (X - C i.fst.val) ^ ((i.snd.val + 1) +
            (A.multiplicity i.fst.val - (i.snd.val + 1))) := congrArg _ hm
      _ = _ := pow_add _ _ _
  calc
    A.denominator =
        (∏ b ∈ A.support.erase i.fst.val, (X - C b) ^ A.multiplicity b) *
          (X - C i.fst.val) ^ A.multiplicity i.fst.val := by
            simpa [denominator] using
              (Finset.prod_erase_mul (s := A.support)
                (f := fun b ↦ (X - C b) ^ A.multiplicity b) i.fst.property).symm
    _ = (X - C i.fst.val) ^ (i.snd.val + 1) * A.principalNumerator i := by
      rw [hpow]
      simp only [principalNumerator]
      ring

/-- Every principal cofactor has degree strictly below the clearing denominator, hence at most
the total allowed multiplicity. -/
theorem principalNumerator_natDegree_le (i : A.PrincipalIndex) :
    (A.principalNumerator i).natDegree ≤ A.totalMultiplicity := by
  have hbase : X - C i.fst.val ≠ (0 : ℂ[X]) := sub_ne_zero.mpr (X_ne_C _)
  have hfactor : (X - C i.fst.val) ^ (i.snd.val + 1) ≠ (0 : ℂ[X]) :=
    pow_ne_zero _ hbase
  have hprincipal : A.principalNumerator i ≠ 0 := by
    unfold principalNumerator
    exact mul_ne_zero (pow_ne_zero _ hbase)
      (Finset.prod_ne_zero_iff.mpr fun b _ ↦
        pow_ne_zero _ (sub_ne_zero.mpr (X_ne_C _)))
  have hdegree := congrArg Polynomial.natDegree
    (A.denominator_eq_pow_mul_principalNumerator i)
  rw [A.denominator_natDegree, natDegree_mul hfactor hprincipal] at hdegree
  omega

/-- Away from the allowed fibres, the cofactor quotient evaluates to the corresponding
intrinsic negative power. -/
theorem principalNumerator_eval_div_denominator {z : ℂ} (i : A.PrincipalIndex)
    (hz : z ∉ A.support) :
    (A.principalNumerator i).eval z / A.denominator.eval z =
      1 / (z - i.fst.val) ^ (i.snd.val + 1) := by
  have hfactor : (z - i.fst.val) ^ (i.snd.val + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz (h.symm ▸ i.fst.property))
  have hD := A.denominator_eval_ne_zero hz
  have hdecomp := congrArg (Polynomial.eval z) (A.denominator_eq_pow_mul_principalNumerator i)
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hdecomp
  have hcofactor : (A.principalNumerator i).eval z ≠ 0 := by
    intro hzero
    apply hD
    rw [hdecomp, hzero, mul_zero]
  rw [hdecomp]
  field_simp

end InteriorPoleData

/-- Algebraic reconstruction data: a polynomial part and all intrinsic interior principal
coefficients.  It is represented by a product so that its linear structure is inherited
definitionally.  The bound on the polynomial degree is imposed separately by the cusp order. -/
abbrev InteriorPolePacket (A : InteriorPoleData) := ℂ[X] × (A.PrincipalIndex → ℂ)

namespace InteriorPolePacket

variable {A : InteriorPoleData}

/-- The polynomial (cusp) part of a reconstruction packet. -/
@[simp, expose] def polynomialPart (u : InteriorPolePacket A) : ℂ[X] := u.fst

/-- The intrinsic interior principal coefficients of a reconstruction packet. -/
@[simp, expose] def principalCoeff (u : InteriorPolePacket A) : A.PrincipalIndex → ℂ := u.snd

/-- The intrinsic negative-power part at one allowed value, in the coordinate `x = X - a`. -/
def principalPartAt (u : InteriorPolePacket A) (a : ↑A.support) (x : ℂ) : ℂ :=
  ∑ h : Fin (A.multiplicity a), u.principalCoeff ⟨a, h⟩ / x ^ (h.val + 1)

/-- The reversed local numerator polynomial whose quotient by `X^m` is the intrinsic
principal part at `a`. -/
def localPrincipalPolynomial (u : InteriorPolePacket A) (a : ↑A.support) : ℂ[X] :=
  ofFn (A.multiplicity a) (fun i ↦ u.principalCoeff ⟨a, i.rev⟩)

/-- The intrinsic local numerator has the displayed reversed coefficient expansion. -/
theorem localPrincipalPolynomial_eq_sum (u : InteriorPolePacket A) (a : ↑A.support) :
    u.localPrincipalPolynomial a =
      ∑ h : Fin (A.multiplicity a),
        C (u.principalCoeff ⟨a, h⟩) * X ^ (A.multiplicity a - (h.val + 1)) := by
  classical
  rw [localPrincipalPolynomial, ofFn_eq_sum_monomial]
  simpa only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, C_mul_X_pow_eq_monomial] using
    (Equiv.sum_comp
      (Fin.revPerm : Fin (A.multiplicity a) ≃ Fin (A.multiplicity a))
      (fun i : Fin (A.multiplicity a) ↦ monomial (i : ℕ) (u.principalCoeff ⟨a, i.rev⟩))).symm

/-- The local principal polynomial has degree strictly below the allowed multiplicity. -/
theorem localPrincipalPolynomial_natDegree_lt (u : InteriorPolePacket A)
    (a : ↑A.support) :
    (u.localPrincipalPolynomial a).natDegree < A.multiplicity a := by
  exact ofFn_natDegree_lt (A.multiplicity_pos a a.property) _

/-- The reversed local numerator polynomial is zero exactly when every intrinsic principal
coefficient at that fibre is zero. -/
theorem localPrincipalPolynomial_eq_zero_iff (u : InteriorPolePacket A)
    (a : ↑A.support) :
    u.localPrincipalPolynomial a = 0 ↔
      ∀ h : Fin (A.multiplicity a), u.principalCoeff ⟨a, h⟩ = 0 := by
  change ofFn (A.multiplicity a) (fun i ↦ u.principalCoeff ⟨a, i.rev⟩) = 0 ↔ _
  constructor
  · intro hzero h
    have hfun : (fun i : Fin (A.multiplicity a) ↦ u.principalCoeff ⟨a, i.rev⟩) = 0 :=
      injective_ofFn _ (hzero.trans (ofFn_zero _).symm)
    simpa only [Fin.rev_rev, Pi.zero_apply] using congrFun hfun h.rev
  · intro hcoeff
    have hfun : (fun i : Fin (A.multiplicity a) ↦ u.principalCoeff ⟨a, i.rev⟩) = 0 :=
      funext fun i ↦ hcoeff i.rev
    rw [hfun, ofFn_zero]

/-- Away from the local origin, the intrinsic principal part is the local numerator
polynomial divided by the full allowed power `x^m`. -/
theorem principalPartAt_eq_localPrincipalPolynomial_div
    (u : InteriorPolePacket A) (a : ↑A.support) {x : ℂ} (hx : x ≠ 0) :
    u.principalPartAt a x =
      (u.localPrincipalPolynomial a).eval x / x ^ A.multiplicity a := by
  rw [principalPartAt, localPrincipalPolynomial_eq_sum, eval_finsetSum]
  rw [Finset.sum_div]
  apply Fintype.sum_congr
  intro h
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hm : A.multiplicity a - (h.val + 1) + (h.val + 1) = A.multiplicity a :=
    Nat.sub_add_cancel h.isLt
  field_simp
  calc
    u.principalCoeff ⟨a, h⟩ * x ^ A.multiplicity a =
        u.principalCoeff ⟨a, h⟩ *
          x ^ ((h.val + 1) + (A.multiplicity a - (h.val + 1))) := by
            congr 2
            omega
    _ = u.principalCoeff ⟨a, h⟩ *
        (x ^ (h.val + 1) * x ^ (A.multiplicity a - (h.val + 1))) := by rw [pow_add]
    _ = _ := by ring

/-- After choosing a candidate largest nonzero index `H`, this polynomial is the prospective
unit left after removing `X^(m-(H+1))` from the local principal numerator. -/
def localPrincipalUnitPolynomial (u : InteriorPolePacket A) (a : ↑A.support)
    (H : Fin (A.multiplicity a)) : ℂ[X] :=
  ∑ h : Fin (A.multiplicity a),
    if h ≤ H then C (u.principalCoeff ⟨a, h⟩) * X ^ (H.val - h.val) else 0

/-- The constant coefficient of the prospective local unit is precisely the selected leading
principal coefficient. -/
theorem localPrincipalUnitPolynomial_eval_zero
    (u : InteriorPolePacket A) (a : ↑A.support) (H : Fin (A.multiplicity a)) :
    (u.localPrincipalUnitPolynomial a H).eval 0 = u.principalCoeff ⟨a, H⟩ := by
  classical
  rw [localPrincipalUnitPolynomial, eval_finsetSum]
  rw [Fintype.sum_eq_single H]
  · simp
  · intro h hhH
    by_cases hle : h ≤ H
    · have hpow : 0 < H.val - h.val := by omega
      simp [hle, eval_mul, eval_C, eval_pow, eval_X,
        zero_pow (Nat.ne_of_gt hpow)]
    · simp [hle]

/-- If all coefficients above `H` vanish, the local principal numerator factors by its exact
candidate lowest power. -/
theorem localPrincipalPolynomial_eq_X_pow_mul_unit
    (u : InteriorPolePacket A) (a : ↑A.support) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0) :
    u.localPrincipalPolynomial a =
      X ^ (A.multiplicity a - (H.val + 1)) * u.localPrincipalUnitPolynomial a H := by
  classical
  rw [localPrincipalPolynomial_eq_sum, localPrincipalUnitPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hle : h ≤ H
  · rw [ite_eq_left hle]
    have hexp : A.multiplicity a - (h.val + 1) =
        (A.multiplicity a - (H.val + 1)) + (H.val - h.val) := by omega
    rw [hexp, pow_add]
    ring
  · have hlt : H < h := lt_of_not_ge hle
    rw [hmax h hlt]
    simp [hle]

/-- A genuinely largest nonzero principal coefficient gives an exact local factor with a
nonvanishing unit. -/
theorem exists_localPrincipalPolynomial_exact_factor
    (u : InteriorPolePacket A) (a : ↑A.support) (H : Fin (A.multiplicity a))
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0)
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0) :
    ∃ U : ℂ[X], u.localPrincipalPolynomial a =
        X ^ (A.multiplicity a - (H.val + 1)) * U ∧ U.eval 0 ≠ 0 := by
  refine ⟨u.localPrincipalUnitPolynomial a H,
    u.localPrincipalPolynomial_eq_X_pow_mul_unit a H hmax, ?_⟩
  rw [u.localPrincipalUnitPolynomial_eval_zero a H]
  exact hH

/-- Under a coefficient cutoff, the principal part has a candidate polynomial factor divided
by `x^(H+1)`.  The factor is nonvanishing at zero when the selected coefficient is nonzero. -/
theorem principalPartAt_eq_localUnit_div
    (u : InteriorPolePacket A) (a : ↑A.support) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    {x : ℂ} (hx : x ≠ 0) :
    u.principalPartAt a x =
      (u.localPrincipalUnitPolynomial a H).eval x / x ^ (H.val + 1) := by
  rw [u.principalPartAt_eq_localPrincipalPolynomial_div a hx,
    u.localPrincipalPolynomial_eq_X_pow_mul_unit a H hmax,
    eval_mul, eval_pow, eval_X]
  have hm : A.multiplicity a - (H.val + 1) + (H.val + 1) = A.multiplicity a :=
    Nat.sub_add_cancel H.isLt
  field_simp
  calc
    x ^ (A.multiplicity a - (H.val + 1)) *
        (u.localPrincipalUnitPolynomial a H).eval x * x ^ (H.val + 1) =
        (u.localPrincipalUnitPolynomial a H).eval x *
          (x ^ (A.multiplicity a - (H.val + 1)) * x ^ (H.val + 1)) := by ring
    _ = (u.localPrincipalUnitPolynomial a H).eval x *
        x ^ (A.multiplicity a - (H.val + 1) + (H.val + 1)) := by
          congr 1
          exact (pow_add x _ _).symm
    _ = _ := by
      congr 1
      exact congrArg (fun n ↦ x ^ n) hm

/-- The intrinsic principal part after the actual coordinate substitution `x = j(z) - a`. -/
@[expose] def principalPartAtJ (u : InteriorPolePacket A) (a : ↑A.support) (z : ℍ) : ℂ :=
  u.principalPartAt a (j z - a)

/-- The rational expression represented by the polynomial part and intrinsic principal parts.
It is totalized at the allowed pole locations in the usual field-valued way.  Some locations may
be removable because their coefficients vanish; analytic statements below are therefore made
away from the prescribed support or through meromorphic germs. -/
@[expose] def eval (u : InteriorPolePacket A) (z : ℂ) : ℂ :=
  u.polynomialPart.eval z +
    ∑ i : A.PrincipalIndex, u.principalCoeff i / (z - i.fst.val) ^ (i.snd.val + 1)

/-- The part regular in the intrinsic coordinate `x = X - a`: the polynomial part and all
principal terms based at other allowed values. -/
def localRegularPart (u : InteriorPolePacket A) (a : ↑A.support) (x : ℂ) : ℂ :=
  u.polynomialPart.eval (x + a.val) +
    ∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
      ∑ h : Fin (A.multiplicity b),
        u.principalCoeff ⟨b, h⟩ / (x + a.val - b.val) ^ (h.val + 1)

/-- Exact intrinsic-coordinate decomposition into the prescribed principal part and the
remaining regular rational expression. -/
theorem eval_add_eq_principalPart_add_localRegularPart
    (u : InteriorPolePacket A) (a : ↑A.support) (x : ℂ) :
    u.eval (x + a.val) = u.principalPartAt a x + u.localRegularPart a x := by
  rw [eval, Fintype.sum_sigma]
  have hsplit :
      (∑ b : ↑A.support, ∑ h : Fin (A.multiplicity b),
          u.principalCoeff ⟨b, h⟩ / (x + a.val - b.val) ^ (h.val + 1)) =
        (∑ h : Fin (A.multiplicity a),
          u.principalCoeff ⟨a, h⟩ / (x + a.val - a.val) ^ (h.val + 1)) +
        ∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
          ∑ h : Fin (A.multiplicity b),
            u.principalCoeff ⟨b, h⟩ / (x + a.val - b.val) ^ (h.val + 1) := by
    calc
      _ = (∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
          ∑ h : Fin (A.multiplicity b),
            u.principalCoeff ⟨b, h⟩ / (x + a.val - b.val) ^ (h.val + 1)) +
          ∑ h : Fin (A.multiplicity a),
            u.principalCoeff ⟨a, h⟩ / (x + a.val - a.val) ^ (h.val + 1) :=
        (Finset.sum_erase_add (Finset.univ : Finset ↑A.support)
          (fun b : ↑A.support ↦ ∑ h : Fin (A.multiplicity b),
            u.principalCoeff ⟨b, h⟩ / (x + a.val - b.val) ^ (h.val + 1))
          (Finset.mem_univ a)).symm
      _ = _ := add_comm _ _
  rw [hsplit]
  simp [principalPartAt, localRegularPart]
  ring

/-- Every denominator occurring in the local regular part is nonzero at `x = 0`. -/
theorem localRegularPart_denominator_ne_zero (a b : ↑A.support)
    (hb : b ∈ (Finset.univ : Finset ↑A.support).erase a)
    (h : Fin (A.multiplicity b)) :
    ((0 : ℂ) + a.val - b.val) ^ (h.val + 1) ≠ 0 := by
  apply pow_ne_zero
  exact sub_ne_zero.mpr fun hab ↦
    (Finset.mem_erase.mp hb).left (Subtype.ext (by simpa using hab.symm))

/-- The complementary local rational expression is analytic at every point of the selected
fibre.  Distinctness of the prescribed `j`-values is exactly what makes its denominators units. -/
theorem analyticAt_localRegularPart_comp_jSub (u : InteriorPolePacket A)
    (a : ↑A.support) (z : ℍ) (hz : j z = a.val) :
    AnalyticAt ℂ
      (fun w ↦ u.localRegularPart a (j (ofComplex w) - a.val)) (z : ℂ) := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos
  have hQ : AnalyticAt ℂ
      (fun w ↦ u.polynomialPart.eval
        ((j (ofComplex w) - a.val) + a.val)) (z : ℂ) := by
    convert UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) u.polynomialPart) z.im_pos using 1
    funext w
    simp [Polynomial.aeval_def]
  have hterm (b : ↑A.support) (hba : b ≠ a)
      (h : Fin (A.multiplicity b)) : AnalyticAt ℂ
        (fun w ↦ u.principalCoeff ⟨b, h⟩ /
          ((j (ofComplex w) - a.val) + a.val - b.val) ^ (h.val + 1)) (z : ℂ) := by
    apply analyticAt_const.div
      ((((hj.sub analyticAt_const).add analyticAt_const).sub analyticAt_const).pow
        (h.val + 1))
    change ((j (ofComplex (z : ℂ)) - a.val) + a.val - b.val) ^ (h.val + 1) ≠ 0
    rw [show (j (ofComplex (z : ℂ)) - a.val) + a.val - b.val = a.val - b.val by
      rw [_root_.UpperHalfPlane.ofComplex_apply, hz]
      ring]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun hab ↦ hba (Subtype.ext hab.symm))
  have hsum : AnalyticAt ℂ
      (fun w ↦ ∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
        ∑ h : Fin (A.multiplicity b), u.principalCoeff ⟨b, h⟩ /
          ((j (ofComplex w) - a.val) + a.val - b.val) ^ (h.val + 1)) (z : ℂ) := by
    refine Finset.analyticAt_fun_sum _ fun b hb ↦ ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun h _ ↦ ?_
    exact hterm b (Finset.ne_of_mem_erase hb) h
  change AnalyticAt ℂ (fun w ↦
    u.polynomialPart.eval ((j (ofComplex w) - a.val) + a.val) +
      ∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
        ∑ h : Fin (A.multiplicity b), u.principalCoeff ⟨b, h⟩ /
          ((j (ofComplex w) - a.val) + a.val - b.val) ^ (h.val + 1)) (z : ℂ)
  exact hQ.add hsum

/-- The candidate analytic factor for the full local packet, rather than only its principal
part.  Its value at the fibre is recorded below, so nonvanishing requires the selected
coefficient to be nonzero. -/
def localFullUnit (u : InteriorPolePacket A) (a : ↑A.support)
    (H : Fin (A.multiplicity a)) (x : ℂ) : ℂ :=
  (u.localPrincipalUnitPolynomial a H).eval x +
    x ^ (H.val + 1) * u.localRegularPart a x

/-- The regular tail cannot change the value of the full local unit at the fibre. -/
theorem localFullUnit_zero (u : InteriorPolePacket A) (a : ↑A.support)
    (H : Fin (A.multiplicity a)) :
    u.localFullUnit a H 0 = u.principalCoeff ⟨a, H⟩ := by
  simp [localFullUnit, u.localPrincipalUnitPolynomial_eval_zero]

/-- With all higher intrinsic coefficients zero, the full packet has a candidate analytic
factor divided by the selected coordinate power.  Exact order additionally requires the
selected coefficient to be nonzero. -/
theorem eval_add_eq_localFullUnit_div (u : InteriorPolePacket A)
    (a : ↑A.support) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    {x : ℂ} (hx : x ≠ 0) :
    u.eval (x + a.val) = u.localFullUnit a H x / x ^ (H.val + 1) := by
  rw [u.eval_add_eq_principalPart_add_localRegularPart,
    u.principalPartAt_eq_localUnit_div a H hmax hx, localFullUnit]
  field_simp

/-- The full local unit remains analytic after the actual modular coordinate substitution. -/
theorem analyticAt_localFullUnit_comp_jSub (u : InteriorPolePacket A)
    (a : ↑A.support) (H : Fin (A.multiplicity a)) (z : ℍ) (hz : j z = a.val) :
    AnalyticAt ℂ (fun w ↦ u.localFullUnit a H (j (ofComplex w) - a.val)) (z : ℂ) := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos
  have hU := UpperHalfPlane.analyticAt_comp_ofComplex
    (Polynomial.mdifferentiable_aeval_j
      (R := ℂ) ((u.localPrincipalUnitPolynomial a H).comp (X - C a.val))) z.im_pos
  have hU' : AnalyticAt ℂ (fun w ↦
      (u.localPrincipalUnitPolynomial a H).eval (j (ofComplex w) - a.val)) (z : ℂ) := by
    convert hU using 1
    funext w
    simp [Polynomial.aeval_def, eval_comp]
  have hregular := u.analyticAt_localRegularPart_comp_jSub a z hz
  change AnalyticAt ℂ (fun w ↦
    (u.localPrincipalUnitPolynomial a H).eval (j (ofComplex w) - a.val) +
      (j (ofComplex w) - a.val) ^ (H.val + 1) *
        u.localRegularPart a (j (ofComplex w) - a.val)) (z : ℂ)
  exact hU'.add (((hj.sub analyticAt_const).pow (H.val + 1)).mul hregular)

/-- If every intrinsic coefficient on one fibre vanishes, the reconstructed packet is analytic
there.  This is the analytic form of complete numerator cancellation at that fibre. -/
theorem analyticAt_evalJ_of_principalCoeff_eq_zero (u : InteriorPolePacket A)
    (a : ↑A.support) (z : ℍ) (hz : j z = a.val)
    (hzero : ∀ h : Fin (A.multiplicity a), u.principalCoeff ⟨a, h⟩ = 0) :
    AnalyticAt ℂ ((fun z : ℍ ↦ u.eval (j z)) ∘ ofComplex) (z : ℂ) := by
  have hregular := u.analyticAt_localRegularPart_comp_jSub a z hz
  convert hregular using 1
  funext w
  change u.eval (j (ofComplex w)) = _
  rw [show j (ofComplex w) = (j (ofComplex w) - a.val) + a.val by ring,
    u.eval_add_eq_principalPart_add_localRegularPart]
  rw [principalPartAt]
  simp_rw [hzero]
  simp

@[simp]
theorem zero_eval (z : ℂ) : eval (0 : InteriorPolePacket A) z = 0 := by
  simp [eval]

@[simp]
theorem add_eval (u v : InteriorPolePacket A) (z : ℂ) :
    eval (u + v) z = eval u z + eval v z := by
  simp [eval, add_div, Finset.sum_add_distrib]
  ring

@[simp]
theorem smul_eval (c : ℂ) (u : InteriorPolePacket A) (z : ℂ) :
    eval (c • u) z = c * eval u z := by
  change (c • u.fst).eval z +
      ∑ i : A.PrincipalIndex,
        (c • u.snd i) / (z - i.fst.val) ^ (i.snd.val + 1) =
    c * (u.fst.eval z +
      ∑ i : A.PrincipalIndex, u.snd i / (z - i.fst.val) ^ (i.snd.val + 1))
  simp only [smul_eq_C_mul, smul_eq_mul, eval_mul, eval_C, mul_div_assoc]
  have hsum : (∑ i : A.PrincipalIndex,
      c * (u.snd i / (z - i.fst.val) ^ (i.snd.val + 1))) =
      c * ∑ i : A.PrincipalIndex, u.snd i / (z - i.fst.val) ^ (i.snd.val + 1) := by
    exact (Finset.mul_sum (Finset.univ : Finset A.PrincipalIndex)
      (fun i ↦ u.snd i / (z - i.fst.val) ^ (i.snd.val + 1)) c).symm
  rw [hsum]
  ring

/-- The packet with one specified intrinsic principal coefficient and no polynomial part. -/
def singlePrincipal (i : A.PrincipalIndex) (b : ℂ) : InteriorPolePacket A where
  fst := 0
  snd j := if j = i then b else 0

@[simp]
theorem singlePrincipal_coeff (i : A.PrincipalIndex) (b : ℂ) :
    (singlePrincipal i b).snd i = b := by
  simp [singlePrincipal]

@[simp]
theorem principalPartAt_singlePrincipal (a : ↑A.support) (h : Fin (A.multiplicity a))
    (b x : ℂ) :
    principalPartAt (singlePrincipal ⟨a, h⟩ b) a x = b / x ^ (h.val + 1) := by
  classical
  rw [principalPartAt, Fintype.sum_eq_single h]
  · simp [singlePrincipal]
  · intro k hkh
    simp [singlePrincipal, hkh]

/-- The packet containing only a polynomial part. -/
def ofPolynomial (Q : ℂ[X]) : InteriorPolePacket A := ⟨Q, 0⟩

@[simp]
theorem ofPolynomial_eval (Q : ℂ[X]) (z : ℂ) :
    eval (ofPolynomial Q : InteriorPolePacket A) z = Q.eval z := by
  simp [eval, ofPolynomial]

/-- Clear all packet denominators to obtain its global polynomial numerator. -/
@[expose] def numerator (u : InteriorPolePacket A) : ℂ[X] :=
  u.polynomialPart * A.denominator +
    ∑ i : A.PrincipalIndex, C (u.principalCoeff i) * A.principalNumerator i

/-- After translating one allowed value to zero, the sum of all cofactors based there is the
local principal polynomial times the common local unit. -/
theorem taylor_sum_principalNumerator_at (u : InteriorPolePacket A)
    (a : ↑A.support) :
    Polynomial.taylor a.val
        (∑ h : Fin (A.multiplicity a),
          C (u.principalCoeff ⟨a, h⟩) * A.principalNumerator ⟨a, h⟩) =
      u.localPrincipalPolynomial a * A.localUnitPolynomial a := by
  have hshift :
      Polynomial.taylor a.val
          (∑ h : Fin (A.multiplicity a),
            C (u.principalCoeff ⟨a, h⟩) * A.principalNumerator ⟨a, h⟩) =
        ∑ h : Fin (A.multiplicity a),
          Polynomial.taylor a.val
            (C (u.principalCoeff ⟨a, h⟩) * A.principalNumerator ⟨a, h⟩) := by
    exact map_sum (Polynomial.taylor a.val) _ _
  rw [hshift, localPrincipalPolynomial_eq_sum, Finset.sum_mul]
  apply Fintype.sum_congr
  intro h
  rw [Polynomial.taylor_mul,
    A.taylor_principalNumerator a h]
  have hC : Polynomial.taylor a.val
      (C (u.principalCoeff ⟨a, h⟩)) = C (u.principalCoeff ⟨a, h⟩) := by
    simp [Polynomial.taylor_apply]
  rw [hC]
  ring

/-- Every translated principal cofactor based at another allowed fibre is divisible by the
full selected coordinate power. -/
private theorem X_pow_dvd_taylor_sum_principalNumerator_erase
    (u : InteriorPolePacket A) (a : ↑A.support) :
    X ^ A.multiplicity a ∣
      Polynomial.taylor a.val
        (∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
          ∑ h : Fin (A.multiplicity b),
            C (u.principalCoeff ⟨b, h⟩) * A.principalNumerator ⟨b, h⟩) := by
  rw [show Polynomial.taylor a.val
      (∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
        ∑ h : Fin (A.multiplicity b),
          C (u.principalCoeff ⟨b, h⟩) * A.principalNumerator ⟨b, h⟩) =
      ∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
        ∑ h : Fin (A.multiplicity b), Polynomial.taylor a.val
          (C (u.principalCoeff ⟨b, h⟩) * A.principalNumerator ⟨b, h⟩) by
    simp only [map_sum]]
  apply Finset.dvd_sum
  intro b hb
  apply Finset.dvd_sum
  intro h _
  have hba : b.val ≠ a.val := by
    intro hval
    exact (Finset.mem_erase.mp hb).left (Subtype.ext hval)
  obtain ⟨R, hR⟩ :=
    A.exists_taylor_principalNumerator_eq_X_pow_mul_of_ne a ⟨b, h⟩ hba
  refine ⟨C (u.principalCoeff ⟨b, h⟩) * R, ?_⟩
  change (C (u.principalCoeff ⟨b, h⟩) * A.principalNumerator ⟨b, h⟩).comp
      (X + C a.val) = _
  rw [mul_comp, C_comp, ← Polynomial.taylor_apply, hR]
  ring

/-- Modulo `X^m` in the translated coordinate at `a`, the complete cleared numerator is exactly
the local principal polynomial times the local unit. -/
theorem X_pow_dvd_taylor_numerator_sub_local (u : InteriorPolePacket A)
    (a : ↑A.support) :
    X ^ A.multiplicity a ∣
      Polynomial.taylor a.val u.numerator -
        u.localPrincipalPolynomial a * A.localUnitPolynomial a := by
  let g : A.PrincipalIndex → ℂ[X] := fun i ↦
    C (u.principalCoeff i) * A.principalNumerator i
  have hsplit : (∑ i : A.PrincipalIndex, g i) =
      (∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
        ∑ h : Fin (A.multiplicity b), g ⟨b, h⟩) +
        ∑ h : Fin (A.multiplicity a), g ⟨a, h⟩ := by
    rw [Fintype.sum_sigma]
    exact (Finset.sum_erase_add (s := (Finset.univ : Finset ↑A.support))
      (f := fun b ↦ ∑ h : Fin (A.multiplicity b), g ⟨b, h⟩)
      (Finset.mem_univ a)).symm
  have hpoly : X ^ A.multiplicity a ∣
      Polynomial.taylor a.val (u.polynomialPart * A.denominator) := by
    refine ⟨Polynomial.taylor a.val u.polynomialPart *
        A.localUnitPolynomial a, ?_⟩
    rw [Polynomial.taylor_mul, A.taylor_denominator]
    ring
  have hother : X ^ A.multiplicity a ∣
      Polynomial.taylor a.val
        (∑ b ∈ (Finset.univ : Finset ↑A.support).erase a,
          ∑ h : Fin (A.multiplicity b), g ⟨b, h⟩) := by
    exact u.X_pow_dvd_taylor_sum_principalNumerator_erase a
  rw [numerator, show (∑ i : A.PrincipalIndex,
      C (u.principalCoeff i) * A.principalNumerator i) = ∑ i, g i from rfl,
    hsplit, map_add,
    map_add,
    u.taylor_sum_principalNumerator_at]
  ring_nf
  exact dvd_add hpoly hother

/-- If the cleared numerator vanishes, then the entire intrinsic principal packet at each
allowed fibre vanishes. -/
theorem principalCoeff_eq_zero_of_numerator_eq_zero (u : InteriorPolePacket A)
    (hnum : u.numerator = 0) (a : ↑A.support) :
    ∀ h : Fin (A.multiplicity a), u.principalCoeff ⟨a, h⟩ = 0 := by
  have hdivNeg : X ^ A.multiplicity a ∣
      -(u.localPrincipalPolynomial a * A.localUnitPolynomial a) := by
    simpa [hnum, Polynomial.taylor_apply] using
      u.X_pow_dvd_taylor_numerator_sub_local a
  have hdiv : X ^ A.multiplicity a ∣
      u.localPrincipalPolynomial a * A.localUnitPolynomial a := by
    rcases hdivNeg with ⟨R, hR⟩
    refine ⟨-R, ?_⟩
    linear_combination -hR
  have hlocal : u.localPrincipalPolynomial a = 0 :=
    InteriorPoleData.eq_zero_of_X_pow_dvd_mul_of_natDegree_lt
      (A.localUnitPolynomial_eval_zero_ne_zero a)
      (u.localPrincipalPolynomial_natDegree_lt a) hdiv
  exact (u.localPrincipalPolynomial_eq_zero_iff a).mp hlocal

/-- Coefficients for the public partial-fraction uniqueness theorem, indexed in reverse. -/
private def partialFractionCoefficients (u : InteriorPolePacket A)
    (a : ℂ) (j : Fin (A.multiplicity a)) : ℂ[X] := by
  classical
  exact if ha : a ∈ A.support then C (u.principalCoeff ⟨⟨a, ha⟩, j.rev⟩) else 0

private theorem numerator_eq_partialFraction_sum (u : InteriorPolePacket A) :
    u.numerator = u.polynomialPart * (∏ a ∈ A.support, (X - C a) ^ A.multiplicity a) +
      ∑ a ∈ A.support, ∑ j : Fin (A.multiplicity a),
        partialFractionCoefficients u a j * (X - C a) ^ j.val *
          ∏ b ∈ A.support.erase a, (X - C b) ^ A.multiplicity b := by
  classical
  rw [numerator, InteriorPoleData.denominator, Fintype.sum_sigma]
  congr 1
  calc
    (∑ a : ↑A.support, ∑ h : Fin (A.multiplicity a),
        C (u.principalCoeff ⟨a, h⟩) * A.principalNumerator ⟨a, h⟩) =
        ∑ a : ↑A.support, ∑ j : Fin (A.multiplicity a),
          partialFractionCoefficients u a j * (X - C a.val) ^ j.val *
            ∏ b ∈ A.support.erase a.val, (X - C b) ^ A.multiplicity b := by
      apply Fintype.sum_congr
      intro a
      rw [← (Equiv.sum_comp
        (Fin.revPerm : Fin (A.multiplicity a) ≃ Fin (A.multiplicity a))
        (fun h ↦ C (u.principalCoeff ⟨a, h⟩) * A.principalNumerator ⟨a, h⟩))]
      apply Fintype.sum_congr
      intro j
      simp only [Fin.revPerm_apply, InteriorPoleData.principalNumerator,
        partialFractionCoefficients, dite_eq_left a.property]
      have hindex : A.multiplicity a - (j.rev.val + 1) = j.val := by
        rw [Fin.val_rev]
        omega
      rw [hindex]
      ring
    _ = _ := by
      simpa using (Finset.sum_attach A.support (fun a ↦
        ∑ j : Fin (A.multiplicity a),
          partialFractionCoefficients u a j * (X - C a) ^ j.val *
            ∏ b ∈ A.support.erase a, (X - C b) ^ A.multiplicity b))

/-- The cleared numerator map has trivial kernel: the polynomial part and every intrinsic
principal coefficient are recovered uniquely. -/
theorem eq_zero_of_numerator_eq_zero (u : InteriorPolePacket A)
    (hnum : u.numerator = 0) : u = 0 := by
  classical
  have hg : ∀ a ∈ A.support, (X - C a : ℂ[X]).Monic :=
    fun a _ ↦ monic_X_sub_C a
  have hgg : Set.Pairwise A.support fun a b ↦
      IsCoprime (X - C a : ℂ[X]) (X - C b) := by
    intro a _ b _ hab
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  have hr : ∀ a ∈ A.support, ∀ j : Fin (A.multiplicity a),
      (partialFractionCoefficients u a j).degree < (X - C a).degree := by
    intro a ha j
    rw [partialFractionCoefficients, dite_eq_left ha, degree_X_sub_C]
    exact degree_C_lt
  have hf : u.polynomialPart * (∏ a ∈ A.support, (X - C a) ^ A.multiplicity a) +
      ∑ a ∈ A.support, ∑ j : Fin (A.multiplicity a),
        partialFractionCoefficients u a j * (X - C a) ^ j.val *
          ∏ b ∈ A.support.erase a, (X - C b) ^ A.multiplicity b =
      (0 : ℂ[X]) * (∏ a ∈ A.support, (X - C a) ^ A.multiplicity a) +
        ∑ a ∈ A.support, ∑ j : Fin (A.multiplicity a),
          (0 : ℂ[X]) * (X - C a) ^ j.val *
            ∏ b ∈ A.support.erase a, (X - C b) ^ A.multiplicity b := by
    simpa only [zero_mul, Finset.sum_const_zero, add_zero] using
      (numerator_eq_partialFraction_sum u).symm.trans hnum
  obtain ⟨hpoly, hprincipal⟩ := quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    hg hgg hr (by intro a _ _; simp) hf
  apply Prod.ext
  · exact hpoly
  · funext i
    change u.principalCoeff i = 0
    have hzero : C (u.principalCoeff i) = 0 := by
      simpa only [partialFractionCoefficients, dite_eq_left i.fst.property, Fin.rev_rev,
        Pi.zero_apply] using congrFun (hprincipal i.fst.val i.fst.property) i.snd.rev
    simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hzero

/-- Clearing a packet whose polynomial part has degree at most `N` produces a numerator of
degree at most `N + M`. -/
theorem numerator_natDegree_le {N : ℕ} (u : InteriorPolePacket A)
    (hu : u.polynomialPart.natDegree ≤ N) :
    u.numerator.natDegree ≤ N + A.totalMultiplicity := by
  have hpoly : (u.polynomialPart * A.denominator).natDegree ≤
      N + A.totalMultiplicity := by
    calc
      (u.polynomialPart * A.denominator).natDegree ≤
          u.polynomialPart.natDegree + A.denominator.natDegree := natDegree_mul_le
      _ ≤ N + A.totalMultiplicity := by
        rw [A.denominator_natDegree]
        exact Nat.add_le_add_right hu _
  have hprincipal : (∑ i : A.PrincipalIndex,
      C (u.principalCoeff i) * A.principalNumerator i).natDegree ≤
        N + A.totalMultiplicity := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    calc
      (C (u.principalCoeff i) * A.principalNumerator i).natDegree ≤
          (A.principalNumerator i).natDegree :=
        Polynomial.natDegree_C_mul_le (u.principalCoeff i) (A.principalNumerator i)
      _ ≤ A.totalMultiplicity := A.principalNumerator_natDegree_le i
      _ ≤ N + A.totalMultiplicity := Nat.le_add_left _ _
  unfold numerator
  exact le_trans (natDegree_add_le _ _) (max_le hpoly hprincipal)

/-- The explicitly cleared packet numerator recovers the packet rational function away from
the allowed fibres. -/
theorem numerator_eval_div_denominator (u : InteriorPolePacket A) {z : ℂ}
    (hz : z ∉ A.support) :
    u.numerator.eval z / A.denominator.eval z = u.eval z := by
  have hD := A.denominator_eval_ne_zero hz
  rw [numerator, eval_add, eval_mul, eval_finsetSum, add_div, mul_div_cancel_right₀ _ hD]
  simp only [eval, polynomialPart, principalCoeff]
  congr 1
  rw [Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  rw [eval_mul, eval_C, mul_div_assoc, A.principalNumerator_eval_div_denominator i hz]
  simp [div_eq_mul_inv]

@[simp]
theorem zero_numerator : numerator (0 : InteriorPolePacket A) = 0 := by
  simp [numerator, polynomialPart, principalCoeff]

@[simp]
theorem add_numerator (u v : InteriorPolePacket A) :
    numerator (u + v) = numerator u + numerator v := by
  change (u.fst + v.fst) * A.denominator +
      ∑ i : A.PrincipalIndex,
        C (u.snd i + v.snd i) * A.principalNumerator i =
    (u.fst * A.denominator +
      ∑ i : A.PrincipalIndex, C (u.snd i) * A.principalNumerator i) +
    (v.fst * A.denominator +
      ∑ i : A.PrincipalIndex, C (v.snd i) * A.principalNumerator i)
  simp only [map_add, add_mul]
  rw [Finset.sum_add_distrib]
  ring

@[simp]
theorem smul_numerator (c : ℂ) (u : InteriorPolePacket A) :
    numerator (c • u) = c • numerator u := by
  change (c • u.fst) * A.denominator +
      ∑ i : A.PrincipalIndex, C (c • u.snd i) * A.principalNumerator i =
    c • (u.fst * A.denominator +
      ∑ i : A.PrincipalIndex, C (u.snd i) * A.principalNumerator i)
  simp only [smul_eq_C_mul, smul_eq_mul, map_mul]
  have hsum : (∑ i : A.PrincipalIndex,
      C c * (C (u.snd i) * A.principalNumerator i)) =
      C c * ∑ i : A.PrincipalIndex, C (u.snd i) * A.principalNumerator i := by
    exact (Finset.mul_sum (Finset.univ : Finset A.PrincipalIndex)
      (fun i ↦ C (u.snd i) * A.principalNumerator i) (C c)).symm
  have hsum' : (∑ i : A.PrincipalIndex,
      C c * C (u.snd i) * A.principalNumerator i) =
      C c * ∑ i : A.PrincipalIndex, C (u.snd i) * A.principalNumerator i := by
    rw [← hsum]
    apply Fintype.sum_congr
    intro i
    ring
  rw [hsum']
  ring

/-- Clearing packet denominators is a complex-linear map to polynomial numerators. -/
def numeratorLinearMap (A : InteriorPoleData) : InteriorPolePacket A →ₗ[ℂ] ℂ[X] where
  toFun := numerator
  map_add' := add_numerator
  map_smul' := smul_numerator

/-- Clearing denominators is injective on the full algebraic partial-fraction packet. -/
theorem numerator_injective : Function.Injective
    (numerator : InteriorPolePacket A → ℂ[X]) := by
  intro u v huv
  change numeratorLinearMap A u = numeratorLinearMap A v at huv
  have hzero : (u - v).numerator = 0 := by
    change numeratorLinearMap A (u - v) = 0
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp ((u - v).eq_zero_of_numerator_eq_zero hzero)

/-- Evaluation after substituting the level-one modular invariant `j`. -/
@[expose] def evalJ (u : InteriorPolePacket A) (z : ℍ) : ℂ := u.eval (j z)

@[simp]
theorem ofPolynomial_evalJ (Q : ℂ[X]) (z : ℍ) :
    evalJ (ofPolynomial Q : InteriorPolePacket A) z = Q.eval (j z) := by
  simp [evalJ]

/-- Every reconstructed packet is meromorphic at every interior point in the ambient complex
coordinate. -/
theorem meromorphicAt_evalJ (u : InteriorPolePacket A) (z : ℍ) :
    MeromorphicAt (u.evalJ ∘ ofComplex) (z : ℂ) := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos
  have hQ : AnalyticAt ℂ
      (fun w ↦ u.polynomialPart.eval (j (ofComplex w))) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) u.polynomialPart) z.im_pos
  have hterm (i : A.PrincipalIndex) : MeromorphicAt
      (fun w ↦ u.principalCoeff i /
        (j (ofComplex w) - i.fst.val) ^ (i.snd.val + 1)) (z : ℂ) :=
    analyticAt_const.meromorphicAt.div
      ((hj.sub analyticAt_const).pow (i.snd.val + 1)).meromorphicAt
  have hsum := MeromorphicAt.fun_sum (s := Finset.univ) (fun i _ ↦ hterm i)
  change MeromorphicAt (fun w ↦
    u.polynomialPart.eval (j (ofComplex w)) +
      ∑ i : A.PrincipalIndex, u.principalCoeff i /
        (j (ofComplex w) - i.fst.val) ^ (i.snd.val + 1)) (z : ℂ)
  convert hQ.meromorphicAt.add hsum using 1

/-- Away from the allowed fibres, every reconstructed packet is holomorphic. -/
theorem analyticAt_evalJ_of_j_not_mem (u : InteriorPolePacket A) (z : ℍ)
    (hz : j z ∉ A.support) : AnalyticAt ℂ (u.evalJ ∘ ofComplex) (z : ℂ) := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos
  have hQ : AnalyticAt ℂ
      (fun w ↦ u.polynomialPart.eval (j (ofComplex w))) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) u.polynomialPart) z.im_pos
  have hterm (i : A.PrincipalIndex) : AnalyticAt ℂ
      (fun w ↦ u.principalCoeff i /
        (j (ofComplex w) - i.fst.val) ^ (i.snd.val + 1)) (z : ℂ) := by
    apply analyticAt_const.div ((hj.sub analyticAt_const).pow (i.snd.val + 1))
    change (j (ofComplex (z : ℂ)) - i.fst.val) ^ (i.snd.val + 1) ≠ 0
    rw [_root_.UpperHalfPlane.ofComplex_apply]
    exact pow_ne_zero (i.snd.val + 1) (sub_ne_zero.mpr fun h ↦
      hz (by rw [h]; exact i.fst.property))
  have hsum := Finset.analyticAt_fun_sum Finset.univ (fun i _ ↦ hterm i)
  change AnalyticAt ℂ (fun w ↦
    u.polynomialPart.eval (j (ofComplex w)) +
      ∑ i : A.PrincipalIndex, u.principalCoeff i /
        (j (ofComplex w) - i.fst.val) ^ (i.snd.val + 1)) (z : ℂ)
  convert hQ.add hsum using 1

end InteriorPolePacket

/-- A partial-fraction decomposition of `P / A.denominator`, with the polynomial part bounded by
the chosen degree bound.  The equality is stated away from the prescribed support, since a value
in that support may be either a cancelled location or an actual pole. -/
structure PartialFractionDecomposition (A : InteriorPoleData) (N : ℕ) (P : ℂ[X]) where
  /-- The packet whose numerator is decomposed. -/
  packet : InteriorPolePacket A
  polynomialPart_natDegree_le : packet.polynomialPart.natDegree ≤ N
  numerator_eq : packet.numerator = P
  eval_eq : ∀ {z : ℂ}, z ∉ A.support →
    P.eval z / A.denominator.eval z = packet.eval z

namespace PartialFractionDecomposition

variable {A : InteriorPoleData} {N : ℕ} {P : ℂ[X]}

/-- Every bounded packet gives an explicit partial-fraction decomposition of its cleared
polynomial numerator. -/
@[expose] def ofPacket (u : InteriorPolePacket A) (hu : u.polynomialPart.natDegree ≤ N) :
    PartialFractionDecomposition A N u.numerator where
  packet := u
  polynomialPart_natDegree_le := hu
  numerator_eq := rfl
  eval_eq := fun {z} hz ↦ u.numerator_eval_div_denominator (z := z) hz

@[simp]
theorem ofPacket_packet (u : InteriorPolePacket A) (hu : u.polynomialPart.natDegree ≤ N) :
    (ofPacket u hu).packet = u := rfl

/-- The partial-fraction identity after substitution of the actual modular invariant, away from
the specified fibres. -/
theorem evalJ_eq (d : PartialFractionDecomposition A N P) {z : ℍ}
    (hz : j z ∉ A.support) :
    P.eval (j z) / A.denominator.eval (j z) = d.packet.evalJ z :=
  d.eval_eq hz

/-- If a function satisfies the displayed numerator identity away from the prescribed fibres,
partial fractions identify it there with the packet evaluation. -/
theorem function_eq_evalJ (d : PartialFractionDecomposition A N P) {f : ℍ → ℂ}
    (hP : ∀ z, j z ∉ A.support →
      P.eval (j z) = A.denominator.eval (j z) * f z)
    {z : ℍ} (hz : j z ∉ A.support) : f z = d.packet.evalJ z := by
  have hD : A.denominator.eval (j z) ≠ 0 := A.denominator_eval_ne_zero hz
  calc
    f z = P.eval (j z) / A.denominator.eval (j z) := by
      apply (eq_div_iff hD).mpr
      simpa only [mul_comm] using (hP z hz).symm
    _ = d.packet.evalJ z := d.evalJ_eq hz

end PartialFractionDecomposition

/-! ### A finite product of interior and cusp coefficient data -/

/-- Indices for all interior principal coefficients and `N + 1` selected Laurent-coefficient
slots, corresponding to exponents `-N, …, 0`. -/
abbrev CompletePacketIndex (A : InteriorPoleData) (N : ℕ) :=
  A.PrincipalIndex ⊕ Fin (N + 1)

/-- The product of interior principal data with `N + 1` cusp-coordinate values. -/
abbrev CompletePacket (A : InteriorPoleData) (N : ℕ) :=
  CompletePacketIndex A N → ℂ

namespace CompletePacket

variable {A : InteriorPoleData} {N : ℕ}

/-- The combined coordinate index has exactly `M + N + 1` elements. -/
theorem card_index : Fintype.card (CompletePacketIndex A N) = A.totalMultiplicity + N + 1 := by
  rw [Fintype.card_sum, InteriorPoleData.card_principalIndex]
  simp only [Fintype.card_fin]
  omega

/-- The resulting coefficient space has dimension `M + N + 1`. -/
theorem finrank : Module.finrank ℂ (CompletePacket A N) = A.totalMultiplicity + N + 1 := by
  rw [show Module.finrank ℂ (CompletePacket A N) =
    Fintype.card (CompletePacketIndex A N) by simp]
  exact card_index

/-- Restriction to the intrinsic interior principal coefficients. -/
@[expose] def interior (u : CompletePacket A N) : A.PrincipalIndex → ℂ := fun i ↦ u (.inl i)

/-- Restriction to the cusp coefficients `q⁻ⁿ, …, q⁰`, ordered from the most negative
coefficient to the constant coefficient. -/
@[expose] def cusp (u : CompletePacket A N) : Fin (N + 1) → ℂ := fun i ↦ u (.inr i)

/-- The Laurent exponent represented by a cusp-coordinate index. -/
@[expose] def cuspExponent (N : ℕ) (i : Fin (N + 1)) : ℤ := (i : ℤ) - N

@[simp]
theorem cuspExponent_zero : cuspExponent N 0 = -N := by
  simp [cuspExponent]

@[simp]
theorem cuspExponent_last : cuspExponent N ⟨N, Nat.lt_succ_self N⟩ = 0 := by
  simp [cuspExponent]

/-- Assemble independently supplied interior and cusp data. -/
@[expose] def mk (b : A.PrincipalIndex → ℂ) (c : Fin (N + 1) → ℂ) : CompletePacket A N :=
  Sum.elim b c

/-- Combine intrinsic interior data with the coefficients of a supplied Laurent series at the
exponents `-N, …, 0`. -/
@[expose] def ofLaurent (b : A.PrincipalIndex → ℂ) (L : LaurentSeries ℂ) : CompletePacket A N :=
  mk b fun i ↦ L.coeff (cuspExponent N i)

@[simp]
theorem cusp_ofLaurent (b : A.PrincipalIndex → ℂ) (L : LaurentSeries ℂ)
    (i : Fin (N + 1)) :
    cusp (ofLaurent b L) i = L.coeff (cuspExponent N i) := rfl

@[simp]
theorem interior_mk (b : A.PrincipalIndex → ℂ) (c : Fin (N + 1) → ℂ) :
    interior (mk b c) = b := rfl

@[simp]
theorem cusp_mk (b : A.PrincipalIndex → ℂ) (c : Fin (N + 1) → ℂ) :
    cusp (mk b c) = c := rfl

@[ext]
theorem ext {u v : CompletePacket A N} (hb : interior u = interior v) (hc : cusp u = cusp v) :
    u = v := by
  funext i
  cases i with
  | inl i => exact congrFun hb i
  | inr i => exact congrFun hc i

/-- The combined packet is linearly equivalent to the independent product of its interior and
cusp coordinates. -/
@[expose] def splitLinearEquiv : CompletePacket A N ≃ₗ[ℂ]
    (A.PrincipalIndex → ℂ) × (Fin (N + 1) → ℂ) :=
  LinearEquiv.sumArrowLequivProdArrow A.PrincipalIndex (Fin (N + 1)) ℂ ℂ

end CompletePacket

end
end ModularForm
end TauCeti
