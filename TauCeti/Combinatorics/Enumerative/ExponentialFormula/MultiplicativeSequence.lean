/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MultiplicativeSequence
public import TauCeti.RingTheory.PowerSeries.Coordinate.FormalSubstitution
import Mathlib.Algebra.Group.Units.Opposite
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finpartition

/-!
# Exponential generating functions of multiplicative sequences

Let `F = (F_n)` be a sequence of incidence functions on the lattices `Π_n` of set partitions of
`Fin n`, with values in a commutative `ℚ`-algebra `K`. Its exponential series is
`E_F = ∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!`.

If `F` and `G` are multiplicative, then the convolution `F * G`, in which `F` is evaluated on the
lower part of an interval and `G` on the upper part, has the exponential series `E_G(E_F)`: the
convolution on the partition lattices becomes the composition of power series, with the order of the
factors reversed. Moreover `F ↦ E_F` is a bijection from the multiplicative sequences onto the power
series with constant coefficient `0`. Neither statement needs a hypothesis on the linear
coefficients, so neither `F` nor `G` has to be invertible.

So `F ↦ E_F` is an isomorphism from the monoid of multiplicative sequences onto the opposite of the
monoid of power series with constant coefficient `0` under composition. It restricts to an
isomorphism of the groups of units. A multiplicative sequence is invertible exactly when the linear
coefficient of its exponential series is a unit, so on the side of the power series the units are
the formal coordinates.

The identity, the zeta functions and the Möbius functions have the exponential series `X`,
`exp X - 1` and `log (1 + X)`. The relation `ζ * μ = 1` therefore becomes
`log (1 + (exp X - 1)) = X`.

## Main definitions

* `TauCeti.PartitionIncidence.multiplicativeEGF`: the exponential series `E_F`.
* `TauCeti.PartitionIncidence.multiplicativeEGFEquiv`: the isomorphism `F ↦ E_F` from the monoid of
  multiplicative sequences onto `(FormalSubstitution K)ᵐᵒᵖ`.
* `TauCeti.PartitionIncidence.multiplicativeEGFUnitsEquiv`: its restriction to an isomorphism from
  the group of invertible multiplicative sequences onto `(FormalCoordinate K)ᵐᵒᵖ`.

## Main results

* `TauCeti.PartitionIncidence.bijOn_multiplicativeEGF`: `F ↦ E_F` is a bijection from the
  multiplicative sequences onto the power series with constant coefficient `0`.
* `TauCeti.PartitionIncidence.IsMultiplicative.multiplicativeEGF_mul`: `E_{F * G} = E_G(E_F)` for
  multiplicative `F` and `G`.
* `TauCeti.PartitionIncidence.IsMultiplicative.isUnit_iff_isUnit_coeff_one_multiplicativeEGF`: a
  multiplicative sequence `F` is invertible exactly when the linear coefficient of `E_F` is a unit.
* `TauCeti.PartitionIncidence.multiplicativeEGF_one`,
  `TauCeti.PartitionIncidence.multiplicativeEGF_zeta`,
  `TauCeti.PartitionIncidence.multiplicativeEGF_mu`: the exponential series of the identity, of the
  zeta functions and of the Möbius functions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999, §5.1,
  Theorem 5.1.11.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, §5.2.
* `multiplicativeEGF` is adapted from `EnumerativeCombinatorics/Definitions.lean`, and
  `coeff_multiplicativeEGF`, `IsMultiplicativeWith.multiplicativeEGF_eq_egf`,
  `bijOn_multiplicativeEGF` and `IsMultiplicative.multiplicativeEGF_mul`, with their proofs, from
  `coeff_multiplicativeEGF`, `multiplicativeEGF_eq_egf`, `bijOn_multiplicativeEGF` and
  `multiplicativeEGF_mul` in
  `EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean`, of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset PowerSeries
open scoped Nat

namespace TauCeti.PartitionIncidence

variable {K : Type*}

section Semiring

variable [Semiring K] [Algebra ℚ K]

/-- The exponential series `E_F = ∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!` of a sequence `F` of incidence
functions on the partition lattices. The sum starts at `n = 1`, so the constant coefficient
is `0`. -/
noncomputable def multiplicativeEGF (F : PartitionIncidence K) : K⟦X⟧ :=
  egf fun n ↦ if n = 0 then 0 else F n ⊥ ⊤

/-- The exponential series as an exponential generating function. -/
theorem multiplicativeEGF_def (F : PartitionIncidence K) :
    F.multiplicativeEGF = egf fun n ↦ if n = 0 then 0 else F n ⊥ ⊤ :=
  (rfl)

@[simp]
theorem coeff_multiplicativeEGF (F : PartitionIncidence K) (n : ℕ) :
    coeff n F.multiplicativeEGF = if n = 0 then 0 else algebraMap ℚ K (1 / n !) * F n ⊥ ⊤ := by
  rw [multiplicativeEGF_def, coeff_egf, mul_ite, mul_zero]

@[simp]
theorem constantCoeff_multiplicativeEGF (F : PartitionIncidence K) :
    constantCoeff F.multiplicativeEGF = 0 := by
  simp [multiplicativeEGF_def]

/-- The linear coefficient of the exponential series is the value on the one-point lattice
`Π_1`. -/
theorem coeff_one_multiplicativeEGF (F : PartitionIncidence K) :
    coeff 1 F.multiplicativeEGF = F 1 ⊥ ⊤ := by
  simp

/-- For `n ≠ 0`, the value `F_n(⊥, ⊤)` is `n!` times the coefficient of `Xⁿ` in the exponential
series. -/
theorem factorial_mul_coeff_multiplicativeEGF (F : PartitionIncidence K) {n : ℕ} (hn : n ≠ 0) :
    (n ! : K) * coeff n F.multiplicativeEGF = F n ⊥ ⊤ := by
  rw [multiplicativeEGF_def, factorial_mul_coeff_egf, ite_eq_right hn]

/-- The exponential series of the identity sequence is `X`. -/
@[simp]
theorem multiplicativeEGF_one : multiplicativeEGF (1 : PartitionIncidence K) = X := by
  ext n
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : NeZero n := ⟨hn⟩
  -- The partition into singletons has `n` parts, so it is the one-part partition only for `n = 1`.
  have hbot : (⊥ : Finpartition (univ : Finset (Fin n))) = ⊤ ↔ n = 1 := by
    rw [← Finpartition.card_parts_eq_one_iff univ_nonempty.ne_empty, Finpartition.card_bot,
      card_fin]
  rw [coeff_multiplicativeEGF, ite_eq_right hn, Pi.one_apply, IncidenceAlgebra.one_apply, coeff_X]
  simp only [hbot]
  split_ifs with h <;> simp [h]

end Semiring

/-- The exponential series of the sequence of zeta functions is `exp X - 1`. -/
@[simp]
theorem multiplicativeEGF_zeta [Ring K] [Algebra ℚ K] :
    multiplicativeEGF (fun _ ↦ IncidenceAlgebra.zeta K : PartitionIncidence K) = exp K - 1 := by
  ext n
  by_cases hn : n = 0 <;> simp [hn, coeff_one]

section CommSemiring

variable [CommSemiring K] [Algebra ℚ K] {F G : PartitionIncidence K} {f : ℕ → K}

/-- If `F` is multiplicative with `f`, then its exponential series is
`∑_{n ≥ 1} f(n) Xⁿ / n!`. -/
theorem IsMultiplicativeWith.multiplicativeEGF_eq_egf (hF : F.IsMultiplicativeWith f) :
    F.multiplicativeEGF = egf fun n ↦ if n = 0 then 0 else f n := by
  rw [multiplicativeEGF_def, egf_inj]
  exact funext fun n ↦ ite_congr rfl (fun _ ↦ rfl) hF.apply_bot_top

/-- Multiplicative sequences are equal exactly when their exponential series are. -/
theorem IsMultiplicative.multiplicativeEGF_inj (hF : F.IsMultiplicative)
    (hG : G.IsMultiplicative) : F.multiplicativeEGF = G.multiplicativeEGF ↔ F = G := by
  refine ⟨fun h ↦ hF.ext hG fun n hn ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← factorial_mul_coeff_multiplicativeEGF F hn, h, factorial_mul_coeff_multiplicativeEGF G hn]

/-- A multiplicative sequence `F` is multiplicative with `n ↦ n! [Xⁿ] E_F`. -/
theorem IsMultiplicative.isMultiplicativeWith_factorial_mul_coeff (hF : F.IsMultiplicative) :
    F.IsMultiplicativeWith fun n ↦ (n ! : K) * coeff n F.multiplicativeEGF :=
  hF.isMultiplicativeWith.isMultiplicativeWith_iff.2 fun _ hn ↦
    (factorial_mul_coeff_multiplicativeEGF F hn).symm

/-- **Theorem 5.1.11 of Stanley's EC2, first part.** Sending a sequence to its exponential series is
a bijection from the multiplicative sequences onto the power series with constant
coefficient `0`. -/
theorem bijOn_multiplicativeEGF :
    Set.BijOn (multiplicativeEGF (K := K)) {F | F.IsMultiplicative} {P | constantCoeff P = 0} := by
  refine ⟨fun F _ ↦ constantCoeff_multiplicativeEGF F, fun F hF G hG ↦
    (IsMultiplicative.multiplicativeEGF_inj hF hG).1, fun P (hP : constantCoeff P = 0) ↦ ?_⟩
  obtain ⟨F, hF, -⟩ := existsUnique_isMultiplicativeWith fun n ↦ (n ! : K) * coeff n P
  refine ⟨F, hF.isMultiplicative, ?_⟩
  rw [hF.multiplicativeEGF_eq_egf]
  conv_rhs => rw [← P.egf_factorial_mul_coeff]
  rw [egf_inj]
  ext n
  split_ifs with hn
  · rw [hn, coeff_zero_eq_constantCoeff_apply, hP, mul_zero]
  · rfl

end CommSemiring

section CommRing

variable [CommRing K] [Algebra ℚ K] {F G : PartitionIncidence K}

/-- The exponential series of a sequence can be substituted into every power series. -/
theorem hasSubst_multiplicativeEGF (F : PartitionIncidence K) : HasSubst F.multiplicativeEGF :=
  .of_constantCoeff_zero' F.constantCoeff_multiplicativeEGF

/-- **Theorem 5.1.11 of Stanley's EC2, second part.** For multiplicative sequences `F` and `G`, the
exponential series of the convolution `F * G` is the composite `E_G(E_F)`. The order of the factors
is reversed, and the linear coefficients are arbitrary. -/
theorem IsMultiplicative.multiplicativeEGF_mul (hF : F.IsMultiplicative)
    (hG : G.IsMultiplicative) :
    (F * G).multiplicativeEGF = G.multiplicativeEGF.subst F.multiplicativeEGF := by
  have hf := hF.isMultiplicativeWith
  have hg := hG.isMultiplicativeWith
  rw [multiplicativeEGF_def, multiplicativeEGF_def, multiplicativeEGF_def,
    ← egf_sum_finpartition_eq_subst _ (fun n ↦ if n = 0 then 0 else F n ⊥ ⊤) (ite_eq_left rfl),
    egf_inj]
  ext n
  split_ifs with hn
  · -- The only partition of the empty set has no parts, where the coefficient of `E_G` is `0`.
    subst hn
    refine (sum_eq_zero fun π _ ↦ ?_).symm
    rw [Finpartition.parts_eq_empty_iff.2 univ_eq_empty, card_empty, ite_eq_left rfl, zero_mul]
  · have : NeZero n := ⟨hn⟩
    rw [(hf.mul hg).apply_bot_top hn]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [ite_eq_right (π.parts_nonempty univ_nonempty.ne_empty).card_ne_zero]
    exact congrArg _ <| prod_congr rfl fun B hB ↦
      (ite_eq_right (π.nonempty_of_mem_parts hB).card_ne_zero).symm

/-- A multiplicative sequence is invertible under convolution exactly when the linear coefficient of
its exponential series is a unit. -/
theorem IsMultiplicative.isUnit_iff_isUnit_coeff_one_multiplicativeEGF
    (hF : F.IsMultiplicative) :
    IsUnit F ↔ IsUnit (coeff 1 F.multiplicativeEGF) := by
  rw [hF.isMultiplicativeWith.isUnit_iff, coeff_one_multiplicativeEGF]

variable (K) in
/-- **Theorem 5.1.11 of Stanley's EC2, as an isomorphism of monoids.** Sending a sequence `F` to its
exponential series `E_F` is an isomorphism from the monoid of multiplicative sequences under
convolution onto the opposite of the monoid of power series with constant coefficient `0` under
composition. The opposite appears since `E_{F * G} = E_G(E_F)`. -/
noncomputable def multiplicativeEGFEquiv :
    multiplicativeSubmonoid K ≃* (FormalSubstitution K)ᵐᵒᵖ :=
  .ofBijective
    ({  toFun F := .op ⟨F.val.multiplicativeEGF, constantCoeff_multiplicativeEGF _⟩
        map_mul' F G := MulOpposite.unop_injective <| FormalSubstitution.ext <| by
          simpa using (mem_multiplicativeSubmonoid.1 F.property).multiplicativeEGF_mul
            (mem_multiplicativeSubmonoid.1 G.property) } :
      multiplicativeSubmonoid K →ₙ* (FormalSubstitution K)ᵐᵒᵖ)
    ⟨fun F G h ↦ Subtype.ext <|
        ((mem_multiplicativeSubmonoid.1 F.property).multiplicativeEGF_inj
          (mem_multiplicativeSubmonoid.1 G.property)).1 <| congrArg (·.unop.toPowerSeries) h,
      fun P ↦
        let ⟨F, hF, h⟩ := bijOn_multiplicativeEGF.surjOn P.unop.constantCoeff_toPowerSeries
        ⟨⟨F, mem_multiplicativeSubmonoid.2 hF⟩,
          MulOpposite.unop_injective <| FormalSubstitution.ext h⟩⟩

@[simp]
theorem toPowerSeries_unop_multiplicativeEGFEquiv (F : multiplicativeSubmonoid K) :
    (multiplicativeEGFEquiv K F).unop.toPowerSeries = F.val.multiplicativeEGF :=
  (rfl)

@[simp]
theorem multiplicativeEGF_multiplicativeEGFEquiv_symm (P : (FormalSubstitution K)ᵐᵒᵖ) :
    ((multiplicativeEGFEquiv K).symm P).val.multiplicativeEGF = P.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_multiplicativeEGFEquiv, MulEquiv.apply_symm_apply]

/-- The multiplicative sequence with the exponential series `P` is multiplicative with
`n ↦ n! [Xⁿ] P`. -/
theorem isMultiplicativeWith_multiplicativeEGFEquiv_symm (P : (FormalSubstitution K)ᵐᵒᵖ) :
    ((multiplicativeEGFEquiv K).symm P).val.IsMultiplicativeWith
      fun n ↦ (n ! : K) * coeff n P.unop.toPowerSeries := by
  simpa only [multiplicativeEGF_multiplicativeEGFEquiv_symm] using
    (mem_multiplicativeSubmonoid.1
      ((multiplicativeEGFEquiv K).symm P).property).isMultiplicativeWith_factorial_mul_coeff

variable (K) in
/-- The isomorphism `F ↦ E_F` restricted to the units: the group of invertible multiplicative
sequences under convolution is isomorphic to the opposite of the group of formal coordinates, the
power series with constant coefficient `0` and invertible linear coefficient under composition. -/
noncomputable def multiplicativeEGFUnitsEquiv :
    (multiplicativeSubmonoid K)ˣ ≃* (FormalCoordinate K)ᵐᵒᵖ :=
  (Units.mapEquiv (multiplicativeEGFEquiv K)).trans <|
    Units.opEquiv.trans FormalCoordinate.equivUnitsFormalSubstitution.symm.op

@[simp]
theorem toPowerSeries_unop_multiplicativeEGFUnitsEquiv (F : (multiplicativeSubmonoid K)ˣ) :
    (multiplicativeEGFUnitsEquiv K F).unop.toPowerSeries = F.val.val.multiplicativeEGF := by
  simp [multiplicativeEGFUnitsEquiv]

/-- On invertible multiplicative sequences, `multiplicativeEGFUnitsEquiv` agrees with
`multiplicativeEGFEquiv`. -/
@[simp]
theorem toFormalSubstitution_unop_multiplicativeEGFUnitsEquiv (F : (multiplicativeSubmonoid K)ˣ) :
    (multiplicativeEGFUnitsEquiv K F).unop.toFormalSubstitution =
      (multiplicativeEGFEquiv K F.val).unop :=
  FormalSubstitution.ext <| by simp

@[simp]
theorem multiplicativeEGF_multiplicativeEGFUnitsEquiv_symm (φ : (FormalCoordinate K)ᵐᵒᵖ) :
    ((multiplicativeEGFUnitsEquiv K).symm φ).val.val.multiplicativeEGF = φ.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_multiplicativeEGFUnitsEquiv, MulEquiv.apply_symm_apply]

/-- The exponential series of the sequence of Möbius functions is `log (1 + X)`. -/
@[simp]
theorem multiplicativeEGF_mu :
    multiplicativeEGF (fun _ ↦ IncidenceAlgebra.mu K : PartitionIncidence K) = log K := by
  simp only [multiplicativeEGF_def, log_eq_egf, mu_finpartition_bot_top, card_fin]

end CommRing

end TauCeti.PartitionIncidence
