/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Existence
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute

/-!
# The scaled Hecke operators of a marked set

Let `D` be admissible data, `p` a prime, `ι` a `p`-adic embedding of `ℂ` and `Λ` a marked set of
primes of the host `E` (`TauCeti.OneSidedBound.AdmissibleData.IsMarked`). Every `𝔩 ∈ Λ` is split,
since `Λ` contains no conjugate of its members. Let `ρ` be a representation of the finite adelic
unitary group `G_f` of rank `n` over `E`, and `K` a level that contains the subgroup
`K_𝔩 = ι_𝔩(GL_n(𝒪_𝔩))` and is integral at `𝔩` and `conj 𝔩` for every `𝔩 ∈ Λ`. Then the vectors of
level `K` are spherical at every `𝔩 ∈ Λ`, and the split Hecke operator `T_{𝔩,𝔯(p)}`
(`Representation.splitHeckeOperator`, with `𝔯(p) = D.ceilLogLifts p`) preserves them.

Given exponents `A_𝔩`, the *scaled Hecke operator* is `Y_𝔩 = p ^ A_𝔩 • T_{𝔩,𝔯(p)}` on the vectors of
level `K`. The operators `Y_𝔩` commute with each other, so their product `Y_Λ = ∏_{𝔩 ∈ Λ} Y_𝔩` is
well defined; it agrees with the product of the list of the `Y_𝔩` in any order. In the
application, `A_𝔩 = a · #{τ ∈ Φ_a : w_τ = 𝔩}` and `K` is the level of the source forms.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.heckeOperator`: `T_{𝔩,𝔯(p)}` on vectors of
  level `K`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeOperator`: `Y_𝔩 = p ^ A_𝔩 • T_{𝔩,𝔯(p)}`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeProduct`: `Y_Λ = ∏_{𝔩 ∈ Λ} Y_𝔩`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sourceScaledHeckeOperator`: the scaled Hecke
  operator `Y_𝔩 = p ^ A_𝔩 • T_{𝔩,𝔯(p)}` on `D.sourceForms`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.commute_scaledHeckeOperator`: the `Y_𝔩` commute.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.scaledHeckeProduct_eq_list_prod`: `Y_Λ` is the
  product of the list of the `Y_𝔩` along any enumeration of `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.coe_sourceScaledHeckeOperator_apply`: value of
  `sourceScaledHeckeOperator` on a source form.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.commute_sourceScaledHeckeOperator`: the scaled
  Hecke operators at members of `Λ` commute on `D.sourceForms`.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean`, declarations `New.Data.IsMarked.isSplit`
and `New.Data.IsMarked.scaledHeckeOperator`. There the operator acts on the source forms and the
product is the list product along `Λ.attach.toList`; here the level `K` is a hypothesis and the
product is an unordered `Finset.noncommProd`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti.finiteAdelicUnitaryGroup Representation
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

variable {n : ℕ} {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
  {ρ : Representation R (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)) W}
  {K : Subgroup (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))}

variable (ρ)

/-- The Hecke operator `T_{l,𝔯(p)}` at a member `l` of a marked set, on the vectors of a level
`K` that contains `K_l` and is integral at `l` and `conj l` for every `l ∈ Λ`. -/
def IsMarked.heckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l : Λ) :
    Module.End R (Representation.weightSpace (ρ.comp K.subtype) 1) :=
  ρ.splitHeckeOperatorRestrict _ (hK l l.property) (hK' l l.property) (D.ceilLogLifts p)

/-- The scaled Hecke operator `Y_l = p ^ A_l • T_{l,𝔯(p)}` at a member `l` of a marked set, on
the vectors of level `K`. -/
def IsMarked.scaledHeckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    Module.End R (Representation.weightSpace (ρ.comp K.subtype) 1) :=
  (p : R) ^ A l • h.heckeOperator ρ hK hK' l

variable {ρ}

/-- `Y_l` is `p ^ A_l` times `T_{l,𝔯(p)}` on the vectors of level `K`. -/
theorem IsMarked.scaledHeckeOperator_eq (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    h.scaledHeckeOperator ρ hK hK' A l = (p : R) ^ A l • h.heckeOperator ρ hK hK' l :=
  (rfl)

/-- `T_{l,𝔯(p)}` on a vector of level `K` is the split Hecke operator
`Representation.splitHeckeOperator`. -/
@[simp]
theorem IsMarked.coe_heckeOperator_apply (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l : Λ)
    (v : Representation.weightSpace (ρ.comp K.subtype) 1) :
    (h.heckeOperator ρ hK hK' l v : W) =
      ρ.splitHeckeOperator l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) v :=
  coe_splitHeckeOperatorRestrict_apply _ _ _ _ v

/-- `Y_l` on a vector of level `K` is `p ^ A_l` times the split Hecke operator
`Representation.splitHeckeOperator`. -/
@[simp]
theorem IsMarked.coe_scaledHeckeOperator_apply (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ)
    (v : Representation.weightSpace (ρ.comp K.subtype) 1) :
    (h.scaledHeckeOperator ρ hK hK' A l v : W) =
      (p : R) ^ A l •
        ρ.splitHeckeOperator l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) v := by
  simp [scaledHeckeOperator_eq]

/-- The Hecke operators at the members of a marked set commute on the vectors of level `K`. -/
theorem IsMarked.commute_heckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace}) (l u : Λ) :
    Commute (h.heckeOperator ρ hK hK' l) (h.heckeOperator ρ hK hK' u) :=
  commute_splitHeckeOperatorRestrict _ _ _ _ _ _ _ _

/-- The scaled Hecke operators at the members of a marked set commute. -/
theorem IsMarked.commute_scaledHeckeOperator (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l u : Λ) :
    Commute (h.scaledHeckeOperator ρ hK hK' A l) (h.scaledHeckeOperator ρ hK hK' A u) :=
  ((h.commute_heckeOperator hK hK' l u).smul_left _).smul_right _

variable (ρ) in
/-- The product `Y_Λ = ∏_{l ∈ Λ} p ^ A_l • T_{l,𝔯(p)}` of the scaled Hecke operators of a marked
set, on the vectors of level `K`. The factors commute (`IsMarked.commute_scaledHeckeOperator`), so
the product does not depend on an order of `Λ`. -/
def IsMarked.scaledHeckeProduct (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) :
    Module.End R (Representation.weightSpace (ρ.comp K.subtype) 1) :=
  Λ.attach.noncommProd (h.scaledHeckeOperator ρ hK hK' A)
    fun l _ u _ _ ↦ h.commute_scaledHeckeOperator hK hK' A l u

/-- `Y_Λ` is the product of the list of the scaled Hecke operators along any enumeration `L` of
`Λ` without repetitions. -/
theorem IsMarked.scaledHeckeProduct_eq_list_prod (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) {L : List Λ} (hL : L.Nodup)
    (hmem : ∀ l, l ∈ L) :
    h.scaledHeckeProduct ρ hK hK' A = (L.map (h.scaledHeckeOperator ρ hK hK' A)).prod := by
  classical
  have hLΛ : L.toFinset = Λ.attach := Finset.ext fun l ↦ by simp [hmem]
  exact (Finset.noncommProd_congr hLΛ.symm (fun _ _ ↦ rfl) _).trans
    (Finset.noncommProd_toFinset _ _ _ hL)

/-- The scaled Hecke operator at each member of a marked set commutes with `Y_Λ`. -/
theorem IsMarked.commute_scaledHeckeProduct (h : D.IsMarked p ι Λ)
    (hK : ∀ l (hl : l ∈ Λ), sphericalSubgroup _ (Fin n) l (h.conjPlace_ne hl) ≤ K)
    (hK' : ∀ l ∈ Λ, K ≤ integralOn _ (Fin n) {l, l.conjPlace})
    (A : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → ℕ) (l : Λ) :
    Commute (h.scaledHeckeOperator ρ hK hK' A l) (h.scaledHeckeProduct ρ hK hK' A) :=
  Finset.noncommProd_commute _ _ _ _ fun u _ ↦ h.commute_scaledHeckeOperator hK hK' A l u

section SourceHeckeOperator

open TauCeti.DualWeylModule

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

private theorem sourceForms_eq_weightSpace :
    D.sourceForms =
      Representation.weightSpace ((coind (X₀).finiteRationalEmbedding
        ((X₀).coefficientRep D.sourceWeightRep)).comp D.sourceLevel.subtype) 1 :=
  (X₀).algebraicModularFormsOfLevel_one_of_isOpen D.sourceWeightRep
    D.isUnitaryLevel_sourceLevel.isOpen

/-- The scaled Hecke operator `Y_l = p ^ A_l • T_{l, 𝔯(p)}` at a marked prime `l ∈ Λ`, acting on
`D.sourceForms`. -/
def IsMarked.sourceScaledHeckeOperator (h : D.IsMarked p ι Λ) (l : Λ) :
    Module.End ℂ D.sourceForms :=
  (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace).symm.conj <|
    h.scaledHeckeOperator
      (coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep))
      (fun _ hu ↦ h.sphericalSubgroup_le_sourceLevel hu)
      (fun _ _ ↦ D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
        (integralAdelicUnitaryGroup_le_integralOn _))
      (D.heckeScalingExponent p ι) l

/-- On a source form `φ`, `Y_l φ` is `p ^ A_l • T_{l, 𝔯(p)} φ`. -/
@[simp]
theorem IsMarked.coe_sourceScaledHeckeOperator_apply (h : D.IsMarked p ι Λ) (l : Λ)
    (φ : D.sourceForms) :
    (h.sourceScaledHeckeOperator l φ : coindV (X₀).finiteRationalEmbedding
        ((X₀).coefficientRep D.sourceWeightRep)) =
      (p : ℂ) ^ D.heckeScalingExponent p ι l •
        (coind (X₀).finiteRationalEmbedding
          ((X₀).coefficientRep D.sourceWeightRep)).splitHeckeOperator
          l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) φ := by
  dsimp only [sourceScaledHeckeOperator, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  exact h.coe_scaledHeckeOperator_apply _ _ _ l
    (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace φ)

/-- The scaled Hecke operators at members of a marked set commute on `D.sourceForms`. -/
theorem IsMarked.commute_sourceScaledHeckeOperator (h : D.IsMarked p ι Λ) (l u : Λ) :
    Commute (h.sourceScaledHeckeOperator l) (h.sourceScaledHeckeOperator u) := by
  have hc := h.commute_scaledHeckeOperator
    (ρ := coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep))
    (fun _ hu ↦ h.sphericalSubgroup_le_sourceLevel hu)
    (fun _ _ ↦ D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (integralAdelicUnitaryGroup_le_integralOn _))
    (D.heckeScalingExponent p ι) l u
  exact hc.map (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace).symm.conjRingEquiv

end SourceHeckeOperator

end TauCeti.OneSidedBound.AdmissibleData
