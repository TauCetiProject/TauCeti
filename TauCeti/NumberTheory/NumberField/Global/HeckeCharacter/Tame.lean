/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Weight-zero tame characters of norm-one ideles

For an extension `L / K`, a character of the kernel of the relative idele norm is automorphic if
it is trivial on the principal ideles in that kernel. A weight-zero tame datum at a finite set
`Q` records, in addition, a character of the residue-field units at each place in `Q`, whose
product gives the automorphic character on ideles with integral finite components. Outside `Q`
the residue character is understood to be trivial. On norm-one ideles with trivial finite part the
character is trivial (`NormOneTameCharacter.apply_eq_one_of_toFiniteIdele_eq_one`).

The modulus can be enlarged, `NormOneTameCharacter.extendModulus`, with trivial residue
characters at the new places. Tame data with moduli `Q` and `R` then multiply to a tame datum
with modulus `Q ∪ R`, `NormOneTameCharacter.mulUnion`, whose tame part at every finite place is
the product of the two tame parts. This is the tame part `ω^j ψ` of the character `μ_j⁰ ξ` of a
twisted lift, as in `New.Data.liftTamePart` and `New.Data.hasWeight_liftChar` in
`grh/src/New/Reduction/Data/LevelAndTwists.lean` of lsernau/grh-lean (`72fead1`); the union
modulus follows TauCetiProject/TauCeti#48244 by sqrt-of-2.

For a CM field and its maximal real subfield, a twist uses a set disjoint from its conjugate
and with norm prime to the level. It is an `m`-fold twist if every power with exponent from `1`
through `m`, at the *same* modulus, is nontrivial at each place of the modulus.
Such a permitted modulus can be adjoined to level places disjoint from their conjugates,
preserving disjointness from conjugation. This is the union convention of `New.Data.levelPlaces`
in `grh/src/New/UpperBound/Objects/Rows.lean` of lsernau/grh-lean (`72fead1`).

The conventions are those of `New.Data.TameChar` and `New.Data.MFoldTwist` in
`grh/src/New/Reduction/Data/LevelAndTwists.lean` of lsernau/grh-lean (`72fead1`).
The comparison of nearby powers, `NormOneTameCharacter.residueCharacterAt_zpow_eq_zpow_iff`, is
the local step of `New.Data.isRamifiedRatio_quotientRatio` in
`grh/src/New/Determinant/Chain/Moduli.lean` and of `New.Data.isRamifiedRatio_turnRatio` in
`grh/src/New/Determinant/AuxiliaryForms/Turns.lean` of lsernau/grh-lean (`72fead1`), as adapted
in TauCetiProject/TauCeti#50328 by sqrt-of-2.
-/

public section

open IsDedekindDomain NumberField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A weight-zero tame character of the norm-one ideles, with residue characters specified on
`Q`. A local character at a place of `Q` is allowed to become trivial under taking powers. -/
@[ext]
structure NormOneTameCharacter (Q : Finset (HeightOneSpectrum (𝓞 L))) where
  /-- The continuous character of the kernel of the relative idele norm. -/
  toContinuousMonoidHom : normOneIdeles K L →ₜ* Circle
  /-- The character kills rational norm-one points, i.e. principal ideles in the norm kernel. -/
  apply_principal (x : normOneIdeles K L)
      (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 L) L) : toContinuousMonoidHom x = 1
  /-- The characters of the residue-field units at the places in the fixed modulus. -/
  residueCharacter (w : Q) :
    (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ →* Circle
  /-- On integral ideles, the character is exactly the product of the specified residue
  characters, with no archimedean contribution. -/
  apply_integral (x : normOneIdeles K L)
      (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x.val ∈ integralUnits (𝓞 L) L) :
    toContinuousMonoidHom x = ∏ w : Q, residueCharacter w
      (w.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 L) L x.val, hx⟩)

namespace NormOneTameCharacter

variable {K L} {Q : Finset (HeightOneSpectrum (𝓞 L))}

/-- The tame part at any finite place, extended by the trivial character outside the modulus. -/
noncomputable def residueCharacterAt (ξ : NormOneTameCharacter K L Q)
    (w : HeightOneSpectrum (𝓞 L)) :
    (IsLocalRing.ResidueField (w.adicCompletionIntegers L))ˣ →* Circle := by
  classical
  exact if hw : w ∈ Q then ξ.residueCharacter ⟨w, hw⟩ else 1

/-- Inside the modulus, the tame part is the specified residue character. -/
@[simp] theorem residueCharacterAt_of_mem (ξ : NormOneTameCharacter K L Q)
    {w : HeightOneSpectrum (𝓞 L)} (hw : w ∈ Q) :
    ξ.residueCharacterAt w = ξ.residueCharacter ⟨w, hw⟩ := by
  simp [residueCharacterAt, hw]

/-- Outside the modulus, the tame part is trivial. -/
@[simp] theorem residueCharacterAt_of_notMem (ξ : NormOneTameCharacter K L Q)
    {w : HeightOneSpectrum (𝓞 L)} (hw : w ∉ Q) : ξ.residueCharacterAt w = 1 := by
  simp [residueCharacterAt, hw]

/-- At a norm-one idele with trivial finite part, the character is trivial. -/
theorem apply_eq_one_of_toFiniteIdele_eq_one (ξ : NormOneTameCharacter K L Q)
    (x : normOneIdeles K L) (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x.val = 1) :
    ξ.toContinuousMonoidHom x = 1 := by
  have hx' : IdeleGroup.toFiniteIdele (𝓞 L) L x.val ∈ integralUnits (𝓞 L) L :=
    hx ▸ (integralUnits (𝓞 L) L).one_mem
  rw [ξ.apply_integral x hx']
  simp [show (⟨_, hx'⟩ : integralUnits (𝓞 L) L) = 1 from Subtype.ext hx]

/-- The trivial datum has trivial global and residue characters at every fixed modulus. -/
noncomputable instance : One (NormOneTameCharacter K L Q) where
  one :=
    { toContinuousMonoidHom := 1
      apply_principal := by simp
      residueCharacter := fun _ ↦ 1
      apply_integral := by simp }

/-- The global character of the trivial datum is trivial. -/
@[simp] theorem toContinuousMonoidHom_one :
    (1 : NormOneTameCharacter K L Q).toContinuousMonoidHom = 1 := (rfl)

/-- Each residue character of the trivial datum is trivial. -/
@[simp] theorem residueCharacter_one (w : Q) :
    (1 : NormOneTameCharacter K L Q).residueCharacter w = 1 := (rfl)

/-- Pointwise powers preserve automorphy and the weight-zero tame expansion, keeping the
modulus fixed even if a residue character becomes trivial. -/
noncomputable instance : Pow (NormOneTameCharacter K L Q) ℕ where
  pow ξ n :=
    { toContinuousMonoidHom := ξ.toContinuousMonoidHom ^ n
      apply_principal := by
        intro x hx
        simp [ξ.apply_principal x hx]
      residueCharacter := fun w ↦ ξ.residueCharacter w ^ n
      apply_integral := by
        intro x hx
        simp only [pow_apply, pow_apply, ξ.apply_integral x hx,
          Finset.prod_pow] }

/-- Powers of the datum act by powers on the continuous character. -/
@[simp] theorem toContinuousMonoidHom_pow (ξ : NormOneTameCharacter K L Q) (n : ℕ) :
    (ξ ^ n).toContinuousMonoidHom = ξ.toContinuousMonoidHom ^ n := (rfl)

/-- Powers of the datum act by powers on each residue character. -/
@[simp] theorem residueCharacter_pow (ξ : NormOneTameCharacter K L Q) (n : ℕ) (w : Q) :
    (ξ ^ n).residueCharacter w = ξ.residueCharacter w ^ n := (rfl)

/-- Multiplication at a fixed modulus is pointwise on the global and residue characters. -/
noncomputable instance : Mul (NormOneTameCharacter K L Q) where
  mul ξ ψ :=
    { toContinuousMonoidHom := ξ.toContinuousMonoidHom * ψ.toContinuousMonoidHom
      apply_principal := by
        intro x hx
        simp [ξ.apply_principal x hx, ψ.apply_principal x hx]
      residueCharacter := fun w ↦ ξ.residueCharacter w * ψ.residueCharacter w
      apply_integral := by
        intro x hx
        simp only [mul_apply, mul_apply, ξ.apply_integral x hx,
          ψ.apply_integral x hx, Finset.prod_mul_distrib] }

/-- The global character of a product is the product of the global characters. -/
@[simp] theorem toContinuousMonoidHom_mul (ξ ψ : NormOneTameCharacter K L Q) :
    (ξ * ψ).toContinuousMonoidHom = ξ.toContinuousMonoidHom * ψ.toContinuousMonoidHom := (rfl)

/-- At a place in the fixed modulus, the residue characters multiply pointwise. -/
@[simp] theorem residueCharacter_mul (ξ ψ : NormOneTameCharacter K L Q) (w : Q) :
    (ξ * ψ).residueCharacter w = ξ.residueCharacter w * ψ.residueCharacter w := (rfl)

/-- Tame data at a fixed modulus form a commutative monoid under pointwise multiplication.
The support of the nontrivial residue characters can shrink under multiplication. -/
noncomputable instance : CommMonoid (NormOneTameCharacter K L Q) :=
  Function.Injective.commMonoid (fun ξ ↦ (ξ.toContinuousMonoidHom, ξ.residueCharacter))
    (fun _ _ h ↦ NormOneTameCharacter.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The trivial datum has trivial tame part at every finite place. -/
@[simp] theorem residueCharacterAt_one (w : HeightOneSpectrum (𝓞 L)) :
    (1 : NormOneTameCharacter K L Q).residueCharacterAt w = 1 := by
  by_cases hw : w ∈ Q <;> simp [hw]

/-- Extension by the trivial character commutes with multiplication. -/
@[simp] theorem residueCharacterAt_mul (ξ ψ : NormOneTameCharacter K L Q)
    (w : HeightOneSpectrum (𝓞 L)) :
    (ξ * ψ).residueCharacterAt w = ξ.residueCharacterAt w * ψ.residueCharacterAt w := by
  by_cases hw : w ∈ Q <;> simp [hw]

/-- Extension by the trivial character commutes with taking powers. -/
@[simp] theorem residueCharacterAt_pow (ξ : NormOneTameCharacter K L Q) (n : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) : (ξ ^ n).residueCharacterAt w = ξ.residueCharacterAt w ^ n := by
  by_cases hw : w ∈ Q <;> simp [hw]

/-- On integral ideles, the character is the product of its tame parts over any finite set of
places containing the modulus, as the tame part is trivial off the modulus. -/
theorem apply_integral_of_subset (ξ : NormOneTameCharacter K L Q)
    {S : Finset (HeightOneSpectrum (𝓞 L))} (hQS : Q ⊆ S) (x : normOneIdeles K L)
    (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x.val ∈ integralUnits (𝓞 L) L) :
    ξ.toContinuousMonoidHom x = ∏ w : S, ξ.residueCharacterAt w
      (w.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 L) L x.val, hx⟩) := by
  let u (w : HeightOneSpectrum (𝓞 L)) :=
    w.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 L) L x.val, hx⟩
  have hQ : ∏ w : Q, ξ.residueCharacter w (u w) = ∏ w ∈ Q, ξ.residueCharacterAt w (u w) := by
    rw [← Finset.prod_coe_sort Q]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [ξ.residueCharacterAt_of_mem w.property]
  have hS : ∏ w ∈ Q, ξ.residueCharacterAt w (u w) = ∏ w ∈ S, ξ.residueCharacterAt w (u w) :=
    Finset.prod_subset hQS fun w _ hw ↦ by simp [ξ.residueCharacterAt_of_notMem hw]
  rw [ξ.apply_integral x hx, Finset.prod_coe_sort S fun w ↦ ξ.residueCharacterAt w (u w)]
  exact hQ.trans hS

/-- The same automorphic character, with its modulus enlarged to `S ⊇ Q` and the trivial
residue character at the new places. -/
noncomputable def extendModulus (ξ : NormOneTameCharacter K L Q)
    {S : Finset (HeightOneSpectrum (𝓞 L))} (hQS : Q ⊆ S) : NormOneTameCharacter K L S where
  toContinuousMonoidHom := ξ.toContinuousMonoidHom
  apply_principal := ξ.apply_principal
  residueCharacter w := ξ.residueCharacterAt w
  apply_integral x hx := ξ.apply_integral_of_subset hQS x hx

/-- Enlarging the modulus does not change the automorphic character. -/
@[simp] theorem toContinuousMonoidHom_extendModulus (ξ : NormOneTameCharacter K L Q)
    {S : Finset (HeightOneSpectrum (𝓞 L))} (hQS : Q ⊆ S) :
    (ξ.extendModulus hQS).toContinuousMonoidHom = ξ.toContinuousMonoidHom := (rfl)

/-- The residue characters on the enlarged modulus are the extended tame parts. -/
@[simp] theorem residueCharacter_extendModulus (ξ : NormOneTameCharacter K L Q)
    {S : Finset (HeightOneSpectrum (𝓞 L))} (hQS : Q ⊆ S) (w : S) :
    (ξ.extendModulus hQS).residueCharacter w = ξ.residueCharacterAt w := (rfl)

/-- Enlarging the modulus does not change the tame part at any finite place. -/
@[simp] theorem residueCharacterAt_extendModulus (ξ : NormOneTameCharacter K L Q)
    {S : Finset (HeightOneSpectrum (𝓞 L))} (hQS : Q ⊆ S) (w : HeightOneSpectrum (𝓞 L)) :
    (ξ.extendModulus hQS).residueCharacterAt w = ξ.residueCharacterAt w := by
  by_cases hw : w ∈ S
  · simp [hw]
  · simp [hw, ξ.residueCharacterAt_of_notMem fun h ↦ hw (hQS h)]

open scoped Classical in
/-- The product of tame characters with moduli `Q` and `R`, as a tame character with modulus
`Q ∪ R`. The modulus is the union even if some residue characters cancel. -/
noncomputable def mulUnion {R : Finset (HeightOneSpectrum (𝓞 L))}
    (ξ : NormOneTameCharacter K L Q) (ψ : NormOneTameCharacter K L R) :
    NormOneTameCharacter K L (Q ∪ R) :=
  ξ.extendModulus Finset.subset_union_left * ψ.extendModulus Finset.subset_union_right

open scoped Classical in
/-- The automorphic character of the product is the product of the automorphic characters. -/
@[simp] theorem toContinuousMonoidHom_mulUnion {R : Finset (HeightOneSpectrum (𝓞 L))}
    (ξ : NormOneTameCharacter K L Q) (ψ : NormOneTameCharacter K L R) :
    (ξ.mulUnion ψ).toContinuousMonoidHom = ξ.toContinuousMonoidHom * ψ.toContinuousMonoidHom :=
  (rfl)

open scoped Classical in
/-- On the union modulus, the residue characters of the product are the products of the
extended tame parts. -/
@[simp] theorem residueCharacter_mulUnion {R : Finset (HeightOneSpectrum (𝓞 L))}
    (ξ : NormOneTameCharacter K L Q) (ψ : NormOneTameCharacter K L R) (w : (Q ∪ R : Finset _)) :
    (ξ.mulUnion ψ).residueCharacter w = ξ.residueCharacterAt w * ψ.residueCharacterAt w :=
  (rfl)

open scoped Classical in
/-- The tame part of the product at every finite place is the product of the tame parts. -/
@[simp] theorem residueCharacterAt_mulUnion {R : Finset (HeightOneSpectrum (𝓞 L))}
    (ξ : NormOneTameCharacter K L Q) (ψ : NormOneTameCharacter K L R)
    (w : HeightOneSpectrum (𝓞 L)) :
    (ξ.mulUnion ψ).residueCharacterAt w = ξ.residueCharacterAt w * ψ.residueCharacterAt w := by
  simp [mulUnion]

/-- The order of a residue character is positive, as the residue-field unit group is finite. -/
theorem orderOf_residueCharacter_pos (ξ : NormOneTameCharacter K L Q) (w : Q) :
    0 < orderOf (ξ.residueCharacter w) := by
  refine ((ξ.residueCharacter w).isOfFinOrder_iff_exists_pow_apply_eq_one.2 ?_).orderOf_pos
  refine ⟨Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ,
    Nat.card_pos, fun u ↦ ?_⟩
  rw [← map_pow, pow_card_eq_one', map_one]

/-- Fix a finite place `w`. If `w ∈ Q`, assume that its residue character has order greater than
`N`. Then two integer powers of the residue character at `w` whose exponents differ by at most
`N` agree exactly when the exponents agree or `w ∉ Q`. -/
theorem residueCharacterAt_zpow_eq_zpow_iff (ξ : NormOneTameCharacter K L Q)
    (w : HeightOneSpectrum (𝓞 L)) {N : ℕ}
    (horder : ∀ hw : w ∈ Q, N < orderOf (ξ.residueCharacter ⟨w, hw⟩)) {i j : ℤ}
    (hij : (j - i).natAbs ≤ N) :
    ξ.residueCharacterAt w ^ i = ξ.residueCharacterAt w ^ j ↔ i = j ∨ w ∉ Q := by
  by_cases hw : w ∈ Q
  · simp only [hw, not_true_eq_false, or_false, ξ.residueCharacterAt_of_mem hw]
    exact zpow_eq_zpow_iff_of_natAbs_sub_lt_orderOf (hij.trans_lt (horder hw))
  · simp [hw]

end NormOneTameCharacter

section CM

variable {L} [IsCMField L] {Q : Finset (HeightOneSpectrum (𝓞 L))}

/-- The modulus `Q` is permitted at level `M` if it is disjoint from its complex conjugate and
its norm (the product of the residue-field cardinalities) is prime to `M`. -/
def IsTwistModulus (Q : Finset (HeightOneSpectrum (𝓞 L))) (M : ℕ) : Prop :=
  Disjoint (Q : Set (HeightOneSpectrum (𝓞 L)))
    (IsCMField.complexConj L • (Q : Set (HeightOneSpectrum (𝓞 L)))) ∧
    Nat.Coprime (∏ w ∈ Q, w.asIdeal.absNorm) M

/-- The disjointness and level conditions on a twist modulus. -/
theorem isTwistModulus_iff (M : ℕ) :
    IsTwistModulus Q M ↔
      Disjoint (Q : Set (HeightOneSpectrum (𝓞 L)))
        (IsCMField.complexConj L • (Q : Set (HeightOneSpectrum (𝓞 L)))) ∧
        Nat.Coprime (∏ w ∈ Q, w.asIdeal.absNorm) M := (Iff.rfl)

namespace IsTwistModulus

variable {M : ℕ}

/-- Adding the twist places to a set of level places disjoint from its complex conjugate
preserves disjointness from complex conjugation. -/
theorem disjoint_union_complexConj (hQ : IsTwistModulus Q M)
    {S : Set (HeightOneSpectrum (𝓞 L))} (hS : ∀ w ∈ S, (M : 𝓞 L) ∈ w.asIdeal)
    (hSconj : Disjoint S (IsCMField.complexConj L • S)) :
    Disjoint (S ∪ Q) (IsCMField.complexConj L • (S ∪ Q)) := by
  have hsub (σ : L ≃ₐ[maximalRealSubfield L] L) :
      σ • S ⊆ {w | (M : 𝓞 L) ∈ w.asIdeal} := by
    exact Set.smul_set_subset_iff.mpr fun w hw ↦ by simpa using hS w hw
  obtain ⟨hQconj, hQnorm⟩ := (isTwistModulus_iff M).mp hQ
  have hsep := Q.disjoint_setOf_natCast_mem_of_coprime_prod_absNorm hQnorm
  have hQS := hsep.mono_right (hsub (IsCMField.complexConj L))
  have hSQ : Disjoint S (IsCMField.complexConj L • (Q : Set _)) :=
    Set.disjoint_smul_set_right.mpr (hsep.mono_right (hsub (IsCMField.complexConj L)⁻¹)).symm
  rw [Set.smul_set_union]
  exact Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨hSconj, hSQ⟩, Set.disjoint_union_right.mpr ⟨hQS, hQconj⟩⟩

/-- For a squarefree level ideal whose generator is divisible by `z` times its conjugate,
the primes containing `z` can be combined with the twist places without introducing any
conjugate pair or conjugation-fixed prime. -/
theorem disjoint_union_complexConj_of_mul_dvd_natCast (hQ : IsTwistModulus Q M) (z : 𝓞 L)
    (hz : z * (IsCMField.complexConj L • z) ∣ (M : 𝓞 L))
    (hM : Squarefree (Ideal.span {(M : 𝓞 L)})) :
    Disjoint ({w : HeightOneSpectrum (𝓞 L) | z ∈ w.asIdeal} ∪ (Q : Set _))
      (IsCMField.complexConj L •
        ({w : HeightOneSpectrum (𝓞 L) | z ∈ w.asIdeal} ∪ (Q : Set _))) := by
  refine hQ.disjoint_union_complexConj (fun w hw ↦ ?_) ?_
  · obtain ⟨a, ha⟩ := hz
    rw [ha]
    exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ hw)
  have hsf : Squarefree (Ideal.span {z} * Ideal.span {IsCMField.complexConj L • z}) := by
    rw [Ideal.span_singleton_mul_span_singleton]
    exact hM.squarefree_of_dvd (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr hz)
  refine Set.disjoint_left.mpr fun w hw hconj ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hconj
  have hmap : IsCMField.complexConj L • z ∈ (IsCMField.complexConj L • v).asIdeal := by
    rw [HeightOneSpectrum.asIdeal_smul]
    exact Ideal.smul_mem_pointwise_smul _ _ _ hv
  exact (HeightOneSpectrum.irreducible _).not_isUnit
    (IsRelPrime.of_squarefree_mul hsf (Ideal.dvd_span_singleton.mpr hw)
      (Ideal.dvd_span_singleton.mpr hmap))

end IsTwistModulus

/-- The empty modulus is permitted at every level. -/
@[simp] theorem isTwistModulus_empty (M : ℕ) :
    IsTwistModulus (L := L) ∅ M := by
  simp [isTwistModulus_iff]

namespace NormOneTameCharacter

/-- An `m`-fold twist has permitted modulus and every exponent `1 ≤ n ≤ m` gives a nontrivial
residue character at each place of that modulus. -/
def IsMFoldTwist (ξ : NormOneTameCharacter (maximalRealSubfield L) L Q) (M m : ℕ) : Prop :=
  IsTwistModulus Q M ∧ ∀ w : Q, ∀ n ∈ Finset.Icc 1 m, ξ.residueCharacter w ^ n ≠ 1

/-- A twist is a one-fold twist, so its residue characters are all nontrivial. -/
abbrev IsTwist (ξ : NormOneTameCharacter (maximalRealSubfield L) L Q) (M : ℕ) : Prop :=
  ξ.IsMFoldTwist M 1

/-- An `m`-fold twist has permitted modulus and no residue character becomes trivial under
the indicated powers. -/
theorem isMFoldTwist_iff {ξ : NormOneTameCharacter (maximalRealSubfield L) L Q} {M m : ℕ} :
    ξ.IsMFoldTwist M m ↔
      IsTwistModulus Q M ∧ ∀ w : Q, ∀ n ∈ Finset.Icc 1 m, ξ.residueCharacter w ^ n ≠ 1 :=
  (Iff.rfl)

/-- A twist at level `M` is exactly a tame character having permitted modulus and nontrivial
residue character at every place in the modulus. -/
theorem isTwist_iff {ξ : NormOneTameCharacter (maximalRealSubfield L) L Q} {M : ℕ} :
    ξ.IsTwist M ↔ IsTwistModulus Q M ∧ ∀ w : Q, ξ.residueCharacter w ≠ 1 := by
  simp [isMFoldTwist_iff]

/-- An `m`-fold twist gives a twist at each of its first `m` positive powers. -/
theorem IsMFoldTwist.isTwist_pow {ξ : NormOneTameCharacter (maximalRealSubfield L) L Q} {M m n : ℕ}
    (h : ξ.IsMFoldTwist M m) (hn : n ∈ Finset.Icc 1 m) : (ξ ^ n).IsTwist M := by
  obtain ⟨hQ, hχ⟩ := isMFoldTwist_iff.1 h
  exact isTwist_iff.2 ⟨hQ, fun w ↦ by simpa using hχ w n hn⟩

/-- Conversely, a permitted modulus and twists at each of the first `m` positive powers
suffice for an `m`-fold twist, including when `m = 0`. -/
theorem isMFoldTwist_iff_isTwist_pow {ξ : NormOneTameCharacter (maximalRealSubfield L) L Q}
    {M m : ℕ} : ξ.IsMFoldTwist M m ↔ IsTwistModulus Q M ∧
      ∀ n ∈ Finset.Icc 1 m, (ξ ^ n).IsTwist M := by
  constructor
  · exact fun h ↦ ⟨(isMFoldTwist_iff.1 h).1, fun _ hn ↦ h.isTwist_pow hn⟩
  · rintro ⟨hQ, hpow⟩
    refine isMFoldTwist_iff.2 ⟨hQ, fun w n hn ↦ ?_⟩
    simpa only [residueCharacter_pow] using (isTwist_iff.1 (hpow n hn)).2 w

/-- An `m`-fold twist uses a permitted modulus, and each residue character has order strictly
larger than `m`. -/
theorem isMFoldTwist_iff_orderOf {ξ : NormOneTameCharacter (maximalRealSubfield L) L Q}
    {M m : ℕ} : ξ.IsMFoldTwist M m ↔ IsTwistModulus Q M ∧
      ∀ w : Q, m < orderOf (ξ.residueCharacter w) := by
  rw [isMFoldTwist_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h w
    by_contra! hm
    exact h w _ (Finset.mem_Icc.2 ⟨ξ.orderOf_residueCharacter_pos w, hm⟩) (pow_orderOf_eq_one _)
  · intro h w n hn
    obtain ⟨hn₁, hnm⟩ := Finset.mem_Icc.1 hn
    exact pow_ne_one_of_lt_orderOf (by omega) (hnm.trans_lt (h w))

/-- The trivial character with empty modulus is an `m`-fold twist for every `m` and level. -/
@[simp] theorem isMFoldTwist_one_empty (M m : ℕ) :
    (1 : NormOneTameCharacter (maximalRealSubfield L) L ∅).IsMFoldTwist M m := by
  simp [isMFoldTwist_iff]

end NormOneTameCharacter

end CM

end TauCeti.GlobalNumberFields
