/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Prolongation
public import TauCeti.NumberTheory.GaloisRepresentation.ResidualHypotheses
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RingEquiv
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.TateModule
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.VariableChange
import TauCeti.LinearAlgebra.End.SquareZero
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic

/-!
# The Tate module at a prime of multiplicative reduction

Let `K` be a nonarchimedean local field, with inertia group `I_K`, and let `ℓ` be a prime different
from its residue characteristic. If an elliptic curve `E` over `K` has multiplicative reduction,
split or not, then `I_K` acts on `T_ℓ E` by unipotents: `(σ - 1) ^ 2 = 0` for every `σ ∈ I_K`. In
the split case `E` is a Tate curve. In the nonsplit case a twist of `E` by an unramified quadratic
character is a Tate curve, and the twist does not change the action of inertia. No assumption is
made on the characteristic of `K` or of its residue field.

Now let `E` be defined over a subfield `F` of `K`, such as a number field with completion `K`, and
fix an embedding of algebraic closures, through which `I_K` acts on `T_ℓ E = lim E[ℓ ^ n](Fᵃˡᵍ)`.
If moreover the image of `I_K` moves some point of `E[ℓ]`, that is if `E[ℓ]` is ramified at the
place `K` of `F`, then some `σ` in the image of `I_K` acts on `T_ℓ E` by a unipotent that is
nontrivial modulo `ℓ`, so that its coinvariants `T_ℓ E / (σ - 1) T_ℓ E` are free of rank one over
`ℤ_ℓ`. As `ℓ`-power roots of unity are unramified over `K`, this `σ` fixes all of them. So the image
condition (Im) on `T_ℓ E`, a hypothesis of Euler-system arguments, follows from a condition on the
finite module `E[ℓ]` at one prime. For instance the curve 11a1 satisfies it at
`ℓ = 7`, through the inertia group at `11`.

The ramification of `E[ℓ]` cannot be omitted: a unipotent `1 + ℓ N` with `N ^ 2 = 0` and `N` nonzero
modulo `ℓ` has coinvariants isomorphic to `ℤ_ℓ ⊕ ℤ/ℓ`.

## Main results

* `WeierstrassCurve.tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_hasMultiplicativeReduction`
  says that inertia acts unipotently on `T_ℓ E` at multiplicative reduction.
* `WeierstrassCurve.tateModuleGaloisRepresentation_mapOfProlongation_sub_one_sq_eq_zero`: the same
  for the action of the local inertia group on the Tate module of a curve over a subfield.
* `WeierstrassCurve.hasRankOneImage_map_inertiaSubgroup_of_hasMultiplicativeReduction`: if moreover
  `E[ℓ]` is ramified, the image of inertia contains an element with free rank-one coinvariants.
* `WeierstrassCurve.hasRankOneImage_ker_localCyclotomicCharacter_of_hasMultiplicativeReduction`:
  the image condition (Im) for `T_ℓ E`.
* `WeierstrassCurve.hasRankOneImage_rat_of_hasMultiplicativeReduction`: the image condition for an
  elliptic curve over `ℚ` with a prime `q ≠ p` of multiplicative reduction at which `E[p]` is
  ramified.

## References

* C. Skinner, *Multiplicative reduction and the cyclotomic main conjecture for GL₂*,
  [arXiv:1407.1093](https://arxiv.org/abs/1407.1093), §2.5.
* O. Fouquet and X. Wan, *The Iwasawa main conjecture for universal families of modular motives*,
  [arXiv:2107.13726](https://arxiv.org/abs/2107.13726), proof of Lemma 3.13.
* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures for GL₂*,
  [arXiv:2405.00270](https://arxiv.org/abs/2405.00270), Theorem 1.1.2.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, V.5 and V.6.
-/

public section

noncomputable section

open TauCeti ValuativeRel Module Field.absoluteGaloisGroup
open scoped WeierstrassCurve

namespace WeierstrassCurve

/-! ### Over a local field -/

section Local

/-- Inertia acts unipotently at split multiplicative reduction, by comparison with the Tate
curve, whose construction uses a norm on `K`. -/
private theorem sub_one_sq_eq_zero_of_split_of_normedField {K : Type*} [NormedField K]
    [IsUltrametricDist K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [DecidableEq (AlgebraicClosure K)] {E : WeierstrassCurve K} [E.IsElliptic] {ℓ : ℕ}
    [Fact ℓ.Prime] (hE : (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    (E.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  obtain ⟨C, hC⟩ := E.exists_smul_eq_minimal 𝒪[K]
  obtain ⟨⟨q, hq⟩, ⟨D, hD⟩, -⟩ :=
    existsUnique_smul_eq_tateCurveAt_valuation_integer (E.minimal 𝒪[K])
  have hEq : (D * C) • E = tateCurveAt q hq := by rw [mul_smul, hC, hD]
  let e := E.tateModuleVariableChangeRepresentationEquiv (AlgebraicClosure K) (D * C) ℓ
  refine (End.sub_one_sq_eq_zero_congr_iff e.toLinearEquiv (e.isIntertwining' σ)).mp ?_
  rw [hEq]
  exact tateModuleGaloisRepresentation_tateCurveAt_sub_one_sq_eq_zero_of_mem_inertiaSubgroup
    q hq ℓ hℓ hσ

variable {K : Type*} [Field K] [ValuativeRel K] [τ : TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)] {E : WeierstrassCurve K}
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- Inertia acts unipotently at split multiplicative reduction, by the previous theorem for the
normalized absolute value of `K`. -/
private theorem sub_one_sq_eq_zero_of_split [E.IsElliptic]
    (hE : (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    (E.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  -- The topology of the normalized absolute value is the given one only propositionally.
  have key (t : TopologicalSpace K) (ht : t = τ) :
      ∃ _ : @IsNonarchimedeanLocalField K _ _ t, σ ∈ @inertiaSubgroup K _ _ t _ := by
    subst ht
    exact ⟨inferInstance, hσ⟩
  obtain ⟨_, hσ'⟩ := key _ (normalizedNormedField_topology_eq K)
  let _ := normalizedNormedField K
  have := normalizedNormedField_isUltrametricDist K
  exact sub_one_sq_eq_zero_of_split_of_normedField hE hℓ hσ'

/-- **Inertia acts unipotently at multiplicative reduction.** Let `E` be an elliptic curve over a
nonarchimedean local field `K` whose minimal equation has multiplicative reduction, split or not,
and let `ℓ` be a prime different from the residue characteristic. Then every `σ` in the inertia
group of `K` satisfies `(σ - 1) ^ 2 = 0` on `T_ℓ E`. -/
theorem tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_hasMultiplicativeReduction
    [E.IsElliptic] (hE : (E.minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    (E.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 := by
  by_cases hs : (E.minimal 𝒪[K]).HasSplitMultiplicativeReduction 𝒪[K]
  · exact sub_one_sq_eq_zero_of_split hs hℓ hσ
  -- The unramified quadratic twist has split reduction and the same inertia representation.
  let L := unramifiedExtension K (AlgebraicClosure K) 2
  have : Algebra.IsQuadraticExtension K L :=
    { finrank_eq_two' := finrank_unramifiedExtension two_ne_zero }
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have : IsUnramified K L := isUnramified_unramifiedExtension
  let e := (E.minimal 𝒪[K]).quadraticTwistTateModuleInertiaEquiv L ℓ
  have hmin : ((E.minimal 𝒪[K]).tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0 :=
    (End.sub_one_sq_eq_zero_congr_iff e.toLinearEquiv (e.isIntertwining' ⟨σ, hσ⟩)).mp <|
      sub_one_sq_eq_zero_of_split
        (hasSplitMultiplicativeReduction_minimal_quadraticTwist_of_isUnramified hs L) hℓ hσ
  obtain ⟨C, hC⟩ := E.exists_smul_eq_minimal 𝒪[K]
  rw [← hC] at hmin
  let e' := E.tateModuleVariableChangeRepresentationEquiv (AlgebraicClosure K) C ℓ
  exact (End.sub_one_sq_eq_zero_congr_iff e'.toLinearEquiv (e'.isIntertwining' σ)).mp hmin

end Local

/-! ### Over a subfield of a local field -/

section Global

variable {F K : Type*} [Field F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra F K] [DecidableEq (AlgebraicClosure F)]
  {E : WeierstrassCurve F} [E.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
  (e : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)

/-- **Inertia at a place of multiplicative reduction acts unipotently on the global Tate module.**
Let `E` be an elliptic curve over a subfield `F` of a nonarchimedean local field `K`, with
multiplicative reduction over `K`, and let `ℓ` be a prime different from the residue
characteristic of `K`. Then the restriction to `Fᵃˡᵍ`, along any embedding `e : Fᵃˡᵍ → Kᵃˡᵍ`, of an
element `σ` of the inertia group of `K` satisfies `(σ - 1) ^ 2 = 0` on `T_ℓ E`. -/
theorem tateModuleGaloisRepresentation_mapOfProlongation_sub_one_sq_eq_zero
    (hE : ((E⁄K).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ inertiaSubgroup K) :
    (E.tateModuleGaloisRepresentation ℓ (toAlgEquiv (mapOfProlongation e σ)) - 1) ^ 2 = 0 := by
  classical
  have hℓF := natCast_ne_zero_of_algebra_of_coprime_ringChar F hℓ
  let e' := E.tateModuleBaseChangeEquiv K e hℓF
  have he' (x) : e' x = E.tateModuleBaseChange K e ℓ x := tateModuleBaseChangeEquiv_apply ..
  refine (End.sub_one_sq_eq_zero_congr_iff e' (LinearMap.ext fun x ↦ ?_)).mpr
    (tateModuleGaloisRepresentation_sub_one_sq_eq_zero_of_hasMultiplicativeReduction hE hℓ hσ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he', he']
  exact E.tateModuleBaseChange_tateModuleGaloisRepresentation K ℓ (mapOfProlongation_commutes e σ) x

/-- **Ramified multiplicative inertia has an element with rank-one coinvariants.** Let `E` be an
elliptic curve over a subfield `F` of a nonarchimedean local field `K`, with multiplicative
reduction over `K`, and let `ℓ` be a prime different from the residue characteristic of `K`. If the
inertia group of `K` moves a point of `E[ℓ]`, then some element of its image in `Gal(Fᵃˡᵍ/F)` acts
on `T_ℓ E` with free rank-one coinvariants. -/
theorem hasRankOneImage_map_inertiaSubgroup_of_hasMultiplicativeReduction
    (hE : ((E⁄K).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    (hram : ∃ σ ∈ inertiaSubgroup K, ∃ P : (E⁄(AlgebraicClosure F)).toAffine.Point, ℓ • P = 0 ∧
      Affine.Point.map (toAlgEquiv (mapOfProlongation e σ)).toAlgHom P ≠ P) :
    (E.tateModuleGaloisRepresentation ℓ).HasRankOneImage
      ((inertiaSubgroup K).map (mapOfProlongation e).toMonoidHom) := by
  have hℓF : (ℓ : AlgebraicClosure F) ≠ 0 := by
    simpa only [map_natCast] using
      (map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr
        (natCast_ne_zero_of_algebra_of_coprime_ringChar F hℓ)
  have := (E⁄(AlgebraicClosure F)).free_tateModule hℓF
  refine Representation.hasRankOneImage_of_unipotent le_rfl
    ((E⁄(AlgebraicClosure F)).finrank_tateModule hℓF) ?_ ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    exact tateModuleGaloisRepresentation_mapOfProlongation_sub_one_sq_eq_zero e hE hℓ hσ
  · obtain ⟨σ, hσ, P, hP, hne⟩ := hram
    refine ⟨_, ⟨σ, hσ, rfl⟩, fun hle ↦ hne ?_⟩
    exact (range_tateModuleGaloisRepresentation_sub_one_le_iff hℓF).mp hle P hP

/-- **A ramified multiplicative place gives the image condition (Im).** Let `E` be an elliptic
curve over a subfield `F` of a nonarchimedean local field `K`, with multiplicative reduction over
`K`, and let `ℓ` be a prime different from the residue characteristic of `K`. If the inertia group
of `K` moves a point of `E[ℓ]`, then some element of `Gal(Fᵃˡᵍ/F)` fixing all `ℓ`-power roots of
unity acts on `T_ℓ E` with free rank-one coinvariants. -/
theorem hasRankOneImage_ker_localCyclotomicCharacter_of_hasMultiplicativeReduction
    (hE : ((E⁄K).minimal 𝒪[K]).HasMultiplicativeReduction 𝒪[K])
    (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
    (hram : ∃ σ ∈ inertiaSubgroup K, ∃ P : (E⁄(AlgebraicClosure F)).toAffine.Point, ℓ • P = 0 ∧
      Affine.Point.map (toAlgEquiv (mapOfProlongation e σ)).toAlgHom P ≠ P) :
    (E.tateModuleGaloisRepresentation ℓ).HasRankOneImage (localCyclotomicCharacter ℓ F).ker := by
  refine (hasRankOneImage_map_inertiaSubgroup_of_hasMultiplicativeReduction e hE hℓ hram).mono ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact (localCyclotomicCharacter_mapOfProlongation ℓ F e σ).trans
    (localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ hσ)

end Global

/-- **A ramified multiplicative prime gives the image condition (Im) over `ℚ`.** Let `E` be an
elliptic curve over `ℚ` and let `p ≠ q` be primes such that `E` has multiplicative reduction at `q`.
If the inertia group at `q` moves a point of `E[p]`, that is if the residual representation `E[p]`
is ramified at `q`, then some element of the absolute Galois group of `ℚ` fixing all `p`-power roots
of unity acts on `T_p E` with free rank-one coinvariants. -/
theorem hasRankOneImage_rat_of_hasMultiplicativeReduction
    [DecidableEq (AlgebraicClosure ℚ)] (E : WeierstrassCurve ℚ) [E.IsElliptic] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hE : ((E⁄ℚ_[q]).minimal ℤ_[q]).HasMultiplicativeReduction ℤ_[q])
    (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q])
    (hram : ∃ σ ∈ inertiaSubgroup ℚ_[q], ∃ P : (E⁄(AlgebraicClosure ℚ)).toAffine.Point,
      p • P = 0 ∧ Affine.Point.map (toAlgEquiv (mapOfProlongation e σ)).toAlgHom P ≠ P) :
    (E.tateModuleGaloisRepresentation p).HasRankOneImage (localCyclotomicCharacter p ℚ).ker := by
  refine hasRankOneImage_ker_localCyclotomicCharacter_of_hasMultiplicativeReduction e ?_ ?_ hram
  · exact (hasMultiplicativeReduction_minimal_congr (Padic.integerRingEquiv q).symm
      (fun x ↦ Padic.coe_integerRingEquiv_symm_apply q x) (E⁄ℚ_[q])).mp hE
  · rw [Padic.ringChar_residueField]
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hpq

end WeierstrassCurve
