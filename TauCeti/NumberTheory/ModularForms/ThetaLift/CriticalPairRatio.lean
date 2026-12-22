/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Twist
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor

/-!
# Ratios and ratio products of critical pairs

The character of a critical pair `p = (ν, z)` lives on the kernel of the idele norm, and a
weight-zero tame character `ϑ` on the norm-one ideles; both are read as automorphic characters of
`U(1)` (`TauCeti.CriticalPair.automorphicCharacter`,
`TauCeti.GlobalNumberFields.NormOneTameCharacter.automorphicCharacter`). For uniformizers `ϖ`, a
tame character `ϑ` with modulus `T` and `s ∈ ℤ`, the **ratio** of `p` is
`ratio(p, ϑ, s) = |L^{Q ∪ T}(z, (ν ϑ^s)⁻¹)| / |L^Q(z, ν⁻¹)|`, with `Q` the tame support of the
pair, and the **ratio product** `Λ(ν, z; ϑ)` is the product over `y = 1, …, z` of the same
quotient at `y` with `s = 1` (`TauCeti.CriticalPair.ratioProd`).

A function `F` of the `m`-fold twists is a **ramified ratio** if there are a ramified critical
pair `p` and `1 ≤ n ≤ m` with `F ϑ = Λ(ν, z; ϑ^n)` for every twist `ϑ`
(`TauCeti.CriticalPair.IsRamifiedRatio`). A ramified ratio is nonnegative and, for uniformizers
`ϖ`, equals `1` at the trivial twist. A family of twists `θ_ι` indexed by the pairs `ι` of a prime
`ℓ` and an isomorphism `ℂ ≃ PadicAlgCl ℓ` has **small ratios** if its moduli are prime to the
primes of the indices and the inverse ratios at its powers have bounded height
(`TauCeti.CriticalPair.HasSmallRatios`).

## Main definitions and results

* `TauCeti.CriticalPair.ratio` and `TauCeti.CriticalPair.ratioProd`: the ratio and the ratio
  product of a critical pair and a tame character.
* `TauCeti.CriticalPair.ratioProd_one`: the ratio product at the trivial character is `1`.
* `TauCeti.CriticalPair.normOnePartialLValueProd_mul` and `normOnePartialLValueProd_inv_mul`:
  for a tame character `ϑ` whose modulus `T` is disjoint from `Q`,
  `L_*(Q ∪ T, (ν ϑ)^{±1}, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`.
* `TauCeti.CriticalPair.IsRamified.exists_isTameFor_mul_twist`: a ramified pair twisted by an
  `m`-fold twist is tame, from `TauCeti.GlobalNumberFields.NormOneTameCharacter.hasWeightTamePart`.
* `TauCeti.CriticalPair.HasSmallRatios`: a family of twists has small ratios.
* `TauCeti.CriticalPair.IsRamifiedRatio`, with `isRamifiedRatio_iff`, `IsRamifiedRatio.nonneg` and
  `IsRamifiedRatio.apply_one`.

## References

[ShortProof], `TauCetiRoadmap/ShortGRH/DeterminantsOfThetaLiftChains/README.md` §1.1 (b), (c), (e),
(f), §1.2 (c) and §1.3 (a). Adapted from `New.Data.CriticalPair.ratio` and
`New.Data.HasSmallRatios` in `src/New/Determinant/Twist/FitTwists.lean` and from
`New.Data.lRatioProd`, `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`,
`New.Data.IsRamifiedRatio`, `New.Data.IsRamifiedRatio.nonneg` and
`New.Data.IsRamifiedRatio.one` in `src/New/Determinant/Chain/Moduli.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the
partial L-values and the uniformizers are fixed by the data; here the uniformizers are a parameter.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace GlobalNumberFields.NormOneTameCharacter

variable {T : Finset (HeightOneSpectrum (𝓞 E))}

/-- A weight-zero tame character of the norm-one ideles, read as an automorphic character of
`U(1)`. -/
def automorphicCharacter (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter ϑ.toContinuousMonoidHom ϑ.apply_principal

omit [IsCMField E] in
/-- The automorphic character of a tame character takes its values. -/
@[simp]
theorem coe_automorphicCharacter_apply (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (ϑ.automorphicCharacter.val x : ℂ) = ϑ.toContinuousMonoidHom x :=
  coe_circleNormOneAutomorphicCharacter_apply _ _ x

omit [IsCMField E] in
/-- The automorphic character of the trivial tame character is trivial. -/
@[simp]
theorem automorphicCharacter_one :
    (1 : NormOneTameCharacter (maximalRealSubfield E) E T).automorphicCharacter = 1 := by
  ext x
  simp

omit [IsCMField E] in
/-- The automorphic character of a power is the power. -/
@[simp]
theorem automorphicCharacter_pow (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (n : ℕ) : (ϑ ^ n).automorphicCharacter = ϑ.automorphicCharacter ^ n := by
  ext x
  simp

/-- A tame character has weight `0` and tame part its residue characters. -/
theorem hasWeightTamePart (Φ : CMType E) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    Φ.HasWeightTamePart 0 ϑ.residueCharacter ϑ.toContinuousMonoidHom := by
  refine CMType.hasWeightTamePart_iff.2 fun x hx ↦ ?_
  rw [CMType.normOneWeightCharacter_zero, one_apply, one_mul]
  exact ϑ.apply_integral x hx

end GlobalNumberFields.NormOneTameCharacter

namespace CriticalPair

variable {Φ : CMType E} {Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}

/-- The character of a critical pair, read on the norm-one ideles as an automorphic character
of `U(1)`. -/
def automorphicCharacter (p : CriticalPair Φ Q t B) : normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter p.character p.apply_principal

/-- The automorphic character of a critical pair takes the values of its character. -/
@[simp]
theorem coe_automorphicCharacter_apply (p : CriticalPair Φ Q t B)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (p.automorphicCharacter.val x : ℂ) = p.character x :=
  coe_circleNormOneAutomorphicCharacter_apply _ _ x

/-- On norm-one ideles with trivial finite part, the automorphic character of a critical pair is
the product of the powers of the infinite coordinates, read through the default embeddings, with
the exponents of its weight. -/
theorem coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one (p : CriticalPair Φ Q t B)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    (p.automorphicCharacter.val x : ℂ) =
      ∏ w, InfinitePlace.Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^
          Φ.weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) w :=
  CMType.coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one
    p.character_apply_of_toFiniteIdele_eq_one _ x hx

/-- On norm-one ideles with trivial finite part, the automorphic character of a critical pair
twisted by a tame character is that of the pair. -/
theorem coe_automorphicCharacter_mul_apply_of_toFiniteIdele_eq_one (p : CriticalPair Φ Q t B)
    {T : Finset (HeightOneSpectrum (𝓞 E))} (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((p.automorphicCharacter * ϑ.automorphicCharacter).val x : ℂ) =
      ∏ w, InfinitePlace.Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^
          Φ.weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) w := by
  rw [Subgroup.coe_mul, mul_apply, Units.val_mul,
    p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one x hx,
    NormOneTameCharacter.coe_automorphicCharacter_apply,
    NormOneTameCharacter.apply_of_toFiniteIdele_eq_one ϑ x hx, Circle.coe_one, mul_one]

open scoped Classical in
/-- A ramified pair of weight `-c` twisted by an `m`-fold twist `ξ`, `1 ≤ m`, whose modulus is
disjoint from the tame support `Q` of the pair, is tame of weight `-c` for every proper ideal `𝔪`
whose prime divisors are the places of `Q` and of the modulus of `ξ`. -/
theorem IsRamified.exists_isTameFor_mul_twist {p : CriticalPair Φ Q t B} (hp : p.IsRamified)
    {M m : ℕ} (hm : 1 ≤ m) (ξ : MFoldTwist E M m) (hQξ : Disjoint Q ξ.modulus)
    {𝔪 : Ideal (𝓞 E)} (hQ : ∀ v, v ∈ Q ∪ ξ.modulus ↔ 𝔪 ≤ v.asIdeal) (h𝔪 : 𝔪 ≠ ⊤) :
    ∃ χ, Φ.IsTameFor 𝔪 (p.character * ξ.toTameCharacter.toContinuousMonoidHom)
      (fun w ↦ -(p.negWeight w : ℤ)) χ := by
  have hne (v : ξ.modulus) : ξ.toTameCharacter.residueCharacter v ≠ 1 := by
    simpa only [pow_one] using (NormOneTameCharacter.isMFoldTwist_iff.mp ξ.isMFoldTwist).2 v 1
      (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
  simpa only [add_zero] using
    hp.exists_isTameFor_mul (ξ.toTameCharacter.hasWeightTamePart Φ) hne hQξ hQ h𝔪

/-- The weight of a critical pair, read through the default embeddings, is nonzero. -/
theorem weightToDefault_negWeight_ne_zero (p : CriticalPair Φ Q t B) :
    Φ.weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ Φ.weightToDefault.injective]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  intro h
  have h1 := congrFun h w
  have h2 := (p.negWeight_mem_Icc w).1
  have := p.point_pos
  simp only [Pi.zero_apply, neg_eq_zero, Nat.cast_eq_zero] at h1
  omega

variable (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
  {T : Finset (HeightOneSpectrum (𝓞 E))}

/-- The **ratio** `|L^{Q ∪ T}(z, (ν ϑ^s)⁻¹)| / |L^Q(z, ν⁻¹)|` of a critical pair `(ν, z)` with
tame support `Q`, at a tame character `ϑ` of modulus `T` and an integer `s`, for the
uniformizers `ϖ`. -/
def ratio (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (s : ℤ) : ℝ :=
  ‖normOnePartialLValue (p.automorphicCharacter * ϑ.automorphicCharacter ^ s)⁻¹ ϖ (↑Q ∪ ↑T)
      p.point‖ / ‖normOnePartialLValue p.automorphicCharacter⁻¹ ϖ Q p.point‖

/-- The ratio of a critical pair is nonnegative. -/
theorem ratio_nonneg (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (s : ℤ) : 0 ≤ p.ratio ϖ ϑ s :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The **ratio product** `Λ(ν, z; ϑ) = ∏_{y = 1}^{z} |L^{Q ∪ T}(y, (ν ϑ)⁻¹)| / |L^Q(y, ν⁻¹)|`
of a critical pair `(ν, z)` with tame support `Q`, at a tame character `ϑ` of modulus `T`, for
the uniformizers `ϖ`. -/
def ratioProd (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) : ℝ :=
  normOnePartialLRatioProd p.automorphicCharacter ϖ Q ϑ.automorphicCharacter T p.point

/-- The ratio product of a critical pair is nonnegative. -/
theorem ratioProd_nonneg (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) : 0 ≤ p.ratioProd ϖ ϑ :=
  normOnePartialLRatioProd_nonneg _ _ _ _ _ _

/-- The last factor of the ratio product is the ratio at `s = 1`. -/
theorem ratioProd_eq_ratio_mul (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    p.ratioProd ϖ ϑ = p.ratio ϖ ϑ 1 *
      normOnePartialLRatioProd p.automorphicCharacter ϖ Q ϑ.automorphicCharacter T
        (p.point - 1) := by
  obtain ⟨z, hz⟩ : ∃ z, p.point = z + 1 := ⟨p.point - 1, by have := p.point_pos; omega⟩
  rw [ratioProd, ratio, hz, normOnePartialLRatioProd_succ, zpow_one, Nat.add_sub_cancel]

variable {ϖ}

/-- For uniformizers `ϖ`, the ratio product of a critical pair at the trivial character of
modulus `∅` is `1`. -/
theorem ratioProd_one (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) :
    p.ratioProd ϖ (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) = 1 := by
  rw [ratioProd, NormOneTameCharacter.automorphicCharacter_one, Finset.coe_empty]
  exact normOnePartialLRatioProd_one_empty
    (p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one) p.weightToDefault_negWeight_ne_zero
    hϖ Q.finite_toSet p.point

/-- **The L-value product of a twisted pair.** For uniformizers `ϖ`, a critical pair `(ν, z)` with
tame support `Q` and a tame character `ϑ` whose modulus `T` is disjoint from `Q`,
`L_*(Q ∪ T, (ν ϑ)⁻¹, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`. -/
theorem normOnePartialLValueProd_inv_mul
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (hQT : Disjoint Q T) :
    normOnePartialLValueProd (p.automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ (↑Q ∪ ↑T)
        p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ Q p.point *
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ p.point ^ 2 * p.ratioProd ϖ ϑ ^ 2 := by
  rw [normOnePartialLValueProd_union_mul_inv
    p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one p.weightToDefault_negWeight_ne_zero hϖ
    Q.finite_toSet _ T.finite_toSet (Finset.disjoint_coe.2 hQT), finprod_mem_coe_finset, ratioProd]

/-- **The L-value product of a twisted pair.** For uniformizers `ϖ`, a critical pair `(ν, z)` with
tame support `Q` and a tame character `ϑ` whose modulus `T` is disjoint from `Q`,
`L_*(Q ∪ T, ν ϑ, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`. -/
theorem normOnePartialLValueProd_mul
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (hQT : Disjoint Q T) :
    normOnePartialLValueProd (p.automorphicCharacter * ϑ.automorphicCharacter) ϖ (↑Q ∪ ↑T)
        p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ Q p.point *
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ p.point ^ 2 * p.ratioProd ϖ ϑ ^ 2 := by
  rw [← normOnePartialLValueProd_inv
    (p.coe_automorphicCharacter_mul_apply_of_toFiniteIdele_eq_one ϑ)
    p.weightToDefault_negWeight_ne_zero hϖ (Q.finite_toSet.union T.finite_toSet),
    p.normOnePartialLValueProd_inv_mul hϖ ϑ hQT]

end CriticalPair

namespace CriticalPair

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

variable (Φ : CMType L) (Q : Finset (HeightOneSpectrum (𝓞 L))) (t B : ℕ)
  (ϖ : ∀ v : HeightOneSpectrum (𝓞 L), (v.adicCompletion L)ˣ) {M m : ℕ}

/-- A function `F` of the `m`-fold twists is a **ramified ratio** if there are a ramified critical
pair `p` with tame support `Q` and `1 ≤ n ≤ m` with `F ϑ = Λ(ν, z; ϑ^n)` for every twist `ϑ`,
for the uniformizers `ϖ`. -/
def IsRamifiedRatio (F : MFoldTwist L M m → ℝ) : Prop :=
  ∃ p : CriticalPair Φ Q t B, p.IsRamified ∧ ∃ n, 1 ≤ n ∧ n ≤ m ∧
    ∀ ϑ, F ϑ = p.ratioProd ϖ (ϑ.toTameCharacter ^ n)

variable {Φ Q t B ϖ}

/-- The defining formula of `TauCeti.CriticalPair.IsRamifiedRatio`. -/
theorem isRamifiedRatio_iff {F : MFoldTwist L M m → ℝ} :
    IsRamifiedRatio Φ Q t B ϖ F ↔ ∃ p : CriticalPair Φ Q t B, p.IsRamified ∧ ∃ n, 1 ≤ n ∧ n ≤ m ∧
      ∀ ϑ, F ϑ = p.ratioProd ϖ (ϑ.toTameCharacter ^ n) :=
  Iff.rfl

/-- A ramified ratio is nonnegative. -/
theorem IsRamifiedRatio.nonneg {F : MFoldTwist L M m → ℝ} (hF : IsRamifiedRatio Φ Q t B ϖ F)
    (ϑ : MFoldTwist L M m) : 0 ≤ F ϑ := by
  obtain ⟨p, -, n, -, -, h⟩ := hF
  exact (h ϑ).symm ▸ p.ratioProd_nonneg ϖ _

/-- For uniformizers `ϖ`, a ramified ratio is `1` at the trivial twist. -/
theorem IsRamifiedRatio.apply_one
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion L) = WithZero.exp (-1))
    {F : MFoldTwist L M m → ℝ} (hF : IsRamifiedRatio Φ Q t B ϖ F) : F 1 = 1 := by
  obtain ⟨p, -, n, -, -, h⟩ := hF
  rw [h, MFoldTwist.toTameCharacter_one, one_pow]
  exact p.ratioProd_one hϖ

variable (Φ Q t B ϖ) in
/-- A family `θ` of `m`-fold twists, one for each pair `ι` of a prime `ℓ` and an isomorphism
`ℂ ≃ PadicAlgCl ℓ`, has **small ratios** of height at most `c` if the modulus of `θ ι` is prime
to `ℓ` and, for `1 ≤ j ≤ m`, every ramified critical pair `p` and `s = ±1`, the inverse ratios
`ι ↦ ratio(p, θ_ι ^ j, s)⁻¹` form a family of height at most `c`. -/
structure HasSmallRatios (c : ℝ) (θ : PrimePadicIso → MFoldTwist L M m) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime of `ι`. -/
  allowedAt (ι : PrimePadicIso) : (θ ι).AllowedAt ι.prime
  /-- The inverse ratios at the powers of the twists have height at most `c`. -/
  heightLe {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (p : CriticalPair Φ Q t B) (hp : p.IsRamified)
    (s : ℤˣ) :
    PrimePadicIso.HeightLe (fun ι ↦ (((p.ratio ϖ ((θ ι).toTameCharacter ^ j) s)⁻¹ : ℝ) : ℂ)) c

end CriticalPair

end TauCeti
