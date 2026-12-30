/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Twist
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor

/-!
# Ratios and ratio products of critical pairs

The character of a critical pair `p = (ν, z)` lives on the kernel of the idele norm; it is read as
an automorphic character of `U(1)` (`TauCeti.CriticalPair.automorphicCharacter`), as are
weight-zero tame characters `ϑ`
(`TauCeti.GlobalNumberFields.NormOneTameCharacter.automorphicCharacter`). For uniformizers `ϖ`, a
tame character `ϑ` with modulus `T` and `s ∈ ℤ`, the **ratio** of `p` is
`ratio(p, ϑ, s) = |L^{Q ∪ T}(z, (ν ϑ^s)⁻¹)| / |L^Q(z, ν⁻¹)|`, with `Q` the tame support of the
pair, and the **ratio product** `Λ(ν, z; ϑ)` is the product over `y = 1, …, z` of the same
quotient at `y` with `s = 1` (`TauCeti.CriticalPair.ratioProd`).

A function `F` of the `m`-fold twists is a **ramified ratio** if there are a ramified critical
pair `p` and `1 ≤ n ≤ m` with `F ϑ = Λ(ν, z; ϑ^n)` for every twist `ϑ`
(`TauCeti.CriticalPair.IsRamifiedRatio`). A ramified ratio is nonnegative and, for uniformizers
`ϖ`, equals `1` at the trivial twist.

## Main definitions and results

* `TauCeti.CriticalPair.ratio` and `TauCeti.CriticalPair.ratioProd`: the ratio and the ratio
  product of a critical pair and a tame character.
* `TauCeti.CriticalPair.normOnePartialLRatioProd_zpow_eq_prod_ratio` and
  `ratioProd_eq_prod_ratio`: the ratio product of `(ν, z)` at `ϑ ^ σ` is the product of the
  ratios at `ϑ` and `σ` of the pairs `(ν, y)`, `1 ≤ y ≤ z`.
* `TauCeti.CriticalPair.ratioProd_one`: the ratio product at the trivial character is `1`.
* `TauCeti.CriticalPair.ratio_pos`, `TauCeti.CriticalPair.ratio_ne_zero`: for uniformizers, the
  ratio is positive, so nonzero.
* `TauCeti.CriticalPair.normOnePartialLValueProd_union_mul` and
  `normOnePartialLValueProd_union_mul_inv`: for a tame character `ϑ` whose modulus `T` is
  disjoint from `Q`, `L_*(Q ∪ T, (ν ϑ)^{±1}, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`,
  the pair case of `TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd_union_mul`
  and `normOnePartialLValueProd_union_mul_inv`.
* `TauCeti.CriticalPair.IsRamified.exists_isTameFor_mul_twist`: a ramified pair twisted by an
  `m`-fold twist is tame, from `TauCeti.GlobalNumberFields.NormOneTameCharacter.hasWeightTamePart`.
* `TauCeti.CriticalPair.IsRamifiedRatio`, with `isRamifiedRatio_iff`, `IsRamifiedRatio.nonneg` and
  `IsRamifiedRatio.apply_one`.

## References

Adapted from `New.Data.CriticalPair.ratio` in `src/New/Determinant/Twist/FitTwists.lean` and from
`New.Data.lRatioProd`, `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`,
`New.Data.IsRamifiedRatio`, `New.Data.IsRamifiedRatio.nonneg` and
`New.Data.IsRamifiedRatio.one` in `src/New/Determinant/Chain/Moduli.lean`, and
`New.Data.CriticalPair.ratio_ne_zero` in `src/New/OneLift/HeckeValues/TwistedRatio.lean`, of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the
partial L-values and the uniformizers are fixed by the data; here the uniformizers are a parameter.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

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
twisted by an integer power of a tame character is that of the pair. -/
theorem coe_automorphicCharacter_mul_zpow_apply_of_toFiniteIdele_eq_one
    (p : CriticalPair Φ Q t B) {T : Finset (HeightOneSpectrum (𝓞 E))}
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (s : ℤ)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((p.automorphicCharacter * ϑ.automorphicCharacter ^ s).val x : ℂ) =
      ∏ w, InfinitePlace.Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^
          Φ.weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) w := by
  rw [← p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one x hx]
  simp [NormOneTameCharacter.apply_eq_one_of_toFiniteIdele_eq_one ϑ x hx]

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
  simpa only [zpow_one] using
    p.coe_automorphicCharacter_mul_zpow_apply_of_toFiniteIdele_eq_one ϑ 1 x hx

/-- On norm-one ideles with trivial finite part, the automorphic character of a critical pair
twisted by the inverse of a tame character is that of the pair. -/
theorem coe_automorphicCharacter_mul_inv_apply_of_toFiniteIdele_eq_one (p : CriticalPair Φ Q t B)
    {T : Finset (HeightOneSpectrum (𝓞 E))} (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((p.automorphicCharacter * ϑ.automorphicCharacter⁻¹).val x : ℂ) =
      ∏ w, InfinitePlace.Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^
          Φ.weightToDefault (fun w ↦ -(p.negWeight w : ℤ)) w := by
  simpa only [zpow_neg_one] using
    p.coe_automorphicCharacter_mul_zpow_apply_of_toFiniteIdele_eq_one ϑ (-1) x hx

/-- Lowering the point of a critical pair does not change its automorphic character. -/
@[simp]
theorem automorphicCharacter_lowerPoint (p : CriticalPair Φ Q t B) (y : ℕ) (hy : 0 < y)
    (hyp : y ≤ p.point) :
    (p.lowerPoint y hy hyp).automorphicCharacter = p.automorphicCharacter := by
  ext x
  simp

open scoped Classical in
/-- A ramified pair twisted by an `m`-fold twist `ξ`, `1 ≤ m`, whose modulus is disjoint from the
tame support `Q` of the pair, is tame, with the pair's weight, for every proper ideal `𝔪` whose
prime divisors are the places of `Q` and of the modulus of `ξ`. -/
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

/-- The defining formula of `TauCeti.CriticalPair.ratio`. -/
theorem ratio_def (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (s : ℤ) :
    p.ratio ϖ ϑ s =
      ‖normOnePartialLValue (p.automorphicCharacter * ϑ.automorphicCharacter ^ s)⁻¹ ϖ (↑Q ∪ ↑T)
        p.point‖ / ‖normOnePartialLValue p.automorphicCharacter⁻¹ ϖ Q p.point‖ :=
  (rfl)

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

/-- The defining formula of `TauCeti.CriticalPair.ratioProd`. -/
theorem ratioProd_def (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    p.ratioProd ϖ ϑ =
      normOnePartialLRatioProd p.automorphicCharacter ϖ Q ϑ.automorphicCharacter T p.point :=
  (rfl)

/-- The ratio product of a critical pair is nonnegative. -/
theorem ratioProd_nonneg (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) : 0 ≤ p.ratioProd ϖ ϑ :=
  normOnePartialLRatioProd_nonneg _ _ _ _ _ _

/-- The ratio product of a pair `(ν, z)` at `ϑ ^ σ` is the product of the ratios at `ϑ` and `σ`
of the pairs `(ν, y)`, `1 ≤ y ≤ z`. -/
theorem normOnePartialLRatioProd_zpow_eq_prod_ratio (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (σ : ℤ) :
    normOnePartialLRatioProd p.automorphicCharacter ϖ Q (ϑ.automorphicCharacter ^ σ) T p.point =
      ∏ y ∈ Finset.Icc 1 p.point, (p.atPoint y).ratio ϖ ϑ σ := by
  rw [normOnePartialLRatioProd_def]
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  obtain ⟨hy1, hyp⟩ := Finset.mem_Icc.1 hy
  rw [p.atPoint_of_le hy1 hyp, ratio_def, automorphicCharacter_lowerPoint, lowerPoint_point]

/-- The ratio product of a pair `(ν, z)` is the product of the ratios of the pairs `(ν, y)`,
`1 ≤ y ≤ z`, at `s = 1`. -/
theorem ratioProd_eq_prod_ratio (p : CriticalPair Φ Q t B)
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    p.ratioProd ϖ ϑ = ∏ y ∈ Finset.Icc 1 p.point, (p.atPoint y).ratio ϖ ϑ 1 := by
  rw [ratioProd_def, ← normOnePartialLRatioProd_zpow_eq_prod_ratio, zpow_one]

variable {ϖ}

/-- For uniformizers `ϖ`, the ratio `|L^{Q ∪ T}(z, (ν ϑ^s)⁻¹)| / |L^Q(z, ν⁻¹)|` of a critical pair
`(ν, z)` is positive: both partial L-values are those of characters of nonzero weight. -/
theorem ratio_pos (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (s : ℤ) :
    0 < p.ratio ϖ ϑ s := by
  have hS : (↑Q ∪ ↑T : Set (HeightOneSpectrum (𝓞 E))).Finite :=
    Q.finite_toSet.union T.finite_toSet
  have he := p.coe_automorphicCharacter_mul_zpow_apply_of_toFiniteIdele_eq_one ϑ s
  have he₁ := p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one
  have hne := p.weightToDefault_negWeight_ne_zero
  rw [ratio_def, norm_normOnePartialLValue_inv, norm_normOnePartialLValue_inv]
  exact div_pos (norm_pos_iff.2 (normOnePartialLValue_ne_zero he hne hϖ hS _))
    (norm_pos_iff.2 (normOnePartialLValue_ne_zero he₁ hne hϖ Q.finite_toSet _))

/-- For uniformizers `ϖ`, the ratio of a critical pair does not vanish. -/
theorem ratio_ne_zero (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (s : ℤ) :
    p.ratio ϖ ϑ s ≠ 0 :=
  (p.ratio_pos hϖ ϑ s).ne'

/-- For uniformizers `ϖ`, the ratio product of a critical pair at the trivial character of
modulus `∅` is `1`. -/
theorem ratioProd_one (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) :
    p.ratioProd ϖ (1 : NormOneTameCharacter (maximalRealSubfield E) E ∅) = 1 := by
  rw [ratioProd_def, NormOneTameCharacter.automorphicCharacter_one, Finset.coe_empty]
  exact normOnePartialLRatioProd_one_empty
    (p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one) p.weightToDefault_negWeight_ne_zero
    hϖ Q.finite_toSet p.point

/-- **The L-value product of a twisted pair.** For uniformizers `ϖ` normalized outside `Q` and
its conjugates, a critical pair `(ν, z)` with tame support `Q` and a tame character `ϑ` whose
modulus `T` is disjoint from `Q`,
`L_*(Q ∪ T, (ν ϑ)⁻¹, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`. -/
theorem normOnePartialLValueProd_union_mul_inv
    (hϖ : ∀ v ∉ (↑Q : Set _) ∪ HeightOneSpectrum.conjPlace ⁻¹' ↑Q,
      Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (hQT : Disjoint Q T) :
    normOnePartialLValueProd (p.automorphicCharacter * ϑ.automorphicCharacter)⁻¹ ϖ (↑Q ∪ ↑T)
        p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ Q p.point *
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ p.point ^ 2 * p.ratioProd ϖ ϑ ^ 2 := by
  rw [GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd_union_mul_inv
    p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one p.weightToDefault_negWeight_ne_zero hϖ
    Q.finite_toSet _ T.finite_toSet (Finset.disjoint_coe.2 hQT), finprod_mem_coe_finset,
    ratioProd_def]

/-- **The L-value product of a twisted pair.** For uniformizers `ϖ` normalized outside `Q` and
its conjugates, a critical pair `(ν, z)` with tame support `Q` and a tame character `ϑ` whose
modulus `T` is disjoint from `Q`,
`L_*(Q ∪ T, ν ϑ, z) = L_*(Q, ν, z) (∏_{v ∈ T} N(v))^{z²} Λ(ν, z; ϑ)²`. -/
theorem normOnePartialLValueProd_union_mul
    (hϖ : ∀ v ∉ (↑Q : Set _) ∪ HeightOneSpectrum.conjPlace ⁻¹' ↑Q,
      Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (p : CriticalPair Φ Q t B) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (hQT : Disjoint Q T) :
    normOnePartialLValueProd (p.automorphicCharacter * ϑ.automorphicCharacter) ϖ (↑Q ∪ ↑T)
        p.point =
      normOnePartialLValueProd p.automorphicCharacter ϖ Q p.point *
        (∏ v ∈ T, (v.asIdeal.absNorm : ℝ)) ^ p.point ^ 2 * p.ratioProd ϖ ϑ ^ 2 := by
  rw [GlobalNumberFields.HeckeCharacter.normOnePartialLValueProd_union_mul
    p.coe_automorphicCharacter_apply_of_toFiniteIdele_eq_one p.weightToDefault_negWeight_ne_zero hϖ
    Q.finite_toSet _ T.finite_toSet (Finset.disjoint_coe.2 hQT), finprod_mem_coe_finset,
    ratioProd_def]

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

end CriticalPair

end TauCeti
