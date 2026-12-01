/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

/-!
# Generic and regular parameters of trianguline representations

Let `K` be a finite extension of `ℚ_p` and `E` a coefficient field containing the images of the
embeddings `σ : K → E`. A trianguline representation has a *parameter*: an ordered tuple
`δ = (δ_i)` of characters `δ_i : Kˣ → Eˣ`, the characters of the rank-one graded pieces of a
triangulation of its `(φ, Γ)`-module. The cohomology of a rank-one `(φ, Γ)`-module `R(δ)` is
exceptional exactly when `δ = ∏_σ x_σ ^ (-a_σ)` (nonzero `H⁰`) or `δ = ε ∏_σ x_σ ^ a_σ` (nonzero
`H²`) with all `a_σ ≥ 0`, where `x_σ` is the character of the embedding `σ` and
`ε = N_{K/ℚ_p} |N_{K/ℚ_p}|` (`TauCeti.normUnitPartCharacter`). Breuil, Hellmann and Schraen
impose two conditions on parameters by excluding such ratios.

* `δ` is **regular** (`TauCeti.IsRegularParameter`, the locus `T_regⁿ`) if for all `i ≠ j` the
  ratio `δ_i / δ_j` is neither `∏_σ x_σ ^ (-a_σ)` nor `ε ∏_σ x_σ ^ a_σ` with all `a_σ ≥ 0`:
  then the extension groups `Ext¹(R(δ_j), R(δ_i))` all have the generic dimension.
* `δ` is **generic** (`TauCeti.IsGenericParameter`, the locus `T₀ⁿ`) if for all `i ≠ j` neither
  `δ_i / δ_j` nor `ε δ_j / δ_i` is an algebraic character, that is, `δ_i / δ_j` is neither an
  algebraic character nor `ε` times one, whatever the signs of the exponents. This is the
  condition under which the local model of the trianguline variety is established.

Both conditions are imposed on ordered pairs `i ≠ j`, and both exceptional sets are tested. In
particular genericity implies regularity (`TauCeti.IsGenericParameter.isRegularParameter`), but
not conversely: over `ℚ_p` the pair `(μ_p, 1)`, with `μ_p` the unramified character sending `p` to
`p`, is regular but not generic, since `ε μ_p` is the identity character
(`TauCeti.isRegularParameter_unramifiedCharacter_one_iff`,
`TauCeti.isGenericParameter_unramifiedCharacter_one_iff`). Neither condition is Newton and
Thorne's ordered regularity, which only excludes `δ_i / δ_j = ∏_σ x_σ ^ a_σ`, `a_σ ≥ 0`, for
`i < j`.

The parameters are indexed by an arbitrary type `ι`, in practice `Fin n`. Both conditions are
vacuous in rank one, depend only on the ratios `δ_i / δ_j`, are inherited by subfamilies and are
invariant under permutation of the indices.

## Main definitions

* `TauCeti.IsGenericParameter p δ`: the tuple `δ` lies in `T₀ⁿ`.
* `TauCeti.IsRegularParameter p δ`: the tuple `δ` lies in `T_regⁿ`.

## Main results

* `TauCeti.IsGenericParameter.isRegularParameter`: `T₀ⁿ ⊆ T_regⁿ`.
* `TauCeti.isGenericParameter_comp_equiv`, `TauCeti.isRegularParameter_comp_equiv`: both
  conditions are invariant under reindexing, in particular under permutations.
* `TauCeti.isGenericParameter_mul_right_iff`, `TauCeti.isRegularParameter_mul_right_iff`: both
  conditions depend only on the ratios `δ_i / δ_j`.
* `TauCeti.isGenericParameter_pair_iff`, `TauCeti.isRegularParameter_pair_iff`: the conditions
  for a pair `(δ₁, δ₂)`.
* `TauCeti.isGenericParameter_unramifiedCharacter_one_iff`,
  `TauCeti.isRegularParameter_unramifiedCharacter_one_iff`: over `ℚ_p`, the pair `(μ_a, 1)` is
  generic exactly when `a ∉ {1, p, p⁻¹}` and regular exactly when `a ≠ 1`.

## References

* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.4 (the locus `T₀ⁿ`) and §3.7 (the locus
  `T_regⁿ`).
* C. Breuil, E. Hellmann and B. Schraen, *Une interprétation modulaire de la variété
  trianguline*, Math. Ann. 367 (2017), §2.2.
* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Proposition 6.2.8.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {K E : Type*} [Ring K] [Algebra ℚ_[p] K] [CommRing E]
  [Algebra ℚ_[p] E] [Fintype (K →ₐ[ℚ_[p]] E)] {ι : Type*}

/-- A tuple `δ = (δ_i)` of characters of `Kˣ` is a **generic parameter**, that is, lies in the
locus `T₀ⁿ` of Breuil, Hellmann and Schraen, if for all `i ≠ j` neither `δ_i / δ_j` nor
`ε δ_j / δ_i` is an algebraic character, where `ε = N_{K/ℚ_p} |N_{K/ℚ_p}|`. -/
def IsGenericParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → δ i / δ j ∉ algebraicCharacters ℚ_[p] K E ∧
    normUnitPartCharacter p K E * δ j / δ i ∉ algebraicCharacters ℚ_[p] K E

/-- A tuple `δ = (δ_i)` of characters of `Kˣ` is a **regular parameter**, that is, lies in the
locus `T_regⁿ` of Breuil, Hellmann and Schraen, if for all `i ≠ j` and all nonnegative integers
`a_σ` the ratio `δ_i / δ_j` is neither `∏_σ x_σ ^ (-a_σ)` nor `ε ∏_σ x_σ ^ a_σ`, where
`ε = N_{K/ℚ_p} |N_{K/ℚ_p}|`. -/
def IsRegularParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
    δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
      δ i / δ j ≠ normUnitPartCharacter p K E * algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))

variable {p}

section Basic

variable {δ : ι → Kˣ →* Eˣ}

/-- **`T₀ⁿ ⊆ T_regⁿ`.** A generic parameter is regular: the regular exceptional ratios
`∏_σ x_σ ^ (-a_σ)` and `ε ∏_σ x_σ ^ a_σ` are among the algebraic characters and their products
with `ε`. -/
theorem IsGenericParameter.isRegularParameter (h : IsGenericParameter p δ) :
    IsRegularParameter p δ := fun i j hij a ↦
  ⟨fun he ↦ (h hij).1 (he ▸ algebraicCharacter_mem_algebraicCharacters _), fun he ↦ (h hij).2 <|
    -- `δ_i / δ_j = ε χ` gives `ε δ_j / δ_i = ε / (δ_i / δ_j) = χ⁻¹`.
    ((div_div_eq_mul_div (normUnitPartCharacter p K E) (δ i) (δ j)).symm.trans
      ((congrArg (normUnitPartCharacter p K E / ·) he).trans (div_mul_cancel_left
        (normUnitPartCharacter p K E) (algebraicCharacter ℚ_[p] K E fun σ ↦ (a σ : ℤ))))).symm ▸
        inv_mem (algebraicCharacter_mem_algebraicCharacters _)⟩

/-- The characters of a regular parameter are pairwise distinct. -/
theorem IsRegularParameter.injective (h : IsRegularParameter p δ) : Function.Injective δ := by
  intro i j hδ
  by_contra hij
  refine (h hij 0).1 ?_
  rw [hδ]
  exact (div_self' (δ j)).trans (algebraicCharacter_zero ℚ_[p] K E).symm

/-- The characters of a generic parameter are pairwise distinct. -/
theorem IsGenericParameter.injective (h : IsGenericParameter p δ) : Function.Injective δ :=
  h.isRegularParameter.injective

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
generic. -/
theorem isGenericParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsGenericParameter p δ :=
  fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
regular. -/
theorem isRegularParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsRegularParameter p δ :=
  (isGenericParameter_of_subsingleton δ).isRegularParameter

/-- Genericity passes to subfamilies along injective reindexings. -/
theorem IsGenericParameter.comp (h : IsGenericParameter p δ) {ι' : Type*} {f : ι' → ι}
    (hf : Function.Injective f) : IsGenericParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

/-- Regularity passes to subfamilies along injective reindexings. -/
theorem IsRegularParameter.comp (h : IsRegularParameter p δ) {ι' : Type*} {f : ι' → ι}
    (hf : Function.Injective f) : IsRegularParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

variable (δ) in
/-- **Genericity is invariant under permutation.** Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is generic. -/
theorem isGenericParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsGenericParameter p (δ ∘ e) ↔ IsGenericParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- **Regularity is invariant under permutation.** Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is regular. -/
theorem isRegularParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsRegularParameter p (δ ∘ e) ↔ IsRegularParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- Genericity depends only on the ratios `δ_i / δ_j`: twisting every entry by a common character
`χ` does not change it. -/
@[simp]
theorem isGenericParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsGenericParameter p (fun i ↦ δ i * χ) ↔ IsGenericParameter p δ := by
  have h₁ (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  have h₂ (i j : ι) : normUnitPartCharacter p K E * (δ j * χ) / (δ i * χ) =
      normUnitPartCharacter p K E * δ j / δ i :=
    (congrArg (· / (δ i * χ)) (mul_assoc (normUnitPartCharacter p K E) (δ j) χ).symm).trans
      (mul_div_mul_right_eq_div (normUnitPartCharacter p K E * δ j) (δ i) χ)
  simp only [IsGenericParameter, h₁, h₂]

variable (δ) in
/-- Regularity depends only on the ratios `δ_i / δ_j`: twisting every entry by a common character
`χ` does not change it. -/
@[simp]
theorem isRegularParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsRegularParameter p (fun i ↦ δ i * χ) ↔ IsRegularParameter p δ := by
  have h (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  simp only [IsRegularParameter, h]

end Basic

section Pair

/-- **Generic pairs.** A pair `(δ₁, δ₂)` is generic exactly when neither `δ₁ / δ₂` nor
`ε δ₂ / δ₁` nor `ε δ₁ / δ₂` is an algebraic character. Since the algebraic characters form a
group, the condition on `δ₂ / δ₁` coincides with the one on `δ₁ / δ₂`. -/
theorem isGenericParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsGenericParameter p ![δ₁, δ₂] ↔
      δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E ∧
        normUnitPartCharacter p K E * δ₂ / δ₁ ∉ algebraicCharacters ℚ_[p] K E ∧
          normUnitPartCharacter p K E * δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E := by
  have hinv : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E ↔ δ₁ / δ₂ ∈ algebraicCharacters ℚ_[p] K E :=
    Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)
  simp only [IsGenericParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false, false_imp_iff,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true, hinv]
  tauto

/-- **Regular pairs.** A pair `(δ₁, δ₂)` is regular exactly when, for all nonnegative integers
`a_σ`, neither `δ₁ / δ₂` nor `δ₂ / δ₁` is `∏_σ x_σ ^ (-a_σ)` or `ε ∏_σ x_σ ^ a_σ`. -/
theorem isRegularParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsRegularParameter p ![δ₁, δ₂] ↔
      ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
        (δ₁ / δ₂ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₁ / δ₂ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) ∧
        (δ₂ / δ₁ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₂ / δ₁ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) := by
  simp only [IsRegularParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false, false_imp_iff,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true]
  exact ⟨fun h a ↦ ⟨h.1 a, h.2 a⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2⟩⟩

/-- If `δ₂ / δ₁` is an algebraic character, the pair `(δ₁, δ₂)` is not generic: the ordered
condition on `δ₁ / δ₂` already detects the reversed ratio. -/
theorem not_isGenericParameter_pair_of_div_mem {δ₁ δ₂ : Kˣ →* Eˣ}
    (h : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E) : ¬IsGenericParameter p ![δ₁, δ₂] := by
  rw [isGenericParameter_pair_iff]
  exact fun h' ↦ h'.1 ((Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)).mp h)

/-- A pair whose ratio is `ε` is not regular. -/
theorem not_isRegularParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsRegularParameter p ![normUnitPartCharacter p K E * δ, δ] := by
  rw [isRegularParameter_pair_iff]
  have h0 : algebraicCharacter ℚ_[p] K E (fun σ ↦ ((0 : (K →ₐ[ℚ_[p]] E) → ℕ) σ : ℤ)) = 1 :=
    algebraicCharacter_zero ℚ_[p] K E
  exact fun h ↦ (h 0).1.2 (((mul_div_cancel_right (normUnitPartCharacter p K E) δ).trans
    (mul_one (normUnitPartCharacter p K E)).symm).trans (congrArg _ h0.symm))

/-- A pair whose ratio is `ε` is not generic. -/
theorem not_isGenericParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsGenericParameter p ![normUnitPartCharacter p K E * δ, δ] :=
  fun h ↦ not_isRegularParameter_pair_normUnitPartCharacter_mul δ h.isRegularParameter

end Pair

section Padic

/-! ### Unramified pairs over `ℚ_p`

Over `K = E = ℚ_p` the algebraic characters are the powers `x ↦ x ^ m`. A character of `ℚ_pˣ`
sending `p` to `c` and every `u ∈ ℤ_pˣ` to `u ^ n` is algebraic exactly when `c = p ^ n`. This
decides the genericity and regularity of the pairs `(μ_a, 1)`, where `μ_a` is the unramified
character sending `p` to `a`. -/

/-- A character `δ` of `ℚ_pˣ` with `δ(p) = c` and `δ(u) = u ^ n` for `u ∈ ℤ_pˣ` is the algebraic
character `x ↦ x ^ k` exactly when `k = n` and `c = p ^ n`. -/
private theorem eq_algebraicCharacter_padic_iff {δ : ℚ_[p]ˣ →* ℚ_[p]ˣ} {c : ℚ_[p]ˣ} {n : ℤ}
    (hp : δ (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, δ (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ n)
    (k : (ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) → ℤ) :
    δ = algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] k ↔
      k (Algebra.ofId ℚ_[p] ℚ_[p]) = n ∧ c = padicPrimeUnit p ^ n := by
  have hk (x : ℚ_[p]ˣ) : algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] k x =
      x ^ k (Algebra.ofId ℚ_[p] ℚ_[p]) := by
    rw [algebraicCharacter_self, MonoidHom.zpow_apply]
    exact congrArg (· ^ _) (Units.ext (by simp))
  constructor
  · intro hδ
    -- Compare the values at the topological generator `γ` of `1 + qℤ_p`, of infinite order.
    have hγ := DFunLike.congr_fun hδ (padicIntUnitsInclusion p (padicUnitsGenerator p))
    rw [hk, hu, ← map_zpow, ← map_zpow] at hγ
    have hkn : k (Algebra.ofId ℚ_[p] ℚ_[p]) = n := (injective_zpow_iff_not_isOfFinOrder.2
      (not_isOfFinOrder_padicUnitsGenerator (p := p))
      (by simpa using congrArg (fun x : ℚ_[p]ˣ ↦ padicUnitPart p x) hγ)).symm
    exact ⟨hkn, by rw [← hp, hδ, hk, hkn]⟩
  · rintro ⟨hkn, rfl⟩
    exact padicUnits_hom_ext (by rw [hp, hk, hkn]) fun u ↦ by rw [hu, hk, hkn]

/-- A character `δ` of `ℚ_pˣ` with `δ(p) = c` and `δ(u) = u ^ n` for `u ∈ ℤ_pˣ` is an algebraic
character exactly when `c = p ^ n`. -/
private theorem mem_algebraicCharacters_padic_iff {δ : ℚ_[p]ˣ →* ℚ_[p]ˣ} {c : ℚ_[p]ˣ} {n : ℤ}
    (hp : δ (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, δ (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ n) :
    δ ∈ algebraicCharacters ℚ_[p] ℚ_[p] ℚ_[p] ↔ c = padicPrimeUnit p ^ n := by
  rw [mem_algebraicCharacters]
  exact ⟨fun ⟨k, hk⟩ ↦ ((eq_algebraicCharacter_padic_iff hp hu k).1 hk.symm).2,
    fun hc ↦ ⟨fun _ ↦ n, ((eq_algebraicCharacter_padic_iff hp hu _).2 ⟨rfl, hc⟩).symm⟩⟩

private theorem unramifiedCharacter_padicIntUnitsInclusion (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) :
    (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) (padicIntUnitsInclusion p u) = 1 := by
  simp [PadicInt.valuation_eq_zero_of_isUnit u.isUnit]

private theorem normUnitPartCharacter_self_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    normUnitPartCharacter p ℚ_[p] ℚ_[p] (padicIntUnitsInclusion p u) =
      padicIntUnitsInclusion p u :=
  Units.ext (by simp)

/-- **Generic unramified pairs over `ℚ_p`.** The pair `(μ_a, 1)`, where `μ_a` is the unramified
character `x ↦ a ^ v(x)` of `ℚ_pˣ`, is generic exactly when `a` is none of `1`, `p` and `p⁻¹`. -/
theorem isGenericParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsGenericParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔
      a ≠ 1 ∧ a ≠ padicPrimeUnit p ∧ a ≠ (padicPrimeUnit p)⁻¹ := by
  set μ := (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)
  set ε := normUnitPartCharacter p ℚ_[p] ℚ_[p]
  have h₁ : μ / 1 ∈ algebraicCharacters ℚ_[p] ℚ_[p] ℚ_[p] ↔ a = 1 := by
    rw [mem_algebraicCharacters_padic_iff (c := a) (n := 0) (by simp [μ]) fun u ↦ by
      simp [μ, unramifiedCharacter_padicIntUnitsInclusion], zpow_zero]
  have h₂ : ε * 1 / μ ∈ algebraicCharacters ℚ_[p] ℚ_[p] ℚ_[p] ↔ a = (padicPrimeUnit p)⁻¹ := by
    rw [mem_algebraicCharacters_padic_iff (c := a⁻¹) (n := 1) (by simp [μ, ε]) fun u ↦ by
      simp [μ, ε, unramifiedCharacter_padicIntUnitsInclusion,
        normUnitPartCharacter_self_padicIntUnitsInclusion], zpow_one, inv_eq_iff_eq_inv]
  have h₃ : ε * μ / 1 ∈ algebraicCharacters ℚ_[p] ℚ_[p] ℚ_[p] ↔ a = padicPrimeUnit p := by
    rw [mem_algebraicCharacters_padic_iff (c := a) (n := 1) (by simp [μ, ε]) fun u ↦ by
      simp [μ, ε, unramifiedCharacter_padicIntUnitsInclusion,
        normUnitPartCharacter_self_padicIntUnitsInclusion], zpow_one]
  rw [isGenericParameter_pair_iff, h₁, h₂, h₃]
  tauto

/-- **Regular unramified pairs over `ℚ_p`.** The pair `(μ_a, 1)`, where `μ_a` is the unramified
character `x ↦ a ^ v(x)` of `ℚ_pˣ`, is regular exactly when `a ≠ 1`. -/
theorem isRegularParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsRegularParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔ a ≠ 1 := by
  set μ := (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)
  set ε := normUnitPartCharacter p ℚ_[p] ℚ_[p]
  refine ⟨fun h ha ↦ zero_ne_one (h.injective ?_), fun ha ↦ ?_⟩
  · simp only [μ, ha, unramifiedCharacter_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  -- `x / y = ε χ` gives `ε y / x = ε / (x / y) = χ⁻¹`.
  have hε {x y χ : ℚ_[p]ˣ →* ℚ_[p]ˣ} (he : x / y = ε * χ) : ε * y / x = χ⁻¹ :=
    (div_div_eq_mul_div ε x y).symm.trans ((congrArg (ε / ·) he).trans (div_mul_cancel_left ε χ))
  rw [isRegularParameter_pair_iff]
  intro m
  -- Each exceptional ratio would force the exponent `k = m (ofId)` of `x` to be `0` or `-1`.
  refine ⟨⟨fun he ↦ ha ?_, fun he ↦ ?_⟩, ⟨fun he ↦ ha ?_, fun he ↦ ?_⟩⟩
  · -- `μ_a = x ^ (-k)` forces `k = 0` and `a = 1`.
    have := (eq_algebraicCharacter_padic_iff (c := a) (n := 0) (by simp [μ]) (fun u ↦ by
      simp [μ, unramifiedCharacter_padicIntUnitsInclusion]) _).1 he
    simpa using this.2
  · -- `μ_a = ε x ^ k` would give `ε μ_a⁻¹ = x ^ (-k)`, of exponent `1`.
    have he' := hε he
    rw [← algebraicCharacter_neg] at he'
    have := (eq_algebraicCharacter_padic_iff (c := a⁻¹) (n := 1) (by simp [μ, ε]) (fun u ↦ by
      simp [μ, ε, unramifiedCharacter_padicIntUnitsInclusion,
        normUnitPartCharacter_self_padicIntUnitsInclusion]) _).1 he'
    simp only [Pi.neg_apply] at this
    omega
  · -- `μ_a⁻¹ = x ^ (-k)` forces `k = 0` and `a⁻¹ = 1`.
    have := (eq_algebraicCharacter_padic_iff (c := a⁻¹) (n := 0) (by simp [μ]) (fun u ↦ by
      simp [μ, unramifiedCharacter_padicIntUnitsInclusion]) _).1 he
    simpa using this.2
  · -- `μ_a⁻¹ = ε x ^ k` would give `ε μ_a = x ^ (-k)`, of exponent `1`.
    have he' := hε he
    rw [← algebraicCharacter_neg] at he'
    have := (eq_algebraicCharacter_padic_iff (c := a) (n := 1) (by simp [μ, ε]) (fun u ↦ by
      simp [μ, ε, unramifiedCharacter_padicIntUnitsInclusion,
        normUnitPartCharacter_self_padicIntUnitsInclusion]) _).1 he'
    simp only [Pi.neg_apply] at this
    omega

/-- **`T₀ⁿ` is strictly smaller than `T_regⁿ`.** Over `ℚ_p`, the pair `(μ_p, 1)` is regular but
not generic: `ε μ_p` is the identity character. -/
theorem isRegularParameter_and_not_isGenericParameter_unramifiedCharacter_padicPrimeUnit :
    IsRegularParameter p
        ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ∧
      ¬IsGenericParameter p
        ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] := by
  rw [isRegularParameter_unramifiedCharacter_one_iff,
    isGenericParameter_unramifiedCharacter_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.2.1 rfl⟩
  have h' := congrArg Units.val h
  rw [coe_padicPrimeUnit, Units.val_one] at h'
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h')

end Padic

end TauCeti
