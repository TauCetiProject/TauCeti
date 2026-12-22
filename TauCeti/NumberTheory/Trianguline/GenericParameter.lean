/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
import TauCeti.NumberTheory.Padics.AlgebraicCharacter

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

* `δ` is **regular** (`TauCeti.IsRegularTriangulineParameter`, the locus `T_regⁿ`) if for all
  `i ≠ j` the ratio `δ_i / δ_j` is neither `∏_σ x_σ ^ (-a_σ)` nor `ε ∏_σ x_σ ^ a_σ` with all
  `a_σ ≥ 0`: then the extension groups `Ext¹(R(δ_j), R(δ_i))` all have the generic dimension.
* `δ` is **generic** (`TauCeti.IsGenericTriangulineParameter`, the locus `T₀ⁿ`) if for all
  `i ≠ j` neither `δ_i / δ_j` nor `ε δ_j / δ_i` is an algebraic character, that is, `δ_i / δ_j`
  is neither an algebraic character nor `ε` times one, whatever the signs of the exponents. This
  is the condition under which the local model of the trianguline variety is established.

Both conditions are imposed on ordered pairs `i ≠ j`, and both exceptional sets are tested. In
particular genericity implies regularity
(`TauCeti.IsGenericTriangulineParameter.isRegularTriangulineParameter`), but not conversely: over
`ℚ_p` the pair `(μ_p, 1)`, with `μ_p` the unramified character sending `p` to `p`, is regular but
not generic, since `ε μ_p` is the identity character
(`TauCeti.isRegularTriangulineParameter_unramifiedCharacter_one_iff`,
`TauCeti.isGenericTriangulineParameter_unramifiedCharacter_one_iff`). Neither condition is Newton
and Thorne's ordered regularity, which only excludes `δ_i / δ_j = ∏_σ x_σ ^ a_σ`, `a_σ ≥ 0`, for
`i < j`.

The parameters are indexed by an arbitrary type `ι`, in practice `Fin n`. Both conditions are
vacuous in rank one, depend only on the ratios `δ_i / δ_j`, are inherited by subfamilies and are
invariant under permutation of the indices.

## Main definitions

* `TauCeti.IsGenericTriangulineParameter p δ`: the tuple `δ` lies in `T₀ⁿ`.
* `TauCeti.IsRegularTriangulineParameter p δ`: the tuple `δ` lies in `T_regⁿ`.

## Main results

* `TauCeti.IsGenericTriangulineParameter.isRegularTriangulineParameter`: `T₀ⁿ ⊆ T_regⁿ`.
* `TauCeti.IsRegularTriangulineParameter.ne_normUnitPartCharacter_mul`,
  `TauCeti.IsGenericTriangulineParameter.ne_normUnitPartCharacter_mul`: in a regular, in
  particular a generic, parameter no entry is `ε` times another.
* `TauCeti.isGenericTriangulineParameter_comp_equiv`,
  `TauCeti.isRegularTriangulineParameter_comp_equiv`: both conditions are invariant under
  reindexing, in particular under permutations.
* `TauCeti.isGenericTriangulineParameter_mul_right_iff`,
  `TauCeti.isRegularTriangulineParameter_mul_right_iff`: both conditions depend only on the ratios
  `δ_i / δ_j`.
* `TauCeti.isGenericTriangulineParameter_pair_iff`,
  `TauCeti.isRegularTriangulineParameter_pair_iff`: the conditions for a pair `(δ₁, δ₂)`.
* `TauCeti.isGenericTriangulineParameter_unramifiedCharacter_one_iff`,
  `TauCeti.isRegularTriangulineParameter_unramifiedCharacter_one_iff`: over `ℚ_p`, the pair
  `(μ_a, 1)` is generic exactly when `a ∉ {1, p, p⁻¹}` and regular exactly when `a ≠ 1`.

## Implementation notes

Division of characters `Kˣ →* Eˣ` elaborates through the pointwise division `MonoidHom.instDiv`,
which does not unify at instance transparency with the division of the group structure
`MonoidHom.instCommGroup`. So `rw` and `simp` cannot use generic group lemmas about `/`, such as
`mul_div_mul_right_eq_div`, on these characters; the proofs apply such lemmas explicitly, with
their arguments, instead.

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
def IsGenericTriangulineParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → δ i / δ j ∉ algebraicCharacters ℚ_[p] K E ∧
    normUnitPartCharacter p K E * δ j / δ i ∉ algebraicCharacters ℚ_[p] K E

/-- A tuple `δ = (δ_i)` of characters of `Kˣ` is a **regular parameter**, that is, lies in the
locus `T_regⁿ` of Breuil, Hellmann and Schraen, if for all `i ≠ j` and all nonnegative integers
`a_σ` the ratio `δ_i / δ_j` is neither `∏_σ x_σ ^ (-a_σ)` nor `ε ∏_σ x_σ ^ a_σ`, where
`ε = N_{K/ℚ_p} |N_{K/ℚ_p}|`. -/
def IsRegularTriangulineParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
    δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
      δ i / δ j ≠ normUnitPartCharacter p K E * algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))

variable {p}

section Basic

variable {δ : ι → Kˣ →* Eˣ}

/-- Unfolds `IsGenericTriangulineParameter`: for all `i ≠ j` neither `δ_i / δ_j` nor
`ε δ_j / δ_i` is an algebraic character. -/
theorem isGenericTriangulineParameter_iff :
    IsGenericTriangulineParameter p δ ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      δ i / δ j ∉ algebraicCharacters ℚ_[p] K E ∧
        normUnitPartCharacter p K E * δ j / δ i ∉ algebraicCharacters ℚ_[p] K E :=
  Iff.rfl

/-- Unfolds `IsRegularTriangulineParameter`: for all `i ≠ j` and all nonnegative integers `a_σ`
the ratio `δ_i / δ_j` is neither `∏_σ x_σ ^ (-a_σ)` nor `ε ∏_σ x_σ ^ a_σ`. -/
theorem isRegularTriangulineParameter_iff :
    IsRegularTriangulineParameter p δ ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
      δ i / δ j ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
        δ i / δ j ≠
          normUnitPartCharacter p K E * algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ)) :=
  Iff.rfl

/-- `x / y = ε χ` gives `ε y / x = ε / (x / y) = χ⁻¹`. The group lemmas are applied explicitly
because `rw` cannot use them on `Kˣ →* Eˣ` (see the implementation notes). -/
private theorem mul_div_eq_inv_of_div_eq_mul {ε x y χ : Kˣ →* Eˣ} (h : x / y = ε * χ) :
    ε * y / x = χ⁻¹ :=
  (div_div_eq_mul_div ε x y).symm.trans ((congrArg (ε / ·) h).trans (div_mul_cancel_left ε χ))

/-- **`T₀ⁿ ⊆ T_regⁿ`.** A generic parameter is regular: the regular exceptional ratios
`∏_σ x_σ ^ (-a_σ)` and `ε ∏_σ x_σ ^ a_σ` are among the algebraic characters and their products
with `ε`. -/
theorem IsGenericTriangulineParameter.isRegularTriangulineParameter
    (h : IsGenericTriangulineParameter p δ) : IsRegularTriangulineParameter p δ := fun _ _ hij _ ↦
  ⟨fun he ↦ (h hij).1 (he ▸ algebraicCharacter_mem_algebraicCharacters _), fun he ↦ (h hij).2 <|
    -- `δ_i / δ_j = ε χ` gives `ε δ_j / δ_i = χ⁻¹`.
    (mul_div_eq_inv_of_div_eq_mul he).symm ▸ inv_mem (algebraicCharacter_mem_algebraicCharacters _)⟩

/-- The characters of a regular parameter are pairwise distinct. -/
theorem IsRegularTriangulineParameter.injective (h : IsRegularTriangulineParameter p δ) :
    Function.Injective δ := by
  intro i j hδ
  by_contra hij
  refine (h hij 0).1 ?_
  have h0 : (fun σ ↦ -((0 : (K →ₐ[ℚ_[p]] E) → ℕ) σ : ℤ)) = 0 := funext fun _ ↦ by simp
  rw [hδ, h0, algebraicCharacter_zero]
  -- `rw [div_self']` does not fire on `Kˣ →* Eˣ`; see the implementation notes.
  exact div_self' (δ j)

/-- **No entry of a regular parameter is `ε` times another**: for `i ≠ j` the ratio `δ_i / δ_j` is
not `ε`. -/
theorem IsRegularTriangulineParameter.ne_normUnitPartCharacter_mul
    (h : IsRegularTriangulineParameter p δ) {i j : ι} (hij : i ≠ j) :
    δ i ≠ normUnitPartCharacter p K E * δ j := by
  intro he
  refine (h hij 0).2 ?_
  have h0 : (fun σ ↦ ((0 : (K →ₐ[ℚ_[p]] E) → ℕ) σ : ℤ)) = 0 := funext fun _ ↦ by simp
  rw [he, h0, algebraicCharacter_zero]
  -- `rw [mul_div_cancel_right]` does not fire on `Kˣ →* Eˣ`; see the implementation notes.
  exact (mul_div_cancel_right (normUnitPartCharacter p K E) (δ j)).trans
    (mul_one (normUnitPartCharacter p K E)).symm

/-- **No entry of a generic parameter is `ε` times another**: for `i ≠ j` the ratio `δ_i / δ_j` is
not `ε`. -/
theorem IsGenericTriangulineParameter.ne_normUnitPartCharacter_mul
    (h : IsGenericTriangulineParameter p δ) {i j : ι} (hij : i ≠ j) :
    δ i ≠ normUnitPartCharacter p K E * δ j :=
  h.isRegularTriangulineParameter.ne_normUnitPartCharacter_mul hij

/-- The characters of a generic parameter are pairwise distinct. -/
theorem IsGenericTriangulineParameter.injective (h : IsGenericTriangulineParameter p δ) :
    Function.Injective δ :=
  h.isRegularTriangulineParameter.injective

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
generic. -/
theorem isGenericTriangulineParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p δ :=
  fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- A tuple indexed by a type with at most one element, in particular a rank-one parameter, is
regular. -/
theorem isRegularTriangulineParameter_of_subsingleton [Subsingleton ι] (δ : ι → Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p δ :=
  (isGenericTriangulineParameter_of_subsingleton δ).isRegularTriangulineParameter

/-- Genericity passes to subfamilies along injective reindexings. -/
theorem IsGenericTriangulineParameter.comp (h : IsGenericTriangulineParameter p δ) {ι' : Type*}
    {f : ι' → ι} (hf : Function.Injective f) : IsGenericTriangulineParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

/-- Regularity passes to subfamilies along injective reindexings. -/
theorem IsRegularTriangulineParameter.comp (h : IsRegularTriangulineParameter p δ) {ι' : Type*}
    {f : ι' → ι} (hf : Function.Injective f) : IsRegularTriangulineParameter p (δ ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

variable (δ) in
/-- **Genericity is invariant under permutation.** Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is generic. -/
theorem isGenericTriangulineParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsGenericTriangulineParameter p (δ ∘ e) ↔ IsGenericTriangulineParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- **Regularity is invariant under permutation.** Reindexing a tuple along a bijection, in
particular permuting its entries, does not change whether it is regular. -/
theorem isRegularTriangulineParameter_comp_equiv {ι' : Type*} (e : ι' ≃ ι) :
    IsRegularTriangulineParameter p (δ ∘ e) ↔ IsRegularTriangulineParameter p δ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm.injective,
    fun h ↦ h.comp e.injective⟩

variable (δ) in
/-- Genericity depends only on the ratios `δ_i / δ_j`: twisting every entry by a common character
`χ` does not change it. -/
@[simp]
theorem isGenericTriangulineParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p (fun i ↦ δ i * χ) ↔ IsGenericTriangulineParameter p δ := by
  have h₁ (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  have h₂ (i j : ι) : normUnitPartCharacter p K E * (δ j * χ) / (δ i * χ) =
      normUnitPartCharacter p K E * δ j / δ i :=
    -- `rw`/`simp` cannot use `mul_div_mul_right_eq_div` here; see the implementation notes.
    (congrArg (· / (δ i * χ)) (mul_assoc (normUnitPartCharacter p K E) (δ j) χ).symm).trans
      (mul_div_mul_right_eq_div (normUnitPartCharacter p K E * δ j) (δ i) χ)
  simp only [IsGenericTriangulineParameter, h₁, h₂]

variable (δ) in
/-- Regularity depends only on the ratios `δ_i / δ_j`: twisting every entry by a common character
`χ` does not change it. -/
@[simp]
theorem isRegularTriangulineParameter_mul_right_iff (χ : Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p (fun i ↦ δ i * χ) ↔ IsRegularTriangulineParameter p δ := by
  have h (i j : ι) : δ i * χ / (δ j * χ) = δ i / δ j :=
    mul_div_mul_right_eq_div (δ i) (δ j) χ
  simp only [IsRegularTriangulineParameter, h]

end Basic

section Pair

/-- **Generic pairs.** A pair `(δ₁, δ₂)` is generic exactly when neither `δ₁ / δ₂` nor
`ε δ₂ / δ₁` nor `ε δ₁ / δ₂` is an algebraic character. Since the algebraic characters form a
group, the condition on `δ₂ / δ₁` coincides with the one on `δ₁ / δ₂`. -/
theorem isGenericTriangulineParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsGenericTriangulineParameter p ![δ₁, δ₂] ↔
      δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E ∧
        normUnitPartCharacter p K E * δ₂ / δ₁ ∉ algebraicCharacters ℚ_[p] K E ∧
          normUnitPartCharacter p K E * δ₁ / δ₂ ∉ algebraicCharacters ℚ_[p] K E := by
  have hinv : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E ↔ δ₁ / δ₂ ∈ algebraicCharacters ℚ_[p] K E :=
    Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)
  simp only [IsGenericTriangulineParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false,
    false_imp_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true, hinv]
  tauto

/-- **Regular pairs.** A pair `(δ₁, δ₂)` is regular exactly when, for all nonnegative integers
`a_σ`, neither `δ₁ / δ₂` nor `δ₂ / δ₁` is `∏_σ x_σ ^ (-a_σ)` or `ε ∏_σ x_σ ^ a_σ`. -/
theorem isRegularTriangulineParameter_pair_iff (δ₁ δ₂ : Kˣ →* Eˣ) :
    IsRegularTriangulineParameter p ![δ₁, δ₂] ↔
      ∀ a : (K →ₐ[ℚ_[p]] E) → ℕ,
        (δ₁ / δ₂ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₁ / δ₂ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) ∧
        (δ₂ / δ₁ ≠ algebraicCharacter ℚ_[p] K E (fun σ ↦ -(a σ : ℤ)) ∧
          δ₂ / δ₁ ≠ normUnitPartCharacter p K E *
            algebraicCharacter ℚ_[p] K E (fun σ ↦ (a σ : ℤ))) := by
  simp only [IsRegularTriangulineParameter, Fin.forall_fin_two, ne_eq, not_true_eq_false,
    false_imp_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_ne_one, not_false_eq_true, forall_const, one_ne_zero, true_and,
    and_true]
  exact ⟨fun h a ↦ ⟨h.1 a, h.2 a⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2⟩⟩

/-- If `δ₂ / δ₁` is an algebraic character, the pair `(δ₁, δ₂)` is not generic: the ordered
condition on `δ₁ / δ₂` already detects the reversed ratio. -/
theorem not_isGenericTriangulineParameter_pair_of_div_mem {δ₁ δ₂ : Kˣ →* Eˣ}
    (h : δ₂ / δ₁ ∈ algebraicCharacters ℚ_[p] K E) : ¬IsGenericTriangulineParameter p ![δ₁, δ₂] := by
  rw [isGenericTriangulineParameter_pair_iff]
  exact fun h' ↦ h'.1 ((Subgroup.div_mem_comm_iff (H := algebraicCharacters ℚ_[p] K E)).mp h)

/-- A pair whose ratio is `ε` is not regular. -/
theorem not_isRegularTriangulineParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsRegularTriangulineParameter p ![normUnitPartCharacter p K E * δ, δ] :=
  fun h ↦ h.ne_normUnitPartCharacter_mul (i := 0) (j := 1) zero_ne_one (by simp)

/-- A pair whose ratio is `ε` is not generic. -/
theorem not_isGenericTriangulineParameter_pair_normUnitPartCharacter_mul (δ : Kˣ →* Eˣ) :
    ¬IsGenericTriangulineParameter p ![normUnitPartCharacter p K E * δ, δ] :=
  fun h ↦ not_isRegularTriangulineParameter_pair_normUnitPartCharacter_mul δ
    h.isRegularTriangulineParameter

end Pair

section Padic

/-! ### Unramified pairs over `ℚ_p`

Over `K = E = ℚ_p` the algebraic characters are the powers `x ↦ x ^ m`. A character of `ℚ_pˣ`
sending `p` to `c` and every `u ∈ ℤ_pˣ` to `u ^ n` is algebraic exactly when `c = p ^ n`
(`TauCeti.mem_algebraicCharacters_padic_iff`). This decides the genericity and regularity of the
pairs `(μ_a, 1)`, where `μ_a` is the unramified character sending `p` to `a`. The values at `p`
and on `ℤ_pˣ` of the four ratios involved are recorded once below; on `ℤ_pˣ` the unramified
character is kept folded, so that `TauCeti.unramifiedCharacter_padicIntUnitsInclusion` applies. -/

/-- `μ_a / 1` sends `p` to `a` and is trivial on `ℤ_pˣ`. -/
private theorem unramifiedCharacter_div_one_values (a : ℚ_[p]ˣ) :
    ((unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1) (padicPrimeUnit p) = a ∧
      ∀ u : ℤ_[p]ˣ, ((unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1)
        (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (0 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- `1 / μ_a` sends `p` to `a⁻¹` and is trivial on `ℤ_pˣ`. -/
private theorem one_div_unramifiedCharacter_values (a : ℚ_[p]ˣ) :
    (1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)) (padicPrimeUnit p) = a⁻¹ ∧
      ∀ u : ℤ_[p]ˣ, (1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ))
        (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (0 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- `ε · 1 / μ_a` sends `p` to `a⁻¹` and is the identity on `ℤ_pˣ`. -/
private theorem normUnitPartCharacter_mul_one_div_unramifiedCharacter_values (a : ℚ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] ℚ_[p] * 1 / (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ))
        (padicPrimeUnit p) = a⁻¹ ∧
      ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] * 1 /
        (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ)) (padicIntUnitsInclusion p u) =
          padicIntUnitsInclusion p u ^ (1 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- `ε μ_a / 1` sends `p` to `a` and is the identity on `ℤ_pˣ`. -/
private theorem normUnitPartCharacter_mul_unramifiedCharacter_div_one_values (a : ℚ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] ℚ_[p] * (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1)
        (padicPrimeUnit p) = a ∧
      ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] *
        (unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ) / 1) (padicIntUnitsInclusion p u) =
          padicIntUnitsInclusion p u ^ (1 : ℤ) :=
  ⟨by simp, fun u ↦ by
    simp [-unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]⟩

/-- If `ε y / x` is the identity on `ℤ_pˣ`, then `x / y` is not `ε` times an algebraic character
`t ↦ t ^ k` with `k ≥ 0`: that would make `ε y / x` the character `t ↦ t ^ (-k)`, which is not the
identity on `ℤ_pˣ`. -/
private theorem div_ne_normUnitPartCharacter_mul_algebraicCharacter {x y : ℚ_[p]ˣ →* ℚ_[p]ˣ}
    {c : ℚ_[p]ˣ} (hp : (normUnitPartCharacter p ℚ_[p] ℚ_[p] * y / x) (padicPrimeUnit p) = c)
    (hu : ∀ u : ℤ_[p]ˣ, (normUnitPartCharacter p ℚ_[p] ℚ_[p] * y / x)
      (padicIntUnitsInclusion p u) = padicIntUnitsInclusion p u ^ (1 : ℤ))
    (m : (ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) → ℕ) :
    x / y ≠ normUnitPartCharacter p ℚ_[p] ℚ_[p] *
      algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] (fun σ ↦ (m σ : ℤ)) := by
  intro he
  have he' := mul_div_eq_inv_of_div_eq_mul he
  rw [← algebraicCharacter_neg] at he'
  have := ((eq_algebraicCharacter_padic_iff hp hu _).1 he').1
  simp only [Pi.neg_apply] at this
  omega

/-- **Generic unramified pairs over `ℚ_p`.** The pair `(μ_a, 1)`, where `μ_a` is the unramified
character `x ↦ a ^ v(x)` of `ℚ_pˣ`, is generic exactly when `a` is none of `1`, `p` and `p⁻¹`. -/
theorem isGenericTriangulineParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsGenericTriangulineParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔
      a ≠ 1 ∧ a ≠ padicPrimeUnit p ∧ a ≠ (padicPrimeUnit p)⁻¹ := by
  have h₁ := unramifiedCharacter_div_one_values a
  have h₂ := normUnitPartCharacter_mul_one_div_unramifiedCharacter_values a
  have h₃ := normUnitPartCharacter_mul_unramifiedCharacter_div_one_values a
  rw [isGenericTriangulineParameter_pair_iff, mem_algebraicCharacters_padic_iff h₁.1 h₁.2,
    mem_algebraicCharacters_padic_iff h₂.1 h₂.2, mem_algebraicCharacters_padic_iff h₃.1 h₃.2,
    zpow_zero, zpow_one, inv_eq_iff_eq_inv]
  tauto

/-- **Regular unramified pairs over `ℚ_p`.** The pair `(μ_a, 1)`, where `μ_a` is the unramified
character `x ↦ a ^ v(x)` of `ℚ_pˣ`, is regular exactly when `a ≠ 1`. -/
theorem isRegularTriangulineParameter_unramifiedCharacter_one_iff (a : ℚ_[p]ˣ) :
    IsRegularTriangulineParameter p ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] ↔
      a ≠ 1 := by
  refine ⟨fun h ha ↦ zero_ne_one (h.injective (MonoidHom.ext fun x ↦ by simp [ha])), fun ha ↦ ?_⟩
  have h₁ := unramifiedCharacter_div_one_values a
  have h₂ := normUnitPartCharacter_mul_one_div_unramifiedCharacter_values a
  have h₃ := one_div_unramifiedCharacter_values a
  have h₄ := normUnitPartCharacter_mul_unramifiedCharacter_div_one_values a
  rw [isRegularTriangulineParameter_pair_iff]
  intro m
  -- Each exceptional ratio would force the exponent `k = m (ofId)` of `x` to be `0` or `-1`.
  refine ⟨⟨fun he ↦ ha ?_, fun he ↦ ?_⟩, ⟨fun he ↦ ha ?_, fun he ↦ ?_⟩⟩
  · -- `μ_a = x ^ (-k)` forces `k = 0` and `a = 1`.
    simpa using ((eq_algebraicCharacter_padic_iff h₁.1 h₁.2 _).1 he).2
  · -- `μ_a = ε x ^ k` would give `ε μ_a⁻¹ = x ^ (-k)`, of exponent `1`.
    exact div_ne_normUnitPartCharacter_mul_algebraicCharacter h₂.1 h₂.2 m he
  · -- `μ_a⁻¹ = x ^ (-k)` forces `k = 0` and `a⁻¹ = 1`.
    simpa using ((eq_algebraicCharacter_padic_iff h₃.1 h₃.2 _).1 he).2
  · -- `μ_a⁻¹ = ε x ^ k` would give `ε μ_a = x ^ (-k)`, of exponent `1`.
    exact div_ne_normUnitPartCharacter_mul_algebraicCharacter h₄.1 h₄.2 m he

/-- **`T₀ⁿ` is strictly smaller than `T_regⁿ`, regular half.** Over `ℚ_p`, the pair `(μ_p, 1)` is
regular; it is not generic by
`TauCeti.not_isGenericTriangulineParameter_unramifiedCharacter_padicPrimeUnit`. -/
theorem isRegularTriangulineParameter_unramifiedCharacter_padicPrimeUnit :
    IsRegularTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] := by
  rw [isRegularTriangulineParameter_unramifiedCharacter_one_iff]
  intro h
  have h' := congrArg Units.val h
  rw [coe_padicPrimeUnit, Units.val_one] at h'
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h')

/-- **`T₀ⁿ` is strictly smaller than `T_regⁿ`, non-generic half.** Over `ℚ_p`, the pair
`(μ_p, 1)` is not generic, since `ε μ_p` is the identity character; it is regular by
`TauCeti.isRegularTriangulineParameter_unramifiedCharacter_padicPrimeUnit`. -/
theorem not_isGenericTriangulineParameter_unramifiedCharacter_padicPrimeUnit :
    ¬IsGenericTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p) : ℚ_[p]ˣ →* ℚ_[p]ˣ), 1] := by
  rw [isGenericTriangulineParameter_unramifiedCharacter_one_iff]
  exact fun h ↦ h.2.1 rfl

end Padic

end TauCeti
