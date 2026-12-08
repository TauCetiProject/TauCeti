/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Overlap
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

/-!
# The average CM character as an induced quadratic character

Let `φ₀` be a complex embedding of a ring `E` on which every automorphism of `ℂ` commutes with
complex conjugation of embeddings (`TauCeti.CMType.StarCompCommute`), such as a CM field. The
automorphisms `σ` of `ℂ` with `σ ∘ φ₀ ∈ {φ₀, conj ∘ φ₀}` form a subgroup
`RingHom.conjPairStabilizer φ₀`, and recording whether `σ` fixes `φ₀` or conjugates it is a
character `RingHom.conjPairSign φ₀` with values `±1`, trivial exactly on the automorphisms fixing
`φ₀`. For a CM field `K` with maximal totally real subfield `K⁺`, the subgroup is the group of
automorphisms fixing the real embedding `φ₀|_{K⁺}`
(`RingHom.mem_conjPairStabilizer_iff_comp_algebraMap`), the image in `Aut(ℂ)` of the absolute
Galois group of `K⁺`, and the character is the quadratic character `χ_{K/K⁺}`.

Inducing this character to `Aut(ℂ)` counts the embeddings that `σ` fixes against those that it
conjugates (`RingHom.two_mul_indClassFun_conjPairSign`): `2 Ind χ (σ) = fix(σ) - swap(σ)`, as
soon as `Aut(ℂ)` acts transitively on the complex embeddings, which holds for every field
algebraic over `ℚ` (`RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic`). Combined with the counting
form `TauCeti.CMType.finsum_averageOverlap` of the average CM character, this expresses the average
in terms of characters: for a CM field `K` of degree `2d`,
`∑_Φ a⁰_Φ = 2^(d-1) (d + Ind_{K⁺}^ℚ χ_{K/K⁺})`, that is
`(2d)⁻¹ ∑_Φ a⁰_Φ = 2^(d-2) (1 + d⁻¹ Ind_{K⁺}^ℚ χ_{K/K⁺})`, the sum running over all `2^d` CM types.

## Main definitions

* `RingHom.conjPairStabilizer φ`: the stabilizer in `Aut(ℂ)` of the conjugate pair
  `{φ, conj ∘ φ}`.
* `RingHom.conjPairSign φ`: its character with values `±1`, equal to `1` exactly on the
  automorphisms fixing `φ`.

## Main results

* `RingHom.mem_conjPairStabilizer_iff_comp_algebraMap`: for a CM field the stabilizer of
  `{φ, conj ∘ φ}` fixes exactly the restriction of `φ` to the maximal totally real subfield.
* `RingHom.two_mul_indClassFun_conjPairSign`: `2 Ind χ (σ) = fix(σ) - swap(σ)`.
* `TauCeti.CMType.finsum_averageOverlap_eq_indClassFun`: the average CM character
  `∑_Φ a⁰_Φ = 2^(d-1) (d + Ind χ)`, and
  `TauCeti.CMType.finsum_averageOverlap_eq_indClassFun_of_isCMField`: its form for a CM field.

## References

* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), Proposition 9.3.1 and its proof.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. 138
  (1993), §0.
-/

public section

open TauCeti TauCeti.CMType

namespace RingHom

variable {E : Type*} [CommRing E]

/-! ### Composition with automorphisms of `ℂ` -/

private theorem mul_comp (σ τ : RingAut ℂ) (φ : E →+* ℂ) :
    ((σ * τ : RingAut ℂ) : ℂ →+* ℂ).comp φ = (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) :=
  RingHom.ext fun _ ↦ rfl

private theorem one_comp (φ : E →+* ℂ) : ((1 : RingAut ℂ) : ℂ →+* ℂ).comp φ = φ :=
  RingHom.ext fun _ ↦ rfl

private theorem inv_comp_eq_iff (τ : RingAut ℂ) {φ ψ : E →+* ℂ} :
    ((τ⁻¹ : RingAut ℂ) : ℂ →+* ℂ).comp φ = ψ ↔ φ = (τ : ℂ →+* ℂ).comp ψ := by
  constructor
  · rintro rfl
    rw [← mul_comp, mul_inv_cancel, one_comp]
  · rintro rfl
    rw [← mul_comp, inv_mul_cancel, one_comp]

private theorem comp_injective (τ : RingAut ℂ) :
    Function.Injective fun φ : E →+* ℂ ↦ (τ : ℂ →+* ℂ).comp φ :=
  fun _ _ h ↦ RingHom.ext fun x ↦ τ.injective (RingHom.congr_fun h x)

variable [StarCompCommute E]

private theorem comp_star (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (σ : ℂ →+* ℂ).comp (star φ) = star ((σ : ℂ →+* ℂ).comp φ) :=
  (StarCompCommute.star_comp (σ : ℂ →+* ℂ) φ).symm

/-- Composing with an automorphism of `ℂ` keeps an embedding non-real. -/
private theorem star_comp_ne (τ : RingAut ℂ) {φ : E →+* ℂ} (hφ : star φ ≠ φ) :
    star ((τ : ℂ →+* ℂ).comp φ) ≠ (τ : ℂ →+* ℂ).comp φ := by
  rw [← comp_star]
  exact (comp_injective τ).ne hφ

/-! ### The stabilizer of a conjugate pair and its quadratic character -/

/-- The stabilizer in `Aut(ℂ)` of the conjugate pair `{φ, conj ∘ φ}` of a complex embedding: the
automorphisms `σ` with `σ ∘ φ = φ` or `σ ∘ φ = conj ∘ φ`. For a CM field these are the
automorphisms fixing the restriction of `φ` to the maximal totally real subfield
(`RingHom.mem_conjPairStabilizer_iff_comp_algebraMap`). -/
def conjPairStabilizer (φ : E →+* ℂ) : Subgroup (RingAut ℂ) where
  carrier := {σ | (σ : ℂ →+* ℂ).comp φ = φ ∨ (σ : ℂ →+* ℂ).comp φ = star φ}
  one_mem' := Or.inl (one_comp φ)
  mul_mem' {σ τ} hσ hτ := by
    simp only [Set.mem_ofPred_eq, mul_comp] at hσ hτ ⊢
    rcases hτ with hτ | hτ
    · rwa [hτ]
    · rw [hτ, comp_star]
      rcases hσ with hσ | hσ
      · exact Or.inr (by rw [hσ])
      · exact Or.inl (by rw [hσ, star_star])
  inv_mem' {σ} hσ := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rcases hσ with hσ | hσ
    · exact Or.inl ((inv_comp_eq_iff σ).mpr hσ.symm)
    · refine Or.inr ((inv_comp_eq_iff σ).mpr ?_)
      rw [comp_star, hσ, star_star]

/-- An automorphism stabilizes the pair `{φ, conj ∘ φ}` when it sends `φ` into it. -/
@[simp]
theorem mem_conjPairStabilizer {φ : E →+* ℂ} {σ : RingAut ℂ} :
    σ ∈ φ.conjPairStabilizer ↔ (σ : ℂ →+* ℂ).comp φ = φ ∨ (σ : ℂ →+* ℂ).comp φ = star φ :=
  Iff.rfl

/-- Two automorphisms define the same coset of the stabilizer of `{φ, conj ∘ φ}` exactly when they
send `φ` to the same pair. -/
private theorem mk_eq_mk_iff {φ : E →+* ℂ} {τ τ' : RingAut ℂ} :
    (τ : RingAut ℂ ⧸ φ.conjPairStabilizer) = τ' ↔
      (τ' : ℂ →+* ℂ).comp φ = (τ : ℂ →+* ℂ).comp φ ∨
        (τ' : ℂ →+* ℂ).comp φ = star ((τ : ℂ →+* ℂ).comp φ) := by
  rw [QuotientGroup.eq, mem_conjPairStabilizer, mul_comp, inv_comp_eq_iff, inv_comp_eq_iff,
    comp_star]

/-- Coset representatives of the stabilizer of `{φ, conj ∘ φ}` send `φ` to distinct embeddings. -/
private theorem out_comp_injective (φ : E →+* ℂ) :
    Function.Injective fun t : RingAut ℂ ⧸ φ.conjPairStabilizer ↦ (t.out : ℂ →+* ℂ).comp φ := by
  intro t t' h
  rw [← QuotientGroup.out_eq' t, ← QuotientGroup.out_eq' t']
  exact mk_eq_mk_iff.mpr (Or.inl h.symm)

/-- With finitely many complex embeddings, the stabilizer of a conjugate pair has finite index. -/
instance [_root_.Finite (E →+* ℂ)] (φ : E →+* ℂ) : φ.conjPairStabilizer.FiniteIndex :=
  have : _root_.Finite (RingAut ℂ ⧸ φ.conjPairStabilizer) :=
    Finite.of_injective _ (out_comp_injective φ)
  Subgroup.finiteIndex_of_finite_quotient

open scoped Classical in
/-- The quadratic character of the stabilizer of the conjugate pair `{φ, conj ∘ φ}`: `1` on the
automorphisms fixing `φ` and `-1` on those sending `φ` to `conj ∘ φ`. For a CM field `K` with
maximal totally real subfield `K⁺` it is the quadratic character `χ_{K/K⁺}`, whose kernel fixes
`φ(K)` inside the group fixing `φ(K⁺)`. -/
noncomputable def conjPairSign (φ : E →+* ℂ) : φ.conjPairStabilizer →* ℤˣ where
  toFun σ := if ((σ : RingAut ℂ) : ℂ →+* ℂ).comp φ = φ then 1 else -1
  map_one' := by simp [one_comp]
  map_mul' := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
    simp only [MulMemClass.mk_mul_mk, mul_comp]
    rcases hτ with hτ | hτ
    · simp [hτ]
    · by_cases hφ : star φ = φ
      · simp [hτ, hφ]
      rcases hσ with hσ | hσ
      · simp [hτ, hσ, comp_star, hφ]
      · simp [hτ, hσ, comp_star, hφ]

/-- The quadratic character is trivial exactly on the automorphisms fixing `φ`. -/
@[simp]
theorem conjPairSign_eq_one_iff {φ : E →+* ℂ} {σ : φ.conjPairStabilizer} :
    φ.conjPairSign σ = 1 ↔ ((σ : RingAut ℂ) : ℂ →+* ℂ).comp φ = φ := by
  classical
  simp only [conjPairSign, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h <;> simp [h]

/-- The quadratic character is `-1` exactly on the automorphisms sending `φ` to `conj ∘ φ`, when
`φ` is not real. -/
theorem conjPairSign_eq_neg_one_iff {φ : E →+* ℂ} (hφ : star φ ≠ φ) {σ : φ.conjPairStabilizer} :
    φ.conjPairSign σ = -1 ↔ ((σ : RingAut ℂ) : ℂ →+* ℂ).comp φ = star φ := by
  classical
  obtain ⟨σ, hσ | hσ⟩ := σ
  · simp only [conjPairSign, MonoidHom.coe_mk, OneHom.coe_mk, hσ, ↓reduceIte]
    exact iff_of_false (by decide) (Ne.symm hφ)
  · simp [conjPairSign, hσ, hφ]

/-! ### The induced quadratic character -/

open scoped Classical in
/-- The signed count `[σ ∘ φ = φ] - [σ ∘ φ = conj ∘ φ]` of an embedding, which is unchanged by
conjugating the embedding. -/
private theorem signedCount_star {k : Type*} [Ring k] (σ : RingAut ℂ) (φ : E →+* ℂ) :
    (((if (σ : ℂ →+* ℂ).comp (star φ) = star φ then 1 else 0) -
      (if (σ : ℂ →+* ℂ).comp (star φ) = star (star φ) then 1 else 0) : k)) =
      (if (σ : ℂ →+* ℂ).comp φ = φ then 1 else 0) -
        (if (σ : ℂ →+* ℂ).comp φ = star φ then 1 else 0) := by
  simp only [comp_star, star_inj, star_star]
  rw [show (star ((σ : ℂ →+* ℂ).comp φ) = φ) ↔ ((σ : ℂ →+* ℂ).comp φ = star φ) from
    star_eq_iff_star_eq.trans eq_comm]

open scoped Classical in
/-- The summand of the induced quadratic character at a representative `τ` is the signed count of
the embedding `τ ∘ φ`. -/
private theorem indTerm_conjPairSign {k : Type*} [Ring k] {φ : E →+* ℂ} (hφ : star φ ≠ φ)
    (σ τ : RingAut ℂ) :
    Function.indTerm (fun h ↦ ((φ.conjPairSign h : ℤ) : k)) σ τ =
      (if (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) = (τ : ℂ →+* ℂ).comp φ then 1 else 0) -
        (if (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) = star ((τ : ℂ →+* ℂ).comp φ)
          then 1 else 0) := by
  classical
  -- `τ⁻¹στ` sends `φ` to `ψ` exactly when `σ` sends `τ ∘ φ` to `τ ∘ ψ`.
  have key (ψ : E →+* ℂ) : ((τ⁻¹ * σ * τ : RingAut ℂ) : ℂ →+* ℂ).comp φ = ψ ↔
      (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) = (τ : ℂ →+* ℂ).comp ψ := by
    rw [mul_comp, mul_comp, inv_comp_eq_iff]
  have hne := star_comp_ne τ hφ
  rw [Function.indTerm_apply]
  by_cases h₁ : (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) = (τ : ℂ →+* ℂ).comp φ
  · have hmem : τ⁻¹ * σ * τ ∈ φ.conjPairStabilizer := Or.inl ((key φ).mpr h₁)
    simp [hmem, h₁, Ne.symm hne, (conjPairSign_eq_one_iff (σ := ⟨_, hmem⟩)).mpr ((key φ).mpr h₁)]
  · by_cases h₂ : (σ : ℂ →+* ℂ).comp ((τ : ℂ →+* ℂ).comp φ) = star ((τ : ℂ →+* ℂ).comp φ)
    · have h₂' : ((τ⁻¹ * σ * τ : RingAut ℂ) : ℂ →+* ℂ).comp φ = star φ := by
        rw [key, comp_star]
        exact h₂
      have hmem : τ⁻¹ * σ * τ ∈ φ.conjPairStabilizer := Or.inr h₂'
      simp [hmem, h₂, hne, (conjPairSign_eq_neg_one_iff hφ (σ := ⟨_, hmem⟩)).mpr h₂']
    · have hmem : τ⁻¹ * σ * τ ∉ φ.conjPairStabilizer := by
        rw [mem_conjPairStabilizer, key, key, comp_star]
        exact not_or.mpr ⟨h₁, h₂⟩
      simp [hmem, h₁, h₂]

/-- **The induced quadratic character counts fixed against conjugated embeddings.** If `φ₀` is not
real and every complex embedding of `E` is `τ ∘ φ₀` for some automorphism `τ` of `ℂ`, then for every
`σ ∈ Aut(ℂ)`, twice the character `Ind χ` induced from the quadratic character of the stabilizer of
`{φ₀, conj ∘ φ₀}` is the number `fix(σ)` of embeddings with `σ ∘ φ = φ` minus the number `swap(σ)`
of embeddings with `σ ∘ φ = conj ∘ φ`. -/
theorem two_mul_indClassFun_conjPairSign {k : Type*} [Ring k] [_root_.Finite (E →+* ℂ)]
    {φ₀ : E →+* ℂ} (hφ₀ : star φ₀ ≠ φ₀)
    (htrans : ∀ φ : E →+* ℂ, ∃ τ : RingAut ℂ, (τ : ℂ →+* ℂ).comp φ₀ = φ) (σ : RingAut ℂ) :
    2 * φ₀.conjPairStabilizer.indClassFun (fun h ↦ ((φ₀.conjPairSign h : ℤ) : k)) σ =
      Nat.card {φ : E →+* ℂ // (σ : ℂ →+* ℂ).comp φ = φ} -
        Nat.card {φ : E →+* ℂ // (σ : ℂ →+* ℂ).comp φ = star φ} := by
  classical
  let := Fintype.ofFinite (RingAut ℂ ⧸ φ₀.conjPairStabilizer)
  let := Fintype.ofFinite (E →+* ℂ)
  let s : (E →+* ℂ) → k := fun φ ↦ (if (σ : ℂ →+* ℂ).comp φ = φ then 1 else 0) -
    (if (σ : ℂ →+* ℂ).comp φ = star φ then 1 else 0)
  let y : RingAut ℂ ⧸ φ₀.conjPairStabilizer → E →+* ℂ := fun t ↦ (t.out : ℂ →+* ℂ).comp φ₀
  -- Each coset contributes the embeddings `y t` and `conj ∘ y t`, and these exhaust all embeddings
  -- exactly once.
  let e : (RingAut ℂ ⧸ φ₀.conjPairStabilizer) ⊕ (RingAut ℂ ⧸ φ₀.conjPairStabilizer) →
    E →+* ℂ := Sum.elim y (star ∘ y)
  have hstar (t : RingAut ℂ ⧸ φ₀.conjPairStabilizer) : star (y t) ≠ y t := star_comp_ne t.out hφ₀
  have hmk (t t' : RingAut ℂ ⧸ φ₀.conjPairStabilizer) (h : y t' = y t ∨ y t' = star (y t)) :
      t = t' := by
    rw [← QuotientGroup.out_eq' t, ← QuotientGroup.out_eq' t']
    exact mk_eq_mk_iff.mpr h
  have he : Function.Bijective e := by
    refine ⟨?_, fun φ ↦ ?_⟩
    · rintro (t | t) (t' | t') h <;> simp only [e, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
      · exact hmk _ _ (Or.inl h.symm)
      · obtain rfl := hmk _ _ (Or.inr h)
        exact hstar _ h.symm
      · obtain rfl := hmk _ _ (Or.inr h.symm)
        exact hstar _ h
      · exact hmk _ _ (Or.inl (star_injective h).symm)
    · obtain ⟨τ, rfl⟩ := htrans φ
      have hτ := (mk_eq_mk_iff (φ := φ₀)).mp
        (QuotientGroup.out_eq' (τ : RingAut ℂ ⧸ φ₀.conjPairStabilizer)).symm
      rcases hτ with hτ | hτ
      · exact ⟨Sum.inl τ, hτ⟩
      · exact ⟨Sum.inr τ, by simp [e, y, hτ]⟩
  rw [Subgroup.indClassFun_eq_sum_of_smul_eq_self_mem _ _ _ Finset.univ fun _ _ ↦
    Finset.mem_univ _, Finset.mul_sum]
  calc ∑ t : RingAut ℂ ⧸ φ₀.conjPairStabilizer,
        2 * Function.indTerm (fun h ↦ ((φ₀.conjPairSign h : ℤ) : k)) σ t.out
      = ∑ t, (s (e (Sum.inl t)) + s (e (Sum.inr t))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [indTerm_conjPairSign hφ₀, two_mul]
        simp only [e, s, y, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, signedCount_star]
    _ = ∑ φ, s φ := by
        rw [Finset.sum_add_distrib, ← Fintype.sum_sum_type (fun u ↦ s (e u))]
        exact he.sum_comp s
    _ = _ := by
        simp [s, Finset.sum_sub_distrib, Finset.sum_boole, Nat.card_eq_fintype_card,
          Fintype.card_subtype]

/-! ### CM fields -/

section IsCMField

open NumberField

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [IsCMField K]

/-- **The stabilizer of a conjugate pair fixes the real subfield.** For a CM field `K` with maximal
totally real subfield `K⁺`, an automorphism `σ` of `ℂ` stabilizes `{φ, conj ∘ φ}` exactly when it
fixes the real embedding `φ|_{K⁺}`. -/
theorem mem_conjPairStabilizer_iff_comp_algebraMap {φ : K →+* ℂ} {σ : RingAut ℂ} :
    σ ∈ φ.conjPairStabilizer ↔
      (σ : ℂ →+* ℂ).comp (φ.comp (algebraMap (maximalRealSubfield K) K)) =
        φ.comp (algebraMap (maximalRealSubfield K) K) := by
  let F := maximalRealSubfield K
  rw [mem_conjPairStabilizer, ← RingHom.comp_assoc]
  constructor
  · -- `conj ∘ φ` agrees with `φ` on the totally real subfield.
    have hreal : star (φ.comp (algebraMap F K)) = φ.comp (algebraMap F K) :=
      ComplexEmbedding.isReal_iff.mp
        (InfinitePlace.isReal_mk_iff.mp (IsTotallyReal.isReal (InfinitePlace.mk _)))
    rintro (h | h) <;> rw [h]
    rw [← RingHom.star_comp_right, hreal]
  · -- Two embeddings agreeing on `K⁺` differ by an element of `Gal(K/K⁺) = {1, conj}`.
    intro h
    let : Algebra F ℂ := (φ.comp (algebraMap F K)).toAlgebra
    let f : K →ₐ[F] ℂ := { φ with commutes' := fun _ ↦ rfl }
    let g : K →ₐ[F] ℂ := { (σ : ℂ →+* ℂ).comp φ with commutes' := fun r ↦ RingHom.congr_fun h r }
    obtain ⟨τ, hτ⟩ := f.exists_comp_eq_of_normal g
    have hcard : Nat.card Gal(K/F) = 2 :=
      (Algebra.IsQuadraticExtension.finrank_eq_two F K) ▸ IsGalois.card_aut_eq_finrank F K
    rcases eq_or_ne τ 1 with rfl | hτ1
    · exact Or.inl (RingHom.ext fun x ↦ (AlgHom.congr_fun hτ x).symm)
    · obtain rfl : τ = IsCMField.complexConj K :=
        ((Nat.card_eq_two_iff' 1).mp hcard).unique hτ1 (IsCMField.complexConj_ne_one K)
      exact Or.inr (RingHom.ext fun x ↦ (AlgHom.congr_fun hτ x).symm.trans
        (IsCMField.complexEmbedding_complexConj K φ x))

end IsCMField

end RingHom

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [StarCompCommute E]

/-- **The average CM character in terms of characters.** Let `E` have `2d` complex embeddings,
all of the form `τ ∘ φ₀` for automorphisms `τ` of `ℂ` and a non-real embedding `φ₀`. Then the
averaged overlaps of all `2^d` CM types sum to `2^(d-1) (d + Ind χ)`, where `Ind χ` is induced from
the quadratic character `χ` of the stabilizer of `{φ₀, conj ∘ φ₀}`. For a CM field this is
`TauCeti.CMType.finsum_averageOverlap_eq_indClassFun_of_isCMField`. -/
theorem finsum_averageOverlap_eq_indClassFun [Finite (E →+* ℂ)] {d : ℕ}
    (hd : Nat.card (E →+* ℂ) = 2 * d) {φ₀ : E →+* ℂ} (hφ₀ : star φ₀ ≠ φ₀)
    (htrans : ∀ φ : E →+* ℂ, ∃ τ : RingAut ℂ, (τ : ℂ →+* ℂ).comp φ₀ = φ) (σ : RingAut ℂ) :
    ∑ᶠ Φ : CMType E, averageOverlap Φ σ =
      2 ^ d / 2 *
        (d + φ₀.conjPairStabilizer.indClassFun (fun h ↦ ((φ₀.conjPairSign h : ℤ) : ℚ)) σ) := by
  have : Nonempty (CMType E) := nonempty_iff.mpr fun φ ↦ by
    obtain ⟨τ, rfl⟩ := htrans φ
    exact RingHom.star_comp_ne τ hφ₀
  rw [finsum_averageOverlap hd]
  linear_combination (-(2 : ℚ) ^ d / 4) *
    RingHom.two_mul_indClassFun_conjPairSign (k := ℚ) hφ₀ htrans σ

/-- **The average CM character of a CM field.** For a CM field `K` of degree `2d` and any complex
embedding `φ₀`, the averaged overlaps of all `2^d` CM types of `K` sum to `2^(d-1) (d + Ind χ)`,
where `χ` is the quadratic character of the stabilizer of `{φ₀, conj ∘ φ₀}`, the group of
automorphisms of `ℂ` fixing `φ₀` on the maximal totally real subfield `K⁺`
(`RingHom.mem_conjPairStabilizer_iff_comp_algebraMap`). Dividing by `2d` gives the identity
`(2d)⁻¹ ∑_Φ a⁰_Φ = 2^(d-2) (1 + d⁻¹ Ind_{K⁺}^ℚ χ_{K/K⁺})`. -/
theorem finsum_averageOverlap_eq_indClassFun_of_isCMField {K : Type*} [Field K] [NumberField K]
    [NumberField.IsCMField K] {d : ℕ} (hd : Module.finrank ℚ K = 2 * d) (φ₀ : K →+* ℂ)
    (σ : RingAut ℂ) :
    ∑ᶠ Φ : CMType K, averageOverlap Φ σ =
      2 ^ d / 2 *
        (d + φ₀.conjPairStabilizer.indClassFun (fun h ↦ ((φ₀.conjPairSign h : ℤ) : ℚ)) σ) :=
  finsum_averageOverlap_eq_indClassFun
    (by rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, hd])
    ((Classical.arbitrary (CMType K)).ringHom_star_ne_self φ₀)
    (RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic φ₀) σ

end TauCeti.CMType
