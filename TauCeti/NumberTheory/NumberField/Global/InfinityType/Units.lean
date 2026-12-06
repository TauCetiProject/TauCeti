/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.BaseChange

import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# Infinity types trivial on a finite-index group of units

An algebraic infinity type `μ` of a number field `K`, an integer exponent at each embedding
`σ : K →+* ℂ`, has the monomial `x ↦ ∏_σ σ(x) ^ μ(σ)` on `Kˣ`. This file proves **Weil's
classification** of the types whose monomial is trivial on a finite-index subgroup of the units
of `K`: they are exactly the norm pullbacks of types `μ₀` of the largest totally real or CM
subfield `E_K` (`TauCeti.NumberField.maximalRealOrCMSubfield K`) whose conjugate sums
`μ₀(σ) + μ₀(conj ∘ σ)` do not depend on `σ`. When `K` has no CM subfield, they are exactly the
constant types. The infinity type of an algebraic Hecke character is trivial on a finite-index
group of units
(`TauCeti.GlobalNumberFields.HeckeCharacter.finiteIndex_embeddingCharacter_units_ker`), so it has
this form.

## Main results

All in the namespace `TauCeti.GlobalNumberFields.AlgebraicInfinityType`:

* `forall_norm_embeddingCharacter_units_eq_one_iff`: the monomial has absolute value one on all
  units exactly when the conjugate sum is constant.
* `exists_forall_add_apply_comp_eq_of_finiteIndex`: a type trivial on a finite-index group of
  units has a constant conjugate sum for every complex conjugation of an algebraically closed
  field.
* `finiteIndex_embeddingCharacter_units_ker_baseChange`: norm pullbacks from totally real or CM
  subfields of types with constant conjugate sum are trivial on a finite-index group of units.
* `finiteIndex_embeddingCharacter_units_ker_iff`: **Weil's classification**, the types trivial
  on a finite-index group of units are the norm pullbacks from `E_K` of types with constant
  conjugate sum.
* `finiteIndex_embeddingCharacter_units_ker_iff_of_forall_not_isCMField`: without a CM
  subfield, they are the constant types.

## Implementation notes

The forward direction has three steps.

* *Dirichlet's unit theorem.* The monomial of `μ` has absolute value one on every unit if and
  only if the conjugate sum `μ(σ) + μ(conj ∘ σ)` is a constant `w`. Indeed
  `2 log |∏_σ σ(u) ^ μ(σ)| = ∑_v s_v · mult(v) log v(u)`, summed over the infinite places, with
  `s_v` the conjugate sum at `v`. The vectors `(mult(v) log v(u))_v` span the trace-zero
  hyperplane (Mathlib's `NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top`), so
  this vanishes for all units exactly when `s` is constant.
* *Galois twisting.* Fix an algebraically closed field `Ω` of characteristic zero and an
  embedding `ι₀ : Ω →+* ℂ`, and transport `μ` to the embeddings `τ : K →+* Ω`. If the monomial
  is trivial on a finite-index group of units then every value `∏_τ τ(u) ^ μ(ι₀ ∘ τ)` is a root
  of unity in `Ω`, and stays one after any other embedding `ι : Ω →+* ℂ`. The first step for
  `ι` then gives `μ(ι₀ ∘ c ∘ τ) + μ(ι₀ ∘ τ) = w` for the complex conjugation `c` of `ι`, with the
  same `w` for all `c` by summing over `τ`.
* *Artin–Weil factorization.* For `Ω` an algebraic closure of `ℚ`, this relation for every
  complex conjugation makes `μ` depend only on the restriction of `σ` to `E_K`, and makes it
  constant if `K` has no CM subfield
  (`TauCeti.NumberField.apply_eq_apply_of_eqOn_maximalRealOrCMSubfield`).

Conversely, let `F` be totally real or CM, with complex conjugation `s` (the identity when `F` is
totally real), and `μ₀` a type of `F` with constant conjugate sum `w`. Its monomial `χ`
satisfies `χ(u) χ(s u) = N(u) ^ w = ± 1`, while `u / s(u)` is a root of unity, so `χ(u)` has
order dividing `4` times the number of roots of unity in `F`. Pulling back along the norm, the
same holds for the pullback of `μ₀` to any `K ⊇ F`.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proceedings of the International Symposium on Algebraic Number Theory,
  Tokyo–Nikko, 1955.
* J. S. Milne, *Complex Multiplication*, Chapter I, §4, infinity types.
* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding NumberField.Units
  NumberField.Units.dirichletUnitTheorem TauCeti.NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K]

/-! ### Constant conjugate sums and Dirichlet's unit theorem -/

/-- The conjugate sum of `μ` at the embedding of an infinite place. -/
private noncomputable def placeConjSum (μ : AlgebraicInfinityType K) (v : InfinitePlace K) : ℤ :=
  μ v.embedding + μ (conjugate v.embedding)

/-- The conjugate sum at an embedding is the conjugate sum at its place. -/
private theorem add_apply_conjugate_eq_placeConjSum (μ : AlgebraicInfinityType K)
    (σ : K →+* ℂ) : μ σ + μ (conjugate σ) = placeConjSum μ (mk σ) := by
  have h := mk_eq_iff.mp (mk_embedding (mk σ))
  rw [placeConjSum]
  generalize (mk σ).embedding = e at h ⊢
  rcases h with rfl | rfl
  · rfl
  · rw [involutive_conjugate K e, add_comm]

variable [NumberField K]

/-- Twice the logarithm of the absolute value of the embedding monomial, as a sum over the
infinite places weighted by the conjugate sums. -/
private theorem two_mul_log_norm_embeddingCharacter (μ : AlgebraicInfinityType K) (x : Kˣ) :
    2 * Real.log ‖(μ.embeddingCharacter x : ℂ)‖ =
      ∑ v : InfinitePlace K, (placeConjSum μ v : ℝ) * (v.mult * Real.log (v x)) := by
  classical
  have hx (σ : K →+* ℂ) : ‖σ (x : K)‖ ^ μ σ ≠ 0 := zpow_ne_zero _ (by simp)
  rw [coe_embeddingCharacter_apply, norm_prod,
    Real.log_prod fun σ _ ↦ by rw [norm_zpow]; exact hx σ]
  simp_rw [norm_zpow, Real.log_zpow]
  -- Symmetrize under complex conjugation of embeddings, which preserves `‖σ x‖`.
  have hsym : ∑ σ : K →+* ℂ, (μ σ : ℝ) * Real.log ‖σ (x : K)‖ =
      ∑ σ : K →+* ℂ, (μ (conjugate σ) : ℝ) * Real.log ‖σ (x : K)‖ := by
    refine Fintype.sum_equiv (involutive_conjugate K).toPerm _ _ fun σ ↦ ?_
    simp [Function.Involutive.coe_toPerm, involutive_conjugate K σ]
  rw [two_mul]
  nth_rw 2 [hsym]
  -- Group the embeddings by their places; each fibre has `mult v` elements.
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise Finset.univ mk]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfib : ∀ σ ∈ ({σ | mk σ = v} : Finset (K →+* ℂ)),
      (μ σ : ℝ) * Real.log ‖σ (x : K)‖ + (μ (conjugate σ) : ℝ) * Real.log ‖σ (x : K)‖ =
        (placeConjSum μ v : ℝ) * Real.log (v x) := fun σ hσ ↦ by
    obtain rfl := (Finset.mem_filter.mp hσ).2
    rw [← add_mul, ← Int.cast_add, add_apply_conjugate_eq_placeConjSum, apply]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
  ring

/-- **The embedding monomial has absolute value one on all units exactly when the conjugate sum
is constant.** For an algebraic infinity type `μ` of a number field, `|∏_σ σ(u) ^ μ(σ)| = 1` for
every unit `u` if and only if `μ(σ) + μ(conj ∘ σ)` does not depend on `σ`. At a real embedding
the conjugate sum is `2 μ(σ)`. The forward direction is Dirichlet's unit theorem. -/
theorem forall_norm_embeddingCharacter_units_eq_one_iff (μ : AlgebraicInfinityType K) :
    (∀ u : (𝓞 K)ˣ,
      ‖(μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : ℂ)‖ = 1) ↔
      ∃ w : ℤ, ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w := by
  classical
  constructor
  · intro h
    have hzero (u : (𝓞 K)ˣ) :
        ∑ v, (placeConjSum μ v : ℝ) * (v.mult * Real.log (v (u : K))) = 0 := by
      have h2 :=
        two_mul_log_norm_embeddingCharacter μ (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)
      rw [h u, Real.log_one, mul_zero] at h2
      simpa using h2.symm
    refine ⟨placeConjSum μ w₀, fun σ ↦ ?_⟩
    rw [add_apply_conjugate_eq_placeConjSum]
    -- The functional `y ↦ ∑_{v ≠ w₀} (s_v - s_{w₀}) y_v` vanishes on the unit lattice, which
    -- spans the logarithmic space; so all its coefficients vanish.
    let c : {v : InfinitePlace K // v ≠ w₀} → ℝ :=
      fun v ↦ placeConjSum μ v - placeConjSum μ w₀
    let f : logSpace K →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ c
    have hker : Submodule.span ℝ (unitLattice K : Set (logSpace K)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨u, -, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ v, Additive.ofMul v = u := ⟨u.toMul, rfl⟩
      have h0 := hzero u
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h0
      simp only [SetLike.mem_coe, LinearMap.mem_ker, f, Fintype.linearCombination_apply, c,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        AddMonoidHom.coe_toIntLinearMap, sum_logEmbedding_component]
      simp only [logEmbedding_component, mul_comm _ (placeConjSum μ _ : ℝ)]
      linear_combination h0
    by_cases hσ : mk σ = w₀
    · rw [hσ]
    · have := hker ((unitLattice_span_eq_top K).symm ▸ Submodule.mem_top :
        (Pi.single ⟨mk σ, hσ⟩ 1 : logSpace K) ∈
          Submodule.span ℝ (unitLattice K : Set (logSpace K)))
      simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Pi.single_apply, smul_eq_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, f, c] at this
      exact_mod_cast sub_eq_zero.mp this
  · rintro ⟨w, hw⟩ u
    have := two_mul_log_norm_embeddingCharacter μ (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)
    have hs (v : InfinitePlace K) : placeConjSum μ v = w := by
      rw [← mk_embedding v, ← add_apply_conjugate_eq_placeConjSum, hw]
    simp only [hs, ← Finset.mul_sum, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, sum_mult_mul_log, mul_zero] at this ⊢
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (Units.ne_zero _)) (by linarith)

/-- An infinity type trivial on a finite-index subgroup of units has embedding monomial of
absolute value one on every unit. -/
theorem norm_embeddingCharacter_units_eq_one_of_finiteIndex (μ : AlgebraicInfinityType K)
    (hμ : (μ.embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex)
    (u : (𝓞 K)ˣ) :
    ‖(μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : ℂ)‖ = 1 := by
  set f := μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
  refine Complex.norm_eq_one_of_pow_eq_one (n := f.ker.index) ?_
    Subgroup.FiniteIndex.index_ne_zero
  simpa [f] using congrArg Units.val (MonoidHom.mem_ker.mp (f.ker.pow_index_mem u))

/-! ### Every complex conjugation -/

section Galois

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- Two constant conjugate sums of a function on embeddings, for two automorphisms, agree: both
are `2 / [K : ℚ]` times the total sum. -/
private theorem eq_of_forall_add_apply_comp_eq [IsAlgClosed Ω] {m : (K →+* Ω) → ℤ}
    {c c' : Gal(Ω/ℚ)} {a b : ℤ} (ha : ∀ τ, m ((c : Ω →+* Ω).comp τ) + m τ = a)
    (hb : ∀ τ, m ((c' : Ω →+* Ω).comp τ) + m τ = b) : a = b := by
  have hsum (g : Gal(Ω/ℚ)) : ∑ τ : K →+* Ω, m ((g : Ω →+* Ω).comp τ) = ∑ τ, m τ := by
    refine Fintype.sum_bijective (fun τ ↦ (g : Ω →+* Ω).comp τ) ?_ _ m fun _ ↦ rfl
    exact Finite.injective_iff_bijective.mp fun τ τ' h ↦ RingHom.ext fun x ↦
      g.injective congr($h x)
  have hcard : (Fintype.card (K →+* Ω) : ℤ) ≠ 0 := by
    rw [Embeddings.card]
    exact_mod_cast Module.finrank_pos.ne'
  have h2 (g : Gal(Ω/ℚ)) (e : ℤ) (he : ∀ τ, m ((g : Ω →+* Ω).comp τ) + m τ = e) :
      Fintype.card (K →+* Ω) * e = 2 * ∑ τ, m τ := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl
      fun τ _ ↦ he τ, Finset.sum_add_distrib, hsum, two_mul]
  exact mul_left_cancel₀ hcard ((h2 c a ha).trans (h2 c' b hb).symm)

/-- The embedding monomial of a type transported along `ι : Ω →+* ℂ` is the image under `ι` of
the corresponding monomial in `Ω`. -/
private theorem coe_embeddingCharacter_comp_symm [IsAlgClosed Ω] (ι : Ω →+* ℂ)
    (m : (K →+* Ω) → ℤ) (x : Kˣ) :
    (embeddingCharacter (m ∘ (Equiv.ofBijective _ (ι.comp_left_bijective (K := K))).symm) x :
        ℂ) =
      ι (∏ τ : K →+* Ω, τ (x : K) ^ m τ) := by
  rw [coe_embeddingCharacter_apply, map_prod]
  refine (Fintype.prod_equiv (Equiv.ofBijective _ (ι.comp_left_bijective (K := K))) _ _
    fun τ ↦ ?_).symm
  simp [map_zpow₀]

/-- **A type trivial on a finite-index group of units has a constant conjugate sum for every
complex conjugation.** Let `Ω` be algebraically closed of characteristic zero and
`ι₀ : Ω →+* ℂ`. If the monomial of `μ` is trivial on a finite-index subgroup of the units, then
`μ(ι₀ ∘ c ∘ τ) + μ(ι₀ ∘ τ)` is one integer `w` for all embeddings `τ : K →+* Ω` and all complex
conjugations `c` of `Ω`, the automorphisms with `ι ∘ c = conj ∘ ι` for some `ι : Ω →+* ℂ`. -/
theorem exists_forall_add_apply_comp_eq_of_finiteIndex [IsAlgClosed Ω]
    (μ : AlgebraicInfinityType K)
    (hμ : (μ.embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex)
    (ι₀ : Ω →+* ℂ) :
    ∃ w : ℤ, ∀ c ∈ complexConjugations Ω, ∀ τ : K →+* Ω,
      μ (ι₀.comp ((c : Ω →+* Ω).comp τ)) + μ (ι₀.comp τ) = w := by
  set m : (K →+* Ω) → ℤ := fun τ ↦ μ (ι₀.comp τ)
  set f := μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
  -- The monomial of `m` in `Ω` takes values in roots of unity on units.
  have hroot (u : (𝓞 K)ˣ) :
      (∏ τ : K →+* Ω, τ (Units.map (algebraMap (𝓞 K) K).toMonoidHom u : K) ^ m τ) ^
        f.ker.index = 1 := by
    apply ι₀.injective
    have hμ' : μ = m ∘ (Equiv.ofBijective _ (ι₀.comp_left_bijective (K := K))).symm := by
      funext σ
      exact congrArg μ
        (Equiv.ofBijective_apply_symm_apply _ (ι₀.comp_left_bijective (K := K)) σ).symm
    have h1 := MonoidHom.mem_ker.mp (f.ker.pow_index_mem u)
    have h2 :=
      coe_embeddingCharacter_comp_symm ι₀ m (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)
    rw [← hμ'] at h2
    rw [map_pow, map_one, ← h2]
    simpa [f] using congrArg Units.val h1
  -- Each complex conjugation `c`, conjugation for `ι`, has a constant conjugate sum.
  have hconst (c : Gal(Ω/ℚ)) (hc : c ∈ complexConjugations Ω) :
      ∃ w : ℤ, ∀ τ, m ((c : Ω →+* Ω).comp τ) + m τ = w := by
    obtain ⟨ι, hι⟩ := mem_complexConjugations_iff.mp hc
    set e := Equiv.ofBijective _ (ι.comp_left_bijective (K := K))
    obtain ⟨w, hw⟩ := (forall_norm_embeddingCharacter_units_eq_one_iff (m ∘ e.symm)).mp fun u ↦ by
      refine Complex.norm_eq_one_of_pow_eq_one (n := f.ker.index) ?_
        Subgroup.FiniteIndex.index_ne_zero
      rw [coe_embeddingCharacter_comp_symm, ← map_pow, hroot u, map_one]
    refine ⟨w, fun τ ↦ ?_⟩
    have := hw (ι.comp τ)
    have hconj : conjugate (ι.comp τ) = ι.comp ((c : Ω →+* Ω).comp τ) := by
      rw [← conjugate_comp, hι, RingHom.comp_assoc]
    rw [hconj] at this
    simpa [e, add_comm] using this
  -- The constants agree for all complex conjugations.
  rcases (complexConjugations Ω).eq_empty_or_nonempty with hΩ | ⟨c₀, hc₀⟩
  · exact ⟨0, fun c hc ↦ by simp [hΩ] at hc⟩
  obtain ⟨w, hw⟩ := hconst c₀ hc₀
  refine ⟨w, fun c hc τ ↦ ?_⟩
  obtain ⟨w', hw'⟩ := hconst c hc
  exact (hw' τ).trans (eq_of_forall_add_apply_comp_eq hw' hw)

end Galois

/-- A type trivial on a finite-index group of units depends only on the restriction of an
embedding to `E_K`. -/
private theorem apply_eq_apply_of_finiteIndex_of_eqOn (μ : AlgebraicInfinityType K)
    (hμ : (μ.embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex)
    {σ σ' : K →+* ℂ} (h : ∀ x ∈ maximalRealOrCMSubfield K, σ x = σ' x) : μ σ = μ σ' := by
  let ι : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨w, hw⟩ := exists_forall_add_apply_comp_eq_of_finiteIndex μ hμ ι
  obtain ⟨τ, rfl⟩ := (ι.comp_left_bijective (K := K)).2 σ
  obtain ⟨τ', rfl⟩ := (ι.comp_left_bijective (K := K)).2 σ'
  exact TauCeti.NumberField.apply_eq_apply_of_eqOn_maximalRealOrCMSubfield
    (m := fun τ ↦ μ (ι.comp τ)) hw fun x hx ↦ ι.injective (h x hx)

/-! ### Norm pullbacks from totally real or CM subfields -/

section BaseChange

variable {F : Type*} [Field F] [NumberField F]

/-- If an automorphism `s` of `F` induces complex conjugation along every embedding, and `μ₀` has
constant conjugate sum `w`, then `χ(x) χ(s x) = N(x) ^ w` for the embedding monomial `χ`. -/
private theorem embeddingCharacter_mul_embeddingCharacter_map_eq (μ₀ : AlgebraicInfinityType F)
    {w : ℤ} (hw : ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) (s : F ≃+* F)
    (hs : ∀ σ : F →+* ℂ, σ.comp (s : F →+* F) = conjugate σ) (x : Fˣ) :
    (μ₀.embeddingCharacter x : ℂ) * μ₀.embeddingCharacter (Units.map (s : F →* F) x) =
      ((Algebra.norm ℚ (x : F) : ℚ) : ℂ) ^ w := by
  have hx (σ : F →+* ℂ) : σ (x : F) ≠ 0 := by simp
  have hnorm : ((Algebra.norm ℚ (x : F) : ℚ) : ℂ) = ∏ σ : F →+* ℂ, σ x := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ by
      simp [RingHom.equivRatAlgHom_apply]).symm
  have hconj : ∏ σ : F →+* ℂ, σ (s x) ^ μ₀ σ =
      ∏ σ : F →+* ℂ, σ x ^ μ₀ (conjugate σ) := by
    refine Fintype.prod_equiv (involutive_conjugate F).toPerm _ _ fun σ ↦ ?_
    rw [Function.Involutive.coe_toPerm, involutive_conjugate F σ, ← hs σ, RingHom.comp_apply,
      RingEquiv.coe_toRingHom]
  rw [coe_embeddingCharacter_apply, coe_embeddingCharacter_apply, Units.coe_map,
    MonoidHom.coe_ofClass, hconj, ← Finset.prod_mul_distrib, hnorm, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [← zpow_add₀ (hx σ), hw]

/-- Under the hypotheses of `embeddingCharacter_mul_embeddingCharacter_map_eq`, the embedding
monomial of every unit of `F` is a root of unity of order dividing four times the number of roots
of unity in `F`. -/
private theorem embeddingCharacter_units_pow_eq_one (μ₀ : AlgebraicInfinityType F)
    {w : ℤ} (hw : ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) (s : F ≃+* F)
    (hs : ∀ σ : F →+* ℂ, σ.comp (s : F →+* F) = conjugate σ) (u : (𝓞 F)ˣ) :
    μ₀.embeddingCharacter (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) ^
      (4 * torsionOrder F) = 1 := by
  set ι := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  set χ := μ₀.embeddingCharacter
  set su := Units.map (RingOfIntegers.mapRingEquiv s : 𝓞 F →* 𝓞 F) u
  have hsu : ι su = Units.map (s : F →* F) (ι u) := Units.ext (by simp [ι, su])
  -- `u / s(u)` has absolute value one at every place, so it is a root of unity.
  have htors : u * su⁻¹ ∈ torsion F := by
    refine (mem_torsion F).mpr fun v ↦ ?_
    have hv : v (s (u : F)) = v (u : F) := by
      have h := congr($(hs v.embedding) (u : F))
      rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, conjugate_coe_eq] at h
      rw [← mk_embedding v, apply, apply, h, Complex.norm_conj]
    simp [su, hv]
  -- `χ(u) χ(s u) = N(u) ^ w` has square one, since `N(u) = ± 1`.
  have hnorm : (χ (ι u) * χ (ι su)) ^ 2 = 1 := by
    have hN : |(Algebra.norm ℚ ((u : 𝓞 F) : F))| = 1 := by
      simp
    have hN2 : (((Algebra.norm ℚ ((u : 𝓞 F) : F) : ℚ) : ℂ)) ^ 2 = 1 := by
      rw [← Rat.cast_pow, ← sq_abs, hN]
      norm_num
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mul, hsu,
      embeddingCharacter_mul_embeddingCharacter_map_eq μ₀ hw s hs, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
    exact (congrArg (· ^ w) hN2).trans (one_zpow w)
  have htors' : (χ (ι u) * (χ (ι su))⁻¹) ^ torsionOrder F = 1 := by
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, ← map_pow, ← map_pow,
      pow_torsionOrder_eq_one F htors, map_one, map_one]
  calc χ (ι u) ^ (4 * torsionOrder F)
      = ((χ (ι u) * χ (ι su)) ^ 2) ^ torsionOrder F *
          ((χ (ι u) * (χ (ι su))⁻¹) ^ torsionOrder F) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (torsionOrder F) 2, ← mul_pow, mul_mul_mul_comm,
          mul_inv_cancel, mul_one, ← sq, ← pow_mul, ← mul_assoc]
        norm_num
    _ = 1 := by rw [hnorm, htors', one_pow, one_pow, one_mul]

/-- **Hecke types are trivial on a finite-index group of units.** Let `F` be a totally real or
CM subfield of `K`, and `μ₀` an infinity type of `F` with `μ₀(σ) + μ₀(conj ∘ σ)` independent of
`σ`. Then the embedding monomial of the norm pullback of `μ₀` to `K` is trivial on a
finite-index subgroup of the units of `K`. -/
theorem finiteIndex_embeddingCharacter_units_ker_baseChange [Algebra F K]
    (hF : IsTotallyReal F ∨ IsCMField F) (μ₀ : AlgebraicInfinityType F)
    (hμ₀ : ∃ w : ℤ, ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) :
    ((baseChange K μ₀).embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex := by
  obtain ⟨w, hw⟩ := hμ₀
  -- An automorphism of `F` inducing complex conjugation along every embedding.
  obtain ⟨s, hs⟩ : ∃ s : F ≃+* F, ∀ σ : F →+* ℂ, σ.comp (s : F →+* F) = conjugate σ := by
    rcases hF with hF | hF
    · refine ⟨RingEquiv.refl F, fun σ ↦ ?_⟩
      rw [RingEquiv.toRingHom_refl, RingHom.comp_id]
      exact (ComplexEmbedding.isReal_iff.mp
        (isReal_mk_iff.mp (IsTotallyReal.isReal (mk σ)))).symm
    · exact ⟨(IsCMField.complexConj F).toRingEquiv, fun σ ↦ RingHom.ext fun x ↦
        IsCMField.complexEmbedding_complexConj F σ x⟩
  set f := (baseChange K μ₀).embeddingCharacter.comp
    (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
  have hf (u : (𝓞 K)ˣ) : f u ∈ rootsOfUnity (4 * torsionOrder F) ℂ := by
    rw [mem_rootsOfUnity]
    have hu : Units.map (Algebra.norm F : K →* F)
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) =
          Units.map (algebraMap (𝓞 F) F).toMonoidHom
            (Units.map (NumberField.RingOfIntegers.norm F : 𝓞 K →* 𝓞 F) u) :=
      Units.ext (NumberField.RingOfIntegers.coe_norm F (u : 𝓞 K)).symm
    simp only [f, MonoidHom.comp_apply, embeddingCharacter_baseChange, hu]
    exact embeddingCharacter_units_pow_eq_one μ₀ hw s hs _
  have hle : f.range ≤ rootsOfUnity (4 * torsionOrder F) ℂ := by
    rintro _ ⟨u, rfl⟩
    exact hf u
  have : Finite f.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  exact Subgroup.finiteIndex_ker f

end BaseChange

/-! ### Weil's classification -/

/-- **Weil's classification of infinity types trivial on units.** The embedding monomial of an
algebraic infinity type `μ` of a number field `K` is trivial on a finite-index subgroup of the
units of `K` if and only if `μ` is the norm pullback of an infinity type `μ₀` of the largest
totally real or CM subfield `E_K` whose conjugate sum `μ₀(σ) + μ₀(conj ∘ σ)` does not depend on
`σ`. -/
theorem finiteIndex_embeddingCharacter_units_ker_iff (μ : AlgebraicInfinityType K) :
    (μ.embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex ↔
      ∃ μ₀ : AlgebraicInfinityType (maximalRealOrCMSubfield K),
        (∃ w : ℤ, ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) ∧ baseChange K μ₀ = μ := by
  refine ⟨fun hμ ↦ ?_, fun ⟨μ₀, hμ₀, h⟩ ↦ h ▸ finiteIndex_embeddingCharacter_units_ker_baseChange
    (isTotallyReal_or_isCMField_maximalRealOrCMSubfield K) μ₀ hμ₀⟩
  set E := maximalRealOrCMSubfield K
  have hfac {σ σ' : K →+* ℂ} (h : σ.comp (algebraMap E K) = σ'.comp (algebraMap E K)) :
      μ σ = μ σ' :=
    μ.apply_eq_apply_of_finiteIndex_of_eqOn hμ fun x hx ↦ congr($h ⟨x, hx⟩)
  obtain ⟨w, hw⟩ := (forall_norm_embeddingCharacter_units_eq_one_iff μ).mp
    (norm_embeddingCharacter_units_eq_one_of_finiteIndex μ hμ)
  -- Evaluate `μ` at any lift of an embedding of `E_K`.
  refine ⟨fun σ₀ ↦ μ (ComplexEmbedding.lift K σ₀), ⟨w, fun σ₀ ↦ ?_⟩, funext fun τ ↦ ?_⟩
  · dsimp only
    rw [hfac (σ := ComplexEmbedding.lift K (conjugate σ₀))
      (σ' := conjugate (ComplexEmbedding.lift K σ₀)) (by simp), hw]
  · rw [baseChange_apply]
    exact hfac (by simp)

/-- **Weil's classification without a CM subfield.** If `K` has no CM subfield, the embedding
monomial of an algebraic infinity type `μ` is trivial on a finite-index subgroup of the units if
and only if `μ` is constant. -/
theorem finiteIndex_embeddingCharacter_units_ker_iff_of_forall_not_isCMField
    (hK : ∀ F : Subfield K, ¬ IsCMField F) (μ : AlgebraicInfinityType K) :
    (μ.embeddingCharacter.comp
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex ↔
      ∃ a : ℤ, μ = fun _ ↦ a := by
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · -- Transport `μ` to an algebraic closure of `ℚ`, where `2 μ = w` by Artin–Weil.
    let ι : AlgebraicClosure ℚ →+* ℂ :=
      (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨w, hw⟩ := exists_forall_add_apply_comp_eq_of_finiteIndex μ hμ ι
    have h := two_nsmul_eq_of_forall_not_isCMField (m := fun τ ↦ μ (ι.comp τ)) hK hw
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    refine ⟨μ v.embedding, funext fun σ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := (ι.comp_left_bijective (K := K)).2 σ
    obtain ⟨τ', hτ'⟩ := (ι.comp_left_bijective (K := K)).2 v.embedding
    have := (h τ).trans (h τ').symm
    dsimp only at this hτ' ⊢
    rw [two_nsmul, two_nsmul] at this
    rw [← hτ']
    omega
  · rintro ⟨a, rfl⟩
    refine (finiteIndex_embeddingCharacter_units_ker_iff _).mpr
      ⟨fun _ ↦ a, ⟨a + a, fun _ ↦ rfl⟩, ?_⟩
    funext σ
    rw [baseChange_apply]

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
