/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Sum
import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier

/-!
# Summability of the vacuum coefficients over the cosets of any level

Let `E` be a CM field, `L = Ôⁱ` the standard lattice, `G_f` the finite adelic unitary group and
`K_A ⊆ G_f` the level at a set `A` of finite places, with coset representatives `r(q)`
(`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). For `2n < M` (`n = Nat.card ι`), the moduli
`[L : L ∩ r(q)⁻¹L]^{-M/2}` of the vacuum coefficients are summable over `G_f/K_A` for every `A`,
finite or not. For `A` of step weight at most `1/3` it follows from the bound `3/2` of
`TauCeti.finiteAdelicUnitaryGroup.tsum_ofReal_vacuumCoeffNorm_cosetRep_le`. A pair of conjugate
places has step weight at most `1/3`, and so has the complement of a large finite set; a general
`A` is cut into finitely many such pieces, put back together by the multiplicativity of the
lattice index along complementary supports.

## Main results

* `relIndexLattice_mul_of_mem_supportedOn_compl`: the lattice index along complementary supports.
* `summable_vacuumCoeffNorm_cosetRep_union`: summability at `A₁` and `A₂` gives it at `A₁ ∪ A₂`.
* `summable_vacuumCoeffNorm_cosetRep`: summability over the cosets of the level at any `A`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/SiegelWeil/UnramifiedSeries/{RallisSeries,VacuumCoefficients}.lean`:
`New.SiegelWeil.induction_on_stepWeight`, `New.SiegelWeil.summable_norm_vacuumCoeff`,
`New.SiegelWeil.vacuumCoeff_mul_of_disjoint`, `New.SiegelWeil.summable_norm_vacuumCoeff_union`,
with the modulus of the vacuum coefficient read as a power of the lattice index.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- **The lattice index along complementary supports.** For `x` supported on a set `S` of finite
places and `y` on its complement, `[L : L ∩ (x y)⁻¹L] = [L : L ∩ x⁻¹L] · [L : L ∩ y⁻¹L]`. -/
theorem relIndexLattice_mul_of_mem_supportedOn_compl {S : Set (HeightOneSpectrum (𝓞 E))}
    {x y : finiteAdelicUnitaryGroup E ι} (hx : x ∈ supportedOn E ι S)
    (hy : y ∈ supportedOn E ι Sᶜ) :
    relIndexLattice (x * y) = relIndexLattice x * relIndexLattice y := by
  have he := FiniteAdeleRing.isIdempotentElem_indicatorOne (R := 𝓞 E) (K := E) S
  have heS := FiniteAdeleRing.mem_integralAdeles_of_isIdempotentElem he
  obtain ⟨u₁, hu₁⟩ := NumberField.FiniteAdeleRing.exists_isSaturating (x : GL ι 𝔸ᶠ[E])
  obtain ⟨u₂, hu₂⟩ := NumberField.FiniteAdeleRing.exists_isSaturating (y : GL ι 𝔸ᶠ[E])
  have h_one : IsSaturating (FiniteAdeleRing.integralAdeles (𝓞 E) E) (1 : GL ι 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  -- Cut the saturating matrices along the indicator of `S`.
  have h₁ := hu₁.cutGL_mul_cutGL_one_sub he heS h_one
  have h₂ := h_one.cutGL_mul_cutGL_one_sub he heS hu₂
  have h₁₂ := hu₁.cutGL_mul_cutGL_one_sub he heS hu₂
  simp only [map_one, mul_one, one_mul, FiniteAdeleRing.one_sub_indicatorOne,
    cutGL_indicatorOne_eq_self_of_mem_supportedOn hx,
    cutGL_indicatorOne_eq_self_of_mem_supportedOn hy] at h₁ h₂ h₁₂
  have key : ((relIndexLattice (x * y) : ℕ) : ℚ) = relIndexLattice x * relIndexLattice y := by
    rw [relIndexLattice_def, relIndexLattice_def, relIndexLattice_def, Subgroup.coe_mul,
      ← h₁₂.genIndex_det_eq_relIndex_comap, ← h₁.genIndex_det_eq_relIndex_comap,
      ← h₂.genIndex_det_eq_relIndex_comap, map_mul, Units.val_mul, map_mul]
  exact_mod_cast key

/-- **The modulus of the vacuum coefficient along complementary supports.** For `x` supported on
`S` and `y` on its complement, the modulus for `x y` is the product of those for `x` and `y`. -/
theorem vacuumCoeffNorm_mul_of_mem_supportedOn_compl {S : Set (HeightOneSpectrum (𝓞 E))}
    {x y : finiteAdelicUnitaryGroup E ι} (hx : x ∈ supportedOn E ι S)
    (hy : y ∈ supportedOn E ι Sᶜ) (M : ℕ) :
    vacuumCoeffNorm M (x * y) = vacuumCoeffNorm M x * vacuumCoeffNorm M y := by
  rw [vacuumCoeffNorm_def, vacuumCoeffNorm_def, vacuumCoeffNorm_def,
    relIndexLattice_mul_of_mem_supportedOn_compl hx hy, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]

/-- **Summability at a union.** Let `A₂` be disjoint from `A₁ ∪ conj A₁`. If the moduli of the
vacuum coefficients at the coset representatives are summable over `G_f/K_{A₁}` and
`G_f/K_{A₂}`, they are summable over `G_f/K_{A₁ ∪ A₂}`. -/
theorem summable_vacuumCoeffNorm_cosetRep_union {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}
    (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) {M : ℕ}
    (h₁ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁ ↦
      vacuumCoeffNorm M (cosetRep q))
    (h₂ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂ ↦
      vacuumCoeffNorm M (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      vacuumCoeffNorm M (cosetRep q) := by
  -- The terms at `A₁ ∪ A₂` are the products of a term at `A₁` and a term at `A₂`.
  have h_prod := h₁.mul_of_nonneg h₂ (fun _ ↦ (vacuumCoeffNorm_pos _ _).le)
    fun _ ↦ (vacuumCoeffNorm_pos _ _).le
  refine (Equiv.ofBijective _ (bijective_mk_cosetRep_mul h)).summable_iff.1
    (h_prod.congr fun p ↦ ?_)
  have h_disj : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) (A₂ ∪ conjPlace ⁻¹' A₂) := by
    refine Set.disjoint_union_right.2 ⟨h, ?_⟩
    simpa [Function.Involutive.preimage_union_preimage conjPlace_conjPlace] using
      h.preimage conjPlace
  have h_supp : cosetRep p.1 * cosetRep p.2 ∈
      supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)) :=
    mul_mem (supportedOn_mono (Set.union_subset_union Set.subset_union_left
        (Set.preimage_mono Set.subset_union_left)) (cosetRep_mem_supportedOn _))
      (supportedOn_mono (Set.union_subset_union Set.subset_union_right
        (Set.preimage_mono Set.subset_union_right)) (cosetRep_mem_supportedOn _))
  rw [Function.comp_apply, Equiv.ofBijective_apply,
    ← vacuumCoeffNorm_mul_of_mem_supportedOn_compl (cosetRep_mem_supportedOn _)
      (supportedOn_mono h_disj.subset_compl_left (cosetRep_mem_supportedOn _)),
    vacuumCoeffNorm_def, vacuumCoeffNorm_def, relIndexLattice_cosetRep_mk h_supp]

omit [Fintype ι] [DecidableEq ι] in
/-- **Induction over sets of places by step weight.** Let `2n < M`, the `ϖ u` uniformisers, and
`E` contain roots of `X² + X + 1` and `X² + 1`. A property `P` of sets of finite places holds for
every set if it holds whenever the step weights over `A ∪ conj A` add up to at most `1/3`, and
passes to `A₁ ∪ A₂` from `A₁` and `A₂` whenever `A₂` is disjoint from `A₁ ∪ conj A₁`. -/
theorem induction_on_stepWeight {M : ℕ} (hM : 2 * Nat.card ι < M)
    {ϖ : (u : HeightOneSpectrum (𝓞 E)) → u.adicCompletion E}
    (hϖ : ∀ u, Valued.v (ϖ u) = WithZero.exp (-1 : ℤ)) {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {P : Set (HeightOneSpectrum (𝓞 E)) → Prop}
    (h_small : ∀ A, ∑' u : ↥(A ∪ conjPlace ⁻¹' A),
      ENNReal.ofReal ((u : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ u)) ≤ 1 / 3 → P A)
    (h_union : ∀ A₁ A₂, Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂ → P A₁ → P A₂ → P (A₁ ∪ A₂))
    (A : Set (HeightOneSpectrum (𝓞 E))) : P A := by
  classical
  set weight : HeightOneSpectrum (𝓞 E) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (u.stepWeight ι M (ϖ u))
  -- The weights off a finite set `T` add up to at most `1/3`; split off the places of `T` and
  -- their conjugates one pair at a time.
  suffices h_ind : ∀ (T : Finset (HeightOneSpectrum (𝓞 E))) (A : Set (HeightOneSpectrum (𝓞 E))),
      ∑' u : ↥((A ∪ conjPlace ⁻¹' A) \ T), weight u ≤ 1 / 3 → P A by
    obtain ⟨T, hT⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 E)),
        ∑' u : ↥((T : Set (HeightOneSpectrum (𝓞 E)))ᶜ), weight u ≤ 1 / 3 :=
      ((ENNReal.tendsto_tsum_compl_atTop_zero
        (summable_stepWeight ι hM hϖ).tsum_ofReal_ne_top).eventually
          (ge_mem_nhds (by norm_num))).exists
    exact h_ind T A ((tsum_mono_subtype weight (Set.sdiff_subset_compl _ _)).trans hT)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun A hA ↦ h_small A (by rwa [Finset.coe_empty, Set.sdiff_empty] at hA)
  | insert w T _ ih =>
    intro A hA
    set W : Set (HeightOneSpectrum (𝓞 E)) := {w} ∪ conjPlace ⁻¹' {w}
    have hW : conjPlace ⁻¹' W = W :=
      Function.Involutive.preimage_union_preimage conjPlace_conjPlace _
    have h_left : (A ∩ W) ∪ conjPlace ⁻¹' (A ∩ W) ⊆ W :=
      Set.union_subset Set.inter_subset_right fun u hu ↦ by rw [← hW]; exact hu.2
    have h_right : ((A \ W) ∪ conjPlace ⁻¹' (A \ W)) \ T ⊆
        (A ∪ conjPlace ⁻¹' A) \ ↑(insert w T) := by
      rintro u ⟨hu, huT⟩
      have huW : u ∉ W := by
        rcases hu with ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · exact fun h' ↦ h (by rw [← hW] at h'; exact h')
      refine ⟨Set.union_subset_union Set.sdiff_subset (Set.preimage_mono Set.sdiff_subset) hu, ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
      exact ⟨fun h ↦ huW (Or.inl h), huT⟩
    -- The pair `{w, conj w}` has step weight at most `1/3`.
    have h_pair : ∑' u : ↥W, weight u ≤ 1 / 3 := by
      have hW_eq : W = (({w, conjPlace w} : Finset (HeightOneSpectrum (𝓞 E))) :
          Set (HeightOneSpectrum (𝓞 E))) := by
        ext u
        simp only [W, Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_preimage, Set.mem_insert_iff]
        rw [Function.Involutive.eq_iff conjPlace_conjPlace]
      rw [hW_eq, Finset.tsum_subtype' _ weight,
        ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ stepWeight_nonneg u ι M (ϖ u)]
      calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 3) :=
            ENNReal.ofReal_le_ofReal (sum_stepWeight_pair_le ι hM hω hi fun u _ ↦ hϖ u)
        _ = 1 / 3 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [← Set.inter_union_sdiff A W]
    exact h_union _ _ (Set.disjoint_sdiff_right.mono_left h_left)
      (h_small _ ((tsum_mono_subtype weight h_left).trans h_pair))
      (ih _ ((tsum_mono_subtype weight h_right).trans hA))

/-- **The vacuum coefficients are summable over the cosets of any level.** Let `c₀ ∈ Ô` satisfy
`c₀ + conj c₀ = 1`, let `ν` be a unit of `Ô` with `conj ν = -ν`, let the `ϖ_w` be uniformisers,
and let `E` contain roots of `X² + X + 1` and `X² + 1`. If `2n < M` (`n = Nat.card ι`), then for
every `A` the moduli `[L : L ∩ r(q)⁻¹L]^{-M/2}` are summable over `G_f/K_A`. -/
theorem summable_vacuumCoeffNorm_cosetRep {c₀ : 𝔸ᶠ[E]}
    (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc₀_add : c₀ + star c₀ = 1)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hν : star ν = -ν)
    {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M) (A : Set (HeightOneSpectrum (𝓞 E))) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q) := by
  refine induction_on_stepWeight hM hϖ hω hi (fun A hA ↦ ?_)
    (fun _ _ h ↦ summable_vacuumCoeffNorm_cosetRep_union h) A
  have h_le := tsum_ofReal_vacuumCoeffNorm_cosetRep_le hc₀ hc₀_add hν (fun w _ ↦ hϖ w) hA
  exact (ENNReal.summable_toReal (ne_top_of_le_ne_top (by finiteness) h_le)).congr fun q ↦
    ENNReal.toReal_ofReal (vacuumCoeffNorm_pos _ _).le

end TauCeti.finiteAdelicUnitaryGroup

end
