/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
import TauCeti.Topology.Algebra.InfiniteSum.Walk

/-!
# The vacuum coefficients summed over the cosets of a level

Let `E` be a CM field, `L = Ôⁱ` the standard lattice, `G_f` the finite adelic unitary group and,
for a set `A` of finite places, `K_A ⊆ G_f` the level at `A`
(`TauCeti.finiteAdelicUnitaryGroup.integralOn`), with the representatives `r(q)` of its cosets
supported on `A ∪ conj A` (`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). The modulus of the vacuum
coefficient of `g ∈ G_f` for the exponent `M` is `[L : L ∩ g⁻¹L]^{-M/2}`
(`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`).

This file bounds the sum of these moduli over the cosets of `K_A` by Kneser's neighbour method.
Fix uniformisers `ϖ_w` at the places of `A ∪ conj A`. Every coset `q ≠ K_A` has a *step*: there
are a place `w ∈ A ∪ conj A`, a step `σ` at `w` (`IsDedekindDomain.HeightOneSpectrum.neighborSteps`)
and an element `ρ_σ ∈ G_f`, depending only on `σ`, with
`q_w · [L : L ∩ r(ρ_σ q)⁻¹L] ≤ [L : L ∩ r(q)⁻¹L]`.
So each step lowers the lattice index, and the modulus before it is at most `q_w^{-M/2}` times
the modulus after it; summing along these walks down to the trivial coset bounds the sum by
`(1 - ϱ)⁻¹`, where `ϱ` is the total step weight
(`IsDedekindDomain.HeightOneSpectrum.stepWeight`) of the places of `A ∪ conj A`. For `ϱ ≤ 1/3`
this is at most `3/2`. If `2n < M` (`n = Nat.card ι`) and the `ϖ_w` are uniformisers, the
step weights are summable (`IsDedekindDomain.HeightOneSpectrum.summable_stepWeight`), so
`ϱ ≤ 1/3` when `A` is the complement of a large enough finite set of places stable under `conj`;
if moreover `E` contains roots of `X² + X + 1` and `X² + 1`, then `ϱ ≤ 1/3` for a pair
`A = {w, conj w}` (`IsDedekindDomain.HeightOneSpectrum.sum_stepWeight_pair_le`). Such bounds
control series of translates over the cosets of a level, whose coefficients are the vacuum
coefficients.

The elements `ρ_σ` are the quasi-reflections of
`TauCeti.finiteAdelicUnitaryGroup.exists_family_mapsNeighbor`, which need an integral `c₀` with
`c₀ + conj c₀ = 1` and a unit `ν` of `Ô` with `conj ν = -ν`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_cosetRep_mk`: an element `u` supported on
  `A ∪ conj A` and the representative `r(u K_A)` of its coset have the same lattice index.
* `TauCeti.finiteAdelicUnitaryGroup.exists_steps_absNorm_mul_relIndexLattice_cosetRep_le`: a
  family `ρ` indexed by the steps at the places of `A ∪ conj A` such that every nontrivial coset
  `q` has a step `σ` at a place `w` with `q_w · [L : L ∩ r(ρ_σ q)⁻¹L] ≤ [L : L ∩ r(q)⁻¹L]`.
* `TauCeti.finiteAdelicUnitaryGroup.tsum_ofReal_vacuumCoeffNorm_cosetRep_le_inv`: with `ϱ` the
  sum of the step weights of the places of `A ∪ conj A`,
  `∑_{q ∈ G_f/K_A} [L : L ∩ r(q)⁻¹L]^{-M/2} ≤ (1 - ϱ)⁻¹`.
* `TauCeti.finiteAdelicUnitaryGroup.tsum_ofReal_vacuumCoeffNorm_cosetRep_le`: if the step weights
  of the places of `A ∪ conj A` add up to at most `1/3`, then
  `∑_{q ∈ G_f/K_A} [L : L ∩ r(q)⁻¹L]^{-M/2} ≤ 3/2`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean`, declarations
`New.SiegelWeil.finMultiplier_cosetRep_mk`,
`New.SiegelWeil.exists_steps_q_mul_norm_finMultiplier_le` and
`New.SiegelWeil.tsum_ofReal_norm_vacuumCoeff_le`. The finite multiplier and its squared modulus
are replaced throughout by the lattice index, and the steps at a place are those for a chosen
uniformiser.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241–250.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- **The lattice index of a coset representative.** If `u ∈ G_f` is supported on `A ∪ conj A`,
the representative `r(u K_A)` of its coset (`cosetRep`) has the same lattice index
`[L : L ∩ g⁻¹L]` (`relIndexLattice`) as `u`: the two differ by an element of `K₀`. -/
theorem relIndexLattice_cosetRep_mk {A : Set (HeightOneSpectrum (𝓞 E))}
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) :
    relIndexLattice (cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) =
      relIndexLattice u := by
  have h := relIndexLattice_mul_right_of_mem (Subgroup.mem_inf.1 (inv_mul_cosetRep_mem hu)).1 u
  rwa [mul_inv_cancel_left] at h

/-- If `u ∈ G_f` is supported on `A ∪ conj A`, the modulus of the vacuum coefficient of the
representative `r(u K_A)` is that of `u`. -/
theorem vacuumCoeffNorm_cosetRep_mk {A : Set (HeightOneSpectrum (𝓞 E))}
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A)) (M : ℕ) :
    vacuumCoeffNorm M (cosetRep (u : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) =
      vacuumCoeffNorm M u := by
  rw [vacuumCoeffNorm_def, vacuumCoeffNorm_def, relIndexLattice_cosetRep_mk hu]

/-- **One step towards the trivial coset.** Let `c₀ ∈ Ô` satisfy `c₀ + conj c₀ = 1`, let `ν` be a
unit of `Ô` with `conj ν = -ν`, and let `ϖ_w` have valuation `exp (-1)` at the places `w` of
`A ∪ conj A`. There is a family `ρ` of elements of `G_f`, indexed by the pairs of a place
`w ∈ A ∪ conj A` and a step at `w`, such that every coset `q ≠ K_A` of the level at `A` has a step
`σ` at a place `w` with `q_w · [L : L ∩ r(ρ_σ q)⁻¹L] ≤ [L : L ∩ r(q)⁻¹L]`, where `r` is the
representative of a coset (`cosetRep`) and `[L : L ∩ g⁻¹L]` the lattice index
(`relIndexLattice`). -/
theorem exists_steps_absNorm_mul_relIndexLattice_cosetRep_le {c₀ : 𝔸ᶠ[E]}
    (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc₀_add : c₀ + star c₀ = 1)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hν : star ν = -ν)
    {A : Set (HeightOneSpectrum (𝓞 E))} {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w ∈ A ∪ conjPlace ⁻¹' A, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) :
    ∃ ρ : (Σ w : ↥(A ∪ conjPlace ⁻¹' A), ↥((w : HeightOneSpectrum (𝓞 E)).neighborSteps ι
        (ϖ w))) → finiteAdelicUnitaryGroup E ι,
      ∀ q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
        q ≠ ((1 : finiteAdelicUnitaryGroup E ι) : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) →
        ∃ σ, (σ.fst : HeightOneSpectrum (𝓞 E)).asIdeal.absNorm *
          relIndexLattice (cosetRep (ρ σ • q)) ≤ relIndexLattice (cosetRep q) := by
  set S := A ∪ conjPlace ⁻¹' A
  have hS : conjPlace ⁻¹' S = S := Function.Involutive.preimage_union_preimage conjPlace_conjPlace A
  -- At each place of `S`, the quasi-reflections of `exists_family_mapsNeighbor`.
  have h_family (w : S) :=
    exists_family_mapsNeighbor (ι := ι) hc₀ hc₀_add hν w.val (hϖ w.val w.property)
  choose ρ hρS hρ using h_family
  refine ⟨fun σ ↦ ρ σ.fst σ.snd, fun q hq ↦ ?_⟩
  -- `γ = r(q)` is not integral, so some integral `z` makes `γ z` a neighbour vector at a place `w`
  -- where `γ` is not `1`; this place lies in `S`, as `γ` is supported on `S`.
  have hγ : cosetRep q ∉ integralAdelicUnitaryGroup E ι :=
    fun h ↦ hq ((cosetRep_mem_integralAdelicUnitaryGroup_iff q).1 h)
  obtain ⟨w, z, hw, hz, hx⟩ := exists_isNeighborVector_mulVec _ hγ
  have hwS : w ∈ S := by
    by_contra h
    exact hw (proj_cosetRep_of_notMem q h)
  obtain ⟨p, hp⟩ := hρ ⟨w, hwS⟩ _ hx
  refine ⟨⟨⟨w, hwS⟩, p⟩, ?_⟩
  -- `ρ_σ r(q)` is supported on `S`, so it differs from `r(ρ_σ q)` by an element of `K₀`.
  have hpair : ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ⊆ S :=
    Set.insert_subset_iff.2 ⟨hwS, Set.singleton_subset_iff.2 (Set.mem_preimage.1 (hS.symm ▸ hwS))⟩
  have hsupp : ρ ⟨w, hwS⟩ p * cosetRep q ∈ supportedOn E ι S :=
    mul_mem (supportedOn_mono hpair (hρS _ p)) (cosetRep_mem_supportedOn q)
  have hmk : ((ρ ⟨w, hwS⟩ p * cosetRep q : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = ρ ⟨w, hwS⟩ p • q := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_cosetRep]
  rw [← hmk, relIndexLattice_cosetRep_mk hsupp]
  exact absNorm_mul_relIndexLattice_le (FiniteAdeleRing.mem_piIntegralAdeles.2 hz) hx hp

/-- **The vacuum coefficients over the cosets of a level.** Let `c₀ ∈ Ô` satisfy
`c₀ + conj c₀ = 1`, let `ν` be a unit of `Ô` with `conj ν = -ν`, and let `ϖ_w` have valuation
`exp (-1)` at the places `w` of `A ∪ conj A`. If `ϱ` is the sum of the step weights `s(w)` of these
places, then the moduli `[L : L ∩ r(q)⁻¹L]^{-M/2}` of the vacuum coefficients at the
representatives `r(q)` of the cosets `q` of the level at `A` add up to at most `(1 - ϱ)⁻¹`. -/
theorem tsum_ofReal_vacuumCoeffNorm_cosetRep_le_inv {c₀ : 𝔸ᶠ[E]}
    (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc₀_add : c₀ + star c₀ = 1)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hν : star ν = -ν)
    {A : Set (HeightOneSpectrum (𝓞 E))} {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w ∈ A ∪ conjPlace ⁻¹' A, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) (M : ℕ) :
    ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ENNReal.ofReal (vacuumCoeffNorm M (cosetRep q)) ≤
        (1 - ∑' w : ↥(A ∪ conjPlace ⁻¹' A),
          ENNReal.ofReal ((w : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ w)))⁻¹ := by
  obtain ⟨ρ, h_step⟩ :=
    exists_steps_absNorm_mul_relIndexLattice_cosetRep_le (ι := ι) hc₀ hc₀_add hν hϖ
  -- Across a step `σ` at `w`, the modulus before is at most `c σ = q_w^{-M/2}` times that after.
  set c : (Σ w : ↥(A ∪ conjPlace ⁻¹' A), ↥((w : HeightOneSpectrum (𝓞 E)).neighborSteps ι
      (ϖ w))) → ℝ≥0∞ := fun σ ↦
    ENNReal.ofReal ((σ.fst : HeightOneSpectrum (𝓞 E)).asIdeal.absNorm ^ (-(M : ℝ) / 2))
  -- The factors of the steps at a place add up to its step weight.
  have h_weights : ∑' σ, c σ = ∑' w : ↥(A ∪ conjPlace ⁻¹' A),
      ENNReal.ofReal ((w : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ w)) := by
    rw [tsum_sigma']
    refine tsum_congr fun w ↦ ?_
    have := ((w : HeightOneSpectrum (𝓞 E)).finite_neighborSteps ι (ϖ w)).fintype
    simp [c, tsum_fintype, stepWeight_def, ENNReal.ofReal_mul]
  have h_descent (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
      (hq : q ≠ ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) :
      ∃ σ, relIndexLattice (cosetRep (ρ σ • q)) < relIndexLattice (cosetRep q) ∧
        ENNReal.ofReal (vacuumCoeffNorm M (cosetRep q)) ≤
          c σ * ENNReal.ofReal (vacuumCoeffNorm M (cosetRep (ρ σ • q))) := by
    obtain ⟨σ, hσ⟩ := h_step q hq
    have hN := Ideal.one_lt_absNorm (σ.fst : HeightOneSpectrum (𝓞 E)).ne_bot
      (σ.fst : HeightOneSpectrum (𝓞 E)).isPrime.ne_top
    refine ⟨σ, lt_of_lt_of_le (lt_mul_left (relIndexLattice_pos _) hN) hσ, ?_⟩
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (vacuumCoeffNorm_le_rpow_mul_of_mul_relIndexLattice_le M
      (by positivity) (by exact_mod_cast hσ))
  have h_one : cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) ∈ integralAdelicUnitaryGroup E ι :=
    (cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl
  have h_walk := ENNReal.tsum_le_div_of_walk (height := fun q ↦ relIndexLattice (cosetRep q))
    (c := c)
    (fun σ ↦ MulAction.injective (β := finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) (ρ σ))
    h_descent
  rwa [vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup h_one, ENNReal.ofReal_one,
    h_weights, one_div] at h_walk

/-- **The vacuum coefficients over the cosets of a level, for small step weights.** Let `c₀ ∈ Ô`
satisfy `c₀ + conj c₀ = 1`, let `ν` be a unit of `Ô` with `conj ν = -ν`, and let `ϖ_w` have
valuation `exp (-1)` at the places `w` of `A ∪ conj A`. If the step weights `s(w)` of these places
add up to at most `1/3`, then the moduli `[L : L ∩ r(q)⁻¹L]^{-M/2}` of the vacuum coefficients at
the representatives `r(q)` of the cosets `q` of the level at `A` add up to at most `3/2`. -/
theorem tsum_ofReal_vacuumCoeffNorm_cosetRep_le {c₀ : 𝔸ᶠ[E]}
    (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc₀_add : c₀ + star c₀ = 1)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hν : star ν = -ν)
    {A : Set (HeightOneSpectrum (𝓞 E))} {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w ∈ A ∪ conjPlace ⁻¹' A, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) {M : ℕ}
    (hA : ∑' w : ↥(A ∪ conjPlace ⁻¹' A),
      ENNReal.ofReal ((w : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ w)) ≤ 1 / 3) :
    ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ENNReal.ofReal (vacuumCoeffNorm M (cosetRep q)) ≤ 3 / 2 := by
  have h_arith : (1 - 1 / 3 : ℝ≥0∞)⁻¹ = 3 / 2 := by
    have h_lt : (1 / 3 : ℝ≥0∞) < 1 := by
      rw [one_div]; exact ENNReal.inv_lt_one.2 (by norm_num)
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 (tsub_pos_of_lt h_lt).ne')
      (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_sub_of_le]
  refine (tsum_ofReal_vacuumCoeffNorm_cosetRep_le_inv hc₀ hc₀_add hν hϖ M).trans ?_
  rw [← h_arith]
  exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left hA 1)

end TauCeti.finiteAdelicUnitaryGroup

end
