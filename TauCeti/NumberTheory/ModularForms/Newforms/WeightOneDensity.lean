/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.RankinSelberg
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Realization
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField

/-!
# Galois conjugates and density of eigenvalues of weight-one cusp forms

Let `f : EigenformAwayFromLevel N 1` be a weight-one good Hecke eigenform and let `K` be a field
with an embedding `ι : K →+* ℂ` carrying its good-prime eigenvalues `a_q ∈ K` (for instance, the
coefficient field `CoefficientField f.primitiveAssociate` of its primitive associate). Every good
eigenvalue is an algebraic integer (`HeckeRing.GL2.EigenformAwayFromLevel.isIntegral_eigenvalue`),
and every complex embedding `σ : K →+* ℂ` yields a conjugate good Hecke eigenform at level `N` via
`Newform.galoisConjugate` and `EigenformAwayFromLevel.levelRaise`, transporting both the good
eigenvalues and the nebentypus values
(`HeckeRing.GL2.EigenformAwayFromLevel.exists_eigenformAwayFromLevel_map_eigenvalue_of_embedding`).

When `K` is a number field, applying `weightOne_primeMoment` to every complex embedding
`σ : K →+* ℂ` and summing over the `[K : ℚ]` embeddings gives
`∑_{q ∤ N} (∑_σ |σ(a_q)|²) q⁻ˢ ≤ [K : ℚ] log (1 / (s - 1)) + C` near `s = 1⁺`. For any `B > 0`,
the set `Y_B = {x ∈ 𝓞_K : ∀ σ : K → ℂ, |σ(x)| ≤ B}` is finite by Northcott's lemma
(`NumberField.Embeddings.finite_of_norm_le`), and Markov's inequality bounds the upper Dirichlet
density of the exceptional primes `{q ∤ N : a_q ∉ Y_B}` by `[K : ℚ] / B²`
(`HeckeRing.GL2.EigenformAwayFromLevel.isUpperDirichletDensityBound_exceptionalPrimes`). Taking
`B` large yields a finite set `Y ⊆ ℂ` of algebraic integers outside which the exceptional prime
set (including primes dividing `N`) has upper Dirichlet density at most any prescribed `η > 0`
(`HeckeRing.GL2.EigenformAwayFromLevel.exists_finset_isUpperDirichletDensityBound_notMem`,
`HeckeRing.GL2.EigenformAwayFromLevel.weightOne_finiteEigenvalues`).

## Main results

* `HeckeRing.GL2.EigenformAwayFromLevel.isIntegral_eigenvalue`: good eigenvalues of a good Hecke
  eigenform of any weight are algebraic integers.
* `HeckeRing.GL2.EigenformAwayFromLevel.exists_eigenformAwayFromLevel_map_eigenvalue_of_embedding`:
  transporting the good eigensystem and nebentypus along any complex embedding of a field `K`.
* `HeckeRing.GL2.EigenformAwayFromLevel.weightOne_primeMoment_comp_embedding`: the prime
  second-moment bound for every complex conjugate of a weight-one good eigensystem.
* `HeckeRing.GL2.EigenformAwayFromLevel.isUpperDirichletDensityBound_exceptionalPrimes`:
  finiteness of `Y_B` and the upper Dirichlet density bound `[K : ℚ] / B²` for exceptional primes.
* `HeckeRing.GL2.EigenformAwayFromLevel.exists_finset_isUpperDirichletDensityBound_notMem` and
  `HeckeRing.GL2.EigenformAwayFromLevel.weightOne_finiteEigenvalues`: outside a prime set of
  arbitrarily small upper Dirichlet density, the good eigenvalues of a weight-one cusp form lie
  in a finite set of algebraic integers.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) **7** (1974),
  507–530, §5.2–5.3.
-/

public section

noncomputable section

open Filter Topology NumberField IsDedekindDomain TauCeti
open scoped NumberField symmDiff

namespace HeckeRing.GL2.EigenformAwayFromLevel

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Integrality of good Hecke eigenvalues.** For any weight `k` and any index `n` coprime to
the level `N`, the eigenvalue of a good Hecke eigenform is an algebraic integer. -/
theorem isIntegral_eigenvalue (f : EigenformAwayFromLevel N k) (n : ℕ+)
    (hn : Nat.Coprime (n : ℕ) N) : IsIntegral ℤ (f.eigenvalue n hn) := by
  rw [← f.qExpansion_coeff_primitiveAssociate n hn]
  exact f.primitiveAssociate.isIntegral_qExpansion_coeff n

/-- **Galois conjugation of a good Hecke eigenform along an embedding of a field.** Given any
field `K` with embeddings `ι σ : K →+* ℂ`, there exists a good Hecke eigenform `fσ` of the same
level `N` and weight `k` transporting every good eigenvalue and every nebentypus value lying in
the image of `ι` along `σ`. -/
theorem exists_eigenformAwayFromLevel_map_eigenvalue_of_embedding
    (f : EigenformAwayFromLevel N k) {K : Type*} [Field K] (ι σ : K →+* ℂ) :
    ∃ fσ : EigenformAwayFromLevel N k,
      (∀ (n : ℕ+) (hn : Nat.Coprime (n : ℕ) N) (x : K),
        ι x = f.eigenvalue n hn → fσ.eigenvalue n hn = σ x) ∧
      (∀ (u : (ZMod N)ˣ) (y : K),
        ι y = (f.χ u : ℂ) → (fσ.χ u : ℂ) = σ y) := by
  let g := f.primitiveAssociate
  have : CharZero K := ι.charZero
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  let E : IntermediateField ℚ ℂ := CoefficientField g ⊓ ι.toRatAlgHom.fieldRange
  have hE_le : E ≤ CoefficientField g := inf_le_left
  have : FiniteDimensional ℚ E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hE_le).toLinearMap
      (IntermediateField.inclusion_injective hE_le)
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  let e : K ≃ₐ[ℚ] ι.toRatAlgHom.fieldRange := ι.toRatAlgHom.equivFieldRange
  let ψ : E →+* ℂ :=
    (σ.toRatAlgHom.comp (e.symm.toAlgHom.comp (IntermediateField.inclusion inf_le_right))).toRingHom
  obtain ⟨τ, hτ⟩ := E.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  have hτι (x : K) (hx : ι x ∈ CoefficientField g) : τ (ι x) = σ x := by
    have hmem : ι x ∈ E := ⟨hx, ⟨x, rfl⟩⟩
    have h := hτ ⟨ι x, hmem⟩
    have he : e.symm (IntermediateField.inclusion inf_le_right ⟨ι x, hmem⟩) = x :=
      e.symm_apply_apply x
    simpa [ψ, he] using h
  let φ : CoefficientField g →ₐ[ℚ] ℂ :=
    (τ.toRingHom.comp (CoefficientField g).val.toRingHom).toRatAlgHom
  have hφ (z : ℂ) (hz : z ∈ CoefficientField g) (x : K) (hx : ι x = z) : φ ⟨z, hz⟩ = σ x := by
    subst hx
    exact hτι x hz
  let gσ := g.galoisConjugate φ
  have hdvd : 1 * f.conductor ∣ N := by simpa using f.conductor_dvd
  refine ⟨gσ.toEigenformAwayFromLevel.levelRaise 1 hdvd, fun n hn x hx ↦ ?_, fun u y hy ↦ ?_⟩
  · have hnc : Nat.Coprime (n : ℕ) f.conductor := hn.coprime_dvd_right f.conductor_dvd
    rw [levelRaise_eigenvalue 1 hdvd gσ.toEigenformAwayFromLevel n hn hnc,
      Newform.eigenvalue_galoisConjugate g φ n hnc]
    exact hφ _ _ x (hx.trans (f.primitiveAssociate_eigenvalue n hnc hn).symm)
  · rw [levelRaise_χ, MonoidHom.comp_apply, Newform.coe_χ_galoisConjugate_apply]
    have hχu : (g.χ (ZMod.unitsMap f.conductor_dvd u) : ℂ) = (f.χ u : ℂ) :=
      congrArg (fun χ : (ZMod N)ˣ →* ℂˣ ↦ (χ u : ℂ))
        (f.primitiveAssociate_χ_comp_unitsMap f.conductor_dvd)
    exact hφ _ _ y (hy.trans hχu.symm)

/-- **Conjugate weight-one prime second-moment bound.** If the good-prime eigenvalues of a
weight-one eigenform `f` lie in a field `K` via `ι : K →+* ℂ`, then for every complex embedding
`σ : K →+* ℂ` the conjugated prime second moment converges for `s > 1` and is bounded by
`log (1 / (s - 1)) + C` near `1⁺`. -/
theorem weightOne_primeMoment_comp_embedding (f : EigenformAwayFromLevel N 1)
    {K : Type*} [Field K] (ι σ : K →+* ℂ)
    (a : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → K)
    (ha : ∀ q, ι (a q) = f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2) :
    (∀ s : ℝ, 1 < s →
      Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        ‖σ (a q)‖ ^ 2 * (q.val : ℝ) ^ (-s)) ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1 + δ →
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
        ‖σ (a q)‖ ^ 2 * (q.val : ℝ) ^ (-s)) ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨fσ, hfσ, -⟩ := f.exists_eigenformAwayFromLevel_map_eigenvalue_of_embedding ι σ
  have heq (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :
      fσ.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2 = σ (a q) :=
    hfσ ⟨q.val, q.property.1.pos⟩ q.property.2 (a q) (ha q)
  simpa only [heq] using fσ.weightOne_primeMoment

/-- Summing the conjugate prime-moment bounds over all `[K : ℚ]` complex embeddings of `K`. -/
private theorem exists_tsum_sum_embeddings_norm_sq_le (f : EigenformAwayFromLevel N 1)
    {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (a : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → K)
    (ha : ∀ q, ι (a q) = f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2) :
    (∀ s : ℝ, 1 < s →
      Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        (∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) * (q.val : ℝ) ^ (-s)) ∧
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
        (∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) * (q.val : ℝ) ^ (-s)) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (1 / (s - 1)) + C := by
  have hσ := fun σ : K →+* ℂ ↦ f.weightOne_primeMoment_comp_embedding ι σ a ha
  have hsum (s : ℝ) (hs : 1 < s) :
      Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        (∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) * (q.val : ℝ) ^ (-s) := by
    simp_rw [Finset.sum_mul]
    exact summable_sum fun σ _ ↦ (hσ σ).1 s hs
  refine ⟨hsum, ?_⟩
  choose C δ hδ hbound using fun σ : K →+* ℂ ↦ (hσ σ).2
  refine ⟨∑ σ : K →+* ℂ, C σ, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ σ : K →+* ℂ,
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
        ‖σ (a q)‖ ^ 2 * (q.val : ℝ) ^ (-s)) ≤ Real.log (1 / (s - 1)) + C σ := by
    refine Filter.eventually_all.mpr fun σ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right 1 (hδ σ))] with s hs
    exact hbound σ s hs.1 hs.2
  filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun σ _ ↦ (hσ σ).1 s hs1]
  calc ∑ σ : K →+* ℂ, ∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
          ‖σ (a q)‖ ^ 2 * (q.val : ℝ) ^ (-s)
      ≤ ∑ σ : K →+* ℂ, (Real.log (1 / (s - 1)) + C σ) := Finset.sum_le_sum fun σ _ ↦ hs σ
    _ = (Fintype.card (K →+* ℂ) : ℝ) * Real.log (1 / (s - 1)) + ∑ σ : K →+* ℂ, C σ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Module.finrank ℚ K : ℝ) * Real.log (1 / (s - 1)) + ∑ σ : K →+* ℂ, C σ := by
        rw [NumberField.Embeddings.card K ℂ]

/-- Transporting a prime sum over `{q // q.Prime ∧ Nat.Coprime q N}` satisfying `P q` to
`primeIdealZetaSum` over `HeightOneSpectrum (𝓞 ℚ)`. -/
private theorem primeIdealZetaSum_eq_tsum_goodPrimes (N : ℕ)
    (P : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → Prop) (s : ℝ) :
    NumberField.Set.primeIdealZetaSum
        {v : HeightOneSpectrum (𝓞 ℚ) |
          ∃ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
            P ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, h⟩} s =
      ∑' q : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} // P q}, (q.val.val : ℝ) ^ (-s) := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ∃ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
      P ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, h⟩}
  let g : S → {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} // P q} := fun v ↦
    ⟨⟨Ideal.absNorm v.val.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v.val,
      v.property.1⟩, v.property.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun v₁ v₂ h ↦ Subtype.ext (Rat.HeightOneSpectrum.absNorm_asIdeal_injective
        (congrArg (fun x ↦ x.val.val) h)), fun q ↦ ?_⟩
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ) q.val.property.1
    have hsub : (⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v,
        hv.symm ▸ q.val.property.2⟩ : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) = q.val :=
      Subtype.ext hv
    exact ⟨⟨v, hv.symm ▸ q.val.property.2, hsub.symm ▸ q.property⟩, Subtype.ext (Subtype.ext hv)⟩
  rw [NumberField.Set.primeIdealZetaSum_def]
  exact (Equiv.ofBijective g hg).tsum_eq fun q ↦ (q.val.val : ℝ) ^ (-s)

/-- Markov bound on the reciprocal-power sum over primes where `a q` has a conjugate exceeding
`B > 0`. -/
private theorem tsum_exceptionalPrimes_le {N : ℕ} {K : Type*} [Field K] [NumberField K]
    {a : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → K} {B s : ℝ} (hB : 0 < B)
    (hsum : Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      (∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) * (q.val : ℝ) ^ (-s))
    {P : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → Prop}
    (hmarkov : ∀ q, P q → B ^ 2 ≤ ∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) :
    (∑' q : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} // P q}, (q.val.val : ℝ) ^ (-s)) ≤
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
        (∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2) * (q.val : ℝ) ^ (-s)) / B ^ 2 := by
  have hsum_exc : Summable fun q : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} // P q} ↦
      (q.val.val : ℝ) ^ (-s) := by
    refine ((hsum.div_const (B ^ 2)).comp_injective
      (i := (Subtype.val : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} // P q} → _))
      Subtype.val_injective).of_nonneg_of_le (fun _ ↦ by positivity) fun q ↦ ?_
    dsimp only [Function.comp_apply]
    rw [le_div_iff₀ (pow_pos hB 2), mul_comm]
    exact mul_le_mul_of_nonneg_right (hmarkov q.val q.property) (by positivity)
  rw [le_div_iff₀ (pow_pos hB 2), mul_comm, ← tsum_mul_left]
  exact (hsum_exc.mul_left (B ^ 2)).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ ↦ by positivity)
    (fun q ↦ mul_le_mul_of_nonneg_right (hmarkov q.val q.property) (by positivity)) hsum

/-- **Upper Dirichlet density bound for large weight-one eigenvalues** (Deligne–Serre, §5.2).
Let `f` be a weight-one good Hecke eigenform whose good-prime eigenvalues `a_q` lie in a number
field `K` via `ι : K →+* ℂ`. For every `B > 0`, the bounded integer set
`Y_B = {x ∈ K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B}` is finite, and the exceptional prime
set `{v | q ∤ N ∧ a_q ∉ Y_B}` has upper Dirichlet density at most `[K : ℚ] / B²`. -/
theorem isUpperDirichletDensityBound_exceptionalPrimes (f : EigenformAwayFromLevel N 1)
    {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (a : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → K)
    (ha : ∀ q, ι (a q) = f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)
    {B : ℝ} (hB : 0 < B) :
    let Y_B : Set K := {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B}
    Y_B.Finite ∧
      NumberField.Set.IsUpperDirichletDensityBound
        {v : HeightOneSpectrum (𝓞 ℚ) |
          ∃ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
            a ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, h⟩ ∉ Y_B}
        ((Module.finrank ℚ K : ℝ) / B ^ 2) := by
  intro Y_B
  refine ⟨NumberField.Embeddings.finite_of_norm_le K ℂ B, ?_⟩
  obtain ⟨hsum, C, hC⟩ := f.exists_tsum_sum_embeddings_norm_sq_le ι a ha
  have hmarkov (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) (hq : a q ∉ Y_B) :
      B ^ 2 ≤ ∑ σ : K →+* ℂ, ‖σ (a q)‖ ^ 2 := by
    have hint : IsIntegral ℤ (a q) := (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp
      (by simpa [ha q] using f.isIntegral_eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)
    have hnot : ¬ ∀ σ : K →+* ℂ, ‖σ (a q)‖ ≤ B := fun hle ↦ hq ⟨hint, hle⟩
    push Not at hnot
    obtain ⟨σ, hσ⟩ := hnot
    exact (pow_le_pow_left₀ hB.le hσ.le 2).trans
      (Finset.single_le_sum (fun τ _ ↦ sq_nonneg ‖τ (a q)‖) (Finset.mem_univ σ))
  rw [NumberField.Set.isUpperDirichletDensityBound_iff_eventually_div_log_one_div_sub_one_lt]
  intro ε hε
  have hlog_top := Real.tendsto_log_one_div_sub_atTop (1 : ℝ)
  have hlog_pos : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < Real.log (1 / (s - 1)) :=
    hlog_top.eventually_gt_atTop 0
  have htail : ∀ᶠ s : ℝ in 𝓝[>] 1, C / B ^ 2 / Real.log (1 / (s - 1)) < ε :=
    ((tendsto_const_nhds (x := C / B ^ 2)).div_atTop hlog_top).eventually (gt_mem_nhds hε)
  filter_upwards [hC, hlog_pos, htail, self_mem_nhdsWithin] with s hsC hlog hεs (hs1 : 1 < s)
  rw [primeIdealZetaSum_eq_tsum_goodPrimes N (fun q ↦ a q ∉ Y_B) s, div_lt_iff₀ hlog]
  rw [div_lt_iff₀ hlog] at hεs
  have hle := (tsum_exceptionalPrimes_le hB (hsum s hs1) hmarkov).trans
    (div_le_div_of_nonneg_right hsC (pow_nonneg hB.le 2))
  rw [add_div, ← div_mul_eq_mul_div] at hle
  linarith

/-- Only finitely many primes of `𝓞 ℚ` fail to be coprime to a nonzero level `N`. -/
private theorem finite_not_coprime_absNorm_rat (N : ℕ) [NeZero N] :
    {v : HeightOneSpectrum (𝓞 ℚ) | ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) N}.Finite :=
  Set.finite_coe_iff.mpr <| Finite.of_injective
    (f := fun v : {v : HeightOneSpectrum (𝓞 ℚ) | ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) N} ↦
      (⟨Ideal.absNorm v.val.asIdeal, Nat.mem_primeFactors.mpr
        ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v.val,
          (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v.val).coprime_iff_not_dvd.not_left.mp
            v.property, NeZero.ne N⟩⟩ : N.primeFactors))
    fun _ _ h ↦ Subtype.ext (Rat.HeightOneSpectrum.absNorm_asIdeal_injective
      (congrArg (fun x : N.primeFactors ↦ (x : ℕ)) h))

/-- **Finite set of algebraic integers capturing almost all weight-one eigenvalues (density form).**
For any weight-one good Hecke eigenform `f` and any `η > 0`, there is a finite set `Y : Finset ℂ`
of algebraic integers such that the exceptional prime set — consisting of all primes dividing `N`
together with all good primes whose eigenvalue lies outside `Y` — has upper Dirichlet density at
most `η`. -/
theorem exists_finset_isUpperDirichletDensityBound_notMem (f : EigenformAwayFromLevel N 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y : Finset ℂ, (∀ y ∈ Y, IsIntegral ℤ y) ∧
      NumberField.Set.IsUpperDirichletDensityBound
        {v : HeightOneSpectrum (𝓞 ℚ) |
          ∀ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
            f.eigenvalue ⟨Ideal.absNorm v.asIdeal,
              (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).pos⟩ h ∉ Y}
        η := by
  classical
  let K := CoefficientField f.primitiveAssociate
  let a : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → K := fun q ↦
    ⟨f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2,
      f.qExpansion_coeff_primitiveAssociate ⟨q.val, q.property.1.pos⟩ q.property.2 ▸
        coeff_mem_CoefficientField f.primitiveAssociate ⟨q.val, q.property.1.pos⟩⟩
  let B : ℝ := Real.sqrt ((Module.finrank ℚ K : ℝ) / η) + 1
  have hB : 0 < B := by positivity
  obtain ⟨hfin, hdens⟩ := f.isUpperDirichletDensityBound_exceptionalPrimes K.val.toRingHom a
    (fun _ ↦ rfl) hB
  let Y : Finset ℂ := hfin.toFinset.image (fun x : K ↦ (x : ℂ))
  have hYint : ∀ y ∈ Y, IsIntegral ℤ y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hfin.mem_toFinset.mp hx).1.map K.val.toIntAlgHom
  have hBsq : (Module.finrank ℚ K : ℝ) / B ^ 2 ≤ η := by
    have hsq : Real.sqrt ((Module.finrank ℚ K : ℝ) / η) ^ 2 = (Module.finrank ℚ K : ℝ) / η :=
      Real.sq_sqrt (by positivity)
    have hlt : (Module.finrank ℚ K : ℝ) / η < B ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((Module.finrank ℚ K : ℝ) / η)]
    rw [div_le_iff₀ (pow_pos hB 2)]
    linarith [(div_lt_iff₀ hη).mp hlt]
  have hdiff_fin :
      ({v : HeightOneSpectrum (𝓞 ℚ) | ∀ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
          f.eigenvalue ⟨Ideal.absNorm v.asIdeal,
            (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).pos⟩ h ∉ Y} ∆
       {v : HeightOneSpectrum (𝓞 ℚ) | ∃ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
          a ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, h⟩ ∉
            {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B}}).Finite := by
    refine (finite_not_coprime_absNorm_rat N).subset fun v hv hcop ↦ ?_
    have hmem_iff : f.eigenvalue ⟨Ideal.absNorm v.asIdeal,
        (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).pos⟩ hcop ∈ Y ↔
        a ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, hcop⟩ ∈
          {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B} := by
      simp only [Y, Finset.mem_image, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun ha' ↦ ⟨_, ha', rfl⟩⟩
      exact (Subtype.ext hxe : x =
        a ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, hcop⟩) ▸ hx
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ⟨hcop, mt hmem_iff.mpr (h1 hcop)⟩
    · exact h2 fun _ ↦ mt hmem_iff.mp h1.2
  exact ⟨Y, hYint, (hdens.mono hBsq).of_finite_symmDiff hdiff_fin⟩

/-- **Weight-one finite-eigenvalues theorem** (Deligne–Serre, §5.2). Outside a prime set of
arbitrarily small upper Dirichlet density, the good eigenvalues of a weight-one cusp form lie in a
finite set. The bound uses `log (1 / (s - 1))` as its prime-sum normalization near one. -/
theorem weightOne_finiteEigenvalues (f : EigenformAwayFromLevel N 1) (η : ℝ) (hη : 0 < η) :
    ∃ Y : Finset ℂ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 1 < s → s < 1 + δ →
        (∑' q : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} //
          f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2 ∉ Y},
          (q.val.val : ℝ) ^ (-s)) ≤ (η + ε) * Real.log (1 / (s - 1)) := by
  obtain ⟨Y, -, hdens_all⟩ := f.exists_finset_isUpperDirichletDensityBound_notMem hη
  have hdens : NumberField.Set.IsUpperDirichletDensityBound
      {v : HeightOneSpectrum (𝓞 ℚ) | ∃ h : Nat.Coprime (Ideal.absNorm v.asIdeal) N,
        f.eigenvalue ⟨Ideal.absNorm v.asIdeal,
          (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).pos⟩ h ∉ Y} η :=
    hdens_all.mono_set (by intro v ⟨_, hmem⟩ _; exact hmem)
  refine ⟨Y, fun ε hε ↦ ?_⟩
  have hev :=
    (NumberField.Set.isUpperDirichletDensityBound_iff_eventually_div_log_one_div_sub_one_lt _ η).mp
      hdens ε hε
  have hlog_pos : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < Real.log (1 / (s - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0
  have hcomb : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (∑' q : {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} //
        f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2 ∉ Y},
        (q.val.val : ℝ) ^ (-s)) ≤ (η + ε) * Real.log (1 / (s - 1)) := by
    filter_upwards [hev, hlog_pos] with s hs hlog
    rw [primeIdealZetaSum_eq_tsum_goodPrimes N
      (fun q ↦ f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2 ∉ Y) s] at hs
    exact ((div_lt_iff₀ hlog).mp hs).le
  obtain ⟨b, hb, hIoo⟩ := (nhdsGT_basis (1 : ℝ)).eventually_iff.mp hcomb
  exact ⟨b - 1, sub_pos.mpr hb, fun s hs1 hs2 ↦ hIoo ⟨hs1, by linarith⟩⟩

end HeckeRing.GL2.EigenformAwayFromLevel
