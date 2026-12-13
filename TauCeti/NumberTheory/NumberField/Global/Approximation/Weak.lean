/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.Analysis.AbsoluteValue.Equivalence
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.RingTheory.Valuation.Approximation
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# Weak approximation at finite and infinite places

This file proves Artin--Whaples weak approximation for a number field in a finite product that
contains both nonarchimedean and archimedean completions.  The finite factors are Mathlib's
`HeightOneSpectrum.adicCompletion`, and the infinite factors are
`NumberField.InfinitePlace.Completion`.

The proof first applies Mathlib's weak approximation theorem for inequivalent real absolute
values to the disjoint union of the chosen places.  At a finite place, the normalized discrete
valuation is viewed as a real absolute value through `Valuation.toRealAbsoluteValue`.  Distinct
finite places are inequivalent, distinct infinite places are inequivalent, and a finite place is
inequivalent to an infinite one because every algebraic integer has finite absolute value at most
one whereas every infinite place sends `2` to `2`.

The resulting approximation inside the number field is then promoted to the actual completions.
Density of the field in each individual completion supplies nearby field-valued targets, and a
second simultaneous approximation remains inside the prescribed product neighbourhood.

Two consequences for a *unit* of `K` are derived from it.  Prescribing an approximation target at
each of finitely many finite places and a sign at each real place is one open condition on the
product, so one element of `Kˣ` meets all of them at once; specializing the finite targets to
elements of prescribed valuation gives independent valuations instead.  The archimedean half of the
prescription is not redone here: the target family and the estimate that reads a sign off an
approximation of it are
`NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq` and
`NumberField.InfinitePlace.IsReal.mul_pos_of_apply_sub_lt`, shared with the purely archimedean
statement `NumberField.exists_ne_zero_forall_isReal_pos`.

The conclusions use `Kˣ` to package the required nonvanishing and make `signHom` applicable.  A
`K`-valued formulation would instead need an explicit `x ≠ 0` condition and sign predicates stated
directly in terms of the real embeddings.

## Main results

* `GlobalNumberFields.weakApproximation_denseRange`: the diagonal image of a number field is dense
  in every finite product of finite and infinite completions.
* `GlobalNumberFields.exists_galois_padic_approximation`: simultaneous approximation in a Galois
  number field at embeddings into `p`-adic algebraic closures and at infinite places.
* `GlobalNumberFields.denseRange_algebraMap_embedding_of_isReal`: the same with each real
  completion read as `ℝ` through the embedding of its real place.
* `GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq`: one field unit of `K`
  approximates
  independently prescribed targets at finitely many finite places while realizing a prescribed
  sign at every real place.
* `GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq`: the same with prescribed
  valuations in place of the approximation targets.

## References

The weak approximation theorem is due to E. Artin and G. Whaples, *Axiomatic characterization of
fields by the product formula for valuations*, Bull. Amer. Math. Soc. **51** (1945).  The mixed
number-field formulation also appears in J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number
Theory*, Chapter II.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace Set Topology
open scoped NNReal Topology WithZero

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

private abbrev FinitePlace (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K))) :=
  {v : HeightOneSpectrum (RingOfIntegers K) // v ∈ S}

private noncomputable def mixedAbsoluteValue
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)} :
    FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → AbsoluteValue K ℝ
  | .inl v => (v.val.valuation K).toRealAbsoluteValue
  | .inr w => w.val.val

private theorem mixedAbsoluteValue_isNontrivial
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (v : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf}) :
    (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) v).IsNontrivial := by
  cases v with
  | inl v =>
      exact (Valuation.toRealAbsoluteValue_isNontrivial_iff (v.val.valuation K)).mpr inferInstance
  | inr w =>
      exact w.val.isNontrivial

private theorem finite_mixedAbsoluteValue_not_isEquiv_infinite
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (v : FinitePlace K Sₑ) (w : {w : InfinitePlace K // w ∈ Sinf}) :
    ¬(mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)).IsEquiv
      (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w)) := by
  intro h
  have hfinite : mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) (2 : K) ≤
      mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) 1 := by
    rw [mixedAbsoluteValue, Valuation.toRealAbsoluteValue_le_iff, map_one,
      ← map_ofNat (algebraMap (RingOfIntegers K) K) 2]
    exact v.val.valuation_le_one (K := K) 2
  have hinfinite : ¬mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w) (2 : K) ≤
      mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w) 1 := by
    have hw : (1 : ℝ) < w.val.val (2 : K) := by
      rw [← InfinitePlace.coe_apply, ← Nat.cast_ofNat (R := K) (n := 2),
        InfinitePlace.map_natCast]
      norm_num
    simpa only [mixedAbsoluteValue, map_one, not_le] using hw
  exact hinfinite ((h (2 : K) 1).mp hfinite)

private theorem mixedAbsoluteValue_pairwise_not_isEquiv
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)} :
    Pairwise fun v w : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} =>
      ¬(mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) v).IsEquiv
        (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) w) := by
  intro v w hvw
  cases v with
  | inl v =>
      cases w with
      | inl w =>
          intro h
          apply hvw
          apply congrArg Sum.inl
          apply Subtype.ext
          exact HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K)
            ((Valuation.toRealAbsoluteValue_isEquiv_iff _ _).mp h)
      | inr w =>
          exact finite_mixedAbsoluteValue_not_isEquiv_infinite v w
  | inr v =>
      cases w with
      | inl w =>
          exact fun h => finite_mixedAbsoluteValue_not_isEquiv_infinite w v h.symm
      | inr w =>
          intro h
          apply hvw
          apply congrArg Sum.inr
          apply Subtype.ext
          exact (InfinitePlace.eq_iff_isEquiv (K := K)).mpr h

private theorem exists_mixed_approximation
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (aₑ : FinitePlace K Sₑ → K) (ainf : {w : InfinitePlace K // w ∈ Sinf} → K)
    (εₑ : FinitePlace K Sₑ → ℤᵐ⁰) (hεₑ : ∀ v, εₑ v ≠ 0)
    (einf : {w : InfinitePlace K // w ∈ Sinf} → ℝ) (heinf : ∀ w, 0 < einf w) :
    ∃ x : K, (∀ v, v.val.valuation K (x - aₑ v) < εₑ v) ∧
      ∀ w, w.val (x - ainf w) < einf w := by
  classical
  choose p hp using fun (v : FinitePlace K Sₑ) => v.val.valuation_surjective K (εₑ v)
  let a : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → K
    | .inl v => aₑ v
    | .inr w => ainf w
  let ρ : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → ℝ
    | .inl v => mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) (p v)
    | .inr w => einf w
  have hρ : ∀ i, 0 < ρ i := by
    rintro (v | w)
    · exact (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)).pos_iff.mpr
        ((v.val.valuation K).ne_zero_iff.mp (hp v ▸ hεₑ v))
    · exact heinf w
  cases @isEmpty_or_nonempty (FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf}) with
  | inl h =>
      refine ⟨0,
        fun v => (h.false (Sum.inl (β := {w : InfinitePlace K // w ∈ Sinf}) v)).elim,
        fun w => (h.false (Sum.inr (α := FinitePlace K Sₑ) w)).elim⟩
  | inr h =>
      let _ := Fintype.ofFinite (FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf})
      let r := Finset.univ.inf' Finset.univ_nonempty ρ
      have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun i _ => hρ i
      obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi
          (v := fun i : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} =>
            mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) i)
          (fun i => mixedAbsoluteValue_isNontrivial i)
          mixedAbsoluteValue_pairwise_not_isEquiv).exists_dist_lt
        (fun i => WithAbs.toAbs
          (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) i) (a i)) (ε := r) hr
      refine ⟨x, fun v => ?_, fun w => ?_⟩
      · have hv := (dist_pi_lt_iff hr).mp hx (Sum.inl v)
        rw [dist_comm, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at hv
        simp only [a] at hv
        have hvρ : mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)
            (x - aₑ v) < ρ (Sum.inl v) :=
          hv.trans_le (Finset.inf'_le ρ (Finset.mem_univ (Sum.inl v)))
        simp only [ρ] at hvρ
        rw [← hp v]
        exact lt_of_not_ge fun h => not_le.mpr hvρ
          ((Valuation.toRealAbsoluteValue_le_iff _).mpr h)
      · have hw := (dist_pi_lt_iff hr).mp hx (Sum.inr w)
        rw [dist_comm, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at hw
        simp only [a, mixedAbsoluteValue] at hw
        exact hw.trans_le (Finset.inf'_le ρ (Finset.mem_univ (Sum.inr w)))

/-- **Artin--Whaples weak approximation at mixed places.** For finite sets `Sₑ` of finite
places and `Sinf` of infinite places, the diagonal image of a number field `K` is dense in the
product of the corresponding finite and infinite completions.

The finite factors are Mathlib's normalized adic completions and the infinite factors are its
completions of `K` at `InfinitePlace K`; in particular, this is not merely approximation inside
copies of `K` equipped with the place topologies. -/
theorem weakApproximation_denseRange
    (Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))) (Sinf : Finset (InfinitePlace K)) :
    DenseRange fun x : K =>
      ((fun v : {v : HeightOneSpectrum (RingOfIntegers K) // v ∈ Sₑ} =>
          algebraMap K (v.val.adicCompletion K) x),
        fun w : {w : InfinitePlace K // w ∈ Sinf} => algebraMap K w.val.Completion x) := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨y, hyU⟩
  obtain ⟨Uₑ, Uinf, hUₑ, hyₑ, hUinf, hyinf, hprod⟩ :=
    mem_nhds_prod_iff'.mp (hU.mem_nhds hyU)
  obtain ⟨Vₑ, hVₑ, hVₑU⟩ := (isOpen_pi_iff'.mp hUₑ) y.1 hyₑ
  obtain ⟨Vinf, hVinf, hVinfU⟩ := (isOpen_pi_iff'.mp hUinf) y.2 hyinf
  choose aₑ haₑ using fun (v : FinitePlace K Sₑ) =>
    (v.val.denseRange_algebraMap K).exists_mem_open (hVₑ v).1 ⟨y.1 v, (hVₑ v).2⟩
  have hdenseinf (w : {w : InfinitePlace K // w ∈ Sinf}) :
      DenseRange (fun x : K => algebraMap K w.val.Completion x) := by
    simp only [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
    change DenseRange
      (((↑) : WithAbs w.val.val → w.val.Completion) ∘ (WithAbs.equiv w.val.val).symm)
    exact (AbsoluteValue.Completion.denseRange_coe (v := w.val.val)).comp
      (WithAbs.equiv w.val.val).symm.surjective.denseRange
      (AbsoluteValue.Completion.continuous_coe (v := w.val.val))
  choose ainf hainf using fun (w : {w : InfinitePlace K // w ∈ Sinf}) =>
    (hdenseinf w).exists_mem_open (hVinf w).1 ⟨y.2 w, (hVinf w).2⟩
  choose γ hγ using fun (v : FinitePlace K Sₑ) =>
    Valued.mem_nhds.mp ((hVₑ v).1.mem_nhds (haₑ v))
  choose einf heinf hballinf using fun (w : {w : InfinitePlace K // w ∈ Sinf}) =>
    Metric.mem_nhds_iff.mp ((hVinf w).1.mem_nhds (hainf w))
  -- Convert the value-group radii supplied by the valued topology back to `ℤᵐ⁰` radii.
  let εₑ : FinitePlace K Sₑ → ℤᵐ⁰ := fun v =>
    MonoidWithZeroHom.ValueGroup₀.embedding
      (γ v : (Valued.v : Valuation (v.val.adicCompletion K) ℤᵐ⁰).ValueGroup₀)
  have hεₑ : ∀ v, εₑ v ≠ 0 := fun v => by
    intro h
    apply Units.ne_zero (γ v)
    apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
    -- Unfold only the chosen radius; the value-group embedding itself remains abstract.
    change MonoidWithZeroHom.ValueGroup₀.embedding
      (γ v : (Valued.v : Valuation (v.val.adicCompletion K) ℤᵐ⁰).ValueGroup₀) = 0 at h
    rw [map_zero]
    exact h
  obtain ⟨x, hxₑ, hxinf⟩ := exists_mixed_approximation aₑ ainf εₑ hεₑ einf heinf
  refine ⟨_, ?_, ⟨x, rfl⟩⟩
  apply hprod
  constructor
  · apply hVₑU
    intro v _
    apply hγ v
    -- `Valued.mem_nhds` presents the ball using `restrict`; expose that exact predicate.
    change Valued.v.restrict
      (algebraMap K (v.val.adicCompletion K) x -
        algebraMap K (v.val.adicCompletion K) (aₑ v)) < γ v
    rw [Valuation.restrict_lt_iff_lt_embedding]
    rw [← map_sub]
    -- The completion algebra map is the canonical coercion on field elements.
    change Valued.v ((x - aₑ v : K) : v.val.adicCompletion K) < εₑ v
    rw [v.val.valuedAdicCompletion_eq_valuation']
    exact hxₑ v
  · apply hVinfU
    intro w _
    apply hballinf w
    -- `Metric.mem_nhds_iff` presents the chosen neighbourhood as this open ball.
    change dist (algebraMap K w.val.Completion x)
      (algebraMap K w.val.Completion (ainf w)) < einf w
    rw [dist_eq_norm, ← map_sub, NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe,
      ← (WithAbs.equiv w.val.val).apply_symm_apply (x - ainf w),
      AbsoluteValue.Completion.norm_coe]
    exact hxinf w

/-- **Approximation at Galois `p`-adic embeddings.** Let
`K ⊆ AlgebraicClosure ℚ_[p]` be a number field Galois over `ℚ`, let `y₀ ∈ K`, and let `L` be a
finite set of primes other than `p`. Some `Y ∈ K` is close to `y₀`, while every embedding of
`K` into `AlgebraicClosure ℚ_[p]` not induced by `G_{ℚ_p}`, every embedding into
`AlgebraicClosure ℚ_[ℓ]` for `ℓ ∈ L`, and every infinite place send `Y` close to `1`. -/
theorem exists_galois_padic_approximation (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ_[p])) [NumberField K] [IsGalois ℚ K]
    {L : Finset ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime) (hpL : p ∉ L) (y₀ : K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : K, ‖(Y : AlgebraicClosure ℚ_[p]) - y₀‖ < ρ ∧
      (∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[p],
        (∃ h : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p], ∀ x : K, φ x = h x) ∨
          ‖φ Y - 1‖ < ρ) ∧
      (∀ ℓ (hℓ : ℓ ∈ L), haveI : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
        ∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ], ‖φ Y - 1‖ < ρ) ∧
      ∀ w : InfinitePlace K, w (Y - 1) < ρ := by
  classical
  let Sp : Finset (AbsoluteValue K ℝ) :=
    Finset.univ.image fun φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[p] ↦ place φ.toRingHom
  let SL : Finset (AbsoluteValue K ℝ) := L.attach.biUnion fun ℓ ↦
    haveI : Fact ℓ.val.Prime := ⟨hL ℓ.val ℓ.property⟩
    Finset.univ.image fun φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ.val] ↦ place φ.toRingHom
  let Si : Finset (AbsoluteValue K ℝ) := Finset.univ.image fun w : InfinitePlace K ↦ w.val
  let S := Sp ∪ SL ∪ Si
  -- An infinite place restricts on `ℚ` to the real absolute value.
  have hreal (w : InfinitePlace K) (r : ℚ) : w (r : K) = Rat.AbsoluteValue.real r := by
    rw [InfinitePlace.map_ratCast, Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs,
      ← Real.norm_eq_abs, Rat.norm_cast_real]
  -- An embedding into `AlgebraicClosure ℚ_[q]` restricts on `ℚ` to the `q`-adic absolute value.
  have hpadic (q : ℕ) [Fact q.Prime] (φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[q]) (r : ℚ) :
      place φ.toRingHom (r : K) = Rat.AbsoluteValue.padic q r := by
    rw [← eq_ratCast (algebraMap ℚ K) r]
    exact AbsoluteValue.LiesOver.apply_algebraMap _ r
  -- Every absolute value of `S` restricts on `ℚ` to a standard one.
  have hstd : ∀ v ∈ S, ∃ a, Rat.AbsoluteValue.IsStandard a ∧ ∀ r : ℚ, v r = a r := by
    intro v hv
    simp only [S, Sp, SL, Si, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_attach] at hv
    rcases hv with (⟨φ, rfl⟩ | ⟨ℓ, φ, rfl⟩) | ⟨w, rfl⟩
    · exact ⟨_, .padic p, hpadic p φ⟩
    · have : Fact ℓ.val.Prime := ⟨hL ℓ.val ℓ.property⟩
      exact ⟨_, .padic ℓ.val, hpadic ℓ.val φ⟩
    · exact ⟨_, .real, hreal w⟩
  let v₀ : AbsoluteValue K ℝ := place (K.val : K →ₐ[ℚ] AlgebraicClosure ℚ_[p]).toRingHom
  have hv₀ : v₀ ∈ S := by
    simp only [S, Sp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨K.val, rfl⟩)
  -- Only `v₀` restricts to the `p`-adic absolute value at `p` among the other places.
  have hv₀p : v₀ (p : ℚ) = Rat.AbsoluteValue.padic p p := hpadic p K.val p
  obtain ⟨Y, hY⟩ := exists_forall_apply_sub_lt S
    (fun v hv ↦ by
      obtain ⟨a, ha, hva⟩ := hstd v hv
      exact AbsoluteValue.isNontrivial_of_forall_natCast_eq ha.isNontrivial
        (fun n ↦ by simpa using hva (n : ℚ)))
    (fun v hv w hw h ↦ by
      obtain ⟨a, ha, hva⟩ := hstd v hv
      obtain ⟨b, hb, hwb⟩ := hstd w hw
      exact h.eq_of_isStandard ha hb (fun n ↦ by simpa using hva (n : ℚ))
        (fun n ↦ by simpa using hwb (n : ℚ)))
    (fun v ↦ if v = v₀ then y₀ else 1) hρ
  have hv₀pne : v₀ (p : ℚ) ≠ 1 := by
    rw [hv₀p, Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    push_cast
    exact (inv_lt_one_of_one_lt₀ this).ne
  have hone : ∀ v ∈ S, v (p : ℚ) = 1 → v (Y - 1) < ρ := fun v hv hvp ↦ by
    have h := hY v hv
    rwa [ite_eq_right (by rintro rfl; exact hv₀pne hvp)] at h
  refine ⟨Y, ?_, fun φ ↦ ?_, fun ℓ hℓ φ ↦ ?_, fun w ↦ ?_⟩
  · have h := hY v₀ hv₀
    rw [ite_eq_left rfl] at h
    simpa [v₀] using h
  · have hφS : place φ.toRingHom ∈ S := by
      simp only [S, Sp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨φ, rfl⟩)
    by_cases hφ : place φ.toRingHom = v₀
    · left
      obtain ⟨h, hh⟩ := exists_algEquiv_apply_eq_of_norm_apply_eq p K φ fun x ↦ by
        simpa [v₀] using congr($hφ x)
      exact ⟨h, fun x ↦ (hh x).symm⟩
    · right
      have h := hY _ hφS
      rw [ite_eq_right hφ] at h
      simpa using h
  · have : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
    have hφS : place φ.toRingHom ∈ S := by
      simp only [S, SL, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_attach]
      exact Or.inl (Or.inr ⟨⟨ℓ, hℓ⟩, φ, rfl⟩)
    have h := hone _ hφS (by
      rw [hpadic ℓ φ, Rat.AbsoluteValue.padic_eq_padicNorm]
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h : ℓ = p ↦ hpL (h ▸ hℓ)), Rat.cast_one])
    simpa using h
  · have hwS : w.val ∈ S := by
      simp only [S, Si, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨w, rfl⟩
    refine (hY _ hwS).trans_eq' (congrArg _ ?_)
    rw [ite_eq_right]
    intro hw
    have := congr($hw (p : ℚ))
    have hwp : w.val (p : ℚ) = Rat.AbsoluteValue.real p := hreal w p
    rw [hwp, Rat.AbsoluteValue.real_eq_abs, hv₀p,
      Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime] at this
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h2 : ((p : ℚ)⁻¹ : ℝ) < 1 := by push_cast; exact inv_lt_one_of_one_lt₀ h1
    rw [abs_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)] at this
    push_cast at this h2
    linarith

/-- **Approximation of a local element, with the `p`-adic and global conditions of
`exists_galois_padic_approximation`.** Let `K ⊆ AlgebraicClosure ℚ_[p]` be a number field Galois
over `ℚ`, and let `M` be a `ℚ_[p]`-subfield of the same algebraic closure contained in the
field `ℚ_[p](K)` generated by `K`. For `y ∈ M` nonzero and `0 < ρ`, some nonzero `Y ∈ K` is
within `ρ * ‖y‖` of `y` in `AlgebraicClosure ℚ_[p]`. Moreover `Y` is `ρ`-close to `1` at every
embedding of `K` into `AlgebraicClosure ℚ_[p]` that is not induced by a `ℚ_[p]`-automorphism, at
every embedding into `AlgebraicClosure ℚ_[ℓ]` for `ℓ ∈ L` (a finite set of primes other than `p`),
and at every infinite place. -/
theorem exists_approx_of_le_adjoin (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ_[p])) [NumberField K] [IsGalois ℚ K]
    (M : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hMK : M ≤ IntermediateField.adjoin ℚ_[p] (K : Set (AlgebraicClosure ℚ_[p])))
    {L : Finset ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime) (hpL : p ∉ L) (y : M) (hy0 : y ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : K, Y ≠ 0 ∧ ‖(Y : AlgebraicClosure ℚ_[p]) - y‖ < ρ * ‖(y : AlgebraicClosure ℚ_[p])‖ ∧
      (∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[p],
        (∃ h : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p], ∀ x : K, φ x = h x) ∨
          ‖φ Y - 1‖ < ρ) ∧
      (∀ ℓ (hℓ : ℓ ∈ L), haveI : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
        ∀ φ : K →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ], ‖φ Y - 1‖ < ρ) ∧
      ∀ w : InfinitePlace K, w (Y - 1) < ρ := by
  have hynorm : 0 < ‖(y : AlgebraicClosure ℚ_[p])‖ := norm_pos_iff.mpr (by simpa using hy0)
  -- Work with the tolerance `min ρ 1`, which is at most one.
  obtain ⟨ρ', hρ'pos, hρ'ρ, hρ'1⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ' ≤ 1 :=
    ⟨min ρ 1, lt_min hρ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨y₀, hy₀K, hy₀⟩ := exists_mem_norm_sub_lt_of_mem_adjoin p K (hMK y.property)
    (ε := ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ / 2) (by positivity)
  obtain ⟨Y, hY0, hYp, hYL, hYinf⟩ := GlobalNumberFields.exists_galois_padic_approximation p K hL
    hpL ⟨y₀, hy₀K⟩ (ρ := min (ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ / 2) ρ')
    (lt_min (by positivity) hρ'pos)
  have hYy : ‖(Y : AlgebraicClosure ℚ_[p]) - y‖ < ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ := by
    calc ‖(Y : AlgebraicClosure ℚ_[p]) - y‖
        = ‖((Y : AlgebraicClosure ℚ_[p]) - y₀) + (y₀ - y)‖ := by ring_nf
      _ ≤ ‖(Y : AlgebraicClosure ℚ_[p]) - y₀‖ + ‖y₀ - (y : AlgebraicClosure ℚ_[p])‖ :=
        norm_add_le _ _
      _ < ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ / 2 + ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ / 2 :=
        add_lt_add (hY0.trans_le (min_le_left _ _)) (by rwa [norm_sub_rev])
      _ = ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ := by ring
  have hρ'ρ' (a : ℝ) (h : a < min (ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ / 2) ρ') : a < ρ :=
    (h.trans_le (min_le_right _ _)).trans_le hρ'ρ
  refine ⟨Y, ?_, hYy.trans_le (mul_le_mul_of_nonneg_right hρ'ρ hynorm.le),
    fun φ ↦ (hYp φ).imp_right (hρ'ρ' _), fun ℓ hℓ φ ↦ hρ'ρ' _ (hYL ℓ hℓ φ),
    fun w ↦ hρ'ρ' _ (hYinf w)⟩
  rintro rfl
  have : ‖(y : AlgebraicClosure ℚ_[p])‖ < ρ' * ‖(y : AlgebraicClosure ℚ_[p])‖ := by simpa using hYy
  nlinarith [mul_le_of_le_one_left hynorm.le hρ'1]

/-- **Weak approximation at finite and real places.** The diagonal image of a number field is
dense in the product of its completions at finitely many finite places and of `ℝ` at finitely
many real places, embedded through the real embeddings of those places. -/
theorem denseRange_algebraMap_embedding_of_isReal
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Finset {w : InfinitePlace K // w.IsReal}) :
    DenseRange fun x : K =>
      ((fun v : S => algebraMap K (v.val.adicCompletion K) x),
        fun w : T => embedding_of_isReal w.val.property x) := by
  classical
  let Sinf : Finset (InfinitePlace K) := T.map (Function.Embedding.subtype _)
  have hmem (w : T) : w.val.val ∈ Sinf := Finset.mem_map_of_mem _ w.property
  have hreal (u : {u // u ∈ Sinf}) : ∃ h : u.val.IsReal, ⟨u.val, h⟩ ∈ T := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨w.property, hw⟩
  choose hr hrT using hreal
  -- Read each archimedean completion as `ℝ` through its real embedding.
  let r : (∀ u : {u // u ∈ Sinf}, u.val.Completion) → ∀ _ : T, ℝ :=
    fun y w => Completion.extensionEmbeddingOfIsReal w.val.property (y ⟨w.val.val, hmem w⟩)
  have hrc : Continuous r := continuous_pi fun w =>
    (Completion.isometry_extensionEmbeddingOfIsReal w.val.property).continuous.comp
        (continuous_apply _)
  have hrs : Function.Surjective r := fun t => by
    choose y hy using fun u : {u // u ∈ Sinf} =>
      Completion.surjective_extensionEmbeddingOfIsReal (hr u) (t ⟨_, hrT u⟩)
    exact ⟨y, funext fun w => hy ⟨w.val.val, hmem w⟩⟩
  have hdense := (Prod.map_surjective.mpr ⟨Function.surjective_id, hrs⟩).denseRange.comp
    (weakApproximation_denseRange S Sinf) (continuous_id.prodMap hrc)
  convert hdense using 1
  funext x
  ext w
  · rw [Function.comp_apply, Prod.map_fst, id]
  · rw [Function.comp_apply, Prod.map_snd]
    simp only [r, NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
    exact ((Completion.extensionEmbeddingOfIsReal_coe w.val.property (WithAbs.toAbs _ x)).trans
      (by simp)).symm

/-! ### Simultaneous approximation in `Kˣ`

The two statements below use `Kˣ` to package the required nonvanishing and make `signHom`
applicable.  A `K`-valued version would need an explicit `x ≠ 0` condition and would state the sign
requirements directly as predicates on the real embeddings.
-/

/-- **Simultaneous approximation with prescribed signs.**  Given a finite set `S` of finite
places, a target `a v` and a nonzero radius `γ v` at each place of `S`, and a prescribed sign at
*every* real place, one and the same field unit of `K` approximates each finite target to within
its own radius and has each prescribed sign.

The finite conditions are independent of one another and of the archimedean ones; this is the
`Kˣ`-valued form of `weakApproximation_denseRange`, and it is what a congruence-and-positivity
statement for a modulus is built from. -/
theorem exists_fieldUnit_valuation_sub_lt_and_signHom_eq
    {S : Finset (HeightOneSpectrum (RingOfIntegers K))}
    (a : HeightOneSpectrum (RingOfIntegers K) → K)
    (γ : HeightOneSpectrum (RingOfIntegers K) → ℤᵐ⁰) (hγ : ∀ v ∈ S, γ v ≠ 0)
    (s : {w : InfinitePlace K // w.IsReal} → ℤˣ) :
    ∃ x : Kˣ, (∀ v ∈ S, v.valuation K ((x : K) - a v) < γ v) ∧ signHom x = s := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  -- The archimedean targets: absolute value one everywhere, with the prescribed signs.
  obtain ⟨b, hbabs, hbsign⟩ :=
    NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq (K := K) s
  obtain ⟨x, hxf, hxi⟩ := exists_mixed_approximation (Sₑ := S) (Sinf := Finset.univ)
    (fun v => a v.val) (fun w => b w.val) (fun v => γ v.val) (fun v => hγ v.val v.property)
    (fun _ => 1) (fun _ => one_pos)
  have hxi' : ∀ w : InfinitePlace K, w (x - b w) < w (b w) := fun w =>
    (hxi ⟨w, Finset.mem_univ w⟩).trans_eq (hbabs w).symm
  have hx0 := NumberField.InfinitePlace.ne_zero_of_apply_sub_lt (hxi' w₀)
  refine ⟨Units.mk0 x hx0, fun v hv => by simpa using hxf ⟨v, hv⟩, ?_⟩
  funext w
  have h := w.property.mul_pos_of_apply_sub_lt (hxi' w.val)
  rw [hbsign w] at h
  rcases Int.units_eq_one_or (s w) with hs | hs <;> rw [hs] at h ⊢
  · rw [signHom_apply_eq_one_iff, Units.val_mk0]
    simpa using h
  · rw [signHom_apply_eq_neg_one_iff, Units.val_mk0]
    simpa using h

/-- **Independent valuations at finitely many finite places, with prescribed signs.**  There is a
field unit of `K` whose valuation at each place of a finite set `S` is the prescribed one, and whose
sign at each real place is the prescribed one.

The valuations at the places of `S` are prescribed independently of one another and of the signs,
and `WithZero.exp (n v)` is an arbitrary nonzero value of `v.valuation K`, so this produces a field
unit of prescribed order at each prime of a modulus and of prescribed sign at each of its real
places — the form in which an ideal is moved to a representative prime to that modulus. -/
theorem exists_fieldUnit_valuation_eq_and_signHom_eq
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (n : HeightOneSpectrum (RingOfIntegers K) → ℤ)
    (s : {w : InfinitePlace K // w.IsReal} → ℤˣ) :
    ∃ x : Kˣ, (∀ v ∈ S, v.valuation K (x : K) = WithZero.exp (n v)) ∧ signHom x = s := by
  -- Approximate targets of the required valuation; `Valuation.map_eq_of_sub_lt` then turns
  -- "close to a target" into "equal valuation".
  choose p hp using fun v : HeightOneSpectrum (RingOfIntegers K) =>
    v.valuation_surjective K (WithZero.exp (n v))
  obtain ⟨x, hxf, hxs⟩ := exists_fieldUnit_valuation_sub_lt_and_signHom_eq (S := S) p
    (fun v => WithZero.exp (n v)) (fun _ _ => WithZero.exp_ne_zero) s
  refine ⟨x, fun v hv => ?_, hxs⟩
  have hlt : v.valuation K ((x : K) - p v) < v.valuation K (p v) := by
    rw [hp v]
    exact hxf v hv
  rw [Valuation.map_eq_of_sub_lt (v.valuation K) hlt, hp v]

omit [NumberField K] in
/-- **A field unit which is negative at every real place.**

Being negative at a real place is exactly being a nonsquare there, so this supplies, in a single
element of `Kˣ`, the datum `b` that a sign prescription reads off at the real places of its
prescribed set.  Signs are not the only datum a prescription can impose on a field unit —
`exists_fieldUnit_valuation_eq_and_signHom_eq` prescribes finite-place valuations as well — but
they are the one datum that a single element of `Kˣ` realizes at every real place at once. -/
theorem exists_fieldUnit_negative_at :
    ∃ x : Kˣ, ∀ w : {w : InfinitePlace K // w.IsReal}, embedding_of_isReal w.property (x : K) < 0 :=
  ⟨-1, fun _ => by simp⟩

end TauCeti.GlobalNumberFields
