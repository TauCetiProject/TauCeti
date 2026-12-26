/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.SeparatedSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Separation
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FiniteThetaBound
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Galois
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep

/-!
# Theta values of the vacuum and of its Galois conjugates

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, `U` a definite framed hermitian space of
rank `n` (all signs `+1`), `θ` a theta functional of its rational vectors, and `c ∈ 𝓞 E` with
`0 < Im Φ_w(c) ≤ M` at every infinite place `w`. The theta values of the vacuum are bounded
uniformly by the constant `vacuumThetaBound n M`, which depends only on `n`, `M` and the number of
infinite places of `E`:
`vacuumThetaBound n M = exp (π / (8 M)) 2 ^ (|Φ| |n|) / vol B(0, (2 M)^(-1/2) / 2)`
(`TauCeti.WeilData.vacuumThetaBound_def`), positive for `M > 0`.

* `TauCeti.WeilData.norm_apply_dataHeisenbergRep_dataVacuum_sq_le`:
  `|θ(ϱ(y) vac)|² ≤ vacuumThetaBound n M` for every adelic vector `y`.
* `TauCeti.WeilData.norm_apply_dataHeisenbergRep_dataWeilRep_dataVacuum_sq_le`: the same bound
  for `θ(ϱ(y) ω(h) vac)`, for every point `h` of the adelic unitary group.
* `TauCeti.WeilData.ScalesTranslations.norm_apply_dataHeisenbergRep_map_le`: if a
  `σ`-semilinear map `L` scales the finite translations and the theta values
  `θ(ϱ(finVec z) (L vac))` are bounded by `B`, then
  `|θ(ϱ(y) L(ϱ_f(x) ω(g) vac))| ≤ |r_σ(g)| B √(vacuumThetaBound n M)` for `g ∈ G_f`, where `r_σ(g)`
  is the Galois ratio of the finite multiplier.

The squared value `|θ(ϱ(y) vac)|²` is the series `Σ_γ ⟨ϱ(y) vac, ϱ(γ) ϱ(y) vac⟩` over the rational
vectors (`ReproducingModel.IsThetaFunctional.hasSum_innerSL`), whose terms have absolute values
`|vac(-γ)|`: the Gaussians `exp(-π Σ_w Im Φ_w(j) |u_w|²)` on the vectors whose finite coordinates
lie in `α Ôⁿ`, and `0` elsewhere. In the coordinates `√(Im Φ_w(j)) u_w` these vectors are
separated by `(2 M)^(-1/2)` (`TauCeti.WeilData.inv_two_mul_le_sum_norm_rationalVectors_sub_sq`), so
the Gaussian packing bound `TauCeti.summable_exp_neg_mul_norm_sq_and_tsum_le_of_separated`
applies. The moved vacuum is the
vacuum of the moved space (`TauCeti.WeilData.isThetaFunctional_comp_dataWeilRep`). For the
conjugate, `L vac = c' ω(k) vac` (`TauCeti.WeilData.ScalesTranslations.exists_map_dataVacuum`),
`|c'|² = ⟨L vac, L vac⟩ ≤ B²` (`TauCeti.WeilData.norm_innerSL_self_le_of_forall_finVec`), and
`L` commutes with `ϱ_f` and `ω(g)` up to the scaling and `r_σ(g)`.

The bound `B` on the values `θ(ϱ(finVec z) (L vac))` is a hypothesis of the conjugate bound.

## Provenance

Adapted from `New.Parameters.norm_omega_vac_le` and
`New.Parameters.IsJetConjugation.norm_map_intVacuum_le` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the bound is stated as
`exp((2 d + 6)(q₁ n + 1)²)` for the fixed fields of the parameters and proved with a packing bound
in the weights `exp ‖v‖ ^ (-D)`; here it is the Gaussian packing constant, for any Weil data, and
the conjugate keeps the factor `|r_σ(g)|`, which has modulus one.
-/

public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Metric Real
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The constant of the uniform bound `|θ(ϱ(y) vac)|² ≤ vacuumThetaBound n M` on the squared theta
values of the vacuum: the Gaussian packing constant `exp (π r² / 4) 2 ^ (d / 2) / vol B(0, r / 2)`
of `exp (-π ‖u‖²)` on `ℂ^{Φ × n}`, at separation `r = (2 M)^(-1/2)`. Here `Φ` is indexed by the
infinite places of `E`, and `d = 2 |Φ| |n|` is the real dimension of `ℂ^{Φ × n}`. -/
def vacuumThetaBound (n : Type*) [Fintype n] (M : ℝ) : ℝ :=
  Real.exp (π / (8 * M)) * 2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n) /
    volume.real (ball (0 : EuclideanSpace ℂ (InfinitePlace E × n)) ((√(2 * M))⁻¹ / 2))

omit [IsCMField E] in
/-- The defining formula of `vacuumThetaBound`. -/
theorem vacuumThetaBound_def (n : Type*) [Fintype n] (M : ℝ) :
    vacuumThetaBound (E := E) n M =
      Real.exp (π / (8 * M)) * 2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n) /
        volume.real (ball (0 : EuclideanSpace ℂ (InfinitePlace E × n)) ((√(2 * M))⁻¹ / 2)) := by
  rw [vacuumThetaBound]

omit [IsCMField E] in
/-- The constant `vacuumThetaBound n M` is positive for `M > 0`. -/
theorem vacuumThetaBound_pos (n : Type*) [Fintype n] {M : ℝ} (hM : 0 < M) :
    0 < vacuumThetaBound (E := E) n M := by
  rw [vacuumThetaBound_def]
  exact div_pos (by positivity) (Metric.measureReal_ball_pos volume _ (by positivity))

variable (U : FramedHermitianSpace E (1 : n → ℤˣ))

/-- The Gaussian `exp (-π Σ_w Im Φ_w(j) Σ_i |u_{i,w}|²)` in the archimedean coordinates `u` of the
rational vectors with finite coordinates in `α Ôⁿ` is summable, with sum at most
`vacuumThetaBound n M`. -/
private theorem summable_indicator_and_tsum_le {c : 𝓞 E} {M : ℝ}
    (hc : ∀ w, 0 < (Φ.embedding w c).im) (hM : ∀ w, (Φ.embedding w c).im ≤ M) :
    Summable ({γ : n → E | ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E}
      |>.indicator fun γ ↦ Real.exp (-(π * ∑ w : InfinitePlace E, w W.j *
        ∑ i, ‖(U.rationalVectors γ).1 i w‖ ^ 2))) ∧
    ∑' γ, ({γ : n → E | ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E}
      |>.indicator fun γ ↦ Real.exp (-(π * ∑ w : InfinitePlace E, w W.j *
        ∑ i, ‖(U.rationalVectors γ).1 i w‖ ^ 2))) γ ≤ vacuumThetaBound (E := E) n M := by
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  have hM0 : 0 < M := (hc w₀).trans_le (hM w₀)
  set S : Set (n → E) := {γ | ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E}
  -- The archimedean coordinates scaled by `√(Im Φ_w(j))`, at mutual distances at least
  -- `r = (2 M)^(-1/2)` on `S`.
  let v : (n → E) → EuclideanSpace ℂ (InfinitePlace E × n) := fun γ ↦ (WithLp.equiv 2 _).symm
    fun p ↦ ((√(p.1 W.j) : ℝ) : ℂ) * Φ.completionEmbedding p.1 ((U.rationalVectors γ).1 p.2 p.1)
  have hv (a b : n → E) : ‖v a - v b‖ ^ 2 = ∑ w : InfinitePlace E, w W.j *
      ∑ i, ‖(U.rationalVectors a).1 i w - (U.rationalVectors b).1 i w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := W.apply_j_pos w
    simp only [v, PiLp.sub_apply, WithLp.equiv_symm_apply, ← mul_sub, ← map_sub, norm_mul,
      CMType.norm_completionEmbedding, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      mul_pow, sq_sqrt this.le]
  have hr : 0 < (√(2 * M))⁻¹ := by positivity
  have hsep : Pairwise fun a b : S ↦ (√(2 * M))⁻¹ ≤ dist (v a) (v b) := by
    intro a b hab
    rw [dist_eq_norm, ← pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero, inv_pow,
      sq_sqrt (by positivity), hv]
    exact W.inv_two_mul_le_sum_norm_rationalVectors_sub_sq U a.property b.property
      (Subtype.coe_injective.ne hab) hc hM
  obtain ⟨hS, hle⟩ := summable_exp_neg_mul_norm_sq_and_tsum_le_of_separated hr hsep pi_pos
  have hexp (a : S) : Real.exp (-π * ‖v a‖ ^ 2) = Real.exp (-(π * ∑ w : InfinitePlace E,
      w W.j * ∑ i, ‖(U.rationalVectors a).1 i w‖ ^ 2)) := by
    have h := hv a 0
    have h0 (i : n) (w : InfinitePlace E) : (0 : n → InfiniteAdeleRing E) i w = 0 := rfl
    simp only [map_zero, Prod.fst_zero, h0, sub_zero] at h
    rw [show v 0 = 0 by ext; simp [v], sub_zero] at h
    rw [h, neg_mul]
  -- The packing constant is `vacuumThetaBound n M`.
  have hd : (Module.finrank ℝ (EuclideanSpace ℂ (InfinitePlace E × n)) / 2 : ℝ) =
      (Fintype.card (InfinitePlace E) * Fintype.card n : ℕ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
      Fintype.card_prod]
    push_cast
    ring
  have hπ : π / (π / 2) = 2 := by field_simp
  have hr2 : π * (√(2 * M))⁻¹ ^ 2 / 4 = π / (8 * M) := by
    rw [inv_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hd, hπ, Real.rpow_natCast, hr2, ← vacuumThetaBound_def] at hle
  simp only [hexp] at hS hle
  exact ⟨(summable_subtype_iff_indicator).1 hS, by rw [← tsum_subtype S]; exact hle⟩

/-- **Theta values of the vacuum.** Let `U` be a definite framed hermitian space, `θ` a theta
functional of its rational vectors, and `c ∈ 𝓞 E` with `0 < Im Φ_w(c) ≤ M` at every infinite place.
Then `|θ(ϱ(y) vac)|² ≤ vacuumThetaBound n M` for every adelic vector `y`. -/
theorem norm_apply_dataHeisenbergRep_dataVacuum_sq_le
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ U.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional U.rationalVectors ν θ) {c : 𝓞 E} {M : ℝ}
    (hc : ∀ w, 0 < (Φ.embedding w c).im) (hM : ∀ w, (Φ.embedding w c).im ≤ M)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ‖θ (W.dataHeisenbergRep 1 y (W.dataVacuum 1))‖ ^ 2 ≤ vacuumThetaBound (E := E) n M := by
  classical
  set S : Set (n → E) := {γ | ∀ i, W.α⁻¹ • (U.rationalVectors γ).2 i ∈ integralAdeles (𝓞 E) E}
  set g : (n → E) → ℝ := S.indicator fun γ ↦ Real.exp (-(π * ∑ w : InfinitePlace E, w W.j *
    ∑ i, ‖(U.rationalVectors γ).1 i w‖ ^ 2))
  obtain ⟨hg, hgle⟩ := W.summable_indicator_and_tsum_le U hc hM
  -- The summation formula bounds `|θ f|²` by the sum of the moduli of the vacuum.
  set f := W.dataHeisenbergRep 1 y (W.dataVacuum 1)
  have hsum := hθ.hasSum_innerSL (W.isSelfDualLattice_rationalVectors U) f f
  have hterm (γ : n → E) : ‖ReproducingModel.innerSL f
      (ReproducingModel.heisenbergRep (U.rationalVectors γ) f)‖ ≤ g (-γ) := by
    rw [← W.dataHeisenbergRep_eq 1]
    rw [innerSL_dataHeisenbergRep_dataVacuum, dataHeisenbergRep_apply, dataHeisenbergRep_apply,
      dataVacuum_apply, norm_mul, norm_mul, HeisenbergDatum.norm_apply,
      HeisenbergDatum.norm_apply, one_mul, one_mul]
    have hy : y - U.rationalVectors γ - y = U.rationalVectors (-γ) := by
      rw [map_neg]
      abel
    rw [hy]
    by_cases hmem : -γ ∈ S
    · simp only [g]
      rw [Set.indicator_of_mem hmem, W.norm_adelicVacuum_of_mem (mem_piIntegralAdeles.2 hmem)]
      refine le_of_eq (congrArg Real.exp (congrArg Neg.neg (congrArg (π * ·) ?_)))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    · simp only [g]
      rw [Set.indicator_of_notMem hmem, W.adelicVacuum_eq_zero_of_notMem
        (fun h ↦ hmem (mem_piIntegralAdeles.1 h)), norm_zero]
  have hg' : HasSum (fun γ ↦ g (-γ)) (∑' γ, g γ) :=
    (Equiv.neg (n → E)).hasSum_iff.2 hg.hasSum
  have key := hsum.norm_le_of_bounded hg' hterm
  rw [norm_mul, Complex.norm_conj, ← sq] at key
  exact key.trans hgle

end TauCeti.WeilData

section Moved

open MulOpposite

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (U : FramedHermitianSpace E (1 : n → ℤˣ))
  {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ U.rationalVectors.range)}
  [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
  {c : 𝓞 E} {M : ℝ}

include h₄ h₇ in
/-- **Theta values of the moved vacuum**: under the hypotheses of
`norm_apply_dataHeisenbergRep_dataVacuum_sq_le`, `|θ(ϱ(y) ω(h) vac)|² ≤ vacuumThetaBound n M` for
every point `h` of the adelic unitary group. -/
theorem norm_apply_dataHeisenbergRep_dataWeilRep_dataVacuum_sq_le
    (hθ : ReproducingModel.IsThetaFunctional U.rationalVectors ν θ)
    (hc : ∀ w, 0 < (Φ.embedding w c).im) (hM : ∀ w, (Φ.embedding w c).im ≤ M)
    (h : adelicUnitaryGroup E (1 : n → ℤˣ)) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ‖θ (W.dataHeisenbergRep 1 y (W.dataWeilRep 1 h₄ h₇ h (W.dataVacuum 1)))‖ ^ 2 ≤
      vacuumThetaBound (E := E) n M := by
  have hy : W.dataHeisenbergRep 1 y (W.dataWeilRep 1 h₄ h₇ h (W.dataVacuum 1)) =
      W.dataWeilRep 1 h₄ h₇ h (W.dataHeisenbergRep 1 (h⁻¹ • y) (W.dataVacuum 1)) := by
    rw [dataWeilRep_dataHeisenbergRep, smul_inv_smul]
  obtain ⟨ν', -, hP, hR, -⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (op h • U)
  have hθ' := W.isThetaFunctional_comp_dataWeilRep h₄ h₇ U hθ h ν'
  rw [hy]
  exact W.norm_apply_dataHeisenbergRep_dataVacuum_sq_le (op h • U) hθ' hc hM (h⁻¹ • y)

/-- **Values of the conjugated moved vacuum**: let `L` be a `σ`-semilinear map scaling the finite
translations by `b`, and suppose the theta values `θ(ϱ(finVec z) (L vac))` are bounded by `B`.
Then for `g ∈ G_f` and finite `x`, every value `θ(ϱ(y) L(ϱ_f(x) ω(g) vac))` has norm at most
`|r_σ(g)| · B · √(vacuumThetaBound n M)`, where `r_σ(g)` is the Galois ratio of the finite
multiplier. -/
theorem ScalesTranslations.norm_apply_dataHeisenbergRep_map_le {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    {L : W.spaceOfData (1 : n → ℤˣ) →ₛₗ[σ] W.spaceOfData 1} (hL : W.ScalesTranslations 1 σ b L)
    (hθ : ReproducingModel.IsThetaFunctional U.rationalVectors ν θ)
    (hc : ∀ w, 0 < (Φ.embedding w c).im) (hM : ∀ w, (Φ.embedding w c).im ≤ M) {B : ℝ}
    (hB : ∀ z, ‖θ (W.dataHeisenbergRep 1 (W.finVec z) (L (W.dataVacuum 1)))‖ ≤ B)
    (x : n → 𝔸ᶠ[E]) (g : finiteAdelicUnitaryGroup E n)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ‖θ (W.dataHeisenbergRep 1 y (L (W.finHeisenbergOp 1 x
      (W.dataWeilRep 1 h₄ h₇ (adelicUnitaryGroup.ofFinite E 1 g) (W.dataVacuum 1)))))‖ ≤
      ‖W.multiplierRatio σ (g : GL n 𝔸ᶠ[E])‖ * B * √(vacuumThetaBound (E := E) n M) := by
  obtain ⟨u, a, k, -, -, -, c', hcL⟩ := hL.exists_map_dataVacuum h₄ h₇ (S := ∅) disjoint_bot_left
  set h := adelicUnitaryGroup.ofFinite E 1 g * adelicUnitaryGroup.ofFinite E 1 k
  -- `‖c'‖ ≤ B`: the squared norm of `L vac = c' • ω(k) vac` is `‖c'‖²`
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc' : ‖c'‖ ≤ B := by
    have h1 := W.norm_innerSL_self_le_of_forall_finVec hθ hB
    have h2 : ReproducingModel.innerSL (L (W.dataVacuum 1)) (L (W.dataVacuum 1)) =
        starRingEnd ℂ c' * c' := by
      have h0 : ReproducingModel.innerSL (W.dataVacuum (1 : n → ℤˣ)) (W.dataVacuum 1) = 1 := by
        rw [innerSL_dataVacuum, dataVacuum_eq (n := n), ReproducingModel.vacuum_apply_zero]
      simp [hcL, h0, mul_comm]
    rw [h2, norm_mul, Complex.norm_conj, ← sq] at h1
    exact (sq_le_sq₀ (norm_nonneg _) hB0).1 h1
  have hval : L (W.finHeisenbergOp 1 x
      (W.dataWeilRep 1 h₄ h₇ (adelicUnitaryGroup.ofFinite E 1 g) (W.dataVacuum 1))) =
      (W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) * c') •
        W.finHeisenbergOp 1 (b • x) (W.dataWeilRep 1 h₄ h₇ h (W.dataVacuum 1)) := by
    rw [hL.map_finHeisenbergOp (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ g
      (W.dataVacuum_mem_finitePart 1)), hL.map_dataWeilRep_ofFinite h₄ h₇ g
      (W.dataVacuum_mem_finitePart 1), hcL, map_smul, map_smul, map_smul, smul_smul]
    simp only [h, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [hval, map_smul, map_smul, norm_smul, finHeisenbergOp_apply, map_smul, map_smul, norm_smul,
    Circle.norm_coe, one_mul, HeisenbergDatum.Representation.apply_apply, map_smul, norm_smul,
    HeisenbergDatum.norm_apply, one_mul, norm_mul]
  have hv := W.norm_apply_dataHeisenbergRep_dataWeilRep_dataVacuum_sq_le h₄ h₇ U hθ hc hM h
    (y + W.finVec (b • x))
  have hv' : ‖θ (W.dataHeisenbergRep 1 (y + W.finVec (b • x))
      (W.dataWeilRep 1 h₄ h₇ h (W.dataVacuum 1)))‖ ≤ √(vacuumThetaBound (E := E) n M) :=
    Real.le_sqrt_of_sq_le hv
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)) hv' (norm_nonneg _)
    (by positivity)

end TauCeti.WeilData

end Moved
