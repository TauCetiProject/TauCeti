/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Complete
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Annulus
import TauCeti.Analysis.Fourier.LittlewoodPaley
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bounded Fourier multipliers on homogeneous Besov spaces over `L²`

A bounded measurable symbol `m ∈ L^∞(E, ℂ)` defines a bounded operator `T_m` on `L²(E, G)`, for a
complex Hilbert space `G`, by multiplication on the Fourier side
(`MeasureTheory.Lp.fourierMultiplierCLM`). If `m` is not smooth, `T_m` has no meaning on a general
tempered distribution. It does have one on the homogeneous Besov spaces `\dot B^s_{2,q}`, among them
the homogeneous Sobolev spaces `\dot H^s = \dot B^s_{2,2}`: the Littlewood–Paley blocks `Pⱼ u` of
`u ∈ \dot B^s_{2,q}` are `L²` functions, and `T_m` can be applied to each of them.

The blocks determine `u` only modulo distributions with spectrum at the origin, so the operator is
defined on classes modulo these, that is, on the separation quotient of the seminormed space
`TauCeti.HomogeneousBesovSpace G φ s 2 q`. The class of `u` is sent to the class with blocks
`T_m Pⱼ u`, for every `s : ℝ` and `1 ≤ q ≤ ∞`, with operator norm at most `‖m‖_∞`. The operators
compose like their symbols, agree with `T_m` on `L²` functions, and for `q < ∞` converge strongly
when the operators `T_m` converge strongly on `L²` with bounded symbols.

## The argument

The functions `gⱼ = T_m Pⱼ u` have spectrum in dyadic annuli, being finite sums of neighbouring
blocks, and `2^{js} ‖gⱼ‖₂ ≤ ‖m‖_∞ 2^{js} ‖Pⱼ u‖₂`. So `∑ⱼ gⱼ` converges, after subtracting
distributions with spectrum at the origin from its terms, to some `v ∈ \dot B^s_{2,q}`
(`TauCeti.HomogeneousBesovSpace.exists_hasSum_sub_toDistr_and_norm_le_of_annulus`). The blocks do
not see these corrections, and `T_m` commutes with the blocks, so
`Pₖ v = ∑ⱼ Pₖ T_m Pⱼ u = T_m ∑ⱼ Pⱼ Pₖ u = T_m Pₖ u`.

## Main declarations

All in the `TauCeti.HomogeneousBesovSpace` namespace.

* `fourierMultiplierCLM G φ s q m`: the multiplier with symbol `m` on the classes of
  `\dot B^s_{2,q}`.
* `fourierMultiplierCLM_mk_eq_mk_iff`, `exists_fourierMultiplierCLM_mk_eq_mk`: its description by
  blocks.
* `norm_fourierMultiplierCLM_le`: its norm is at most `‖m‖`.
* `exists_toDistr_eq_and_fourierMultiplierCLM_mk_eq_mk`,
  `realizationQuotientL_fourierMultiplierCLM_mk_of_toDistr_eq`: its agreement with `T_m` on `L²`
  functions, for classes and for realisations.
* `realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto`: a limit in `L^r` of partial sums
  `∑_{a < j ≤ c} T_m Pⱼ u` realises the image of the class of `u`.
* `fourierMultiplierCLM_zero`, `fourierMultiplierCLM_add`, `fourierMultiplierCLM_sub`,
  `fourierMultiplierCLM_smul`: linearity in the symbol.
* `fourierMultiplierCLM_compL_fourierMultiplierCLM`,
  `fourierMultiplierCLM_fourierMultiplierCLM_comm`, `fourierMultiplierCLM_of_ae_eq_const`: the
  composition law, commutation, and constant symbols.
* `tendsto_fourierMultiplierCLM_apply`: strong convergence, for `q < ∞`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3
  (homogeneous Besov spaces, and the action of Fourier multipliers on them).
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution FourierTransform Distribution
open scoped ENNReal SchwartzMap

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {q : ℝ≥0∞}

/-- The blocks of an element of `\dot B^s_{2,q}` satisfy `Pₖ Pⱼ u = Pⱼ Pₖ u`, with the outer blocks
acting as `L²` Fourier multipliers. -/
private theorem fourierMultiplierCLM_block_comm {j k : ℤ} {ψj ψk : Lp ℂ ∞ (volume : Measure E)}
    (hk : ψk =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ))
    (hj : ψj =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (u : HomogeneousBesovSpace G φ s 2 q) :
    Lp.fourierMultiplierCLM G ψk (u.block j) = Lp.fourierMultiplierCLM G ψj (u.block k) :=
  Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hk,
      ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hj, coe_block, coe_block,
      homogeneousLittlewoodPaleyBlock_comm]

/-- **The blocks of a block.** For symbols `ψⱼ ∈ L^∞` almost everywhere equal to the
Littlewood–Paley cutoffs, `∑ⱼ Pⱼ Pₖ u = Pₖ u` in `L²`, a sum with finitely many nonzero terms. -/
private theorem hasSum_fourierMultiplierCLM_block {ψ : ℤ → Lp ℂ ∞ (volume : Measure E)}
    (hψ : ∀ j, ψ j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (u : HomogeneousBesovSpace G φ s 2 q) (k : ℤ) :
    HasSum (fun j ↦ Lp.fourierMultiplierCLM G (ψ j) (u.block k)) (u.block k) := by
  obtain ⟨L, hL⟩ := exists_fourierMultiplierCLM_eq_zero_of_eq_homogeneousLittlewoodPaleyBlock
    (G := G) φ
  have hsum := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ)
    (s := Finset.Ioo (k - L) (k + L))
    fun j hj ↦ hL k j hj (hψ j) (u.block k) u.toDistr (coe_block u k)
  convert hsum using 1
  refine Lp.toTemperedDistribution_injective (HasSum.unique ?_
    (hsum.mapL (Lp.toTemperedDistributionCLM G volume 2)))
  have h := hasSum_homogeneousLittlewoodPaleyBlock_of_tendsto φ (l := (pure () : Filter Unit))
    (u := fun _ ↦ u.toDistr) (g := fun j ↦ (u.block j : 𝓢'(E, G)))
    (fun j ↦ by rw [coe_block]; exact tendsto_const_nhds) k
  refine h.congr_fun fun j ↦ ?_
  rw [Lp.toTemperedDistributionCLM_apply,
    ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hψ j), coe_block, coe_block,
    homogeneousLittlewoodPaleyBlock_comm]

/-- **The spectrum of a multiplied block.** There is `L`, depending only on `G` and `φ`, such that
for every `m ∈ L^∞` and `u ∈ \dot B^s_{2,q}` the `L²` function `T_m Pⱼ u` has spectrum in the dyadic
annulus of radii `2^j 2^{-L-1} φ.rIn` and `2^j 2^L φ.rOut`. -/
private theorem exists_isVanishingOn_fourier_fourierMultiplierCLM_block (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {s : ℝ} {q : ℝ≥0∞} (m : Lp ℂ ∞ (volume : Measure E))
      (u : HomogeneousBesovSpace G φ s 2 q) (j : ℤ),
      IsVanishingOn (𝓕 (Lp.fourierMultiplierCLM G m (u.block j) : 𝓢'(E, G)) : 𝓢'(E, G))
        (Metric.ball 0 (2 ^ j * (2 ^ (-(L : ℤ) - 1) * φ.rIn)) ∪
          (Metric.closedBall 0 (2 ^ j * (2 ^ (L : ℤ) * φ.rOut)))ᶜ) := by
  obtain ⟨L, hL⟩ := exists_eq_sum_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock
    (G := G) φ
  refine ⟨L, fun m u j χ hχ ↦ ?_⟩
  set ψ : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hψ (j : ℤ) : ψ j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  set g := Lp.fourierMultiplierCLM G m (u.block j)
  -- `T_m Pⱼ u` is the sum of its neighbouring blocks.
  have h : g = ∑ k ∈ Finset.Ico (j - L) (j + L), Lp.fourierMultiplierCLM G (ψ k) g := by
    have := congrArg (Lp.fourierMultiplierCLM G m) (hL j hψ (u.block j) u.toDistr (coe_block u j))
    rw [map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ ↦
      Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm ..)
  have hg : (g : 𝓢'(E, G)) = ∑ k ∈ Finset.Ico (j - L) (j + L),
      homogeneousLittlewoodPaleyBlock G φ k (g : 𝓢'(E, G)) := by
    simp_rw [homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hψ _),
      ← Lp.toTemperedDistribution_sum, ← h]
  rw [hg, ← fourierCLM_apply (R := ℂ), map_sum, sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  refine (isVanishingOn_fourier_homogeneousLittlewoodPaleyBlock φ k _).mono
    (Set.union_subset_union (Metric.ball_subset_ball ?_) (Set.compl_subset_compl.2
      (Metric.closedBall_subset_closedBall ?_))) χ hχ
  · rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
    gcongr
    · exact φ.rIn_pos.le
    · exact one_le_two
    · omega
  · rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
    gcongr
    · exact φ.rOut_pos.le
    · exact one_le_two
    · omega

variable [Fact (1 ≤ q)]

/-- **Multiplied blocks are blocks.** For `m ∈ L^∞` and `u ∈ \dot B^s_{2,q}` there is an element of
`\dot B^s_{2,q}` whose blocks are `T_m Pⱼ u`, where `T_m` is the `L²` Fourier multiplier with
symbol `m`. -/
private theorem exists_forall_block_eq_fourierMultiplierCLM (m : Lp ℂ ∞ (volume : Measure E))
    (u : HomogeneousBesovSpace G φ s 2 q) :
    ∃ v : HomogeneousBesovSpace G φ s 2 q, ∀ j,
      v.block j = Lp.fourierMultiplierCLM G m (u.block j) := by
  set ψ : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hψ (j : ℤ) : ψ j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  obtain ⟨L, hL⟩ := exists_isVanishingOn_fourier_fourierMultiplierCLM_block (G := G) φ
  obtain ⟨C, hC⟩ := exists_hasSum_sub_toDistr_and_norm_le_of_annulus (F := G) φ s
    (a := 2 ^ (-(L : ℤ) - 1) * φ.rIn) (mul_pos (by positivity) φ.rIn_pos)
    (2 ^ (L : ℤ) * φ.rOut)
  obtain ⟨v, Q, hQ, hv, -⟩ := hC (fun j ↦ Lp.fourierMultiplierCLM G m (u.block j))
    (‖m‖ • lp.toNorm u.weightedBlocks)
    (fun j ↦ (hL m u j).mono Set.subset_union_right)
    (fun j ↦ (hL m u j).mono Set.subset_union_left)
    fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, lp.coe_toNorm, norm_weightedBlocks_apply, smul_eq_mul,
        mul_left_comm]
      gcongr
      exact Lp.norm_fourierMultiplierCLM_apply_le _ _
  refine ⟨v, fun k ↦ Lp.toTemperedDistribution_injective ?_⟩
  -- The blocks do not see the corrections `Qⱼ`, so `Pₖ v = ∑ⱼ Pₖ T_m Pⱼ u = T_m Pₖ u`.
  refine (coe_block v k).trans
    ((hv.mapL (homogeneousLittlewoodPaleyBlock G φ k)).unique ?_)
  refine (((hasSum_fourierMultiplierCLM_block hψ u k).mapL (Lp.fourierMultiplierCLM G m)).mapL
    (Lp.toTemperedDistributionCLM G volume 2)).congr_fun fun j ↦ ?_
  rw [map_sub, homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ (hQ j),
    sub_zero, homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hψ k),
    Lp.toTemperedDistributionCLM_apply, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm,
    fourierMultiplierCLM_block_comm (hψ k) (hψ j)]

/-- An element of `\dot B^s_{2,q}` with blocks `T_m Pⱼ u`, unique up to distributions with spectrum
at the origin, used to build `TauCeti.HomogeneousBesovSpace.fourierMultiplierCLM`. -/
private def multiplierRep (m : Lp ℂ ∞ (volume : Measure E))
    (u : HomogeneousBesovSpace G φ s 2 q) : HomogeneousBesovSpace G φ s 2 q :=
  (exists_forall_block_eq_fourierMultiplierCLM m u).choose

private theorem block_multiplierRep (m : Lp ℂ ∞ (volume : Measure E))
    (u : HomogeneousBesovSpace G φ s 2 q) (j : ℤ) :
    (multiplierRep m u).block j = Lp.fourierMultiplierCLM G m (u.block j) :=
  (exists_forall_block_eq_fourierMultiplierCLM m u).choose_spec j

variable (G φ s q) in
/-- **Bounded Fourier multipliers on `\dot B^s_{2,q}`.** For `m ∈ L^∞` this is the operator on the
classes of `\dot B^s_{2,q}` modulo distributions with spectrum at the origin which applies the `L²`
Fourier multiplier `T_m` with symbol `m` to every Littlewood–Paley block: the class of `u` is sent
to the class whose blocks are `T_m Pⱼ u`
(`TauCeti.HomogeneousBesovSpace.fourierMultiplierCLM_mk_eq_mk_iff`). The symbol need not be smooth,
so `T_m` need not act on all tempered distributions. -/
def fourierMultiplierCLM (m : Lp ℂ ∞ (volume : Measure E)) :
    SeparationQuotient (HomogeneousBesovSpace G φ s 2 q) →L[ℂ]
      SeparationQuotient (HomogeneousBesovSpace G φ s 2 q) :=
  SeparationQuotient.liftCLM
    (LinearMap.mkContinuous
      { toFun u := .mk (multiplierRep m u)
        map_add' u v := SeparationQuotient.mk_eq_mk.2 <| (inseparable_iff_forall_block_eq _ _).2
          fun j ↦ by simp only [block_add, block_multiplierRep, map_add]
        map_smul' c u := SeparationQuotient.mk_eq_mk.2 <| (inseparable_iff_forall_block_eq _ _).2
          fun j ↦ by simp only [block_smul, block_multiplierRep, map_smul, RingHom.id_apply] }
      ‖m‖ fun u ↦ (SeparationQuotient.norm_mk _).trans_le <|
        norm_le_of_forall_norm_block_le (norm_nonneg m) fun j ↦ by
          rw [block_multiplierRep]
          exact Lp.norm_fourierMultiplierCLM_apply_le _ _)
    fun u v huv ↦ SeparationQuotient.mk_eq_mk.2 <| (inseparable_iff_forall_block_eq _ _).2
      fun j ↦ by rw [block_multiplierRep, block_multiplierRep,
        (inseparable_iff_forall_block_eq u v).1 huv]

variable {m m₁ m₂ : Lp ℂ ∞ (volume : Measure E)}

/-- The multiplier with symbol `m` sends the class of `u` to the class of `v` exactly when it sends
the blocks of `u` to those of `v`. -/
theorem fourierMultiplierCLM_mk_eq_mk_iff {u v : HomogeneousBesovSpace G φ s 2 q} :
    fourierMultiplierCLM G φ s q m (.mk u) = .mk v ↔
      ∀ j, v.block j = Lp.fourierMultiplierCLM G m (u.block j) := by
  have h : fourierMultiplierCLM G φ s q m (.mk u) = .mk (multiplierRep m u) :=
    (SeparationQuotient.liftCLM_mk _ _ u).trans (LinearMap.mkContinuous_apply _ _ _ u)
  rw [h, SeparationQuotient.mk_eq_mk, inseparable_iff_forall_block_eq]
  simp_rw [block_multiplierRep, eq_comm]

variable (m) in
/-- Every class has an image under the multiplier with symbol `m`, represented by an element whose
blocks are those of the class with the `L²` Fourier multiplier applied. -/
theorem exists_fourierMultiplierCLM_mk_eq_mk (u : HomogeneousBesovSpace G φ s 2 q) :
    ∃ v : HomogeneousBesovSpace G φ s 2 q, fourierMultiplierCLM G φ s q m (.mk u) = .mk v ∧
      ∀ j, v.block j = Lp.fourierMultiplierCLM G m (u.block j) := by
  obtain ⟨v, hv⟩ := SeparationQuotient.surjective_mk (fourierMultiplierCLM G φ s q m (.mk u))
  exact ⟨v, hv.symm, fourierMultiplierCLM_mk_eq_mk_iff.1 hv.symm⟩

/-- **On `L²` functions the multiplier is the `L²` Fourier multiplier.** If `u ∈ \dot B^s_{2,q}` is
the `L²` function `f` and `v ∈ \dot B^s_{2,q}` is `T_m f`, then the class of `u` is sent to that of
`v`. -/
theorem fourierMultiplierCLM_mk_eq_mk_of_toDistr_eq {u v : HomogeneousBesovSpace G φ s 2 q}
    {f : Lp G 2 (volume : Measure E)} (hu : u.toDistr = f)
    (hv : v.toDistr = Lp.fourierMultiplierCLM G m f) :
    fourierMultiplierCLM G φ s q m (.mk u) = .mk v := by
  refine fourierMultiplierCLM_mk_eq_mk_iff.2 fun j ↦ ?_
  have hψ := (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp (μ := volume)
  rw [block_eq_fourierMultiplierCLM hv hψ, block_eq_fourierMultiplierCLM hu hψ,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]

variable (m) in
/-- **`L²` functions in `\dot B^s_{2,q}` stay there under bounded multipliers.** If
`u ∈ \dot B^s_{2,q}` is the `L²` function `f`, then `T_m f` lies in `\dot B^s_{2,q}`, and its class
is the image of the class of `u`. -/
theorem exists_toDistr_eq_and_fourierMultiplierCLM_mk_eq_mk {u : HomogeneousBesovSpace G φ s 2 q}
    {f : Lp G 2 (volume : Measure E)} (hu : u.toDistr = f) :
    ∃ v : HomogeneousBesovSpace G φ s 2 q, v.toDistr = Lp.fourierMultiplierCLM G m f ∧
      fourierMultiplierCLM G φ s q m (.mk u) = .mk v := by
  obtain ⟨w, -, hw⟩ := exists_fourierMultiplierCLM_mk_eq_mk m u
  have hmem : MemHomogeneousBesov φ s 2 q
      (Lp.fourierMultiplierCLM G m f : 𝓢'(E, G)) := by
    refine (memHomogeneousBesov_iff_memℓp (f := w.block) fun j ↦ ?_).2
      ((memHomogeneousBesov_iff_memℓp fun j ↦ (coe_block w j).symm).1
        w.memHomogeneousBesov_toDistr)
    have hψ := (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp (μ := volume)
    rw [homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hψ, hw,
      block_eq_fourierMultiplierCLM hu hψ, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]
  exact ⟨hmem.toHomogeneousBesovSpace, hmem.toDistr_toHomogeneousBesovSpace,
    fourierMultiplierCLM_mk_eq_mk_of_toDistr_eq hu hmem.toDistr_toHomogeneousBesovSpace⟩

/-- **The realisation on `L²` functions.** Below the critical regularity, if `u ∈ \dot B^s_{2,q}` is
the `L²` function `f`, then the image of its class under the multiplier with symbol `m` is realised
by the `L²` function `T_m f`. -/
theorem realizationQuotientL_fourierMultiplierCLM_mk_of_toDistr_eq [Nontrivial E]
    (hs : RealizationCondition E s 2 q) {u : HomogeneousBesovSpace G φ s 2 q}
    {f : Lp G 2 (volume : Measure E)} (hu : u.toDistr = f) :
    realizationQuotientL hs (fourierMultiplierCLM G φ s q m (.mk u)) =
      Lp.fourierMultiplierCLM G m f := by
  obtain ⟨v, hv, hmk⟩ := exists_toDistr_eq_and_fourierMultiplierCLM_mk_eq_mk m hu
  have hmem : v.toDistr ∈ vanishingAtLowFrequencies G φ := by
    rw [hv, ← mem_vanishingAtLowFrequenciesLp, vanishingAtLowFrequenciesLp_eq_top φ
      ENNReal.ofNat_ne_top]
    exact Submodule.mem_top
  rw [hmk, realizationQuotientL_mk, realization_eq_toDistr hs v hmem, hv]

/-- **A limit of the dyadic series in `L^r` is the realisation.** If the partial sums
`∑_{a i < j ≤ c i} T_m Pⱼ u`, with `a i → -∞` and `c i → ∞`, converge in `L^r` to `U`, then `U`
realises the image of the class of `u` under the multiplier with symbol `m`. -/
theorem realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hs : RealizationCondition E s 2 q) {u : HomogeneousBesovSpace G φ s 2 q}
    {U : Lp G r (volume : Measure E)} {ι : Type*} {l : Filter ι} [l.NeBot] {a c : ι → ℤ}
    (ha : Tendsto a l atBot) (hc : Tendsto c l atTop)
    (hU : Tendsto (fun i ↦ eLpNorm (⇑U -
      ⇑(∑ j ∈ Finset.Ioc (a i) (c i), Lp.fourierMultiplierCLM G m (u.block j))) r volume) l (𝓝 0)) :
    realizationQuotientL hs (fourierMultiplierCLM G φ s q m (.mk u)) = U := by
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m u
  rw [hv, realizationQuotientL_mk]
  refine tendsto_nhds_unique ((tendsto_sum_realization hs v).comp (ha.prodMk hc))
    ((Lp.tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub hU).congr fun i ↦ ?_)
  simp only [Function.comp_apply, Lp.toTemperedDistribution_sum, ← hvb, coe_block]

variable (m) in
/-- The multiplier with symbol `m` is bounded by `‖m‖`. -/
theorem norm_fourierMultiplierCLM_apply_le
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    ‖fourierMultiplierCLM G φ s q m x‖ ≤ ‖m‖ * ‖x‖ := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m u
  rw [hv, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
  exact norm_le_of_forall_norm_block_le (norm_nonneg m) fun j ↦ by
    rw [hvb]
    exact Lp.norm_fourierMultiplierCLM_apply_le _ _

variable (m) in
/-- The operator norm of the multiplier with symbol `m` is at most `‖m‖`. -/
theorem norm_fourierMultiplierCLM_le : ‖fourierMultiplierCLM G φ s q m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) (norm_fourierMultiplierCLM_apply_le m)

/-- The multiplier with symbol `0` is `0`. -/
@[simp]
theorem fourierMultiplierCLM_zero :
    fourierMultiplierCLM G φ s q (0 : Lp ℂ ∞ (volume : Measure E)) = 0 := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  rw [zero_apply, ← SeparationQuotient.mk_zero, fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [Lp.fourierMultiplierCLM_zero, block_zero, zero_apply]

/-- The multiplier with symbol `m₁ + m₂` is the sum of the multipliers. -/
theorem fourierMultiplierCLM_add :
    fourierMultiplierCLM G φ s q (m₁ + m₂) =
      fourierMultiplierCLM G φ s q m₁ + fourierMultiplierCLM G φ s q m₂ := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₁ u
  obtain ⟨w, hw, hwb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₂ u
  rw [add_apply, hv, hw, ← SeparationQuotient.mk_add, fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [block_add, hvb, hwb, Lp.fourierMultiplierCLM_add, add_apply]

/-- The multiplier with symbol `c • m` is `c` times the multiplier with symbol `m`. -/
theorem fourierMultiplierCLM_smul (c : ℂ) :
    fourierMultiplierCLM G φ s q (c • m) = c • fourierMultiplierCLM G φ s q m := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m u
  rw [smul_apply, hv, ← SeparationQuotient.mk_smul, fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [block_smul, hvb, Lp.fourierMultiplierCLM_smul, smul_apply]

/-- The multiplier with symbol `m₁ - m₂` is the difference of the multipliers. -/
theorem fourierMultiplierCLM_sub :
    fourierMultiplierCLM G φ s q (m₁ - m₂) =
      fourierMultiplierCLM G φ s q m₁ - fourierMultiplierCLM G φ s q m₂ := by
  rw [eq_sub_iff_add_eq, ← fourierMultiplierCLM_add, sub_add_cancel]

/-- The composition of two multipliers is the multiplier with the product symbol. -/
theorem fourierMultiplierCLM_compL_fourierMultiplierCLM :
    fourierMultiplierCLM G φ s q m₁ ∘L fourierMultiplierCLM G φ s q m₂ =
      fourierMultiplierCLM G φ s q (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₂ u
  obtain ⟨w, hw, hwb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₁ v
  rw [ContinuousLinearMap.comp_apply, hv, hw, eq_comm, fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [hwb, hvb, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]

/-- Applying two multipliers in turn applies the multiplier with the product symbol. -/
theorem fourierMultiplierCLM_fourierMultiplierCLM_apply
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    fourierMultiplierCLM G φ s q m₁ (fourierMultiplierCLM G φ s q m₂ x) =
      fourierMultiplierCLM G φ s q (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) x := by
  rw [← fourierMultiplierCLM_compL_fourierMultiplierCLM, ContinuousLinearMap.comp_apply]

/-- Two multipliers commute. -/
theorem fourierMultiplierCLM_fourierMultiplierCLM_comm
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    fourierMultiplierCLM G φ s q m₁ (fourierMultiplierCLM G φ s q m₂ x) =
      fourierMultiplierCLM G φ s q m₂ (fourierMultiplierCLM G φ s q m₁ x) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₁ u
  obtain ⟨w, hw, hwb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₂ u
  obtain ⟨z, hz, hzb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₂ v
  rw [hv, hw, hz, fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [hzb, hvb, hwb, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]

/-- A multiplier whose symbol is almost everywhere the constant `c` is multiplication by `c`. -/
theorem fourierMultiplierCLM_of_ae_eq_const {c : ℂ} (hm : m =ᵐ[volume] fun _ ↦ c) :
    fourierMultiplierCLM G φ s q m = c • ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext <| SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, ← SeparationQuotient.mk_smul,
    fourierMultiplierCLM_mk_eq_mk_iff]
  intro j
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const hm, block_smul, smul_apply,
    ContinuousLinearMap.id_apply]

/-- **Strong convergence of multipliers.** Let `q < ∞`. If the symbols `m i` are eventually bounded
in `L^∞` along `l` and the `L²` Fourier multipliers `T_{m i}` converge strongly to `T_{m₀}` on `L²`,
then the multipliers converge strongly on `\dot B^s_{2,q}`. -/
theorem tendsto_fourierMultiplierCLM_apply (hq : q ≠ ∞) {ι : Type*} {l : Filter ι}
    {m : ι → Lp ℂ ∞ (volume : Measure E)} {m₀ : Lp ℂ ∞ (volume : Measure E)} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖m i‖ ≤ C)
    (hm : ∀ f : Lp G 2 (volume : Measure E), Tendsto (fun i ↦ Lp.fourierMultiplierCLM G (m i) f) l
      (𝓝 (Lp.fourierMultiplierCLM G m₀ f)))
    (x : SeparationQuotient (HomogeneousBesovSpace G φ s 2 q)) :
    Tendsto (fun i ↦ fourierMultiplierCLM G φ s q (m i) x) l
      (𝓝 (fourierMultiplierCLM G φ s q m₀ x)) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  choose v hv hvb using fun i ↦ exists_fourierMultiplierCLM_mk_eq_mk (m i) u
  obtain ⟨w, hw, hwb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m₀ u
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  simp_rw [hv, hw]
  refine (SeparationQuotient.continuous_mk.tendsto w).comp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- Dominated convergence for the sum over the blocks.
  have hsum : Summable fun j : ℤ ↦ ((‖C‖ + ‖m₀‖) * ‖u.weightedBlocks j‖) ^ q.toReal := by
    simp_rw [Real.mul_rpow (add_nonneg (norm_nonneg C) (norm_nonneg m₀)) (norm_nonneg _)]
    exact ((lp.memℓp u.weightedBlocks).summable hq₀).mul_left _
  have hlim : Tendsto (fun i ↦ ∑' j : ℤ, (2 ^ (s * j) * ‖(v i - w).block j‖) ^ q.toReal) l
      (𝓝 (∑' _ : ℤ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun j ↦ ?_) (hC.mono fun i hi j ↦ ?_)
    · have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hm (u.block j))).const_mul (2 ^ (s * j))
      simpa only [block_sub, hvb, hwb, mul_zero, Real.zero_rpow hq₀.ne'] using
        h.rpow_const (p := q.toReal) (.inr hq₀.le)
    · rw [Real.norm_of_nonneg (by positivity), norm_weightedBlocks_apply, mul_left_comm, block_sub,
        hvb, hwb]
      gcongr
      calc _ ≤ ‖m i‖ * ‖u.block j‖ + ‖m₀‖ * ‖u.block j‖ := (norm_sub_le _ _).trans <|
            add_le_add (Lp.norm_fourierMultiplierCLM_apply_le _ _)
              (Lp.norm_fourierMultiplierCLM_apply_le _ _)
        _ ≤ (‖C‖ + ‖m₀‖) * ‖u.block j‖ := by
            rw [add_mul]
            gcongr
            exact hi.trans (Real.le_norm_self C)
  simp_rw [norm_eq_tsum_rpow hq]
  simpa only [block_sub, one_div, tsum_zero, Real.zero_rpow (inv_ne_zero hq₀.ne')] using
    hlim.rpow_const (p := 1 / q.toReal) (.inr (by positivity))

end TauCeti.HomogeneousBesovSpace
