/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Diagonal
public import TauCeti.Probability.RandomSums.Norm
public import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.Probability.RandomSums.Coordinates
import TauCeti.Probability.RandomSums.Expansion
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Realization

/-!
# Diagonal maps between coefficient spaces of independent coordinates

A continuous linear map `T` between completed coefficient spaces is diagonal if it sends each
elementary tensor `a i ⊗ x` to `b i ⊗ S i x`. For independent centered coordinates, with every
`b i` nonzero and every `S i` injective, such a map is injective and
`∑ i, a i ⊗ x i` converges unconditionally to `f` exactly when `∑ i, b i ⊗ S i (x i)`
converges unconditionally to `T f`.

If the coordinates `a i` are independent with common law `g`, and the `b i` are independent
with common law `h`, a map with `a i ⊗ x ↦ b i ⊗ x` of norm at most `K` exists as soon as `K`
bounds the finite random norms for `h` by those for `g`. For an infinite index set this
condition is also necessary. Thus the sharp constant in a comparison of finite random sums is
the least norm bound for the corresponding map of completed spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

open MeasureTheory ContinuousLinearMap TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' ι 𝕜 E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Ω} {ν : Measure Ω'}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

section Injective

variable [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]
  {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}

/-- A diagonal map with injective coefficient maps preserves and reflects unconditional
expansions in independent centered coordinates. The target coordinates must be nonzero, and
the index set is arbitrary. -/
theorem hasSum_chaosTerm_map_iff
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, ∫ ω, a i ω ∂μ = 0) (hb : ∀ i, ∫ ω, b i ω ∂ν = 0) (hb₀ : ∀ i, b i ≠ 0)
    {S : ι → E →ₗ[𝕜] F} (hS : ∀ i, Function.Injective (S i))
    {T : firstChaos a E →L[𝕜] firstChaos b F}
    (hT : ∀ i x, T (chaosTerm a i x) = chaosTerm b i (S i x))
    {f : firstChaos a E} {x : ι → E} :
    HasSum (fun i ↦ chaosTerm b i (S i (x i))) (T f) ↔
      HasSum (fun i ↦ chaosTerm a i (x i)) f := by
  have hmap {y : ι → E} (hy : HasSum (fun i ↦ chaosTerm a i (y i)) f) :
      HasSum (fun i ↦ chaosTerm b i (S i (y i))) (T f) := by
    simpa only [hT] using hy.mapL T
  refine ⟨fun hx ↦ ?_, hmap⟩
  obtain ⟨y, hy⟩ := (hi.mem_closure_range_compLp_toSpanSingleton_iff ha).1
    (Metric.mem_closure_range_iff.2 ((mem_firstChaos_iff a f.val).1 f.property))
  have hind : Topology.IsInducing (firstChaos a E).subtype := .subtypeVal
  have hy' : HasSum (fun i ↦ chaosTerm a i (y i)) f :=
    (hind.hasSum_iff _ _).1 (by simpa [Function.comp_def] using hy)
  have hxy := hj.eq_of_hasSum_compLp_toSpanSingleton hb hb₀
    (by simpa using hx.mapL (firstChaos b F).subtypeL)
    (by simpa using (hmap hy').mapL (firstChaos b F).subtypeL)
  rwa [funext fun i ↦ hS i (congrFun hxy i)]

/-- A diagonal map with injective coefficient maps is injective when the coordinates are
independent and centered and the target coordinates are nonzero. -/
theorem injective_of_map_chaosTerm
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, ∫ ω, a i ω ∂μ = 0) (hb : ∀ i, ∫ ω, b i ω ∂ν = 0) (hb₀ : ∀ i, b i ≠ 0)
    {S : ι → E →ₗ[𝕜] F} (hS : ∀ i, Function.Injective (S i))
    {T : firstChaos a E →L[𝕜] firstChaos b F}
    (hT : ∀ i x, T (chaosTerm a i x) = chaosTerm b i (S i x)) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun f hf ↦ ?_
  have h := (hi.hasSum_chaosTerm_map_iff hj ha hb hb₀ hS hT (f := f) (x := 0)).1
    (by simp [hf])
  exact h.unique (by simp)

end Injective

section Law

variable [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedSpace 𝕜 E]
  {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν} {g h : Measure 𝕜}

variable [CompleteSpace E] {K : ℝ≥0}

/-- A comparison of the finite random norms for two coefficient laws gives a map between the
completed coefficient spaces of independent coordinates with these laws. It keeps every vector
coefficient and has the same norm bound. The two families may live on different probability
spaces and have different integrability exponents. -/
theorem exists_firstChaos_map_of_lawNorm_le
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) g μ) (hb : ∀ i, HasLaw (b i) h ν)
    (hK : ∀ (n : ℕ) (x : Fin n → E), h.lawNorm q x ≤ K * g.lawNorm p x) :
    ∃ T : firstChaos a E →L[𝕜] firstChaos b E,
      ‖T‖₊ ≤ K ∧ ∀ i x, T (chaosTerm a i x) = chaosTerm b i x := by
  refine ((firstChaos_diagonal_iff a b (fun _ ↦ LinearMap.id) K.coe_nonneg).1
    fun s x ↦ ?_).exists
  have hle := hK s.card ((fun i : s ↦ x i) ∘ s.equivFin.symm)
  rw [Measure.lawNorm_comp_equiv, Measure.lawNorm_comp_equiv,
    ← hi.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm ha x s,
    ← hj.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm hb x s] at hle
  simpa only [LinearMap.id_apply, ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal]
    using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) hle

/-- For infinitely many independent coordinates, the norm bounds for the map keeping every
vector coefficient are exactly the constants comparing the finite random norms of the two
coefficient laws. -/
theorem exists_firstChaos_map_iff_lawNorm_le [Infinite ι]
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) g μ) (hb : ∀ i, HasLaw (b i) h ν) :
    (∃ T : firstChaos a E →L[𝕜] firstChaos b E,
      ‖T‖₊ ≤ K ∧ ∀ i x, T (chaosTerm a i x) = chaosTerm b i x) ↔
      ∀ (n : ℕ) (x : Fin n → E), h.lawNorm q x ≤ K * g.lawNorm p x := by
  refine ⟨fun ⟨T, hTK, hT⟩ n x ↦ ?_, hi.exists_firstChaos_map_of_lawNorm_le hj ha hb⟩
  let e (j : Fin n) : ι := Infinite.natEmbedding ι j
  have he : Function.Injective e := (Infinite.natEmbedding ι).injective.comp Fin.val_injective
  have hle := T.le_of_opENorm_le (ENNReal.coe_le_coe.2 hTK) (∑ j, chaosTerm a (e j) (x j))
  simp only [map_sum, hT, ← Submodule.eNorm_coe, Submodule.coe_sum, coe_chaosTerm] at hle
  rw [(hi.precomp he).eNorm_sum_toSpanSingleton_compLp_eq_lawNorm (fun j ↦ ha (e j)) x,
    (hj.precomp he).eNorm_sum_toSpanSingleton_compLp_eq_lawNorm (fun j ↦ hb (e j)) x] at hle
  let u : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv Finset.mem_univ
  rwa [← Measure.lawNorm_comp_equiv u x, ← Measure.lawNorm_comp_equiv (ν := g) u x]

end Law

end ProbabilityTheory.iIndepFun
