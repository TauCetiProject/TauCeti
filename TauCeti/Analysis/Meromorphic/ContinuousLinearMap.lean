/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RankOneUpdate
import TauCeti.Topology.Separation.Hausdorff

/-!
# Meromorphic operator families

The Sherman–Morrison formula gives meromorphy of the inverse after a rank-one update
whenever the updated operators are invertible arbitrarily close to the centre.

For a continuous operator family with a meromorphic inverse on a punctured neighbourhood,
the poles are exactly the singular points. Finite-dimensional kernel at the centre ensures
finite-rank polar coefficients even for a right inverse on a subspace of finite codimension.
-/

public section

open Filter Topology Set ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A : 𝕜 → E →L[𝕜] F} {z : 𝕜}

/-- Pointwise composition of two meromorphic operator families is meromorphic. -/
@[fun_prop]
theorem MeromorphicAt.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {B : 𝕜 → F →L[𝕜] G} (hb : MeromorphicAt B z) (ha : MeromorphicAt A z) :
    MeromorphicAt (fun w ↦ (B w).comp (A w)) z := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨n, hn⟩ := ha
  exact ⟨n + m, by simpa only [pow_add, smul_comp, comp_smul, smul_smul] using hm.clm_comp hn⟩

/-- Suppose `A` is invertible on a punctured neighbourhood of `z` with meromorphic inverse.
If a rank-one update is invertible arbitrarily close to `z` off the centre, it too is
invertible on a punctured neighbourhood and its inverse is meromorphic at `z`. -/
theorem MeromorphicAt.inverse_add_smulRight
    (hm : MeromorphicAt (fun w ↦ (A w).inverse) z)
    (hu : ∀ᶠ w in 𝓝[≠] z, (A w).IsInvertible) (φ : E →L[𝕜] 𝕜) (u : F)
    (hf : ∃ᶠ w in 𝓝[≠] z, (A w + φ.smulRight u).IsInvertible) :
    MeromorphicAt (fun w ↦ (A w + φ.smulRight u).inverse) z ∧
      ∀ᶠ w in 𝓝[≠] z, (A w + φ.smulRight u).IsInvertible := by
  let d := fun w ↦ 1 + φ ((A w).inverse u)
  have hd : MeromorphicAt d z := by
    simpa only [d, Function.comp_def, comp_apply, apply_apply, Pi.add_def] using
      (MeromorphicAt.const 1 z).add
        (hm.continuousLinearMap_comp (φ.comp (ContinuousLinearMap.apply 𝕜 E u)))
  have hiff : ∀ᶠ w in 𝓝[≠] z, (A w + φ.smulRight u).IsInvertible ↔ d w ≠ 0 :=
    hu.mono fun _ hw ↦ hw.add_smulRight_iff φ u
  have hn := hd.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦
    hf <| (h.and hiff).mono fun _ h' hunit ↦ h'.2.mp hunit h'.1
  refine ⟨?_, (hiff.and hn).mono fun _ h ↦ h.1.mpr h.2⟩
  have hp := (hm.clm_comp (.const (φ.smulRight u) z)).clm_comp hm
  refine (hm.sub (hd.inv.smul hp)).congr ?_
  filter_upwards [hu, hn] with w hw hdw
  ext x
  rw [hw.inverse_add_smulRight_apply φ u hdw]
  simp [d, mul_comm, smul_smul]

/-- If a continuous family is invertible on a punctured neighbourhood and its inverse
is meromorphic, the inverse has a pole exactly when the central operator is singular. -/
theorem MeromorphicAt.meromorphicOrderAt_inverse_neg_iff
    (hm : MeromorphicAt (fun w ↦ (A w).inverse) z) (ha : ContinuousAt A z)
    (he : ∀ᶠ w in 𝓝[≠] z, (A w).IsInvertible) :
    meromorphicOrderAt (fun w ↦ (A w).inverse) z < 0 ↔ ¬ (A z).IsInvertible := by
  rw [lt_iff_not_ge, not_iff_not, ← tendsto_nhds_iff_meromorphicOrderAt_nonneg hm]
  refine ⟨?_, fun h ↦
    ⟨_, (ha.continuousWithinAt.clm_inverse_of_eventually_isInvertible h he).tendsto⟩⟩
  rintro ⟨c, hc⟩
  have ht := ha.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  refine IsInvertible.of_inverse (g := c) ?_ ?_
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (ht.prodMk_nhds hc))
      tendsto_const_nhds (he.mono fun _ hw ↦ hw.self_comp_inverse)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (hc.prodMk_nhds ht))
      tendsto_const_nhds (he.mono fun _ hw ↦ hw.inverse_comp_self)

namespace TauCeti

/-- If `A w ∘ B w` acts by a positive power of `w - z` on a finite-codimensional subspace
near `z`, continuity and finite-dimensional kernel of `A z` imply that `B z` has finite rank. -/
private theorem hasFiniteRange_of_regularized {B : 𝕜 → F →L[𝕜] E}
    (ha : ContinuousAt A z) (hb : ContinuousAt B z)
    (hk : FiniteDimensional 𝕜 (A z).ker) {D : Submodule 𝕜 F} (hD : D.CoFG)
    {n : ℕ} (he : ∀ᶠ w in 𝓝[≠] z, ∀ x ∈ D, A w (B w x) = (w - z) ^ (n + 1) • x) :
    (B z).toLinearMap.HasFiniteRange := by
  have hmap : D.map (B z).toLinearMap ≤ (A z).ker := by
    rintro _ ⟨x, hx, rfl⟩
    have ht : ContinuousAt (fun w ↦ A w (B w x)) z :=
      ha.clm_apply (hb.clm_apply continuousAt_const)
    have ht' : ContinuousAt (fun w ↦ (w - z) ^ (n + 1) • x) z := by fun_prop
    apply LinearMap.mem_ker.mpr
    simpa using ht.eq_of_eventuallyEq_nhdsNE ht' (he.mono fun _ hw ↦ hw x hx)
  obtain ⟨C, hC⟩ := D.exists_isCompl
  rw [LinearMap.hasFiniteRange_iff_range, ← Submodule.map_top, ← hC.sup_eq_top, Submodule.map_sup]
  exact (Submodule.FG.of_finite.of_le hmap).sup ((hD.fg_of_isCompl hC).map _)

/-- For an analytic regularization `B` of a right inverse on a finite-codimensional
subspace, the divided differences of order below the clearing exponent have finite
rank at the centre if `A` is continuous there with finite-dimensional kernel. -/
private theorem hasFiniteRange_iterate_dslope_of_regularized {B : 𝕜 → F →L[𝕜] E}
    (ha : ContinuousAt A z) (hk : FiniteDimensional 𝕜 (A z).ker)
    (hb : AnalyticAt 𝕜 B z) {D : Submodule 𝕜 F} (hD : D.CoFG)
    (n : ℕ) (he : ∀ᶠ w in 𝓝[≠] z, ∀ x ∈ D, A w (B w x) = (w - z) ^ n • x) :
    ∀ i < n, ((Function.swap dslope z)^[i] B z).toLinearMap.HasFiniteRange := by
  induction n generalizing B D with
  | zero => simp
  | succ n ih =>
    have hfin := hasFiniteRange_of_regularized ha hb.continuousAt hk hD he
    rintro (_ | i) hi
    · simpa using hfin
    -- On the kernel of the leading coefficient the divided difference lowers the exponent.
    rw [Function.iterate_succ_apply]
    refine ih (hb.dslope z) (hD.inf hfin.cofg_ker) ?_ i (Nat.lt_of_succ_lt_succ hi)
    filter_upwards [he, self_mem_nhdsWithin] with w hw hwz
    rintro x ⟨hx, hx'⟩
    have hzero : B z x = 0 := LinearMap.mem_ker.mp hx'
    have hn := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hwz)
    rw [dslope_of_ne B (mem_compl_singleton_iff.mp hwz), slope_def_module]
    simp [hzero, hw x hx, pow_succ', mul_smul, inv_smul_smul₀ hn]

end TauCeti

/-- A meromorphic right inverse has finite-rank principal part if the original family
is continuous in norm at the centre and the central operator has finite-dimensional kernel.
The right inverse identity need only hold on a fixed finite-codimensional subspace
throughout a punctured neighbourhood. -/
theorem MeromorphicAt.exists_finiteRank_principalPart_of_rightInverse {R : 𝕜 → F →L[𝕜] E}
    (hm : MeromorphicAt R z) (ha : ContinuousAt A z) (hk : FiniteDimensional 𝕜 (A z).ker)
    {D : Submodule 𝕜 F} (hD : D.CoFG) (he : ∀ᶠ w in 𝓝[≠] z, ∀ x ∈ D, A w (R w x) = x) :
    ∃ (n : ℕ) (P : Fin n → F →L[𝕜] E), (∀ j, (P j).toLinearMap.HasFiniteRange) ∧
      ∃ g : 𝕜 → F →L[𝕜] E, AnalyticAt 𝕜 g z ∧
        ∀ᶠ w in 𝓝[≠] z, R w = g w + ∑ j, ((w - z) ^ (j.val + 1))⁻¹ • P j := by
  obtain ⟨n, hn⟩ := hm
  let B := fun w ↦ (w - z) ^ n • R w
  have hfin := TauCeti.hasFiniteRange_iterate_dslope_of_regularized ha hk hn hD n
    (he.mono fun w hw x hx ↦ by simp [hw x hx])
  refine ⟨n, fun j ↦ (Function.swap dslope z)^[n - 1 - j.val] B z,
    fun j ↦ hfin _ (by omega), _, hn.iterate_dslope z n, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne := mem_compl_singleton_iff.mp hw
  simpa only [B, inv_smul_smul₀ (pow_ne_zero n (sub_ne_zero.mpr hne)),
    ← Fin.sum_univ_eq_sum_range] using
    TauCeti.inv_pow_sub_smul_eq_iterate_dslope_add_sum B hne n
