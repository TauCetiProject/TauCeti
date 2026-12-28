/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Meromorphic.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Analytic.Determinant
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RankOneUpdate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Woodbury
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Connected.Basic

/-!
# The analytic Fredholm theorem

Let `K` be an analytic family of compact operators on a Banach space `V` over `𝕜 = ℝ` or `ℂ` (or
any field with `IsRCLikeNormedField`), defined near a preconnected set `U ⊆ 𝕜`, such as a domain
of `ℂ`. The **analytic Fredholm theorem** says:

* either `1 - K z` is invertible for no `z ∈ U`, or it is invertible off a discrete subset of `U`
  (`TauCeti.forall_not_isUnit_one_sub_or_forall_eventually_isUnit`); in particular, one invertible
  value forces the second alternative (`TauCeti.eventually_nhdsNE_isUnit_one_sub`);
* the inverse `z ↦ Ring.inverse (1 - K z)` is meromorphic
  (`TauCeti.meromorphicAt_ringInverse_one_sub`), and near every point `w` it is an analytic family
  plus a finite sum `∑_{j<n} (z - w)^{-(j+1)} • A j` whose Laurent coefficients `A j` have finite
  rank (`TauCeti.exists_ringInverse_one_sub_eq_add_sum_hasFiniteRange`).

Here `Ring.inverse` is the inverse in the Banach algebra `V →L[𝕜] V`, which is zero at
non-invertible operators. Where `1 - K z` is invertible, `Ring.inverse (1 - K z)` is the ordinary
bounded inverse and is analytic in `z` (Mathlib's `analyticAt_inverse`). The local statements need
only analyticity of `K` at the point and compactness of its value there.

More generally, the same holds for `Ring.inverse (T z)` for any analytic family `T` of Fredholm
operators, in place of `1 - K z`, over any complete nontrivially normed field `𝕜`:
`TauCeti.forall_not_isUnit_or_forall_eventually_isUnit_of_isFredholm`,
`TauCeti.eventually_nhdsNE_isUnit_of_isFredholm`, `TauCeti.meromorphicAt_ringInverse_of_isFredholm`
and `TauCeti.exists_ringInverse_eq_add_sum_hasFiniteRange_of_isFredholm`. The compact statements
are the special case `T z = 1 - K z`; only they use `IsRCLikeNormedField`, to know that `1 - K z`
is Fredholm.

For maps between different spaces, `AnalyticAt.meromorphicAt_inverse_of_isFredholm` gives
the local continuation at a limit of invertible parameters by successive rank-one updates.
`AnalyticOnNhd.meromorphicOn_inverse_of_isFredholm` identifies the poles and gives finite-rank
principal parts on a preconnected set containing an invertible parameter.
`AnalyticOnNhd.analytic_fredholm` specializes this to compact perturbations of the identity.

## Proof of the endomorphism case

The argument is local and reduces to a finite-dimensional determinant. Let `w` be a point where
`T w` is Fredholm. If its index is nonzero, then so is that of `T z` for `z` near `w` (Mathlib's
`ContinuousLinearMap.IsFredholm.eventually_nhds_index_eq`), and `T z` is not invertible there.
Otherwise `T w` is Fredholm of index zero (for `T z = 1 - K z` this always holds, by
`ContinuousLinearMap.index_one_sub_eq_zero`), so a finite-rank operator `P = F ∘ Φ`, factoring
through a finite-dimensional space `W`, makes `A w = T w + P` invertible
(`ContinuousLinearMap.IsFredholm.exists_isInvertible_hasFiniteRange_sub_of_index_eq_zero`). Near
`w`, `A z` stays invertible with analytic inverse `B z`. By the Woodbury identity
(`ContinuousLinearMap.isUnit_sub_comp_iff`, `ContinuousLinearMap.ringInverse_sub_comp`),
`T z = A z - F ∘ Φ` is invertible exactly when the operator `M z = 1 - Φ ∘ B z ∘ F` on `W` is,
that is, when the analytic scalar `d z = det (M z)` does not vanish, and then
`Ring.inverse (T z) = B z + (d z)⁻¹ • (B z ∘ F) ∘ (adj (M z) ∘ Φ ∘ B z)` by Cramer's rule
(`ContinuousLinearMap.exists_analyticAt_ringInverse_eq_inv_det_smul`). Zeros of `d` are isolated
unless `d` vanishes near `w`, which gives the dichotomy locally; since the non-invertible
operators form a closed set, preconnectedness of `U` makes it global
(`IsPreconnected.eventually_notMem_of_exists_notMem`). Writing
`d z = (z - w)^m u z` with `u w ≠ 0`, the principal part of the inverse is that of
`(z - w)^{-m} • C z ∘ X z` with `C z = B z ∘ F` factoring through `W`; its Laurent coefficients
factor through `W` as well, hence have finite rank
(`TauCeti.exists_inv_pow_smul_comp_eq_add_sum_hasFiniteRange`).

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Theorem VI.14.
* S. Steinberg, *Meromorphic families of compact operators*, Arch. Rational Mech. Anal. 31 (1968),
  372–379.
* S. Dyatlov, M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in
  Mathematics 200, American Mathematical Society, 2019, Appendix C, Theorem C.8.
-/

public section

open Filter Set Topology

namespace TauCeti

section FiniteRank

variable {𝕜 E F W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [FiniteDimensional 𝕜 W]

/-- Let `C` and `X` be analytic families of operators `W → F` and `E → W` at `w`, with `W`
finite-dimensional. Off `w`, the family `(z - w)⁻ᵐ • C z ∘ X z` is an analytic family plus
`∑_{j<m} (z - w)^{-(j+1)} • A j`, and every Laurent coefficient `A j` has finite rank. -/
theorem exists_inv_pow_smul_comp_eq_add_sum_hasFiniteRange {C : 𝕜 → W →L[𝕜] F}
    {X : 𝕜 → E →L[𝕜] W} {w : 𝕜} (hC : AnalyticAt 𝕜 C w) (hX : AnalyticAt 𝕜 X w) (m : ℕ) :
    ∃ g : 𝕜 → E →L[𝕜] F, AnalyticAt 𝕜 g w ∧ ∃ A : ℕ → E →L[𝕜] F,
      (∀ j, (A j : E →ₗ[𝕜] F).HasFiniteRange) ∧
      ∀ z ≠ w, ((z - w) ^ m)⁻¹ • (C z).comp (X z) =
        g z + ∑ j ∈ Finset.range m, ((z - w) ^ (j + 1))⁻¹ • A j := by
  -- Taylor-expand `C` to order `m`, with coefficients `c i` and analytic remainder `r`, and divide
  -- each `Y i z = (z - w)^i • X z` by `(z - w)^m`, with analytic remainder `q i` and polar
  -- coefficients `ξ i j`. The Laurent coefficients `c i ∘ ξ i j` factor through `W`.
  let c : ℕ → W →L[𝕜] F := fun i ↦ (Function.swap dslope w)^[i] C w
  let r : 𝕜 → W →L[𝕜] F := (Function.swap dslope w)^[m] C
  let Y : ℕ → 𝕜 → E →L[𝕜] W := fun i z ↦ (z - w) ^ i • X z
  let q : ℕ → 𝕜 → E →L[𝕜] W := fun i ↦ (Function.swap dslope w)^[m] (Y i)
  let ξ : ℕ → ℕ → E →L[𝕜] W := fun i j ↦ (Function.swap dslope w)^[m - 1 - j] (Y i) w
  have hY : ∀ i, AnalyticAt 𝕜 (Y i) w := fun i ↦
    ((analyticAt_id.sub analyticAt_const).pow i).smul hX
  refine ⟨fun z ↦ (r z).comp (X z) + ∑ i ∈ Finset.range m, (c i).comp (q i z), ?_,
    fun j ↦ ∑ i ∈ Finset.range m, (c i).comp (ξ i j), fun j ↦ ?_, fun z hz ↦ ?_⟩
  · refine ((hC.iterate_dslope w m).clm_comp hX).add
      (Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.clm_comp ?_)
    exact (hY i).iterate_dslope w m
  · rw [← LinearMap.mem_finiteRange_iff_hasFiniteRange, ContinuousLinearMap.toLinearMap_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.mem_finiteRange_iff_hasFiniteRange, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  · conv_lhs => rw [← sum_add_pow_sub_smul_iterate_dslope C w z m]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.smul_comp, smul_add, Finset.smul_sum, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero m (sub_ne_zero.2 hz)), one_smul]
    have hterm : ∀ i ∈ Finset.range m, (((z - w) ^ m)⁻¹ * (z - w) ^ i) • (c i).comp (X z) =
        (c i).comp (q i z) + ∑ j ∈ Finset.range m, ((z - w) ^ (j + 1))⁻¹ • (c i).comp (ξ i j) :=
      fun i _ ↦ by
        rw [← smul_smul, ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_smul,
          inv_pow_sub_smul_eq_iterate_dslope_add_sum (Y i) hz m]
        simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_finsetSum,
          ContinuousLinearMap.comp_smul, q, ξ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
    abel

end FiniteRank

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [CompleteSpace V] {T K : 𝕜 → V →L[𝕜] V}

section Fredholm

variable [CompleteSpace 𝕜]

/-- The local finite-dimensional reduction behind the analytic Fredholm theorem, at a point `w`
where `T` is analytic and `T w` is Fredholm of index zero: see `exists_local_reduction`. -/
private theorem exists_local_reduction_of_index_eq_zero {w : 𝕜} (hT : AnalyticAt 𝕜 T w)
    (hF : (T w).IsFredholm) (hi : (T w).index = 0) :
    ∃ W : Submodule 𝕜 V, FiniteDimensional 𝕜 W ∧ ∃ (B : 𝕜 → V →L[𝕜] V) (C : 𝕜 → W →L[𝕜] V)
      (X : 𝕜 → V →L[𝕜] W) (d : 𝕜 → 𝕜), AnalyticAt 𝕜 B w ∧ AnalyticAt 𝕜 C w ∧
      AnalyticAt 𝕜 X w ∧ AnalyticAt 𝕜 d w ∧
      ∀ᶠ z in 𝓝 w, (IsUnit (T z) ↔ d z ≠ 0) ∧
        (d z ≠ 0 → Ring.inverse (T z) = B z + (d z)⁻¹ • (C z).comp (X z)) := by
  -- A finite-rank `P = F ∘ Φ` through `W = range P` makes `A w = T w + P` invertible.
  obtain ⟨S, hS, hfin⟩ := hF.exists_isInvertible_hasFiniteRange_sub_of_index_eq_zero hi
  let P : V →L[𝕜] V := S - T w
  let W : Submodule 𝕜 V := LinearMap.range (P : V →ₗ[𝕜] V)
  have hW : FiniteDimensional 𝕜 W := Module.Finite.iff_fg.2 hfin.fg_range
  let F : W →L[𝕜] V := W.subtypeL
  let Φ : V →L[𝕜] W := P.codRestrict W fun x ↦ LinearMap.mem_range_self (P : V →ₗ[𝕜] V) x
  let A : 𝕜 → V →L[𝕜] V := fun z ↦ T z + F.comp Φ
  have hA : AnalyticAt 𝕜 A w := hT.add analyticAt_const
  have hAS : A w = S := by simp [A, F, Φ, P, ContinuousLinearMap.subtypeL_comp_codRestrict]
  have hAw : IsUnit (A w) := by
    rw [hAS]
    exact ContinuousLinearMap.isInvertible_iff_isUnit.1 hS
  let B : 𝕜 → V →L[𝕜] V := fun z ↦ Ring.inverse (A z)
  have hB : AnalyticAt 𝕜 B w := by
    have := analyticAt_inverse (𝕜 := 𝕜) hAw.unit
    rw [hAw.unit_spec] at this
    exact this.comp hA
  -- By the Woodbury identity, invertibility of `T z = A z - F ∘ Φ` is decided on `W` by
  -- `M z = 1 - Φ ∘ B z ∘ F`, whose inverse is given by Cramer's rule.
  let M : 𝕜 → W →L[𝕜] W := fun z ↦ 1 - Φ.comp ((B z).comp F)
  have hM : AnalyticAt 𝕜 M w :=
    analyticAt_const.sub (analyticAt_const.clm_comp (hB.clm_comp analyticAt_const))
  obtain ⟨adj, hadj, -, -, hinv⟩ :=
    ContinuousLinearMap.exists_analyticAt_ringInverse_eq_inv_det_smul (𝕜 := 𝕜) (W := W)
  refine ⟨W, hW, B, fun z ↦ (B z).comp F, fun z ↦ (adj (M z)).comp (Φ.comp (B z)),
    fun z ↦ (M z).det, hB, hB.clm_comp analyticAt_const,
    ((hadj _).comp hM).clm_comp (analyticAt_const.clm_comp hB),
    ContinuousLinearMap.contDiff_det.contDiffAt.analyticAt.comp hM, ?_⟩
  filter_upwards [hA.continuousAt.eventually (Units.isOpen.mem_nhds hAw)] with z hz
  have hTz : T z = A z - F.comp Φ := by simp [A]
  have hunit : IsUnit (T z) ↔ (M z).det ≠ 0 := by
    rw [hTz, ContinuousLinearMap.isUnit_sub_comp_iff hz, (M z).isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  refine ⟨hunit, fun hd ↦ ?_⟩
  rw [hTz, ContinuousLinearMap.ringInverse_sub_comp hz F Φ
    ((M z).isUnit_iff_isUnit_det.2 (Ne.isUnit hd))]
  simp only [B, M, hinv, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_assoc]

/-- The local finite-dimensional reduction behind the analytic Fredholm theorem: near a point `w`
where `T` is analytic and `T w` is Fredholm, invertibility of `T z` is the nonvanishing of an
analytic scalar `d z`, and where `d z ≠ 0` the inverse is an analytic family plus `(d z)⁻¹` times
an analytic family factoring through a finite-dimensional space. If `T w` has nonzero index, then
so has `T z` near `w`, which is therefore not invertible, and `d = 0` works. -/
private theorem exists_local_reduction {w : 𝕜} (hT : AnalyticAt 𝕜 T w)
    (hF : (T w).IsFredholm) :
    ∃ W : Submodule 𝕜 V, FiniteDimensional 𝕜 W ∧ ∃ (B : 𝕜 → V →L[𝕜] V) (C : 𝕜 → W →L[𝕜] V)
      (X : 𝕜 → V →L[𝕜] W) (d : 𝕜 → 𝕜), AnalyticAt 𝕜 B w ∧ AnalyticAt 𝕜 C w ∧
      AnalyticAt 𝕜 X w ∧ AnalyticAt 𝕜 d w ∧
      ∀ᶠ z in 𝓝 w, (IsUnit (T z) ↔ d z ≠ 0) ∧
        (d z ≠ 0 → Ring.inverse (T z) = B z + (d z)⁻¹ • (C z).comp (X z)) := by
  by_cases hi : (T w).index = 0
  · exact exists_local_reduction_of_index_eq_zero hT hF hi
  refine ⟨⊥, inferInstance, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, analyticAt_const,
    analyticAt_const, analyticAt_const, analyticAt_const, ?_⟩
  filter_upwards [hT.continuousAt.eventually hF.eventually_nhds_index_eq] with z hz
  have hu : ¬IsUnit (T z) := fun hu ↦ hi <| by
    rw [ContinuousLinearMap.index_def, ← hz, ← ContinuousLinearMap.index_def]
    exact (T z).index_eq_zero_of_bijective
      (ContinuousLinearMap.isInvertible_iff_isUnit.2 hu).bijective
  simp [hu]

/-- **Analytic Fredholm theorem, local form.** If `T` is analytic at `w` and `T w` is Fredholm,
then near `w` the inverse `Ring.inverse (T z)` is an analytic family plus a finite sum
`∑_{j<n} (z - w)^{-(j+1)} • A j` whose Laurent coefficients `A j` have finite rank. -/
theorem exists_ringInverse_eq_add_sum_hasFiniteRange_of_isFredholm {w : 𝕜}
    (hT : AnalyticAt 𝕜 T w) (hF : (T w).IsFredholm) :
    ∃ g : 𝕜 → V →L[𝕜] V, AnalyticAt 𝕜 g w ∧ ∃ n : ℕ, ∃ A : ℕ → V →L[𝕜] V,
      (∀ j, (A j : V →ₗ[𝕜] V).HasFiniteRange) ∧
      ∀ᶠ z in 𝓝[≠] w, Ring.inverse (T z) =
        g z + ∑ j ∈ Finset.range n, ((z - w) ^ (j + 1))⁻¹ • A j := by
  obtain ⟨W, hW, B, C, X, d, hB, hC, hX, hd, hev⟩ := exists_local_reduction hT hF
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · -- If `d` vanishes near `w`, then `T z` is invertible nowhere near `w`.
    refine ⟨0, analyticAt_const, 0, 0, fun _ ↦ by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (h0.and hev)] with z hz
    rw [Ring.inverse_non_unit _ (by rw [hz.2.1]; exact not_not.2 hz.1)]
    simp
  · -- Otherwise `d z = (z - w)^m • u z` with `u w ≠ 0`.
    obtain ⟨m, u, hu, hu0, hdu⟩ := hd.exists_eventuallyEq_pow_smul_ne_zero_iff.2 fun h ↦ by
      obtain ⟨z, hz0, hz⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hne).exists
      exact hz hz0
    obtain ⟨g, hg, A, hA, heq⟩ :=
      exists_inv_pow_smul_comp_eq_add_sum_hasFiniteRange hC ((hu.inv hu0).smul hX) m
    refine ⟨B + g, hB.add hg, m, A, hA, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hev.and hdu), hne, self_mem_nhdsWithin]
      with z hz hdz0 hzw
    rw [hz.1.2 hdz0, hz.2, Pi.add_apply, add_assoc, ← heq z hzw]
    simp only [Pi.smul_apply', Pi.inv_apply, ContinuousLinearMap.comp_smul, smul_smul, smul_eq_mul,
      mul_inv]

/-- **Analytic Fredholm theorem, meromorphy.** If `T` is analytic at `w` and `T w` is Fredholm,
then `z ↦ Ring.inverse (T z)` is meromorphic at `w`. -/
theorem meromorphicAt_ringInverse_of_isFredholm {w : 𝕜} (hT : AnalyticAt 𝕜 T w)
    (hF : (T w).IsFredholm) : MeromorphicAt (fun z ↦ Ring.inverse (T z)) w := by
  obtain ⟨g, hg, n, A, -, h⟩ := exists_ringInverse_eq_add_sum_hasFiniteRange_of_isFredholm hT hF
  refine MeromorphicAt.congr ?_ (Filter.EventuallyEq.symm h)
  refine hg.meromorphicAt.add (MeromorphicAt.fun_sum fun j _ ↦ ?_)
  have hpow : AnalyticAt 𝕜 (fun z ↦ (z - w) ^ (j + 1)) w := by fun_prop
  exact hpow.meromorphicAt.inv.smul analyticAt_const.meromorphicAt

/-- Near a point `w` where `T` is analytic and `T w` is Fredholm, either `T z` is invertible for
no `z` near `w`, or for every `z ≠ w` near `w`. -/
private theorem eventually_not_isUnit_or_eventually_isUnit {w : 𝕜} (hT : AnalyticAt 𝕜 T w)
    (hF : (T w).IsFredholm) :
    (∀ᶠ z in 𝓝 w, ¬IsUnit (T z)) ∨ ∀ᶠ z in 𝓝[≠] w, IsUnit (T z) := by
  obtain ⟨W, -, B, C, X, d, -, -, -, hd, hev⟩ := exists_local_reduction hT hF
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · left
    filter_upwards [h0, hev] with z hz0 hz
    rw [hz.1]
    exact not_not.2 hz0
  · right
    filter_upwards [hne, nhdsWithin_le_nhds hev] with z hz hz'
    exact hz'.1.2 hz

/-- **Analytic Fredholm theorem, dichotomy.** Let `T` be analytic on a neighbourhood of a
preconnected set `U`, with Fredholm values on `U`. Either `T z` is invertible for no `z ∈ U`, or
the points of `U` where it is not invertible are isolated. -/
theorem forall_not_isUnit_or_forall_eventually_isUnit_of_isFredholm {U : Set 𝕜}
    (hconn : IsPreconnected U) (hT : AnalyticOnNhd 𝕜 T U) (hF : ∀ z ∈ U, (T z).IsFredholm) :
    (∀ z ∈ U, ¬IsUnit (T z)) ∨ ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (T w) := by
  refine or_iff_not_imp_left.2 fun h z hz ↦ ?_
  push Not at h
  -- The non-invertible operators form a closed set, which `T` leaves somewhere on `U`; locally,
  -- `T` stays in it or leaves it off isolated points.
  set D : Set (V →L[𝕜] V) := {A | IsUnit A}ᶜ
  have hlocal : ∀ x ∈ U, (∀ᶠ y in 𝓝 x, T y ∈ D) ∨ ∀ᶠ y in 𝓝[≠] x, T y ∉ D := by
    simpa only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using
      fun x hx ↦ eventually_not_isUnit_or_eventually_isUnit (hT x hx) (hF x hx)
  simpa only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using
    hconn.eventually_notMem_of_exists_notMem Units.isOpen.isClosed_compl
      (fun x hx ↦ (hT x hx).continuousAt) (fun x hx _ ↦ hlocal x hx)
      (by simpa only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using h) hz

/-- **Analytic Fredholm theorem.** Let `T` be analytic on a neighbourhood of a preconnected set
`U`, with Fredholm values on `U`. If `T z₀` is invertible at one point `z₀ ∈ U`, then the points
of `U` where `T z` is not invertible are isolated. -/
theorem eventually_nhdsNE_isUnit_of_isFredholm {U : Set 𝕜} (hconn : IsPreconnected U)
    (hT : AnalyticOnNhd 𝕜 T U) (hF : ∀ z ∈ U, (T z).IsFredholm) {z₀ : 𝕜} (hz₀ : z₀ ∈ U)
    (hinv : IsUnit (T z₀)) : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (T w) :=
  (forall_not_isUnit_or_forall_eventually_isUnit_of_isFredholm hconn hT hF).resolve_left
    fun h ↦ h z₀ hz₀ hinv

end Fredholm

/-! ### Compact perturbations of the identity -/

section Compact

variable [IsRCLikeNormedField 𝕜]

/-- **Analytic Fredholm theorem, local form.** If `K` is analytic at `w` and `K w` is compact,
then near `w` the inverse `Ring.inverse (1 - K z)` is an analytic family plus a finite sum
`∑_{j<n} (z - w)^{-(j+1)} • A j` whose Laurent coefficients `A j` have finite rank. -/
theorem exists_ringInverse_one_sub_eq_add_sum_hasFiniteRange {w : 𝕜} (hK : AnalyticAt 𝕜 K w)
    (hc : IsCompactOperator (K w)) :
    ∃ g : 𝕜 → V →L[𝕜] V, AnalyticAt 𝕜 g w ∧ ∃ n : ℕ, ∃ A : ℕ → V →L[𝕜] V,
      (∀ j, (A j : V →ₗ[𝕜] V).HasFiniteRange) ∧
      ∀ᶠ z in 𝓝[≠] w, Ring.inverse (1 - K z) =
        g z + ∑ j ∈ Finset.range n, ((z - w) ^ (j + 1))⁻¹ • A j := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  exact exists_ringInverse_eq_add_sum_hasFiniteRange_of_isFredholm (T := fun z ↦ 1 - K z)
    (analyticAt_const.sub hK) (isFredholm_one_sub hc)

/-- **Analytic Fredholm theorem, meromorphy.** If `K` is analytic at `w` and `K w` is compact,
then `z ↦ Ring.inverse (1 - K z)` is meromorphic at `w`. -/
theorem meromorphicAt_ringInverse_one_sub {w : 𝕜} (hK : AnalyticAt 𝕜 K w)
    (hc : IsCompactOperator (K w)) : MeromorphicAt (fun z ↦ Ring.inverse (1 - K z)) w := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  exact meromorphicAt_ringInverse_of_isFredholm (T := fun z ↦ 1 - K z) (analyticAt_const.sub hK)
    (isFredholm_one_sub hc)

/-- **Analytic Fredholm theorem, dichotomy.** Let `K` be analytic on a neighbourhood of a
preconnected set `U`, with compact values on `U`. Either `1 - K z` is invertible for no `z ∈ U`,
or the points of `U` where it is not invertible are isolated. -/
theorem forall_not_isUnit_one_sub_or_forall_eventually_isUnit {U : Set 𝕜}
    (hconn : IsPreconnected U) (hK : AnalyticOnNhd 𝕜 K U)
    (hc : ∀ z ∈ U, IsCompactOperator (K z)) :
    (∀ z ∈ U, ¬IsUnit (1 - K z)) ∨ ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w) := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  exact forall_not_isUnit_or_forall_eventually_isUnit_of_isFredholm (T := fun z ↦ 1 - K z) hconn
    (analyticOnNhd_const.sub hK) fun z hz ↦ isFredholm_one_sub (hc z hz)

/-- **Analytic Fredholm theorem.** Let `K` be analytic on a neighbourhood of a preconnected set
`U`, with compact values on `U`. If `1 - K z₀` is invertible at one point `z₀ ∈ U`, then the
points of `U` where `1 - K z` is not invertible are isolated. -/
theorem eventually_nhdsNE_isUnit_one_sub {U : Set 𝕜} (hconn : IsPreconnected U)
    (hK : AnalyticOnNhd 𝕜 K U) (hc : ∀ z ∈ U, IsCompactOperator (K z)) {z₀ : 𝕜} (hz₀ : z₀ ∈ U)
    (hinv : IsUnit (1 - K z₀)) : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w) :=
  (forall_not_isUnit_one_sub_or_forall_eventually_isUnit hconn hK hc).resolve_left
    fun h ↦ h z₀ hz₀ hinv

end Compact

end TauCeti

/-! ### Continuation between different spaces -/

open TauCeti ContinuousLinearMap Module

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A : 𝕜 → E →L[𝕜] F} {z : 𝕜} {U : Set 𝕜}

section

variable [CompleteSpace 𝕜]

/-- At a singular Fredholm value of index zero approached by invertible values, a
rank-one update strictly shrinks the kernel while retaining arbitrarily close invertible
values of the updated family. -/
private theorem TauCeti.exists_kernel_reduction (hF : (A z).IsFredholm) (hi : (A z).index = 0)
    (hs : ¬ (A z).IsInvertible) (hf : ∃ᶠ w in 𝓝[≠] z, (A w).IsInvertible) :
    ∃ (φ : E →L[𝕜] 𝕜) (v : F),
      (A z + φ.smulRight v).ker < (A z).ker ∧
      ∃ᶠ w in 𝓝[≠] z, (A w + φ.smulRight v).IsInvertible := by
  have hk : (A z).ker ≠ ⊥ := fun h ↦ hs <|
    hF.isInvertible_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.mp h) hi
  have hr : (A z).range ≠ ⊤ := fun h ↦ hs <|
    isInvertible_iff_isFredholm_and_bijective.mpr ⟨hF,
      (A z).bijective_of_surjective_of_index_eq_zero hF.finite_ker
        (LinearMap.range_eq_top.mp h) hi⟩
  -- Project onto the finite-dimensional kernel to obtain a continuous functional.
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have := hF.finite_ker
  obtain ⟨r, hrx⟩ := hF.closedComplemented_ker
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero 𝕜
    (show (⟨x, hx⟩ : (A z).ker) ≠ 0 from fun h ↦ hne (congrArg Subtype.val h))
  let φ := ψ.toContinuousLinearMap.comp r
  have hφ : φ x ≠ 0 := by
    simpa only [φ, comp_apply, hrx ⟨x, hx⟩, LinearMap.coe_toContinuousLinearMap'] using hψ
  obtain ⟨u, hu⟩ := SetLike.exists_notMem_of_ne_top _ hr rfl
  have hlt (v : F) (hv : v ∉ (A z).range) : (A z + φ.smulRight v).ker < (A z).ker := by
    rw [ker_add_smulRight_of_notMem_range _ _ hv]
    exact ⟨inf_le_left, fun h ↦ hφ (LinearMap.mem_ker.mp (h hx).2)⟩
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset 𝕜)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  rcases frequently_isInvertible_add_smulRight hf φ u ha.2 with h | h
  · exact ⟨φ, _, hlt _ (fun hv ↦ hu (((A z).range.smul_mem_iff ha.1).mp hv)), h⟩
  · exact ⟨φ, u, hlt u hu, by simpa using h⟩

variable [CompleteSpace E]

/-- **Local analytic Fredholm theorem.** If `A` is analytic at `z`, `A z` is Fredholm and
`z` lies in the closure of the invertible locus, then the inverse is meromorphic at `z`
and `A` is invertible throughout a punctured neighbourhood of `z`. -/
theorem AnalyticAt.meromorphicAt_inverse_of_isFredholm (ha : AnalyticAt 𝕜 A z)
    (hF : (A z).IsFredholm) (hf : ∃ᶠ w in 𝓝 z, (A w).IsInvertible) :
    MeromorphicAt (fun w ↦ (A w).inverse) z ∧ ∀ᶠ w in 𝓝[≠] z, (A w).IsInvertible := by
  induction n : finrank 𝕜 (A z).ker using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases hu : (A z).IsInvertible
    · exact ⟨(ha.clm_inverse hu).meromorphicAt,
        nhdsWithin_le_nhds (ha.continuousAt.eventually hu.eventually_nhds)⟩
    have hf' : ∃ᶠ w in 𝓝[≠] z, (A w).IsInvertible :=
      frequently_nhdsWithin_iff.mpr (hf.mono fun w hw ↦ ⟨hw, fun he ↦ hu (he ▸ hw)⟩)
    have hi : (A z).index = 0 := by
      obtain ⟨w, hw, he⟩ := (hf.and_eventually
        (ha.continuousAt.eventually hF.eventually_isFredholm_and_index_eq)).exists
      exact he.2.symm.trans (index_eq_zero_of_bijective _ hw.bijective)
    obtain ⟨φ, v, hk, hv⟩ := exists_kernel_reduction hF hi hu hf'
    have := hF.finite_ker
    have hlt := Submodule.finrank_lt_finrank_of_lt hk
    have hfin : (φ.smulRight v).toLinearMap.HasFiniteRange := by
      rw [← toSpanSingleton_comp, toLinearMap_comp]
      exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
    obtain ⟨hm, he⟩ := ih _ (hlt.trans_eq n) (A := fun w ↦ A w + φ.smulRight v)
      (ha.fun_add analyticAt_const) (hF.add_hasFiniteRange hfin)
      (hv.filter_mono nhdsWithin_le_nhds) rfl
    have hneg : φ.smulRight (-v) = -φ.smulRight v := by ext; simp
    have hundo (w) : A w + φ.smulRight v + φ.smulRight (-v) = A w := by simp [hneg]
    simpa only [hundo] using hm.inverse_add_smulRight he φ (-v) (by simpa only [hundo] using hf')

/-- **Analytic Fredholm continuation.** For an analytic Fredholm family on a preconnected
set meeting the invertible locus, the inverse is analytic at the regular points and
meromorphic on the set. Its poles are precisely the noninvertible parameters there,
and its principal parts have finite-rank coefficients. -/
theorem AnalyticOnNhd.meromorphicOn_inverse_of_isFredholm
    (ha : AnalyticOnNhd 𝕜 A U) (hc : IsPreconnected U)
    (hF : ∀ w ∈ U, (A w).IsFredholm) (hz : z ∈ U) (hu : (A z).IsInvertible) :
    MeromorphicOn (fun w ↦ (A w).inverse) U ∧
      AnalyticOnNhd 𝕜 (fun w ↦ (A w).inverse) {w ∈ U | (A w).IsInvertible} ∧
      (∀ w ∈ U, ∀ᶠ t in 𝓝[≠] w, (A t).IsInvertible) ∧
      (∀ w ∈ U, meromorphicOrderAt (fun t ↦ (A t).inverse) w < 0 ↔ ¬ (A w).IsInvertible) ∧
      ∀ w ∈ U, ∃ (n : ℕ) (P : Fin n → F →L[𝕜] E), (∀ j, (P j).toLinearMap.HasFiniteRange) ∧
        ∃ g : 𝕜 → F →L[𝕜] E, AnalyticAt 𝕜 g w ∧
          ∀ᶠ t in 𝓝[≠] w, (A t).inverse = g t + ∑ j, ((t - w) ^ (j.val + 1))⁻¹ • P j := by
  -- Identify the two spaces at the base point and use the endomorphism dichotomy.
  let e := hu.toContinuousLinearEquiv
  let T := fun w ↦ (e.symm : F →L[𝕜] E).comp (A w)
  have hT : AnalyticOnNhd 𝕜 T U := fun w hw ↦ analyticAt_const.clm_comp (ha w hw)
  have hiff (w) : IsUnit (T w) ↔ (A w).IsInvertible :=
    isInvertible_iff_isUnit.symm.trans isInvertible_equiv_comp
  have he : ∀ w ∈ U, ∀ᶠ t in 𝓝[≠] w, (A t).IsInvertible := by
    have ht := eventually_nhdsNE_isUnit_of_isFredholm hc hT
      (fun w hw ↦ isFredholm_equiv_comp.mpr (hF w hw)) hz ((hiff z).mpr hu)
    exact fun w hw ↦ (ht w hw).mono fun t h ↦ (hiff t).mp h
  have hm : MeromorphicOn (fun w ↦ (A w).inverse) U := fun w hw ↦
    ((ha w hw).meromorphicAt_inverse_of_isFredholm (hF w hw)
      ((he w hw).frequently.filter_mono nhdsWithin_le_nhds)).1
  refine ⟨hm, fun w hw ↦ (ha w hw.1).clm_inverse hw.2, he, fun w hw ↦
    (hm w hw).meromorphicOrderAt_inverse_neg_iff (ha w hw).continuousAt (he w hw), ?_⟩
  intro w hw
  exact (hm w hw).exists_finiteRank_principalPart_of_rightInverse (ha w hw).continuousAt
    (hF w hw).finite_ker Submodule.CoFG.top ((he w hw).mono fun _ h x _ ↦ h.self_apply_inverse x)

end

/-- **Analytic Fredholm theorem** for compact perturbations of the identity. Suppose `K`
is analytic near each point of a preconnected set `U` and compact there. If `1 - K` is
invertible at one point of `U`, its meromorphic inverse agrees with the ordinary inverse
at every regular point of `U`. The singular points of `U` are isolated poles with
finite-rank principal parts. -/
theorem AnalyticOnNhd.analytic_fredholm [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    {K : 𝕜 → E →L[𝕜] E} (hK : AnalyticOnNhd 𝕜 K U) (hc : IsPreconnected U)
    (hcompact : ∀ w ∈ U, IsCompactOperator (K w))
    (hz : z ∈ U) (hu : IsUnit (1 - K z)) :
    ∃ R : 𝕜 → E →L[𝕜] E, MeromorphicOn R U ∧
      AnalyticOnNhd 𝕜 R {w ∈ U | IsUnit (1 - K w)} ∧
      (∀ w ∈ U, IsUnit (1 - K w) → R w * (1 - K w) = 1 ∧ (1 - K w) * R w = 1) ∧
      (∀ w ∈ U, ∀ᶠ t in 𝓝[≠] w, IsUnit (1 - K t)) ∧
      (∀ w ∈ U, meromorphicOrderAt R w < 0 ↔ ¬ IsUnit (1 - K w)) ∧
      ∀ w ∈ U, ∃ (n : ℕ) (P : Fin n → E →L[𝕜] E), (∀ j, (P j).toLinearMap.HasFiniteRange) ∧
        ∃ g : 𝕜 → E →L[𝕜] E, AnalyticAt 𝕜 g w ∧
          ∀ᶠ t in 𝓝[≠] w, R t = g t + ∑ j, ((t - w) ^ (j.val + 1))⁻¹ • P j := by
  let T := fun w ↦ 1 - K w
  have ha : AnalyticOnNhd 𝕜 T U := fun w hw ↦ analyticAt_const.fun_sub (hK w hw)
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have hF : ∀ w ∈ U, (T w).IsFredholm := fun w hw ↦ isFredholm_one_sub (hcompact w hw)
  obtain ⟨hm, han, he, hp, hf⟩ := ha.meromorphicOn_inverse_of_isFredholm hc hF hz
    (isInvertible_iff_isUnit.mpr hu)
  refine ⟨fun w ↦ (T w).inverse, hm, ?_, ?_, ?_, ?_, hf⟩
  · simpa only [isInvertible_iff_isUnit] using han
  · intro w _ h
    rw [← ringInverse_eq_inverse]
    exact ⟨Ring.inverse_mul_cancel _ h, Ring.mul_inverse_cancel _ h⟩
  · simpa only [isInvertible_iff_isUnit] using he
  · simpa only [isInvertible_iff_isUnit] using hp
