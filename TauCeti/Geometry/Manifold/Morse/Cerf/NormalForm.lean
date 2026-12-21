/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Chart
public import TauCeti.Geometry.Manifold.Morse.Cerf.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
public import Mathlib.Analysis.Normed.Lp.ProdLp
-- Private: used only inside proofs.
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Cerf's normal form of a birth–death point on a manifold

Let `f t : M → ℝ` be a one-parameter family of functions on a boundaryless finite-dimensional
manifold `M` with only birth–death degeneracies at `(t, x)`
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn`), and let `x` be a degenerate critical point of
`f t`. Cerf's normal form says that near `(t, x)` there are coordinates `(s, (y, z))` on `ℝ × M`,
keeping the parameter `s`, in which

`f s = y³ / 3 - σ(s) y + c(s) - Σ_{i < λ} zᵢ² + Σ_{i ≥ λ} zᵢ²`,

where `λ` is the Morse index of `f t` at `x`, `σ(t) = 0` and `σ'(t) ≠ 0`
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart`). Since the
model has the two critical points `(-√σ, 0)` and `(√σ, 0)`, of indices `λ + 1` and `λ`, when
`σ > 0` and none when `σ < 0`, a pair of critical points of adjacent indices is born at `x` as `s`
increases through `t` when `σ'(t) > 0`, and dies there when `σ'(t) < 0`.

The chart is the Euclidean normal-form chart `TauCeti.exists_birthDeathPotential_chart` of the
family read in the preferred extended chart at `x`, composed with the product chart of `ℝ × M` at
`(t, x)`, with the `L²` product metric on the coordinates `(y, z)`, so that the slices of the chart
at fixed `s` are charts of `M` into the Euclidean space `ℝ × ℝ^{dim M - 1}`. In that chart `(t, x)`
is a birth–death point in the Euclidean sense
(`TauCeti.HasBirthDeathCriticalPointsOn.exists_ker_eq_span_singleton_and_mul_ne_zero`).

## Main results

* `TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart`: Cerf's normal
  form chart at a degenerate critical point of a family with only birth–death degeneracies on a
  manifold.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
-/

public section

open Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {f : ℝ → M → ℝ} {t : ℝ} {x : M}

/-- **Lifting a normal-form chart to `ℝ × M`.** Let `Ψ₀` be a chart of `ℝ × E` around
`(t, φ x)`, where `φ` is the preferred extended chart at `x`, preserving the parameter in both
directions and of class `C^n` with `C^n` inverse, in which the family `(s, y) ↦ f s (φ⁻¹ y)` is
`y³ / 3 - σ(s) y + c(s) + Q z`. Composed with the chart `(s, w) ↦ (s, φ w)` of `ℝ × M`, it is a
chart of `ℝ × M` with the same properties, in which `f` itself has this normal form. -/
private theorem exists_birthDeathPotential_chart_of_extChartAt {n : WithTop ℕ∞} [IsManifold I n M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {σ c : ℝ → ℝ} {Q : G → ℝ}
    (Ψ₀ : OpenPartialHomeomorph (ℝ × E) (ℝ × ℝ × G)) (h0 : (t, extChartAt I x x) ∈ Ψ₀.source)
    (hΨ0 : Ψ₀ (t, extChartAt I x x) = (t, 0, 0)) (hΨ1 : ∀ p ∈ Ψ₀.source, (Ψ₀ p).1 = p.1)
    (hΨsymm1 : ∀ q ∈ Ψ₀.target, (Ψ₀.symm q).1 = q.1) (hΨ : ContDiffOn ℝ n Ψ₀ Ψ₀.source)
    (hΨinv : ContDiffOn ℝ n Ψ₀.symm Ψ₀.target)
    (hΨf : ∀ p ∈ Ψ₀.source, f p.1 ((extChartAt I x).symm p.2) =
      birthDeathPotential (σ p.1) (Ψ₀ p).2.1 + c p.1 + Q (Ψ₀ p).2.2) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × M) (ℝ × ℝ × G), (t, x) ∈ Ψ.source ∧ Ψ (t, x) = (t, 0, 0) ∧
      (∀ p ∈ Ψ.source, (Ψ p).1 = p.1) ∧ (∀ q ∈ Ψ.target, (Ψ.symm q).1 = q.1) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × ℝ × G) n Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × G) (𝓘(ℝ).prod I) n Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, f p.1 p.2 = birthDeathPotential (σ p.1) (Ψ p).2.1 + c p.1 + Q (Ψ p).2.2 := by
  set φ := extChartAt I x
  -- The product chart of `ℝ × M` at `(t, x)`, read in `ℝ × E`.
  set C : OpenPartialHomeomorph (ℝ × M) (ℝ × E) :=
    (chartAt (ModelProd ℝ H) (t, x)).extendTrans (𝓘(ℝ).prod I) (Homeomorph.refl (ℝ × E))
  have hCmem : chartAt (ModelProd ℝ H) (t, x) ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod I) n (ℝ × M) :=
    IsManifold.chart_mem_maximalAtlas (t, x)
  have hCapp (p : ℝ × M) : C p = (p.1, φ p.2) := by
    rw [OpenPartialHomeomorph.coe_extendTrans_refl, ← extChartAt]
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, id_eq, φ]
  have hCsymm (q : ℝ × E) : C.symm q = (q.1, φ.symm q.2) := by
    rw [OpenPartialHomeomorph.coe_extendTrans_refl_symm, ← extChartAt]
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
      PartialEquiv.prod_coe, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, φ]
  have hCsrc : C.source = univ ×ˢ (chartAt H x).source := by
    simp [C, mfld_simps]
  have hsrc : (C.trans Ψ₀).source = C.source ∩ C ⁻¹' Ψ₀.source := C.trans_source Ψ₀
  have htgt : (C.trans Ψ₀).target = Ψ₀.target ∩ Ψ₀.symm ⁻¹' C.target := C.trans_target Ψ₀
  refine ⟨C.trans Ψ₀, hsrc ▸ ⟨hCsrc ▸ ⟨mem_univ t, mem_chart_source H x⟩, by
    rwa [mem_preimage, hCapp]⟩, ?_, fun p hp ↦ ?_, fun q hq ↦ ?_, ?_, ?_, fun p hp ↦ ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hCapp, hΨ0]
  · rw [hsrc] at hp
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hΨ1 _ hp.2, hCapp]
  · rw [htgt] at hq
    rw [OpenPartialHomeomorph.coe_trans_symm, comp_apply, hCsymm, hΨsymm1 _ hq.1]
  · rw [OpenPartialHomeomorph.coe_trans, hsrc]
    exact hΨ.contMDiffOn.comp (((chartAt (ModelProd ℝ H) (t, x)).contMDiffOn_extendTrans hCmem
      contDiffOn_id).mono inter_subset_left) fun p hp ↦ hp.2
  · rw [OpenPartialHomeomorph.coe_trans_symm, htgt]
    exact ((chartAt (ModelProd ℝ H) (t, x)).contMDiffOn_extendTrans_symm hCmem
      contDiffOn_id).comp (hΨinv.contMDiffOn.mono inter_subset_left) fun q hq ↦ hq.2
  · -- Read `f` through `φ`, where `Ψ₀` puts it in normal form.
    rw [hsrc, hCsrc] at hp
    have hnf := hΨf (C p) hp.2
    simp only [hCapp] at hnf
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hCapp]
    rwa [φ.left_inv (by simpa [φ] using hp.1.2)] at hnf

/-- **Cerf's normal form of a birth–death point on a manifold.** Let `f t : M → ℝ` be a
one-parameter family of functions on a boundaryless finite-dimensional `C^{k + 1}` manifold `M`,
jointly of class `C^{2k + 15}` at `(t, x)`, with only birth–death degeneracies at `(t, x)`, and let
`x` be a degenerate critical point of `f t`.

Then there are a chart `Ψ` of `ℝ × M` around `(t, x)` preserving the parameter in both directions,
of class `C^{k + 1}` with `C^{k + 1}` inverse and sending `(t, x)` to `(t, 0)`, and functions
`σ`, `c` of class `C^{k + 1}` with `σ(t) = 0` and `σ'(t) ≠ 0`, in which, writing
`Ψ (s, w) = (s, (y, z))` with `(y, z)` in the `L²` product `ℝ × ℝ^{dim M - 1}`,

`f s w = y³ / 3 - σ(s) y + c(s) - Σ_{i < λ} zᵢ² + Σ_{i ≥ λ} zᵢ²`,

where `λ` is the Morse index of `f t` at `x`. -/
theorem HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart
    [FiniteDimensional ℝ E] {k : ℕ} [IsManifold I (k + 1 : ℕ) M]
    (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (2 * k + 15 : ℕ) (uncurry f) (t, x))
    (hc : x ∈ criticalPoints I (f t)) (hdeg : ¬ IsManifoldNondegenerateCriticalPoint I (f t) x) :
    ∃ (σ c : ℝ → ℝ) (Ψ : OpenPartialHomeomorph (ℝ × M)
        (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))),
      ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧ deriv σ t ≠ 0 ∧
      (t, x) ∈ Ψ.source ∧ Ψ (t, x) = (t, 0) ∧ (∀ p ∈ Ψ.source, (Ψ p).1 = p.1) ∧
      (∀ q ∈ Ψ.target, (Ψ.symm q).1 = q.1) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (k + 1 : ℕ) Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (𝓘(ℝ).prod I) (k + 1 : ℕ) Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, f p.1 p.2 = birthDeathPotential (σ p.1) (Ψ p).2.fst + c p.1 +
        ∑ i, (if i.val < manifoldMorseIndex I (f t) x then -1 else 1) * (Ψ p).2.snd i ^ 2 := by
  set φ := extChartAt I x
  -- The family read in the preferred extended chart at `x` has a birth–death point at
  -- `(t, φ x)`.
  have hg : ContDiffAt ℝ (2 * k + 15 : ℕ) (uncurry fun s y ↦ f s (φ.symm y)) (t, φ x) := by
    have h' := contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 hf
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
      PartialEquiv.refl_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq] at h'
    exact h'
  have hgc : fderiv ℝ (fun y ↦ f t (φ.symm y)) (φ x) = 0 :=
    mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.1 hc
  obtain ⟨v, hker, hv⟩ := HasBirthDeathCriticalPointsOn.exists_ker_eq_span_singleton_and_mul_ne_zero
    (hasManifoldBirthDeathCriticalPointsOn_singleton_iff.1 h) (hg.of_le (by norm_cast; omega))
    hgc ((isManifoldNondegenerateCriticalPoint_iff I).not.1 hdeg)
  -- Cerf's normal form of the family read in `φ`, lifted to `ℝ × M`.
  obtain ⟨σ, c, Ψ₀, hσ, hc', hσ0, hσd, h0, hΨ0, hΨ1, hΨsymm1, hΨ, hΨinv, hΨf⟩ :=
    TauCeti.exists_birthDeathPotential_chart hg hgc hker hv
  have hidx : morseIndex (fun y ↦ f t (φ.symm y)) (φ x) = manifoldMorseIndex I (f t) x :=
    manifoldMorseIndex_def.symm
  rw [hidx] at hΨf
  obtain ⟨Ψc, htx, hΨt, hΨc1, -, hΨc, hΨcinv, hΨcf⟩ :=
    exists_birthDeathPotential_chart_of_extChartAt
      (Q := fun z : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) ↦
        ∑ i, (if i.val < manifoldMorseIndex I (f t) x then -1 else 1) * z i ^ 2)
      Ψ₀ h0 hΨ0 hΨ1 hΨsymm1 hΨ hΨinv hΨf
  -- Give the coordinates `(y, z)` of the chart the `L²` metric.
  set G := EuclideanSpace ℝ (Fin (finrank ℝ E - 1))
  set L : (ℝ × ℝ × G) ≃L[ℝ] ℝ × WithLp 2 (ℝ × G) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ G).symm
  set Ψ := Ψc.transHomeomorph L.toHomeomorph
  have hΨapp (p : ℝ × M) : Ψ p = ((Ψc p).1, WithLp.toLp 2 (Ψc p).2) := by simp [Ψ, L]
  have hΨ1' : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1 := fun p hp ↦ by
    rw [hΨapp]
    exact hΨc1 p hp
  refine ⟨σ, c, Ψ, hσ, hc', hσ0, left_ne_zero_of_mul hσd.ne, by simpa [Ψ] using htx,
    by rw [hΨapp, hΨt]; simp, hΨ1', fun q hq ↦ Ψ.fst_symm_of_fst_eq hΨ1' hq,
    L.contDiff.contMDiff.comp_contMDiffOn hΨc,
    hΨcinv.comp L.symm.contDiff.contMDiff.contMDiffOn fun q hq ↦ hq, fun p hp ↦ ?_⟩
  simp only [hΨapp, WithLp.toLp_fst, WithLp.toLp_snd]
  exact hΨcf p (by simpa [Ψ] using hp)

end TauCeti
