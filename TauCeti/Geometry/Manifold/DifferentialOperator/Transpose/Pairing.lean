/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Transposes of differential operators between vector bundles

Let `M` be a σ-compact Hausdorff manifold without boundary, modelled on a finite-dimensional real
normed space, and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets. Let `E`, `F`, `E'` and `F'`
be smooth complex vector bundles of finite rank over `M`, with fibrewise complex-bilinear pairings
`βE x : E x × E' x → ℂ` and `βF x : F x × F' x → ℂ`, smooth on smooth sections, `βE` being a
perfect pairing at every point (`LinearMap.IsPerfPair`). For the evaluation pairings of `E` and
`F` with their dual bundles, an operator `Q : Γ(F') → Γ(E')` with

`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'` one of which has compact support is the usual
transpose `Γ(F*) → Γ(E*)` of `P : Γ(E) → Γ(F)`, through which `P` acts on distributional sections
of `E`.

This file shows that every complex differential operator `P : Γ(E) → Γ(F)` of order at most `m`,
in Grothendieck's sense for commutators with multiplication by complex-valued smooth functions,
has such a transpose, which is again a complex differential operator of order at most `m`
(`TauCeti.exists_mem_differentialOperators_forall_integral_pairing_eq`), and that the transpose
is unique (`TauCeti.eq_of_forall_integral_pairing_eq`). No compactness of `M` and no metric is
assumed. On a compact manifold, transposes of classical pseudodifferential operators between
bundles were constructed in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_eq`; here `M` may be
noncompact and the transpose of a differential operator is a differential operator. More generally,
an operator that transposes a differential operator of order at most `m` and does not enlarge
supports is a differential operator of order at most `m`
(`TauCeti.mem_differentialOperators_of_forall_integral_pairing_eq`).

## The argument

The transpose is built globally, without local frames or partitions of unity. For smooth sections
`s` of `E` and `t` of `F'`, the scalar operator `g ↦ βF (P (g s)) t` on the complex-valued smooth
functions is a complex differential operator of order at most `m`. Its real and imaginary parts on
real-valued functions are real differential operators
(`TauCeti.re_comp_restrictScalars_comp_ofReal_mem_differentialOperators`), which have formal
transposes for `μ` (`LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity`).
Applying these to the constant function `1` gives a smooth function `T t s` with

`∫ βF (P (g s)) t dμ = ∫ g · T t s dμ`

for every compactly supported `g`. By the fundamental lemma of the calculus of variations, `T t s`
is linear over the smooth functions in `s`, so its value at `x` depends only on `s x`: it is a
smooth field of functionals on `E`, which the perfect pairing `βE` represents by a smooth section
`Q t` of `E'`, `βE (s x) (Q t x) = T t s x`. Dual frames of `βE` over compact sets
(`IsCompact.exists_sum_pairing_smul_eq`) expand a compactly supported `u` as `∑ₖ cₖ rₖ`, which
gives the transpose identity. The order of `Q` follows as for formal adjoints: the transpose of a
commutator `[P, a]` is `-[Q, a]`, and transposes are unique.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.1 (transposes of differential operators) and §6.3 (distributions on
  manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 after
  Definition 18.1.20 (operators between sections of vector bundles and their transposes).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity EM μ)

/-! ### Complex-valued functions -/

section Scalar

section FundamentalLemma

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  [IsFiniteMeasureOnCompacts μ] in
/-- **The fundamental lemma, locally.** If `∫ g h dμ = 0` for every compactly supported smooth
complex-valued function `g` supported in an open set `U`, then `h` vanishes on `U`. -/
private theorem apply_eq_zero_of_forall_integral_mul_eq_zero
    {h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} {U : Set M} (hU : IsOpen U)
    (H : ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x * h x ∂μ = 0) {x : M} (hx : x ∈ U) : h x = 0 := by
  -- Cut `h` off by a bump function `ρ` at `x` supported in `U`; then `ρ h` vanishes.
  obtain ⟨ρ, -, hρU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, EM)) x).mem_iff.1 (hU.mem_nhds hx)
  have hρ : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ ρ := ρ.contMDiff
  have hcont : Continuous fun y ↦ (ρ y : ℂ) * h y :=
    (Complex.continuous_ofReal.comp hρ.continuous).mul h.contMDiff.continuous
  have hae : ∀ᵐ y ∂μ, (ρ y : ℂ) * h y = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, EM) hcont.locallyIntegrable
      fun φ hφ hφc ↦ ?_
    set φρ : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ := ⟨φ * ⇑ρ, hφ.mul hρ⟩
    have hφρ : ⇑(ContMDiffMap.ofReal φρ) = fun y ↦ ((φ y * ρ y : ℝ) : ℂ) :=
      funext fun y ↦ ContMDiffMap.ofReal_apply φρ y
    have hg := H (ContMDiffMap.ofReal φρ)
      (by rw [hφρ]; exact (hφc.mul_right (f' := ⇑ρ)).comp_left Complex.ofReal_zero)
      (by
        rw [hφρ]
        exact (tsupport_comp_subset Complex.ofReal_zero (φ * ⇑ρ)).trans
          (tsupport_mul_subset_right.trans hρU))
    rw [hφρ] at hg
    simpa [Complex.real_smul, mul_assoc] using hg
  simpa [ρ.eq_one] using congr_fun ((hcont.ae_eq_iff_eq μ continuous_const).1 hae) x

omit [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure] in
/-- **The fundamental lemma.** A smooth complex-valued function `h` is determined by the integrals
`∫ g h dμ` against the compactly supported smooth functions `g`. -/
private theorem eq_of_forall_integral_mul_eq {h₁ h₂ : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (H : ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, g x * h₁ x ∂μ = ∫ x, g x * h₂ x ∂μ) : h₁ = h₂ := by
  ext x
  refine sub_eq_zero.1 (apply_eq_zero_of_forall_integral_mul_eq_zero (μ := μ) (h := h₁ - h₂)
    isOpen_univ (fun g hg _ ↦ ?_) (mem_univ x))
  have hint (h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) : Integrable (fun y ↦ g y * h y) μ :=
    (g.contMDiff.continuous.mul h.contMDiff.continuous).integrable_of_hasCompactSupport
      hg.mul_right
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, mul_sub]
  rw [integral_sub (hint _) (hint _), H g hg, sub_self]

end FundamentalLemma

omit [FiniteDimensional ℝ EM] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- If `∫ D u dμ = ∫ u h dμ` for the compactly supported real-valued `u`, then
`∫ D g dμ = ∫ g h dμ` for the compactly supported complex-valued `g`, since `D` is complex-linear
and `g = Re g + i Im g`. -/
private theorem forall_integral_apply_eq_of_forall_ofReal
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hreal : ∀ u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯, HasCompactSupport u →
      ∫ x, D (ContMDiffMap.ofReal u) x ∂μ = ∫ x, (u x : ℂ) * h x ∂μ)
    (hDint : ∀ u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯, HasCompactSupport u →
      Integrable (fun x ↦ D (ContMDiffMap.ofReal u) x) μ)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, D g x ∂μ = ∫ x, g x * h x ∂μ := by
  have hre : HasCompactSupport g.re :=
    hg.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have him : HasCompactSupport g.im :=
    hg.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have huh {u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯} (hu : HasCompactSupport u) :
      Integrable (fun x ↦ (u x : ℂ) * h x) μ :=
    ((Complex.continuous_ofReal.comp u.contMDiff.continuous).mul
      h.contMDiff.continuous).integrable_of_hasCompactSupport
      (hu.comp_left Complex.ofReal_zero).mul_right
  have hsplit : D g = D (ContMDiffMap.ofReal g.re) + Complex.I • D (ContMDiffMap.ofReal g.im) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    rw [map_add, map_smul]
  have hg' (x : M) : g x * h x = (g.re x : ℂ) * h x + Complex.I * ((g.im x : ℂ) * h x) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
      ContMDiffMap.ofReal_apply]
    ring
  rw [hsplit]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply, hg']
  rw [integral_add (hDint _ hre) ((hDint _ him).const_mul _), integral_add (huh hre)
    ((huh him).const_mul _), integral_const_mul, integral_const_mul, hreal _ hre, hreal _ him]

omit [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  [SigmaCompactSpace M] in
/-- On real-valued functions, let `D u = A u + i B u` for real differential operators `A` and `B`
with formal transposes `A'` and `B'`. Then `∫ D u dμ = ∫ u (A' 1 + i B' 1) dμ` for compactly
supported `u`, and `D u` is integrable. -/
private theorem integral_apply_ofReal_eq {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {A B A' B' : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, EM), M; ℝ⟯}
    (hDu : ∀ u x, D (ContMDiffMap.ofReal u) x = (A u x : ℂ) + (B u x : ℂ) * Complex.I)
    (hA : A ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯
      C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ m)
    (hB : B ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯
      C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ m)
    (hA' : A.IsFormalTranspose A' μ) (hB' : B.IsFormalTranspose B' μ)
    {u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯} (hu : HasCompactSupport u) :
    ∫ x, D (ContMDiffMap.ofReal u) x ∂μ =
        ∫ x, (u x : ℂ) * ((A' 1 x : ℂ) + (B' 1 x : ℂ) * Complex.I) ∂μ ∧
      Integrable (fun x ↦ D (ContMDiffMap.ofReal u) x) μ := by
  have hAu : Integrable (A u) μ := (A u).contMDiff.continuous.integrable_of_hasCompactSupport
    (hu.mono' ((subset_tsupport _).trans (tsupport_differentialOperators_apply_subset hA u)))
  have hBu : Integrable (B u) μ := (B u).contMDiff.continuous.integrable_of_hasCompactSupport
    (hu.mono' ((subset_tsupport _).trans (tsupport_differentialOperators_apply_subset hB u)))
  have hint (a : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) : Integrable (fun x ↦ u x * a x) μ :=
    (u.contMDiff.continuous.mul a.contMDiff.continuous).integrable_of_hasCompactSupport
      hu.mul_right
  have e₁ : ∫ x, A u x ∂μ = ∫ x, u x * A' 1 x ∂μ := by
    simpa using hA'.integral_mul_eq (f := u) (g := 1) (.inl hu)
  have e₂ : ∫ x, B u x ∂μ = ∫ x, u x * B' 1 x ∂μ := by
    simpa using hB'.integral_mul_eq (f := u) (g := 1) (.inl hu)
  simp_rw [hDu]
  refine ⟨?_, hAu.ofReal.add (hBu.ofReal.mul_const _)⟩
  calc ∫ x, ((A u x : ℂ) + (B u x : ℂ) * Complex.I) ∂μ
      = ((∫ x, A u x ∂μ : ℝ) : ℂ) + ((∫ x, B u x ∂μ : ℝ) : ℂ) * Complex.I := by
        rw [integral_add hAu.ofReal (hBu.ofReal.mul_const _), integral_mul_const,
          integral_complex_ofReal, integral_complex_ofReal]
    _ = ((∫ x, u x * A' 1 x ∂μ : ℝ) : ℂ) + ((∫ x, u x * B' 1 x ∂μ : ℝ) : ℂ) * Complex.I := by
        rw [e₁, e₂]
    _ = _ := by
        rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
          ← integral_add (hint _).ofReal ((hint _).ofReal.mul_const _)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        push_cast
        ring

include hμ

/-- **Integrals of complex differential operators.** For a complex differential operator `D` of
order at most `m` on the complex-valued smooth functions there is a smooth function `h` with
`∫ D g dμ = ∫ g h dμ` for every compactly supported `g`: if `A` and `B` are the real and imaginary
parts of `D` on real-valued functions, `h = Aᵗ 1 + i Bᵗ 1` for their formal transposes. -/
private theorem exists_forall_integral_apply_eq {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ m) :
    ∃ h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯,
      HasCompactSupport g → ∫ x, D g x ∂μ = ∫ x, g x * h x ∂μ := by
  have hA := re_comp_restrictScalars_comp_ofReal_mem_differentialOperators hD
  have hB := im_comp_restrictScalars_comp_ofReal_mem_differentialOperators hD
  have hA' := LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hA
  have hB' := LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hB
  set A' :=
    (ContMDiffMap.re ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap).formalTranspose μ
  set B' :=
    (ContMDiffMap.im ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap).formalTranspose μ
  have hDu (u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) (x : M) : D (ContMDiffMap.ofReal u) x =
      ((ContMDiffMap.re ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap) u x : ℂ) +
        ((ContMDiffMap.im ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap) u x : ℂ) *
          Complex.I := by
    simp [Complex.re_add_im]
  have hh (x : M) : (ContMDiffMap.ofReal (A' 1) + Complex.I • ContMDiffMap.ofReal (B' 1)) x =
      (A' 1 x : ℂ) + (B' 1 x : ℂ) * Complex.I := by
    simp [mul_comm]
  refine ⟨ContMDiffMap.ofReal (A' 1) + Complex.I • ContMDiffMap.ofReal (B' 1), fun g hg ↦
    forall_integral_apply_eq_of_forall_ofReal (fun u hu ↦ ?_)
      (fun u hu ↦ (integral_apply_ofReal_eq hDu hA hB hA' hB' hu).2) hg⟩
  simp_rw [hh]
  exact (integral_apply_ofReal_eq hDu hA hB hA' hB' hu).1

end Scalar

/-! ### Transposes between bundles -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  {hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x)}
  {βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ}
  {hβF : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
    ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x)}
  {P : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯} {m : ℕ}

/-! #### Supports -/

section Support

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [MeasureSpace EM]
  [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A complex differential operator between sections vanishes off the closed support of its
input. -/
private theorem apply_eq_zero_of_notMem_tsupport
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {x : M} (hx : x ∉ s.tsupport) :
    P s x = 0 :=
  complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq hP
    (eventually_of_mem ((ContMDiffSection.isClosed_tsupport s).isOpen_compl.mem_nhds hx)
      fun _ hy ↦ s.eq_zero_of_notMem_tsupport hy)

end Support

/-! #### The scalar operators `g ↦ βF (P (g s)) t` -/

section Coeff

/-- Reading `P` along a section `s` of `E` and pairing with a section `t` of `F'`:
the operator `g ↦ βF (P (g s)) t` on the complex-valued smooth functions. -/
private def pairingCoeff (βF : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ)
    (hβF : ∀ (s : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
      ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ fun x ↦ βF x (s x) (s' x))
    (P : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  sectionPairing βF hβF t ∘ₗ P ∘ₗ
    (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ s).restrictScalars
      ℂ

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
private theorem pairingCoeff_apply (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    pairingCoeff βF hβF P s t g x = βF x (P (g • s) x) (t x) := by
  simp [pairingCoeff]

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
/-- The operators `g ↦ βF (P (g s)) t` have order at most `m`. -/
private theorem pairingCoeff_mem
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    pairingCoeff βF hβF P s t ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ m := by
  have h₁ : sectionPairing βF hβF t ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ 0 :=
    mem_differentialOperators_zero_iff.2 fun f r ↦ by
      rw [sectionPairing_smul_function, smul_eq_mul]
  simpa [pairingCoeff] using comp_mem_differentialOperators h₁
    (comp_mem_differentialOperators hP (LinearMap.restrictScalars_mem_differentialOperators_zero
      (R := ℂ) (LinearMap.toSpanSingleton _ _ s)))

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `βF (P (g s)) t` vanishes off the closed support of `g`. -/
private theorem pairingCoeff_apply_eq_zero_of_notMem_tsupport
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} (hx : x ∉ tsupport g) :
    pairingCoeff βF hβF P s t g x = 0 := by
  rw [pairingCoeff_apply, apply_eq_zero_of_notMem_tsupport hP fun h ↦ hx
    ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g s h).1), map_zero,
    LinearMap.zero_apply]

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
/-- The operators `g ↦ βF (P (g s)) t` are integrable on compactly supported `g`. -/
private theorem integrable_pairingCoeff
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    Integrable (fun x ↦ pairingCoeff βF hβF P s t g x) μ :=
  (pairingCoeff βF hβF P s t g).contMDiff.continuous.integrable_of_hasCompactSupport
    (hg.mono' fun _ hx ↦ by_contra fun h ↦
      hx (pairingCoeff_apply_eq_zero_of_notMem_tsupport hP s t h))

omit [FiniteDimensional ℝ EM] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The product of a compactly supported smooth function with a smooth function is integrable. -/
private theorem integrable_mul_of_hasCompactSupport {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : HasCompactSupport g) (h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Integrable (fun x ↦ g x * h x) μ :=
  (g.contMDiff.continuous.mul h.contMDiff.continuous).integrable_of_hasCompactSupport hg.mul_right

end Coeff

/-! #### The transposed coefficients -/

section TransposeCoeff

/-- The smooth function `T` with `∫ βF (P (g s)) t dμ = ∫ g T dμ` for all compactly supported
`g`. -/
private def transposeCoeffFun
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (exists_forall_integral_apply_eq hμ (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose

variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem integral_pairingCoeff (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  (exists_forall_integral_apply_eq hμ (pairingCoeff_mem (βF := βF) (hβF := hβF) hP s t)).choose_spec
    g hg

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T` is determined by the integrals `∫ βF (P (g s)) t dμ`. -/
private theorem eq_transposeCoeffFun {t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯} {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯}
    {h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (H : ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, pairingCoeff βF hβF P s t g x ∂μ = ∫ x, g x * h x ∂μ) :
    transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t s = h :=
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  eq_of_forall_integral_mul_eq (μ := μ) fun g hg ↦
    (integral_pairingCoeff hμ hP t s hg).symm.trans (H g hg)

/-- `T` as a complex-linear map in the section `s` of `E`. -/
private def transposeCoeff (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := transposeCoeffFun (βF := βF) (hβF := hβF) hμ hP t
  map_add' s₁ s₂ := eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) : pairingCoeff βF hβF P (s₁ + s₂) t g x =
        pairingCoeff βF hβF P s₁ t g x + pairingCoeff βF hβF P s₂ t g x := by
      simp [pairingCoeff_apply, smul_add]
    simp only [hpt, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (integrable_pairingCoeff hP s₁ t hg) (integrable_pairingCoeff hP s₂ t hg),
      integral_add (integrable_mul_of_hasCompactSupport hg _)
        (integrable_mul_of_hasCompactSupport hg _),
      integral_pairingCoeff hμ hP t s₁ hg, integral_pairingCoeff hμ hP t s₂ hg]
  map_smul' c s := eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) :
        pairingCoeff βF hβF P (c • s) t g x = c * pairingCoeff βF hβF P s t g x := by
      simp [pairingCoeff_apply, smul_comm g c s]
    simp only [hpt, ContMDiffMap.complex_smul_apply, RingHom.id_apply, mul_left_comm (g _) c]
    rw [integral_const_mul, integral_const_mul, integral_pairingCoeff hμ hP t s hg]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem integral_pairingCoeff_eq (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, pairingCoeff βF hβF P s t g x ∂μ =
      ∫ x, g x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x ∂μ :=
  integral_pairingCoeff hμ hP t s hg

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T` is linear over the smooth functions in `s`: `T (f s) = f T s`. -/
private theorem transposeCoeff_smul_function (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (f : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (f • s) =
      f * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) : pairingCoeff βF hβF P (f • s) t g x =
        pairingCoeff βF hβF P s t (g * f) x := by
      simp [pairingCoeff_apply, smul_smul]
    have hgf : HasCompactSupport ⇑(g * f) := by
      rw [ContMDiffMap.coe_mul]
      exact hg.mul_right
    simp only [hpt, ContMDiffMap.coe_mul, Pi.mul_apply, ← mul_assoc]
    simpa using integral_pairingCoeff_eq hμ hP t s hgf

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [VectorBundle ℂ W' F'] in
/-- `T` is additive in the section `t` of `F'`. -/
private theorem transposeCoeff_add_left (t₁ t₂ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (t₁ + t₂) s =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₁ s +
        transposeCoeff (βF := βF) (hβF := hβF) hμ hP t₂ s :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) : pairingCoeff βF hβF P s (t₁ + t₂) g x =
        pairingCoeff βF hβF P s t₁ g x + pairingCoeff βF hβF P s t₂ g x := by
      simp [pairingCoeff_apply]
    simp only [hpt, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (integrable_pairingCoeff hP s t₁ hg) (integrable_pairingCoeff hP s t₂ hg),
      integral_add (integrable_mul_of_hasCompactSupport hg _)
        (integrable_mul_of_hasCompactSupport hg _),
      integral_pairingCoeff_eq hμ hP t₁ s hg, integral_pairingCoeff_eq hμ hP t₂ s hg]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] in
/-- `T` is complex-homogeneous in the section `t` of `F'`. -/
private theorem transposeCoeff_smul_left (c : ℂ) (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP (c • t) s =
      c • transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s :=
  eq_transposeCoeffFun hμ hP fun g hg ↦ by
    have hpt (x : M) :
        pairingCoeff βF hβF P s (c • t) g x = c * pairingCoeff βF hβF P s t g x := by
      simp [pairingCoeff_apply]
    simp only [hpt, ContMDiffMap.complex_smul_apply, mul_left_comm (g _) c]
    rw [integral_const_mul, integral_const_mul, integral_pairingCoeff_eq hμ hP t s hg]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T t s` vanishes off the closed support of `t`. -/
private theorem transposeCoeff_apply_eq_zero_of_notMem_tsupport {t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) {x : M} (hx : x ∉ t.tsupport) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine apply_eq_zero_of_forall_integral_mul_eq_zero (μ := μ)
    (ContMDiffSection.isClosed_tsupport t).isOpen_compl (fun g hg hgt ↦ ?_) hx
  rw [← integral_pairingCoeff_eq hμ hP t s hg]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ t.tsupport
  · exact pairingCoeff_apply_eq_zero_of_notMem_tsupport hP s t fun h ↦ hgt h hy
  · simp [pairingCoeff_apply, t.eq_zero_of_notMem_tsupport hy]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [(x : M) → Module ℝ (F' x)]
  [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T t s` vanishes at every point near which `s` vanishes. -/
private theorem transposeCoeff_apply_eq_zero_of_eventuallyEq (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  -- A bump function `ρ` at `x` supported where `s = 0` has `ρ s = 0` and `ρ(x) = 1`.
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, EM)) hs).mem_iff.mp hs
  set g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨ρ, ρ.contMDiff⟩
  have hg (y : M) : g y = ρ y := ContMDiffMap.ofReal_apply _ y
  have hgs : g • s = 0 := by
    ext y
    by_cases hy : ρ y = 0
    · simp [hg, hy]
    · simp [show s y = 0 from hρ hy]
  have h0 := congrArg (· x) (transposeCoeff_smul_function (βF := βF) (hβF := hβF) hμ hP t g s)
  simpa [hgs, hg, ρ.eq_one] using h0.symm

variable (hβE) in
include hβE in
omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- `T t s x` depends only on `s x`: it vanishes when `s x = 0`. Over a compact neighbourhood of
`x`, dual frames of `βE` write `s` as `∑ₖ βE s (e k) • r k`. -/
private theorem transposeCoeff_apply_eq_zero (hβEp : ∀ x, (βE x).IsPerfPair)
    (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) {s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {x : M} (hsx : s x = 0) :
    transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace EM M
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨N, r, e, -, hre⟩ :=
    hK.exists_sum_pairing_smul_eq hβE fun x ↦ (hβEp x).bijective_left
  set c : Fin N → C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦ sectionPairing βE hβE (e k) s
  have hloc : ∀ᶠ y in 𝓝 x, (s - ∑ k, c k • r k) y = 0 := by
    filter_upwards [hKx] with y hy
    simp [c, ContMDiffSection.coe_sum, hre y hy (s y)]
  have h0 := transposeCoeff_apply_eq_zero_of_eventuallyEq (βF := βF) (hβF := hβF) hμ hP t hloc
  simp only [map_sub, map_sum, transposeCoeff_smul_function, ContMDiffMap.coe_sub,
    Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    sub_eq_zero] at h0
  simp [h0, c, hsx]

end TransposeCoeff

/-! #### Integrability of pairings -/

section Integrable

variable [OpensMeasurableSpace M]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [BorelSpace M] in
include hβE in
omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] [(x : M) → Module ℝ (E x)]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)]
  [(x : M) → Module ℝ (E' x)] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)] in
private theorem integrable_pairingE {u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} {w : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯}
    (h : IsCompact u.tsupport ∨ IsCompact w.tsupport) :
    Integrable (fun x ↦ βE x (u x) (w x)) μ := by
  refine (hβE u w).continuous.integrable_of_hasCompactSupport ?_
  rcases h with h | h
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport u) fun x hx ↦ by
      simp [u.eq_zero_of_notMem_tsupport hx]
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport w) fun x hx ↦ by
      simp [w.eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [BorelSpace M] in
include hβF in
omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] [(x : M) → Module ℝ (F x)]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F']
  [VectorBundle ℂ W' F'] in
private theorem integrable_pairingF {u : Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯} {w : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯}
    (h : IsCompact u.tsupport ∨ IsCompact w.tsupport) :
    Integrable (fun x ↦ βF x (u x) (w x)) μ := by
  refine (hβF u w).continuous.integrable_of_hasCompactSupport ?_
  rcases h with h | h
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport u) fun x hx ↦ by
      simp [u.eq_zero_of_notMem_tsupport hx]
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport w) fun x hx ↦ by
      simp [w.eq_zero_of_notMem_tsupport hx]

end Integrable

/-! #### Uniqueness -/

section Unique

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

variable (hβE) in
include hβE in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] in
/-- **The fundamental lemma for pairings.** If the pairing `βE` is nondegenerate in its second
argument, a smooth section `w` of `E'` with `∫ βE u w dμ = 0` for every compactly supported smooth
section `u` of `E` vanishes. -/
theorem eq_zero_of_forall_integral_pairing_eq_zero
    (hβE' : ∀ x, Function.Injective (βE x).flip) {w : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯}
    (h : ∀ u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯, IsCompact u.tsupport → ∫ x, βE x (u x) (w x) ∂μ = 0) :
    w = 0 := by
  -- The function `βE s w` vanishes for every smooth section `s`: its integral against every
  -- compactly supported `g` is that of `βE (g s) w`.
  have hk (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) : sectionPairing βE hβE w s = 0 :=
    eq_of_forall_integral_mul_eq (μ := μ) fun g hg ↦ by
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, integral_zero]
      rw [← h (g • s)
        (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hg
          s)]
      simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  refine ContMDiffSection.ext fun x ↦ hβE' x (LinearMap.ext fun y ↦ ?_)
  obtain ⟨s, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, EM)) (n := ∞) (F := V) (V := E) x y univ_mem
  simpa [hs] using congrArg (· x) (hk s)

variable (hβE) in
include hβE in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure] in
/-- **Transposes are unique.** If the pairing `βE` is nondegenerate in its second argument, an
operator `Q : Γ(F') → Γ(E')` is determined by the integrals `∫ βE u (Q v) dμ` over compactly
supported smooth sections `u` of `E`. In particular an operator `P : Γ(E) → Γ(F)` has at most one
transpose. -/
theorem eq_of_forall_integral_pairing_eq [OpensMeasurableSpace M]
    (hβE' : ∀ x, Function.Injective (βE x).flip)
    {Q₁ Q₂ : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯}
    (h : ∀ (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯), IsCompact u.tsupport →
      ∫ x, βE x (u x) (Q₁ v x) ∂μ = ∫ x, βE x (u x) (Q₂ v x) ∂μ) :
    Q₁ = Q₂ :=
  LinearMap.ext fun v ↦ sub_eq_zero.1 <|
    eq_zero_of_forall_integral_pairing_eq_zero (μ := μ) hβE hβE'
    fun u hu ↦ by
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, map_sub]
      rw [integral_sub (integrable_pairingE (hβE := hβE) (.inl hu))
        (integrable_pairingE (hβE := hβE) (.inl hu)), h u v hu, sub_self]

end Unique

/-! #### The order of a transpose -/

section Order

variable [OpensMeasurableSpace M]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [BorelSpace M] in
include hβE hβF in
omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)] in
/-- **The transpose of a commutator.** If `Q` is a transpose of `P` and neither enlarges supports,
then `-[Q, a]` is a transpose of the commutator `[P, a]` with multiplication by `a`. -/
private theorem integral_pairing_smulCommutator
    {Q : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯}
    (hPs : ∀ u, (P u).tsupport ⊆ u.tsupport) (hQs : ∀ v, (Q v).tsupport ⊆ v.tsupport)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
      IsCompact u.tsupport ∨ IsCompact v.tsupport →
        ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (a : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    ∫ x, βF x (smulCommutator ℂ a P u x) (v x) ∂μ =
      ∫ x, βE x (u x) ((-smulCommutator ℂ a Q) v x) ∂μ := by
  have hau : IsCompact u.tsupport → IsCompact (a • u).tsupport := fun h ↦
    h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra a u).trans
        inter_subset_right)
  have hav : IsCompact v.tsupport → IsCompact (a • v).tsupport := fun h ↦
    h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra a v).trans
        inter_subset_right)
  have hcPu {r : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} : IsCompact r.tsupport → IsCompact (P r).tsupport :=
    fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hPs r)
  have hcQv {r : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯} : IsCompact r.tsupport → IsCompact (Q r).tsupport :=
    fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hQs r)
  have h₁ (x : M) : βF x (smulCommutator ℂ a P u x) (v x) =
      βF x (P (a • u) x) (v x) - βF x (P u x) ((a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  have h₂ (x : M) : βE x (u x) ((-smulCommutator ℂ a Q) v x) =
      βE x ((a • u) x) (Q v x) - βE x (u x) (Q (a • v) x) := by
    simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  simp only [h₁, h₂]
  rw [integral_sub (integrable_pairingF (hβF := hβF) (huv.imp (hcPu ∘ hau) id))
      (integrable_pairingF (hβF := hβF) (huv.imp hcPu hav)),
    integral_sub (integrable_pairingE (hβE := hβE) (huv.imp hau hcQv))
      (integrable_pairingE (hβE := hβE) (huv.imp id (hcQv ∘ hav))),
    hPQ _ _ (huv.imp hau id), hPQ _ _ (huv.imp id hav)]

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [OpensMeasurableSpace M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, EM)] in
/-- A complex differential operator between sections does not enlarge supports. -/
private theorem tsupport_apply_subset
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) : (P u).tsupport ⊆ u.tsupport :=
  (ContMDiffSection.tsupport_subset_iff (ContMDiffSection.isClosed_tsupport u)).2 fun _ hx ↦
    apply_eq_zero_of_notMem_tsupport hP hx

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

variable (hβE hβF) in
include hβE hβF in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, EM)]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure] in
/-- **The order of a transpose.** If `P : Γ(E) → Γ(F)` is a complex differential operator of order
at most `m` and `Q : Γ(F') → Γ(E')` is a transpose of `P` that does not enlarge supports, then `Q`
is a complex differential operator of order at most `m`. -/
theorem mem_differentialOperators_of_forall_integral_pairing_eq
    (hβE' : ∀ x, Function.Injective (βE x).flip)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m)
    {Q : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯}
    (hQs : ∀ v, (Q v).tsupport ⊆ v.tsupport)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
      IsCompact u.tsupport ∨ IsCompact v.tsupport →
        ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ) :
    Q ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
      Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m := by
  induction m generalizing P Q with
  | zero =>
    -- The commutators `[P, a]` vanish, so the commutators `-[Q, a]`, their transposes, vanish.
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun a ↦ neg_eq_zero.1 ?_
    refine eq_of_forall_integral_pairing_eq (μ := μ) hβE hβE' (Q₂ := 0) fun u v hu ↦ ?_
    rw [← integral_pairing_smulCommutator (hβE := hβE) (hβF := hβF) (tsupport_apply_subset hP)
      hQs hPQ a u v (.inl hu), smulCommutator_eq_zero_of_mem_differentialOperators_zero hP a]
    simp
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun a ↦ ?_
    have hQa : ∀ v, ((-smulCommutator ℂ a Q) v).tsupport ⊆ v.tsupport := fun v ↦
      (ContMDiffSection.tsupport_subset_iff (ContMDiffSection.isClosed_tsupport v)).2
        fun x hx ↦ by
          have h₁ : Q (a • v) x = 0 := (Q (a • v)).eq_zero_of_notMem_tsupport fun h ↦
            hx (((hQs _).trans (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra
              a v)) h).2
          have h₂ : Q v x = 0 := (Q v).eq_zero_of_notMem_tsupport fun h ↦ hx (hQs v h)
          simp [h₁, h₂, ContMDiffSection.smul_apply_of_normedAlgebra]
    simpa using neg_mem <| ih (smulCommutator_mem_differentialOperators hP a) hQa
      (integral_pairing_smulCommutator (hβE := hβE) (hβF := hβF) (tsupport_apply_subset hP) hQs
        hPQ a)

end Order

/-! #### Construction of the transpose -/

section Construct

variable (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
  Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) (hβEp : ∀ x, (βE x).IsPerfPair)

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- A smooth section of `E` through a given vector `y ∈ E x`. -/
private def sectionThrough (x : M) (y : E x) : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯ :=
  (ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := 𝓘(ℝ, EM)) (n := ∞) (F := V)
    (V := E) x y univ_mem).choose

omit [FiniteDimensional ℂ V] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [(x : M) → Module ℂ (E x)] [VectorBundle ℂ V E] in
private theorem sectionThrough_apply (x : M) (y : E x) :
    sectionThrough (EM := EM) (V := V) x y x = y :=
  (ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset (I := 𝓘(ℝ, EM)) (n := ∞) (F := V)
    (V := E) x y univ_mem).choose_spec.1

/-- The functional `y ↦ T t s x` on `E x`, for any smooth section `s` through `y`. -/
private def transposeFunctional (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M) : E x →ₗ[ℂ] ℂ where
  toFun y := transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x
  map_add' y₁ y₂ := by
    have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
      (s := sectionThrough x (y₁ + y₂) - (sectionThrough x y₁ + sectionThrough x y₂)) (x := x)
      (by simp [sectionThrough_apply])
    simpa [sub_eq_zero] using h
  map_smul' c y := by
    have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
      (s := sectionThrough x (c • y) - c • sectionThrough x y) (x := x)
      (by simp [sectionThrough_apply])
    simpa [sub_eq_zero] using h

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem transposeFunctional_def (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M) (y : E x) :
    transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x y =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x :=
  (rfl)

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem transposeFunctional_apply (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (x : M) :
    transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x (s x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  have h := transposeCoeff_apply_eq_zero (hβE := hβE) (hβF := hβF) (hμ := hμ) (hP := hP) hβEp t
    (s := sectionThrough x (s x) - s) (x := x) (by simp [sectionThrough_apply])
  simpa [sub_eq_zero, transposeFunctional_def] using h

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
/-- The perfect pairing `βE` represents the field `transposeFunctional t` by a smooth section of
`E'`. -/
private theorem exists_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    ∃ q : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯, ∀ x, (βE x).flip (q x) =
      transposeFunctional (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x :=
  exists_section_forall_pairing_eq (β := fun x ↦ (βE x).flip)
    (fun (s' : Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) ↦ by
      simpa only [LinearMap.flip_apply] using hβE s s')
    (fun x ↦ (hβEp x).bijective_right) _ fun s ↦
      (transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s).contMDiff.congr fun x ↦
        transposeFunctional_apply hμ hP hβEp t s x

omit [(x : M) → Module ℝ (F' x)] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F'] in
private theorem pairing_choose_exists_transposeSection (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (x : M)
    (y : E x) :
    βE x y ((exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (sectionThrough x y) x := by
  simpa [transposeFunctional_def] using congrArg (· y)
    ((exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose_spec x)

/-- The transpose of `P`. -/
private def transposeOp : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ where
  toFun t := (exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).choose
  map_add' t₁ t₂ := ContMDiffSection.ext fun x ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [pairing_choose_exists_transposeSection, transposeCoeff_add_left]
  map_smul' c t := ContMDiffSection.ext fun x ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [pairing_choose_exists_transposeSection, transposeCoeff_smul_left]

/-- `βE (s x) (Q t x) = T t s x`. -/
private theorem pairing_transposeOp (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (s : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (x : M) :
    βE x (s x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) =
      transposeCoeff (βF := βF) (hβF := hβF) hμ hP t s x := by
  rw [← transposeFunctional_apply (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t s x]
  exact pairing_choose_exists_transposeSection (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x
    (s x)

/-- The transpose does not enlarge supports. -/
private theorem tsupport_transposeOp_subset (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) :
    (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t).tsupport ⊆ t.tsupport :=
  (ContMDiffSection.tsupport_subset_iff (ContMDiffSection.isClosed_tsupport t)).2 fun x hx ↦
    (hβEp x).bijective_right.injective <| LinearMap.ext fun y ↦ by
      simp [transposeOp, pairing_choose_exists_transposeSection,
        transposeCoeff_apply_eq_zero_of_notMem_tsupport hμ hP _ hx]

/-- The transpose identity when `u` has compact support: dual frames of `βE` over the support of
`u` write `u = ∑ₖ cₖ rₖ`, and `∫ βF (P (cₖ rₖ)) t dμ = ∫ cₖ T t rₖ dμ`. -/
private theorem integral_pairing_transposeOp_of_isCompact (t : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯)
    {u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯} (hu : IsCompact u.tsupport) :
    ∫ x, βF x (P u x) (t x) ∂μ =
      ∫ x, βE x (u x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) ∂μ := by
  obtain ⟨N, r, e, -, hre⟩ := hu.exists_sum_pairing_smul_eq hβE fun x ↦ (hβEp x).bijective_left
  set c : Fin N → C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦ sectionPairing βE hβE (e k) u
  have hc (k : Fin N) : HasCompactSupport (c k) :=
    HasCompactSupport.intro' hu (ContMDiffSection.isClosed_tsupport u) fun x hx ↦ by
      simp [c, u.eq_zero_of_notMem_tsupport hx]
  have hu_eq : u = ∑ k, c k • r k := ContMDiffSection.ext fun x ↦ by
    by_cases hx : x ∈ u.tsupport
    · simpa [c, ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra] using
        (hre x hx (u x)).symm
    · simp [c, ContMDiffSection.coe_sum, u.eq_zero_of_notMem_tsupport hx]
  have hl (x : M) : βF x (P u x) (t x) = ∑ k, pairingCoeff βF hβF P (r k) t (c k) x := by
    conv_lhs => rw [hu_eq]
    simp [pairingCoeff_apply, ContMDiffSection.coe_sum]
  have hr (x : M) :
      βE x (u x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp t x) =
        ∑ k, c k x * transposeCoeff (βF := βF) (hβF := hβF) hμ hP t (r k) x := by
    conv_lhs => rw [hu_eq]
    simp [ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra,
      pairing_transposeOp]
  simp only [hl, hr]
  rw [integral_finsetSum _ fun k _ ↦ integrable_pairingCoeff hP (r k) t (hc k),
    integral_finsetSum _ fun k _ ↦ integrable_mul_of_hasCompactSupport (hc k) _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_pairingCoeff_eq hμ hP t (r k) (hc k)

/-- **The transpose identity.** `∫ βF (P u) v dμ = ∫ βE u (Q v) dμ` whenever `u` or `v` has compact
support. When `v` has compact support, cut `u` off by a compactly supported function equal to `1`
near the support of `v`. -/
private theorem integral_pairing_transposeOp (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯) (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    ∫ x, βF x (P u x) (v x) ∂μ =
      ∫ x, βE x (u x) (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp v x) ∂μ := by
  rcases huv with hu | hv
  · exact integral_pairing_transposeOp_of_isCompact hμ hP hβEp v hu
  obtain ⟨χ, hχ, hχ1, hχc, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset (I := 𝓘(ℝ, EM)) hv isOpen_univ
      (subset_univ _)
  set g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.ofReal ⟨χ, hχ⟩
  have hg (y : M) : g y = χ y := ContMDiffMap.ofReal_apply _ y
  have hgc : HasCompactSupport g := by
    rw [show ⇑g = fun y ↦ (χ y : ℂ) from funext hg]
    exact hχc.comp_left Complex.ofReal_zero
  have hgu : IsCompact (g • u).tsupport :=
    ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hgc u
  calc ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βF x (P (g • u) x) (v x) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ v.tsupport
        · -- `u - g u` vanishes near `x`, where `g = 1`.
          have h0 : P (u - g • u) x = 0 :=
            complexDifferentialOperators_section_apply_eq_zero_of_eventuallyEq hP
              ((hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ↦ by
                simp [ContMDiffSection.smul_apply_of_normedAlgebra, hg, hy])
          rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
          simp only [h0]
        · simp [v.eq_zero_of_notMem_tsupport hx]
    _ = ∫ x, βE x ((g • u) x)
          (transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp v x) ∂μ :=
        integral_pairing_transposeOp_of_isCompact hμ hP hβEp v hgu
    _ = _ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ v.tsupport
        · simp [ContMDiffSection.smul_apply_of_normedAlgebra, hg, hχ1.self_of_nhdsSet x hx]
        · have hQ := ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦ hx
            (tsupport_transposeOp_subset (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp v h)
          simp [hQ]

end Construct

/-! ### Existence of transposes -/

variable (hβE hβF) in
include hμ hβE hβF in
/-- **Transposes of differential operators between vector bundles.** Let `E`, `F`, `E'` and `F'`
be smooth complex vector bundles of finite rank over a σ-compact manifold `M` without boundary,
with fibrewise complex-bilinear pairings `βE` of `E` with `E'` and `βF` of `F` with `F'`, smooth on
smooth sections, `βE` being a perfect pairing at every point. Let `μ` be a measure on `M` with a
smooth positive density. Then every complex differential operator `P : Γ(E) → Γ(F)` of order at
most `m` has a transpose `Q : Γ(F') → Γ(E')` which is a complex differential operator of order at
most `m`:

`∫ βF (P u) v dμ = ∫ βE u (Q v) dμ`

for all smooth sections `u` of `E` and `v` of `F'` one of which has compact support. -/
theorem exists_mem_differentialOperators_forall_integral_pairing_eq
    (hβEp : ∀ x, (βE x).IsPerfPair)
    (hP : P ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯
      Cₛ^∞⟮𝓘(ℝ, EM); W, F⟯ m) :
    ∃ Q ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯
        Cₛ^∞⟮𝓘(ℝ, EM); V', E'⟯ m,
      ∀ (u : Cₛ^∞⟮𝓘(ℝ, EM); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, EM); W', F'⟯),
        IsCompact u.tsupport ∨ IsCompact v.tsupport →
          ∫ x, βF x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hPQ := integral_pairing_transposeOp (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp
  exact ⟨_, mem_differentialOperators_of_forall_integral_pairing_eq hβE hβF
    (fun x ↦ (hβEp x).bijective_right.injective) hP
    (tsupport_transposeOp_subset (hβE := hβE) (βF := βF) (hβF := hβF) hμ hP hβEp) hPQ, hPQ⟩

end TauCeti
