/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.OrbitLimit
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Spectrum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence

/-!
# Limits of action values of converging Hamiltonians

Let `σ` be a nondegenerate weakly exact two-form on a closed manifold `M` modelled on a
finite-dimensional space, and `Ham a` a family of jointly `C²` time-dependent Hamiltonians indexed
by the points `a` of a topological space `P`, whose values and Hamiltonian vector fields depend
continuously on `(a, t, x)`. If `a n → a₀` and `c n` lies in the contractible action spectrum of
`Ham (a n)` with `c n → c₀`, then `c₀` lies in the contractible action spectrum of `Ham a₀`
(`TauCeti.SmoothTwoForm.IsNondegenerate.mem_contractibleActionSpectrum_of_tendsto_of_forall_mem`).
So the set of pairs `(a, c)` with `c` in the spectrum of `Ham a` is closed when `P` is first
countable
(`TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_setOf_mem_contractibleActionSpectrum`), and in
particular the spectrum of a single jointly `C²` Hamiltonian is closed
(`TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_contractibleActionSpectrum`).

This is the limiting step in the spectrality of Floer-theoretic spectral invariants for degenerate
Hamiltonians. The spectral invariant of a nondegenerate Hamiltonian is the action of one of its
contractible `1`-periodic orbits, and the invariant of a degenerate one is the limit of the
invariants of nondegenerate approximations, so it lies in the spectrum of the limit. Closedness of
the spectrum is also the hypothesis under which a filtration that changes only at spectral values
has its finite spectral invariants in the spectrum
(`TauCeti.mem_of_spectralInvariant_eq_coe_of_isClosed`).

## Implementation notes

Write `c n = A_{Ham (a n)}(γ n)` for contractible `1`-periodic orbits `γ n` of `Ham (a n)` with
caps. A subsequence of the orbits converges in `C¹` to a contractible `1`-periodic orbit `γ₀` of
`Ham a₀` (`TauCeti.exists_strictMono_mem_contractiblePeriodicSolutions_tendsto_tangentBundle`). The
orbits are `C²` (`contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField` in
`TauCeti.SmoothTwoForm.IsNondegenerate`), so `γ₀` has a cap (`TauCeti.exists_isCap_of_tendsto`),
the cap areas converge (`TauCeti.IsWeaklyExact.tendsto_capArea_of_isCap`), and so do the
Hamiltonian terms `∫₀¹ Ham (a n) (t, γ n t) dt`. Hence `c₀ = A_{Ham a₀}(γ₀)`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.mem_contractibleActionSpectrum_of_tendsto_of_forall_mem`:
  a limit of values in the spectra of converging Hamiltonians lies in the spectrum of the limit.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_setOf_mem_contractibleActionSpectrum`: the pairs
  `(a, c)` with `c` in the spectrum of `Ham a` form a closed set.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_contractibleActionSpectrum`: the contractible
  action spectrum of a jointly `C²` Hamiltonian is closed.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.1.1 (proof of Proposition 5.8).
* M. Schwarz, *On the action spectrum for closed symplectically aspherical manifolds*, Pacific J.
  Math. 193 (2000), 419–461.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}

/-- **Limits of action values of converging Hamiltonians.** Let `σ` be a nondegenerate weakly
exact two-form on a compact boundaryless manifold modelled on a finite-dimensional space, and
`Ham a` a family of jointly `C²` time-dependent Hamiltonians, indexed by a topological space `P`,
such that `(a, t, x) ↦ Ham a t x` and the Hamiltonian vector fields
`(a, t, x) ↦ X_{Ham a t}(x)` are continuous. If `a n → a₀`, and `c n` lies in the contractible
action spectrum of `Ham (a n)` with `c n → c₀`, then `c₀` lies in the contractible action spectrum
of `Ham a₀`. -/
theorem mem_contractibleActionSpectrum_of_tendsto_of_forall_mem (h : σ.IsNondegenerate)
    (hw : IsWeaklyExact σ.val) {P : Type*} [TopologicalSpace P] {Ham : P → ℝ → M → ℝ}
    (hHam : Continuous fun q : P × ℝ × M ↦ Ham q.1 q.2.1 q.2.2)
    (hX : Continuous fun q : P × ℝ × M ↦
      (⟨q.2.2, σ.hamiltonianVectorField (Ham q.1 q.2.1) q.2.2⟩ : TangentBundle I M))
    (hreg : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry (Ham a))) {a : ℕ → P} {a₀ : P}
    (ha : Tendsto a atTop (𝓝 a₀)) {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : ∀ n, c n ∈ σ.contractibleActionSpectrum (Ham (a n)))
    (hc₀ : Tendsto c atTop (𝓝 c₀)) :
    c₀ ∈ σ.contractibleActionSpectrum (Ham a₀) := by
  have hω : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  -- Each `c n` is the action of a contractible `1`-periodic orbit `γ n` with a cap.
  simp_rw [contractibleActionSpectrum_eq_image hw] at hc ⊢
  choose γ hγ hγc using hc
  -- A subsequence of the orbits converges in `C¹` to a contractible `1`-periodic orbit `γ₀`.
  obtain ⟨ψ, hψ, γ₀, hγ₀, hlim⟩ :=
    exists_strictMono_mem_contractiblePeriodicSolutions_tendsto_tangentBundle
      (X := fun a t ↦ σ.hamiltonianVectorField (Ham a t)) hX ha fun n ↦ (hγ n).1
  have hper₀ := (mem_contractiblePeriodicSolutions.1 hγ₀).1
  have hper (n : ℕ) := (mem_contractiblePeriodicSolutions.1 (hγ n).1).1
  have hlim' (t : ℝ) := (hlim t).mono_left (prod_mono le_rfl (nhdsWithin_le_nhds (s := Icc 0 1)))
  have hreg' : ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, ℝ) I 2 (γ (ψ n)) ∧ Periodic (γ (ψ n)) 1 :=
    Eventually.of_forall fun n ↦
      ⟨h.contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField 1 (hreg _)
          (mem_periodicSolutions.1 (hper _)).1,
        periodic_of_mem_periodicSolutions (hper _)⟩
  -- The limit orbit has a cap.
  obtain ⟨v, hv⟩ := exists_isCap_of_tendsto
    (h.contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField 1 (hreg a₀)
      (mem_periodicSolutions.1 hper₀).1)
    (periodic_of_mem_periodicSolutions hper₀) hreg' (fun t _ ↦ hlim' t)
    (Eventually.of_forall fun n ↦ (hγ _).2)
  -- The cap areas and the Hamiltonian terms converge, so the actions converge to that of `γ₀`.
  have haction : Tendsto (fun n ↦ contractibleLoopAction σ.val (Ham (a (ψ n))) (γ (ψ n))) atTop
      (𝓝 (contractibleLoopAction σ.val (Ham a₀) γ₀)) := by
    simp only [contractibleLoopAction_def]
    refine (hw.tendsto_capArea_of_isCap hω hv hreg' fun t _ ↦ hlim' t).neg.sub ?_
    refine tendsto_intervalIntegral_of_tendsto_prod (Eventually.of_forall fun n ↦
      (hHam.comp (continuous_const.prodMk (continuous_id.prodMk
        (continuous_of_mem_periodicSolutions (hper _))))).continuousOn) fun t₀ _ ↦ ?_
    have hpt := ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t₀)
    exact ((hHam.tendsto (a₀, t₀, γ₀ t₀)).comp ((ha.comp (hψ.tendsto_atTop.comp
      tendsto_fst)).prodMk_nhds (tendsto_snd.prodMk_nhds hpt))).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)
  rw [tendsto_nhds_unique (hc₀.comp hψ.tendsto_atTop) (haction.congr fun n ↦ hγc _)]
  exact mem_image_of_mem _ ⟨hγ₀, v, hv⟩

/-- **The spectra of a continuous family of Hamiltonians have closed graph.** Let `σ` be a
nondegenerate weakly exact two-form on a compact boundaryless manifold modelled on a
finite-dimensional space, and `Ham a` a family of jointly `C²` time-dependent Hamiltonians, indexed
by a first-countable space `P`, such that `(a, t, x) ↦ Ham a t x` and the Hamiltonian vector fields
`(a, t, x) ↦ X_{Ham a t}(x)` are continuous. Then the pairs `(a, c)` with `c` in the contractible
action spectrum of `Ham a` form a closed subset of `P × ℝ`. -/
theorem isClosed_setOf_mem_contractibleActionSpectrum (h : σ.IsNondegenerate)
    (hw : IsWeaklyExact σ.val) {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {Ham : P → ℝ → M → ℝ} (hHam : Continuous fun q : P × ℝ × M ↦ Ham q.1 q.2.1 q.2.2)
    (hX : Continuous fun q : P × ℝ × M ↦
      (⟨q.2.2, σ.hamiltonianVectorField (Ham q.1 q.2.1) q.2.2⟩ : TangentBundle I M))
    (hreg : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry (Ham a))) :
    IsClosed {q : P × ℝ | q.2 ∈ σ.contractibleActionSpectrum (Ham q.1)} :=
  IsSeqClosed.isClosed fun _ _ hq hlim ↦
    h.mem_contractibleActionSpectrum_of_tendsto_of_forall_mem hw hHam hX hreg
      ((continuous_fst.tendsto _).comp hlim) hq ((continuous_snd.tendsto _).comp hlim)

/-- **The contractible action spectrum is closed.** Let `σ` be a nondegenerate weakly exact
two-form on a compact boundaryless manifold modelled on a finite-dimensional space. The contractible
action spectrum of a jointly `C²` time-dependent Hamiltonian is a closed subset of `ℝ`. -/
theorem isClosed_contractibleActionSpectrum (h : σ.IsNondegenerate) (hw : IsWeaklyExact σ.val)
    {Ham : ℝ → M → ℝ} (hHam : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ham)) :
    IsClosed (σ.contractibleActionSpectrum Ham) :=
  -- The constant family indexed by a point.
  IsSeqClosed.isClosed fun _ _ hc hlim ↦
    h.mem_contractibleActionSpectrum_of_tendsto_of_forall_mem (Ham := fun (_ : Unit) ↦ Ham) hw
      (hHam.continuous.comp continuous_snd)
      ((h.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
        (hHam.of_le (by norm_num))).continuous.comp continuous_snd)
      (fun _ ↦ hHam) (tendsto_const_nhds (x := ())) hc hlim

end TauCeti.SmoothTwoForm.IsNondegenerate
