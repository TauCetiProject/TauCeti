/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable

/-!
# Completeness of Hamiltonian vector fields with proper first integrals

Let `σ` be a nondegenerate two-form on a finite-dimensional boundaryless manifold `M`, with the
conventions `ι_{X_f} σ = df` and `{f, g} = σ(X_f, X_g) = df(X_g)`. A first integral `g` of a `C²`
Hamiltonian `f` is constant along the whole maximal integral curve of the Hamiltonian vector field
`X_f` through each point. In particular, if the component of a point in a common level of
differentiable first integrals is compact, the Hamiltonian flow through that point exists for
all time and stays in the component.

Consequently, if a family `G : M → (ι → ℝ)` of first integrals of `f` has compact fibres, for
instance if it is a proper map, every maximal integral curve of `X_f` stays in a compact fibre of
`G`, and the extension criterion for integral curves makes `X_f` complete. No regularity of the
fibres is needed, so critical levels are allowed. Two cases are singled out: a proper `C²`
Hamiltonian has a complete Hamiltonian vector field, by conservation of energy; and if a
completely integrable system `F : M → (ι → ℝ)` is a proper map, the Hamiltonian vector field of
each of its integrals `F_i` is complete. The compact-fibre criterion is also what makes commuting
Hamiltonian flows complete on a neighbourhood of a compact component of a level
(`IsNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField`), while the proper
version gives completeness on the whole manifold, for instance for the harmonic oscillator on the
plane.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsHamiltonianVectorField.apply_eq_zero_of_notMem_tsupport`: a Hamiltonian vector field vanishes
  outside the support of its Hamiltonian.
* `IsFirstIntegral.apply_maximalIntegralCurve`: conservation of a first integral along a maximal
  integral curve of a Hamiltonian vector field.
* `IsNondegenerate.mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isFirstIntegral`:
  the Hamiltonian flow is defined for all time on a compact component of a common level of
  differentiable first integrals and preserves the component.
* `IsNondegenerate.isCompleteVectorField_hamiltonianVectorField_of_isCompact_preimage_singleton`,
  `IsNondegenerate.isCompleteVectorField_hamiltonianVectorField_of_isProperMap`: a Hamiltonian
  vector field with a family of first integrals whose fibres are compact, for instance a proper
  family, is complete.
* `IsNondegenerate.isCompleteVectorField_hamiltonianVectorField_of_isProperMap_self`: the
  Hamiltonian vector field of a proper Hamiltonian is complete.
* `IsNondegenerate.isCompleteVectorField_hamiltonianVectorField_of_hasCompactSupport`: the
  Hamiltonian vector field of a compactly supported Hamiltonian is complete.
* `IsIntegrableSystem.isCompleteVectorField_hamiltonianVectorField_of_isProperMap`: the
  Hamiltonian vector fields of the integrals of a proper integrable system are complete.

In the namespace `TauCeti`:

* `isCompleteVectorField_hamiltonianVectorField_harmonicOscillator`: the harmonic oscillator
  flow is complete.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, Theorem 9.16 and
  Lemma 9.19.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ} {x : M} {t : ℝ}

/-- **Conservation of first integrals along maximal integral curves.** A differentiable first
integral `g` of a `C²` Hamiltonian `f` takes the same value at every point of the maximal integral
curve of the Hamiltonian vector field of `f` through `x` as at `x`. -/
theorem IsFirstIntegral.apply_maximalIntegralCurve (hg : σ.IsFirstIntegral f g)
    (hσ : σ.IsNondegenerate) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg' : MDifferentiable I 𝓘(ℝ) g)
    (ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField f) x) :
    g (maximalIntegralCurve (σ.hamiltonianVectorField f) x t) = g x := by
  have hv := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp)
    (by rwa [one_add_one_eq_two])
  have h0 := zero_mem_maximalIntegralCurveInterval (x := x) hv.contMDiffAt
  rw [hg.apply_eq_of_isMIntegralCurveOn
    isPreconnected_maximalIntegralCurveInterval (isMIntegralCurveOn_maximalIntegralCurve hv)
    (fun _ _ ↦ hg' _) h0 ht, maximalIntegralCurve_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- For a fiberwise nondegenerate form, a Hamiltonian vector field of `f` vanishes outside the
support of `f`, where `df = 0`. -/
theorem IsHamiltonianVectorField.apply_eq_zero_of_notMem_tsupport (hσ : σ.IsNondegenerate)
    {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X) (hx : x ∉ tsupport f) :
    X x = 0 :=
  (hX.apply_eq_zero_iff hσ).2 <| by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq, mvfderiv_zero]

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate)
include hσ

/-- **A Hamiltonian flow is complete along a compact component of a level of first integrals.**
Let the functions `F_i` be differentiable first integrals of the `C²` Hamiltonian `f`. If the
component of `x` in its level of `F` is compact, then the flow of `f` from every point `y` of
the component is defined for all time and stays in the component. -/
theorem mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isFirstIntegral
    {ι : Type*} {F : M → ι → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hF : ∀ i, MDifferentiable I 𝓘(ℝ) (F · i))
    (hFf : ∀ i, σ.IsFirstIntegral f (F · i))
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) {y : M}
    (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) (t : ℝ) :
    (t, y) ∈ flowDomain (σ.hamiltonianVectorField f) ∧
      flowOf (σ.hamiltonianVectorField f) t y ∈ connectedComponentIn (F ⁻¹' {F x}) x := by
  have hv := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (by rwa [one_add_one_eq_two])
  exact hv.mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isCompact hK hy
    (fun _ hs ↦ funext fun i ↦ (hFf i).apply_maximalIntegralCurve hσ hf (hF i) hs) t

/-- **A Hamiltonian vector field with first integrals with compact levels is complete.** If the
functions `G_i = G (·) i` are differentiable first integrals of a `C²` Hamiltonian `f` and the
fibre of `G : M → (ι → ℝ)` through each point is compact, then every maximal integral curve of the
Hamiltonian vector field of `f` stays in a compact fibre of `G`, so the field is complete. -/
theorem isCompleteVectorField_hamiltonianVectorField_of_isCompact_preimage_singleton
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {ι : Type*} {G : M → ι → ℝ}
    (hG : ∀ x, IsCompact (G ⁻¹' {G x}))
    (hGf : ∀ i, σ.IsFirstIntegral f (G · i)) (hG' : ∀ i, MDifferentiable I 𝓘(ℝ) (G · i)) :
    IsCompleteVectorField (σ.hamiltonianVectorField f) :=
  isCompleteVectorField_of_isCompact_preimage_singleton
    (hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (by rwa [one_add_one_eq_two])) hG
    fun _ _ ht ↦ funext fun i ↦ (hGf i).apply_maximalIntegralCurve hσ hf (hG' i) ht

/-- **A Hamiltonian vector field with a proper family of first integrals is complete.** If the
functions `G_i = G (·) i` are differentiable first integrals of a `C²` Hamiltonian `f` and
`G : M → (ι → ℝ)` is a proper map, then every maximal integral curve of the Hamiltonian vector
field of `f` stays in a compact fibre of `G`, so the field is complete. -/
theorem isCompleteVectorField_hamiltonianVectorField_of_isProperMap (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {ι : Type*} {G : M → ι → ℝ} (hG : IsProperMap G) (hGf : ∀ i, σ.IsFirstIntegral f (G · i))
    (hG' : ∀ i, MDifferentiable I 𝓘(ℝ) (G · i)) :
    IsCompleteVectorField (σ.hamiltonianVectorField f) :=
  hσ.isCompleteVectorField_hamiltonianVectorField_of_isCompact_preimage_singleton hf
    (fun _ ↦ hG.isCompact_preimage isCompact_singleton) hGf hG'

/-- **A proper Hamiltonian has a complete Hamiltonian vector field.** By conservation of energy,
each maximal integral curve of the Hamiltonian vector field of a proper `C²` Hamiltonian `f`
stays in a compact level set of `f`. -/
theorem isCompleteVectorField_hamiltonianVectorField_of_isProperMap_self
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfp : IsProperMap f) :
    IsCompleteVectorField (σ.hamiltonianVectorField f) :=
  isCompleteVectorField_of_isProperMap
    (hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (by rwa [one_add_one_eq_two])) hfp
    fun _ _ ht ↦ (isFirstIntegral_self f).apply_maximalIntegralCurve hσ hf
      (hf.mdifferentiable (by simp)) ht

/-- **A compactly supported Hamiltonian has a complete Hamiltonian vector field.** The Hamiltonian
vector field of a `C²` function vanishes outside the support of the function, which is compact,
so its maximal integral curves are defined for all times. -/
theorem isCompleteVectorField_hamiltonianVectorField_of_hasCompactSupport
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfc : HasCompactSupport f) :
    IsCompleteVectorField (σ.hamiltonianVectorField f) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    (hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp) (by rwa [one_add_one_eq_two])) hfc
    fun _ hx ↦ hamiltonianVectorField_eq_zero_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hx)

end IsNondegenerate

/-- **The Hamiltonian flows of a proper integrable system are complete.** If a completely
integrable system `F : M → (ι → ℝ)` is a proper map, then the Hamiltonian vector field of each
integral `F_i` is complete: its integral curves stay in the compact common levels of `F`, which
may be critical. -/
theorem IsIntegrableSystem.isCompleteVectorField_hamiltonianVectorField_of_isProperMap
    {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (h : σ.IsIntegrableSystem F) (hσ : σ.IsNondegenerate)
    (hF : IsProperMap F) (i : ι) : IsCompleteVectorField (σ.hamiltonianVectorField (F · i)) :=
  have hFi (j : ι) : ContMDiff I 𝓘(ℝ) ∞ (F · j) := contMDiff_pi_module_iff.1 h.contMDiff j
  hσ.isCompleteVectorField_hamiltonianVectorField_of_isProperMap ((hFi i).of_le (by simp)) hF
    (h.isFirstIntegral i) fun j ↦ (hFi j).mdifferentiable (by simp)

end SmoothTwoForm

/-- **The harmonic oscillator flow is complete.** The Hamiltonian vector field of the energy
`(q² + p²) / 2` on the plane, with its standard symplectic form, is complete, because the energy
is a proper integrable system (`TauCeti.isProperMap_harmonicOscillator`). -/
theorem isCompleteVectorField_hamiltonianVectorField_harmonicOscillator :
    IsCompleteVectorField ((stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
      fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) :=
  isIntegrableSystem_harmonicOscillator.isCompleteVectorField_hamiltonianVectorField_of_isProperMap
    (SymplecticForm.isNondegenerate_constSmooth _) isProperMap_harmonicOscillator 0

end TauCeti
