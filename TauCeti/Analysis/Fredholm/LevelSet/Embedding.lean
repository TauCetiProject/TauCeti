/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Fredholm.Criteria
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.ImplicitFunction.Data
import TauCeti.Analysis.Fredholm.LevelSet.Basic

/-!
# Charts of spaces embedded as regular level sets of Fredholm maps

A moduli space `X` of solutions of an elliptic equation is rarely given as a level set in a Banach
space. Instead there is, for every solution `x₀`, an embedding `Ψ` of `X` into a Banach space `E`
and a map `f : E → F` which is constant on `Ψ(X)`, such that `Ψ(X)` contains all the points of the
level set near `Ψ x₀`. If the derivative of `f` at `Ψ x₀` is a surjective Fredholm operator of index
`n`, then `X` has a chart with values in `𝕜ⁿ` at `x₀`
(`TauCeti.exists_openPartialHomeomorph_of_isEmbedding_levelSet`), since the level set does.

If the equation depends on a parameter in a Banach space `G`, then `f` is defined on `E × G`, and
there is a second statement. If the partial derivative of `f` in `E` is already surjective and
Fredholm, of index `n`, then `X` has a chart with values in `𝕜ⁿ × G` at `x₀` whose second component
is the parameter (`TauCeti.exists_openPartialHomeomorph_of_isEmbedding_levelSet_snd_eq`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix A.3.
-/

public section

namespace TauCeti

open Filter Function Module Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {X : Type*} [TopologicalSpace X] {x₀ : X} {c : F} {n : ℕ}

/-- **Charts of a space embedded as a regular level set.** Let `f : E → F` be strictly
differentiable at `a` and let its derivative be a surjective Fredholm operator of index `n` with
complemented kernel. Let `Ψ : X → E` be an embedding into the level set `{z | f z = c}` with
`Ψ x₀ = a`, whose range contains all the points of the level set near `a`. Then `X` is homeomorphic
near `x₀` to an open subset of `𝕜ⁿ`. -/
theorem exists_openPartialHomeomorph_of_isEmbedding_levelSet {f : E → F} {D : E →L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f D a) (hD : D.IsFredholm) (hker : D.ker.ClosedComplemented)
    (hsurj : Surjective D) (hn : D.index = n) {Ψ : X → E} (hΨ : IsEmbedding Ψ) (hx₀ : Ψ x₀ = a)
    (hc : ∀ x, f (Ψ x) = c) (hr : ∀ᶠ z in 𝓝 a, f z = c → z ∈ range Ψ) :
    ∃ e : OpenPartialHomeomorph X (Fin n → 𝕜), x₀ ∈ e.source := by
  obtain ⟨Q, hQ⟩ := hker
  obtain ⟨e, he, -⟩ := (hf.implicitFunctionDataOfProj (LinearMap.range_eq_top.2 hsurj) Q
    hQ).exists_openPartialHomeomorph_of_isEmbedding hΨ (by simpa using hx₀) (by simpa using hc)
      (by simpa using hr)
  exact ⟨e.transHomeomorph (D.kerModelEquiv hD.finite_ker
    ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hsurj).2 hn)).toHomeomorph, he⟩

/-- **Charts that keep the parameter.** Let `G` be a Banach space of parameters, let
`f : E × G → F` be strictly differentiable at `a` with derivative `(x, y) ↦ D x + T y`, and let `D`
be a surjective Fredholm operator of index `n` with complemented kernel. Let `Ψ : X → E × G` be an
embedding into the level set `{z | f z = c}` with `Ψ x₀ = a`, whose range contains all the points of
the level set near `a`. Then `X` is homeomorphic near `x₀` to an open subset of `𝕜ⁿ × G`, by a
homeomorphism whose second component is that of `Ψ`. -/
theorem exists_openPartialHomeomorph_of_isEmbedding_levelSet_snd_eq {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] {f : E × G → F} {D : E →L[𝕜] F}
    {T : G →L[𝕜] F} {a : E × G} (hf : HasStrictFDerivAt f (D.coprod T) a) (hD : D.IsFredholm)
    (hker : D.ker.ClosedComplemented) (hsurj : Surjective D) (hn : D.index = n) {Ψ : X → E × G}
    (hΨ : IsEmbedding Ψ) (hx₀ : Ψ x₀ = a) (hc : ∀ x, f (Ψ x) = c)
    (hr : ∀ᶠ z in 𝓝 a, f z = c → z ∈ range Ψ) :
    ∃ e : OpenPartialHomeomorph X ((Fin n → 𝕜) × G),
      x₀ ∈ e.source ∧ ∀ x ∈ e.source, (e x).2 = (Ψ x).2 := by
  obtain ⟨Q, hQ⟩ := hker
  obtain ⟨e, he, hev⟩ := (hf.implicitFunctionDataOfCoprod (LinearMap.range_eq_top.2 hsurj) Q
    hQ).exists_openPartialHomeomorph_of_isEmbedding hΨ (by simpa using hx₀) (by simpa using hc)
      (by simpa using hr)
  refine ⟨e.transHomeomorph ((D.kerModelEquiv hD.finite_ker
    ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hsurj).2 hn)).toHomeomorph.prodCongr
      (Homeomorph.refl G)), he, fun x hx ↦ ?_⟩
  simpa using congrArg Prod.snd (hev x hx)

end TauCeti
