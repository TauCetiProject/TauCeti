/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# The complex-linear part of a connection preserves complex-multilinear forms

Let `V` be a real vector bundle over a manifold `M` with a complex structure `J`, a section of
`End(V)` with `J² = -1`, and let `∇` be a connection on `V`. A `ℂ`-valued real alternating form
`A` on a fibre of `V` is *complex multilinear* on `(V, J)` when

`A(u₁, …, J uᵢ, …, uₖ) = i A(u₁, …, uₖ)` for every slot `i`.

These are the forms of type `(k, 0)` on `(V, J)`, and in the top complex degree `k = n`, for `V`
of real rank `2 n`, they form the canonical line `K = Λ^{n,0}` of `(V, J)`.

Together with the flat connection `d` on the trivial bundle `M × ℂ`
(`CovariantDerivative.trivial`), a connection on `V` induces a connection on the bundle of
`ℂ`-valued alternating forms on `V` (`CovariantDerivative.continuousAlternatingMap`). This file
shows that for the complex-linear part `∇ᶜ = ∇ - (1 / 2) J (∇J)` of `∇`
(`CovariantDerivative.complexLinearPart`), the induced connection preserves the
complex-multilinear forms: if a differentiable form `A` is complex multilinear near `x`, then so
is its covariant derivative `∇ᶜ_v A` at `x`
(`CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`). So `∇ᶜ`
induces a connection on the bundle of `(k, 0)`-forms, in particular on `K`. This is the case
`J_V = J`, `J_W = i` of the general statement that the induced connection preserves sections
intertwining parallel endomorphisms
(`CovariantDerivative.continuousAlternatingMap_apply_update_apply`): `J` is parallel for `∇ᶜ`
(`CovariantDerivative.complexLinearPart_apply_comm`), and multiplication by `i` is parallel for
`d` (`CovariantDerivative.trivial_comp_apply`). No integrability of `J`, no metric and no torsion
condition on `∇` are needed.

For the tangent bundle of an almost Hermitian manifold, with `∇` the Levi-Civita connection, `∇ᶜ`
is the first canonical Hermitian connection, which also induces Taubes's canonical connection
`A₀` on the anticanonical line `K⁻¹` of a symplectic four-manifold. Its identification with the
determinant connection of the canonical `Spinᶜ` structure, for which `D_(A₀) u₀ = 0`, is not made
here.

## Main results

* `CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`: the
  connection induced by `∇ᶜ` on `ℂ`-valued alternating forms preserves the forms that are
  complex multilinear on `(V, J)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Chapter IX,
  Section 3 (almost complex connections).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1
  (1994), 809–822.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold Topology

namespace CovariantDerivative

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι]
  (cov : CovariantDerivative I F V) {J : Π x : M, V x →L[ℝ] V x}

/-- **The complex-linear part of a connection preserves complex-multilinear forms.** Let `J` be a
complex structure on `V`, differentiable at `x`, and `∇ᶜ` the complex-linear part of a connection
`∇` on `V`. If a `ℂ`-valued alternating form `A` on `V`, differentiable at `x`, is complex
multilinear on `(V, J)` near `x`, that is `A(u₁, …, J uᵢ, …, uₖ) = i A(u₁, …, uₖ)` in every slot,
then so is its covariant derivative at `x` for the connection induced by `∇ᶜ` and the flat
connection on `M × ℂ`. In the top complex degree these forms are the canonical line `Λ^{n,0}` of
`(V, J)`, so `∇ᶜ` induces a connection on it. -/
theorem complexLinearPart_continuousAlternatingMap_apply_update_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] ℂ))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] ℂ)
        (E := fun z ↦ V z [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ z) y (A y)) x)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι),
      A y (update u i (J y (u i))) = Complex.I * A y u)
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v
        (update u i (J x (u i))) =
      Complex.I * (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v u := by
  have h := continuousAlternatingMap_apply_update_apply (cov.complexLinearPart J) (trivial ℂ)
    (JW := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) hA hJ
    (fun hs v ↦ complexLinearPart_apply_comm hJ hJ2 hs v)
    (fun ht v ↦ trivial_comp_apply ht _ v)
    (by simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      using hAJ) v u i
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using h

end Complex

end CovariantDerivative
