/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Pullbacks along constant maps from projective space are trivial

Let `V` be a vector bundle with finite-dimensional model fibre `F` over a manifold `X`, and let
`u : ℙⁿ → X` be a constant map, with value `c`. Every fibre of the pullback `u* V` is the fibre
`V c`, so `u* V` is the trivial bundle `ℙⁿ × V c`. This file records it in the form used for the
cohomology of bundles on projective space: `u* V` is isomorphic to the split bundle
`⨁ₗ 𝒪(0) = Projectivization.twistSumCore 0` with one summand for each vector of a basis of `F`
(`Projectivization.exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq`). The
fibrewise isomorphisms read `V c` in the trivialization of `V` at `c` and then in a basis of `F`;
the map of total spaces they induce is `C^r` when `u` is a `C^r` map, with no regularity asked of
the transitions of `V`, since only its trivialization at `c` is used. For `𝕜 = ℂ` and `r = ω` it is
holomorphic, and so is its inverse (`TauCeti.contMDiff_bundle_symm`). All transitions of
`⨁ₗ 𝒪(0)` are `1` (`Projectivization.twistSumCore_zero_trivializationAt_snd`), so `⨁ₗ 𝒪(0)` is
itself trivial.

For a genus-zero stable map `u : C → X`, the components of `C` on which `u` is constant are the
contracted components, and this is the statement that `u* TX` is trivial on each of them.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, proof of Lemma 10 (`μ* T_X` on the contracted components).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles).
-/

public noncomputable section

open Bundle Module
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] {r : WithTop ℕ∞}

/-- **The pullback of a bundle along a constant map is `⨁ₗ 𝒪(0)`.** Let `u : ℙⁿ → X` be a `C^r`
map with constant value `c` and `V` a vector bundle over `X` with finite-dimensional model fibre
`F`. The pullback `u* V` is isomorphic to the sum `⨁ₗ 𝒪(0)` of `dim F` copies of the trivial line
bundle, by fibrewise linear equivalences inducing a `C^r` map of total spaces. -/
theorem exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq
    (u : C^r⟮𝓘(𝕜, Fin n → 𝕜), ℙ 𝕜 (Fin (n + 1) → 𝕜); I, X⟯) {c : X} (hu : ∀ x, u x = c) :
    ∃ e : ∀ x, ((u : ℙ 𝕜 (Fin (n + 1) → 𝕜) → X) *ᵖ V) x ≃L[𝕜]
        (twistSumCore (𝕜 := 𝕜) (n := n) (0 : Fin (finrank 𝕜 F) → ℤ)).Fiber x,
      ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, F))
        (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin (finrank 𝕜 F) → 𝕜)) r
        (fun q : TotalSpace F ((u : ℙ 𝕜 (Fin (n + 1) → 𝕜) → X) *ᵖ V) ↦
          TotalSpace.mk' (Fin (finrank 𝕜 F) → 𝕜)
            (E := (twistSumCore (𝕜 := 𝕜) (n := n) (0 : Fin (finrank 𝕜 F) → ℤ)).Fiber) q.proj
            (e q.proj q.snd)) := by
  have hτ (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : u x ∈ (trivializationAt F V c).baseSet :=
    (hu x).symm ▸ mem_baseSet_trivializationAt F V c
  let L : F ≃L[𝕜] (Fin (finrank 𝕜 F) → 𝕜) := (finBasis 𝕜 F).equivFun.toContinuousLinearEquiv
  refine ⟨fun x ↦ ((trivializationAt F V c).continuousLinearEquivAt 𝕜 (u x) (hτ x)).trans L,
    fun q₀ ↦ contMDiffAt_totalSpace_iff.2 ⟨(contMDiff_proj _).contMDiffAt, ?_⟩⟩
  -- The fibre coordinate of the lift to `V`, read in the trivialization at `c`, is `C^r`.
  have hlift := (contMDiffAt_totalSpace_iff.1
    (Pullback.contMDiffAt_lift u (u.contMDiff q₀.proj))).2
  rw [Pullback.lift_proj, hu] at hlift
  refine ((L.contDiff.contMDiff.contMDiffAt).comp q₀ hlift).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ ?_)
  refine (twistSumCore_zero_trivializationAt_snd q₀.proj q.proj _).trans ?_
  -- The fibres of `⨁ₗ 𝒪(0)` are its model space `Fin (finrank 𝕜 F) → 𝕜` by definition, and
  -- `Pullback.lift u q = ⟨u q.proj, q.snd⟩`, so both sides are `L` applied to the coordinate of `q`
  -- in the trivialization of `V` at `c`.
  rfl

end Projectivization
