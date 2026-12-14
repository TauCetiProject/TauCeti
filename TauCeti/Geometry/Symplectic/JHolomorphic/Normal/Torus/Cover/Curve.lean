/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Graph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Torus.Cover
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Curves covering a nondegenerate torus lie on its zero section

Let `C = ℂ / L` be an embedded square-zero pseudoholomorphic torus, with normal line the flat line
`N = TauCeti.FlatLine ψ` of a unitary character `ψ : L → S¹`, normal Cauchy–Riemann operator
`D v = ∂bar v + ν v + μ conj v` on the cover `ℂ`, and the almost complex structure `J_N` of the
normal model on `N` (`TauCeti.FlatLine.smoothNormalModelStructure`). In Taubes's analysis of a torus
that a limit of Seiberg–Witten solutions covers with multiplicity, a component of the limiting
`J_N`-cycle that is not vertical is the image of a compact connected Riemann surface `X`, whose
projection to `C` is an unbranched holomorphic covering
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.`
`isCoveringMap_and_genus_eq_one_and_singularity_eq_zero`). This file shows that such a component
lies on the zero section `C` when the normal operator is nondegenerate on the finite covers of `C`
(`TauCeti.FlatLine.exists_eq_mk_zero_of_isCoveringMap`).

Let `f : X → N` be a `C¹` `J_N`-curve, from a connected Riemann surface, whose projection
`p = proj ∘ f` to the torus is a covering map with a finite fibre.

* **The lift to the plane.** The projection `q : ℂ → ℂ / L` lifts through `p` to a map
  `ℓ : ℂ → X` onto `X`, with `ℓ z = ℓ w` exactly when `w - z` lies in a sublattice `Λ ≤ L`
  (`IsCoveringMap.exists_continuousMap_comp_eq_and_apply_eq_apply_iff`), of finite index since a
  fibre of `p` is finite (`IsAddQuotientCoveringMap.relIndex_ne_zero_of_finite`). So `X` is the
  torus `ℂ / Λ` covering `C` (`IsCoveringMap.exists_homeomorph_apply_mk_eq`).
* **The lift is holomorphic.** The projection `p` is holomorphic, since `proj` is
  pseudoholomorphic from `J_N`
  (`TauCeti.FlatLine.isPseudoholomorphic_proj_smoothNormalModelStructure`), and injective near
  every point, being a covering map. As `p ∘ ℓ = q` is holomorphic, the
  continuous lift `ℓ` is holomorphic (`TauCeti.mdifferentiableAt_of_comp_of_injOn`), hence smooth.
* **The torus branch.** So `u = f ∘ ℓ : ℂ → N` is a `C¹` `J_N`-curve lying over `q` and periodic
  along `Λ`. It is the graph of a section of the normal line pulled back to `ℂ / Λ` in the kernel
  of the normal operator of that cover, which vanishes by nondegeneracy
  (`TauCeti.FlatLine.apply_eq_mk_zero_of_isPseudoholomorphicAt`). Since `ℓ` is onto, `f` lies on
  the zero section.

## Main results

* `TauCeti.FlatLine.exists_eq_mk_zero_of_isCoveringMap`: a `C¹` `J_N`-curve from a connected
  Riemann surface covering the torus, with a finite fibre, lies on the zero section when every
  finite cover of the torus has nondegenerate normal operator.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ} [DiscreteTopology L]
  (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)

/-- **`J_N`-curves covering a nondegenerate torus lie on the zero section.** Let `X` be a connected
Riemann surface and `f : X → N` a `C¹` map, pseudoholomorphic from the complex structure of `X` to
the normal model structure of the flat line, whose projection `proj ∘ f` to the torus `ℂ / L` is a
covering map with one finite fibre. Suppose that the normal operator is nondegenerate on every
finite cover `ℂ / Λ` of the torus: for every subgroup `Λ ≤ L` of finite index, every `C¹` solution
`v` of `∂bar v + ν v + μ conj v = 0` with `v (z + γ) = ψ γ v z` for `γ ∈ Λ` vanishes. Then every
point of `f` lies on the zero section `{[(z, 0)]}`. -/
theorem exists_eq_mk_zero_of_isCoveringMap {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ∞ X] [PreconnectedSpace X] {f : X → FlatLine ψ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 f)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ X) (smoothNormalModelStructure hν hμ hνL hμL)
      f)
    (hcov : IsCoveringMap (proj ∘ f)) {y : AddAction.orbitRel.Quotient L ℂ}
    (hfin : (proj ∘ f ⁻¹' {y}).Finite)
    (hgap : ∀ (Λ : AddSubgroup ℂ) (hΛ : Λ ≤ L.toAddSubgroup), Λ.relIndex L.toAddSubgroup ≠ 0 →
      ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
        (∀ γ (hγ : γ ∈ Λ), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0)
    (x : X) :
    ∃ z : ℂ, f x = Quotient.mk _ (z, 0) := by
  have hq := AddSubgroup.isAddQuotientCoveringMap_quotientMk L.toAddSubgroup
  -- The projection `p = proj ∘ f` is holomorphic.
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (proj ∘ f) := isPseudoholomorphic_ofComplexManifold_iff.1
    ((isPseudoholomorphic_proj_smoothNormalModelStructure hν hμ hνL hμL).comp hhol)
  -- The lift `ℓ : ℂ → X` of `q : ℂ → ℂ / L` through `p`, with periods a sublattice `Λ ≤ L`.
  obtain ⟨v, hv⟩ := Quotient.mk_surjective ((proj ∘ f) x)
  obtain ⟨Λ, ℓ, hΛL, hℓ, hℓv, -, -, hΛ⟩ :=
    hcov.exists_continuousMap_comp_eq_and_apply_eq_apply_iff hq hv.symm
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
  have hidx : Λ.relIndex L.toAddSubgroup ≠ 0 := hq.relIndex_ne_zero_of_finite hℓ hΛ hfin
  -- The lift is holomorphic: `p ∘ ℓ = q` is holomorphic and `p` is locally injective.
  have hℓd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ℓ := fun z ↦ by
    obtain ⟨e, he, hpe⟩ := hcov.isLocalHomeomorph (ℓ z)
    refine mdifferentiableAt_of_comp_of_injOn ℓ.continuous.continuousAt (.of_forall hp)
      ⟨e.source, e.open_source.mem_nhds he, hpe ▸ e.injOn⟩ (.of_forall fun z' ↦ ?_)
    rw [hℓ]
    exact (isLocalDiffeomorph_addQuotientMk (G := L) (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.mdifferentiable
      (by simp) z'
  have hℓs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ℓ := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hℓd.contMDiff (n := 1)).restrictScalars ℝ
  -- `u = f ∘ ℓ` is a `J_N`-curve over `q`, periodic along `Λ`, so it lies on the zero section.
  have hu := apply_eq_mk_zero_of_isPseudoholomorphicAt hν hμ hνL hμL
    (Λ' := Λ.toIntSubmodule) hΛL (hf.comp hℓs)
    (fun z ↦ by
      rw [← ofComplexManifold_self_eq_constSmooth]
      exact (hhol.isPseudoholomorphicAt (ℓ z)).comp
        (isPseudoholomorphicAt_ofComplexManifold_iff.2 (hℓd z)))
    (congrFun hℓ)
    (fun γ hγ z ↦ congrArg f ((hΛ z (z + γ)).2 (by rwa [add_sub_cancel_left])).symm)
    (hgap Λ hΛL hidx)
  -- `ℓ` sends `v` to `x`.
  exact ⟨v, by rw [← hℓv]; exact hu v⟩

end FlatLine

end TauCeti
