/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
public import TauCeti.Geometry.Symplectic.Hamiltonian.Complete
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Topology.Order.Interval.Basic

/-!
# Hamiltonian flows are symplectic, and Poisson-commuting flows commute

Let `σ` be a smooth two-form on a finite-dimensional boundaryless manifold `M`, with the
conventions `ι_{X_f} σ = -df` and `{f, g} = σ(X_f, X_g) = dg(X_f)`.

If `σ` is closed, the flow `ψ` of a complete `C¹` vector field `X` with closed contraction
`ι_X σ` preserves it, `ψₜ^* σ = σ`, because Cartan's formula gives `L_X σ = d(ι_X σ) = 0`
(`TauCeti.mpullback_globalFlow_of_mextDeriv_interior_eq_zero`). In particular
Hamiltonian flows are symplectic, since `d(ι_{X_f} σ) = d(df) = 0`
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback_globalFlow`). Without completeness,
the time-`t` map of the maximal flow preserves `σ` at every point through which the flow is
defined at time `t` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback_flowOf_apply`).
The same holds for the time-dependent flow `φ_{s,t}` of a family of Hamiltonian vector fields:
`(φ_{s,t}^* σ)ₓ = σₓ` wherever the flow from `(s, x)` is defined up to time `t`
(`TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField`), that is
`σ(dφ_{s,t} a, dφ_{s,t} b) = σ(a, b)` for tangent vectors `a` and `b` at `x`
(`TauCeti.SmoothTwoForm.eval₂_mfderiv_timeDependentFlowOf_of_isHamiltonianVectorField`), and
`φ_{s,t}^* σ = σ` when the suspension of the family is complete
(`TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_of_isHamiltonianVectorField`). For symplectic
`σ` and a complete suspension, every differential of this flow is therefore a linear
symplectomorphism
(`TauCeti.SmoothTwoForm.IsSymplectic.isSymplectomorphism_timeDependentFlowMFDerivEquiv`), so an
almost complex structure carried back along it stays tamed by, or compatible with, `σ`
(`TauCeti.SmoothTwoForm.IsSymplectic.tames_transport_timeDependentFlowMFDerivEquiv_symm` and
`TauCeti.SmoothTwoForm.IsSymplectic.compatible_transport_timeDependentFlowMFDerivEquiv_symm`).

For a nondegenerate `σ`, a smooth map `φ` that pulls `σ` back to itself and preserves a function
`g` carries Hamiltonian vector fields of `g` to themselves, hence
commutes with the flow of `g`
(`TauCeti.SmoothTwoForm.IsNondegenerate.apply_globalFlow_hamiltonianVectorField`). The same
argument applies to the maximal flow `φ` of a function `f` with `{g, f} = 0`, which need not be
complete: where `φₛ` is defined it preserves `σ` and `g`, so its differential carries `X_g` to `X_g`
(`TauCeti.SmoothTwoForm.IsSymplectic.mfderiv_flowOf_apply_hamiltonianVectorField`). It therefore
maps integral curves of `X_g` to integral curves of `X_g`, and uniqueness of integral curves shows
that **Poisson-commuting Hamiltonian flows commute wherever their composites are defined**: if
`φₛ (ψᵤ x)` is defined for every time `u` between `0` and `t`, where `ψ` is the maximal flow of
`g`, then `ψₜ (φₛ x)` is defined and equals `φₛ (ψₜ x)`
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm`). Only the points `φᵥ (ψᵤ x)` with `v`
between `0` and `s` matter: it suffices that `{g, f}` vanish on an open set containing them
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm_of_isOpen`), since the nearby trajectories
of `φ` over `[0, s]` then stay in that open set, so `φₛ` still preserves `g` near each `ψᵤ x`
(`IsSymplectic.mfderiv_flowOf_apply_hamiltonianVectorField_of_isOpen`). For complete Hamiltonian
vector fields this says that the time maps of the two flows commute
(`TauCeti.SmoothTwoForm.IsSymplectic.commute_globalFlowDiffeomorph`).

Consequently a finite family `F : M → (ι → ℝ)` of pairwise Poisson-commuting smooth functions with
complete Hamiltonian vector fields generates an action of the vector group `ι → ℝ` on `M` by
symplectic diffeomorphisms (`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`): the vector
`v` acts by the composite of the time-`vᵢ` maps of the flows of the `Fᵢ`, in any order. It
restricts to the flow of `Fᵢ` on the `i`-th coordinate axis, preserves `σ` and preserves every
`Fᵢ`, and it is the unique such homomorphism with these restrictions
(`TauCeti.SmoothTwoForm.IsSymplectic.eq_hamiltonianFlowAction`). The action is jointly smooth
(`TauCeti.SmoothTwoForm.IsSymplectic.contMDiff_hamiltonianFlowAction_uncurry`), and the orbit map
`v ↦ v • x` has derivative `w ↦ ∑ i, wᵢ X_{Fᵢ}(v • x)`
(`TauCeti.SmoothTwoForm.IsSymplectic.mfderiv_hamiltonianFlowAction_apply`). Along a line the action
is itself a Hamiltonian flow: `t ↦ (t • v) • x` is the flow line through `x` of the combination
`v ⬝ᵥ F = ∑ i, vᵢ Fᵢ`
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_hamiltonianVectorField_dotProduct`), so `v` acts by
the time-one map of that flow. In particular every combination `v ⬝ᵥ F` has a complete
Hamiltonian vector field, and any two combinations Poisson-commute
(`TauCeti.SmoothTwoForm.IsSymplectic.isCompleteVectorField_hamiltonianVectorField_dotProduct`,
`TauCeti.SmoothTwoForm.poissonBracket_dotProduct_eq_zero`). So the flow action only
depends on the functions through their linear combinations: if a second such family `G` satisfies
`w ⬝ᵥ G = v ⬝ᵥ F`, then `w` acts through `G` as `v` acts through `F`, and for a linear
recombination `G = A F` by a matrix `A` the vector `w` acts through `G` as `w A` acts through `F`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_apply_of_eq_mulVec`). On an open
subset `V` where the restrictions of the `Fᵢ` still
have complete Hamiltonian vector fields, the flow action of the restricted family is the
restriction of the flow action of `F`
(`TauCeti.SmoothTwoForm.IsSymplectic.coe_hamiltonianFlowAction_mpullback_subtype_val_apply`). This
needs no completeness on `M`: there `t • v` moves the points of `V` along the maximal flow of
`v ⬝ᵥ F`
(`IsSymplectic.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val`).
More generally, for maps
`h : N → (ι → ℝ)` and `g : N → M` the map `n ↦ h n • g n` pulls `σ` back to
`g^* σ + ∑ᵢ d(Fᵢ ∘ g) ∧ dhᵢ`
(`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_comp`), since each `h n`
acts by a symplectomorphism preserving `F` and the `X_{Fᵢ}` are pairwise `σ`-orthogonal. For a
section `s` of `F`, moving `s` by `h` thus changes `s^* σ` by the exact form `∑ᵢ dcᵢ ∧ dhᵢ`
(`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_section`). For a
completely integrable system `F` (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) that is a proper
map, the completeness hypothesis holds
(`IsIntegrableSystem.isCompleteVectorField_hamiltonianVectorField_of_isProperMap`), and this is the
action of `ℝⁿ` on the fibres of `F` from which the Liouville–Arnold theorem identifies a compact
connected regular fibre with a torus.

## Main results

* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback_globalFlow`: for closed `σ`, the
  flow of a complete Hamiltonian vector field satisfies `ψₜ^* σ = σ`.
* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback_flowOf_apply`: for closed `σ`, the
  maximal flow of a Hamiltonian vector field preserves `σ` wherever it is defined.
* `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField` and
  `TauCeti.SmoothTwoForm.eval₂_mfderiv_timeDependentFlowOf_of_isHamiltonianVectorField`: for closed
  `σ`, the time-dependent flow of a family of Hamiltonian vector fields preserves `σ` wherever it
  is defined.
* `TauCeti.SmoothTwoForm.IsSymplectic.isSymplectomorphism_timeDependentFlowMFDerivEquiv`: for
  symplectic `σ`, the linearized time-dependent Hamiltonian flow is a linear symplectomorphism.
* `TauCeti.SmoothTwoForm.IsFirstIntegral.apply_globalFlow`: complete Hamiltonian flows preserve
  first integrals.
* `TauCeti.SmoothTwoForm.IsNondegenerate.apply_globalFlow_hamiltonianVectorField`: symplectic maps
  preserving `g` commute with the flow of `g`.
* `TauCeti.SmoothTwoForm.IsSymplectic.mfderiv_flowOf_apply_hamiltonianVectorField`: if
  `{g, f} = 0`, the maximal flow of `f` carries the Hamiltonian vector field of `g` to itself.
* `TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm`: if `{g, f} = 0`, the maximal flows of
  `f` and `g` commute wherever their composites are defined along a segment of times.
* `TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm_of_isOpen`: the same, when `{g, f}`
  vanishes only on an open set containing the points of the rectangle of times, and
  `IsSymplectic.mfderiv_flowOf_apply_hamiltonianVectorField_of_isOpen` the corresponding
  transport of the Hamiltonian vector field of `g`.
* `TauCeti.SmoothTwoForm.IsSymplectic.commute_globalFlowDiffeomorph`: if `{g, f} = 0`, the complete
  flows of `f` and `g` commute.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`: the action of `ι → ℝ` generated by
  pairwise Poisson-commuting Hamiltonian flows, with
  `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_single`,
  `TauCeti.SmoothTwoForm.IsSymplectic.eq_hamiltonianFlowAction`,
  `TauCeti.SmoothTwoForm.IsSymplectic.mpullback_hamiltonianFlowAction` and
  `TauCeti.SmoothTwoForm.IsSymplectic.apply_hamiltonianFlowAction`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAddAction`: the same action packaged as an
  `AddAction` of `ι → ℝ` on `M`, giving access to Mathlib's orbit and stabilizer API.
* `TauCeti.SmoothTwoForm.IsSymplectic.contMDiff_hamiltonianFlowAction_uncurry` and
  `TauCeti.SmoothTwoForm.IsSymplectic.mfderiv_hamiltonianFlowAction_apply`: the action is jointly
  smooth, and the derivative of an orbit map is spanned by the Hamiltonian vector fields.
* `TauCeti.SmoothTwoForm.IsSymplectic.isMIntegralCurve_hamiltonianFlowAction_smul` and
  `TauCeti.SmoothTwoForm.IsSymplectic.flowOf_hamiltonianVectorField_dotProduct`: the action of
  `t • v` is the time-`t` map of the Hamiltonian flow of `v ⬝ᵥ F`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_apply_eq_of_dotProduct_eq` and
  `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_apply_of_eq_mulVec`: two families with
  a common linear combination act alike, so `w` acts through `A F` as `w A` acts through `F`.
* `TauCeti.SmoothTwoForm.IsSymplectic.coe_hamiltonianFlowAction_mpullback_subtype_val_apply`: on
  an open subset where the restricted flows are complete, the flow action of the restricted family
  is the restriction of the flow action.
* `IsSymplectic.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val`: on such
  an open subset, with no completeness on `M`, the restricted action of `t • v` is the maximal
  flow of `v ⬝ᵥ F` for time `t`.
* `TauCeti.SmoothTwoForm.IsSymplectic.mfderiv_hamiltonianFlowAction_comp` and
  `TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_comp`: the derivative of
  a map `n ↦ h n • g n`, and its pullback `(h • g)^* σ = g^* σ + ∑ᵢ d(Fᵢ ∘ g) ∧ dhᵢ`.
* `TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_section`: moving a
  section `s` of `F` by `h` adds `∑ᵢ dcᵢ ∧ dhᵢ` to `s^* σ`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Chapter 8 (Hamiltonian flows preserve the symplectic structure)
  and Section 49 (the action of commuting flows in the Liouville–Arnold theorem).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18 (Hamiltonian vector fields and integrable systems).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.44 (commuting flows, on the times where the composites are defined).
-/

public section

noncomputable section

open Filter Function
open scoped ContDiff Manifold Matrix Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ} {X : (x : M) → TangentSpace I x}

/-! ### Hamiltonian flows preserve first integrals -/

/-- **Complete Hamiltonian flows preserve first integrals.** A differentiable first integral `g`
of a `C²` Hamiltonian `f` is constant along the flow of a complete Hamiltonian vector field of
`f`. -/
theorem IsFirstIntegral.apply_globalFlow (hg : σ.IsFirstIntegral f g) (hσ : σ.IsNondegenerate)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg' : MDifferentiable I 𝓘(ℝ) g)
    (hv : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, σ.hamiltonianVectorField f y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (σ.hamiltonianVectorField f)) (t : ℝ) (x : M) :
    g (globalFlow _ hv hc t x) = g x := by
  rw [globalFlow_apply]
  exact hg.apply_maximalIntegralCurve hσ hf hg' (hc.mem_maximalIntegralCurveInterval x t)

/-! ### Symplectic maps commute with Hamiltonian flows -/

/-- **Symplectic maps preserving a function commute with its Hamiltonian flow.** Let `σ` be
nondegenerate and let `φ` be a smooth map such that `φ^* σ = σ` and `g ∘ φ = g`. Then `φ` carries
the Hamiltonian vector field of `g` to itself, and so commutes with the flow of a complete
Hamiltonian vector field of `g`. -/
theorem IsNondegenerate.apply_globalFlow_hamiltonianVectorField (h : σ.IsNondegenerate)
    {φ : M → M} (hφ : ContMDiff I I ∞ φ) (hφσ : SmoothForm.mpullback φ hφ σ = σ)
    (hg : MDifferentiable I 𝓘(ℝ) g) (hgφ : g ∘ φ = g)
    (hv : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, σ.hamiltonianVectorField g y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (σ.hamiltonianVectorField g)) (t : ℝ) (x : M) :
    φ (globalFlow _ hv hc t x) = globalFlow _ hv hc t (φ x) := by
  -- Since `φ^* σ = σ` and `σ` is nondegenerate, every differential of `φ` is injective, hence
  -- surjective in finite dimension.
  have hφd (y : M) : Surjective (mfderiv I I φ y) :=
    h.surjective_of_eval₂_map fun u v ↦ by rw [← SmoothForm.eval₂_mpullback φ hφ, hφσ]
  -- `t ↦ φ (ψₜ x)` is an integral curve of `X_g`, because `dφ (X_g) = X_{g ∘ φ} ∘ φ = X_g ∘ φ`.
  have hγ := isMIntegralCurve_iff_isMIntegralCurveOn.2
    (((isMIntegralCurve_globalFlow hv hc x).isMIntegralCurveOn Set.univ).map_of_mfderiv_eq
      (fun _ _ ↦ (hφ _).mdifferentiableAt (by simp)) fun s _ ↦ by
        simpa only [hgφ] using h.mfderiv_hamiltonianVectorField_comp h hφ hφσ (hφd _) (hg (φ _)))
  simpa only [comp_apply, Flow.map_zero_apply] using
    (globalFlow_eq_of_isMIntegralCurve hv hc hγ t).symm

/-! ### Hamiltonian flows are symplectic -/

variable [I.Boundaryless]

/-- **Hamiltonian flows are symplectic.** For a closed two-form `σ`, the flow `ψ` of a complete
`C¹` Hamiltonian vector field of a `C²` function satisfies `ψₜ^* σ = σ` for every time `t`, since
`ι_X σ = -df` is closed. No nondegeneracy is needed. -/
theorem IsHamiltonianVectorField.mpullback_globalFlow (hX : σ.IsHamiltonianVectorField f X)
    (hσ : σ.IsClosed) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : IsCompleteVectorField X)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (t : ℝ) :
    TauCeti.mpullback I I (globalFlow X hv hc t) σ.val = σ.val :=
  TauCeti.mpullback_globalFlow_of_mextDeriv_interior_eq_zero hc hv hσ
    (by rw [isHamiltonianVectorField_iff_interior_eq.1 hX, mextDeriv_neg,
      mextDeriv_mextDeriv_ofFunction hf, neg_zero]) t

omit [BoundarylessManifold I M] in
/-- **Local Hamiltonian flows are symplectic.** For a closed two-form `σ` and a `C¹` Hamiltonian
vector field `X` of a `C²` function, the time-`t` map of the maximal flow `φ` of `X` satisfies
`(φₜ^* σ)ₓ = σₓ` wherever the flow through `x` is defined at time `t`. Neither completeness nor
nondegeneracy is needed. -/
theorem IsHamiltonianVectorField.mpullback_flowOf_apply (hX : σ.IsHamiltonianVectorField f X)
    (hσ : σ.IsClosed) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain X) :
    TauCeti.mpullback I I (flowOf X t) σ.val x = σ.val x :=
  TauCeti.mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero hv hσ
    (by rw [isHamiltonianVectorField_iff_interior_eq.1 hX, mextDeriv_neg,
      mextDeriv_mextDeriv_ofFunction hf, neg_zero]) hx

omit [BoundarylessManifold I M] in
/-- **Time-dependent Hamiltonian flows are symplectic, where they are defined.** Let `σ` be a
closed two-form and `X` a jointly `C¹` time-dependent vector field such that, at every time `u`
between `s` and `t`, `X u` is a Hamiltonian vector field of a `C²` function `H u`. If the flow from
`(s, x)` is defined up to time `t`, then `(φ_{s,t}^* σ)ₓ = σₓ`, since every `ι_{X u} σ = -d(H u)` is
closed. Neither completeness nor nondegeneracy is needed. -/
theorem mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField {H : ℝ → M → ℝ}
    {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ}
    (hX : ∀ u ∈ Set.uIcc s t, σ.IsHamiltonianVectorField (H u) (X u)) (hσ : σ.IsClosed)
    (hH : ∀ u ∈ Set.uIcc s t, ContMDiff I 𝓘(ℝ) 2 (H u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    TauCeti.mpullback I I (timeDependentFlowOf X s t) σ.val x = σ.val x :=
  TauCeti.mpullback_timeDependentFlowOf_apply_of_mextDeriv_interior_eq_zero hv σ.mdifferentiable
    ((SmoothForm.isClosed_def σ).1 hσ)
    (fun u hu ↦ by
      rw [isHamiltonianVectorField_iff_interior_eq.1 (hX u hu), mextDeriv_neg,
        mextDeriv_mextDeriv_ofFunction (hH u hu), neg_zero])
    h

omit [BoundarylessManifold I M] in
/-- **The linearized time-dependent Hamiltonian flow preserves the form, where it is defined.**
Under the hypotheses of
`TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField`, the
differential of `φ_{s,t}` at `x` satisfies `σ(dφ_{s,t} a, dφ_{s,t} b) = σ(a, b)` for all tangent
vectors `a` and `b` at `x`. -/
theorem eval₂_mfderiv_timeDependentFlowOf_of_isHamiltonianVectorField {H : ℝ → M → ℝ}
    {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ}
    (hX : ∀ u ∈ Set.uIcc s t, σ.IsHamiltonianVectorField (H u) (X u)) (hσ : σ.IsClosed)
    (hH : ∀ u ∈ Set.uIcc s t, ContMDiff I 𝓘(ℝ) 2 (H u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) (a b : TangentSpace I x) :
    σ.eval₂ (timeDependentFlowOf X s t x) (mfderiv I I (timeDependentFlowOf X s t) x a)
        (mfderiv I I (timeDependentFlowOf X s t) x b) =
      σ.eval₂ x a b := by
  have h' := congrArg (fun α ↦ α ![a, b])
    (mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField hX hσ hH hv h)
  simpa only [mpullback_apply_pair, SmoothBundleForm.eval₂_apply] using h'

omit [BoundarylessManifold I M] in
/-- **Time-dependent Hamiltonian flows are symplectic.** For a closed two-form `σ` and a jointly
`C¹` time-dependent vector field `X` with complete suspension, such that each `X t` is a
Hamiltonian vector field of a `C²` function `H t`, the time-dependent flow satisfies
`φ_{s,t}^* σ = σ` for all times `s` and `t`, since every `ι_{X t} σ = -d(H t)` is closed. No
nondegeneracy is needed. -/
theorem mpullback_timeDependentFlowOf_of_isHamiltonianVectorField {H : ℝ → M → ℝ}
    {X : ℝ → (x : M) → TangentSpace I x} (hX : ∀ t, σ.IsHamiltonianVectorField (H t) (X t))
    (hσ : σ.IsClosed) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField (timeDependentSuspensionField X))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) (s t : ℝ) :
    TauCeti.mpullback I I (timeDependentFlowOf X s t) σ.val = σ.val :=
  funext fun _ ↦ mpullback_timeDependentFlowOf_apply_of_isHamiltonianVectorField
    (fun u _ ↦ hX u) hσ (fun u _ ↦ hH u) hv
    (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _))

/-! ### The linearized time-dependent Hamiltonian flow is symplectic -/

namespace IsSymplectic

variable (hσ : σ.IsSymplectic)
include hσ

/-- **The linearized Hamiltonian flow is symplectic.** For a symplectic form `σ` and a jointly
`C¹` field of Hamiltonian vector fields with complete suspension, every differential
`dφ_{s, t}(x) : T_x M → T_{φ_{s, t} x} M` of the time-dependent flow is a linear
symplectomorphism. -/
theorem isSymplectomorphism_timeDependentFlowMFDerivEquiv {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M) :
    SymplecticForm.IsSymplectomorphism (hσ.isNondegenerate.symplecticFormAt x)
      (hσ.isNondegenerate.symplecticFormAt
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t x))
      (timeDependentFlowMFDerivEquiv hc le_rfl hX s t x).toLinearEquiv := by
  refine SymplecticForm.isSymplectomorphism_iff.2 fun a b ↦ ?_
  simpa only [IsNondegenerate.symplecticFormAt_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    timeDependentFlowMFDerivEquiv_apply] using
    eval₂_mfderiv_timeDependentFlowOf_of_isHamiltonianVectorField (s := s) (t := t)
      (fun u _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H u))
      hσ.isClosed (fun u _ ↦ hH u) hX (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _)) a b

/-- **Twisted structures stay tame.** For a symplectic form `σ`, if `σ` tames a structure `J` at
`φ_{s, t} x`, it tames the structure `J' = (dφ_{s, t})⁻¹ J dφ_{s, t}` carried back to `x` along the
linearized flow. -/
theorem tames_transport_timeDependentFlowMFDerivEquiv_symm {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M)
    {J : AlmostComplexStructure (TangentSpace I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t x))}
    (hJ : (hσ.isNondegenerate.symplecticFormAt _).Tames J) :
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J.transport
      (timeDependentFlowMFDerivEquiv hc le_rfl hX s t x).toLinearEquiv.symm) :=
  SymplecticForm.isSymplectomorphism_iff_transport_eq.1
    (hσ.isSymplectomorphism_timeDependentFlowMFDerivEquiv hH hc hX s t x).symm ▸ hJ.transport _

/-- **Twisted structures stay compatible.** For a symplectic form `σ`, if `J` is compatible with
`σ` at `φ_{s, t} x`, so is the structure `J' = (dφ_{s, t})⁻¹ J dφ_{s, t}` carried back to `x` along
the linearized flow. -/
theorem compatible_transport_timeDependentFlowMFDerivEquiv_symm {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M)
    {J : AlmostComplexStructure (TangentSpace I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t x))}
    (hJ : (hσ.isNondegenerate.symplecticFormAt _).Compatible J) :
    (hσ.isNondegenerate.symplecticFormAt x).Compatible (J.transport
      (timeDependentFlowMFDerivEquiv hc le_rfl hX s t x).toLinearEquiv.symm) :=
  SymplecticForm.isSymplectomorphism_iff_transport_eq.1
    (hσ.isSymplectomorphism_timeDependentFlowMFDerivEquiv hH hc hX s t x).symm ▸ hJ.transport _

end IsSymplectic

/-! ### Poisson-commuting local Hamiltonian flows commute -/

namespace IsSymplectic

variable (hσ : σ.IsSymplectic)
include hσ

/-- **Local Hamiltonian flows carry the Hamiltonian vector fields of local first integrals to
themselves.** Let `σ` be symplectic, let `f` be a `C³` function and let `g` be a function
differentiable on an open set `W` on which `{g, f} = 0`. If the maximal flow `φ` of the Hamiltonian
vector field of `f` through `x` is defined at time `s` and stays in `W` at every time between `0`
and `s`, then the differential of `φₛ` at `x` sends `X_g(x)` to `X_g(φₛ x)`. The flow need not be
complete. -/
theorem mfderiv_flowOf_apply_hamiltonianVectorField_of_isOpen (hf : ContMDiff I 𝓘(ℝ) 3 f)
    {W : Set M} (hW : IsOpen W) (hg : ∀ y ∈ W, MDifferentiableAt I 𝓘(ℝ) g y)
    (hfg : ∀ y ∈ W, σ.poissonBracket g f y = 0) {s : ℝ} {x : M}
    (hx : (s, x) ∈ flowDomain (σ.hamiltonianVectorField f))
    (hxW : Set.MapsTo (fun u ↦ flowOf (σ.hamiltonianVectorField f) u x) (Set.uIcc 0 s) W) :
    mfderiv I I (flowOf (σ.hamiltonianVectorField f) s) x (σ.hamiltonianVectorField g x) =
      σ.hamiltonianVectorField g (flowOf (σ.hamiltonianVectorField f) s x) := by
  set φ := flowOf (σ.hamiltonianVectorField f) s
  set D := mfderiv I I φ x
  have hv : ContMDiff I I.tangent 2
      (fun y ↦ (⟨y, σ.hamiltonianVectorField f y⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField (by simp) (by norm_num [hf])
  have hv1 := hv.of_le one_le_two
  have hφ : MDifferentiableAt I I φ x :=
    (contMDiffAt_flowOf_comp (n := 1) le_rfl hv1 contMDiffAt_const contMDiffAt_id
      hx).mdifferentiableAt one_ne_zero
  -- The time-`s` map preserves `σ` at `x`.
  have hσφ (u v : TangentSpace I x) :
      SmoothBundleForm.eval₂ σ (φ x) (D u) (D v) = SmoothBundleForm.eval₂ σ x u v := by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, ← mpullback_apply_pair,
      (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField f).mpullback_flowOf_apply
        hσ.isClosed (hf.of_le (by norm_num)) hv1 hx]
  -- It preserves `g` near `x`: the trajectories over `[0, s]` of the points near `x` stay in `W`,
  -- where `g` is stationary along `X_f`. So `dg_{φₛ x} ∘ D = dg_x`.
  have hgφ : g ∘ φ =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_mem_flowDomain_and_mapsTo_flowOf hv1 hW hx hxW] with y ⟨hy, hyW⟩
    have h := IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero
      ((isMIntegralCurveOn_flowOf hv1 y).mono (uIcc_subset_setOf_mem_flowDomain hy))
      isPreconnected_uIcc (fun u hu ↦ hg _ (hyW hu))
      (fun u hu ↦ by rw [← neg_eq_zero, ← poissonBracket_eq_neg_mvfderiv]; exact hfg _ (hyW hu))
      Set.left_mem_uIcc Set.right_mem_uIcc
    rwa [flowOf_zero] at h
  have hdg (v : TangentSpace I x) : mvfderiv I g (φ x) (D v) = mvfderiv I g x v := by
    rw [← mvfderiv_comp_apply x (hg _ (hxW Set.right_mem_uIcc)) hφ v, hgφ.mvfderiv_eq]
  exact hσ.isNondegenerate.map_hamiltonianVectorField_of_eval₂ hσ.isNondegenerate
    (hσ.isNondegenerate.surjective_of_eval₂_map hσφ _) hσφ hdg

/-- **Local Hamiltonian flows carry the Hamiltonian vector fields of first integrals to
themselves.** Let `σ` be symplectic, let `f` be a `C³` function and let `g` be a differentiable
first integral of `f`. Wherever the maximal flow `φ` of the Hamiltonian vector field of `f`
through `x` is defined at time `s`, the differential of `φₛ` at `x` sends `X_g(x)` to `X_g(φₛ x)`.
The flow need not be complete. -/
theorem mfderiv_flowOf_apply_hamiltonianVectorField (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hg : MDifferentiable I 𝓘(ℝ) g) (hfg : σ.IsFirstIntegral f g) {s : ℝ} {x : M}
    (hx : (s, x) ∈ flowDomain (σ.hamiltonianVectorField f)) :
    mfderiv I I (flowOf (σ.hamiltonianVectorField f) s) x (σ.hamiltonianVectorField g x) =
      σ.hamiltonianVectorField g (flowOf (σ.hamiltonianVectorField f) s x) :=
  hσ.mfderiv_flowOf_apply_hamiltonianVectorField_of_isOpen hf isOpen_univ (fun y _ ↦ hg y)
    (fun y _ ↦ isFirstIntegral_iff.1 hfg y) hx (Set.mapsTo_univ _ _)

/-- **Locally Poisson-commuting local Hamiltonian flows commute.** Let `σ` be symplectic, let `f`
be a `C³` function and `g` a `C²` function, and write `φ` and `ψ` for the maximal flows of their
Hamiltonian vector fields. Let `W` be an open set on which `{g, f} = 0`. Suppose that for every time
`u` between `0` and `t` the flow `ψ` through `x` is defined at time `u`, and `φ` through `ψᵤ x` is
defined at time `s` and stays in `W` at every time between `0` and `s`. Then `ψ` through `φₛ x` is
defined at time `t`, and `ψₜ (φₛ x) = φₛ (ψₜ x)`. No completeness is assumed, and the bracket only
has to vanish on an open set containing the points `φᵥ (ψᵤ x)` of the rectangle of times. The
hypotheses also hold for every `s'` between `0` and `s` and `t'` between `0` and `t`, so
`ψ_{t'}` through `φ_{s'} x` is defined and commutes with `φ_{s'}` there too. -/
theorem flowOf_flowOf_comm_of_isOpen (hf : ContMDiff I 𝓘(ℝ) 3 f) (hg : ContMDiff I 𝓘(ℝ) 2 g)
    {W : Set M} (hW : IsOpen W) (hfg : ∀ y ∈ W, σ.poissonBracket g f y = 0) {s t : ℝ} {x : M}
    (h : ∀ u ∈ Set.uIcc 0 t, (u, x) ∈ flowDomain (σ.hamiltonianVectorField g) ∧
      (s, flowOf (σ.hamiltonianVectorField g) u x) ∈ flowDomain (σ.hamiltonianVectorField f) ∧
      Set.MapsTo (fun v ↦
        flowOf (σ.hamiltonianVectorField f) v (flowOf (σ.hamiltonianVectorField g) u x))
        (Set.uIcc 0 s) W) :
    (t, flowOf (σ.hamiltonianVectorField f) s x) ∈ flowDomain (σ.hamiltonianVectorField g) ∧
      flowOf (σ.hamiltonianVectorField g) t (flowOf (σ.hamiltonianVectorField f) s x) =
        flowOf (σ.hamiltonianVectorField f) s (flowOf (σ.hamiltonianVectorField g) t x) := by
  set X := σ.hamiltonianVectorField f
  set Y := σ.hamiltonianVectorField g
  have hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField (by simp) (hf.of_le (by norm_num))
  have hY : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField (by simp) (by norm_num [hg])
  -- The times `u` at which `ψᵤ x` is defined and its `φ`-trajectory stays in `W` up to time `s`
  -- form an open set `J` containing `[0, t]`.
  set U : Set M := {y | (s, y) ∈ flowDomain X ∧ Set.MapsTo (fun v ↦ flowOf X v y) (Set.uIcc 0 s) W}
  set J : Set ℝ := {u | (u, x) ∈ flowDomain Y ∧ flowOf Y u x ∈ U}
  have hJ : IsOpen J := by
    have hA : IsOpen {u : ℝ | (u, x) ∈ flowDomain Y} :=
      (isOpen_flowDomain hY).preimage (continuous_id.prodMk continuous_const)
    have hU : IsOpen U := isOpen_iff_eventually.2 fun y hy ↦
      eventually_mem_flowDomain_and_mapsTo_flowOf hX hW hy.1 hy.2
    exact (isMIntegralCurveOn_flowOf hY x).continuousOn.isOpen_inter_preimage hA hU
  -- Hence some open interval `(a, b) ⊆ J` contains `[0, t]`.
  obtain ⟨a, b, hsub, hab⟩ := hJ.exists_Ioo_subset_of_uIcc_subset h
  have h0 : (0 : ℝ) ∈ Set.Ioo a b := hsub Set.left_mem_uIcc
  have ht : t ∈ Set.Ioo a b := hsub Set.right_mem_uIcc
  -- On `(a, b)`, the curve `u ↦ φₛ (ψᵤ x)` is an integral curve of `Y` starting at `φₛ x`,
  -- because the differential of `φₛ` carries `Y` to `Y`.
  have hγ : IsMIntegralCurveOn (flowOf X s ∘ fun u ↦ flowOf Y u x) Y (Set.Ioo a b) :=
    ((isMIntegralCurveOn_flowOf hY x).mono fun u hu ↦ (hab hu).1).map_of_mfderiv_eq
      (fun u hu ↦ (contMDiffAt_flowOf_comp (n := 1) le_rfl hX contMDiffAt_const contMDiffAt_id
        (hab hu).2.1).mdifferentiableAt one_ne_zero)
      fun u hu ↦ hσ.mfderiv_flowOf_apply_hamiltonianVectorField_of_isOpen hf hW
        (fun y _ ↦ (hg.mdifferentiable two_ne_zero) y) hfg (hab hu).2.1 (hab hu).2.2
  have hγ0 : (flowOf X s ∘ fun u ↦ flowOf Y u x) 0 = flowOf X s x := by
    rw [Function.comp_apply, flowOf_zero]
  refine ⟨mem_flowDomain.2 (hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve hY h0 hγ0 ht

/-- **Poisson-commuting local Hamiltonian flows commute.** Let `σ` be symplectic, let `f` be a
`C³` function and let `g` be a `C²` first integral of `f`, `{g, f} = 0`, and write `φ` and `ψ`
for the maximal flows of their Hamiltonian vector fields. Suppose that for every time `u` between
`0` and `t` the flow `ψ` through `x` is defined at time `u`, and `φ` through `ψᵤ x` is defined at
time `s`. Then `ψ` through `φₛ x` is defined at time `t`, and `ψₜ (φₛ x) = φₛ (ψₜ x)`. No
completeness is assumed. When `{g, f}` only vanishes on an open set containing the points
`φᵥ (ψᵤ x)` of the rectangle of times, this is
`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_flowOf_comm_of_isOpen`.

The hypothesis on the whole segment of times cannot be weakened to the existence of the two
composites. On the cotangent bundle of the universal cover `ζ ↦ exp ζ` of `ℝ² ∖ {0}`, the lifts
of the momenta `p₁` and `p₂` Poisson-commute and their flows cover the translations in `q₁` and
`q₂`, but the two composites move a point along opposite sides of a square around the puncture and
end at different lifts of the same corner. This counterexample is formalised as
`TauCeti.Examples.CommutingFlow.not_forall_flowOf_flowOf_comm`. -/
theorem flowOf_flowOf_comm (hf : ContMDiff I 𝓘(ℝ) 3 f) (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hfg : σ.IsFirstIntegral f g) {s t : ℝ} {x : M}
    (h : ∀ u ∈ Set.uIcc 0 t, (u, x) ∈ flowDomain (σ.hamiltonianVectorField g) ∧
      (s, flowOf (σ.hamiltonianVectorField g) u x) ∈ flowDomain (σ.hamiltonianVectorField f)) :
    (t, flowOf (σ.hamiltonianVectorField f) s x) ∈ flowDomain (σ.hamiltonianVectorField g) ∧
      flowOf (σ.hamiltonianVectorField g) t (flowOf (σ.hamiltonianVectorField f) s x) =
        flowOf (σ.hamiltonianVectorField f) s (flowOf (σ.hamiltonianVectorField g) t x) :=
  hσ.flowOf_flowOf_comm_of_isOpen hf hg isOpen_univ
    (fun y _ ↦ isFirstIntegral_iff.1 hfg y)
    fun u hu ↦ ⟨(h u hu).1, (h u hu).2, Set.mapsTo_univ _ _⟩

end IsSymplectic

/-! ### Poisson-commuting Hamiltonian flows commute -/

namespace IsSymplectic

variable (hσ : σ.IsSymplectic)
include hσ

/-- **The time-`t` maps of a Hamiltonian flow are symplectic diffeomorphisms.** For a symplectic
form `σ` and a smooth function `f` with complete Hamiltonian vector field, every time-`t` map
`ψₜ` of its flow satisfies `ψₜ^* σ = σ`. -/
@[simp]
theorem mpullback_globalFlowDiffeomorph (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompleteVectorField (σ.hamiltonianVectorField f))
    (hv : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField f y⟩ : TangentBundle I M))) (t : ℝ) :
    SmoothForm.mpullback (globalFlowDiffeomorph hc le_top hv t)
      (globalFlowDiffeomorph hc le_top hv t).contMDiff σ = σ := by
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback]
  convert
    (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField f).mpullback_globalFlow
      hσ.isClosed (hf.of_le (by simp)) hc (hv.of_le (by simp)) t using 3
  ext x
  rw [globalFlowDiffeomorph_apply]

/-- **Poisson-commuting Hamiltonian flows commute.** For a symplectic form `σ` and smooth functions
`f` and `g` with complete Hamiltonian vector fields, if `g` is a first integral of `f`,
`{g, f} = 0`, then the time-`s` map of the flow of `f` commutes with the time-`t` map of the flow
of `g`. -/
theorem commute_globalFlowDiffeomorph (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hfg : σ.IsFirstIntegral f g) (hcf : IsCompleteVectorField (σ.hamiltonianVectorField f))
    (hcg : IsCompleteVectorField (σ.hamiltonianVectorField g))
    (hvf : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField f y⟩ : TangentBundle I M)))
    (hvg : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField g y⟩ : TangentBundle I M))) (s t : ℝ) :
    Commute (globalFlowDiffeomorph hcf le_top hvf s) (globalFlowDiffeomorph hcg le_top hvg t) := by
  refine Diffeomorph.ext fun x ↦ ?_
  simp only [Diffeomorph.mul_apply, globalFlowDiffeomorph_apply]
  rw [← flowOf_eq_globalFlow _ hcf, ← flowOf_eq_globalFlow _ hcg]
  exact (hσ.flowOf_flowOf_comm (hf.of_le (by simp)) (hg.of_le (by simp)) hfg
    fun u _ ↦ ⟨hcg.mem_flowDomain u x, hcf.mem_flowDomain s _⟩).2.symm

/-! ### The action generated by Poisson-commuting Hamiltonian flows -/

variable {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
include hF in
/-- The Hamiltonian vector fields of the components of a smooth family of functions are smooth. -/
private theorem contMDiff_hamiltonianVectorField_apply (i : ι) :
    ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (F · i) y⟩ : TangentBundle I M)) :=
  hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl
    (by simpa using contMDiff_pi_module_iff.1 hF i)

include hF hcomm hc in
/-- **The action of `ι → ℝ` generated by Poisson-commuting Hamiltonian flows.** Let `σ` be
symplectic and let `F : M → (ι → ℝ)` be a smooth finite family of pairwise Poisson-commuting
functions whose Hamiltonian vector fields are complete. Their flows pairwise commute, so `v : ι → ℝ`
acts on `M` by the composite, in any order, of the time-`vᵢ` maps of the flows of the `Fᵢ`. This
is a homomorphism to the group of smooth self-diffeomorphisms of `M`, written additively as for
`AddAction.toPermHom`: `v + w` acts as `v` after `w`. -/
def hamiltonianFlowAction : (ι → ℝ) →+ Additive (M ≃ₘ^∞⟮I, I⟯ M) :=
  AddMonoidHom.noncommPiCoprod
    (fun i ↦ globalFlowDiffeomorphHom (hc i) le_top
      (contMDiff_hamiltonianVectorField_apply hσ hF i))
    fun i j _ s t ↦ (addCommute_iff_eq _ _).2 <| Additive.toMul.injective <| by
      simpa only [toMul_add, toMul_globalFlowDiffeomorphHom] using
        (hσ.commute_globalFlowDiffeomorph (contMDiff_pi_module_iff.1 hF i)
          (contMDiff_pi_module_iff.1 hF j) (isFirstIntegral_iff.2 fun x ↦ hcomm j i x) (hc i)
          (hc j) (contMDiff_hamiltonianVectorField_apply hσ hF i)
          (contMDiff_hamiltonianVectorField_apply hσ hF j) s t).eq

/-- **The Hamiltonian flow action restricts to the flows on the coordinate axes.** The vector `t eᵢ`
acts by the time-`t` map of the flow of `Fᵢ`. -/
theorem hamiltonianFlowAction_single [DecidableEq ι] (i : ι) (t : ℝ)
    (hv : ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (F · i) y⟩ : TangentBundle I M))) :
    hσ.hamiltonianFlowAction hF hcomm hc (Pi.single i t) =
      globalFlowDiffeomorphHom (hc i) le_top hv t :=
  AddMonoidHom.noncommPiCoprod_single (N := fun _ ↦ ℝ) _ i t

/-- The vector `t eᵢ` moves each point along the flow of `Fᵢ` for time `t`. -/
theorem hamiltonianFlowAction_single_apply [DecidableEq ι] (i : ι) (t : ℝ)
    (hv : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (F · i) y⟩ : TangentBundle I M))) (x : M) :
    (hσ.hamiltonianFlowAction hF hcomm hc (Pi.single i t)).toMul x =
      globalFlow (σ.hamiltonianVectorField (F · i)) hv (hc i) t x := by
  rw [hσ.hamiltonianFlowAction_single hF hcomm hc i t
    (contMDiff_hamiltonianVectorField_apply hσ hF i), toMul_globalFlowDiffeomorphHom,
    globalFlowDiffeomorph_apply]

/-- **Uniqueness of the Hamiltonian flow action.** A homomorphism from `ι → ℝ` to the smooth
self-diffeomorphisms of `M` that sends each vector `t eᵢ` to the time-`t` map of the flow of `Fᵢ`
is the Hamiltonian flow action. -/
theorem eq_hamiltonianFlowAction [DecidableEq ι] (Φ : (ι → ℝ) →+ Additive (M ≃ₘ^∞⟮I, I⟯ M))
    (hv : ∀ i, ContMDiff I I.tangent (⊤ : ℕ∞)
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (F · i) y⟩ : TangentBundle I M)))
    (hΦ : ∀ i t, Φ (Pi.single i t) = globalFlowDiffeomorphHom (hc i) le_top (hv i) t) :
    Φ = hσ.hamiltonianFlowAction hF hcomm hc :=
  -- Both are determined by their restrictions to the coordinate axes.
  AddMonoidHom.pi_ext fun i t ↦ by rw [hΦ, hσ.hamiltonianFlowAction_single hF hcomm hc i t (hv i)]

/-- Every element of the range of the Hamiltonian flow action has a property `P` of
self-diffeomorphisms that is preserved by the identity and by composition and that every time-`t`
map of the flow of every `Fᵢ` has. -/
private theorem hamiltonianFlowAction_mem (P : (M ≃ₘ^∞⟮I, I⟯ M) → Prop) (hP₁ : P 1)
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hPflow : ∀ i t, P (globalFlowDiffeomorph (hc i) le_top
      (contMDiff_hamiltonianVectorField_apply hσ hF i) t)) (v : ι → ℝ) :
    P (hσ.hamiltonianFlowAction hF hcomm hc v).toMul := by
  let S : AddSubmonoid (Additive (M ≃ₘ^∞⟮I, I⟯ M)) :=
    { carrier := {a | P a.toMul}
      add_mem' := fun ha hb ↦ hPmul _ _ ha hb
      zero_mem' := hP₁ }
  -- The range of `noncommPiCoprod` is generated by the ranges of the flows.
  have hle : AddMonoidHom.mrange (hσ.hamiltonianFlowAction hF hcomm hc) ≤ S :=
    (AddMonoidHom.noncommPiCoprod_mrange (N := fun _ ↦ ℝ) _).trans_le <| iSup_le fun i ↦ by
      rintro _ ⟨t, rfl⟩
      have h := hPflow i t
      rw [← toMul_globalFlowDiffeomorphHom] at h
      exact h
  exact hle ⟨v, rfl⟩

/-- **The Hamiltonian flow action is symplectic.** Every element of `ι → ℝ` acts by a diffeomorphism
`φ` with `φ^* σ = σ`. -/
@[simp]
theorem mpullback_hamiltonianFlowAction (v : ι → ℝ) :
    SmoothForm.mpullback (hσ.hamiltonianFlowAction hF hcomm hc v).toMul
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul.contMDiff σ = σ := by
  refine hσ.hamiltonianFlowAction_mem hF hcomm hc
    (fun a ↦ SmoothForm.mpullback a a.contMDiff σ = σ) ?_ (fun a b ha hb ↦ ?_)
    (fun i t ↦ hσ.mpullback_globalFlowDiffeomorph (contMDiff_pi_module_iff.1 hF i) (hc i) _ t) v
  · simp only [Diffeomorph.coe_one, SmoothForm.mpullback_id, LinearMap.id_apply]
  · simp only [Diffeomorph.coe_mul, SmoothForm.mpullback_comp _ _ b.contMDiff a.contMDiff,
      LinearMap.comp_apply, ha, hb]

/-- **The Hamiltonian flow action preserves the integrals.** Every element of `ι → ℝ` moves each
point within its common level set of the functions `Fᵢ`. -/
theorem apply_hamiltonianFlowAction (v : ι → ℝ) (x : M) :
    F ((hσ.hamiltonianFlowAction hF hcomm hc v).toMul x) = F x := by
  refine congrFun (hσ.hamiltonianFlowAction_mem hF hcomm hc (fun a ↦ F ∘ a = F) rfl
    (fun a b ha hb ↦ ?_) (fun i t ↦ funext fun y ↦ funext fun j ↦ ?_) v) x
  · rw [Diffeomorph.coe_mul, ← comp_assoc, ha, hb]
  · rw [comp_apply, globalFlowDiffeomorph_apply]
    exact (isFirstIntegral_iff.2 fun x ↦ hcomm j i x).apply_globalFlow hσ.isNondegenerate
      ((contMDiff_pi_module_iff.1 hF i).of_le (by simp))
      ((contMDiff_pi_module_iff.1 hF j).mdifferentiable (by simp)) _ (hc i) t y

/-! ### Algebraic and smoothness properties of the Hamiltonian flow action -/

include hF hcomm hc in
/-- **The Hamiltonian flow action as an additive action.** The vector `v : ι → ℝ` acts on `y : M`
by `v +ᵥ y = (hamiltonianFlowAction v) y`. It depends on the hypotheses on `σ` and `F`, so it is
not an instance; it makes Mathlib's orbit and stabilizer API available for this action. -/
abbrev hamiltonianFlowAddAction : AddAction (ι → ℝ) M :=
  AddAction.compHom M (hσ.hamiltonianFlowAction hF hcomm hc)

/-- The zero vector acts as the identity. -/
theorem hamiltonianFlowAction_zero_apply (x : M) :
    (hσ.hamiltonianFlowAction hF hcomm hc 0).toMul x = x :=
  letI := hσ.hamiltonianFlowAddAction hF hcomm hc
  zero_vadd (ι → ℝ) x

/-- The action of `v + w` is the action of `v` after that of `w`. -/
theorem hamiltonianFlowAction_add_apply (v w : ι → ℝ) (x : M) :
    (hσ.hamiltonianFlowAction hF hcomm hc (v + w)).toMul x =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul
        ((hσ.hamiltonianFlowAction hF hcomm hc w).toMul x) :=
  letI := hσ.hamiltonianFlowAddAction hF hcomm hc
  add_vadd v w x

/-- The action of `-v` undoes the action of `v`. -/
theorem hamiltonianFlowAction_neg_apply_apply (v : ι → ℝ) (x : M) :
    (hσ.hamiltonianFlowAction hF hcomm hc (-v)).toMul
        ((hσ.hamiltonianFlowAction hF hcomm hc v).toMul x) = x :=
  letI := hσ.hamiltonianFlowAddAction hF hcomm hc
  neg_vadd_vadd v x

/-- The action of `v` undoes the action of `-v`. -/
theorem hamiltonianFlowAction_apply_neg_apply (v : ι → ℝ) (x : M) :
    (hσ.hamiltonianFlowAction hF hcomm hc v).toMul
        ((hσ.hamiltonianFlowAction hF hcomm hc (-v)).toMul x) = x :=
  letI := hσ.hamiltonianFlowAddAction hF hcomm hc
  vadd_neg_vadd v x

/-- **The Hamiltonian flow action is jointly smooth.** The map `(v, y) ↦ v • y`, where `v : ι → ℝ`
acts by the composite of the time-`vᵢ` maps of the flows of the `Fᵢ`, is smooth on
`(ι → ℝ) × M`. -/
theorem contMDiff_hamiltonianFlowAction_uncurry :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      fun p : (ι → ℝ) × M ↦ (hσ.hamiltonianFlowAction hF hcomm hc p.1).toMul p.2 := by
  classical
  have hv := contMDiff_hamiltonianVectorField_apply hσ hF
  -- Add the coordinate axes one at a time: on `Pi.single j (v j) + w` the action is the flow of
  -- `F j` for time `v j` after the action of `w`.
  have key (s : Finset ι) : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞ fun p : (ι → ℝ) × M ↦
      (hσ.hamiltonianFlowAction hF hcomm hc (∑ i ∈ s, Pi.single i (p.1 i))).toMul p.2 := by
    induction s using Finset.induction_on with
    | empty => simpa using contMDiff_snd
    | insert j s hj ih =>
      have heq : (fun p : (ι → ℝ) × M ↦
          (hσ.hamiltonianFlowAction hF hcomm hc (∑ i ∈ insert j s, Pi.single i (p.1 i))).toMul
            p.2) = fun p ↦ globalFlow (σ.hamiltonianVectorField (F · j))
              ((hv j).of_le (by exact_mod_cast le_top)) (hc j) (p.1 j)
              ((hσ.hamiltonianFlowAction hF hcomm hc (∑ i ∈ s, Pi.single i (p.1 i))).toMul
                p.2) := by
        funext p
        rw [Finset.sum_insert hj, hσ.hamiltonianFlowAction_add_apply hF hcomm hc,
          hσ.hamiltonianFlowAction_single_apply hF hcomm hc]
      rw [heq]
      exact (contMDiff_globalFlow_uncurry (hc j) le_top (hv j)).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contMDiff.comp
          contMDiff_fst).prodMk ih)
  simpa only [Finset.univ_sum_single] using key Finset.univ

/-- **The orbit maps of the Hamiltonian flow action are smooth.** -/
theorem contMDiff_hamiltonianFlowAction_apply (x : M) :
    ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x := by
  -- Elaborating the composite before matching it against the goal avoids a slow unification of
  -- `?g ∘ ?f` with the orbit map.
  have h := (hσ.contMDiff_hamiltonianFlowAction_uncurry hF hcomm hc).comp
    (contMDiff_id.prodMk contMDiff_const :
      ContMDiff 𝓘(ℝ, ι → ℝ) (𝓘(ℝ, ι → ℝ).prod I) ∞ fun v : ι → ℝ ↦ (v, x))
  exact h

/-- The orbit maps of the Hamiltonian flow action are continuous. -/
theorem continuous_hamiltonianFlowAction_apply (x : M) :
    Continuous fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x :=
  (hσ.contMDiff_hamiltonianFlowAction_apply hF hcomm hc x).continuous

/-- **The derivative of an orbit map of the Hamiltonian flow action.** The orbit map
`v ↦ v • x` has derivative `w ↦ ∑ i, wᵢ X_{Fᵢ}(v • x)` at every `v : ι → ℝ`. -/
theorem mfderiv_hamiltonianFlowAction_apply (x : M) (v w : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x) v w =
      ∑ i, w i •
        σ.hamiltonianVectorField (F · i) ((hσ.hamiltonianFlowAction hF hcomm hc v).toMul x) := by
  classical
  set o : (ι → ℝ) → M := fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x with ho
  have hv := contMDiff_hamiltonianVectorField_apply hσ hF
  have hd (u : ι → ℝ) : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I o u :=
    (hσ.contMDiff_hamiltonianFlowAction_apply hF hcomm hc x).mdifferentiableAt (by simp)
  -- Along the `i`-th coordinate axis through `v`, the orbit map is the flow line of `Fᵢ`
  -- through `v • x`.
  have hax (i : ι) : mfderiv 𝓘(ℝ, ι → ℝ) I o v (Pi.single i 1) =
      σ.hamiltonianVectorField (F · i) (o v) := by
    have hcd : HasDerivAt (fun t : ℝ ↦ v + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add v
    have hflow : (o ∘ fun t : ℝ ↦ v + t • Pi.single i 1) = fun t ↦
        globalFlow (σ.hamiltonianVectorField (F · i))
          ((hv i).of_le (by exact_mod_cast le_top)) (hc i) t (o v) := by
      funext t
      simp only [comp_apply, ho, add_comm v, hσ.hamiltonianFlowAction_add_apply hF hcomm hc]
      rw [← Pi.single_smul', smul_eq_mul, mul_one,
        hσ.hamiltonianFlowAction_single_apply hF hcomm hc]
    have hvel := Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (isMIntegralCurve_globalFlow ((hv i).of_le (by exact_mod_cast le_top)) (hc i) (o v)
        0).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    rw [Manifold.curveVelocityWithin_univ] at hvel
    have h1 := MDifferentiableAt.curveVelocity_comp_mfderiv (hd _) hcd
    have h0 : v + (0 : ℝ) • Pi.single i (1 : ℝ) = v := by simp
    rw [hflow, hvel, h0] at h1
    rw [← h1]
    -- The flow line starts at `o v`; its time-zero value is the structure field `map_zero'`.
    exact congrArg (fun y ↦ (σ.hamiltonianVectorField (F · i) y : E))
      ((globalFlow _ _ (hc i)).map_zero' (o v))
  -- Expand `w` in the coordinate basis. The tangent spaces involved are `ι → ℝ` and `E` with
  -- their own `TangentSpace` instances, which block rewriting with the coordinate expansion of
  -- `w`; the `change` reads the derivative as a map between the model spaces.
  let L : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) I o v
  change L w = ∑ i, w i • (σ.hamiltonianVectorField (F · i) (o v) : E)
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Pi.single i (w i) = w i • Pi.single i (1 : ℝ) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul]
  exact congrArg (w i • ·) (hax i)

/-- **The action along a line is a Hamiltonian flow.** For `v : ι → ℝ`, the curve
`t ↦ (t • v) • x` is an integral curve of the Hamiltonian vector field of `v ⬝ᵥ F`, the combination
`∑ i, vᵢ Fᵢ` of the components of `F`. -/
theorem isMIntegralCurve_hamiltonianFlowAction_smul (v : ι → ℝ) (x : M) :
    IsMIntegralCurve (fun t : ℝ ↦ (hσ.hamiltonianFlowAction hF hcomm hc (t • v)).toMul x)
      (σ.hamiltonianVectorField fun y ↦ v ⬝ᵥ F y) := by
  set o : (ι → ℝ) → M := fun w ↦ (hσ.hamiltonianFlowAction hF hcomm hc w).toMul x
  have ho (w : ι → ℝ) : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I o w :=
    (hσ.contMDiff_hamiltonianFlowAction_apply hF hcomm hc x).mdifferentiableAt (by simp)
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  refine Manifold.isMIntegralCurve_iff_curveVelocity_eq.2 fun t ↦
    ⟨(ho _).comp t (hl t).differentiableAt.mdifferentiableAt, ?_⟩
  -- The velocity is `∑ i, vᵢ X_{Fᵢ}` at `(t • v) • x`, which is the Hamiltonian vector of `v ⬝ᵥ F`.
  have hvel := (ho (t • v)).curveVelocity_comp_mfderiv (hl t)
  rw [hσ.mfderiv_hamiltonianFlowAction_apply hF hcomm hc x (t • v) v] at hvel
  exact hvel.trans (hamiltonianVectorField_dotProduct
    (fun i ↦ (contMDiff_pi_module_iff.1 hF i).mdifferentiableAt (by simp)) v).symm

/-- **The action of `v` is the time-one map of the flow of `v ⬝ᵥ F`.** For `v : ι → ℝ`, the
maximal flow of the Hamiltonian vector field of `v ⬝ᵥ F = ∑ i, vᵢ Fᵢ` moves `x` in time `t` to
`(t • v) • x`. In particular it is defined at all times, and its time-one map is the action of
`v`. -/
theorem flowOf_hamiltonianVectorField_dotProduct (v : ι → ℝ) (t : ℝ) (x : M) :
    flowOf (σ.hamiltonianVectorField fun y ↦ v ⬝ᵥ F y) t x =
      (hσ.hamiltonianFlowAction hF hcomm hc (t • v)).toMul x := by
  have hv : ContMDiff I I.tangent 1
      (fun y ↦ (⟨y, σ.hamiltonianVectorField (fun y ↦ v ⬝ᵥ F y) y⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      (contMDiff_const.dotProduct (hF.of_le (by simp)))
  have h := flowOf_eq_of_isMIntegralCurve hv
    (hσ.isMIntegralCurve_hamiltonianFlowAction_smul hF hcomm hc v x) t
  rwa [zero_smul, hσ.hamiltonianFlowAction_zero_apply] at h

/-! ### Linear recombinations of the functions -/

include hF hcomm hc in
/-- **Linear combinations of the functions have complete Hamiltonian vector fields.** The
Hamiltonian flow of `v ⬝ᵥ F` is the action of the line through `v`, defined at all times. -/
theorem isCompleteVectorField_hamiltonianVectorField_dotProduct (v : ι → ℝ) :
    IsCompleteVectorField (σ.hamiltonianVectorField fun y ↦ v ⬝ᵥ F y) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨_, by rw [zero_smul, hσ.hamiltonianFlowAction_zero_apply],
      hσ.isMIntegralCurve_hamiltonianFlowAction_smul hF hcomm hc v x⟩

variable {κ : Type*} [Fintype κ] {G : M → κ → ℝ} (hG : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ G)
  (hcommG : ∀ i j x, σ.poissonBracket (G · i) (G · j) x = 0)
  (hcG : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (G · i)))

/-- **Two families with a common linear combination.** Let `G : M → (κ → ℝ)` be a second smooth
family of pairwise Poisson-commuting functions with complete Hamiltonian vector fields. If
`w ⬝ᵥ G = v ⬝ᵥ F`, then `w` acts through `G` as `v` acts through `F`: both act by the time-one map
of the Hamiltonian flow of this common function. -/
theorem hamiltonianFlowAction_apply_eq_of_dotProduct_eq {v : ι → ℝ} {w : κ → ℝ}
    (h : ∀ y, w ⬝ᵥ G y = v ⬝ᵥ F y) (x : M) :
    (hσ.hamiltonianFlowAction hG hcommG hcG w).toMul x =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x := by
  have h₁ := hσ.flowOf_hamiltonianVectorField_dotProduct hG hcommG hcG w 1 x
  simp only [h, hσ.flowOf_hamiltonianVectorField_dotProduct hF hcomm hc v 1 x, one_smul] at h₁
  exact h₁.symm

/-- **The flow action of a linear recombination of the functions.** If `G = A F` for a matrix
`A`, that is `Gₖ = ∑ᵢ Aₖᵢ Fᵢ`, then `w` acts through `G` as `w A`, the vector `Aᵀ w`, acts through
`F`. -/
theorem hamiltonianFlowAction_apply_of_eq_mulVec (A : Matrix κ ι ℝ) (hGF : ∀ y, G y = A *ᵥ F y)
    (w : κ → ℝ) (x : M) :
    (hσ.hamiltonianFlowAction hG hcommG hcG w).toMul x =
      (hσ.hamiltonianFlowAction hF hcomm hc (w ᵥ* A)).toMul x :=
  hσ.hamiltonianFlowAction_apply_eq_of_dotProduct_eq hF hcomm hc hG hcommG hcG
    (fun y ↦ by rw [hGF, Matrix.dotProduct_mulVec]) x

/-! ### Restriction to open subsets -/

include hF in
/-- **The flow action on an open subset is a Hamiltonian flow of `M`.** Let `V` be an open subset
of `M` on which the restrictions of the `Fᵢ` have complete Hamiltonian vector fields for the
restriction of `σ`. The Hamiltonian vector fields of the `Fᵢ` need not be complete on `M`, but for
`v : ι → ℝ` the maximal flow of the Hamiltonian vector field of `v ⬝ᵥ F` moves each point `y` of
`V` in time `t` to `(t • v) • y`, for the flow action of the restricted family on `V`. -/
theorem flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val
    {V : TopologicalSpace.Opens M}
    (hF' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : V → ι → ℝ))
    (hcomm' : ∀ i j x, poissonBracket (SmoothForm.mpullback (Subtype.val : V → M)
      contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i) ((F ∘ Subtype.val) · j) x = 0)
    (hc' : ∀ i, IsCompleteVectorField (hamiltonianVectorField (SmoothForm.mpullback
      (Subtype.val : V → M) contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i)))
    (v : ι → ℝ) (t : ℝ) (y : V) :
    flowOf (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) t y =
      (((hσ.mpullback_subtype_val V).hamiltonianFlowAction hF' hcomm' hc' (t • v)).toMul y :
        M) := by
  -- The orbit `s ↦ (s • v) • y` in `V`, read in `M`, is an integral curve of `X_(v ⬝ᵥ F)`, since
  -- the inclusion of `V` carries Hamiltonian vector fields of restrictions to those on `M`.
  have hγ : IsMIntegralCurve (fun s : ℝ ↦ (((hσ.mpullback_subtype_val V).hamiltonianFlowAction
      hF' hcomm' hc' (s • v)).toMul y : M)) (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) :=
    -- The combination `v ⬝ᵥ (F ∘ val)` is the restriction of `v ⬝ᵥ F` to `V`.
    isMIntegralCurve_iff_isMIntegralCurveOn.2 <|
      (((hσ.mpullback_subtype_val V).isMIntegralCurve_hamiltonianFlowAction_smul hF' hcomm' hc' v
        y).isMIntegralCurveOn Set.univ).coe_of_hamiltonianVectorField_mpullback_subtype_val
          (f := fun z ↦ v ⬝ᵥ F z)
  have hX : ContMDiff I I.tangent 1
      (fun z ↦ (⟨z, σ.hamiltonianVectorField (fun z ↦ v ⬝ᵥ F z) z⟩ : TangentBundle I M)) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      (contMDiff_const.dotProduct (hF.of_le (by simp)))
  have h := flowOf_eq_of_isMIntegralCurve hX hγ t
  rwa [zero_smul, hamiltonianFlowAction_zero_apply] at h

/-- **The Hamiltonian flow action restricts to open subsets.** Let `V` be an open subset of `M`
on which the restrictions of the `Fᵢ` have complete Hamiltonian vector fields for the restriction
of `σ`, as when `V` is a union of level sets of `F`. Then the flow action of the restricted family
on `V` is the restriction of the flow action of `F`: each `v : ι → ℝ` moves a point of `V` as it
moves it in `M`. -/
theorem coe_hamiltonianFlowAction_mpullback_subtype_val_apply {V : TopologicalSpace.Opens M}
    (hF' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : V → ι → ℝ))
    (hcomm' : ∀ i j x, poissonBracket (SmoothForm.mpullback (Subtype.val : V → M)
      contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i) ((F ∘ Subtype.val) · j) x = 0)
    (hc' : ∀ i, IsCompleteVectorField (hamiltonianVectorField (SmoothForm.mpullback
      (Subtype.val : V → M) contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i)))
    (v : ι → ℝ) (y : V) :
    (((hσ.mpullback_subtype_val V).hamiltonianFlowAction hF' hcomm' hc' v).toMul y : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul y := by
  -- Both are the time-one map of the maximal flow of `X_(v ⬝ᵥ F)` on `M`.
  have h := hσ.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val hF hF'
    hcomm' hc' v 1 y
  rw [one_smul] at h
  rw [← h, hσ.flowOf_hamiltonianVectorField_dotProduct hF hcomm hc, one_smul]

/-! ### Moving a map by the Hamiltonian flow action -/

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The derivative of a map moved by the Hamiltonian flow action.** For maps `h : N → (ι → ℝ)`
and `g : N → M`, the map `n ↦ h n • g n` has derivative `ξ ↦ ∑ᵢ (dh ξ)ᵢ X_{Fᵢ} + dφ (dg ξ)` at `n`,
where `φ` is the action of `h n`. -/
theorem mfderiv_hamiltonianFlowAction_comp {h : N → ι → ℝ} {g : N → M} {n : N}
    (hh : MDifferentiableAt I' 𝓘(ℝ, ι → ℝ) h n) (hg : MDifferentiableAt I' I g n)
    (ξ : TangentSpace I' n) :
    mfderiv I' I (fun n ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n)) n ξ =
      ∑ i, mfderiv I' 𝓘(ℝ, ι → ℝ) h n ξ i • σ.hamiltonianVectorField (F · i)
          ((hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n)) +
        mfderiv I I (hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n)
          (mfderiv I' I g n ξ) := by
  set act : (ι → ℝ) × M → M := fun q ↦ (hσ.hamiltonianFlowAction hF hcomm hc q.1).toMul q.2
  have hact : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod I) I act (h n, g n) :=
    (hσ.contMDiff_hamiltonianFlowAction_uncurry hF hcomm hc).mdifferentiableAt (by simp)
  -- Chain rule through `n ↦ (h n, g n)`, then split the derivative of the joint action into its
  -- two partial derivatives. The tangent vector is viewed in the model space of the product.
  have hcomp : mfderiv I' I (act ∘ fun n ↦ (h n, g n)) n ξ =
      mfderiv (𝓘(ℝ, ι → ℝ).prod I) I act (h n, g n)
        ((mfderiv I' 𝓘(ℝ, ι → ℝ) h n ξ, mfderiv I' I g n ξ) : (ι → ℝ) × E) :=
    congrArg (fun L ↦ L ξ)
      (hact.hasMFDerivAt.comp n (hh.hasMFDerivAt.prodMk hg.hasMFDerivAt)).mfderiv
  refine hcomp.trans ((mfderiv_prod_eq_add_apply hact).trans ?_)
  congr 1
  exact hσ.mfderiv_hamiltonianFlowAction_apply hF hcomm hc (g n) (h n) _

/-- **Moving a map by the Hamiltonian flow action changes its pullback by an exact form.** For
maps `h : N → (ι → ℝ)` and `g : N → M`, differentiable at `n`, the map `n ↦ h n • g n` pulls `σ`
back to

`(h • g)^* σ = g^* σ + ∑ᵢ d(Fᵢ ∘ g) ∧ dhᵢ`.

This holds because each `h n` acts by a symplectomorphism preserving `F`, while
`σ(X_{Fᵢ}, X_{Fⱼ}) = {Fᵢ, Fⱼ} = 0` and `σ(X_{Fᵢ}, w) = -dFᵢ(w)`. -/
theorem eval₂_mfderiv_hamiltonianFlowAction_comp {h : N → ι → ℝ} {g : N → M} {n : N}
    (hh : MDifferentiableAt I' 𝓘(ℝ, ι → ℝ) h n) (hg : MDifferentiableAt I' I g n)
    (ξ ξ' : TangentSpace I' n) :
    SmoothBundleForm.eval₂ σ ((hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n))
        (mfderiv I' I (fun n ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n)) n ξ)
        (mfderiv I' I (fun n ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul (g n)) n ξ') =
      SmoothBundleForm.eval₂ σ (g n) (mfderiv I' I g n ξ) (mfderiv I' I g n ξ') +
        (mfderiv I' 𝓘(ℝ, ι → ℝ) h n ξ' ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) (F ∘ g) n ξ -
          mfderiv I' 𝓘(ℝ, ι → ℝ) h n ξ ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) (F ∘ g) n ξ') := by
  have hFd (z : M) : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) F z := hF.mdifferentiableAt (by simp)
  rw [hσ.mfderiv_hamiltonianFlowAction_comp hF hcomm hc hh hg,
    hσ.mfderiv_hamiltonianFlowAction_comp hF hcomm hc hh hg, mfderiv_comp_apply n (hFd _) hg,
    mfderiv_comp_apply n (hFd _) hg]
  set φ := (hσ.hamiltonianFlowAction hF hcomm hc (h n)).toMul
  set y := g n
  set B : LinearMap.BilinForm ℝ (TangentSpace I (φ y)) := SmoothForm.bilinFormAt σ (φ y) with hB
  have hφd : MDifferentiableAt I I φ y := φ.contMDiff.mdifferentiableAt (by simp)
  -- `σ(X_{Fᵢ}, w) = -dFᵢ(w)`, `σ(w, X_{Fᵢ}) = dFᵢ(w)` and `σ(X_{Fᵢ}, X_{Fⱼ}) = {Fᵢ, Fⱼ} = 0`.
  have hXv (i : ι) (w : TangentSpace I (φ y)) :
      B (σ.hamiltonianVectorField (F · i) (φ y)) w = -mfderiv I 𝓘(ℝ, ι → ℝ) F (φ y) w i := by
    rw [hB, SmoothForm.bilinFormAt_apply, hσ.isNondegenerate.eval₂_hamiltonianVectorField,
      mvfderiv_apply (hFd _) i]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- The tangent space of the model space `ι → ℝ` is `ι → ℝ` by definition, so `proj i` reads
    -- off the `i`-th coordinate of the derivative.
    rfl
  have hvX (i : ι) (w : TangentSpace I (φ y)) :
      B w (σ.hamiltonianVectorField (F · i) (φ y)) = mfderiv I 𝓘(ℝ, ι → ℝ) F (φ y) w i := by
    rw [← neg_neg (mfderiv I 𝓘(ℝ, ι → ℝ) F (φ y) w i), ← hXv, hB, SmoothForm.bilinFormAt_apply,
      SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_swap]
  have hXX (i j : ι) :
      B (σ.hamiltonianVectorField (F · i) (φ y)) (σ.hamiltonianVectorField (F · j) (φ y)) = 0 := by
    rw [hB, SmoothForm.bilinFormAt_apply, ← poissonBracket_def]
    exact hcomm i j (φ y)
  -- `φ` is symplectic, and `F ∘ φ = F`.
  have hφφ (w w' : TangentSpace I y) :
      B (mfderiv I I φ y w) (mfderiv I I φ y w') = SmoothBundleForm.eval₂ σ y w w' := by
    rw [hB, SmoothForm.bilinFormAt_apply, ← SmoothForm.eval₂_mpullback _ φ.contMDiff,
      hσ.mpullback_hamiltonianFlowAction]
  have hFφ (w : TangentSpace I y) :
      mfderiv I 𝓘(ℝ, ι → ℝ) F (φ y) (mfderiv I I φ y w) = mfderiv I 𝓘(ℝ, ι → ℝ) F y w := by
    rw [← mfderiv_comp_apply y (hFd _) hφd,
      show F ∘ φ = F from funext (hσ.apply_hamiltonianFlowAction hF hcomm hc (h n))]
  rw [← SmoothForm.bilinFormAt_apply, ← hB]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, hXX, hXv, hvX, hφφ, hFφ, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    zero_add, mul_neg, Finset.sum_neg_distrib, dotProduct]
  ring

/-- **Moving a section of `F` by the Hamiltonian flow action.** Let `s` be a section of `F` near
`c`, differentiable at `c`, and let `h : (ι → ℝ) → (ι → ℝ)` be differentiable at `c`. Then the
map `c ↦ h c • s c`, which is again a section of `F`
(`TauCeti.SmoothTwoForm.IsSymplectic.apply_hamiltonianFlowAction`), pulls `σ` back to

`(h • s)^* σ = s^* σ + ∑ᵢ dcᵢ ∧ dhᵢ`. -/
theorem eval₂_mfderiv_hamiltonianFlowAction_section {s : (ι → ℝ) → M} {h : (ι → ℝ) → ι → ℝ}
    {c : ι → ℝ} (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s c) (hFs : ∀ᶠ c' in 𝓝 c, F (s c') = c')
    (hh : DifferentiableAt ℝ h c) (b b' : ι → ℝ) :
    SmoothBundleForm.eval₂ σ ((hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c))
        (mfderiv 𝓘(ℝ, ι → ℝ) I (fun c ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c))
          c b)
        (mfderiv 𝓘(ℝ, ι → ℝ) I (fun c ↦ (hσ.hamiltonianFlowAction hF hcomm hc (h c)).toMul (s c))
          c b') =
      SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, ι → ℝ) I s c b)
          (mfderiv 𝓘(ℝ, ι → ℝ) I s c b') +
        (fderiv ℝ h c b' ⬝ᵥ b - fderiv ℝ h c b ⬝ᵥ b') := by
  -- `F ∘ s` is the identity near `c`, and `h` is a map between vector spaces.
  have hFs' (w : ι → ℝ) : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (F ∘ s) c w = w := by
    exact congrArg (fun L ↦ L w) ((hasFDerivAt_id (𝕜 := ℝ) c).congr_of_eventuallyEq
      (show F ∘ s =ᶠ[𝓝 c] id from hFs)).hasMFDerivAt.mfderiv
  have hh' (w : ι → ℝ) : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) h c w = fderiv ℝ h c w :=
    congrArg (fun L ↦ L w) hh.hasFDerivAt.hasMFDerivAt.mfderiv
  refine (hσ.eval₂_mfderiv_hamiltonianFlowAction_comp hF hcomm hc hh.mdifferentiableAt hs b
    b').trans ?_
  rw [hFs', hFs', hh', hh']

end IsSymplectic

end SmoothTwoForm

end TauCeti
