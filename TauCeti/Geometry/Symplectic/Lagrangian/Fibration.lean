/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Submersion
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Lagrangian fibrations

Let `σ` be a fiberwise nondegenerate two-form on a manifold `M`. A **Lagrangian fibration**
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration`) is a smooth submersion
`π : M → B` whose fibres are Lagrangian: at every point `x` the vertical space `ker dπ_x`, the
tangent space of the fibre through `x`, is a Lagrangian subspace of `(T_x M, σ_x)`. A **regular
Lagrangian torus fibration** (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
is moreover proper with connected fibres. This is the global setting of the Liouville–Arnold
theorem: for a symplectic form its fibres are tori
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`
in `TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration`), and the torus bundle `T*B / Λ`
of a closed coframe is the model example
(`TauCeti.CotangentBundle.LatticeQuotient.isLagrangianTorusFibration_proj`).

When the flat map is invertible, we use `ι_{X_f} σ = df` and
`{f, g} = σ(X_f, X_g) = df(X_g)`. At other points the Hamiltonian vector field is zero.
Verticality, Poisson commutation and preservation of fibres hold even in infinite dimension.
The dimension, section and completeness results use a finite-dimensional model for `M`.

* for a Lagrangian fibration `dim M = 2 dim B` (`IsLagrangianFibration.two_mul_finrank`);
* so a differentiable section of a Lagrangian fibration, an immersion of the base, is a
  Lagrangian map as soon as it is isotropic
  (`IsLagrangianFibration.isLagrangianMap_iff_isIsotropicMap`), that is, for a smooth section, as
  soon as it pulls `σ` back to zero (`IsLagrangianFibration.isLagrangianMap_iff_mpullback_eq_zero`);
* the Hamiltonian vector field of an arbitrary pullback `g ∘ π` is vertical, tangent to the fibres
  (`IsLagrangianFibration.hamiltonianVectorField_comp_mem_ker_mfderiv`), because `d(g ∘ π)`
  vanishes on `ker dπ`, so `X_(g ∘ π)` lies in the symplectic complement of `ker dπ`, which is
  `ker dπ` itself;
* consequently pullbacks of arbitrary base functions Poisson-commute
  (`IsLagrangianFibration.poissonBracket_comp_eq_zero`): the coordinates of a chart of `B`, pulled
  back to `M`, form an involutive family with independent differentials;
* each solution stays in the initial fibre on any preconnected time set
  (`IsLagrangianFibration.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp`).
  The value selected by `maximalIntegralCurve` lies in the initial connected component of that
  fibre at every time by
  `IsLagrangianFibration.maximalIntegralCurve_hamiltonianVectorField_comp_mem_connectedComponentIn`
  and therefore projects to the initial base point
  (`IsLagrangianFibration.apply_maximalIntegralCurve_hamiltonianVectorField_comp`).
* If `M` is finite-dimensional, Hausdorff and boundaryless, the Hamiltonian field of a `C²`
  pullback is complete if each fibre component where the field is nonzero somewhere is compact
  (`IsLagrangianFibration.isCompleteVectorField_hamiltonianVectorField_comp`).
* If `M` is finite-dimensional and Hausdorff and `g` is differentiable at `π x`, the flow of
  `g ∘ π` moves `x` in a way that depends only on the differential of `g` at `π x`
  (`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`). Along the fibre through
  `x` the Hamiltonian field is determined by `d(g ∘ π) = dg_(π x) ∘ dπ`. On a Hausdorff manifold
  it suffices that the flat maps be invertible on the initial component of that fibre
  (`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq_of_isInvertible`).
* If the source model has no boundary and `mvfderiv J g (π x) = 0`, the flow fixes `x` at
  every time, including when `g` is not differentiable there
  (`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq_self_of_mvfderiv_eq_zero`).

Both notions are invariant under symplectomorphisms: if a diffeomorphism `ψ : M → M₂` pulls `σ₂`
back to `σ`, then `π₂ ∘ ψ` is a (regular torus) Lagrangian fibration of `(M, σ)` whenever `π₂` is
one of `(M₂, σ₂)` (`IsLagrangianFibration.comp_diffeomorph`,
`IsLagrangianTorusFibration.comp_diffeomorph`).

These vertical Hamiltonian flows generate the fibrewise action of `T*B` from which the period
lattice `Λ ⊆ T*B` of the fibration is built; for a regular Lagrangian torus fibration the action of
`T*_b B` on the fibre over `b` and its stabilizer, the period lattice `Λ_b`, are constructed in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

variable (hσ J) in
/-- A **Lagrangian fibration** is a smooth submersion `π : M → B` whose fibres are Lagrangian: at
every point the vertical space `ker dπ_x` is a Lagrangian subspace of `(T_x M, σ_x)`. -/
structure IsLagrangianFibration (π : M → B) : Prop where
  /-- The projection of a Lagrangian fibration is a smooth submersion. -/
  isSubmersion : Manifold.IsSubmersion I J ∞ π
  /-- The vertical spaces of a Lagrangian fibration are Lagrangian. -/
  isLagrangian_ker_mfderiv : ∀ x, (hσ.symplecticFormAt x).IsLagrangian (mfderiv I J π x).ker

variable (hσ J) in
/-- A **regular Lagrangian torus fibration** is a proper Lagrangian fibration with connected
fibres. Its fibres are then compact, connected and nonempty, and for a symplectic form each of them
is a torus (`IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`). -/
structure IsLagrangianTorusFibration (π : M → B) : Prop extends IsLagrangianFibration J hσ π where
  /-- The projection of a regular Lagrangian torus fibration is proper. -/
  isProperMap : IsProperMap π
  /-- The fibres of a regular Lagrangian torus fibration are connected, in particular nonempty. -/
  isConnected_preimage_singleton : ∀ b, IsConnected (π ⁻¹' {b})

namespace IsLagrangianFibration

variable (h : hσ.IsLagrangianFibration J π)
include h

/-- The projection of a Lagrangian fibration is smooth. -/
theorem contMDiff : ContMDiff I J ∞ π :=
  h.isSubmersion.contMDiff

/-- The projection of a Lagrangian fibration is differentiable. -/
theorem mdifferentiableAt (x : M) : MDifferentiableAt I J π x :=
  h.contMDiff.contMDiffAt.mdifferentiableAt (by simp)

/-- The derivative of the projection of a Lagrangian fibration is surjective. -/
theorem surjective_mfderiv (x : M) : Surjective (mfderiv I J π x) :=
  h.isSubmersion.surjective_mfderiv (by simp) x

/-- **A Lagrangian fibration halves the dimension**: the base of a Lagrangian fibration of a
nonempty manifold has half its dimension, `2 dim B = dim M`. -/
theorem two_mul_finrank [FiniteDimensional ℝ E] [Nonempty M] :
    2 * finrank ℝ F = finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hL := (h.isLagrangian_ker_mfderiv x).two_mul_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv I J π x).toLinearMap
  rw [LinearMap.range_eq_top.2 (h.surjective_mfderiv x), finrank_top] at hrn
  -- Both tangent spaces are their model spaces.
  change finrank ℝ F + finrank ℝ (mfderiv I J π x).ker = finrank ℝ E at hrn
  change 2 * finrank ℝ (mfderiv I J π x).ker = finrank ℝ E at hL
  omega

/-- The dimension of `M` is twice the number of coordinates `Fin (dim B)` on the base. This is
`two_mul_finrank`, in the form taken by the Liouville–Arnold theorem for `dim B` functions. -/
theorem two_mul_card_fin_finrank [FiniteDimensional ℝ E] [Nonempty M] :
    2 * Fintype.card (Fin (finrank ℝ F)) = finrank ℝ E := by
  rw [Fintype.card_fin, h.two_mul_finrank]

/-- **A section of a Lagrangian fibration is Lagrangian as soon as it is isotropic.** A
differentiable section `s` of the projection `π` of a Lagrangian fibration is an immersion of the
base, which has half the dimension of `M`, so its tangent images are Lagrangian as soon as they
are isotropic. -/
theorem isLagrangianMap_iff_isIsotropicMap [FiniteDimensional ℝ E] {s : B → M}
    (hs : ∀ b, π (s b) = b) (hsm : MDifferentiable J I s) :
    hσ.IsLagrangianMap J s ↔ hσ.IsIsotropicMap J s := by
  refine ⟨fun hL ↦ hL.isIsotropicMap, fun hiso ↦ isLagrangianMap_iff_forall.2 fun b ↦ ?_⟩
  have : Nonempty M := ⟨s b⟩
  -- `π` is a left inverse of `s`, so `ds` is injective.
  exact isLagrangianMap_iff_forall.1 (hiso.isLagrangianMap_of_finrank
    (fun b ↦ mfderiv_injective_of_leftInverse (h.mdifferentiableAt (s b)) (hsm b) hs)
    h.two_mul_finrank) b

/-- **A smooth section of a Lagrangian fibration is Lagrangian exactly when it pulls the
symplectic form back to zero.** -/
theorem isLagrangianMap_iff_mpullback_eq_zero [FiniteDimensional ℝ E] [IsManifold J ∞ B]
    {s : B → M} (hs : ∀ b, π (s b) = b) (hsm : ContMDiff J I ∞ s) :
    hσ.IsLagrangianMap J s ↔ SmoothForm.mpullback s hsm σ = 0 := by
  rw [h.isLagrangianMap_iff_isIsotropicMap hs (hsm.mdifferentiable (by simp)),
    isIsotropicMap_iff_mpullback_eq_zero hsm]

/-- **Hamiltonian vector fields of arbitrary pulled-back functions are vertical.** Even on a
fibre meeting the boundary, the differential of the pullback kills all vertical vectors. -/
theorem hamiltonianVectorField_comp_mem_ker_mfderiv (g : B → ℝ) (x : M) :
    σ.hamiltonianVectorField (g ∘ π) x ∈ (mfderiv I J π x).ker :=
  hσ.hamiltonianVectorField_comp_mem_ker_mfderiv_of_isCoisotropic
    ((h.isSubmersion.isSubmersionAt x).of_le (by simp))
    (h.isLagrangian_ker_mfderiv x).isCoisotropic g

/-- **Pulled-back functions Poisson-commute**, with no regularity hypothesis on either
function. -/
theorem poissonBracket_comp_eq_zero (g k : B → ℝ) (x : M) :
    σ.poissonBracket (g ∘ π) (k ∘ π) x = 0 :=
  hσ.poissonBracket_comp_eq_zero_of_isCoisotropic
    ((h.isSubmersion.isSubmersionAt x).of_le (by simp))
    (h.isLagrangian_ker_mfderiv x).isCoisotropic g k

/-- The components of a family pulled back from the base Poisson-commute everywhere. -/
theorem poissonBracket_comp_apply_eq_zero {ι : Type*}
    (κ : B → ι → ℝ) (i j : ι) (x : M) :
    σ.poissonBracket ((κ ∘ π) · i) ((κ ∘ π) · j) x = 0 :=
  h.poissonBracket_comp_eq_zero (κ · i) (κ · j) x

/-- The Hamiltonian vector field of a `C²` pulled-back function `g ∘ π` is `C¹`. -/
theorem contMDiff_hamiltonianVectorField_comp [FiniteDimensional ℝ E] {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    ContMDiff I I.tangent 1 (T% (σ.hamiltonianVectorField (g ∘ π))) :=
  hσ.contMDiff_hamiltonianVectorField (by simp)
    (by rw [one_add_one_eq_two]; exact hg.comp (h.contMDiff.of_le (by simp)))

/-- Along a solution of the Hamiltonian field of an arbitrary pullback, the projection
is constant on any preconnected set of times. -/
theorem apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp {g : B → ℝ}
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ π)) s)
    (hs : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : π (γ t) = π (γ t₀) :=
  hγ.apply_eq_of_isSubmersionAt hs
    (fun _ _ ↦ (h.isSubmersion.isSubmersionAt _).of_le (by simp))
    (fun _ _ ↦ LinearMap.mem_ker.mp (h.hamiltonianVectorField_comp_mem_ker_mfderiv g _)) ht₀ ht

/-- A solution through `x` stays in its connected component of the fibre on any preconnected
set of times. -/
theorem mem_connectedComponentIn_of_isMIntegralCurveOn_hamiltonianVectorField_comp {g : B → ℝ}
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ π)) s)
    (hs : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) {x : M} (hx : γ t₀ = x) (ht : t ∈ s) :
    γ t ∈ connectedComponentIn (π ⁻¹' {π x}) x := by
  refine (hs.image γ hγ.continuousOn).subset_connectedComponentIn ⟨t₀, ht₀, hx⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ hs ht₀ hu).trans
    (congrArg π hx)

/-- The maximal curve for the Hamiltonian of any pullback stays in the initial connected
component of its fibre at every time. Outside the maximal interval its value is `x`. -/
theorem maximalIntegralCurve_hamiltonianVectorField_comp_mem_connectedComponentIn
    (g : B → ℝ) (x : M) (t : ℝ) :
    maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x t ∈
      connectedComponentIn (π ⁻¹' {π x}) x := by
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he]
    exact h.mem_connectedComponentIn_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
      isPreconnected_Ioo h0 hx ht'
  · rw [maximalIntegralCurve_eq_of_not_mem ht]
    exact mem_connectedComponentIn rfl

/-- **Vertical Hamiltonian flows stay in their fibre.** For any base function `g` and time `t`,
the value selected by `maximalIntegralCurve` projects to `π x`. Outside the maximal interval
that value is `x` by definition. -/
theorem apply_maximalIntegralCurve_hamiltonianVectorField_comp (g : B → ℝ) (x : M) (t : ℝ) :
    π (maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x t) = π x :=
  connectedComponentIn_subset _ _
    (h.maximalIntegralCurve_hamiltonianVectorField_comp_mem_connectedComponentIn g x t)

/-- On a finite-dimensional Hausdorff manifold without boundary, the Hamiltonian field of a
`C²` pullback `g ∘ π` is complete if the connected component of each point in its fibre is
compact whenever the field there is nonzero. Only the composite needs to be `C²`. -/
theorem isCompleteVectorField_hamiltonianVectorField_comp [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {g : B → ℝ} (hπ : ∀ x, σ.hamiltonianVectorField (g ∘ π) x ≠ 0 →
      IsCompact (connectedComponentIn (π ⁻¹' {π x}) x))
    (hg : ContMDiff I 𝓘(ℝ) 2 (g ∘ π)) :
    IsCompleteVectorField (σ.hamiltonianVectorField (g ∘ π)) := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  by_cases hx : σ.hamiltonianVectorField (g ∘ π) x = 0
  · exact (isMIntegralCurve_const hx).maximalIntegralCurveInterval_eq_univ rfl
  exact maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo
    (hσ.contMDiff_hamiltonianVectorField (by simp) (by rwa [one_add_one_eq_two])) (hπ x hx)
    fun t _ ↦ h.maximalIntegralCurve_hamiltonianVectorField_comp_mem_connectedComponentIn g x t

/-- If the source model is boundaryless and the base differential vanishes at `π x`, the
pullback flow fixes `x` at every time. This includes the case where `g` is not differentiable
at `π x`, since then neither is the pullback anywhere on the fibre. -/
theorem flowOf_hamiltonianVectorField_comp_eq_self_of_mvfderiv_eq_zero [I.Boundaryless]
    {g : B → ℝ} {x : M} (hg : mvfderiv J g (π x) = 0) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x = x := by
  rw [flowOf_apply]
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he, ← hx]
    refine hγ.apply_eq_of_mfderiv_apply_eq_zero (g := id) isPreconnected_Ioo
      (fun _ _ ↦ mdifferentiableAt_id) ?_ h0 ht'
    intro u hu
    have hy : π (γ u) = π x := (h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
      isPreconnected_Ioo h0 hu).trans (congrArg π hx)
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    by_cases hd : MDifferentiableAt J 𝓘(ℝ) g (π (γ u))
    · rw [hamiltonianVectorField_def, mvfderiv_comp _ hd (h.mdifferentiableAt _),
        show mvfderiv J g (π (γ u)) = 0 by rw [hy]; exact hg,
        ContinuousLinearMap.zero_comp, map_zero]
    · exact σ.hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt
        (((h.isSubmersion.isSubmersionAt _).mdifferentiableAt_comp_iff (by simp)).not.mpr hd)
  · rw [maximalIntegralCurve_eq_of_not_mem ht]

open Set in
private theorem flowOf_comp_eq_of_contMDiffAt [T2Space M]
    {g k : B → ℝ} {x : M}
    (hflat : ∀ y ∈ connectedComponentIn (π ⁻¹' {π x}) x, (σ.flat y).IsInvertible)
    (hg : ContMDiffAt J 𝓘(ℝ) 2 g (π x))
    (hk : MDifferentiableAt J 𝓘(ℝ) k (π x)) (he : mvfderiv J g (π x) = mvfderiv J k (π x))
    (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (k ∘ π)) t x := by
  have : CompleteSpace E := ContinuousLinearMap.completeSpace_of_isInvertible
    (E := E) (F := E →L[ℝ] ℝ) (f := σ.flat x) (hflat x (mem_connectedComponentIn rfl))
  -- Every solution through x transfers in either direction, even on a bounded interval.
  have transfer {f f' : B → ℝ}
      (heq : ∀ y, π y = π x →
        σ.hamiltonianVectorField (f ∘ π) y = σ.hamiltonianVectorField (f' ∘ π) y)
      {γ : ℝ → M} {a b : ℝ} (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (f ∘ π)) (Ioo a b))
      (hx : γ 0 = x) (h0 : (0 : ℝ) ∈ Ioo a b) :
      IsMIntegralCurveOn γ (σ.hamiltonianVectorField (f' ∘ π)) (Ioo a b) := by
    intro u hu
    rw [← heq _ ((h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
      isPreconnected_Ioo h0 hu).trans (congrArg π hx))]
    exact hγ u hu
  have heq (y : M) (hy : π y = π x) : σ.hamiltonianVectorField (g ∘ π) y =
      σ.hamiltonianVectorField (k ∘ π) y :=
    hamiltonianVectorField_comp_eq_of_mvfderiv_eq (h.mdifferentiableAt y)
      (hy.symm ▸ hg.mdifferentiableAt (by simp)) (hy.symm ▸ hk) (by rw [hy]; exact he)
  rw [flowOf_apply, flowOf_apply]
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (k ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he'⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hγ' := transfer (fun y hy ↦ (heq y hy).symm) hγ hx h0
    rw [he']
    refine hγ'.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioo ?_ h0 hx
      ⟨ht', hγ'.subset_maximalIntegralCurveInterval h0 hx ht'⟩
    intro u hu
    have hmem := h.mem_connectedComponentIn_of_isMIntegralCurveOn_hamiltonianVectorField_comp
      hγ isPreconnected_Ioo h0 hx hu.1
    have hy : π (γ u) = π x := connectedComponentIn_subset _ _ hmem
    refine σ.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp) (hflat _ hmem)
      (ContMDiffAt.comp _ ?_ (h.contMDiff.contMDiffAt.of_le (by simp)))
    rw [hy, one_add_one_eq_two]
    exact hg
  · have ht' : t ∉ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x := by
      intro ht'
      obtain ⟨γ, a, b, hγ, hx, h0, ht'', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht'
      exact ht ((transfer heq hγ hx h0).subset_maximalIntegralCurveInterval h0 hx ht'')
    rw [maximalIntegralCurve_eq_of_not_mem ht, maximalIntegralCurve_eq_of_not_mem ht']

/-- On a Hausdorff manifold, suppose the flat map is invertible on the connected component of
`x` in its fibre. If two base functions are differentiable at `π x` with the same differential
there, the Hamiltonian flows of their pullbacks agree at `x` for every time. Invertibility at
`x` identifies the model space with its continuous dual, so the model space is complete. -/
theorem flowOf_hamiltonianVectorField_comp_eq_of_isInvertible [T2Space M]
    {g g' : B → ℝ} {x : M}
    (hflat : ∀ y ∈ connectedComponentIn (π ⁻¹' {π x}) x, (σ.flat y).IsInvertible)
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x))
    (hg' : MDifferentiableAt J 𝓘(ℝ) g' (π x))
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  -- Realize the common differential by a smooth function in a chart near the base point.
  have hs := h.isSubmersion.isSubmersionAt x
  let e := hs.codChart.extend J
  let A := mfderiv J 𝓘(ℝ, F) e (π x)
  have hA : A.IsInvertible := isInvertible_mfderiv_extend
    (IsManifold.maximalAtlas_subset_of_le (by simp) hs.codChart_mem_maximalAtlas)
    hs.mem_codChart_source
  let L : F →L[ℝ] ℝ := (mvfderiv J g (π x)).comp A.inverse
  have he : ContMDiffAt J 𝓘(ℝ, F) ∞ e (π x) :=
    hs.codChart.contMDiffAt_extend hs.codChart_mem_maximalAtlas hs.mem_codChart_source
  have hL : ContMDiffAt J 𝓘(ℝ) 2 (L ∘ e) (π x) :=
    (L.contMDiff.contMDiffAt.comp _ he).of_le (by simp)
  have hLg : mvfderiv J (L ∘ e) (π x) = mvfderiv J g (π x) := by
    ext v
    rw [L.mvfderiv_comp_apply (he.mdifferentiableAt (by simp)),
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    exact congrArg (mvfderiv J g (π x)) (hA.inverse_apply_self v)
  exact (h.flowOf_comp_eq_of_contMDiffAt hflat hL hg hLg t).symm.trans
    (h.flowOf_comp_eq_of_contMDiffAt hflat hL hg' (hLg.trans hgg') t)

/-- **Vertical Hamiltonian flows depend only on the differential at the base point.** On a
finite-dimensional Hausdorff manifold, if two base functions are differentiable at `π x` with
equal differentials there, the flows of their pullbacks agree at `x` for all times, including
times outside the maximal interval. -/
theorem flowOf_hamiltonianVectorField_comp_eq [FiniteDimensional ℝ E] [T2Space M]
    {g g' : B → ℝ} {x : M} (hg : MDifferentiableAt J 𝓘(ℝ) g (π x))
    (hg' : MDifferentiableAt J 𝓘(ℝ) g' (π x))
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x :=
  h.flowOf_hamiltonianVectorField_comp_eq_of_isInvertible (fun y _ ↦ hσ.isInvertible_flat y)
    hg hg' hgg' t

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate} {π₂ : M₂ → B}

omit h in
/-- **Transport by symplectomorphisms.** If a diffeomorphism `ψ : M → M₂` pulls `σ₂` back to `σ`
and `π₂` is a Lagrangian fibration of `(M₂, σ₂)`, then `π₂ ∘ ψ` is a Lagrangian fibration of
`(M, σ)`: the differential of `ψ` is a linear symplectomorphism carrying the vertical spaces of
`π₂ ∘ ψ` onto those of `π₂`. -/
theorem comp_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold J ∞ B] (h : hσ₂.IsLagrangianFibration J π₂) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    hσ.IsLagrangianFibration J (π₂ ∘ ψ) where
  isSubmersion := h.isSubmersion.comp_diffeomorph ψ (by simp)
  isLagrangian_ker_mfderiv x := by
    set e := ψ.mfderivToContinuousLinearEquiv (by simp) x
    have hcomp : mfderiv I J (π₂ ∘ ψ) x = (mfderiv I₂ J π₂ (ψ x)).comp (e : _ →L[ℝ] _) := by
      rw [Diffeomorph.mfderivToContinuousLinearEquiv_coe]
      exact mfderiv_comp x (h.mdifferentiableAt (ψ x)) (ψ.mdifferentiable (by simp) x)
    -- The vertical space of `π₂` at `ψ x` is the image under `dψ_x` of that of `π₂ ∘ ψ` at `x`.
    have hker : (mfderiv I₂ J π₂ (ψ x)).ker =
        (mfderiv I J (π₂ ∘ ψ) x).ker.map e.toLinearEquiv.toLinearMap := by
      refine (Submodule.map_comap_eq_of_surjective e.surjective _).symm.trans (congrArg _ ?_)
      rw [← LinearMap.ker_comp]
      exact congrArg (fun f : _ →L[ℝ] _ ↦ f.toLinearMap.ker) hcomp.symm
    have hL := h.isLagrangian_ker_mfderiv (ψ x)
    rwa [← hσ.symplecticFormAt_transport ψ hψ x, hker,
      SymplecticForm.isLagrangian_map_transport_iff] at hL

end Transport

end IsLagrangianFibration

namespace IsLagrangianTorusFibration

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate} {π₂ : M₂ → B}

/-- **Transport by symplectomorphisms.** If a diffeomorphism `ψ : M → M₂` pulls `σ₂` back to `σ`
and `π₂` is a regular Lagrangian torus fibration of `(M₂, σ₂)`, then so is `π₂ ∘ ψ` for
`(M, σ)`. -/
theorem comp_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold J ∞ B] (h : hσ₂.IsLagrangianTorusFibration J π₂) (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) :
    hσ.IsLagrangianTorusFibration J (π₂ ∘ ψ) where
  toIsLagrangianFibration := h.toIsLagrangianFibration.comp_diffeomorph ψ hψ
  isProperMap := h.isProperMap.comp ψ.toHomeomorph.isProperMap
  isConnected_preimage_singleton b := by
    rw [Set.preimage_comp, ← ψ.coe_toHomeomorph, ← ψ.toHomeomorph.image_symm]
    exact (h.isConnected_preimage_singleton b).image _ ψ.toHomeomorph.symm.continuous.continuousOn

end Transport

variable (h : hσ.IsLagrangianTorusFibration J π)
include h

/-- The fibres of a regular Lagrangian torus fibration are compact. -/
theorem isCompact_preimage_singleton (b : B) : IsCompact (π ⁻¹' {b}) :=
  h.isProperMap.isCompact_preimage isCompact_singleton

/-- The projection of a regular Lagrangian torus fibration is surjective, since its fibres are
connected, hence nonempty. -/
theorem surjective : Surjective π := fun b ↦
  (h.isConnected_preimage_singleton b).nonempty

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
