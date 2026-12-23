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
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive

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

With the conventions `ι_{X_f} σ = df` and `{f, g} = σ(X_f, X_g) = df(X_g)`, the functions pulled
back from the base generate the vertical motions:

* for a Lagrangian fibration `dim M = 2 dim B` (`IsLagrangianFibration.two_mul_finrank`);
* so a differentiable section of a Lagrangian fibration, an immersion of the base, is a
  Lagrangian map as soon as it is isotropic
  (`IsLagrangianFibration.isLagrangianMap_iff_isIsotropicMap`), that is, for a smooth section, as
  soon as it pulls `σ` back to zero (`IsLagrangianFibration.isLagrangianMap_iff_mpullback_eq_zero`);
* the Hamiltonian vector field of a pulled-back function `g ∘ π` is vertical, tangent to the fibres
  (`IsLagrangianFibration.hamiltonianVectorField_comp_mem_ker_mfderiv`), because `d(g ∘ π)`
  vanishes on `ker dπ`, so `X_(g ∘ π)` lies in the symplectic complement of `ker dπ`, which is
  `ker dπ` itself;
* consequently pulled-back functions Poisson-commute
  (`IsLagrangianFibration.poissonBracket_comp_eq_zero`): the coordinates of a chart of `B`, pulled
  back to `M`, form an involutive family with independent differentials;
* every maximal integral curve of such a vertical field stays in one fibre, so if all fibres are
  compact the Hamiltonian vector field of every `C²` pulled-back function is complete
  (`IsLagrangianFibration.isCompleteVectorField_hamiltonianVectorField_comp`).

* for functions differentiable near `π x`, the flow at `x` depends
  only on the differential of `g` at `π x`
  (`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`), since along the fibre through
  `x` its Hamiltonian vector field is determined by `d(g ∘ π) = dg_(π x) ∘ dπ`.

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

open Function Module Filter
open scoped Manifold ContDiff Topology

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

/-- **Hamiltonian vector fields of pulled-back functions are vertical.** If `g` is differentiable
at `π x`, the Hamiltonian vector of `g ∘ π` at `x` is tangent to the fibre: it lies in `ker dπ_x`.
-/
theorem hamiltonianVectorField_comp_mem_ker_mfderiv [FiniteDimensional ℝ E] {g : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) :
    σ.hamiltonianVectorField (g ∘ π) x ∈ (mfderiv I J π x).ker :=
  -- `d(g ∘ π)` vanishes on `ker dπ`, which is Lagrangian and hence coisotropic.
  hσ.hamiltonianVectorField_mem_of_forall_mvfderiv_eq_zero
    (h.isLagrangian_ker_mfderiv x).isCoisotropic fun v hv ↦ by
      have hv' : mfderiv I J π x v = 0 := LinearMap.mem_ker.1 hv
      rw [mvfderiv_comp_apply x hg (h.mdifferentiableAt x), hv', map_zero]

/-- The projection of a Lagrangian fibration kills the Hamiltonian vector field of a pulled-back
function. -/
theorem mfderiv_hamiltonianVectorField_comp_eq_zero [FiniteDimensional ℝ E] {g : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) :
    mfderiv I J π x (σ.hamiltonianVectorField (g ∘ π) x) = 0 :=
  LinearMap.mem_ker.1 (h.hamiltonianVectorField_comp_mem_ker_mfderiv hg)

/-- **Pulled-back functions Poisson-commute.** For a Lagrangian fibration `π` and functions `g`,
`k` on the base, differentiable at `π x`, the Poisson bracket `{g ∘ π, k ∘ π}` vanishes at `x`. -/
theorem poissonBracket_comp_eq_zero [FiniteDimensional ℝ E] {g k : B → ℝ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x)) (hk : MDifferentiableAt J 𝓘(ℝ) k (π x)) :
    σ.poissonBracket (g ∘ π) (k ∘ π) x = 0 := by
  rw [σ.poissonBracket_eq_mvfderiv, mvfderiv_comp_apply x hg (h.mdifferentiableAt x),
    h.mfderiv_hamiltonianVectorField_comp_eq_zero hk, map_zero]

/-- The components of a family `κ ∘ π` of functions pulled back from the base Poisson-commute at
`x` when `κ` is differentiable at `π x`. -/
theorem poissonBracket_comp_apply_eq_zero [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {κ : B → ι → ℝ} {x : M} (hκ : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) κ (π x)) (i j : ι) :
    σ.poissonBracket ((κ ∘ π) · i) ((κ ∘ π) · j) x = 0 :=
  h.poissonBracket_comp_eq_zero (mdifferentiableAt_pi_space.1 hκ i)
    (mdifferentiableAt_pi_space.1 hκ j)

/-- **Pulled-back functions Poisson-commute everywhere.** For `κ : B → ℝ^ι` differentiable on the
base, the components of `κ ∘ π` Poisson-commute at every point of `M`. -/
theorem poissonBracket_comp_apply_eq_zero_of_mdifferentiable [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {κ : B → ι → ℝ} (hκ : MDifferentiable J 𝓘(ℝ, ι → ℝ) κ)
    (i j : ι) (x : M) :
    σ.poissonBracket ((κ ∘ π) · i) ((κ ∘ π) · j) x = 0 :=
  h.poissonBracket_comp_apply_eq_zero (hκ (π x)) i j

/-- The Hamiltonian vector field of a `C²` pulled-back function `g ∘ π` is `C¹`. -/
theorem contMDiff_hamiltonianVectorField_comp [FiniteDimensional ℝ E] {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    ContMDiff I I.tangent 1 (T% (σ.hamiltonianVectorField (g ∘ π))) :=
  hσ.contMDiff_hamiltonianVectorField (by simp)
    (by rw [one_add_one_eq_two]; exact hg.comp (h.contMDiff.of_le (by simp)))

/-- **Vertical Hamiltonian flows stay in their fibre.** On a preconnected time set, the
projection of a solution is constant. It suffices for the base function to be differentiable
near the projected initial point at the values visited by the projection. -/
theorem apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp
    [FiniteDimensional ℝ E] [IsManifold J 1 B] {g : B → ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ π)) s)
    (hc : IsPreconnected s) {u t : ℝ} (hu : u ∈ s) (ht : t ∈ s)
    (hg : ∀ᶠ b in 𝓝[(π ∘ γ) '' s] (π (γ u)), MDifferentiableAt J 𝓘(ℝ) g b) :
    π (γ t) = π (γ u) := by
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hg
  refine hc.apply_eq_of_hasMFDerivWithinAt_zero (I := J) (γ := π ∘ γ)
    (U := interior U) isOpen_interior
    (h.contMDiff.continuous.comp_continuousOn hγ.continuousOn) ?_ hu
    (mem_interior_iff_mem_nhds.mpr hU) ht
  intro r hr hr'
  have hd := (h.mdifferentiableAt (γ r)).hasMFDerivAt.comp_hasMFDerivWithinAt r (hγ r hr)
  refine hd.congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun (a : ℝ) ↦ ?_
  change mfderiv I J π (γ r) (a • σ.hamiltonianVectorField (g ∘ π) (γ r)) = 0
  have hr'' : MDifferentiableAt J 𝓘(ℝ) g (π (γ r)) :=
    hsub ⟨interior_subset hr', ⟨r, hr, rfl⟩⟩
  rw [map_smul, h.mfderiv_hamiltonianVectorField_comp_eq_zero hr'', smul_zero]

/-- Projection of a maximal vertical trajectory, including outside its domain of existence. -/
theorem apply_maximalIntegralCurve_hamiltonianVectorField_comp [FiniteDimensional ℝ E]
    [IsManifold J 1 B] {g : B → ℝ} (x : M)
    (hg : ∀ᶠ b in 𝓝 (π x), MDifferentiableAt J 𝓘(ℝ) g b) (t : ℝ) :
    π (maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x t) = π x := by
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he, h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
      isPreconnected_Ioo h0 ht'
      (by rw [hx]; exact hg.filter_mono nhdsWithin_le_nhds), hx]
  · rw [maximalIntegralCurve_eq_of_not_mem ht]

/-- **Vertical Hamiltonian flows are complete when the fibres are compact.** Every trajectory
of the Hamiltonian field of a `C²` pullback `g ∘ π` stays in the fibre of its initial point. -/
theorem isCompleteVectorField_hamiltonianVectorField_comp [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold J 1 B] (hπ : ∀ x, IsCompact (π ⁻¹' {π x}))
    {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    IsCompleteVectorField (σ.hamiltonianVectorField (g ∘ π)) :=
  isCompleteVectorField_of_isCompact_preimage_singleton (h.contMDiff_hamiltonianVectorField_comp hg)
    hπ
    fun x t _ ↦ h.apply_maximalIntegralCurve_hamiltonianVectorField_comp
      x (.of_forall (hg.mdifferentiable (by simp))) t

private theorem flowOf_hamiltonianVectorField_comp_eq_of_contMDiffAt
    [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold J 1 B] {g g' : B → ℝ} {x : M}
    (hg : ∀ᶠ b in 𝓝 (π x), MDifferentiableAt J 𝓘(ℝ) g b) (hg' : ContMDiffAt J 𝓘(ℝ) 2 g' (π x))
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  have transfer {u v : B → ℝ} (hu : ∀ᶠ b in 𝓝 (π x), MDifferentiableAt J 𝓘(ℝ) u b)
      (hv : MDifferentiableAt J 𝓘(ℝ) v (π x))
      (he : mvfderiv J u (π x) = mvfderiv J v (π x)) {γ : ℝ → M} {a b : ℝ}
      (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (u ∘ π)) (Set.Ioo a b))
      (h0 : (0 : ℝ) ∈ Set.Ioo a b) (hx : γ 0 = x) :
      IsMIntegralCurveOn γ (σ.hamiltonianVectorField (v ∘ π)) (Set.Ioo a b) ∧
        ∀ r ∈ Set.Ioo a b, π (γ r) = π x := by
    have hp (r) (hr : r ∈ Set.Ioo a b) : π (γ r) = π x := by
      rw [h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
        isPreconnected_Ioo h0 hr
        (by rw [hx]; exact hu.filter_mono nhdsWithin_le_nhds), hx]
    refine ⟨fun s hs ↦ ?_, hp⟩
    rw [← hamiltonianVectorField_comp_eq_of_mvfderiv_eq (h.mdifferentiableAt _)
      (g := u) (by rw [hp s hs]; exact hu.self_of_nhds) (by rwa [hp s hs]) (by rwa [hp s hs])]
    exact hγ s hs
  have hg₁ := hg'.eventually_mdifferentiableAt (by simp)
  rw [flowOf_apply, flowOf_apply]
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    obtain ⟨hγ', hp⟩ := transfer hg hg₁.self_of_nhds hgg' hγ h0 hx
    refine he.trans (hγ'.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioo
      ?_ h0 hx ⟨ht', hγ'.subset_maximalIntegralCurveInterval h0 hx ht'⟩).symm
    intro r hr
    apply contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp) (hσ.isInvertible_flat _)
    rw [one_add_one_eq_two]
    exact hg'.comp_of_eq (h.contMDiff.of_le (by simp)).contMDiffAt (hp r hr.1)
  rw [maximalIntegralCurve_eq_of_not_mem ht, maximalIntegralCurve_eq_of_not_mem]
  intro ht'
  obtain ⟨γ, a, b, hγ, hx, h0, ht'', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht'
  exact ht ((transfer hg₁ hg.self_of_nhds hgg'.symm hγ h0 hx).1.subset_maximalIntegralCurveInterval
    h0 hx ht'')

/-- **Vertical Hamiltonian flows depend only on the differential at the base point.**
Suppose `g` and `g'` are differentiable near `π x` with the same differential there. On the
fibre through `x` compare both fields with the pullback of the common differential in the
preferred chart. This representative is smooth at `π x`, giving uniqueness along the fibre. -/
theorem flowOf_hamiltonianVectorField_comp_eq [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold J 1 B] {g g' : B → ℝ} {x : M}
    (hg : ∀ᶠ b in 𝓝 (π x), MDifferentiableAt J 𝓘(ℝ) g b)
    (hg' : ∀ᶠ b in 𝓝 (π x), MDifferentiableAt J 𝓘(ℝ) g' b)
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  let L : F →L[ℝ] ℝ := mvfderiv J g (π x)
  let f : B → ℝ := L ∘ extChartAt J (π x)
  have hf : ContMDiffAt J 𝓘(ℝ) 2 f (π x) :=
    L.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_extChartAt
  have hd : mvfderiv J g (π x) = mvfderiv J f (π x) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    unfold f
    rw [L.mvfderiv_comp_apply
      ((contMDiffAt_extChartAt (I := J) (n := 1)).mdifferentiableAt one_ne_zero),
      mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl]
    rfl
  exact (h.flowOf_hamiltonianVectorField_comp_eq_of_contMDiffAt hg hf hd t).trans
    (h.flowOf_hamiltonianVectorField_comp_eq_of_contMDiffAt hg' hf (hgg'.symm.trans hd) t).symm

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
