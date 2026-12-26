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
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
import TauCeti.Topology.Connected.Basic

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
* each value of the maximal integral curve of such a field lies in the initial fibre
  (`IsLagrangianFibration.apply_maximalIntegralCurve_hamiltonianVectorField_comp`), so for a proper
  `π` the Hamiltonian vector field of every `C²` pulled-back function is complete
  (`IsLagrangianFibration.isCompleteVectorField_hamiltonianVectorField_comp`).

* for a proper `π`, the flow of `g ∘ π` moves a point `x` in a way that depends only on the
  differential of `g` at `π x`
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

open Set Filter in
/-- **Vertical Hamiltonian flows stay in their fibre.** For any base function `g`, each solution
witness for the Hamiltonian field of `g ∘ π` projects to the initial base point. Outside the
maximal interval, `maximalIntegralCurve` takes its initial value by definition. -/
theorem apply_maximalIntegralCurve_hamiltonianVectorField_comp (g : B → ℝ) (x : M) (t : ℝ) :
    π (maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x t) = π x := by
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he, ← hx]
    have hπγ : IsMIntegralCurveOn (π ∘ γ) (fun y ↦ (0 : TangentSpace J y)) (Ioo a b) :=
      hγ.map_of_mfderiv_eq (fun _ _ ↦ h.mdifferentiableAt _)
        (fun _ _ ↦ LinearMap.mem_ker.mp (h.hamiltonianVectorField_comp_mem_ker_mfderiv g _))
    have hc := fun u (hu : u ∈ Ioo a b) ↦ hπγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu)
    have : T1Space B := J.t1Space B
    refine isPreconnected_Ioo.eqOn_const_of_eventually_eq h0 hc ?_ ht'
    intro u hu heq
    -- A target chart supplied by the submersion detects local constancy of the projection.
    have hs := h.isSubmersion.isSubmersionAt (γ u)
    obtain ⟨c, d, hu', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (isOpen_Ioo.mem_nhds hu)
        ((hc u hu).preimage_mem_nhds (hs.codChart.open_source.mem_nhds hs.mem_codChart_source)))
    filter_upwards [isOpen_Ioo.mem_nhds hu'] with v hv
    refine Eq.trans ?_ heq
    apply (hs.codChart.extend J).injOn (by simpa using (hsub hv).2)
      (by simpa using hs.mem_codChart_source)
    refine (hπγ.mono (hsub.trans inter_subset_left)).apply_eq_of_mfderiv_apply_eq_zero
      (J := 𝓘(ℝ, F)) isPreconnected_Ioo ?_ (fun _ _ ↦ map_zero _) hu' hv
    exact fun _ hw ↦ (hs.codChart.contMDiffAt_extend hs.codChart_mem_maximalAtlas
      (hsub hw).2).mdifferentiableAt (by simp)
  · rw [maximalIntegralCurve_eq_of_not_mem ht]

/-- **Vertical Hamiltonian flows of a proper Lagrangian fibration are complete.** If the projection
`π` is proper, the Hamiltonian vector field of every `C²` pulled-back function `g ∘ π` is complete:
its integral curves stay in the compact fibres of `π`. -/
theorem isCompleteVectorField_hamiltonianVectorField_comp [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] (hπ : IsProperMap π) {g : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    IsCompleteVectorField (σ.hamiltonianVectorField (g ∘ π)) :=
  isCompleteVectorField_of_isProperMap (h.contMDiff_hamiltonianVectorField_comp hg) hπ
    fun x t _ ↦ h.apply_maximalIntegralCurve_hamiltonianVectorField_comp g x t

/-- **Vertical Hamiltonian flows depend only on the differential at the base point.** Let `π` be
proper. If two `C²` functions `g` and `g'` on the base have the same differential at `π x`, the
Hamiltonian flows of `g ∘ π` and `g' ∘ π` move `x` alike: both flow lines stay in the fibre through
`x`, along which `d(g ∘ π) = dg_(π x) ∘ dπ` and `d(g' ∘ π)` agree, so the two fields agree there. -/
theorem flowOf_hamiltonianVectorField_comp_eq [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] (hπ : IsProperMap π) {g g' : B → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) 2 g) (hg' : ContMDiff J 𝓘(ℝ) 2 g') {x : M}
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  have hc := h.isCompleteVectorField_hamiltonianVectorField_comp hπ hg
  set γ := maximalIntegralCurve (σ.hamiltonianVectorField (g ∘ π)) x
  have hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ π)) :=
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ (h.contMDiff_hamiltonianVectorField_comp hg)
      (hc.maximalIntegralCurveInterval_eq_univ x)
  -- The flow line of `g ∘ π` through `x` is also an integral curve of `g' ∘ π`.
  have hγ' : IsMIntegralCurve γ (σ.hamiltonianVectorField (g' ∘ π)) := by
    intro s
    have hπγ : π (γ s) = π x :=
      h.apply_maximalIntegralCurve_hamiltonianVectorField_comp g x s
    rw [← hamiltonianVectorField_comp_eq_of_mvfderiv_eq (h.mdifferentiableAt _)
      ((hg _).mdifferentiableAt (by simp)) ((hg' _).mdifferentiableAt (by simp))
      (by rw [hπγ]; exact hgg')]
    exact hγ s
  have h0 : γ 0 = x := maximalIntegralCurve_zero
  have h1 := hγ'.maximalIntegralCurve_eq (h.contMDiff_hamiltonianVectorField_comp hg') t
  rw [h0] at h1
  rw [flowOf_apply, flowOf_apply, h1]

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
