/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.Symplectic

/-!
# The symplectic class of a Delzant quotient by facet curvature classes

Let `i : N →+ V` be an integral lattice and `(u, c)` the facet presentation of a Delzant polytope
`Δ = {y | c_j ≤ ⟨y, u_j⟩}`, with level `Z ⊆ ℂ^ι`, kernel torus `N_Δ ⊆ (ℝ / 2πℤ)^ι` acting on `Z`
through the rotations `z_j ↦ exp(-i θ_j) z_j`, Delzant quotient `M_Δ = Z / N_Δ`, projection
`π : Z → M_Δ` and symplectic form `ω_Δ` (`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm`),
characterized by `π^* ω_Δ = i^* ω` for the standard form `ω` of `ℂ^ι`. This file computes the de
Rham class of `ω_Δ` in terms of the facets:

`[ω_Δ] = -Σ_j c_j [F_j]`

(`TauCeti.Toric.IsDelzant.deRhamCohomology_mk_delzantQuotientSymplecticForm`), where `F_j` is the
curvature form of a connection of the `j`-th facet.

* **Facet connection forms.** The kernel torus acts on the coordinate `z_j` through the facet
  character `χ_j(θ) = exp(-i θ_j)`. A connection form of the facet `j`
  (`TauCeti.Toric.IsDelzant.IsFacetConnectionForm`) is a one-form `a` on `Z`, invariant under
  `N_Δ`, pairing the fundamental vector field `ξ_Z` of each `ξ` in the Lie algebra of `N_Δ` with
  `-t_j`, where `t ∈ 𝔫 = ker β_ℝ` are the angle velocities of `ξ`; this is the differential of
  `χ_j` divided by `i`. Such forms exist
  (`TauCeti.Toric.IsDelzant.exists_isFacetConnectionForm`): pair a connection form of the
  principal `N_Δ`-bundle `Z → M_Δ` with the covector `ξ ↦ t_j`.
* **Curvature forms.** For a facet connection form `a`, Cartan's formula shows that `da` kills the
  orbit directions, so `da = π^* F` for a unique closed two-form `F` on `M_Δ`
  (`IsFacetConnectionForm.existsUnique_mpullback_delzantQuotientMk_eq_mextDerivₗ`, in the
  namespace `TauCeti.Toric.IsDelzant`).
  Two connection forms of one facet differ by the pullback of a one-form `γ` on `M_Δ`, and their
  curvature forms by `dγ`, so the class `[F_j]` does not depend on the connection
  (`TauCeti.Toric.IsDelzant.IsFacetConnectionForm.deRhamCohomology_mk_eq`).
* **The symplectic class.** On `ℂ^ι` the radial Liouville form `λ_z(v) = ω(z, v) / 2` satisfies
  `dλ = ω` and is invariant under the rotations. On the level it pairs `ξ_Z` with
  `-Σ_j t_j |z_j|² / 2 = Σ_j c_j t_j`, since the moment map `Σ_j t_j (|z_j|² / 2 + c_j)` of `t ∈ 𝔫`
  vanishes on `Z`. So `λ + Σ_j c_j a_j` kills the orbit directions and descends to a one-form `γ`
  on `M_Δ`, and comparing pullbacks along `π` gives
  `ω_Δ = -Σ_j c_j F_j + dγ`
  (`TauCeti.Toric.IsDelzant.exists_delzantQuotientSymplecticForm_eq_neg_sum_add_mextDerivₗ`).
* **Linear relations.** For every linear functional `ℓ` on `V`, `Σ_j ℓ(i(u_j)) [F_j] = 0`
  (`TauCeti.Toric.IsDelzant.sum_smul_deRhamCohomology_mk_eq_zero`), because the angle velocities
  of the kernel torus satisfy `Σ_j t_j i(u_j) = 0`. These are the real forms of the linear
  relations `Σ_j m(u_j) D_j = 0` between the integral facet classes
  (`TauCeti.Toric.IsDelzant.sum_zsmul_facetClass_eq_zero`).

The form `F_j` is the curvature of the connection that `a` defines on the facet line
`L_j = Z ×_{χ_j} ℂ`, whose first Chern class is the facet class `D_j`
(`TauCeti.Toric.IsDelzant.facetClass`). Combined with the Chern–Weil comparison `[F_j] = 2π D_j`
in real cohomology, which is not part of this file, the identity above is the formula
`[ω_Δ] = -2π Σ_j c_j D_j` for the symplectic class of a symplectic toric manifold. For the
interval `[0, a]`, with normals `±1` and support constants `0, -a`, it reads `[ω_Δ] = a [F_2]`,
where the coordinate `z_2` vanishes at the single fixed point over the vertex `a`.

## Main definitions

* `TauCeti.Toric.IsDelzant.IsFacetConnectionForm`: a connection form of a facet, on the level.

## Main results

* `TauCeti.Toric.IsDelzant.existsUnique_mpullback_delzantQuotientMk_eq`: invariant forms on the
  level vanishing on the orbit directions descend to `M_Δ`.
* `TauCeti.Toric.IsDelzant.exists_isFacetConnectionForm`: facet connection forms exist.
* `TauCeti.Toric.IsDelzant.exists_delzantQuotientSymplecticForm_eq_neg_sum_add_mextDerivₗ`:
  `ω_Δ = -Σ_j c_j F_j + dγ`.
* `TauCeti.Toric.IsDelzant.deRhamCohomology_mk_delzantQuotientSymplecticForm`:
  `[ω_Δ] = -Σ_j c_j [F_j]`.
* `TauCeti.Toric.IsDelzant.IsFacetConnectionForm.deRhamCohomology_mk_eq`: the curvature class of
  a facet does not depend on the connection.
* `TauCeti.Toric.IsDelzant.sum_smul_deRhamCohomology_mk_eq_zero`: `Σ_j ℓ(i(u_j)) [F_j] = 0`.

## References

* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2 (the symplectic class of a toric manifold from the
  reduction of `ℂ^d`).
* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 29 and 30.
-/

public section

noncomputable section

open Module Set Real TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-! ### Descent of basic forms -/

/-- **Descent of basic forms to the Delzant quotient.** A smooth form on the level `Z` that is
invariant under the kernel torus `N_Δ` and vanishes as soon as one of its arguments is an orbit
direction of `N_Δ` is the pullback along the projection `π : Z → M_Δ` of a unique smooth form on
the Delzant quotient `M_Δ`. -/
theorem existsUnique_mpullback_delzantQuotientMk_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ}
    {α : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) F k}
    (hinv : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ g : kernelTorus i u, SmoothForm.mpullback (fun z : delzantLevel i u c ↦ g • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g) α = α)
    (hvert : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := (kernelTorusData i u hi).lieGroup
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ z (v : Fin k → TangentSpace 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) z) j,
        v j ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).orbitTangent z →
        α.val z v = 0) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) F k,
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff β = α := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffSMul_kernelTorus hi
  have hπ := hΔ.isSubmersion_delzantQuotientMk hi
  -- The form is basic: the kernel torus acts by maps over `π`, transitively on its fibres.
  have hbasic : RoughForm.IsBasic (V := F) 𝓘(ℝ, ProperSMul.QuotientModelSpace
      (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c) α.val :=
    RoughForm.isBasic_of_mpullback_eq (σ := fun (g : kernelTorus i u) z ↦ g • z)
      (hπ.contMDiff.mdifferentiable (by simp))
      (fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g
        (n := ∞)).mdifferentiable (by simp))
      (fun g ↦ funext fun z ↦ DelzantQuotient.mk_eq_mk_iff_exists_smul.2 ⟨g, rfl⟩)
      (fun z z' h ↦ .inr (DelzantQuotient.mk_eq_mk_iff_exists_smul.1 h.symm))
      (fun z v j hj ↦ hvert z v j (by rwa [← hΔ.ker_mfderiv_delzantQuotientMk hi]))
      fun g ↦ by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (hinv g)
  exact ⟨SmoothForm.descendedForm hπ DelzantQuotient.mk_surjective α hbasic,
    SmoothForm.mpullback_descendedForm, fun β hβ ↦ SmoothForm.eq_descendedForm_iff.2 hβ⟩

/-- **Descent of basic one-forms to the Delzant quotient.** A one-form on the level that is
invariant under the kernel torus and vanishes on its fundamental vector fields is the pullback
along `π : Z → M_Δ` of a unique one-form on `M_Δ`. -/
theorem existsUnique_mpullback_delzantQuotientMk_eq_of_apply_fundamentalVectorField
    {α : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (hinv : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ g : kernelTorus i u, SmoothForm.mpullback (fun z : delzantLevel i u c ↦ g • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g) α = α)
    (hα : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := (kernelTorusData i u hi).lieGroup
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ z ξ, α.val z ![fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u) ξ z] = 0) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 1,
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff β = α := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  refine hΔ.existsUnique_mpullback_delzantQuotientMk_eq hi hinv fun z v j hj ↦ ?_
  -- The only argument `v 0` is a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hv : v = ![fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u) ξ z] := by
    ext k
    simp [Subsingleton.elim k 0, ← hξ]
  rw [hv, hα]

/-- **Descent of the exterior derivative of an invariant one-form.** If a one-form `α` on the level
is invariant under the kernel torus and pairs every fundamental vector field `ξ_Z` of the kernel
torus with a constant `ν(ξ)`, then `dα` is the pullback along `π : Z → M_Δ` of a unique two-form
on `M_Δ`. -/
theorem existsUnique_mpullback_delzantQuotientMk_eq_mextDerivₗ
    {α : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    {ν : letI := (kernelTorusData i u hi).chartedSpace
      Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u))}
    (hinv : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ g : kernelTorus i u, SmoothForm.mpullback (fun z : delzantLevel i u c ↦ g • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g) α = α)
    (hα : letI := hΔ.delzantLevelChartedSpace hi
      letI := (kernelTorusData i u hi).chartedSpace
      haveI := (kernelTorusData i u hi).lieGroup
      haveI := hΔ.contMDiffSMul_kernelTorus hi
      ∀ z ξ, α.val z ![fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
        (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u) ξ z] = ν ξ) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2,
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff β =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 α := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  refine hΔ.existsUnique_mpullback_delzantQuotientMk_eq hi (fun g ↦ ?_) fun z v j hj ↦ ?_
  · rw [← SmoothForm.mextDerivₗ_mpullback, hinv]
  -- `dα(ξ_Z, w) = 0` by Cartan's formula, since `α(ξ_Z)` is constant.
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ← SmoothBundleForm.eval₂_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [← hξ, SmoothBundleForm.eval₂_apply]
    exact mextDerivₗ_apply_fundamentalVectorField_eq_zero hinv hα ξ z (v 1)
  · rw [SmoothBundleForm.eval₂_swap, ← hξ, SmoothBundleForm.eval₂_apply,
      mextDerivₗ_apply_fundamentalVectorField_eq_zero hinv hα ξ z (v 0), neg_zero]

/-- A two-form on `M_Δ` whose pullback along `π : Z → M_Δ` is exact is closed. -/
theorem mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ
    {α : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    {β : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hβ : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff β =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 α) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    β ∈ closedForms 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
      (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) 2 := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  rw [SmoothForm.mem_closedForms_iff_isClosed,
    ← (hΔ.isSubmersion_delzantQuotientMk hi).isClosed_mpullback_iff
    DelzantQuotient.mk_surjective, hβ]
  exact SmoothForm.isClosed_mextDerivₗ α

/-! ### Facet connection forms -/

/-- **Connection forms of a facet.** A one-form `a` on the level `Z` is a connection form for the
facet `j` when it is invariant under the kernel torus `N_Δ` and pairs the fundamental vector field
`ξ_Z` of each `ξ` in the Lie algebra of `N_Δ` with `-t_j`, where `t ∈ ℝ^ι` are the angle velocities
of `ξ` in the torus `(ℝ / 2πℤ)^ι`. Since `N_Δ` acts on the coordinate `z_j` through the facet
character `χ_j(θ) = exp(-i θ_j)`, whose differential is `-i t_j`, such forms correspond to the
connections of the facet line `L_j = Z ×_{χ_j} ℂ`; that correspondence is not used here. -/
structure IsFacetConnectionForm (j : ι)
    (a : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1) :
    Prop where
  /-- A facet connection form is invariant under the kernel torus. -/
  mpullback_smul : letI := hΔ.delzantLevelChartedSpace hi
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.contMDiffSMul_kernelTorus hi
    ∀ g : kernelTorus i u, SmoothForm.mpullback (fun z : delzantLevel i u c ↦ g • z)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g) a = a
  /-- A facet connection form pairs `ξ_Z` with minus the `j`-th angle velocity of `ξ`. -/
  apply_fundamentalVectorField : letI := hΔ.delzantLevelChartedSpace hi
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := hΔ.contMDiffSMul_kernelTorus hi
    ∀ z ξ, a.val z ![fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u) ξ z] =
      -mfderiv 𝓘(ℝ, kernelTorusLieAlgebra i u) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun k : kernelTorus i u ↦ (k : Multiplicative (ι → AddCircle (2 * π))).toAdd) 1 ξ j

/-- **Facet connection forms exist.** Every facet has a connection form, for instance the pairing
of the covector `ξ ↦ t_j` with a connection form of the principal `N_Δ`-bundle `Z → M_Δ`, read
on `Z`. -/
theorem exists_isFacetConnectionForm (j : ι) :
    letI := hΔ.delzantLevelChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    ∃ a : SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1,
      hΔ.IsFacetConnectionForm hi j a := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  have := hΔ.isCancelSMul_kernelTorus hi
  -- The level is compact, hence σ-compact, so the bundle of orbits has a connection form.
  have : CompactSpace (delzantLevel i u c) :=
    isCompact_iff_compactSpace.1 (isCompact_delzantLevel hΔ.isBounded)
  -- The covector `ξ ↦ t_j` of the `j`-th angle velocity.
  let ν : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)) :=
    (LinearMap.proj j).comp (mfderiv 𝓘(ℝ, kernelTorusLieAlgebra i u)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun k : kernelTorus i u ↦ (k : Multiplicative (ι → AddCircle (2 * π))).toAdd) 1).toLinearMap
  obtain ⟨a, hinv, ha⟩ :=
    ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg
    (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u)
    (I' := 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (M := delzantLevel i u c) ν
  -- The kernel torus is commutative, so its coadjoint action fixes `ν`.
  exact ⟨a, fun g ↦ hinv g (Representation.mem_stabilizer.2 (by
    simp [coadjointRepresentation_eq_one])), fun z ξ ↦ ha z ξ⟩

/-- **The curvature form of a facet connection.** For a connection form `a` of a facet, `da` is the
pullback along `π : Z → M_Δ` of a unique two-form on `M_Δ`, the curvature form of `a`. -/
theorem IsFacetConnectionForm.existsUnique_mpullback_delzantQuotientMk_eq_mextDerivₗ {j : ι}
    {a : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : hΔ.IsFacetConnectionForm hi j a) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃! F : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2,
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff F =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 a :=
  let _ := (kernelTorusData i u hi).chartedSpace
  hΔ.existsUnique_mpullback_delzantQuotientMk_eq_mextDerivₗ hi
    (ν := -(LinearMap.proj j).comp (mfderiv 𝓘(ℝ, kernelTorusLieAlgebra i u)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun k : kernelTorus i u ↦ (k : Multiplicative (ι → AddCircle (2 * π))).toAdd) 1).toLinearMap)
    ha.mpullback_smul fun z ξ ↦ ha.apply_fundamentalVectorField z ξ

/-! ### The Liouville form of the level -/

omit [FiniteDimensional ℝ V] hΔ hi in
/-- On the level, the radial primitive `λ_z(v) = ω(z, v) / 2` of `ℂ^ι` pairs the generator of the
rotations by the angles `t ∈ 𝔫` with `Σ_j c_j t_j`: it is `-Σ_j t_j |z_j|² / 2`, and the moment map
`Σ_j t_j (|z_j|² / 2 + c_j)` vanishes on the level. -/
private theorem two_inv_mul_stdSymplecticForm_weightGenerator_neg (z : delzantLevel i u c)
    {t : ι → ℝ} (ht : t ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    2⁻¹ * stdSymplecticForm (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (weightGenerator (-t) z) = ∑ j, c j * t j := by
  have hz := mem_delzantLevel.1 z.property t ht
  rw [delzantMomentMap_apply] at hz
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    weightGenerator_apply_fst, weightGenerator_apply_snd, Pi.neg_apply] at hz ⊢
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← neg_eq_zero, ← hz, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Liouville form of the level is invariant under the kernel torus, which acts on `ℂ^ι` by
rotations, linear symplectic maps. -/
private theorem mpullback_smul_mpullback_coe_radialPrimitive (g : kernelTorus i u) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.contMDiffSMul_kernelTorus hi
    SmoothForm.mpullback (fun z : delzantLevel i u c ↦ g • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) g)
        (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.radialPrimitive) =
      SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.radialPrimitive := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  set R := torusRotation (g : Multiplicative (ι → AddCircle (2 * π))).toAdd
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ (hΔ.contMDiff_coe_delzantLevel hi)
    R.contMDiff (funext fun z ↦ coe_kernelTorus_smul g z),
    stdSymplecticForm.mpullback_radialPrimitive R (stdSymplecticForm_torusRotation _)]

/-- The Liouville form of the level pairs the fundamental vector field `ξ_Z` of the kernel torus
with `Σ_j c_j t_j`, where `t` are the angle velocities of `ξ`. -/
private theorem mpullback_coe_radialPrimitive_apply_fundamentalVectorField
    (z : delzantLevel i u c) (ξ : kernelTorusLieAlgebra i u) :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.contMDiffSMul_kernelTorus hi
    (SmoothForm.mpullback ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
        (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.radialPrimitive).val z
        ![fundamentalVectorField 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) (G := kernelTorus i u) ξ z] =
      ∑ j, c j * mfderiv 𝓘(ℝ, kernelTorusLieAlgebra i u) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun k : kernelTorus i u ↦ (k : Multiplicative (ι → AddCircle (2 * π))).toAdd) 1 ξ j := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  rw [SmoothForm.mpullback_apply_one, SymplecticForm.radialPrimitive_apply,
    Toric.mfderiv_coe_fundamentalVectorField _ _ hi z ξ]
  exact two_inv_mul_stdSymplecticForm_weightGenerator_neg z (hi.mfderiv_toAdd_coe_kernelTorus_mem ξ)

/-! ### The symplectic form by facet curvatures -/

/-- **The symplectic form of the Delzant quotient by facet curvatures.** For connection forms
`a_j` of the facets, with curvature forms `F_j` on `M_Δ`, `π^* F_j = d a_j`, the symplectic form
of `M_Δ` is `ω_Δ = -Σ_j c_j F_j + dγ` for a one-form `γ` on `M_Δ`. -/
theorem exists_delzantQuotientSymplecticForm_eq_neg_sum_add_mextDerivₗ
    {a : ι → letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : ∀ j, hΔ.IsFacetConnectionForm hi j (a j))
    {F : ι → letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      ∀ j, SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff (F j) =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 (a j)) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃ γ : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 1,
      hΔ.delzantQuotientSymplecticForm hi =
        -∑ j, c j • F j + mextDerivₗ 𝓘(ℝ, ProperSMul.QuotientModelSpace
          (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 1 γ := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffSMul_kernelTorus hi
  have hπ := hΔ.isSubmersion_delzantQuotientMk hi
  set θ := SmoothForm.mpullback
    ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (hΔ.contMDiff_coe_delzantLevel hi) stdSymplecticForm.radialPrimitive with hθ
  -- `λ + Σ_j c_j a_j` is invariant and kills the orbit directions, so it descends to `γ`.
  obtain ⟨γ, hγ, -⟩ :=
    hΔ.existsUnique_mpullback_delzantQuotientMk_eq_of_apply_fundamentalVectorField hi
    (α := θ + ∑ j, c j • a j)
    (fun g ↦ by
      simp only [map_add, map_sum, map_smul, (ha _).mpullback_smul g,
        hΔ.mpullback_smul_mpullback_coe_radialPrimitive hi g, θ])
    fun z ξ ↦ by
      have hθξ := hΔ.mpullback_coe_radialPrimitive_apply_fundamentalVectorField hi z ξ
      rw [← hθ] at hθξ
      simp [hθξ, (ha _).apply_fundamentalVectorField]
  refine ⟨γ, SmoothForm.mpullback_injective_of_surjective hπ.contMDiff
    DelzantQuotient.mk_surjective (hπ.surjective_mfderiv (by simp)) ?_⟩
  -- Both sides pull back to `dλ`, the restriction of `ω` to the level.
  rw [hΔ.mpullback_delzantQuotientMk_delzantQuotientSymplecticForm hi, map_add, map_neg, map_sum,
    ← SmoothForm.mextDerivₗ_mpullback, hγ, map_add, map_sum]
  simp only [map_smul, hF]
  rw [neg_add_cancel_comm_assoc, hθ, SmoothForm.mextDerivₗ_mpullback,
    SymplecticForm.mextDerivₗ_radialPrimitive]

/-! ### The symplectic class by facet curvature classes -/

/-- The class of minus a linear combination of closed two-forms on `M_Δ` is minus the linear
combination of their classes. -/
private theorem deRhamCohomology_mk_neg_sum_smul (r : ι → ℝ)
    {F : ι → letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      ∀ j, F j ∈ closedForms 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) 2) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2
        ⟨-∑ j, r j • F j, neg_mem (sum_mem fun j _ ↦ Submodule.smul_mem _ (r j) (hF j))⟩ =
      -∑ j, r j • deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2 ⟨F j, hF j⟩ := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  -- The additive structure of the closed forms on `M_Δ` is given explicitly: found by instance
  -- search through the atlas of `M_Δ`, it exceeds the default heartbeat budget.
  let _ : AddCommGroup (closedForms 𝓘(ℝ, ProperSMul.QuotientModelSpace
      (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (DelzantQuotient i u c) 2) := Submodule.addCommGroup _
  have h : (⟨-∑ j, r j • F j, neg_mem (sum_mem fun j _ ↦ Submodule.smul_mem _ (r j) (hF j))⟩ :
      closedForms _ _ 2) = -∑ j, r j • ⟨F j, hF j⟩ := Subtype.ext (by simp)
  rw [h, map_neg, map_sum]
  simp only [map_smul]

/-- **The symplectic class of the Delzant quotient by facet curvature classes.** In de Rham
cohomology, `[ω_Δ] = -Σ_j c_j [F_j]` for the curvature forms `F_j` of any connection forms of the
facets. -/
theorem deRhamCohomology_mk_delzantQuotientSymplecticForm
    {a : ι → letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : ∀ j, hΔ.IsFacetConnectionForm hi j (a j))
    {F : ι → letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      ∀ j, SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff (F j) =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 (a j)) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2
        ⟨hΔ.delzantQuotientSymplecticForm hi,
          (hΔ.isSymplectic_delzantQuotientSymplecticForm hi).isClosed.mem_closedForms⟩ =
      -∑ j, c j • deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2
        ⟨F j, hΔ.mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ hi (hF j)⟩ := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  obtain ⟨γ, hγ⟩ := hΔ.exists_delzantQuotientSymplecticForm_eq_neg_sum_add_mextDerivₗ hi ha hF
  -- `ω_Δ` and `-Σ_j c_j F_j` differ by the exact form `dγ`.
  have hFc := fun j ↦ hΔ.mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ hi (hF j)
  rw [← hΔ.deRhamCohomology_mk_neg_sum_smul hi c hFc, deRhamCohomology.mk_eq_mk_iff]
  simp only [hγ, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ γ

/-! ### Independence of the connection and linear relations -/

/-- **The curvature class does not depend on the connection.** For two connection forms `a`, `a'`
of the same facet, with curvature forms `F`, `F'`, the difference `a' - a` is the pullback of a
one-form `γ` on `M_Δ`, and `F' = F + dγ`. -/
theorem IsFacetConnectionForm.exists_mpullback_eq_sub_and_eq_add_mextDerivₗ {j : ι}
    {a a' : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : hΔ.IsFacetConnectionForm hi j a) (ha' : hΔ.IsFacetConnectionForm hi j a')
    {F F' : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff F =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 a)
    (hF' : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff F' =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 a') :
    letI := hΔ.delzantLevelChartedSpace hi
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantLevel hi ∞
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃ γ : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 1,
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff γ = a' - a ∧
      F' = F + mextDerivₗ 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 1 γ := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffSMul_kernelTorus hi
  have hπ := hΔ.isSubmersion_delzantQuotientMk hi
  -- `a' - a` is invariant and kills the orbit directions, so it descends to `γ`.
  obtain ⟨γ, hγ, -⟩ :=
    hΔ.existsUnique_mpullback_delzantQuotientMk_eq_of_apply_fundamentalVectorField hi
    (α := a' - a) (fun g ↦ by rw [map_sub, ha.mpullback_smul g, ha'.mpullback_smul g])
    fun z ξ ↦ by simp [ha.apply_fundamentalVectorField, ha'.apply_fundamentalVectorField]
  refine ⟨γ, hγ, SmoothForm.mpullback_injective_of_surjective hπ.contMDiff
    DelzantQuotient.mk_surjective (hπ.surjective_mfderiv (by simp)) ?_⟩
  rw [map_add, hF, hF', ← SmoothForm.mextDerivₗ_mpullback, hγ, map_sub, add_sub_cancel]

omit [FiniteDimensional ℝ V] hΔ hi in
/-- A linear functional `ℓ` on `V` takes the facet normals to the coefficients of a linear
relation `Σ_j ℓ(i(u_j)) t_j = 0` on the angle velocities `t ∈ 𝔫`. -/
private theorem sum_mul_eq_zero_of_mem_ker (ℓ : Module.Dual ℝ V) {t : ι → ℝ}
    (ht : t ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    ∑ j, ℓ (i (u j)) * t j = 0 := by
  have h := congrArg ℓ (LinearMap.mem_ker.1 ht)
  rw [Fintype.linearCombination_apply, map_sum, map_zero] at h
  simpa [mul_comm] using h

/-- **Linear relations between the facet curvature forms.** For connection forms `a_j` of the
facets with curvature forms `F_j` and every linear functional `ℓ` on `V`, the form
`Σ_j ℓ(i(u_j)) F_j` is exact. -/
theorem exists_sum_smul_eq_mextDerivₗ (ℓ : Module.Dual ℝ V)
    {a : ι → letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : ∀ j, hΔ.IsFacetConnectionForm hi j (a j))
    {F : ι → letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      ∀ j, SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff (F j) =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 (a j)) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    ∃ b : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 1,
      ∑ j, ℓ (i (u j)) • F j = mextDerivₗ 𝓘(ℝ, ProperSMul.QuotientModelSpace
        (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 1 b := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := hΔ.delzantQuotientChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.isManifold_delzantQuotient hi
  have := hΔ.contMDiffSMul_kernelTorus hi
  have hπ := hΔ.isSubmersion_delzantQuotientMk hi
  -- `Σ_j ℓ(i(u_j)) a_j` is invariant and kills the orbit directions, so it descends to `b`.
  obtain ⟨b, hb, -⟩ :=
    hΔ.existsUnique_mpullback_delzantQuotientMk_eq_of_apply_fundamentalVectorField hi
    (α := ∑ j, ℓ (i (u j)) • a j)
    (fun g ↦ by simp only [map_sum, map_smul, (ha _).mpullback_smul g])
    fun z ξ ↦ by
      simpa [(ha _).apply_fundamentalVectorField] using
        sum_mul_eq_zero_of_mem_ker ℓ (hi.mfderiv_toAdd_coe_kernelTorus_mem ξ)
  refine ⟨b, SmoothForm.mpullback_injective_of_surjective hπ.contMDiff
    DelzantQuotient.mk_surjective (hπ.surjective_mfderiv (by simp)) ?_⟩
  rw [map_sum, ← SmoothForm.mextDerivₗ_mpullback, hb, map_sum]
  simp only [map_smul, hF]

/-- **Linear relations between the facet curvature classes.** For every linear functional `ℓ` on
`V`, `Σ_j ℓ(i(u_j)) [F_j] = 0` in de Rham cohomology. -/
theorem sum_smul_deRhamCohomology_mk_eq_zero (ℓ : Module.Dual ℝ V)
    {a : ι → letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : ∀ j, hΔ.IsFacetConnectionForm hi j (a j))
    {F : ι → letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      ∀ j, SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff (F j) =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 (a j)) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    ∑ j, ℓ (i (u j)) • deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace
      (kernelTorusLieAlgebra i u) (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2
      ⟨F j, hΔ.mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ hi (hF j)⟩ = 0 := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  obtain ⟨b, hb⟩ := hΔ.exists_sum_smul_eq_mextDerivₗ hi ℓ ha hF
  rw [← neg_eq_zero, ← hΔ.deRhamCohomology_mk_neg_sum_smul hi, deRhamCohomology.mk_eq_zero_iff]
  simp only [hb, exactForms_succ]
  exact ⟨-b, map_neg _ b⟩

/-- **The curvature class does not depend on the connection**: two connection forms of the same
facet have curvature forms with the same de Rham class. -/
theorem IsFacetConnectionForm.deRhamCohomology_mk_eq {j : ι}
    {a a' : letI := hΔ.delzantLevelChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      SmoothForm 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) ℝ 1}
    (ha : hΔ.IsFacetConnectionForm hi j a) (ha' : hΔ.IsFacetConnectionForm hi j a')
    {F F' : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (DelzantQuotient i u c) ℝ 2}
    (hF : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff F =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 a)
    (hF' : letI := hΔ.delzantLevelChartedSpace hi
      letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hΔ.isManifold_delzantLevel hi ∞
      haveI := hΔ.isManifold_delzantQuotient hi
      SmoothForm.mpullback (DelzantQuotient.mk : delzantLevel i u c → DelzantQuotient i u c)
        (hΔ.isSubmersion_delzantQuotientMk hi).contMDiff F' =
        mextDerivₗ 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) 1 a') :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hΔ.isManifold_delzantQuotient hi
    deRhamCohomology.mk 𝓘(ℝ, ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
        (Fin (Fintype.card ι + finrank ℝ V) → ℝ)) 2
        ⟨F', hΔ.mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ hi hF'⟩ =
      deRhamCohomology.mk _ 2
        ⟨F, hΔ.mem_closedForms_of_mpullback_delzantQuotientMk_eq_mextDerivₗ hi hF⟩ := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hΔ.isManifold_delzantQuotient hi
  obtain ⟨γ, -, hγ⟩ := ha.exists_mpullback_eq_sub_and_eq_add_mextDerivₗ hΔ hi ha' hF hF'
  rw [deRhamCohomology.mk_eq_mk_iff]
  simp only [hγ, add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ γ

end IsDelzant

end TauCeti.Toric
