/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Commutative
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Reduced
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-!
# The Atiyah–Bott form for a commutative structure group

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, whose structure group
`G` is commutative, such as a torus, and let `κ` be a bilinear form on its Lie algebra `𝔤`. For a
commutative group, `H¹_A(Σ; ad P)` is the de Rham cohomology of `Σ` with coefficients in `𝔤`
(`TauCeti.PrincipalBundle.adCohomologyOneEquivPi`), and the Atiyah–Bott form
`Ω(a, b) = ∫_Σ κ(a ∧ b)` of tensorial one-forms is the wedge-and-integration pairing of the
`𝔤`-valued one-forms on `Σ` to which they descend
(`TauCeti.PrincipalBundle.atiyahBottForm_eq_atiyahBottFormWith_of_isMulCommutative`).

For forms on `Σ` with values in any finite-dimensional space, nondegeneracy of this pairing needs no
symmetry or invariance of `κ`, and follows from Poincaré duality for real coefficients
(`TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`): if a closed `𝔤`-valued one-form `a` on
`Σ` has `∫_Σ κ(a ∧ b) = 0` for every closed `b`, then for every `z ∈ 𝔤` the real component
`κ(a, z)` pairs to zero with every closed real one-form `c`, testing against `b = c z`, so it is
exact. Every functional on `𝔤` is such a component, `κ` being nondegenerate, so `a` is exact
(`TauCeti.mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero`).

The adjoint action of a commutative group is trivial, so the curvature of every connection form
takes values fixed by it, and the nondegeneracy of the Atiyah–Bott form on `H¹_A(Σ; ad P)` is the
case of `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_nondegenerate` with no condition on
the connection.

## Main results

* `TauCeti.mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero`: a closed `𝔤`-valued
  one-form on a closed oriented surface that is Ω-orthogonal to every closed one is exact.
* `TauCeti.PrincipalBundle.atiyahBottForm_eq_atiyahBottFormWith_of_isMulCommutative`: for a
  commutative structure group, the Atiyah–Bott form of tensorial one-forms is that of the
  `𝔤`-valued one-forms on the base.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9 (the symplectic form on the tangent
  spaces `H¹` of the moduli space of flat connections).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the nondegenerate alternating pairing on `H¹_A(Σ; ad P)`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Closed `𝔤`-valued one-forms on a surface -/

section Base

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  (o : Manifold.Orientation I M (Fin 2)) {κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ}

/-- **A closed `𝔤`-valued one-form Ω-orthogonal to the closed ones is exact.** On a closed oriented
surface, let `κ` be a bilinear form on the finite-dimensional space `𝔨` that is nondegenerate in
its first argument. If a closed `𝔨`-valued one-form `a` has `∫_M κ(a ∧ b) = 0` for every closed
`𝔨`-valued one-form `b`, then `a = dξ` for a `𝔨`-valued function `ξ`. -/
theorem mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) {a : SmoothForm I M 𝔨 1}
    (ha : a ∈ LinearMap.ker (mextDerivₗ I 1))
    (h : ∀ b ∈ LinearMap.ker (mextDerivₗ I 1), atiyahBottFormWith κ o a b = 0) :
    a ∈ LinearMap.range (mextDerivₗ I 0) := by
  rw [SmoothForm.mem_range_mextDerivₗ_iff_forall_mapCoeff]
  intro ℓ
  -- Every functional on `𝔨` is `κ(·, z)`: `u ↦ κ(u, ·)` is injective, so its flip is surjective.
  obtain ⟨z, hz⟩ := (LinearMap.flip_surjective_iff₁
      (B := ContinuousLinearMap.coeLM ℝ ∘ₗ (κ : 𝔨 →ₗ[ℝ] 𝔨 →L[ℝ] ℝ))).2
    ((injective_iff_map_eq_zero _).2 fun u hu ↦ hκ' u (LinearMap.congr_fun hu))
    (ℓ : 𝔨 →ₗ[ℝ] ℝ)
  obtain rfl : κ.flip z = ℓ := ContinuousLinearMap.ext (LinearMap.congr_fun hz)
  -- The component `κ(a, z)` is closed and pairs to zero with every closed real one-form `c`,
  -- tested against `b = c z`; by Poincaré duality it is exact.
  have hc : SmoothForm.mapCoeff (κ.flip z) a ∈ closedForms I M 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mapCoeff,
      LinearMap.mem_ker.1 ha, map_zero]
  have hzero : deRhamCohomology.mk I 1 ⟨_, hc⟩ = 0 :=
    (deRhamCohomology.atiyahBottForm_nondegenerate o).1 _ fun y ↦ by
      obtain ⟨c, rfl⟩ := deRhamCohomology.mk_surjective I 1 y
      have hb : SmoothForm.mapCoeff ((ContinuousLinearMap.id ℝ ℝ).smulRight z) c.val ∈
          LinearMap.ker (mextDerivₗ I 1) := by
        rw [LinearMap.mem_ker, SmoothForm.mextDerivₗ_mapCoeff,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 c.property, map_zero]
      have h' := h _ hb
      rw [atiyahBottFormWith_apply, ← SmoothForm.coe_wedgeWith,
        SmoothForm.wedgeWith_mapCoeff_smulRight, SmoothForm.coe_wedge] at h'
      rwa [deRhamCohomology.atiyahBottForm_mk, TauCeti.atiyahBottForm_apply]
  rwa [deRhamCohomology.mk_eq_zero_iff, exactForms_succ] at hzero

end Base

/-! ### The Atiyah–Bott form on `H¹_A` -/

namespace PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] [IsMulCommutative G]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))

omit [T2Space B] [FiniteDimensional ℝ EG] in
/-- **For a commutative structure group the Atiyah–Bott form is that of the base**:
`Ω(a, b) = ∫_Σ κ(a ∧ b)` for tensorial one-forms is the Atiyah–Bott form of the `𝔤`-valued
one-forms on the base to which they descend. -/
theorem atiyahBottForm_eq_atiyahBottFormWith_of_isMulCommutative
    (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o a b =
      atiyahBottFormWith κ o (adTensorialFormsEquiv G P IB IG 1 a)
        (adTensorialFormsEquiv G P IB IG 1 b) := by
  rw [atiyahBottForm_apply, adPairing_eq_wedgeWith_adTensorialFormsEquiv,
    atiyahBottFormWith_apply, SmoothForm.coe_wedgeWith]

end PrincipalBundle

end TauCeti
