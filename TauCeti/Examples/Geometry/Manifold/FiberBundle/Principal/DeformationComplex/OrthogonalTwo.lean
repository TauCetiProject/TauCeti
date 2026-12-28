/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.Subgroup.Torus.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.SecondCohomology.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Algebra.Lie.Abelian
import TauCeti.Examples.Geometry.Manifold.FiberBundle.Principal.Gauge.OrthogonalTwo
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.ParallelSection
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.TopCohomology
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Duality

/-!
# Checks: the deformation complex of an `O(2)`-bundle over a surface

Let `P → Σ` be a smooth principal bundle with structure group the orthogonal group `O(2)` over a
closed connected oriented surface of genus `g`. The Lie algebra `𝔬(2)` is a line
(`TauCeti.Examples.OrthogonalTwo.finrank_model`), so it is abelian and equal to its centre, and the
reflections act on it by `-1`
(`TauCeti.Examples.OrthogonalTwo.adjointContinuousLinearMap_eq_det_smul`). Hence the central local
system `𝔷_P = P ×_Ad 𝔷` is the whole adjoint bundle, a flat real line bundle whose monodromy is the
orientation character of `P`. This character is nontrivial exactly when the total space of `P` is
connected
(`exists_isLocallyConstant_op_smul_eq_mul_det_iff_not_preconnectedSpace`, in the namespace
`TauCeti.Examples.OrthogonalTwo`). This file computes the cohomology of `𝔷_P` in degree zero and in
the top degree, and the cohomology of the deformation complex of every connection form `A` on `P`.
The answer depends on the bundle, and not only on the group:

| total space of `P` | `H⁰(𝔷_P) = H⁰_A` | `H²(𝔷_P)`, `H²_A` | `dim H¹_A` | flat connections |
| --- | --- | --- | --- | --- |
| connected | `0` | `0` | `2g - 2` | exist |
| disconnected | a line | lines | `2g` | exist exactly when `[F_A] = 0` |

* **Connected total space.** There is no nonzero parallel section, so by twisted Poincaré duality
  `H²(Σ; 𝔷_P) = 0`. The central curvature class, the only obstruction to a flat connection for an
  abelian Lie algebra, lies in this group, so `P` carries a flat connection
  (`exists_isConnectionForm_adCurvature_eq_zero_of_preconnectedSpace`, in the namespace
  `TauCeti.Examples.OrthogonalTwo`). The linearised curvature `d_A : Ω¹ → Ω²` is onto at every
  connection form, and `dim H¹_A = 2g - 2`
  (`TauCeti.Examples.OrthogonalTwo.finrank_adCohomologyOne_add_two_of_preconnectedSpace`, stated
  without subtraction). By contrast, for the connected group `U(1)`, which has the same Lie algebra,
  `d_A` is never onto and `dim H¹_A = 2g`.
* **Disconnected total space.** The bundle is orientable and reduces to `SO(2)`, and the dimensions
  are those of a `U(1)`-bundle.

The genus enters through an isomorphism of `π₁(Σ, b₀)` with the group of the closed orientable
surface of genus `g`, as in the Euler formula
(`adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace`, in the namespace
`TauCeti.PrincipalBundle`).

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1.2 (the deformation complex of a flat connection and its duality).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §7 (cohomology with
  values in a flat line bundle, and its Poincaré duality).
-/

public section

noncomputable section

open Bundle Manifold Matrix Module
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace TauCeti.Examples.OrthogonalTwo

open TauCeti.Lie TauCeti.PrincipalBundle

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The Lie algebra `𝔬(2)` -/

section LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A skew-symmetric real `2 × 2` matrix is determined by its upper right entry, which is
arbitrary. -/
private theorem nonempty_linearEquiv_model : Nonempty (ℝ ≃ₗ[ℝ] Model) := by
  have hmem (A : Matrix (Fin 2) (Fin 2) ℝ) :
      (unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
          (unitarySubgroup (GL (Fin 2) ℝ)) ↔ Aᴴ = -A :=
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg A
  have hskew (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᴴ = -A) (h : A 0 1 = 0) : A = 0 := by
    have h' (i j : Fin 2) : A j i = -A i j := by
      simpa using congrFun (congrFun hA i) j
    have h00 := h' 0 0
    have h11 := h' 1 1
    have h10 := h' 0 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  let φ : Model →ₗ[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ 0 1) ∘ₗ
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)).toLinearEquiv.toLinearMap ∘ₗ
      Submodule.subtype _
  have hφ (X : Model) : φ X = unitsLieAlgebraLieEquiv X.val 0 1 := rfl
  refine ⟨(LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).2 fun X hX ↦ ?_,
    fun c ↦ ?_⟩).symm⟩
  · have hA := (hmem (unitsLieAlgebraLieEquiv X.val)).1
      (by rw [LieEquiv.symm_apply_apply]; exact X.property)
    exact Subtype.ext (unitsLieAlgebraLieEquiv.injective ((hskew _ hA hX).trans (map_zero _).symm))
  · refine ⟨⟨unitsLieAlgebraLieEquiv.symm !![0, c; -c, 0], (hmem _).2 ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [hφ, LieEquiv.apply_symm_apply]
      simp

end LieAlgebra

/-- **`𝔬(2)` is a line.** -/
theorem finrank_model : finrank ℝ Model = 1 :=
  let ⟨e⟩ := nonempty_linearEquiv_model
  e.finrank_eq.symm.trans (finrank_self ℝ)

/-- **`𝔬(2)` is abelian**, being a line. -/
theorem isLieAbelian_groupLieAlgebra :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :=
  let ⟨e⟩ := nonempty_linearEquiv_model
  isLieAbelian_of_linearEquiv_self (R := ℝ)
    (L := GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) e

/-! ### The cohomology of `𝔷_P` -/

section Bundle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [∀ b, MulAction (unitarySubgroup (GL (Fin 2) ℝ))ᵐᵒᵖ (P b)] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)]
  [PrincipalBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [PreconnectedSpace B]

/-- **For a connected total space, `H⁰(𝔷_P) = 0`**, as a statement on the closed central
zero-forms. -/
theorem adCenterClosedForms_zero_eq_bot_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    adCenterClosedForms (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) 0 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ Subtype.ext <|
    eq_zero_of_isLocallyConstant_of_preconnectedSpace (mem_adTensorialForms.1 ξ.property)
      (mem_adCenterClosedForms_zero_iff_isLocallyConstant.1 hξ)

/-- **For a disconnected total space, `H⁰(𝔷_P)` is a line**: evaluation at a point identifies it
with `𝔬(2)`. -/
theorem finrank_adCenterClosedForms_zero_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)) :
    finrank ℝ (adCenterClosedForms (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) 0) = 1 := by
  have := continuousMul_of_contMDiffMul 𝓘(ℝ, Model) ∞ (G := unitarySubgroup (GL (Fin 2) ℝ))
  obtain ⟨x₀⟩ : Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hP inferInstance
  -- Every vector of `𝔬(2)` is the value at `x₀` of a parallel section, so it is an invariant.
  have htop : Representation.invariants ((adjointRepresentation ℝ 𝓘(ℝ, Model)
      (unitarySubgroup (GL (Fin 2) ℝ))).comp
        (componentStabilizer (unitarySubgroup (GL (Fin 2) ℝ)) x₀).subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun X ↦ ?_
    obtain ⟨ξ, hξ, hc, rfl⟩ :=
      exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace
        (IB := IB) hP x₀ X
    have h := (adCenterClosedFormsZeroEquivInvariants IB 𝓘(ℝ, Model) x₀
      ⟨⟨ξ, mem_adTensorialForms.2 hξ⟩,
        mem_adCenterClosedForms_zero_iff_isLocallyConstant.2 hc⟩).property
    rwa [coe_adCenterClosedFormsZeroEquivInvariants_apply] at h
  rw [(adCenterClosedFormsZeroEquivInvariants IB 𝓘(ℝ, Model) x₀).finrank_eq, htop, finrank_top]
  exact finrank_model

section Closed

variable [FiniteDimensional ℝ EB] [IB.Boundaryless] [CompactSpace B] [T2Space B] {n : ℕ}
  (o : Manifold.Orientation IB B (Fin (n + 1)))

include o

/-- **For a connected total space, the top cohomology of `𝔷_P` vanishes**, over a closed connected
oriented base of dimension `n + 1`. -/
theorem subsingleton_adCenterCohomology_top_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    Subsingleton
      (adCenterCohomology (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) (n + 1)) :=
  (adCenterCohomology.subsingleton_top_iff o).2 adCenterClosedForms_zero_eq_bot_of_preconnectedSpace

/-- **For a disconnected total space, the top cohomology of `𝔷_P` is a line**, over a closed
connected oriented base of dimension `n + 1`. -/
theorem finrank_adCenterCohomology_top_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)) :
    finrank ℝ (adCenterCohomology (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) (n + 1)) =
      1 := by
  rw [adCenterCohomology.finrank_top_eq_finrank_adCenterClosedForms_zero o,
    finrank_adCenterClosedForms_zero_of_not_preconnectedSpace hP]

end Closed

/-! ### The deformation complex -/

variable {β : Model →L[ℝ] Model →L[ℝ] Model}
  (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ)), β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod 𝓘(ℝ, Model))
    (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 1}

omit [PreconnectedSpace B] in
/-- **For `O(2)`, `H⁰_A = H⁰(𝔷_P)`**: since `𝔬(2)` is abelian, the parallel sections of the adjoint
bundle for any connection form are the locally constant ones. -/
theorem ker_adCovariantDeriv_eq (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantDeriv hβ hA) =
      adCenterClosedForms (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) 0 :=
  have := isLieAbelian_groupLieAlgebra
  (ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff hβ hA).2
    (adDerivedCohomologyZero_eq_bot hβ hA)

include hβ in
/-- The bracket of `𝔬(2)` vanishes; in particular every curvature form takes central values. -/
private theorem bracket_eq_zero (X Y : Model) : β X Y = 0 :=
  have := isLieAbelian_groupLieAlgebra
  (hβ X Y).trans (trivial_lie_zero (GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ)))
    (GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) X Y)

section Surface

variable [FiniteDimensional ℝ EB] [IB.Boundaryless] [CompactSpace B] [T2Space B]
  (o : Manifold.Orientation IB B (Fin 2))

include o

/-- **For a connected total space, `H²_A = 0`**: over a closed connected oriented surface, the
linearised curvature `d_A : Ω¹ → Ω²` is onto at every connection form. -/
theorem subsingleton_adCohomologyTwo_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hA : IsConnectionForm A) : Subsingleton (adCohomologyTwo hβ hA) :=
  (adCohomologyTwo.subsingleton_iff o hβ hA fun _ _ _ ↦ bracket_eq_zero hβ _ _).2
    ((ker_adCovariantDeriv_eq hβ hA).trans adCenterClosedForms_zero_eq_bot_of_preconnectedSpace)

/-- **For a disconnected total space, `H²_A` is a line**, over a closed connected oriented surface
and for every connection form. -/
theorem finrank_adCohomologyTwo_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (hA : IsConnectionForm A) : finrank ℝ (adCohomologyTwo hβ hA) = 1 := by
  rw [adCohomologyTwo.finrank_eq_finrank_ker_adCovariantDeriv o hβ hA fun _ _ _ ↦
    bracket_eq_zero hβ _ _, ker_adCovariantDeriv_eq hβ hA,
    finrank_adCenterClosedForms_zero_of_not_preconnectedSpace hP]

/-- **An `O(2)`-bundle with connected total space over a closed oriented surface carries a flat
connection.** The obstruction, the central curvature class, lies in `H²(Σ; 𝔷_P) = 0`. -/
theorem exists_isConnectionForm_adCurvature_eq_zero_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    ∃ (A : SmoothForm (IB.prod 𝓘(ℝ, Model))
        (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 1)
      (hA : IsConnectionForm A), adCurvature hβ hA = 0 :=
  have := isLieAbelian_groupLieAlgebra
  let ⟨A, hA, hF⟩ :=
    exists_isConnectionForm_gaugeCurvature_eq_zero_of_adCenterClosedForms_zero_eq_bot o hβ
      adCenterClosedForms_zero_eq_bot_of_preconnectedSpace
  ⟨A, hA, Subtype.ext ((coe_adCurvature hβ hA).trans hF)⟩

end Surface

end Bundle

/-! ### The dimension of `H¹_A` over a surface of genus `g` -/

section Genus

variable {B : Type}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [SigmaCompactSpace B]
  [PathConnectedSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [∀ b, MulAction (unitarySubgroup (GL (Fin 2) ℝ))ᵐᵒᵖ (P b)] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)]
  [PrincipalBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  {β : Model →L[ℝ] Model →L[ℝ] Model}
  (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ)), β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod 𝓘(ℝ, Model))
    (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 1}
  {b₀ : B} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)

include e

/-- **For a connected total space, `dim H¹_A = 2g - 2`** for every connection form, over a base with
the fundamental group of the closed orientable surface of genus `g`. In particular `g ≠ 0`. -/
theorem finrank_adCohomologyOne_add_two_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hA : IsConnectionForm A) : finrank ℝ (adCohomologyOne hβ hA) + 2 = 2 * g := by
  have h := adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace hβ hA
    (fun _ _ _ ↦ bracket_eq_zero hβ _ _) e
  rwa [ker_adCovariantDeriv_eq hβ hA, adCenterClosedForms_zero_eq_bot_of_preconnectedSpace,
    finrank_bot, finrank_model, mul_one, mul_one, mul_zero, add_zero] at h

/-- **For a disconnected total space, `dim H¹_A = 2g`** for every connection form, over a base with
the fundamental group of the closed orientable surface of genus `g`. -/
theorem finrank_adCohomologyOne_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (hA : IsConnectionForm A) : finrank ℝ (adCohomologyOne hβ hA) = 2 * g := by
  have h := adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace hβ hA
    (fun _ _ _ ↦ bracket_eq_zero hβ _ _) e
  rw [ker_adCovariantDeriv_eq hβ hA, finrank_adCenterClosedForms_zero_of_not_preconnectedSpace hP,
    finrank_model] at h
  omega

end Genus

end TauCeti.Examples.OrthogonalTwo
