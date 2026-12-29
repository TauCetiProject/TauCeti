/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.SelfDual.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
import TauCeti.Analysis.PDE.SeibergWitten.Reducible

/-!
# Reducible Seiberg–Witten configurations and the wall

A configuration `(A, ψ)` of a `Spinᶜ` structure `s` of rank four is *reducible* if `ψ = 0`. This
file determines the perturbations `η` for which the Seiberg–Witten equations have a reducible
solution.

Over a closed oriented Riemannian four-manifold `B` the equations with perturbation `η` say for
`(A, 0)` that `F_A⁺ = η⁺`. As `A` runs over the connections on the determinant line, the curvature
`F_A` runs over all closed forms in one class. So the set of `η` with a reducible solution, the
*wall* of `s`, is an affine subspace of the two-forms (`TauCeti.SpinCStructure.reducibleWall`). For
every connection `A₀` it is the set where `H⁺ (F_{A₀} - η) = 0`, for the self-dual harmonic
projection `H⁺`. Its codimension is `b₂⁺`. No assumption is made on the determinant line, which may
have torsion Chern class.

As elsewhere in this directory, imaginary forms are indexed by real ones, so `F_A` and `η` are real
two-forms. The connection on the tangent bundle, which only enters the Dirac equation, is any metric
connection.

## Main definitions

* `TauCeti.SpinCStructure.reducibleWall`: the wall of `s`.

## Main results

* `TauCeti.SpinCStructure.exists_isSolution_and_spinor_eq_zero_iff`: there is a reducible solution
  exactly when `η` lies on the wall.
* `TauCeti.SpinCStructure.mem_reducibleWall_iff`: `η` lies on the wall exactly when
  `H⁺ (F_{A₀} - η) = 0`, for any connection `A₀`.
* `TauCeti.SpinCStructure.finrank_quotient_direction_reducibleWall`: the wall has codimension `b₂⁺`.
* `TauCeti.SpinCStructure.dense_compl_reducibleWall`,
  `TauCeti.SpinCStructure.isPathConnected_compl_reducibleWall`: the complement of the wall is dense
  if `b₂⁺ > 0` and path-connected if `b₂⁺ > 1`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Definition 3 and Proposition 4,
  pp. 4–6.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-! ### The equations for a reducible configuration -/

section Reducible

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov}
  {om : Manifold.Orientation IB B (Fin (2 + 2))}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {η : SmoothForm IB B ℝ 2}

include hom in
/-- **The Seiberg–Witten equations for a reducible configuration** `(A, 0)` with perturbation `η`
reduce to `F_A⁺ = η⁺`. -/
theorem MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero
    {c : s.MonopoleConfiguration o hQ b ρ hρ IB} (hc : c.spinor = 0) :
    c.IsSolution hs hcov η ↔
      SmoothForm.selfDualPart om c.connection.isConnectionForm.circleCurvature =
        SmoothForm.selfDualPart om η := by
  have hq (x : B) : s.quadraticTwoFormSelfDual o hQ b ρ hρ (c.spinor x) = 0 := by
    apply s.selfDualTwoFormBundleInclusion_injective
    simp [hc]
  have hD (x : B) : s.halfSpinorDiracOperator o hQ b ρ hρ hs c.connection.val cov
      (rfl : (-1 : ℂ) = -1) hcov c.spinor x = 0 := by
    rw [← halfSpinorDiracSection_apply s hs cov rfl hcov c.connection.isConnectionForm]
    simp [hc]
  rw [MonopoleConfiguration.isSolution_iff, and_iff_left hD, ← sub_eq_zero, ← map_sub]
  simp only [hq]
  rw [Subtype.ext_iff, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [SmoothForm.coe_selfDualPart, RoughForm.selfDualPart_eq_selfDualProjCLM]
  exact selfDualPartForm_eq_zero_iff (hom x)

end Reducible

/-! ### The wall -/

section Wall

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (CoordinateSpace n) B]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space B] [CompactSpace B]
  (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin (2 + 2)))

section Definition

variable {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

/-- The **wall** of a `Spinᶜ` structure `s` over a closed oriented Riemannian four-manifold: the
two-forms `η` whose self-dual part is that of a closed form in the curvature class of the
determinant line. By `TauCeti.SpinCStructure.mem_reducibleWall_iff_exists` these are the `η` with
`η⁺ = F_A⁺` for some connection `A` on the determinant line. The class is taken for a chosen
connection, and does not depend on it (`TauCeti.SpinCStructure.reducibleWall_eq_selfDualWall`). -/
def reducibleWall : AffineSubspace ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2) :=
  deRhamCohomology.selfDualWall (k := 1) om <| deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) 2
    ⟨_, (exists_isConnectionForm (IB := 𝓘(ℝ, CoordinateSpace n)) (IG := 𝓡 1) (G := Circle)
      (P := spinCDetCircleBundle 4 hpos s.P)).choose_spec.isClosed_circleCurvature.mem_closedForms⟩

variable {s}

/-- **The wall does not depend on a reference connection**: it is the wall of the curvature class of
every connection `A₀` on the determinant line. -/
theorem reducibleWall_eq_selfDualWall (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n)) :
    s.reducibleWall om =
      deRhamCohomology.selfDualWall (k := 1) om (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) 2
        ⟨_, A₀.isConnectionForm.isClosed_circleCurvature.mem_closedForms⟩) := by
  rw [reducibleWall]
  exact congrArg _ (IsConnectionForm.deRhamCohomology_mk_circleCurvature_eq _ _)

/-- `η` lies on the wall exactly when `F_A⁺ = η⁺` for some connection `A` on the determinant
line. -/
theorem mem_reducibleWall_iff_exists {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2} :
    η ∈ s.reducibleWall om ↔ ∃ A : s.DetConnection 𝓘(ℝ, CoordinateSpace n),
      SmoothForm.selfDualPart om A.isConnectionForm.circleCurvature =
        SmoothForm.selfDualPart om η := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := 𝓘(ℝ, CoordinateSpace n)) (IG := 𝓡 1)
    (G := Circle) (P := spinCDetCircleBundle 4 hpos s.P)
  have h := SeibergWitten.exists_selfDualPart_curvaturePairing_eq_selfDualPart_iff
    (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
    ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1))
    (fun g ↦ Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g _)
    ContinuousMonoidHom.groupLieAlgebraWeight_id_circleExpGenerator om hA₀ (η := η)
  simp only [← IsConnectionForm.circleCurvature_def] at h
  rw [reducibleWall_eq_selfDualWall om ⟨A₀, mem_connectionForms_iff.2 hA₀⟩, ← h]
  constructor
  · rintro ⟨A, hA, hη⟩
    exact ⟨⟨A, mem_connectionForms_iff.2 hA⟩, hη⟩
  · rintro ⟨A, hη⟩
    exact ⟨A.val, A.isConnectionForm, hη⟩

/-- **The equation of the wall**: `η` lies on the wall exactly when the self-dual harmonic part of
`F_{A₀} - η` vanishes, for any reference connection `A₀` on the determinant line. -/
theorem mem_reducibleWall_iff [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n))
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2} :
    η ∈ s.reducibleWall om ↔
      selfDualHarmonicProjection (k := 1) om even_two
        (A₀.isConnectionForm.circleCurvature - η) = 0 := by
  rw [reducibleWall_eq_selfDualWall om A₀]
  exact deRhamCohomology.mem_selfDualWall_mk_iff om even_two

variable (s) in
/-- **The wall has codimension `b₂⁺`**, the dimension of the space of classes of closed self-dual
two-forms. -/
theorem finrank_quotient_direction_reducibleWall :
    finrank ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2 ⧸ (s.reducibleWall om).direction) =
      finrank ℝ (deRhamCohomology.selfDualClasses om) :=
  deRhamCohomology.finrank_quotient_direction_selfDualWall om even_two _

variable (s) in
/-- The direction of the wall is the kernel of the self-dual harmonic projection. -/
theorem direction_reducibleWall [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] :
    (s.reducibleWall om).direction =
      LinearMap.ker (selfDualHarmonicProjection (k := 1) om even_two) :=
  deRhamCohomology.direction_selfDualWall om even_two _

variable (s) in
/-- The wall is nonempty. -/
theorem reducibleWall_nonempty :
    (s.reducibleWall om : Set (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2)).Nonempty :=
  deRhamCohomology.selfDualWall_nonempty om _

section Topology

variable [TopologicalSpace (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2)]
  [IsTopologicalAddGroup (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2)]
  [ContinuousSMul ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2)]

variable (s) in
/-- **A generic perturbation is off the wall** when `b₂⁺ > 0`: the complement of the wall is dense,
for every vector space topology on the smooth two-forms. -/
theorem dense_compl_reducibleWall (hb : 0 < finrank ℝ (deRhamCohomology.selfDualClasses om)) :
    Dense (s.reducibleWall om : Set (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2))ᶜ :=
  deRhamCohomology.dense_compl_selfDualWall om even_two _ hb

variable (s) in
/-- **Perturbations off the wall are joined by paths off the wall** when `b₂⁺ > 1`, for every vector
space topology on the smooth two-forms. -/
theorem isPathConnected_compl_reducibleWall
    (hb : 1 < finrank ℝ (deRhamCohomology.selfDualClasses om)) :
    IsPathConnected (s.reducibleWall om : Set (SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2))ᶜ :=
  deRhamCohomology.isPathConnected_compl_selfDualWall om even_two _ hb

end Topology

end Definition

/-! ### Reducible solutions -/

section Solutions

/-- The Clifford multiplication of cotangent vectors needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceReducible :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- The orthonormal frames need only a metric of class `C¹`. -/
local instance instIsContMDiffRiemannianBundleOneTangentSpaceReducible :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  .of_le (n := ∞) (by norm_num)

variable [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {hcov : CovariantDerivative.IsMetricCompatible
    (V := fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) cov}
  {om}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2}

include hom in
/-- **Reducible solutions exist exactly on the wall.** The Seiberg–Witten equations with
perturbation `η` have a solution `(A, 0)` if and only if `η` lies on the wall of `s`. -/
theorem exists_isSolution_and_spinor_eq_zero_iff :
    (∃ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n),
        c.IsSolution hs hcov η ∧ c.spinor = 0) ↔ η ∈ s.reducibleWall om := by
  rw [mem_reducibleWall_iff_exists]
  constructor
  · rintro ⟨c, hc, hc₀⟩
    exact ⟨c.connection, (MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom hc₀).1 hc⟩
  · rintro ⟨A, hA⟩
    let c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n) := ⟨A, 0⟩
    have hc : c.spinor = 0 := rfl
    exact ⟨c, (MonopoleConfiguration.isSolution_iff_of_spinor_eq_zero hom hc).2 hA, hc⟩

include hom in
/-- **Off the wall every solution is irreducible.** -/
theorem MonopoleConfiguration.IsSolution.spinor_ne_zero
    {c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n)}
    (hc : c.IsSolution hs hcov η) (hη : η ∉ s.reducibleWall om) : c.spinor ≠ 0 :=
  fun h ↦ hη ((exists_isSolution_and_spinor_eq_zero_iff hom).1 ⟨c, hc, h⟩)

end Solutions

end Wall

end TauCeti.SpinCStructure
