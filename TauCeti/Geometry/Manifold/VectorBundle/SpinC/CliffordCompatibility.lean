/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMul
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Clifford compatibility of induced `Spinᶜ` connections

The induced connections on the vector bundle and on the two half-spinor bundles of a smooth
principal `Spinᶜ(4)` bundle differentiate Clifford multiplication by the product rule. This is
the compatibility needed to differentiate the Clifford symbol in the square of a chiral
Dirac operator.

The smooth rotation and half-spin actions give the induced connections on the existing
associated bundles. The pointwise isometry `TauCeti.SpinCStructure.vectorEquiv` identifies the
associated vectors with the original real vector bundle. For a smooth frame map this isometry
is a bundle diffeomorphism, so the Leibniz rule also applies directly to vector fields in the
original bundle.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter II, §4.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Manifold Module Module.End TauCeti TauCeti.CliffordAlgebra
open scoped ContDiff Manifold Topology

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}

namespace TauCeti.SpinCStructure.VectorModel

omit [Fact (finrank ℝ V = 4)] in
/-- The rotation action of `Spinᶜ(4)` on the vector model is smooth. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] :
    ContMDiffSMul IG 𝓘(ℝ, VectorModel hQ b) k SpinC (VectorModel hQ b) where
  contMDiff_smul := by
    have : Fact (finrank ℝ V = 4) := ⟨by simpa using finrank_eq_card_basis b.toBasis⟩
    let actionRep : ContRepresentation ℝ SpinC (VectorModel hQ b) :=
      .ofMonoidHom ((Module.End.toContinuousLinearMap (VectorModel hQ b)).toMonoidHom.comp
        (DistribMulAction.toModuleEnd ℝ (VectorModel hQ b)))
    have hπ : ∀ (g : SpinC) (v : VectorModel hQ b), actionRep g v = g • v := fun _ _ ↦ rfl
    have h : Continuous actionRep := continuous_clm_apply.mpr fun v ↦ by
      simp only [hπ]
      exact continuous_smul.comp (continuous_id.prodMk continuous_const)
    exact ((actionRep.contMDiff_apply (I := IG) h).of_le ENat.LEInfty.out).congr fun p ↦ hπ p.1 p.2

end TauCeti.SpinCStructure.VectorModel

variable {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

namespace Orientation.HalfSpinModel

/-- The `Spinᶜ(4)` action on the half-spin model is smooth. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] :
    ContMDiffSMul IG 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε) k SpinC
      (o.HalfSpinModel hQ b ρ hρ ε) where
  contMDiff_smul := by
    let e : o.HalfSpinModel hQ b ρ hρ ε ≃L[ℝ] eigenspace (ρ (chirality Q o)) ε :=
      toEigenspace.toContinuousLinearEquiv.restrictScalars ℝ
    have h := e.symm.contDiff.contMDiff.comp <|
      (contMDiff_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε).comp
        (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
    refine (h.of_le ENat.LEInfty.out).congr fun p ↦ e.injective ?_
    have he (ψ : o.HalfSpinModel hQ b ρ hρ ε) : e ψ = toEigenspace ψ := rfl
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    simpa only [he] using (toEigenspace_smul p.1 p.2)

end Orientation.HalfSpinModel

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

universe w

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB X] [IsManifold IB ∞ X]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IG]

/-- The connections induced by a common principal `Spinᶜ(4)` form on the vector and half-spinor
bundles satisfy the Clifford Leibniz rule `∇_u (c(v) ψ) = c(∇_u v) ψ + c(v) ∇_u ψ`. -/
theorem covariantDerivative_cliffordMulVectorBundle
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace SpinC s.P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1) (hε : ε' = -ε)
    {v : ∀ x, s.vectorBundle hQ b x} {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x} {x : X}
    (hv : MDifferentiableAt IB (IB.prod 𝓘(ℝ, VectorModel hQ b))
      (fun y ↦ TotalSpace.mk' (VectorModel hQ b) y (v y)) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (u : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A
        (fun y ↦ s.cliffordMulVectorBundle o hQ b ρ hρ hε y (v y) (ψ y)) x u =
      s.cliffordMulVectorBundle o hQ b ρ hρ hε x
        (AssociatedBundle.covariantDerivative A v x u) (ψ x) +
      s.cliffordMulVectorBundle o hQ b ρ hρ hε x
        (v x) (AssociatedBundle.covariantDerivative A ψ x u) := by
  have hmul (y : X) (w : s.vectorBundle hQ b y) (φ : s.halfSpinorBundle o hQ b ρ hρ ε y) :
      s.cliffordMulVectorBundle o hQ b ρ hρ hε y w φ =
        AssociatedBundle.bilinearMap (P := s.P) (cliffordMulL o hQ b ρ hρ hε)
          (cliffordMulL_smul_smul hε) y w φ := by
    obtain ⟨p⟩ := s.nonempty_P y
    obtain ⟨w, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) p).2 w
    obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) p).2 φ
    rw [cliffordMulVectorBundle_mk, AssociatedBundle.bilinearMap_mk]
  simpa only [hmul] using
    AssociatedBundle.covariantDerivative_bilinearMap A (cliffordMulL o hQ b ρ hρ hε)
      (cliffordMulL_smul_smul hε) hv hψ u

end TauCeti.SpinCStructure

namespace TauCeti.SpinCStructure

open VectorModel

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB X] (s : SpinCStructure F E 4)

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable (hframe : ∀ w : E₄, ContMDiff (IB.prod IG) (IB.prod 𝓘(ℝ, F)) ∞
  (fun q : ManifoldTotalSpace SpinC s.P ↦
    let f := s.toFrame ((ManifoldTotalSpace.homeomorph SpinC s.P).symm q)
    TotalSpace.mk' F f.proj (f.frame w)))

omit [VectorBundle ℝ F E] in
include hframe in
private theorem contMDiffAt_frameAt_preferredSection (x : X) (w : E₄) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (s.frameAt ((trivializationAt SpinC s.P x).symm y 1) w)) x := by
  have hp := PrincipalBundle.contMDiffAt_preferredSection («IG» := IG) (IB := IB) (n := ∞)
    (G := SpinC) (P := s.P) x
  rw [PrincipalBundle.preferredSection_def] at hp
  let p (y : X) := (trivializationAt SpinC s.P x).symm y 1
  have hw := (hframe w (ManifoldTotalSpace.homeomorph SpinC s.P ⟨x, p x⟩)).comp x hp
  refine hw.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  have hy := (ManifoldTotalSpace.homeomorph SpinC s.P).symm_apply_apply ⟨y, p y⟩
  have heq := (congrArg s.toFrame hy).trans (s.toFrame_mk (p y))
  exact (congrArg (fun f : OrthonormalFrameBundle ℝ F E E₄ ↦
    TotalSpace.mk' F f.proj (f.frame w)) heq).symm

include hframe in
/-- A smooth `Spinᶜ` frame map identifies the associated vector bundle smoothly and isometrically
with the original real vector bundle. Smoothness of the frame map is expressed by smooth evaluation
on each fixed model vector. The bundle map sends `[p, v]` to the vector with coordinates `v` in the
frame of `p`. -/
def vectorBundleDiffeomorph :
    TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b)
      ≃ₘ^∞⟮IB.prod 𝓘(ℝ, VectorModel hQ b), IB.prod 𝓘(ℝ, F)⟯ TotalSpace F E := by
  refine bundleDiffeomorph (fun x ↦ (s.vectorEquiv hQ b x).symm.toContinuousLinearEquiv) ?_
  intro z
  let t := trivializationAt F E z.proj
  let p (x : X) := (trivializationAt SpinC s.P z.proj).symm x 1
  let coord (q : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b)) :=
    (trivializationAt (VectorModel hQ b) (s.vectorBundle hQ b) z.proj q).2
  have hproj : ContMDiffAt (IB.prod 𝓘(ℝ, VectorModel hQ b)) IB ∞
      (TotalSpace.proj : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b) → X) z :=
    Bundle.contMDiffAt_proj (s.vectorBundle hQ b)
  have ht : (fun q : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b) ↦ q.proj) ⁻¹'
      t.baseSet ∈ 𝓝 z :=
    (t.open_baseSet.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' z.proj)
  let frameCoords (q : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b)) : E₄ →L[ℝ] F :=
    t.continuousLinearMapAt ℝ q.proj ∘L
      (s.frameAt (p q.proj)).toContinuousLinearEquiv.toContinuousLinearMap
  -- A linear family on the finite-dimensional frame model is smooth if each evaluation is.
  have hcoords : ContMDiffAt (IB.prod 𝓘(ℝ, VectorModel hQ b)) 𝓘(ℝ, E₄ →L[ℝ] F) ∞ frameCoords z := by
    refine TauCeti.contMDiffAt_clm_apply.2 fun w ↦ ?_
    have heval := (contMDiffAt_frameAt_preferredSection s hframe z.proj w).comp z hproj
    refine (Bundle.contMDiffAt_totalSpace_iff.mp heval).2.congr_of_eventuallyEq ?_
    filter_upwards [ht] with q hq
    simp only [frameCoords, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hq]
    rfl
  have hc : ContMDiffAt (IB.prod 𝓘(ℝ, VectorModel hQ b)) 𝓘(ℝ, VectorModel hQ b) ∞ coord z :=
    (Bundle.contMDiffAt_totalSpace_iff (IB := IB) (IM := IB.prod 𝓘(ℝ, VectorModel hQ b))).mp
      (contMDiffAt_id (x := z)) |>.2
  let e := (toVector (hQ := hQ) (b := b)).trans b.repr
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hproj, ?_⟩
  refine (hcoords.clm_apply
    (e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp z hc)).congr_of_eventuallyEq ?_
  filter_upwards [ht, (trivializationAt SpinC s.P z.proj).open_baseSet.preimage
    (FiberBundle.continuous_proj (VectorModel hQ b) (s.vectorBundle hQ b)) |>.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' z.proj)] with q hqt hqp
  -- The associated vector coordinate and principal section are read in the same frame.
  have hq : AssociatedBundle.mk SpinC (p q.proj) (coord q) = q.snd :=
    AssociatedBundle.mk_symm_one_trivializationAt_snd hqp q.snd
  simp only [← hq, vectorEquiv_symm_mk, vectorFrame_symm_apply, frameCoords,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hqt,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply, e,
    LinearIsometryEquiv.trans_apply]
  rfl

/-- The diffeomorphism from the associated vector bundle evaluates the inverse of
`vectorEquiv` in each fibre. -/
@[simp]
theorem vectorBundleDiffeomorph_apply (q : TotalSpace (VectorModel hQ b) (s.vectorBundle hQ b)) :
    s.vectorBundleDiffeomorph (IB := IB) (hframe := hframe) q =
      TotalSpace.mk' F q.proj ((s.vectorEquiv hQ b q.proj).symm q.snd) := by
  unfold vectorBundleDiffeomorph
  exact bundleDiffeomorph_apply _ _ q

/-- The inverse diffeomorphism takes an original vector to its class in the associated bundle. -/
@[simp]
theorem vectorBundleDiffeomorph_symm_apply (q : TotalSpace F E) :
    (s.vectorBundleDiffeomorph (IB := IB) (hQ := hQ) (b := b) (hframe := hframe)).symm q =
      TotalSpace.mk' (VectorModel hQ b) q.proj (s.vectorEquiv hQ b q.proj q.snd) := by
  unfold vectorBundleDiffeomorph
  exact bundleDiffeomorph_symm_apply _ _ q

open Orientation.HalfSpinModel in
include hframe in
/-- Clifford multiplication by sections of the original real bundle satisfies the Leibniz rule.
The vector derivative is computed in the associated bundle and returned to the original fibre
by the inverse of `vectorEquiv`. -/
theorem covariantDerivative_cliffordMul [IsManifold IB ∞ X]
    [ContMDiffFiberBundle ∞ SpinC s.P IB IG]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace SpinC s.P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1) (hε : ε' = -ε)
    {v : ∀ x, E x} {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ ε x} {x : X}
    (hv : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (v y)) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (u : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A
        (fun y ↦ s.cliffordMul o hQ b ρ hρ hε y (v y) (ψ y)) x u =
      s.cliffordMul o hQ b ρ hρ hε x ((s.vectorEquiv hQ b x).symm
        (AssociatedBundle.covariantDerivative A (fun y ↦ s.vectorEquiv hQ b y (v y)) x u))
        (ψ x) +
      s.cliffordMul o hQ b ρ hρ hε x (v x) (AssociatedBundle.covariantDerivative A ψ x u) := by
  have hvs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, VectorModel hQ b))
      (fun y ↦ TotalSpace.mk' (VectorModel hQ b) y (s.vectorEquiv hQ b y (v y))) x := by
    let d := s.vectorBundleDiffeomorph (IB := IB) (hQ := hQ) (b := b) (hframe := hframe)
    have hs : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, VectorModel hQ b))
        d.symm (TotalSpace.mk' F x (v x)) :=
      d.symm.contMDiffAt.mdifferentiableAt (by simp)
    dsimp only [d] at hs
    simpa only [Function.comp_def, vectorBundleDiffeomorph_symm_apply] using hs.comp x hv
  have hmul (w : s.vectorBundle hQ b x) :
      s.cliffordMulVectorBundle o hQ b ρ hρ hε x w (ψ x) =
        s.cliffordMul o hQ b ρ hρ hε x ((s.vectorEquiv hQ b x).symm w) (ψ x) := by
    rw [← cliffordMulVectorBundle_vectorEquiv, LinearIsometryEquiv.apply_symm_apply]
  simpa only [cliffordMulVectorBundle_vectorEquiv, hmul, LinearIsometryEquiv.symm_apply_apply] using
    s.covariantDerivative_cliffordMulVectorBundle A hε hvs hψ u

end TauCeti.SpinCStructure
