/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Dual

/-!
# Hermitian duality for bundle-valued `(0,1)`-forms

On a complex curve, the Hermitian Riesz isomorphism of a coefficient bundle turns an
antilinear tangent covector into a complex-linear tangent covector valued in the complex
dual bundle. For the convention in which `h` is conjugate-linear in its first argument, the map
sends `η` to `v ↦ (e ↦ h(η v, e))`. It is real-linear and conjugate-linear in the coefficient
scalar.
-/

public noncomputable section

open Bundle Complex Module Set Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Complex-linear tangent covectors on a complex curve valued in the dual of `V`. -/
abbrev CanonicalDualCovectors (V : M → Type*) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] (x : M) :=
  TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x)

variable [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance : VectorBundle ℝ F V := VectorBundle.restrictScalars ℝ ℂ F V

variable {n : ℕ∞ω} (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) n F V)
  (hI : ∀ x (v w : V x), g.inner x (I • v) (I • w) = g.inner x v w)

local notation "J" => ofComplexManifold ℂ M
local notation "ZeroOne" x:max => zeroOneFormSubmodule (V := V) (ofComplexManifold ℂ M) x

private def hermitianRieszReal (x : M) : V x ≃L[ℝ] StrongDual ℂ (V x) := by
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  letI : ∀ y, InnerProductSpace ℂ (V y) := g.complexInnerProductSpace hI
  letI := FiniteDimensional.completeSpace ℂ F
  haveI : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  haveI : FiniteDimensional ℝ (V x) := Module.Finite.trans ℂ (V x)
  let e := bundleToDual F V ℂ x
  exact (e.toLinearEquiv.restrictScalarsₛₗ ℝ).toContinuousLinearEquiv

omit [IsManifold 𝓘(ℂ) ∞ M] in
private theorem hermitianRieszReal_smul (x : M) (c : ℂ) (v : V x) :
    hermitianRieszReal g hI x (c • v) = (starRingEnd ℂ c) • hermitianRieszReal g hI x v := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ y, InnerProductSpace ℂ (V y) := g.complexInnerProductSpace hI
  let := FiniteDimensional.completeSpace ℂ F
  simp only [hermitianRieszReal, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_restrictScalarsₛₗ, LinearIsometryEquiv.coe_toLinearEquiv]
  exact map_smulₛₗ _ c v

omit [IsManifold 𝓘(ℂ) ∞ M] in
private theorem hermitianRieszReal_smul_I (x : M) (v : V x) :
    hermitianRieszReal g hI x (I • v) = -(I • hermitianRieszReal g hI x v) := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [hermitianRieszReal_smul, conj_I, smul_apply, smul_eq_mul,
    _root_.neg_apply, neg_mul]

private def tangentRealification (x : M) :
    TangentSpace 𝓘(ℂ) x ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  ((tangentSpaceCastModel 𝓘(ℂ) x).restrictScalars ℝ).trans
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm

omit [IsManifold 𝓘(ℂ) ∞ M] in
private theorem tangentRealification_apply (x : M) (v : TangentSpace 𝓘(ℂ) x) :
    tangentRealification x v =
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm ((tangentSpaceCastModel 𝓘(ℂ) x) v) :=
  rfl

private theorem tangentRealification_smul_I (x : M) (v : TangentSpace 𝓘(ℂ) x) :
    tangentRealification x (I • v) = (J) x (tangentRealification x v) :=
  (ofComplexManifold_apply x ((tangentSpaceCastModel 𝓘(ℂ) x) v)).symm

private def zeroOneToCanonicalDual (x : M) (η : ZeroOne x) :
    CanonicalDualCovectors V x :=
  ((hermitianRieszReal g hI x).toContinuousLinearMap.comp
    (η.val.comp (tangentRealification x).toContinuousLinearMap)).complexOfMapISmul fun v ↦ by
    have hη := isZeroOneForm_iff.mp (((J).mem_zeroOneFormSubmodule_iff x η.val).mp η.property)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      tangentRealification_smul_I, hη, map_neg, hermitianRieszReal_smul_I, _root_.neg_neg]

private theorem zeroOneToCanonicalDual_apply (x : M) (η : ZeroOne x)
    (v : TangentSpace 𝓘(ℂ) x) :
    zeroOneToCanonicalDual g hI x η v =
      hermitianRieszReal g hI x (η.val (tangentRealification x v)) := by
  unfold zeroOneToCanonicalDual
  exact congrFun (ContinuousLinearMap.coe_complexOfMapISmul _ _) v

private def canonicalDualToZeroOne (x : M) (η : CanonicalDualCovectors V x) : ZeroOne x :=
  ⟨(hermitianRieszReal g hI x).symm.toContinuousLinearMap.comp
      ((η.restrictScalars ℝ).comp (tangentRealification x).symm.toContinuousLinearMap), by
    apply ((J).mem_zeroOneFormSubmodule_iff x _).mpr
    apply isZeroOneForm_iff.mpr
    intro v
    apply (hermitianRieszReal g hI x).injective
    have hv : (tangentRealification x).symm ((J) x v) = I • (tangentRealification x).symm v := by
      apply (tangentRealification x).injective
      rw [tangentRealification_smul_I, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, hv, map_smul, map_neg, hermitianRieszReal_smul_I,
      _root_.neg_neg, ContinuousLinearEquiv.apply_symm_apply]⟩

private theorem canonicalDualToZeroOne_apply (x : M) (η : CanonicalDualCovectors V x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (canonicalDualToZeroOne g hI x η).val v =
      (hermitianRieszReal g hI x).symm (η ((tangentRealification x).symm v)) :=
  rfl

/-- The Hermitian identification of the native `(0,1)` fibre with the dual-valued canonical
covectors, regarded over `ℝ`. -/
def zeroOneFormCanonicalDualEquiv (x : M) : ZeroOne x ≃L[ℝ] CanonicalDualCovectors V x := by
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  letI : ∀ y, InnerProductSpace ℂ (V y) := g.complexInnerProductSpace hI
  haveI : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  haveI : FiniteDimensional ℝ (V x) := Module.Finite.trans ℂ (V x)
  letI : ContinuousSMul ℝ (ZeroOne x) := by
    refine ⟨Topology.IsInducing.subtypeVal.continuous_iff.2 ?_⟩
    change Continuous (fun p : ℝ × ZeroOne x ↦ p.1 • p.2.val)
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  letI : ContinuousSMul ℝ (TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x)) := by
    constructor
    have h : Continuous (fun p : ℝ × (TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x)) ↦
        (p.1 : ℂ) • p.2) := (continuous_ofReal.comp continuous_fst).smul continuous_snd
    refine h.congr fun p ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [smul_apply, real_smul, smul_eq_mul]
  letI : FiniteDimensional ℝ (ZeroOne x) :=
    FiniteDimensional.of_injective (((J).zeroOneFormSubmodule (V := V) x).subtype.restrictScalars ℝ)
      Subtype.val_injective
  change ZeroOne x ≃L[ℝ] (TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x))
  let e : ZeroOne x ≃ₗ[ℝ] (TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x)) :=
    { toFun := zeroOneToCanonicalDual g hI x
      invFun := canonicalDualToZeroOne g hI x
      map_add' := fun η η' ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [zeroOneToCanonicalDual_apply]
      map_smul' := fun r η ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [zeroOneToCanonicalDual_apply]
      left_inv := fun η ↦ by
        apply Subtype.ext
        ext v
        simp [zeroOneToCanonicalDual_apply, canonicalDualToZeroOne_apply]
      right_inv := fun η ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [zeroOneToCanonicalDual_apply, canonicalDualToZeroOne_apply] }
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := ZeroOne x)
    (F := TangentSpace 𝓘(ℂ) x →L[ℂ] StrongDual ℂ (V x)) e

/-- Evaluation of the Hermitian identification on a tangent vector and a coefficient vector. -/
@[simp]
theorem zeroOneFormCanonicalDualEquiv_apply (x : M) (η : ZeroOne x)
    (v : TangentSpace 𝓘(ℂ) x) (w : V x) :
    let v' := (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm ((tangentSpaceCastModel 𝓘(ℂ) x) v)
    zeroOneFormCanonicalDualEquiv g hI x η v w =
      (g.inner x (η.val v') w : ℂ) + I * (g.inner x (I • η.val v') w : ℂ) := by
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : ∀ y, InnerProductSpace ℂ (V y) := g.complexInnerProductSpace hI
  let := FiniteDimensional.completeSpace ℂ F
  change zeroOneToCanonicalDual g hI x η v w = _
  simp only [zeroOneToCanonicalDual_apply, hermitianRieszReal,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_restrictScalarsₛₗ,
    LinearIsometryEquiv.coe_toLinearEquiv, bundleToDual_apply, g.complexInnerProductSpace_inner,
    tangentRealification_apply]

/-- The real fibre equivalence is conjugate-linear for the coefficient complex action. -/
theorem zeroOneFormCanonicalDualEquiv_smul (x : M) (c : ℂ) (η : ZeroOne x) :
    zeroOneFormCanonicalDualEquiv g hI x (c • η) =
      (starRingEnd ℂ c) • zeroOneFormCanonicalDualEquiv g hI x η := by
  apply ContinuousLinearMap.ext
  intro v
  change zeroOneToCanonicalDual g hI x (c • η) v =
    ((starRingEnd ℂ c) • zeroOneToCanonicalDual g hI x η) v
  simp [zeroOneToCanonicalDual_apply, hermitianRieszReal_smul]

private theorem contMDiffAt_complexClm {E G X H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
    {IX : ModelWithCorners ℝ X H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → E →L[ℂ] G} {p : N}
    (hf : ∀ v, ContMDiffAt IX 𝓘(ℝ, G) n (fun q ↦ f q v) p) :
    ContMDiffAt IX 𝓘(ℝ, E →L[ℂ] G) n f p := by
  let d := finrank ℂ E
  have hd : d = finrank ℂ (Fin d → ℂ) := (finrank_fin_fun ℂ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℂ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  let eR : (Fin d → G) ≃L[ℝ] (E →L[ℂ] G) := e₂.symm.restrictScalars' ℝ
  have he₂ : ContMDiffAt IX 𝓘(ℝ, Fin d → G) n (fun q ↦ e₂ (f q)) p :=
    contMDiffAt_pi_module_iff.mpr fun i ↦ hf _
  refine (eR.toContinuousLinearMap.contMDiffAt.comp p he₂).congr_of_eventuallyEq
    (.of_forall fun q ↦ ?_)
  change f q = eR (e₂ (f q))
  simp only [eR, ContinuousLinearEquiv.coe_restrictScalars', ContinuousLinearEquiv.symm_apply_apply]

omit [IsManifold 𝓘(ℂ) ∞ M] in
private theorem contMDiffAt_preferredFrame {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {W : M → Type*}
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace E W)]
    [∀ x, Nonempty (W x)] [FiberBundle E W] (x : M) (u : E) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E y ((trivializationAt E W x).symm y u)) x := by
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := u)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt E W x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E W x)] with y hy
  exact congrArg Prod.snd ((trivializationAt E W x).apply_mk_symm hy u)

local notation "P" => (Fin (finrank ℝ ℂ / 2 * finrank ℂ F) → ℂ)
local notation "Q" => (ℂ →L[ℂ] StrongDual ℂ F)
local notation "IR" => 𝓘(ℝ, ℂ)

/-- In the native range and dual-Hom bundle structures, the Hermitian identification of
`(0,1)`-forms with dual-valued canonical covectors is smooth over the real field. -/
theorem contMDiff_zeroOneFormCanonicalDual (hn : n ≤ ∞) [ContMDiffVectorBundle n F V IR] :
    letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
    letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
    ContMDiff ((IR).prod 𝓘(ℝ, P)) ((IR).prod 𝓘(ℝ, Q)) n
      (fun p : TotalSpace P (fun x ↦ ZeroOne x) ↦ TotalSpace.mk' Q
        (E := CanonicalDualCovectors V) p.proj
        (zeroOneFormCanonicalDualEquiv g hI p.proj p.snd)) := by
  let := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
  let := (J).zeroOneFiberBundle (F := F) (V := V) n hn
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle IR n F V := Bundle.instIsContMDiffRiemannianBundle g
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hbase : ContMDiffAt ((IR).prod 𝓘(ℝ, P)) IR n
      (TotalSpace.proj : TotalSpace P (fun x ↦ ZeroOne x) → M) p := contMDiffAt_proj _
  refine ⟨hbase, contMDiffAt_complexClm (fun u ↦ contMDiffAt_complexClm fun w ↦ ?_)⟩
  let et := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) p.proj
  let e := trivializationAt F V p.proj
  have ht : ContMDiffAt IR ((IR).prod 𝓘(ℝ, ℂ)) n
      (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace IR) y (tangentRealification y (et.symm y u)))
      p.proj := by
    have h := (TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) M n).contMDiffAt.comp
      p.proj (contMDiffAt_preferredFrame (W := TangentSpace 𝓘(ℂ)) p.proj u)
    refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    change TotalSpace.mk' ℂ y (tangentRealification y (et.symm y u)) =
      TangentBundle.restrictScalarsHomeomorph ℝ M ⟨y, et.symm y u⟩
    rw [TangentBundle.restrictScalarsHomeomorph_apply]
    rfl
  have hw := (contMDiffAt_preferredFrame (W := V) p.proj w).comp p hbase
  have hη : ContMDiffAt ((IR).prod 𝓘(ℝ, P)) ((IR).prod 𝓘(ℝ, ℂ →L[ℝ] F)) n
      (fun q : TotalSpace P (fun x ↦ ZeroOne x) ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
        (E := fun x ↦ TangentSpace IR x →L[ℝ] V x) q.proj q.snd.val) p := by
    exact ((J).contMDiff_zeroOneFormInclusion (F := F) (V := V) n hn p).congr_of_eventuallyEq
      (.of_forall fun q ↦ ((J).zeroOneFormInclusion_apply (F := F) P q).symm)
  have hu := hη.clm_bundle_apply (ht.comp p hbase)
  have hi := (contMDiffAt_const (c := I)).smul_totalSpace hu
  have hpair := (ofRealCLM.contMDiffAt.comp p (hu.inner_bundle hw)).add
    ((smulIEquiv ℂ).toContinuousLinearMap.contMDiffAt.comp p
      (ofRealCLM.contMDiffAt.comp p (hi.inner_bundle hw)))
  refine hpair.congr_of_eventuallyEq ?_
  filter_upwards [hbase.continuousAt.preimage_mem_nhds
    (et.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℂ)) p.proj)),
    hbase.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V p.proj))] with q hqt hqe
  rw [hom_trivializationAt_apply,
    inCoordinates_apply_eq₂ hqt hqe (by simp [Trivial.eq_trivialization]),
    zeroOneFormCanonicalDualEquiv_apply]
  simp only [Trivial.eq_trivialization, Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Pi.add_apply, Function.comp_apply, ofRealCLM_apply, g.inner_eq, tangentRealification_apply,
    ContinuousLinearEquiv.coe_coe, smulIEquiv_apply, smul_eq_mul, et]

local instance canonicalDualContinuousAdd (x : M) : ContinuousAdd (StrongDual ℂ (V x)) := by
  change ContinuousAdd (V x →L[ℂ] ℂ)
  infer_instance

local instance canonicalDualContinuousConstSMulComplex (x : M) :
    ContinuousConstSMul ℂ (StrongDual ℂ (V x)) := by
  change ContinuousConstSMul ℂ (V x →L[ℂ] ℂ)
  infer_instance

local instance canonicalDualContinuousConstSMulReal (x : M) :
    ContinuousConstSMul ℝ (StrongDual ℂ (V x)) := by
  change ContinuousConstSMul ℝ (V x →L[ℂ] ℂ)
  infer_instance

/-- The complex action on the iterated Hom fibre is multiplication on the scalar values. -/
local instance canonicalDualCovectorsModuleComplex (x : M) :
    Module ℂ (CanonicalDualCovectors V x) :=
  ContinuousLinearMap.module

/-- The real action on the iterated Hom fibre is multiplication on the scalar values. -/
local instance canonicalDualCovectorsModuleReal (x : M) : Module ℝ (CanonicalDualCovectors V x) :=
  ContinuousLinearMap.module

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
private theorem vectorBundle_real_canonicalDualCovectors :
    VectorBundle ℝ Q (CanonicalDualCovectors V) := by
  let : NormedAddCommGroup (StrongDual ℂ F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  exact VectorBundle.restrictScalars ℝ ℂ Q (CanonicalDualCovectors V)

private theorem vectorBundle_real_zeroOne (hn : n ≤ ∞) [ContMDiffVectorBundle n F V IR] :
    letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
    letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
    VectorBundle ℝ P (fun x ↦ ZeroOne x) := by
  let := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
  let := (J).zeroOneFiberBundle (F := F) (V := V) n hn
  let := (J).zeroOneVectorBundle (F := F) (V := V) n hn
  exact VectorBundle.restrictScalars ℝ ℂ P (fun x ↦ ZeroOne x)

private theorem contMDiff_zeroOneFormCanonicalDual_symm (hn : n ≤ ∞)
    [ContMDiffVectorBundle n F V IR] :
    letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
    letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
    ContMDiff ((IR).prod 𝓘(ℝ, Q)) ((IR).prod 𝓘(ℝ, P)) n
      (fun p : TotalSpace Q (CanonicalDualCovectors V) ↦
        TotalSpace.mk' P (E := fun x ↦ ZeroOne x) p.proj
          ((zeroOneFormCanonicalDualEquiv g hI p.proj).symm p.snd)) := by
  let := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
  let := (J).zeroOneFiberBundle (F := F) (V := V) n hn
  let : VectorBundle ℝ P (fun x ↦ ZeroOne x) := vectorBundle_real_zeroOne (F := F) (V := V) hn
  let : VectorBundle ℝ Q (CanonicalDualCovectors V) :=
    vectorBundle_real_canonicalDualCovectors (F := F) (V := V)
  let : NormedAddCommGroup (StrongDual ℂ F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  let : FiniteDimensional ℝ P := Module.Finite.trans ℂ P
  have h := contMDiff_bundle_symm (IB := IR) (F₁ := P) (F₂ := Q) (n := n)
    (E₁ := fun x ↦ ZeroOne x) (E₂ := CanonicalDualCovectors V) (zeroOneFormCanonicalDualEquiv g hI)
  exact h (contMDiff_zeroOneFormCanonicalDual g hI hn)

/-- Hermitian duality is a real bundle diffeomorphism between the native `(0,1)`-range and the
bundle of dual-valued canonical covectors. -/
def zeroOneFormCanonicalDualDiffeomorph (hn : n ≤ ∞) [ContMDiffVectorBundle n F V IR] :
    letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
    letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
    TotalSpace P (fun x ↦ ZeroOne x) ≃ₘ^n⟮(IR).prod 𝓘(ℝ, P), (IR).prod 𝓘(ℝ, Q)⟯
      TotalSpace Q (CanonicalDualCovectors V) := by
  letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
  letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
  exact
    { toFun := fun p ↦ ⟨p.proj, zeroOneFormCanonicalDualEquiv g hI p.proj p.snd⟩
      invFun := fun p ↦ ⟨p.proj, (zeroOneFormCanonicalDualEquiv g hI p.proj).symm p.snd⟩
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      contMDiff_toFun := contMDiff_zeroOneFormCanonicalDual g hI hn
      contMDiff_invFun := contMDiff_zeroOneFormCanonicalDual_symm g hI hn }

/-- The bundle diffeomorphism fixes the base and acts by Hermitian duality on the fibre. -/
@[simp]
theorem zeroOneFormCanonicalDualDiffeomorph_apply (hn : n ≤ ∞) [ContMDiffVectorBundle n F V IR] :
    letI := subbundleTopology (ℂ →L[ℝ] F) (F' := P) ((J).zeroOneFormSubmodule (V := V))
    letI := (J).zeroOneFiberBundle (F := F) (V := V) n hn
    ∀ p : TotalSpace P (fun x ↦ ZeroOne x),
      zeroOneFormCanonicalDualDiffeomorph g hI hn p =
        ⟨p.proj, zeroOneFormCanonicalDualEquiv g hI p.proj p.snd⟩ :=
  fun _ ↦ rfl

end TauCeti
