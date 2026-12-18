/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.AutomorphyFactor
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Basic
public import TauCeti.Geometry.Manifold.Quotient.Covering
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Picard
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth automorphy bundles on quotient coverings

On a quotient covering that is a `C^n` local diffeomorphism, a `C^n` automorphy factor gives
a bundle with `C^n` transitions. The finite-rank presentation is an object of
`ContMDiffFiniteRankBundleCore`. Over complex manifolds at regularity `ω` (or `∞`), this
constructs holomorphic vector bundles from holomorphic automorphy factors.

The regularity of a set-theoretic section can be checked upstairs on its corresponding
equivariant function. Morphisms of `C^n` automorphy bundles correspond to `C^n`
equivariant operator families. Their isomorphisms correspond to `C^n` invertible frame changes.

See Huybrechts, *Complex Geometry*, §2.2, for the construction from transition functions, and
Sauloy, *Galois theory of fuchsian q-difference equations* (2003), §§2.3.1–2.3.2, for the quotient
bundle, sections and equivariant morphisms of q-difference equations.
-/

public section

open Bundle CategoryTheory Set Topology VectorBundleCore
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section SmoothCore

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

/-- The finite-rank presentation of a `C^n` automorphy bundle has `C^n` transitions. -/
theorem isContMDiff_automorphyFiniteRankCore {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous).core.IsContMDiff IB n := by
  let hC : ∀ g, Continuous fun y ↦ (J g y).val := fun g ↦ (hJ g).continuous
  let Z := hp.automorphyCore J hC
  let e := Function.surjInv hp.surjective
  have := hp.isContMDiff_automorphyCore J hC hp_diff hJ
  constructor
  intro i j
  have heq : (hp.automorphyFiniteRankCore J hC).core.coordChange i j = Z.coordChange (e i) (e j) :=
    funext fun x ↦ (hp.automorphyFiniteRankCore_coordChange J hC i j x).trans
      (hp.automorphyCore_coordChange J hC (e i) (e j) x).symm
  have hbase (x : X) : (hp.automorphyFiniteRankCore J hC).core.baseSet x = Z.baseSet (e x) :=
    (hp.automorphyFiniteRankCore_baseSet J hC x).trans (hp.automorphyCore_baseSet J hC (e x)).symm
  rw [heq, hbase, hbase]
  exact Z.contMDiffOn_coordChange IB (e i) (e j)

/-- The `C^n` finite-rank vector-bundle core over `X` attached to a `C^n` automorphy factor `J`
along a `C^n` local diffeomorphism quotient covering `p`. -/
@[expose, implicit_reducible]
noncomputable def automorphyContMDiffCore (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ContMDiffFiniteRankBundleCore IB n X :=
  letI := hp.isContMDiff_automorphyFiniteRankCore J hp_diff hJ
  ⟨hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous, inferInstance⟩

@[simp] theorem toCore_automorphyContMDiffCore (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ).toCore =
      hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous := rfl

end SmoothCore

section FiniteRankSectionRegularity

section Diffeomorph

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB) [ChartedSpace HB X] (n : ℕ∞ω)

/-- Total-space `C^n` diffeomorphism identifying
`(hp.automorphyFiniteRankCore J hJ).core.TotalSpace` with `(hp.automorphyCore J hJ).TotalSpace` over
`X`. -/
noncomputable def automorphyFiniteRankCoreDiffeomorph
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val) :
    (hp.automorphyFiniteRankCore J hJ).core.TotalSpace ≃ₘ^n⟮IB.prod
      𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜), IB.prod 𝓘(𝕜, Fin r → 𝕜)⟯
      (hp.automorphyCore J hJ).TotalSpace where
  toEquiv := (hp.automorphyFiniteRankCoreHomeomorph J hJ).toEquiv
  contMDiff_toFun :=
    (hp.automorphyFiniteRankCore J hJ).contMDiff_of_localTriv_snd
      (hp.automorphyFiniteRankCoreHomeomorph J hJ)
      (fun p₀ ↦ congrArg TotalSpace.proj (hp.automorphyFiniteRankCoreHomeomorph_apply J hJ p₀))
      (ContinuousLinearMap.id 𝕜 (Fin r → 𝕜))
      fun b ⟨x, v⟩ ↦ by
        simp only [hp.automorphyFiniteRankCoreHomeomorph_apply J hJ ⟨x, v⟩,
          VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
          VectorBundleCore.localTriv_apply,
          (hp.automorphyFiniteRankCore J hJ).indexAt_eq, automorphyCore_indexAt,
          automorphyCore_coordChange, automorphyFiniteRankCore_coordChange]
        exact (ContinuousLinearMap.id_apply 𝕜 (Fin r → 𝕜) _).symm
  contMDiff_invFun :=
    (hp.automorphyFiniteRankCore J hJ).contMDiff_of_trivializationAt_snd
      (hp.automorphyFiniteRankCoreHomeomorph J hJ).symm
      (fun q ↦ congrArg TotalSpace.proj (hp.automorphyFiniteRankCoreHomeomorph_symm_apply J hJ q))
      (ContinuousLinearMap.id 𝕜 (Fin r → 𝕜))
      fun b ⟨x, v⟩ ↦ by
        simp only [hp.automorphyFiniteRankCoreHomeomorph_symm_apply J hJ ⟨x, v⟩,
          VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
          VectorBundleCore.localTriv_apply,
          (hp.automorphyFiniteRankCore J hJ).indexAt_eq, automorphyCore_indexAt,
          automorphyCore_coordChange, automorphyFiniteRankCore_coordChange,
          ContinuousLinearMap.id_apply]

@[simp] theorem automorphyFiniteRankCoreDiffeomorph_apply
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
    (z : (hp.automorphyFiniteRankCore J hJ).core.TotalSpace) :
    hp.automorphyFiniteRankCoreDiffeomorph IB n J hJ z = ⟨z.proj, z.snd⟩ :=
  hp.automorphyFiniteRankCoreHomeomorph_apply J hJ z

@[simp] theorem automorphyFiniteRankCoreDiffeomorph_symm_apply
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
    (z : (hp.automorphyCore J hJ).TotalSpace) :
    (hp.automorphyFiniteRankCoreDiffeomorph IB n J hJ).symm z = ⟨z.proj, z.snd⟩ :=
  hp.automorphyFiniteRankCoreHomeomorph_symm_apply J hJ z

end Diffeomorph

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X]

/-- If `p` is a `C^n` local diffeomorphism at `y` and `m ≤ n`, a section of the point-indexed
finite-rank automorphy bundle is `C^m` at `p y` exactly when the corresponding equivariant
function is `C^m` at `y`. -/
theorem contMDiffAt_section_automorphyFiniteRankCore_iff {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
    {m n : ℕ∞ω} [(hp.automorphyCore J hJ).IsContMDiff IB m]
    {y : E} (hpd : IsLocalDiffeomorphAt IE IB n p y) (hm : m ≤ n)
    {σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x} :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜)) m
        (fun x ↦ TotalSpace.mk' (Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜) x (σ x))
        (p y) ↔
      ContMDiffAt IE 𝓘(𝕜, Fin r → 𝕜) m (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) y := by
  rw [← hp.contMDiffAt_section_automorphyCore_iff J hJ hpd hm (σ := σ)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((hp.automorphyFiniteRankCoreDiffeomorph IB m J hJ).contMDiff.contMDiffAt.comp
      (p y) h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        (hp.automorphyFiniteRankCoreDiffeomorph_apply IB m J hJ ⟨x, σ x⟩).symm)
  · exact ((hp.automorphyFiniteRankCoreDiffeomorph IB m J hJ).symm.contMDiff.contMDiffAt.comp
      (p y) h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        (hp.automorphyFiniteRankCoreDiffeomorph_symm_apply IB m J hJ ⟨x, σ x⟩).symm)

/-- If `p` is a `C^n` local diffeomorphism and `m ≤ n`, a section of the point-indexed
finite-rank automorphy bundle is `C^m` exactly when the corresponding equivariant function is
`C^m`. -/
theorem contMDiff_section_automorphyFiniteRankCore_iff {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
    {m n : ℕ∞ω} [(hp.automorphyCore J hJ).IsContMDiff IB m]
    (hpd : IsLocalDiffeomorph IE IB n p) (hm : m ≤ n)
    {σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x} :
    ContMDiff IB (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜)) m
        (fun x ↦ TotalSpace.mk' (Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜) x (σ x)) ↔
      ContMDiff IE 𝓘(𝕜, Fin r → 𝕜) m (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) := by
  refine ⟨fun h y ↦
      (hp.contMDiffAt_section_automorphyFiniteRankCore_iff J hJ (hpd y) hm).1 (h (p y)),
    fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hp.surjective x
  exact (hp.contMDiffAt_section_automorphyFiniteRankCore_iff J hJ (hpd y) hm).2 (h y)

end FiniteRankSectionRegularity

section SmoothMorphisms

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {m n : ℕ∞ω}

/-- A morphism of automorphy bundles has a `C^m` map of total spaces (`m ≤ n`) exactly when its
equivariant operator family is `C^m`. -/
theorem contMDiff_totalSpaceMap_automorphyHomEquiv_iff {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    {hJ : ∀ g, Continuous fun y ↦ (J g y).val}
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    {hK : ∀ g, Continuous fun y ↦ (K g y).val}
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hKn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (hm : m ≤ n) (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    ContMDiff (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜))
        (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore K hK).rank → 𝕜)) m a.totalSpaceMap ↔
      ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) m
        (hp.automorphyHomEquiv J hJ K hK a).val := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have : (hp.automorphyFiniteRankCore J hJ).core.IsContMDiff IB m :=
    hp.isContMDiff_automorphyFiniteRankCore J (hp_diff.of_le hm) fun g ↦ (hJn g).of_le hm
  have : (hp.automorphyFiniteRankCore K hK).core.IsContMDiff IB m :=
    hp.isContMDiff_automorphyFiniteRankCore K (hp_diff.of_le hm) fun g ↦ (hKn g).of_le hm
  rw [FiniteRankBundleCore.contMDiff_totalSpaceMap_iff_inChartCoordinates]
  constructor
  · intro ha y
    let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
    have hmem : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet (p y) ∩
        (hp.automorphyFiniteRankCore K hK).core.baseSet (p y) :=
      ⟨(hp.automorphyFiniteRankCore J hJ).mem_baseSet_self _,
        (hp.automorphyFiniteRankCore K hK).mem_baseSet_self _⟩
    have hchart := (ha (p y) (p y)).contMDiffAt
      (((hp.automorphyFiniteRankCore J hJ).core.isOpen_baseSet (p y)).inter
        ((hp.automorphyFiniteRankCore K hK).core.isOpen_baseSet (p y)) |>.mem_nhds hmem)
    have hKinv := (hKn g⁻¹).contMDiffAt.of_le hm |>.comp y
      ((contMDiff_const_smul g).contMDiffAt.of_le hm)
    exact (hKinv.clm_comp ((hchart.comp y ((hp_diff y).contMDiffAt.of_le hm)).clm_comp
      ((hJn g).contMDiffAt.of_le hm))).congr_of_eventuallyEq
      (hp.eventuallyEq_automorphyHomEquiv J hJ K hK a y).symm
  · intro ha i j
    have hKcc := (hp.automorphyFiniteRankCore K hK).core.contMDiffOn_coordChange (n := m) IB i j
    have hinv := (hp.isLocalHomeomorph.contMDiffOn_localInverseAt hp_diff
      (Function.surjInv hp.surjective i)).of_le hm
    have hbase : (hp.automorphyFiniteRankCore J hJ).core.baseSet i =
        (hp.automorphyFiniteRankCore K hK).core.baseSet i := by
      simp only [automorphyFiniteRankCore_baseSet]
    have hsub : (hp.automorphyFiniteRankCore K hK).core.baseSet i ∩
        (hp.automorphyFiniteRankCore K hK).core.baseSet j ⊆
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i)).source := by
      rw [← hp.automorphyFiniteRankCore_baseSet K hK]
      exact Set.inter_subset_left
    rw [hbase]
    exact (hKcc.clm_comp ((ha.comp_contMDiffOn hinv).mono hsub)).congr
      fun x hx ↦ hp.inChartCoordinates_automorphyHomEquiv J hJ K hK a (hbase ▸ hx.1) hx.2

/-- Morphisms in `ContMDiffFiniteRankBundleCore IB n X` between `C^n` automorphy bundles correspond
bijectively to `C^n` equivariant operator families on `E`. -/
noncomputable def automorphyContMDiffHomEquiv {r s : ℕ}
    (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ ⟶
        hp.automorphyContMDiffCore IB n K hp_diff hK) ≃
      {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 //
        ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) n H ∧ ∀ (g : G) (y : E),
          (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)} where
  toFun a :=
    ⟨(hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).val,
      (hp.contMDiff_totalSpaceMap_automorphyHomEquiv_iff J K hp_diff hJ hK le_rfl a.toHom).1
        a.contMDiff_totalSpaceMap,
      (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).property.2⟩
  invFun H :=
    ⟨(hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous)).symm ⟨H.val, H.property.1.continuous, H.property.2⟩,
      (hp.contMDiff_totalSpaceMap_automorphyHomEquiv_iff J K hp_diff hJ hK le_rfl _).2
        (by rw [Equiv.apply_symm_apply]; exact H.property.1)⟩
  left_inv a := ContMDiffFiniteRankBundleCore.hom_ext
    ((hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
      K (fun g ↦ (hK g).continuous)).left_inv a.toHom)
  right_inv H := Subtype.ext <| by
    let e := hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) K (fun g ↦ (hK g).continuous)
    have h := e.apply_symm_apply ⟨H.val, H.property.1.continuous, H.property.2⟩
    have hv := congrArg Subtype.val h
    exact hv

/-- The smooth and continuous morphism correspondences give the same upstairs operator. -/
@[simp] theorem automorphyContMDiffHomEquiv_apply_coe {r s : ℕ}
    (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (a : hp.automorphyContMDiffCore IB n J hp_diff hJ ⟶
      hp.automorphyContMDiffCore IB n K hp_diff hK) :
    (hp.automorphyContMDiffHomEquiv IB n J K hp_diff hJ hK a).val =
      (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).val := by
  unfold automorphyContMDiffHomEquiv
  rfl

/-- Forgetting smoothness commutes with descent of an equivariant operator family. -/
@[simp] theorem automorphyContMDiffHomEquiv_symm_apply_toHom {r s : ℕ}
    (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (H : {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 //
        ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) n H ∧ ∀ (g : G) (y : E),
          (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)}) :
    ((hp.automorphyContMDiffHomEquiv IB n J K hp_diff hJ hK).symm H).toHom =
      (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) K (fun g ↦ (hK g).continuous)).symm
        ⟨H.val, H.property.1.continuous, H.property.2⟩ := by
  unfold automorphyContMDiffHomEquiv
  rfl

private theorem automorphyContMDiffHomEquiv_comp_eq_id {r s : ℕ}
    (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (a : hp.automorphyContMDiffCore IB n J hp_diff hJ ⟶
      hp.automorphyContMDiffCore IB n K hp_diff hK)
    (b : hp.automorphyContMDiffCore IB n K hp_diff hK ⟶
      hp.automorphyContMDiffCore IB n J hp_diff hJ) :
    a ≫ b = 𝟙 _ ↔ ∀ y : E,
      ((hp.automorphyContMDiffHomEquiv IB n K J hp_diff hK hJ b).val y).comp
        ((hp.automorphyContMDiffHomEquiv IB n J K hp_diff hJ hK a).val y) =
        ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  let e := hp.automorphyContMDiffHomEquiv IB n J J hp_diff hJ hJ
  have heq : a ≫ b = 𝟙 _ ↔ ∀ y, (e (a ≫ b)).val y = (e (𝟙 _)).val y :=
    ⟨fun h y ↦ by rw [h], fun h ↦ e.injective (Subtype.ext (funext h))⟩
  simpa only [e, automorphyContMDiffHomEquiv_apply_coe, ContMDiffFiniteRankBundleCore.comp_toHom,
    ContMDiffFiniteRankBundleCore.id_toHom, toCore_automorphyContMDiffCore,
    automorphyHomEquiv_comp, automorphyHomEquiv_id]
    using heq

end SmoothMorphisms

section FrameChange

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

omit [TopologicalSpace E] in
private theorem changeFrame_operator_intertwines {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (u (g • y)).val.comp (J g y).val = (J.changeFrame u g y).val.comp (u y).val := by
  simp [AutomorphyFactor.changeFrame_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul]

omit [TopologicalSpace E] in
private theorem changeFrame_inverse_operator_intertwines {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (u (g • y))⁻¹.val.comp (J.changeFrame u g y).val = (J g y).val.comp (u y)⁻¹.val := by
  simp [AutomorphyFactor.changeFrame_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
    ← mul_assoc]

/-- A `C^n` frame change induces a `C^n` bundle isomorphism. -/
noncomputable def automorphyChangeFrameIso
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    have := hp.contMDiffConstSMul hp_diff
    hp.automorphyContMDiffCore IB n J hp_diff hJ ≅
      hp.automorphyContMDiffCore IB n (J.changeFrame u) hp_diff
        (J.contMDiff_changeFrame hJ u hu) := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have hJu := J.contMDiff_changeFrame hJ u hu
  let e := hp.automorphyContMDiffHomEquiv IB n J (J.changeFrame u) hp_diff hJ hJu
  let e' := hp.automorphyContMDiffHomEquiv IB n (J.changeFrame u) J hp_diff hJu hJ
  let a := e.symm ⟨fun y ↦ (u y).val, hu, changeFrame_operator_intertwines J u⟩
  let b := e'.symm ⟨fun y ↦ (u y)⁻¹.val, hu.units_inv_pi,
    changeFrame_inverse_operator_intertwines J u⟩
  refine ⟨a, b, ?_, ?_⟩
  · apply (automorphyContMDiffHomEquiv_comp_eq_id hp IB n J (J.changeFrame u) hp_diff hJ hJu a b).2
    intro y
    dsimp only [a, b, e, e']
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]
  · apply (automorphyContMDiffHomEquiv_comp_eq_id hp IB n (J.changeFrame u) J hp_diff hJu hJ b a).2
    intro y
    dsimp only [a, b, e, e']
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]

/-- The upstairs operator of the frame-change hom is the given frame. -/
@[simp] theorem automorphyChangeFrameIso_hom {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    letI := hp.contMDiffConstSMul hp_diff
    (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) (J.changeFrame u)
      (fun g ↦ (J.contMDiff_changeFrame hJ u hu g).continuous)
      (hp.automorphyChangeFrameIso J hp_diff hJ u hu).hom.toHom).val = fun y ↦ (u y).val := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  rw [← hp.automorphyContMDiffHomEquiv_apply_coe IB n J (J.changeFrame u) hp_diff hJ
    (J.contMDiff_changeFrame hJ u hu)]
  dsimp only [automorphyChangeFrameIso]
  rw [Equiv.apply_symm_apply]

/-- The upstairs operator of the frame-change inv is the inverse frame. -/
@[simp] theorem automorphyChangeFrameIso_inv {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    letI := hp.contMDiffConstSMul hp_diff
    (hp.automorphyHomEquiv (J.changeFrame u)
      (fun g ↦ (J.contMDiff_changeFrame hJ u hu g).continuous) J (fun g ↦ (hJ g).continuous)
      (hp.automorphyChangeFrameIso J hp_diff hJ u hu).inv.toHom).val = fun y ↦ (u y)⁻¹.val := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  rw [← hp.automorphyContMDiffHomEquiv_apply_coe IB n (J.changeFrame u) J hp_diff
    (J.contMDiff_changeFrame hJ u hu) hJ]
  dsimp only [automorphyChangeFrameIso]
  rw [Equiv.apply_symm_apply]

/-- Two rank-`r` `C^n` automorphy bundles are isomorphic precisely
when their factors differ by a `C^n` frame change. -/
theorem nonempty_automorphyContMDiffCore_iso_iff
    {r : ℕ} (J K : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (K g y).val) :
    Nonempty (hp.automorphyContMDiffCore IB n J hp_diff hJ ≅
        hp.automorphyContMDiffCore IB n K hp_diff hK) ↔
      ∃ (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ),
        (ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) ∧
          K = J.changeFrame u := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  constructor
  · rintro ⟨e⟩
    let hH := hp.automorphyContMDiffHomEquiv IB n J K hp_diff hJ hK e.hom
    let hHinv := hp.automorphyContMDiffHomEquiv IB n K J hp_diff hK hJ e.inv
    have hLR := (automorphyContMDiffHomEquiv_comp_eq_id hp IB n K J hp_diff hK hJ
      e.inv e.hom).1 e.inv_hom_id
    have hRL := (automorphyContMDiffHomEquiv_comp_eq_id hp IB n J K hp_diff hJ hK
      e.hom e.inv).1 e.hom_inv_id
    let u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ := fun y ↦ ⟨hH.val y, hHinv.val y, hLR y, hRL y⟩
    have hu_inv (y : E) : (u y)⁻¹.val = hHinv.val y := by
      simp only [u, Units.inv_mk, Units.val_mk]
    refine ⟨u, hH.property.1, AutomorphyFactor.ext fun g y ↦ Units.ext ?_⟩
    have h2 := congrArg (· ∘L (u y)⁻¹.val) (hH.property.2 g y)
    simp only [ContinuousLinearMap.comp_assoc] at h2
    rw [hu_inv, hLR y, ContinuousLinearMap.comp_id] at h2
    rw [AutomorphyFactor.changeFrame_apply, Units.val_mul, Units.val_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact h2.symm
  · rintro ⟨u, hu, rfl⟩; exact ⟨hp.automorphyChangeFrameIso J hp_diff hJ u hu⟩

end FrameChange

end IsQuotientCoveringMap
