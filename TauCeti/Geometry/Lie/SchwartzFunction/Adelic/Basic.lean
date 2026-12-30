/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Geometry.Lie.SchwartzFunction.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Schwartz functions on the product of a Lie group and a locally profinite group

Let `G` be a real Lie group with a height `H`, and let `Gf` be a topological group, for instance the
archimedean points and the finite adelic points of a reductive group over a number field. An
**adelic Schwartz function** is a function `Φ : G × Gf → ℂ` such that

* every slice `Φ (·, h)` is a Schwartz function on `G` relative to `H`;
* the slices vanish for `h` outside a compact subset `C` of `Gf`;
* `Φ (g, u * h) = Φ (g, h) = Φ (g, h * u)` for `u` in an open subgroup `J` of `Gf`.

We regard `Φ` as the function `h ↦ Φ (·, h)` from `Gf` to `TauCeti.LieSchwartzFunction I H`. For
fixed `C` and `J` these functions form the *stage* `TauCeti.adelicSchwartzStage I H C J`, a closed
subspace of the product of copies of `LieSchwartzFunction I H` indexed by `Gf`, with the subspace
topology. For `C` compact and `J` open, a function in the stage has only finitely many different
slices, and the topology is that of the seminorms `Φ ↦ sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖`
(`TauCeti.adelicSchwartzStage.withSeminorms`, in
`TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Seminorm`).

The space `TauCeti.AdelicSchwartzFunction I H Gf` is the union of the stages of all compact `C` and
all open `J`, with the locally convex final topology of their inclusions. This topology is at least
as fine as that of the product (`TauCeti.AdelicSchwartzFunction.continuous_slices`), but in general
it is not the subspace topology.

## Main definitions

* `TauCeti.adelicSchwartzStage I H C J`: the stage of the support `C` and the two-sided level `J`.
* `TauCeti.AdelicSchwartzFunction I H Gf`: the adelic Schwartz functions.
* `TauCeti.AdelicSchwartzFunction.ofStage C J`: the inclusion of a stage.
* `TauCeti.AdelicSchwartzFunction.slice h`: the slice `Φ ↦ Φ (·, h)`, a continuous linear map.
* `TauCeti.AdelicSchwartzFunction.mkCLM`: a continuous semilinear map of the product spaces that
  sends every stage into a stage, as a continuous semilinear map of adelic Schwartz functions.

## Main results

* `TauCeti.mem_adelicSchwartzSubmodule_iff_isLocallyConstant_and_hasCompactSupport`: the adelic
  Schwartz functions are the locally constant functions with compact support from `Gf` to
  `LieSchwartzFunction I H`.
* `TauCeti.AdelicSchwartzFunction.continuous_iff_continuous_comp`: a linear map to a locally convex
  space is continuous exactly when its restriction to every stage is.
* `TauCeti.AdelicSchwartzFunction.topology_eq_of_cofinal`: every cofinal family of supports and
  levels gives the same topology.
* `TauCeti.AdelicSchwartzFunction.instT2Space`: the space is Hausdorff.
* `TauCeti.AdelicSchwartzFunction.eq_zero_of_coe_eq_const`: if the height is unbounded, the only
  constant adelic Schwartz function is zero.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H H' : GroupHeight G} {Gf : Type*} [Group Gf]

/-! ### The stages -/

variable (I H) in
/-- The **stage** of the adelic Schwartz functions of support `C` and level `J`: the functions from
`Gf` to the Schwartz functions on `G` that vanish outside `C` and are invariant under left and right
translation by `J`. As a subspace of `Gf → LieSchwartzFunction I H` it carries the topology of
pointwise convergence in the space of Schwartz functions. -/
def adelicSchwartzStage (C : Set Gf) (J : Subgroup Gf) :
    Submodule ℂ (Gf → LieSchwartzFunction I H) where
  carrier := {φ | (∀ h ∉ C, φ h = 0) ∧ ∀ u ∈ J, ∀ h, φ (u * h) = φ h ∧ φ (h * u) = φ h}
  add_mem' hφ hψ := ⟨fun h hh ↦ by simp [hφ.1 h hh, hψ.1 h hh], fun u hu h ↦ by
    simp [(hφ.2 u hu h).1, (hφ.2 u hu h).2, (hψ.2 u hu h).1, (hψ.2 u hu h).2]⟩
  zero_mem' := by simp
  smul_mem' c φ hφ := ⟨fun h hh ↦ by simp [hφ.1 h hh], fun u hu h ↦ by
    simp [(hφ.2 u hu h).1, (hφ.2 u hu h).2]⟩

theorem mem_adelicSchwartzStage {C : Set Gf} {J : Subgroup Gf}
    {φ : Gf → LieSchwartzFunction I H} :
    φ ∈ adelicSchwartzStage I H C J ↔
      (∀ h ∉ C, φ h = 0) ∧ ∀ u ∈ J, ∀ h, φ (u * h) = φ h ∧ φ (h * u) = φ h :=
  Iff.rfl

/-- A larger support and a smaller level give a larger stage. Since all stages carry the topology
of the product, this inclusion is a topological embedding. -/
theorem adelicSchwartzStage_mono {C C' : Set Gf} {J J' : Subgroup Gf} (hC : C ⊆ C')
    (hJ : J' ≤ J) : adelicSchwartzStage I H C J ≤ adelicSchwartzStage I H C' J' :=
  fun _ hφ ↦ ⟨fun h hh ↦ hφ.1 h (notMem_subset hC hh), fun u hu ↦ hφ.2 u (hJ hu)⟩

/-- **Every stage is a closed subspace of the product.** -/
theorem isClosed_adelicSchwartzStage (C : Set Gf) (J : Subgroup Gf) :
    IsClosed (adelicSchwartzStage I H C J : Set (Gf → LieSchwartzFunction I H)) := by
  have h : (adelicSchwartzStage I H C J : Set (Gf → LieSchwartzFunction I H)) =
      (⋂ h ∈ Cᶜ, {φ | φ h = 0}) ∩
        ⋂ u ∈ J, ⋂ h, {φ | φ (u * h) = φ h} ∩ {φ | φ (h * u) = φ h} := by
    ext φ
    simp [mem_adelicSchwartzStage]
  rw [h]
  exact (isClosed_biInter fun h _ ↦ isClosed_eq (continuous_apply h) continuous_const).inter <|
    isClosed_biInter fun u _ ↦ isClosed_iInter fun h ↦
      (isClosed_eq (continuous_apply (u * h)) (continuous_apply h)).inter
        (isClosed_eq (continuous_apply (h * u)) (continuous_apply h))

/-- If the Schwartz functions on `G` form a complete space, so does every stage. -/
instance adelicSchwartzStage.instCompleteSpace [CompleteSpace (LieSchwartzFunction I H)]
    (C : Set Gf) (J : Subgroup Gf) : CompleteSpace (adelicSchwartzStage I H C J) :=
  (isClosed_adelicSchwartzStage C J).isComplete.completeSpace_coe

instance adelicSchwartzStage.instLocallyConvexSpace (C : Set Gf) (J : Subgroup Gf) :
    LocallyConvexSpace ℝ (adelicSchwartzStage I H C J) :=
  .induced ((adelicSchwartzStage I H C J).subtype.restrictScalars ℝ)

/-! ### The space of adelic Schwartz functions -/

variable [TopologicalSpace Gf]

variable (I H Gf) in
/-- The adelic Schwartz functions as a subspace of the functions from `Gf` to the Schwartz functions
on `G`: the union of the stages over the compact supports and the open levels. -/
def adelicSchwartzSubmodule : Submodule ℂ (Gf → LieSchwartzFunction I H) where
  carrier := {φ | ∃ (C : Compacts Gf) (J : OpenSubgroup Gf),
    φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf)}
  add_mem' := by
    rintro φ ψ ⟨C, J, hφ⟩ ⟨C', J', hψ⟩
    exact ⟨C ⊔ C', J ⊓ J', add_mem
      (adelicSchwartzStage_mono (by simp) (by simp) hφ)
      (adelicSchwartzStage_mono (by simp) (by simp) hψ)⟩
  zero_mem' := ⟨⊥, ⊤, zero_mem _⟩
  smul_mem' c φ := fun ⟨C, J, hφ⟩ ↦ ⟨C, J, Submodule.smul_mem _ c hφ⟩

theorem mem_adelicSchwartzSubmodule {φ : Gf → LieSchwartzFunction I H} :
    φ ∈ adelicSchwartzSubmodule I H Gf ↔ ∃ (C : Compacts Gf) (J : OpenSubgroup Gf),
      φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) :=
  Iff.rfl

theorem adelicSchwartzStage_le_adelicSchwartzSubmodule (C : Compacts Gf) (J : OpenSubgroup Gf) :
    adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) ≤ adelicSchwartzSubmodule I H Gf :=
  fun _ hφ ↦ ⟨C, J, hφ⟩

/-- **Adelic Schwartz functions are the locally constant functions with compact support** from `Gf`
to the Schwartz functions on `G`: such a function has an open two-sided level. -/
theorem mem_adelicSchwartzSubmodule_iff_isLocallyConstant_and_hasCompactSupport
    [IsTopologicalGroup Gf] {φ : Gf → LieSchwartzFunction I H} :
    φ ∈ adelicSchwartzSubmodule I H Gf ↔ IsLocallyConstant φ ∧ HasCompactSupport φ := by
  constructor
  · rintro ⟨C, J, hφ⟩
    have hlc : IsLocallyConstant φ := isLocallyConstant_of_le_rightTranslationStabilizer J.isOpen
      fun u hu ↦ mem_rightTranslationStabilizer.2 fun h ↦ (hφ.2 u hu h).2
    exact ⟨hlc, hlc.hasCompactSupport_of_support_subset C.isCompact fun h hh ↦
      by_contra fun hC ↦ hh (hφ.1 h hC)⟩
  · rintro ⟨hlc, hc⟩
    obtain ⟨J, hJ⟩ := LocallyConstant.exists_openSubgroup_forall_mul_eq (f := ⟨φ, hlc⟩) hc
    exact ⟨⟨tsupport φ, hc⟩, J, fun h hh ↦ image_eq_zero_of_notMem_tsupport hh, hJ⟩

variable (I H Gf) in
/-- The space of **adelic Schwartz functions** on `G × Gf`, for a real Lie group `G` with a height
`H` and a topological group `Gf`. It is a type synonym for `adelicSchwartzSubmodule I H Gf`,
carrying the locally convex final topology of the inclusions of the stages. -/
def AdelicSchwartzFunction : Type _ :=
  adelicSchwartzSubmodule I H Gf

namespace AdelicSchwartzFunction

instance instAddCommGroup : AddCommGroup (AdelicSchwartzFunction I H Gf) :=
  inferInstanceAs (AddCommGroup (adelicSchwartzSubmodule I H Gf))

instance instModuleComplex : Module ℂ (AdelicSchwartzFunction I H Gf) :=
  inferInstanceAs (Module ℂ (adelicSchwartzSubmodule I H Gf))

variable (I H Gf) in
/-- The function `h ↦ Φ (·, h)` of an adelic Schwartz function `Φ`, a linear map. -/
def slices : AdelicSchwartzFunction I H Gf →ₗ[ℂ] Gf → LieSchwartzFunction I H :=
  (adelicSchwartzSubmodule I H Gf).subtype

theorem slices_injective : Injective (slices I H Gf) :=
  (adelicSchwartzSubmodule I H Gf).injective_subtype

theorem slices_mem (Φ : AdelicSchwartzFunction I H Gf) :
    slices I H Gf Φ ∈ adelicSchwartzSubmodule I H Gf :=
  -- `AdelicSchwartzFunction I H Gf` is by definition `adelicSchwartzSubmodule I H Gf`.
  (show adelicSchwartzSubmodule I H Gf from Φ).property

/-- The adelic Schwartz function with prescribed slices. -/
def ofSlices (φ : Gf → LieSchwartzFunction I H) (hφ : φ ∈ adelicSchwartzSubmodule I H Gf) :
    AdelicSchwartzFunction I H Gf :=
  (⟨φ, hφ⟩ : adelicSchwartzSubmodule I H Gf)

@[simp]
theorem slices_ofSlices (φ : Gf → LieSchwartzFunction I H)
    (hφ : φ ∈ adelicSchwartzSubmodule I H Gf) : slices I H Gf (ofSlices φ hφ) = φ :=
  (rfl)

@[simp]
theorem ofSlices_slices (Φ : AdelicSchwartzFunction I H Gf) :
    ofSlices (slices I H Gf Φ) (slices_mem Φ) = Φ :=
  (rfl)

instance instFunLike : FunLike (AdelicSchwartzFunction I H Gf) (G × Gf) ℂ where
  coe Φ p := slices I H Gf Φ p.2 p.1
  coe_injective _ _ h := slices_injective <| funext fun y ↦ LieSchwartzFunction.ext fun x ↦
    congrFun h (x, y)

@[simp]
theorem slices_apply_apply (Φ : AdelicSchwartzFunction I H Gf) (h : Gf) (g : G) :
    slices I H Gf Φ h g = Φ (g, h) :=
  (rfl)

@[simp]
theorem ofSlices_apply (φ : Gf → LieSchwartzFunction I H)
    (hφ : φ ∈ adelicSchwartzSubmodule I H Gf) (p : G × Gf) : ofSlices φ hφ p = φ p.2 p.1 :=
  (rfl)

@[ext]
theorem ext {Φ Ψ : AdelicSchwartzFunction I H Gf} (h : ∀ p, Φ p = Ψ p) : Φ = Ψ :=
  DFunLike.ext _ _ h

instance instIsZeroApply : IsZeroApply (AdelicSchwartzFunction I H Gf) where
  zero_apply _ := by rw [← slices_apply_apply, map_zero, Pi.zero_apply, zero_apply]

instance instIsAddApply : IsAddApply (AdelicSchwartzFunction I H Gf) where
  add_apply _ _ _ := by
    rw [← slices_apply_apply, map_add, Pi.add_apply, add_apply, slices_apply_apply,
      slices_apply_apply]

instance instIsNegApply : IsNegApply (AdelicSchwartzFunction I H Gf) where
  neg_apply _ _ := by
    rw [← slices_apply_apply, map_neg, Pi.neg_apply, neg_apply, slices_apply_apply]

instance instIsSubApply : IsSubApply (AdelicSchwartzFunction I H Gf) where
  sub_apply _ _ _ := by
    rw [← slices_apply_apply, map_sub, Pi.sub_apply, sub_apply, slices_apply_apply,
      slices_apply_apply]

instance instIsSMulApplyComplex : IsSMulApply ℂ (AdelicSchwartzFunction I H Gf) where
  smul_apply c Φ p := by
    rw [← slices_apply_apply, map_smul, Pi.smul_apply, smul_apply, slices_apply_apply]

/-- An adelic Schwartz function vanishes outside a compact set of finite variables. -/
theorem exists_compacts_forall_eq_zero (Φ : AdelicSchwartzFunction I H Gf) :
    ∃ C : Compacts Gf, ∀ g, ∀ h ∉ C, Φ (g, h) = 0 := by
  obtain ⟨C, _, hΦ⟩ := slices_mem Φ
  exact ⟨C, fun g h hh ↦ by rw [← slices_apply_apply, hΦ.1 h hh, zero_apply]⟩

/-- **Common level.** An adelic Schwartz function is invariant under left and right translation of
the finite variable by an open subgroup. -/
theorem exists_openSubgroup_forall_eq (Φ : AdelicSchwartzFunction I H Gf) :
    ∃ J : OpenSubgroup Gf, ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h) ∧ Φ (g, h * u) = Φ (g, h) := by
  obtain ⟨_, J, hΦ⟩ := slices_mem Φ
  exact ⟨J, fun u hu g h ↦ by simp only [← slices_apply_apply, hΦ.2 u hu h, and_self]⟩

/-! ### The inclusions of the stages -/

/-- The inclusion of the stage of a compact support `C` and an open level `J`. -/
def ofStage (C : Compacts Gf) (J : OpenSubgroup Gf) :
    adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) →ₗ[ℂ] AdelicSchwartzFunction I H Gf :=
  Submodule.inclusion (adelicSchwartzStage_le_adelicSchwartzSubmodule C J)

@[simp]
theorem slices_ofStage (C : Compacts Gf) (J : OpenSubgroup Gf)
    (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf)) :
    slices I H Gf (ofStage C J φ) = φ :=
  (rfl)

@[simp]
theorem ofStage_apply (C : Compacts Gf) (J : OpenSubgroup Gf)
    (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf)) (p : G × Gf) :
    ofStage C J φ p = (φ : Gf → LieSchwartzFunction I H) p.2 p.1 :=
  (rfl)

theorem ofStage_injective (C : Compacts Gf) (J : OpenSubgroup Gf) :
    Injective (ofStage (I := I) (H := H) C J) :=
  Submodule.inclusion_injective _

/-- Every adelic Schwartz function comes from a stage. -/
theorem exists_ofStage_eq (Φ : AdelicSchwartzFunction I H Gf) :
    ∃ (C : Compacts Gf) (J : OpenSubgroup Gf)
      (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf)), ofStage C J φ = Φ := by
  obtain ⟨C, J, hΦ⟩ := slices_mem Φ
  exact ⟨C, J, ⟨_, hΦ⟩, slices_injective (slices_ofStage C J _)⟩

/-! ### The topology -/

variable (I H Gf) in
/-- The inclusions of the stages as real linear maps, the generating family of the topology. -/
def stageFamily (i : Compacts Gf × OpenSubgroup Gf) :
    adelicSchwartzStage I H (i.1 : Set Gf) (i.2 : Subgroup Gf) →ₗ[ℝ]
      AdelicSchwartzFunction I H Gf :=
  (ofStage i.1 i.2).restrictScalars ℝ

@[simp]
theorem coe_stageFamily (i : Compacts Gf × OpenSubgroup Gf) :
    ⇑(stageFamily I H Gf i) = ofStage i.1 i.2 :=
  (rfl)

/-- The topology of the space of adelic Schwartz functions: the locally convex final topology of the
inclusions of the stages. -/
instance instTopologicalSpace : TopologicalSpace (AdelicSchwartzFunction I H Gf) :=
  finalLocallyConvexTopology (stageFamily I H Gf)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AdelicSchwartzFunction I H Gf) :=
  inferInstanceAs (@IsTopologicalAddGroup _ (finalLocallyConvexTopology (stageFamily I H Gf)) _)

instance instContinuousSMulReal : ContinuousSMul ℝ (AdelicSchwartzFunction I H Gf) :=
  inferInstanceAs (@ContinuousSMul ℝ _ _ _ (finalLocallyConvexTopology (stageFamily I H Gf)))

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (AdelicSchwartzFunction I H Gf) :=
  inferInstanceAs
    (@LocallyConvexSpace ℝ _ _ _ _ _ (finalLocallyConvexTopology (stageFamily I H Gf)))

/-- Adelic Schwartz functions form a complex topological vector space. -/
instance instContinuousSMul : ContinuousSMul ℂ (AdelicSchwartzFunction I H Gf) :=
  FinalLocallyConvexTopology.continuousSMul (stageFamily I H Gf) fun i c φ ↦
    (ofStage i.1 i.2).map_smul c φ

/-- The inclusion of a stage is continuous. -/
@[fun_prop]
theorem continuous_ofStage (C : Compacts Gf) (J : OpenSubgroup Gf) :
    Continuous (ofStage (I := I) (H := H) C J) :=
  FinalLocallyConvexTopology.continuous (stageFamily I H Gf) (C, J)

/-- **The continuity criterion.** A linear map from the adelic Schwartz functions to a locally
convex space is continuous exactly when its restriction to every stage is continuous. -/
theorem continuous_iff_continuous_comp {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (T : AdelicSchwartzFunction I H Gf →ₗ[ℂ] F) :
    Continuous T ↔ ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), Continuous (T ∘ₗ ofStage C J) :=
  (FinalLocallyConvexTopology.continuous_iff_continuous_comp (stageFamily I H Gf) T).trans
    Prod.forall

/-- **Independence of the choice of supports and levels.** If every compact set is contained in some
`C i` and every open subgroup contains the corresponding `J i`, for a common index `i`, then the
stages of the `C i` and `J i` define the same topology. -/
theorem topology_eq_of_cofinal {ι : Type*} (C : ι → Compacts Gf) (J : ι → OpenSubgroup Gf)
    (h : ∀ C₀ J₀, ∃ i, C₀ ≤ C i ∧ J i ≤ J₀) :
    finalLocallyConvexTopology (fun i ↦ stageFamily I H Gf (C i, J i)) =
      (instTopologicalSpace : TopologicalSpace (AdelicSchwartzFunction I H Gf)) := by
  let t := finalLocallyConvexTopology (fun i ↦ stageFamily I H Gf (C i, J i))
  refine le_antisymm ((FinalLocallyConvexTopology.le_iff _ _).2 fun i ↦ continuous_ofStage _ _)
    ((FinalLocallyConvexTopology.le_iff (stageFamily I H Gf) t).2 fun k ↦ ?_)
  obtain ⟨i, hC, hJ⟩ := h k.1 k.2
  have hk : ⇑(stageFamily I H Gf k) =
      stageFamily I H Gf (C i, J i) ∘ Submodule.inclusion (adelicSchwartzStage_mono hC hJ) :=
    funext fun φ ↦ slices_injective <| by
      rw [comp_apply, coe_stageFamily, coe_stageFamily, slices_ofStage, slices_ofStage,
        Submodule.coe_inclusion]
  rw [hk]
  exact (FinalLocallyConvexTopology.continuous
    (fun i ↦ stageFamily I H Gf (C i, J i)) i).comp
      (continuous_inclusion (adelicSchwartzStage_mono hC hJ))

/-- On a weakly locally compact nonarchimedean group `Gf`, the stages of the compact open levels
define the topology. -/
theorem topology_eq_of_isCompact_level [NonarchimedeanGroup Gf] [WeaklyLocallyCompactSpace Gf] :
    finalLocallyConvexTopology
        (fun i : Compacts Gf × {J : OpenSubgroup Gf // IsCompact (J : Set Gf)} ↦
          stageFamily I H Gf (i.1, i.2.val)) =
      (instTopologicalSpace : TopologicalSpace (AdelicSchwartzFunction I H Gf)) :=
  topology_eq_of_cofinal (fun i : Compacts Gf × {J : OpenSubgroup Gf // IsCompact (J : Set Gf)} ↦
    i.1) (fun i ↦ i.2.val) fun C J ↦
      let ⟨J', hJ', hle⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup J
      ⟨(C, ⟨J', hJ'⟩), le_rfl, hle⟩

variable (I H) in
/-- The slice `Φ (·, h)` of an adelic Schwartz function at `h : Gf`, a continuous linear map to the
Schwartz functions on `G`. -/
def slice (h : Gf) : AdelicSchwartzFunction I H Gf →L[ℂ] LieSchwartzFunction I H where
  toLinearMap := LinearMap.proj h ∘ₗ slices I H Gf
  cont := by
    refine (continuous_iff_continuous_comp _).2 fun C J ↦ ?_
    have hCJ : ⇑((LinearMap.proj h ∘ₗ slices I H Gf) ∘ₗ ofStage C J) =
        fun φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) ↦ φ.val h :=
      funext fun φ ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, slices_ofStage]
    rw [hCJ]
    exact (continuous_apply h).comp continuous_subtypeVal

theorem slice_eq_slices (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h Φ = slices I H Gf Φ h :=
  (rfl)

theorem slice_apply (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) (g : G) :
    slice I H h Φ g = Φ (g, h) :=
  (rfl)

@[simp]
theorem coe_slice (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    ⇑(slice I H h Φ) = fun g ↦ Φ (g, h) :=
  (rfl)

theorem ext_slice {Φ Ψ : AdelicSchwartzFunction I H Gf} (h : ∀ y, slice I H y Φ = slice I H y Ψ) :
    Φ = Ψ :=
  slices_injective (funext h)

/-- An adelic Schwartz function is smooth in the archimedean variable. -/
theorem contMDiff_slice (Φ : AdelicSchwartzFunction I H Gf) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ Φ (g, h) :=
  (slice I H h Φ).contMDiff

theorem continuous_slices : Continuous (slices I H Gf) :=
  continuous_pi fun h ↦ (slice I H h).continuous

/-- **The space of adelic Schwartz functions is Hausdorff**, since the slices separate points. -/
instance instT2Space : T2Space (AdelicSchwartzFunction I H Gf) :=
  .of_injective_continuous slices_injective continuous_slices

/-! ### Constants -/

/-- **Constants are not adelic Schwartz functions** relative to an unbounded height, except zero. -/
theorem eq_zero_of_coe_eq_const (hH : ¬ BddAbove (range H)) {Φ : AdelicSchwartzFunction I H Gf}
    {c : ℂ} (hΦ : ∀ p, Φ p = c) : c = 0 := by
  refine (LieSchwartzFunction.const_mem_schwartzSubmodule_iff (I := I) hH c).1 ?_
  have h : LieSchwartzFunction.toContMDiffMap I H (slice I H 1 Φ) = ContMDiffMap.const c :=
    ContMDiffMap.ext fun g ↦ by simp [hΦ]
  exact h ▸ LieSchwartzFunction.toContMDiffMap_mem (slice I H 1 Φ)

/-! ### Construction of continuous maps -/

section MkCLM

variable {σ : ℂ →+* ℂ}

/-- The semilinear map underlying `mkCLM`. -/
private def mkLinearMap (S : (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H')
    (hS : ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), ∃ (C' : Compacts Gf) (J' : OpenSubgroup Gf),
      ∀ φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf),
        S φ ∈ adelicSchwartzStage I H' (C' : Set Gf) (J' : Subgroup Gf)) :
    AdelicSchwartzFunction I H Gf →ₛₗ[σ] AdelicSchwartzFunction I H' Gf where
  toFun Φ := ofSlices (S (slices I H Gf Φ)) <| by
    obtain ⟨C, J, hΦ⟩ := slices_mem Φ
    obtain ⟨C', J', h⟩ := hS C J
    exact ⟨C', J', h _ hΦ⟩
  map_add' Φ Ψ := slices_injective <| by simp
  map_smul' c Φ := slices_injective <| by simp

private theorem slices_mkLinearMap
    (S : (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H') (hS)
    (Φ : AdelicSchwartzFunction I H Gf) :
    slices I H' Gf (mkLinearMap S hS Φ) = S (slices I H Gf Φ) :=
  slices_ofSlices _ _

/-- **Construction of continuous maps.** A continuous semilinear map between the products of copies
of the spaces of Schwartz functions which maps every stage into some stage restricts to a continuous
semilinear map between the spaces of adelic Schwartz functions. -/
def mkCLM (S : (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H')
    (hS : ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), ∃ (C' : Compacts Gf) (J' : OpenSubgroup Gf),
      ∀ φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf),
        S φ ∈ adelicSchwartzStage I H' (C' : Set Gf) (J' : Subgroup Gf)) :
    AdelicSchwartzFunction I H Gf →SL[σ] AdelicSchwartzFunction I H' Gf where
  toLinearMap := mkLinearMap S hS
  cont := by
    -- A continuous additive map is real linear, so the continuity criterion applies.
    let T : AdelicSchwartzFunction I H Gf →ₗ[ℝ] AdelicSchwartzFunction I H' Gf :=
      { toFun := mkLinearMap S hS
        map_add' := map_add _
        map_smul' c Φ := slices_injective <| by
          rw [slices_mkLinearMap, map_real_smul _ continuous_slices, map_real_smul S S.continuous,
            RingHom.id_apply, map_real_smul _ continuous_slices, slices_mkLinearMap] }
    refine (FinalLocallyConvexTopology.continuous_iff_continuous_comp (stageFamily I H Gf) T).2
      fun i ↦ ?_
    obtain ⟨C', J', h⟩ := hS i.1 i.2
    have hT : T ∘ stageFamily I H Gf i = ofStage C' J' ∘
        fun φ : adelicSchwartzStage I H (i.1 : Set Gf) (i.2 : Subgroup Gf) ↦
          ⟨S φ.val, h _ φ.property⟩ :=
      funext fun φ ↦ slices_injective <| by simp [T, slices_mkLinearMap]
    rw [hT]
    exact (continuous_ofStage C' J').comp
      ((S.continuous.comp continuous_subtypeVal).subtype_mk fun φ ↦ h _ φ.property)

@[simp]
theorem slices_mkCLM (S : (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H')
    (hS : ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), ∃ (C' : Compacts Gf) (J' : OpenSubgroup Gf),
      ∀ φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf),
        S φ ∈ adelicSchwartzStage I H' (C' : Set Gf) (J' : Subgroup Gf))
    (Φ : AdelicSchwartzFunction I H Gf) :
    slices I H' Gf (mkCLM S hS Φ) = S (slices I H Gf Φ) :=
  slices_mkLinearMap S hS Φ

@[simp]
theorem mkCLM_apply (S : (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H')
    (hS : ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), ∃ (C' : Compacts Gf) (J' : OpenSubgroup Gf),
      ∀ φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf),
        S φ ∈ adelicSchwartzStage I H' (C' : Set Gf) (J' : Subgroup Gf))
    (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    mkCLM S hS Φ p = S (slices I H Gf Φ) p.2 p.1 := by
  rw [← slices_apply_apply, slices_mkCLM]

end MkCLM

end AdelicSchwartzFunction

end TauCeti
