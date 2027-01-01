/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Topology
public import TauCeti.Topology.Algebra.Group.LocallyConstant.BiInvariantSupport
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.TestFunction.Continuity
import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff

/-!
# Adelic test functions of bounded support and level

Let `G` be a real Lie group and `Gf` a Hausdorff topological group. For compact sets `C ⊆ G` and
`Ω ⊆ Gf` and an open subgroup `J ≤ Gf`, the adelic test functions that are supported in `C × Ω` and
invariant under left and right translation by `J` are the functions
`φ : Gf → LieTestFunction_C(G)` that vanish outside `Ω` and are two-sided `J`-invariant
(`TauCeti.AdelicTestFunction.mem_range_ofStage_iff`). With the topology of pointwise convergence
these functions form the *stage* `TauCeti.AdelicTestFunction.stage I C Ω J`, a closed subspace of
the product of copies of `LieTestFunction_C(G)` indexed by `Gf`
(`TauCeti.isClosed_biInvariantSupportedIn`). Since `φ` is determined by finitely many of its values,
the topology of a stage is induced by evaluation at finitely many points
(`TauCeti.biInvariantSupportedIn.exists_finset_isInducing`). If `G` is finite-dimensional, then a
stage is metrizable (`TauCeti.biInvariantSupportedIn.metrizableSpace`), and if moreover `I` is
boundaryless, it is complete (`TauCeti.biInvariantSupportedIn.instCompleteSpace`), as
`LieTestFunction_C(G)` is.

The space of adelic test functions is the union of the stages, and its topology is the locally
convex inductive limit of theirs. The limit may be taken over any cofinal family of supports and
levels (`TauCeti.AdelicTestFunction.topology_eq_of_cofinal`), so the topology does not depend on
such a choice. In particular the compact open levels suffice.

## Main definitions

* `TauCeti.AdelicTestFunction.stage I C Ω J`: the stage of support `C × Ω` and level `J`.
* `TauCeti.AdelicTestFunction.ofStage C Ω J`: its inclusion into the adelic test functions.

## Main results

* `TauCeti.AdelicTestFunction.mem_range_ofStage_iff`: the adelic test functions in a stage.
* `TauCeti.AdelicTestFunction.exists_ofStage_eq`: every adelic test function lies in a stage.
* `TauCeti.AdelicTestFunction.exists_finset_forall_ofStage_eq_sum`: the elements of a stage as sums
  of pure tensors, with the finite factors independent of the element.
* `TauCeti.AdelicTestFunction.continuous_ofStage`: the inclusion of a stage is continuous.
* `TauCeti.AdelicTestFunction.topology_eq_of_cofinal`: the topology of the adelic test functions is
  the inductive limit topology of every cofinal family of stages.
* `TauCeti.AdelicTestFunction.continuous_iff_continuous_comp_ofStage`: a linear map to a locally
  convex space is continuous exactly when its restriction to every stage is.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant Set TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {Gf : Type*} [Group Gf]

variable (I) in
/-- The **stage** of the adelic test functions of support `C × Ω` and level `J`: the functions `Gf →
LieTestFunction_C(G)` that vanish outside `Ω` and are invariant under left and right translation by
`J`, with the topology of pointwise convergence. -/
abbrev stage (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) :
    Submodule ℂ (Gf → LieTestFunction.FixedSupport I G C) :=
  biInvariantSupportedIn ℂ (LieTestFunction.FixedSupport I G C) Ω J

variable [TopologicalSpace Gf] [T2Space Gf]

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul Gf]

/-- The inclusion of a stage into the adelic test functions: the function `φ` is mapped to the
adelic test function with slices `F (·, h) = φ h`. -/
def ofStage (C : Compacts G) (Ω : Compacts Gf) (J : OpenSubgroup Gf) :
    stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf) →ₗ[ℂ] AdelicTestFunction I G Gf :=
  (compactlySupported.scalarRight ℂ ℂ (LieTestFunction I G) Gf).symm.toLinearMap ∘ₗ
    compactlySupported.map (LieTestFunction.FixedSupport.inclusion I G (C : Set G)) ∘ₗ
      biInvariantSupportedIn.toCompactlySupported Ω.isCompact J.isOpen

variable {C : Compacts G} {Ω : Compacts Gf} {J : OpenSubgroup Gf}

/-- The slice at `h` of the adelic test function of `φ` is `φ h`. -/
@[simp]
theorem archimedeanSlice_ofStage (φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf)) (h : Gf) :
    archimedeanSlice I G h (ofStage C Ω J φ) =
      LieTestFunction.FixedSupport.inclusion I G (C : Set G) (φ.val h) := by
  rw [← scalarRightHom_apply, ← compactlySupported.scalarRight_apply, ofStage]
  simp

@[simp]
theorem toFunction_ofStage (φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf)) (p : G × Gf) :
    toFunction I G Gf (ofStage C Ω J φ) p =
      LieTestFunction.FixedSupport.inclusion I G (C : Set G) (φ.val p.2) p.1 := by
  rw [← archimedeanSlice_ofStage, archimedeanSlice_apply]

/-- An element of a stage is determined by its adelic test function. -/
theorem ofStage_injective : Injective (ofStage (I := I) C Ω J) := fun φ ψ h ↦
  Subtype.ext <| funext fun y ↦ LieTestFunction.FixedSupport.ext <| by
    rw [← archimedeanSlice_ofStage, h, archimedeanSlice_ofStage]

/-- **Expansion in pure tensors.** An element `φ` of a stage gives the adelic test function
`∑ s ∈ t, φ s ⊗ e s`, with finitely many points `s ∈ t` and functions `e s` in `C_c^∞(Gf)` that do
not depend on `φ`. -/
theorem exists_finset_forall_ofStage_eq_sum (C : Compacts G) (Ω : Compacts Gf)
    (J : OpenSubgroup Gf) :
    ∃ (t : Finset Gf) (e : Gf → compactlySupported ℂ Gf ℂ),
      ∀ φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf), ofStage C Ω J φ =
        ∑ s ∈ t, LieTestFunction.FixedSupport.inclusion I G (C : Set G) (φ.val s) ⊗ₜ[ℂ] e s := by
  obtain ⟨t, e, hte⟩ := biInvariantSupportedIn.exists_finset_forall_apply_eq_sum ℂ
    (LieTestFunction.FixedSupport I G (C : Set G)) Ω.isCompact J.isOpen
  refine ⟨t, e, fun φ ↦ ext fun p ↦ ?_⟩
  rw [toFunction_ofStage, hte φ.val φ.property]
  simp [mul_comm]

variable (I G Gf) in
/-- The inclusions of the stages, as real linear maps: the family that generates the topology of the
adelic test functions as an inductive limit. -/
def stageFamily (i : Compacts G × Compacts Gf × OpenSubgroup Gf) :
    stage I (i.1 : Set G) (i.2.1 : Set Gf) (i.2.2 : Subgroup Gf) →ₗ[ℝ] AdelicTestFunction I G Gf :=
  (ofStage i.1 i.2.1 i.2.2).restrictScalars ℝ

@[simp]
theorem coe_stageFamily (i : Compacts G × Compacts Gf × OpenSubgroup Gf) :
    ⇑(stageFamily I G Gf i) = ofStage i.1 i.2.1 i.2.2 :=
  (rfl)

variable [Group G] [LieGroup I ∞ G]

/-- **The adelic test functions in a stage** are those with support in `C × Ω` that are invariant
under left and right translation by `J` in the finite variable. -/
theorem mem_range_ofStage_iff {F : AdelicTestFunction I G Gf} :
    F ∈ LinearMap.range (ofStage C Ω J) ↔
      tsupport (toFunction I G Gf F) ⊆ (C : Set G) ×ˢ (Ω : Set Gf) ∧
        ∀ g, (J : Subgroup Gf).BiInvariant fun h ↦ toFunction I G Gf F (g, h) := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    have hφ := mem_biInvariantSupportedIn.1 φ.property
    refine ⟨closure_minimal (fun p hp ↦ ?_) (C.isCompact.isClosed.prod Ω.isCompact.isClosed),
      fun g ↦ Subgroup.biInvariant_iff.2 fun a b h ↦ by
        simp [Subgroup.biInvariant_iff.1 hφ.2 a b h]⟩
    rw [mem_support, toFunction_ofStage] at hp
    exact ⟨LieTestFunction.FixedSupport.tsupport_inclusion_subset _ (subset_tsupport _ hp),
      by_contra fun h ↦ hp (by simp [hφ.1 _ h])⟩
  · rintro ⟨hs, hJ⟩
    have hsupp (h : Gf) : tsupport (archimedeanSlice I G h F) ⊆ (C : Set G) :=
      closure_minimal (fun g hg ↦ (hs (subset_tsupport _ (by simpa using hg) : (g, h) ∈ _)).1)
        C.isCompact.isClosed
    refine ⟨⟨fun h ↦ .mk (archimedeanSlice I G h F) (hsupp h), mem_biInvariantSupportedIn.2
      ⟨fun h hh ↦ ?_, Subgroup.biInvariant_iff.2 fun a b h ↦ ?_⟩⟩, ext fun p ↦ by simp⟩
    · refine LieTestFunction.FixedSupport.ext (LieTestFunction.ext fun g ↦ ?_)
      simpa using image_eq_zero_of_notMem_tsupport fun hg ↦ hh (hs hg).2
    · exact LieTestFunction.FixedSupport.ext <| LieTestFunction.ext fun g ↦ by
        simp [Subgroup.biInvariant_iff.1 (hJ g) a b h]

/-- **The inclusion of a stage is continuous.** -/
@[fun_prop]
theorem continuous_ofStage (C : Compacts G) (Ω : Compacts Gf) (J : OpenSubgroup Gf) :
    Continuous (ofStage (I := I) C Ω J) := by
  obtain ⟨t, e, h⟩ := exists_finset_forall_ofStage_eq_sum (I := I) C Ω J
  rw [funext h]
  exact continuous_finsetSum _ fun s _ ↦ (continuous_tmul_const (e s)).comp <|
    (LieTestFunction.FixedSupport.continuous_inclusion C).comp <|
      (continuous_apply s).comp continuous_subtypeVal

end SeparatelyContinuousMul

/-! ### Independence of the choices -/

variable [Group G] [LieGroup I ∞ G] [IsTopologicalGroup Gf]

/-- **Exhaustion.** Every adelic test function lies in a stage. -/
theorem exists_ofStage_eq (F : AdelicTestFunction I G Gf) :
    ∃ (C : Compacts G) (Ω : Compacts Gf) (J : OpenSubgroup Gf)
      (φ : stage I (C : Set G) (Ω : Set Gf) (J : Subgroup Gf)), ofStage C Ω J φ = F := by
  obtain ⟨J, hJ⟩ := exists_openSubgroup_forall_toFunction_eq F
  have hc := (hasCompactSupport_toFunction F).isCompact
  exact ⟨⟨_, hc.image continuous_fst⟩, ⟨_, hc.image continuous_snd⟩, J,
    LinearMap.mem_range.1 <| mem_range_ofStage_iff.2
      ⟨fun p hp ↦ ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩, fun g ↦
        Subgroup.biInvariant_iff_forall_mul_eq.2 fun u hu h ↦ hJ u hu g h⟩⟩

/-- **Independence of the choice of supports and levels.** The topology of the adelic test
functions is the locally convex final topology of the inclusions of any cofinal family of stages. -/
theorem topology_eq_of_cofinal {ι : Type*} (C : ι → Compacts G)
    (Ω : ι → Compacts Gf) (J : ι → OpenSubgroup Gf)
    (h : ∀ C₀ Ω₀ J₀, ∃ i, C₀ ≤ C i ∧ Ω₀ ≤ Ω i ∧ J i ≤ J₀) :
    finalLocallyConvexTopology (fun i ↦ stageFamily I G Gf (C i, Ω i, J i)) =
      (instTopologicalSpace : TopologicalSpace (AdelicTestFunction I G Gf)) := by
  have hcont (i : ι) : Continuous (stageFamily I G Gf (C i, Ω i, J i)) := by
    rw [coe_stageFamily]
    exact continuous_ofStage _ _ _
  let t := finalLocallyConvexTopology (fun i ↦ stageFamily I G Gf (C i, Ω i, J i))
  refine le_antisymm ((FinalLocallyConvexTopology.le_iff _ _).2 hcont)
    ((FinalLocallyConvexTopology.le_iff (tmulFamily I G Gf) t).2 fun ⟨C₀, f⟩ ↦ ?_)
  -- For `f` of support `Ω₀` and level `J₀`, the map `a ↦ a ⊗ f` factors through a stage.
  obtain ⟨Ω₀, J₀, hf⟩ := (exists_mem_biInvariantSupportedIn_iff (R := ℂ)).2
    ⟨(f : LocallyConstant Gf ℂ).isLocallyConstant, mem_compactlySupported.1 f.property⟩
  obtain ⟨i, hC, hΩ, hJ⟩ := h C₀ Ω₀ J₀
  let L := LieTestFunction.FixedSupport.inclusionOfSubset I G (C := C₀) (C' := C i) hC
  have hL (a : LieTestFunction.FixedSupport I G (C₀ : Set G)) :
      LieTestFunction.FixedSupport.inclusion I G (C i : Set G) (L a) =
        LieTestFunction.FixedSupport.inclusion I G (C₀ : Set G) a :=
    LieTestFunction.FixedSupport.inclusion_inclusionOfSubset hC a
  let r (a : LieTestFunction.FixedSupport I G (C₀ : Set G)) :
      stage I (C i : Set G) (Ω i : Set Gf) (J i : Subgroup Gf) :=
    ⟨fun y ↦ (f : LocallyConstant Gf ℂ) y • L a,
      biInvariantSupportedIn.comp_mem (biInvariantSupportedIn_mono hΩ hJ hf) (T := (· • L a))
        (zero_smul ℂ _)⟩
  have hr : Continuous r :=
    (continuous_pi fun y ↦ (L.continuous.const_smul ((f : LocallyConstant Gf ℂ) y) :
      Continuous fun a ↦ (f : LocallyConstant Gf ℂ) y • L a)).subtype_mk _
  have hfac : ⇑(tmulFamily I G Gf (C₀, f)) = stageFamily I G Gf (C i, Ω i, J i) ∘ r :=
    funext fun a ↦ ext fun p ↦ by
      rw [comp_apply, tmulFamily_apply, coe_stageFamily, toFunction_ofStage, toFunction_tmul]
      simp [r, hL, mul_comm]
  rw [hfac]
  exact (FinalLocallyConvexTopology.continuous
    (fun i ↦ stageFamily I G Gf (C i, Ω i, J i)) i).comp hr

variable (I G Gf) in
/-- The topology of the adelic test functions is the locally convex inductive limit topology of all
the stages. -/
theorem topology_eq_stageFamily :
    finalLocallyConvexTopology (stageFamily I G Gf) =
      (instTopologicalSpace : TopologicalSpace (AdelicTestFunction I G Gf)) :=
  topology_eq_of_cofinal (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2)
    fun C Ω J ↦ ⟨(C, Ω, J), le_rfl, le_rfl, le_rfl⟩

/-- **The continuity criterion on the stages.** A linear map from the adelic test functions to a
locally convex space is continuous exactly when its restriction to every stage is continuous. -/
theorem continuous_iff_continuous_comp_ofStage {𝕜 F : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Module 𝕜 (AdelicTestFunction I G Gf)] [IsScalarTower ℝ 𝕜 (AdelicTestFunction I G Gf)]
    [AddCommGroup F] [Module ℝ F] [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (T : AdelicTestFunction I G Gf →ₗ[𝕜] F) :
    Continuous T ↔ ∀ (C : Compacts G) (Ω : Compacts Gf) (J : OpenSubgroup Gf),
      Continuous (T ∘ ofStage C Ω J) := by
  rw [← topology_eq_stageFamily,
    FinalLocallyConvexTopology.continuous_iff_continuous_comp (stageFamily I G Gf) T]
  simp only [Prod.forall, coe_stageFamily]

variable (I G Gf) in
/-- **Compact open levels suffice.** The topology of the adelic test functions is the locally convex
inductive limit topology of the stages with compact open level. If `Gf` has no compact open
subgroup, then there are no nonzero adelic test functions. -/
theorem topology_eq_of_isCompact_level :
    finalLocallyConvexTopology
        (fun i : Compacts G × Compacts Gf × {J : OpenSubgroup Gf // IsCompact (J : Set Gf)} ↦
          stageFamily I G Gf (i.1, i.2.1, i.2.2.val)) =
      (instTopologicalSpace : TopologicalSpace (AdelicTestFunction I G Gf)) := by
  obtain _ | _ := subsingleton_or_nontrivial (compactlySupported ℂ Gf ℂ)
  · exact Subsingleton.elim _ _
  obtain ⟨f, hf⟩ := exists_ne (0 : compactlySupported ℂ Gf ℂ)
  obtain ⟨J₀, hJ₀⟩ := exists_isCompact_openSubgroup_of_ne_zero hf
  exact topology_eq_of_cofinal
    (ι := Compacts G × Compacts Gf × {J : OpenSubgroup Gf // IsCompact (J : Set Gf)})
    (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2.val) fun C Ω J ↦
      ⟨(C, Ω, ⟨J ⊓ J₀, hJ₀.of_isClosed_subset (J ⊓ J₀).isClosed inter_subset_right⟩),
        le_rfl, le_rfl, inf_le_left⟩

end TauCeti.AdelicTestFunction
