/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import Mathlib.Topology.Perfect
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.FiberBundle.Separation

/-!
# Compactly supported smooth bundle sections

The support of a bundle section is the closure of its nonzero locus, not the support of its
map into the total space: the zero vector varies with the base point. We define this closed
support on native `ContMDiffSection`, the submodules of sections supported in a prescribed set,
sections vanishing outside a subset of a chart target (`ContMDiffSection.zeroOffInChart`), and
their compactly supported submodule. The latter is the directed supremum of the
fixed-compact stages. These are algebraic carriers; no topology on section spaces is installed
here. Support-preserving linear equivalences preserve both native support submodules.

Nonzero constant scalars from a normed algebra over the base field preserve exact support
(`ContMDiffSection.tsupport_smul_of_normedAlgebra`). Smooth scalar multiplication preserves
support and compact support. A compactly supported
scalar function localizes even a section without compact support, and a cutoff equal to one
on the support acts as the identity. These operations provide the support stages and
localizations used in test sections and their inductive-limit topologies.

For fields of continuous linear maps `η : ∀ x, V x →L[𝕜] G`,
`ContMDiffSection.tsupport_clm_apply_subset` bounds the pairing support by the section support,
and `ContMDiffSection.closure_clm_section_apply_ne_zero_subset` bounds the support of a section of
continuous linear maps evaluated on any field by the support of that section.
`ContMDiffSection.continuousOn_clm_apply` gives continuity of the pairing on a set `U`,
and `ContMDiffSection.continuous_clm_apply_of_tsupport_subset` gives global continuity
when the section is supported in an open `U`. Continuity of the field on `U` means
continuity of total-space evaluation `p ↦ η p.proj p.snd` on `(π F V) ⁻¹' U`.
These lemmas allow arbitrary topological module targets `G`.

The smoothness of multiplication is supplied by Mathlib's `ContMDiff.smul_section`.

Over a base without isolated points, two sections that agree off a point are equal
(`ContMDiffSection.eq_of_forall_ne`), by the pointwise topological statement
`Bundle.apply_eq_of_eventually_nhdsNE`. Any section vanishes off the closure of its nonzero locus
(`Bundle.apply_eq_zero_of_notMem_closure`). For normed fibres, the closed support of a section is
the closed support of its fibre norm (`ContMDiffSection.tsupport_eq_tsupport_norm`). For the
tangent bundle, read through the definitional equality `TangentSpace I x = E`, the closed support
of a section as a map `M → E` is its closed support as a section
(`ContMDiffSection.tsupport_coe_tangentSpace`), so a `C^n` tangent field is a compactly supported
section exactly when it has compact support as a map `M → E`
(`ContMDiffSection.mk_mem_compactlySupported_tangentSpace_iff`,
`ContMDiffSection.hasCompactSupport_coe_tangentSpace`).
-/

public section

open Set Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

/-- A section vanishes off the closure of its nonzero locus. -/
theorem Bundle.apply_eq_zero_of_notMem_closure {M : Type*} [TopologicalSpace M] {V : M → Type*}
    [∀ x, Zero (V x)] {σ : Π x, V x} {y : M} (hy : y ∉ closure {x | σ x ≠ 0}) : σ y = 0 := by
  by_contra h
  exact hy (subset_closure h)

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- Over a base without isolated points, two `C^n` sections of a fiber bundle that agree off a
point are equal. -/
theorem eq_of_forall_ne [PerfectSpace M] {s t : Cₛ^n⟮I; F, V⟯} {x : M}
    (h : ∀ z, z ≠ x → s z = t z) : s = t := by
  refine ContMDiffSection.ext fun z ↦ ?_
  by_cases hzx : z = x
  · subst hzx
    exact Bundle.apply_eq_of_eventually_nhdsNE (s.contMDiff z).continuousAt
      (t.contMDiff z).continuousAt (eventually_nhdsWithin_of_forall h)
  · exact h z hzx

section Support

variable [∀ x, Zero (V x)]

/-- The closed support of a section: the closure of its nonzero locus in the base. -/
def tsupport (s : Cₛ^n⟮I; F, V⟯) : Set M := closure {x | s x ≠ 0}

/-- The closed support is the closure of the fibrewise nonzero locus. -/
theorem tsupport_def (s : Cₛ^n⟮I; F, V⟯) : s.tsupport = closure {x | s x ≠ 0} := (rfl)

/-- The closed support is closed in the base. -/
theorem isClosed_tsupport (s : Cₛ^n⟮I; F, V⟯) : IsClosed s.tsupport :=
  isClosed_closure

/-- A point where a section is nonzero lies in its closed support. -/
theorem mem_tsupport_of_ne_zero (s : Cₛ^n⟮I; F, V⟯) {x : M} (hx : s x ≠ 0) :
    x ∈ s.tsupport :=
  subset_closure hx

/-- A section vanishes off its closed support. -/
theorem eq_zero_of_notMem_tsupport (s : Cₛ^n⟮I; F, V⟯) {x : M}
    (hx : x ∉ s.tsupport) : s x = 0 :=
  Bundle.apply_eq_zero_of_notMem_closure hx

/-- Containment of closed support in a closed set is equivalent to vanishing outside it. -/
theorem tsupport_subset_iff {s : Cₛ^n⟮I; F, V⟯} {K : Set M} (hK : IsClosed K) :
    s.tsupport ⊆ K ↔ ∀ x ∉ K, s x = 0 := by
  refine ⟨fun h x hx => s.eq_zero_of_notMem_tsupport (fun hs => hx (h hs)), ?_⟩
  intro h
  exact closure_minimal (fun x hx => by by_contra hxK; exact hx (h x hxK)) hK

end Support

section Pairing

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  {G : Type*} [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G]

/-- Fibrewise continuous linear map evaluation does not enlarge the support of a
`C^n` section. -/
theorem tsupport_clm_apply_subset (s : Cₛ^n⟮I; F, V⟯) (η : ∀ x, V x →L[𝕜] G) :
    _root_.tsupport (fun x ↦ η x (s x)) ⊆ s.tsupport := by
  apply closure_minimal _ s.isClosed_tsupport
  exact Function.support_subset_iff'.2 fun x hx ↦ by
    simp [s.eq_zero_of_notMem_tsupport hx]

/-- Evaluating a `C^n` section of continuous linear maps on any field does not enlarge the
support of the section. The targets `G x` may vary with the base point, so the evaluation is a
section of `G` and its support is the closure of its nonzero locus. -/
theorem closure_clm_section_apply_ne_zero_subset {W G : M → Type*} [∀ x, AddCommMonoid (W x)]
    [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, AddCommMonoid (G x)]
    [∀ x, Module 𝕜 (G x)] [∀ x, TopologicalSpace (G x)]
    [∀ x, TopologicalSpace (W x →L[𝕜] G x)]
    [TopologicalSpace (TotalSpace F fun x ↦ W x →L[𝕜] G x)]
    [FiberBundle F fun x ↦ W x →L[𝕜] G x]
    (τ : Cₛ^n⟮I; F, fun x ↦ W x →L[𝕜] G x⟯) (t : ∀ x, W x) :
    closure {x | τ x (t x) ≠ 0} ⊆ τ.tsupport :=
  closure_mono fun x hx hτ ↦ hx (by rw [hτ]; rfl)

/-- A field of continuous linear maps evaluates continuously on a `C^n` section on its
continuity domain. -/
theorem continuousOn_clm_apply (s : Cₛ^n⟮I; F, V⟯)
    {η : ∀ x, V x →L[𝕜] G} {U : Set M}
    (hη : ContinuousOn (fun p : TotalSpace F V ↦ η p.proj p.snd) ((π F V) ⁻¹' U)) :
    ContinuousOn (fun x ↦ η x (s x)) U :=
  hη.comp s.contMDiff.continuous.continuousOn (fun _ hx ↦ hx)

/-- Evaluating a field of continuous linear maps on a `C^n` section supported in an open
continuity domain gives a continuous `G`-valued function on the whole base. -/
theorem continuous_clm_apply_of_tsupport_subset (s : Cₛ^n⟮I; F, V⟯)
    {η : ∀ x, V x →L[𝕜] G} {U : Set M} (hU : IsOpen U)
    (hη : ContinuousOn (fun p : TotalSpace F V ↦ η p.proj p.snd) ((π F V) ⁻¹' U))
    (hsU : s.tsupport ⊆ U) : Continuous (fun x ↦ η x (s x)) := by
  exact (s.continuousOn_clm_apply hη).continuous_of_tsupport_subset hU
    ((s.tsupport_clm_apply_subset η).trans hsU)

end Pairing

section NormedAlgebra

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜' (V x)] [VectorBundle 𝕜' F V]

/-- A nonzero extension scalar preserves closed support under the native normed-algebra action. -/
theorem tsupport_smul_of_normedAlgebra (c : 𝕜') (s : Cₛ^n⟮I; F, V⟯) (hc : c ≠ 0) :
    (c • s).tsupport = s.tsupport := by
  rw [tsupport_def, tsupport_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, coe_smul_of_normedAlgebra, Pi.smul_apply]
  exact not_congr (smul_eq_zero_iff_right hc)

end NormedAlgebra

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

@[simp]
theorem tsupport_zero : (0 : Cₛ^n⟮I; F, V⟯).tsupport = ∅ := by
  simp [tsupport]

@[simp]
theorem tsupport_eq_empty_iff {s : Cₛ^n⟮I; F, V⟯} : s.tsupport = ∅ ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ tsupport_zero⟩
  ext x
  exact s.eq_zero_of_notMem_tsupport (by simp [h])

/-- Addition cannot enlarge support beyond the union of the two supports. -/
theorem tsupport_add_subset (s t : Cₛ^n⟮I; F, V⟯) :
    (s + t).tsupport ⊆ s.tsupport ∪ t.tsupport := by
  apply (tsupport_subset_iff (s.isClosed_tsupport.union t.isClosed_tsupport)).2
  intro x hx
  simp only [mem_union, not_or] at hx
  simp [s.eq_zero_of_notMem_tsupport hx.1, t.eq_zero_of_notMem_tsupport hx.2]

/-- Constant scalar multiplication does not enlarge support. -/
theorem tsupport_smul_subset (c : 𝕜) (s : Cₛ^n⟮I; F, V⟯) :
    (c • s).tsupport ⊆ s.tsupport := by
  apply (tsupport_subset_iff s.isClosed_tsupport).2
  intro x hx
  simp [s.eq_zero_of_notMem_tsupport hx]

/-- Multiplication by a nonzero scalar preserves closed support. -/
theorem tsupport_smul (c : 𝕜) (s : Cₛ^n⟮I; F, V⟯) (hc : c ≠ 0) :
    (c • s).tsupport = s.tsupport :=
  tsupport_smul_of_normedAlgebra c s hc

variable (I F n V) in
/-- The submodule of native smooth sections whose closed support lies in `K`. -/
def supportedIn (K : Set M) : Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | s.tsupport ⊆ K}
  zero_mem' := by simp
  add_mem' := fun hs ht => (tsupport_add_subset _ _).trans (union_subset hs ht)
  smul_mem' := fun c _ hs => (tsupport_smul_subset c _).trans hs

@[simp]
theorem mem_supportedIn {K : Set M} {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ supportedIn I F n V K ↔ s.tsupport ⊆ K := Iff.rfl

/-- The fixed-support stages increase with the supporting set. -/
theorem supportedIn_mono {K L : Set M} (h : K ⊆ L) :
    supportedIn I F n V K ≤ supportedIn I F n V L := fun _ hs => hs.trans h

@[simp]
theorem supportedIn_empty : supportedIn I F n V ∅ = ⊥ := by
  ext s
  simp [subset_empty_iff]

@[simp]
theorem supportedIn_univ : supportedIn I F n V univ = ⊤ := by
  ext s
  simp

@[simp]
theorem supportedIn_inter (K L : Set M) :
    supportedIn I F n V (K ∩ L) = supportedIn I F n V K ⊓ supportedIn I F n V L := by
  ext s
  simp [subset_inter_iff]

variable (I F n V) in
/-- The submodule of `C^n` sections vanishing outside `L₀` on the chart target when pulled back
along `c.symm`. -/
def zeroOffInChart (c : OpenPartialHomeomorph M E) (L₀ : Set E) :
    Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hs₁ hs₂ y hyc hyL ↦ by simp [hs₁ y hyc hyL, hs₂ y hyc hyL]
  smul_mem' := fun a _ hs y hyc hyL ↦ by simp [hs y hyc hyL]

/-- Membership in `zeroOffInChart` is vanishing on `c.target \ L₀` along `c.symm`. -/
@[simp]
theorem mem_zeroOffInChart {c : OpenPartialHomeomorph M E} {L₀ : Set E} {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ zeroOffInChart I F n V c L₀ ↔ ∀ y ∈ c.target, y ∉ L₀ → s (c.symm y) = 0 :=
  Iff.rfl

/-- A section supported in a compact subset `K` of a chart source vanishes outside `c '' K` on the
chart target. -/
theorem supportedIn_le_zeroOffInChart (c : OpenPartialHomeomorph M E)
    {K : Compacts M} (hK : (K : Set M) ⊆ c.source) :
    supportedIn I F n V K ≤ zeroOffInChart I F n V c (c.imageCompact hK) := by
  intro s hs
  refine mem_zeroOffInChart.2 fun y hyc hy ↦ s.eq_zero_of_notMem_tsupport fun h ↦ ?_
  rw [c.coe_imageCompact hK] at hy
  exact hy ⟨c.symm y, hs h, c.right_inv hyc⟩

variable (I F n V) in
/-- The submodule of native smooth sections with compact closed support. Its subtype is the
algebraic compact-test carrier, before a test-space topology is chosen. -/
def compactlySupported : Submodule 𝕜 Cₛ^n⟮I; F, V⟯ where
  carrier := {s | IsCompact s.tsupport}
  zero_mem' := by simp
  add_mem' := fun hs ht => (hs.union ht).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_add_subset _ _)
  smul_mem' := fun c _ hs => hs.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset c _)

@[simp]
theorem mem_compactlySupported {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ compactlySupported I F n V ↔ IsCompact s.tsupport := Iff.rfl

/-- A section supported in a compact set has compact support. -/
theorem supportedIn_le_compactlySupported {K : Set M} (hK : IsCompact K) :
    supportedIn I F n V K ≤ compactlySupported I F n V :=
  fun s hs => hK.of_isClosed_subset s.isClosed_tsupport hs

/-- Inclusion of a fixed-compact support stage into compactly supported native sections. -/
def ofSupportedIn (K : Compacts M) :
    supportedIn I F n V K →ₗ[𝕜] compactlySupported I F n V :=
  (supportedIn I F n V K).inclusion (supportedIn_le_compactlySupported K.isCompact)

@[simp]
theorem ofSupportedIn_apply (K : Compacts M)
    (s : supportedIn I F n V K) :
    (ofSupportedIn K s : Cₛ^n⟮I; F, V⟯) = s := (rfl)

/-- Forgetting compact support after a stage inclusion is the stage's subtype map. -/
@[simp]
theorem val_comp_ofSupportedIn (K : Compacts M) :
    (Subtype.val ∘ ofSupportedIn K : supportedIn I F n V K → Cₛ^n⟮I; F, V⟯) =
      Subtype.val := (rfl)

/-- Every compactly supported section belongs to a fixed-compact stage. -/
theorem mem_compactlySupported_iff {s : Cₛ^n⟮I; F, V⟯} :
    s ∈ compactlySupported I F n V ↔
      ∃ K : Compacts M, s ∈ supportedIn I F n V K := by
  refine ⟨fun hs => ⟨⟨s.tsupport, hs⟩, Subset.rfl⟩, ?_⟩
  rintro ⟨K, hK⟩
  exact supportedIn_le_compactlySupported K.isCompact hK

/-- Fixed-compact support stages form a directed family, using union of compact sets. -/
theorem directed_supportedIn :
    Directed (· ≤ ·) (fun K : Compacts M => supportedIn I F n V K) := by
  intro K L
  exact ⟨K ⊔ L, supportedIn_mono (by exact subset_union_left),
    supportedIn_mono (by exact subset_union_right)⟩

/-- The compactly supported submodule is exactly the supremum of its fixed-compact stages.
This is an algebraic statement, not an assertion about a final topology. -/
theorem iSup_supportedIn :
    (⨆ K : Compacts M, supportedIn I F n V K) = compactlySupported I F n V := by
  apply le_antisymm
  · exact iSup_le fun K => supportedIn_le_compactlySupported K.isCompact
  · intro s hs
    obtain ⟨K, hK⟩ := mem_compactlySupported_iff.1 hs
    exact le_iSup (fun K : Compacts M => supportedIn I F n V K) K hK

/-- On a compact base every smooth section has compact support. -/
@[simp]
theorem compactlySupported_eq_top [CompactSpace M] : compactlySupported I F n V = ⊤ := by
  apply top_unique
  intro s _
  exact s.isClosed_tsupport.isCompact

/-- A support-preserving linear equivalence maps each prescribed-support submodule to itself. -/
theorem map_supportedIn_of_tsupport_eq (e : Cₛ^n⟮I; F, V⟯ ≃ₗ[𝕜] Cₛ^n⟮I; F, V⟯)
    (he : ∀ s, (e s).tsupport = s.tsupport) (K : Set M) :
    (supportedIn I F n V K).map e.toLinearMap = supportedIn I F n V K := by
  ext s
  rw [Submodule.mem_map_equiv, mem_supportedIn, mem_supportedIn,
    ← he (e.symm s), e.apply_symm_apply]

/-- A support-preserving linear equivalence maps the compactly supported submodule to itself. -/
theorem map_compactlySupported_of_tsupport_eq (e : Cₛ^n⟮I; F, V⟯ ≃ₗ[𝕜] Cₛ^n⟮I; F, V⟯)
    (he : ∀ s, (e s).tsupport = s.tsupport) :
    (compactlySupported I F n V).map e.toLinearMap = compactlySupported I F n V := by
  ext s
  rw [Submodule.mem_map_equiv, mem_compactlySupported, mem_compactlySupported,
    ← he (e.symm s), e.apply_symm_apply]

/-- Multiplication of sections by a smooth scalar function as a linear map. -/
def smulLinearMap (f : C^n⟮I, M; 𝕜⟯) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n⟮I; F, V⟯ where
  toFun s := ⟨fun x => f x • s x, f.contMDiff.smul_section s.contMDiff⟩
  map_add' s t := by ext x; simp [smul_add]
  map_smul' c s := by ext x; simp [smul_smul, mul_comm]

-- The pointwise action reuses the smoothness proof in `smulLinearMap`.
/-- Scalar-valued `C^n` functions act on `C^n` sections by pointwise multiplication. -/
instance instSMulContMDiffMap : SMul C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun f s ↦ smulLinearMap f s⟩

/-- Evaluation of smooth-function multiplication is fibrewise scalar multiplication. -/
@[simp]
theorem smul_apply (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x := (rfl)

/-- The coercion of a section multiplied by a smooth function is the pointwise product. This is
not a simp lemma: `ContMDiffSection.smul_apply` already evaluates such products pointwise, and
lemmas such as `CovariantDerivative.apply_smul` are stated with `⇑(f • s)` on the left. -/
theorem coe_smul_contMDiffMap (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) : ⇑(f • s) = ⇑f • ⇑s :=
  (rfl)

/-- The scalar-localization linear map agrees with smooth-function multiplication. -/
@[simp]
theorem smulLinearMap_eq_smul (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    smulLinearMap f s = f • s := (rfl)

/-- Scalar localization is supported in both the scalar support and the section support. -/
theorem tsupport_smul_function_subset (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    (f • s).tsupport ⊆ _root_.tsupport f ∩ s.tsupport := by
  apply (tsupport_subset_iff ((_root_.isClosed_tsupport f).inter s.isClosed_tsupport)).2
  intro x hx
  by_cases hf : x ∈ _root_.tsupport f
  · have hs : x ∉ s.tsupport := fun hs => hx ⟨hf, hs⟩
    simp [s.eq_zero_of_notMem_tsupport hs]
  · simp [_root_.image_eq_zero_of_notMem_tsupport hf]

/-- Multiplication by a smooth scalar function does not enlarge the support of a section. -/
theorem tsupport_smul_function_subset_right (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    (f • s).tsupport ⊆ s.tsupport :=
  (tsupport_smul_function_subset f s).trans inter_subset_right

/-- Smooth multiplication preserves each fixed-support stage. -/
theorem smul_function_mem_supportedIn (f : C^n⟮I, M; 𝕜⟯) {s : Cₛ^n⟮I; F, V⟯}
    {K : Set M} (hs : s ∈ supportedIn I F n V K) :
    f • s ∈ supportedIn I F n V K :=
  (tsupport_smul_function_subset_right f s).trans hs

/-- Smooth multiplication preserves compact support of the section. -/
theorem smul_function_mem_compactlySupported (f : C^n⟮I, M; 𝕜⟯) {s : Cₛ^n⟮I; F, V⟯}
    (hs : s ∈ compactlySupported I F n V) :
    f • s ∈ compactlySupported I F n V :=
  hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_function_subset_right f s)

/-- A compactly supported smooth scalar function localizes any smooth section to compact
support, even when the original section is not compactly supported. -/
theorem smul_function_mem_compactlySupported_of_hasCompactSupport (f : C^n⟮I, M; 𝕜⟯)
    (hf : HasCompactSupport f) (s : Cₛ^n⟮I; F, V⟯) :
    f • s ∈ compactlySupported I F n V :=
  hf.of_isClosed_subset (isClosed_tsupport _) ((tsupport_smul_function_subset f s).trans
    inter_subset_left)

/-- A cutoff equal to one on a section's closed support leaves that section unchanged. -/
theorem smul_function_eq_self (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯)
    (hf : EqOn f 1 s.tsupport) : f • s = s := by
  ext x
  by_cases hx : x ∈ s.tsupport
  · simp [hf hx]
  · simp [s.eq_zero_of_notMem_tsupport hx]

end ContMDiffSection

/-- The closed support of a `C^n` section of a bundle with normed fibres is the closed support of
its fibre norm. -/
theorem ContMDiffSection.tsupport_eq_tsupport_norm {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [FiberBundle F V] (s : Cₛ^n⟮I; F, V⟯) :
    s.tsupport = _root_.tsupport fun x ↦ ‖s x‖ := by
  rw [s.tsupport_def, TauCeti.tsupport_norm_eq_closure_setOf_ne_zero]

section TangentSpace

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : ℕ∞ω}

/-- The closed support of a `C^n` section of the tangent bundle, read as a map `M → E` through the
definitional equality `TangentSpace I x = E`, is its closed support as a section. -/
theorem ContMDiffSection.tsupport_coe_tangentSpace
    (s : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    _root_.tsupport (α := E) s = s.tsupport :=
  s.tsupport_def.symm

/-- A `C^n` tangent field is a compactly supported section of the tangent bundle exactly when it
has compact support as a map `M → E`, read through the definitional equality
`TangentSpace I x = E`. -/
theorem ContMDiffSection.mk_mem_compactlySupported_tangentSpace_iff
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    (⟨X, hX⟩ : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) ∈
        compactlySupported I E n (TangentSpace I : M → Type _) ↔
      HasCompactSupport (β := E) X :=
  mem_compactlySupported.trans
    (congrArg IsCompact (tsupport_coe_tangentSpace ⟨X, hX⟩)).symm.to_iff

/-- A compactly supported `C^n` section of the tangent bundle has compact support as a map
`M → E`, read through the definitional equality `TangentSpace I x = E`. -/
theorem ContMDiffSection.hasCompactSupport_coe_tangentSpace
    {s : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hs : s ∈ compactlySupported I E n (TangentSpace I : M → Type _)) :
    HasCompactSupport (β := E) s :=
  (mk_mem_compactlySupported_tangentSpace_iff s.contMDiff).1 hs

end TangentSpace
