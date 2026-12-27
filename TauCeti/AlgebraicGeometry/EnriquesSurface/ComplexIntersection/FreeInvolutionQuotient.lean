/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
public import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
public import TauCeti.Topology.Covering.Quotient

/-!
# Marked analytic quotients by a free involution

The input is a specified analytic self-diffeomorphism of a complex manifold, with proofs of
involutivity and absence of fixed points. Its action by the two units of the integers gives the
native orbit quotient, with Mathlib's quotient charts. The analytic branches are marked by the
specified involution, and their changes on overlaps take values in the two units.

This is the quotient-atlas prerequisite of FourManifolds, Section 7.3. The rank and freeness of
the specific quadric intersection, its simple connectivity and canonical-form descent are
separate inputs and subsequent results.

## References

* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3,
  condition (*) and Proposition 1.40, page 72.
* Igor V. Dolgachev, *A Brief Introduction to Enriques Surfaces*, arXiv:1412.7744v2,
  Section 3, pages 8–9.
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A specified analytic involution without fixed points. -/
structure FreeInvolution where
  /-- The specified analytic self-diffeomorphism. -/
  map : Diffeomorph I I M M ω
  /-- Applying the specified map twice is the identity. -/
  involutive : Function.Involutive map
  /-- No point is fixed by the specified map. -/
  ne_self : ∀ x, map x ≠ x

namespace FreeInvolution

variable {I M} (σ : FreeInvolution I M)

/-- The specified action of the two integer units. -/
def act (g : ℤˣ) (x : M) : M :=
  if g = 1 then x else σ.map x

/-- The group action whose nonidentity element is the specified involution. -/
@[instance_reducible]
def mulAction : MulAction ℤˣ M where
  smul := σ.act
  one_smul x := by
    change σ.act 1 x = x
    simp [act]
  mul_smul g h x := by
    change σ.act (g * h) x = σ.act g (σ.act h x)
    obtain rfl | rfl := Int.units_eq_one_or g
    <;> obtain rfl | rfl := Int.units_eq_one_or h
    · simp [act]
    · simp [act]
    · simp [act]
    · simpa [act] using (σ.involutive x).symm

/-- The nonidentity element acts by the input self-diffeomorphism. -/
@[simp]
theorem act_neg_one (x : M) : σ.act (-1) x = σ.map x := by
  simp [act]

/-- Every element of the specified action is analytic. -/
theorem contMDiffConstSMul : letI := σ.mulAction; ContMDiffConstSMul I ω ℤˣ M := by
  let := σ.mulAction
  constructor
  intro g
  obtain rfl | rfl := Int.units_eq_one_or g
  · change ContMDiff I I ω (fun x : M ↦ σ.act 1 x)
    exact (contMDiff_id : ContMDiff I I ω (id : M → M)).congr (fun x ↦ by simp [act])
  · change ContMDiff I I ω (fun x : M ↦ σ.act (-1) x)
    simpa only [act_neg_one] using σ.map.contMDiff

/-- Freeness of the specified action follows from absence of fixed points. -/
theorem isCancelSMul : letI := σ.mulAction; IsCancelSMul ℤˣ M := by
  let := σ.mulAction
  constructor
  intro g h x heq
  change σ.act g x = σ.act h x at heq
  obtain rfl | rfl := Int.units_eq_one_or g
  <;> obtain rfl | rfl := Int.units_eq_one_or h
  · rfl
  · exact False.elim (σ.ne_self x (by simpa [act] using heq.symm))
  · exact False.elim (σ.ne_self x (by simpa [act] using heq))
  · rfl

/-- The native orbit space of the specified action. -/
abbrev Quotient :=
  let := σ.mulAction
  MulAction.orbitRel.Quotient ℤˣ M

/-- The native projection to the orbit space. -/
def proj (x : M) : σ.Quotient :=
  let := σ.mulAction
  Quotient.mk (MulAction.orbitRel ℤˣ M) x

/-- The specified involution lies over the orbit projection. -/
@[simp]
theorem proj_map (x : M) : σ.proj (σ.map x) = σ.proj x := by
  let := σ.mulAction
  exact Quotient.sound ⟨(-1 : ℤˣ), σ.act_neg_one x⟩

/-- Two points have the same projection precisely when they agree or are exchanged. -/
theorem proj_eq_iff (x y : M) : σ.proj x = σ.proj y ↔ y = x ∨ y = σ.map x := by
  let := σ.mulAction
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    change σ.act g x = y at hg
    obtain rfl | rfl := Int.units_eq_one_or g
    · exact .inl (by simpa [act] using hg.symm)
    · exact .inr (by simpa [act] using hg.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (σ.proj_map x).symm

variable [T2Space M]

/-- The actual native orbit projection is a quotient covering map for the specified action. -/
theorem quotientCovering : letI := σ.mulAction; IsQuotientCoveringMap σ.proj ℤˣ := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) ω
  let := σ.isCancelSMul
  refine
    { toIsQuotientMap := isQuotientMap_quot_mk
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := Quotient.eq
      disjoint := ?_ }
  intro x
  obtain ⟨U, _, hU⟩ := TauCeti.MulAction.exists_isGClean (G := ℤˣ) x univ Filter.univ_mem
  refine ⟨U, hU.isOpen.mem_nhds hU.mem, ?_⟩
  rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
  have hfix : g • x = x := (hU.smul_mem_iff hy).mp hgy
  exact IsCancelSMul.right_cancel g 1 x (hfix.trans (one_smul ℤˣ x).symm)

/-- A continuous section of the specified orbit projection over a set of the base. -/
structure LocalBranch (U : Set σ.Quotient) where
  /-- The section, including arbitrary values outside its base set. -/
  toFun : σ.Quotient → M
  /-- The section is continuous on its base set. -/
  continuousOn : ContinuousOn toFun U
  /-- The section is a right inverse of the orbit projection on its base set. -/
  proj_eq : ∀ y ∈ U, σ.proj (toFun y) = y

namespace LocalBranch

variable {σ} {U V W : Set σ.Quotient}

instance : CoeFun (σ.LocalBranch U) (fun _ ↦ σ.Quotient → M) := ⟨LocalBranch.toFun⟩

/-- Applying the specified involution exchanges a local branch. -/
def flip (s : σ.LocalBranch U) : σ.LocalBranch U where
  toFun := σ.map ∘ s
  continuousOn := σ.map.continuous.comp_continuousOn s.continuousOn
  proj_eq y hy := (σ.proj_map (s y)).trans (s.proj_eq y hy)

/-- The unique sheet change, as a locally constant integer unit on the overlap. -/
def transition (s : σ.LocalBranch U) (t : σ.LocalBranch V) :
    LocallyConstant ↥(U ∩ V) ℤˣ := by
  classical
  let := σ.mulAction
  have hs : Continuous (fun y : ↥(U ∩ V) ↦ s y) :=
    s.continuousOn.comp_continuous continuous_subtypeVal (fun y ↦ y.property.1)
  have ht : Continuous (fun y : ↥(U ∩ V) ↦ t y) :=
    t.continuousOn.comp_continuous continuous_subtypeVal (fun y ↦ y.property.2)
  have hcomp : σ.proj ∘ (fun y : ↥(U ∩ V) ↦ s y) =
      σ.proj ∘ (fun y : ↥(U ∩ V) ↦ t y) :=
    funext fun y ↦ (s.proj_eq y y.property.1).trans (t.proj_eq y y.property.2).symm
  let hc := σ.quotientCovering.isCoveringMap
  have hclopen : IsClopen {y : ↥(U ∩ V) | s y = t y} :=
    ⟨hc.isSeparatedMap.isClosed_eqLocus hs ht hcomp,
      hc.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hs ht hcomp⟩
  exact LocallyConstant.map (fun i : Fin 2 ↦ if i = 0 then 1 else -1)
    (LocallyConstant.ofIsClopen hclopen)

open Classical in
/-- Sheet changes are identity precisely on the coincidence set. -/
theorem transition_apply (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    s.transition t y = if s y = t y then 1 else -1 := by
  classical
  by_cases h : s y = t y <;> simp [transition, LocallyConstant.ofIsClopen, h]

/-- The transition acts on the first branch to give the second at every overlap point. -/
theorem transition_act (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    σ.act (s.transition t y) (s y) = t y := by
  classical
  rw [transition_apply]
  split_ifs with h
  · simpa [act] using h
  · have hq := (s.proj_eq y y.property.1).trans (t.proj_eq y y.property.2).symm
    simpa only [act_neg_one] using
      (((σ.proj_eq_iff (s y) (t y)).mp hq).resolve_left (Ne.symm h)).symm

/-- Freeness gives uniqueness of the integer unit relating two branches. -/
theorem transition_unique (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V))
    (g : ℤˣ) (hg : σ.act g (s y) = t y) : g = s.transition t y := by
  let := σ.mulAction
  let := σ.isCancelSMul
  apply IsCancelSMul.right_cancel g (s.transition t y) (s y)
  change σ.act g (s y) = σ.act (s.transition t y) (s y)
  exact hg.trans (s.transition_act t y).symm

/-- Sheet changes compose on the full triple overlap, without connectedness assumptions. -/
theorem transition_comp (s : σ.LocalBranch U) (t : σ.LocalBranch V)
    (r : σ.LocalBranch W) (y : ↥((U ∩ V) ∩ W)) :
    s.transition r ⟨y, y.property.1.1, y.property.2⟩ =
      t.transition r ⟨y, y.property.1.2, y.property.2⟩ * s.transition t ⟨y, y.property.1⟩ := by
  let := σ.mulAction
  symm
  apply s.transition_unique r ⟨y, y.property.1.1, y.property.2⟩
  change (t.transition r ⟨y, y.property.1.2, y.property.2⟩ *
    s.transition t ⟨y, y.property.1⟩) • s y = r y
  rw [mul_smul]
  change σ.act _ (σ.act _ (s y)) = r y
  rw [s.transition_act t ⟨y, y.property.1⟩]
  exact t.transition_act r ⟨y, y.property.1.2, y.property.2⟩

/-- The complex sign of a sheet change on the actual overlap. -/
def sign (s : σ.LocalBranch U) (t : σ.LocalBranch V) : LocallyConstant ↥(U ∩ V) ℂ :=
  LocallyConstant.map (fun g : ℤˣ ↦ ((g : ℤ) : ℂ)) (s.transition t)

open Classical in
/-- Coincident branches have sign one; exchanged branches have sign minus one. -/
theorem sign_apply (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    s.sign t y = if s y = t y then 1 else -1 := by
  classical
  simp only [sign, LocallyConstant.map_apply, Function.comp_apply, transition_apply]
  split_ifs <;> simp

/-- Every transition sign has square one. -/
theorem sign_sq (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    (s.sign t y) ^ 2 = 1 := by
  classical
  rw [sign_apply]
  split_ifs <;> norm_num

/-- The complex signs satisfy the cocycle law on the full triple overlap. -/
theorem sign_comp (s : σ.LocalBranch U) (t : σ.LocalBranch V)
    (r : σ.LocalBranch W) (y : ↥((U ∩ V) ∩ W)) :
    s.sign r ⟨y, y.property.1.1, y.property.2⟩ =
      t.sign r ⟨y, y.property.1.2, y.property.2⟩ * s.sign t ⟨y, y.property.1⟩ := by
  simp only [sign, LocallyConstant.map_apply, Function.comp_apply]
  rw [s.transition_comp t r y, Units.val_mul, Int.cast_mul]

/-- A branch has identity sign with itself. -/
@[simp]
theorem sign_self (s : σ.LocalBranch U) (y : ↥(U ∩ U)) : s.sign s y = 1 := by
  classical
  simp [sign_apply]

/-- Applying the specified involution has sign minus one at every point of the base set. -/
@[simp]
theorem sign_flip (s : σ.LocalBranch U) (y : ↥(U ∩ U)) : s.sign s.flip y = -1 := by
  classical
  rw [sign_apply, ite_eq_right]
  exact Ne.symm (σ.ne_self (s y))

end LocalBranch

variable [LocallyCompactSpace M]

/-- The quotient uses the existing quotient charts. -/
@[instance_reducible]
instance chartedSpace : ChartedSpace H σ.Quotient := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) ω
  let := σ.isCancelSMul
  exact MulAction.instChartedSpaceQuotient (G := ℤˣ) (M := M)

/-- The existing quotient charts form an analytic manifold. -/
instance isManifold [IsManifold I ω M] : IsManifold I ω σ.Quotient := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) ω
  let := σ.isCancelSMul
  infer_instance

/-- The native projection is an analytic local diffeomorphism. -/
theorem localDiffeomorph [IsManifold I ω M] : IsLocalDiffeomorph I I ω σ.proj := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) ω
  let := σ.isCancelSMul
  exact TauCeti.isLocalDiffeomorph_quotientMk (I := I) (G := ℤˣ) (M := M)

variable {σ} {U : Set σ.Quotient}

omit [T2Space M] [LocallyCompactSpace M] in
/-- Distinct local branches over the same base set are exchanged by the specified involution. -/
theorem LocalBranch.exchange (s t : σ.LocalBranch U) {y : σ.Quotient} (hy : y ∈ U)
    (hne : s y ≠ t y) : σ.map (s y) = t y := by
  have hq := (s.proj_eq y hy).trans (t.proj_eq y hy).symm
  exact (((σ.proj_eq_iff (s y) (t y)).mp hq).resolve_left (Ne.symm hne)).symm

omit [T2Space M] [LocallyCompactSpace M] in
/-- Pointwise distinct branches have disjoint images over their common base set. -/
theorem LocalBranch.disjoint_image (s t : σ.LocalBranch U)
    (hne : ∀ y ∈ U, s y ≠ t y) : Disjoint (s '' U) (t '' U) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
  have hzy : z = y :=
    (t.proj_eq z hz).symm.trans ((congrArg σ.proj h).trans (s.proj_eq y hy))
  subst z
  exact hne y hy h.symm

omit [T2Space M] [LocallyCompactSpace M] in
/-- The two distinct branches exhaust each fiber over their common base set. -/
theorem LocalBranch.fiber_eq_or (s t : σ.LocalBranch U)
    (hne : ∀ y ∈ U, s y ≠ t y) {y : σ.Quotient} (hy : y ∈ U) (z : M) :
    σ.proj z = y ↔ z = s y ∨ z = t y := by
  constructor
  · intro hz
    have h := (σ.proj_eq_iff (s y) z).mp ((s.proj_eq y hy).trans hz.symm)
    rwa [s.exchange t hy (hne y hy)] at h
  · rintro (rfl | rfl)
    · exact s.proj_eq y hy
    · exact t.proj_eq y hy

variable (σ)

/-- Two analytic branches marked by the two points above a specified center. -/
structure MarkedBranches (x : M) where
  /-- The common open neighborhood of the projected center. -/
  base : TopologicalSpace.Opens σ.Quotient
  /-- The projected center belongs to the common base set. -/
  mem_base : σ.proj x ∈ base
  /-- The branch marked by the chosen point. -/
  first : σ.LocalBranch (base : Set σ.Quotient)
  /-- The branch marked by the image of the chosen point under the involution. -/
  second : σ.LocalBranch (base : Set σ.Quotient)
  /-- The first branch is analytic on the entire common base set. -/
  analytic_first : ContMDiffOn I I ω first (base : Set σ.Quotient)
  /-- The second branch is analytic on the entire common base set. -/
  analytic_second : ContMDiffOn I I ω second (base : Set σ.Quotient)
  /-- The first branch has the prescribed value at the center. -/
  first_center : first (σ.proj x) = x
  /-- The second branch has the other prescribed value at the center. -/
  second_center : second (σ.proj x) = σ.map x
  /-- The involution exchanges the branches throughout the common base set. -/
  exchange : ∀ y ∈ base, σ.map (first y) = second y
  /-- The involution exchanges the branches in the reverse direction. -/
  exchange_back : ∀ y ∈ base, σ.map (second y) = first y
  /-- The images of the two branches over their common base set are disjoint. -/
  disjoint : Disjoint (first '' (base : Set σ.Quotient)) (second '' (base : Set σ.Quotient))
  /-- Every fiber over the common base set consists of the two marked points. -/
  fiber : ∀ y ∈ base, ∀ z, σ.proj z = y ↔ z = first y ∨ z = second y

variable {σ} in
/-- The two marked branches have sign minus one throughout their common open neighborhood. -/
theorem MarkedBranches.sign_second {x : M} (m : σ.MarkedBranches x)
    (y : ↥((m.base : Set σ.Quotient) ∩ (m.base : Set σ.Quotient))) :
    m.first.sign m.second y = -1 := by
  rw [LocalBranch.sign_apply, ite_eq_right]
  intro h
  exact σ.ne_self (m.first y) ((m.exchange y y.property.1).trans h.symm)

private theorem nonemptyMarkedBranches [IsManifold I ω M] (x : M) :
    Nonempty (σ.MarkedBranches x) := by
  let := σ.mulAction
  obtain ⟨t, hcenter, hmark, hregular⟩ :=
    σ.quotientCovering.isCoveringMap.exists_trivialization_contMDiffOn_symm
      σ.localDiffeomorph (mem_range_self x)
  let a : σ.proj ⁻¹' {σ.proj x} := ⟨x, rfl⟩
  let b : σ.proj ⁻¹' {σ.proj x} := ⟨σ.map x, σ.proj_map x⟩
  let s : σ.LocalBranch t.baseSet :=
    ⟨fun y ↦ t.toOpenPartialHomeomorph.symm (y, a), t.continuousOn_symm_prodMk_left,
      fun _ hy ↦ t.proj_symm_apply' hy⟩
  let r : σ.LocalBranch t.baseSet :=
    ⟨fun y ↦ t.toOpenPartialHomeomorph.symm (y, b), t.continuousOn_symm_prodMk_left,
      fun _ hy ↦ t.proj_symm_apply' hy⟩
  have hne : ∀ y ∈ t.baseSet, s y ≠ r y := by
    intro y hy h
    have hab : (y, a) = (y, b) := t.toOpenPartialHomeomorph.symm.injOn
      (t.mem_target.mpr hy) (t.mem_target.mpr hy) h
    exact σ.ne_self x (congrArg Subtype.val (congrArg Prod.snd hab)).symm
  have hexchange : ∀ y ∈ t.baseSet, σ.map (s y) = r y :=
    fun y hy ↦ s.exchange r hy (hne y hy)
  exact ⟨{
    base := ⟨t.baseSet, t.open_baseSet⟩
    mem_base := hcenter
    first := s
    second := r
    analytic_first := hregular a
    analytic_second := hregular b
    first_center := hmark a
    second_center := hmark b
    exchange := hexchange
    exchange_back := fun y hy ↦ by rw [← hexchange y hy]; exact σ.involutive (s y)
    disjoint := s.disjoint_image r hne
    fiber := fun _ hy z ↦ s.fiber_eq_or r hne hy z }⟩

/-- The centered covering trivialization gives two analytic branches over one open neighborhood. -/
def markedBranches [IsManifold I ω M] (x : M) : σ.MarkedBranches x :=
  Classical.choice (σ.nonemptyMarkedBranches x)

/-- A local branch on the actual source of a chart of the native quotient atlas. -/
def chartBranch {e : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) : σ.LocalBranch e.source := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) ω
  let := σ.isCancelSMul
  let h := TauCeti.exists_trans_eq_of_mem_atlas_quotient (G := ℤˣ) (H := H) (M := M) he
  let s := Classical.choose h
  have hs := Classical.choose_spec (Classical.choose_spec h)
  have hsource : e.source ⊆ s.source := by
    intro y hy
    rw [← hs.1] at hy
    exact hy.1
  exact ⟨s, s.continuousOn.mono hsource, fun y hy ↦ hs.2 y (hsource hy)⟩

/-- Branches on native quotient charts are analytic on the entire chart domain. -/
theorem contMDiffOn_chartBranch [IsManifold I ω M] {e : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) : ContMDiffOn I I ω (σ.chartBranch he) e.source := by
  have hcomp : ContMDiffOn I I ω (σ.proj ∘ σ.chartBranch he) e.source :=
    contMDiffOn_id.congr fun y hy ↦ (σ.chartBranch he).proj_eq y hy
  exact (σ.localDiffeomorph.isLocalDiffeomorphOn univ |>.comp_contMDiffOn_iff
    (fun _ _ ↦ mem_univ _) (σ.chartBranch he).continuousOn).1 hcomp

/-- The locally constant complex sign on the actual domains of two quotient charts. -/
def chartSign {e f : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) (hf : f ∈ atlas H σ.Quotient) :
    LocallyConstant ↥(e.source ∩ f.source) ℂ :=
  (σ.chartBranch he).sign (σ.chartBranch hf)

/-- Signs on actual native chart domains have square one. -/
theorem chartSign_sq {e f : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) (hf : f ∈ atlas H σ.Quotient)
    (y : ↥(e.source ∩ f.source)) : (σ.chartSign he hf y) ^ 2 = 1 :=
  (σ.chartBranch he).sign_sq (σ.chartBranch hf) y

/-- Native chart signs compose on their full triple overlap. -/
theorem chartSign_comp {e f g : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) (hf : f ∈ atlas H σ.Quotient)
    (hg : g ∈ atlas H σ.Quotient) (y : ↥((e.source ∩ f.source) ∩ g.source)) :
    σ.chartSign he hg ⟨y, y.property.1.1, y.property.2⟩ =
      σ.chartSign hf hg ⟨y, y.property.1.2, y.property.2⟩ *
        σ.chartSign he hf ⟨y, y.property.1⟩ :=
  (σ.chartBranch he).sign_comp (σ.chartBranch hf) (σ.chartBranch hg) y

namespace ComplexPlaneSwap

/-! ### A two-sheet analytic cover of the complex two-plane

The discrete factor is modeled on the zero-dimensional complex vector space. Its product with
`Fin 2 → ℂ` uses the native product model and charts. The involution fixes the complex coordinate
and exchanges the two labels.
-/

/-- The discrete labels carry the native charts modeled on a zero-dimensional complex space. -/
local instance : ChartedSpace (Fin 0 → ℂ) (Fin 2) := ChartedSpace.ofDiscreteTopology

/-- The native discrete charts on the labels are analytic. -/
local instance : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω (Fin 2) := IsManifold.of_discreteTopology ω

private def labelSwap : Diffeomorph 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ, Fin 0 → ℂ) (Fin 2) (Fin 2) ω where
  toEquiv := Equiv.swap 0 1
  contMDiff_toFun := contMDiff_of_discreteTopology
  contMDiff_invFun := contMDiff_of_discreteTopology

/-- The analytic involution exchanging the two copies of the complex two-plane. -/
def involution : FreeInvolution (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 0 → ℂ))
    ((Fin 2 → ℂ) × Fin 2) where
  map := (Diffeomorph.refl 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ω).prodCongr labelSwap
  involutive := by
    rintro ⟨z, i⟩
    change (z, Equiv.swap 0 1 (Equiv.swap 0 1 i)) = (z, i)
    simp only [Equiv.swap_apply_self]
  ne_self := by
    rintro ⟨z, i⟩ h
    have hi := congrArg Prod.snd h
    change Equiv.swap 0 1 i = i at hi
    fin_cases i <;> simp at hi

/-- The nontrivial action sends the zero label to the one label. -/
@[simp]
theorem map_zero (z : Fin 2 → ℂ) : involution.map (z, 0) = (z, 1) := by
  change (z, Equiv.swap 0 1 0) = (z, 1)
  simp

/-- The nontrivial action sends the one label to the zero label. -/
@[simp]
theorem map_one (z : Fin 2 → ℂ) : involution.map (z, 1) = (z, 0) := by
  change (z, Equiv.swap 0 1 1) = (z, 0)
  simp

/-- Both labels give the same point of the native analytic quotient. -/
theorem proj_zero_eq_one (z : Fin 2 → ℂ) : involution.proj (z, 0) = involution.proj (z, 1) := by
  apply (involution.proj_eq_iff _ _).2
  right
  exact (map_zero z).symm

/-- At either label the first centered branch takes its specified value. -/
theorem first_center (z : Fin 2 → ℂ) (i : Fin 2) :
    (involution.markedBranches (z, i)).first (involution.proj (z, i)) = (z, i) :=
  (involution.markedBranches (z, i)).first_center

/-- At either label the second centered branch takes the other label. -/
theorem second_center (z : Fin 2 → ℂ) (i : Fin 2) :
    (involution.markedBranches (z, i)).second (involution.proj (z, i)) =
      (z, Equiv.swap 0 1 i) := by
  rw [(involution.markedBranches (z, i)).second_center]
  rfl

/-- The sign of the marked first branch with itself is one at both labels. -/
theorem sign_first (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.first.sign m.first ⟨involution.proj (z, i), m.mem_base, m.mem_base⟩ = 1 := by
  exact LocalBranch.sign_self _ _

/-- The sign of the two different marked branches is minus one at both labels. -/
theorem sign_second (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.first.sign m.second ⟨involution.proj (z, i), m.mem_base, m.mem_base⟩ = -1 := by
  dsimp only
  rw [LocalBranch.sign_apply, ite_eq_right]
  rw [(involution.markedBranches (z, i)).first_center,
    (involution.markedBranches (z, i)).second_center]
  exact Ne.symm (involution.ne_self (z, i))

end ComplexPlaneSwap

end FreeInvolution

end TauCeti
