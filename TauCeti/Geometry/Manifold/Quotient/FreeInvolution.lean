/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Ring.Int.Units
public import TauCeti.Geometry.Diffeomorphism.Discrete
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Marked manifold quotients by a free involution

The input is a specified self-diffeomorphism of a manifold, with proofs of involutivity and
absence of fixed points. Its action by the two units of the integers gives the native orbit
quotient with the existing quotient charts. The local branches are marked by the involution,
and their changes on overlaps take values in the two units.

For an analytic involution on a complex surface, the marked quotient charts give the local
sections used to compare a form on the covering surface with its transform by the involution.
In the Enriques application, the signs record the sheet changes in this comparison for the
canonical form.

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

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (n : ℕ∞ω)

/-- A specified `C^n` involution without fixed points. -/
structure FreeInvolution where
  /-- The specified self-diffeomorphism. -/
  map : Diffeomorph I I M M n
  /-- Applying the specified map twice is the identity. -/
  involutive : Function.Involutive map
  /-- No point is fixed by the specified map. -/
  ne_self : ∀ x, map x ≠ x

namespace FreeInvolution

variable {I M n} (σ : FreeInvolution I M n)

/-- The group action whose nonidentity element is the specified involution. -/
@[instance_reducible]
def mulAction : MulAction ℤˣ M :=
  MulAction.compHom M σ.involutive.toPermHom

/-- Evaluate the induced action as its defining permutation action. -/
theorem smul_apply (g : ℤˣ) (x : M) :
    let := σ.mulAction
    g • x = σ.involutive.toPermHom g x := by
  let := σ.mulAction
  dsimp only
  rw [MulAction.compHom_smul_def, Equiv.Perm.smul_def]

/-- Every element of the specified action is `C^n`. -/
theorem contMDiffConstSMul : letI := σ.mulAction; ContMDiffConstSMul I n ℤˣ M := by
  let := σ.mulAction
  constructor
  intro g
  obtain rfl | rfl := Int.units_eq_one_or g
  · exact (contMDiff_id : ContMDiff I I n (id : M → M)).congr fun x ↦ by
      rw [σ.smul_apply]
      simp
  · exact σ.map.contMDiff.congr fun x ↦ by
      rw [σ.smul_apply]
      simp [Function.Involutive.toPermHom_apply]

/-- Freeness of the specified action follows from absence of fixed points. -/
theorem isCancelSMul : letI := σ.mulAction; IsCancelSMul ℤˣ M := by
  let := σ.mulAction
  constructor
  intro g h x heq
  rw [σ.smul_apply, σ.smul_apply] at heq
  exact σ.involutive.toPermHom_apply_left_injective x (σ.ne_self x) heq

/-- The native orbit space of the specified action. -/
abbrev Quotient :=
  let := σ.mulAction
  MulAction.orbitRel.Quotient ℤˣ M

/-- The native projection to the orbit space. -/
def proj (x : M) : σ.Quotient :=
  let := σ.mulAction
  Quotient.mk (MulAction.orbitRel ℤˣ M) x

/-- The specified projection is the native quotient constructor. -/
theorem proj_def (x : M) :
    let := σ.mulAction
    σ.proj x = Quotient.mk (MulAction.orbitRel ℤˣ M) x := by
  unfold proj
  rfl

/-- The induced action lies over the orbit projection. -/
@[simp]
theorem proj_smul (g : ℤˣ) (x : M) :
    let := σ.mulAction
    σ.proj (g • x) = σ.proj x := by
  let := σ.mulAction
  exact Quotient.sound ⟨g, rfl⟩

/-- The specified involution lies over the orbit projection. -/
@[simp]
theorem proj_map (x : M) : σ.proj (σ.map x) = σ.proj x := by
  simpa [σ.smul_apply, Function.Involutive.toPermHom_apply] using σ.proj_smul (-1) x

/-- Two points have the same projection precisely when they agree or are exchanged. -/
theorem proj_eq_iff (x y : M) : σ.proj x = σ.proj y ↔ y = x ∨ y = σ.map x := by
  let := σ.mulAction
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    simp only [σ.smul_apply] at hg
    obtain rfl | rfl := Int.units_eq_one_or g
    · exact .inl (by simpa [Function.Involutive.toPermHom_apply] using hg.symm)
    · exact .inr (by simpa [Function.Involutive.toPermHom_apply] using hg.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (σ.proj_map x).symm

/-- The actual native orbit projection is a quotient covering map for the specified action. -/
theorem isQuotientCoveringMap_proj [T2Space M] : letI := σ.mulAction; IsQuotientCoveringMap σ.proj ℤˣ := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) n
  let := σ.isCancelSMul
  apply TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint
  intro x
  obtain ⟨U, _, hU⟩ := TauCeti.MulAction.exists_isGClean (G := ℤˣ) x univ Filter.univ_mem
  refine ⟨U, hU.isOpen.mem_nhds hU.mem, ?_⟩
  rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
  have hfix : g • x = x := (hU.smul_mem_iff hy).mp hgy
  exact IsCancelSMul.eq_one_of_smul hfix

/-- A continuous section of the specified orbit projection on a subset of its base. -/
structure LocalBranch (U : Set σ.Quotient) where
  /-- The section, defined on its base set. -/
  toFun : U → M
  /-- The section is continuous on the subtype. -/
  continuous : Continuous toFun
  /-- The section is a right inverse of the orbit projection on its domain. -/
  proj_eq : ∀ y : U, σ.proj (toFun y) = y

namespace LocalBranch

variable {σ} {U V W : Set σ.Quotient}

instance : CoeFun (σ.LocalBranch U) (fun _ ↦ U → M) := ⟨LocalBranch.toFun⟩

/-- A branch is determined by its values on its domain. -/
@[ext]
theorem ext {s t : σ.LocalBranch U} (h : ∀ y : U, s y = t y) : s = t := by
  cases s
  cases t
  congr
  exact funext h

open Classical in
/-- The branch as a total function, using the native quotient representative outside its domain.
Only the restriction to the domain represents a continuous local section. -/
def extend (s : σ.LocalBranch U) (y : σ.Quotient) : M :=
  if hy : y ∈ U then s ⟨y, hy⟩ else y.out

/-- The total extension agrees with the branch on its domain. -/
@[simp]
theorem extend_apply (s : σ.LocalBranch U) {y : σ.Quotient} (hy : y ∈ U) :
    s.extend y = s ⟨y, hy⟩ := by
  simp [extend, hy]

/-- The extension is continuous on the domain of the branch. -/
theorem continuousOn_extend (s : σ.LocalBranch U) : ContinuousOn s.extend U :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    s.continuous.congr fun y ↦ (s.extend_apply y.property).symm

/-- Applying the specified involution exchanges a local branch. -/
def flip (s : σ.LocalBranch U) : σ.LocalBranch U where
  toFun := σ.map ∘ s
  continuous := σ.map.continuous.comp s.continuous
  proj_eq y := (σ.proj_map (s y)).trans (s.proj_eq y)

/-- Evaluate the flipped section on its domain. -/
@[simp]
theorem flip_apply (s : σ.LocalBranch U) (y : U) : s.flip y = σ.map (s y) := by
  unfold flip
  rfl

/-- Flipping a section twice returns the same section. -/
@[simp]
theorem flip_flip (s : σ.LocalBranch U) : s.flip.flip = s :=
  ext fun y ↦ σ.involutive (s y)

/-- At a point of the overlap where the branch values differ, the involution exchanges them. -/
theorem exchange (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V))
    (hne : s ⟨y, y.property.1⟩ ≠ t ⟨y, y.property.2⟩) :
    σ.map (s ⟨y, y.property.1⟩) = t ⟨y, y.property.2⟩ := by
  have hq := (s.proj_eq ⟨y, y.property.1⟩).trans (t.proj_eq ⟨y, y.property.2⟩).symm
  exact (((σ.proj_eq_iff _ _).mp hq).resolve_left hne.symm).symm

/-- When two branches differ at every point of their intersection, their images are disjoint. -/
theorem disjoint_range (s : σ.LocalBranch U) (t : σ.LocalBranch V)
    (hne : ∀ y : ↥(U ∩ V), s ⟨y, y.property.1⟩ ≠ t ⟨y, y.property.2⟩) :
    Disjoint (range s) (range t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y, hy⟩, rfl⟩ ⟨⟨z, hz⟩, h⟩
  have hzy : z = y :=
    (t.proj_eq ⟨z, hz⟩).symm.trans ((congrArg σ.proj h).trans (s.proj_eq ⟨y, hy⟩))
  subst z
  exact hne ⟨y, hy, hz⟩ h.symm

/-- The two branch values exhaust the fiber wherever they differ on the overlap. -/
theorem fiber_eq_or (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V))
    (hne : s ⟨y, y.property.1⟩ ≠ t ⟨y, y.property.2⟩) (z : M) :
    σ.proj z = y ↔ z = s ⟨y, y.property.1⟩ ∨ z = t ⟨y, y.property.2⟩ := by
  constructor
  · intro hz
    have h := (σ.proj_eq_iff _ z).mp ((s.proj_eq ⟨y, y.property.1⟩).trans hz.symm)
    rwa [s.exchange t y hne] at h
  · rintro (rfl | rfl)
    · exact s.proj_eq ⟨y, y.property.1⟩
    · exact t.proj_eq ⟨y, y.property.2⟩

private def fiberPoint (s : σ.LocalBranch U) (y : U) : σ.proj ⁻¹' {(y : σ.Quotient)} :=
  ⟨s y, s.proj_eq y⟩

variable [T2Space M]

/-- The unique sheet change, as a locally constant integer unit on the overlap. -/
def transition (s : σ.LocalBranch U) (t : σ.LocalBranch V) :
    LocallyConstant ↥(U ∩ V) ℤˣ := by
  letI := σ.mulAction
  let hc := σ.isQuotientCoveringMap_proj
  refine ⟨fun y ↦ hc.fiberEquivGroup (s.fiberPoint ⟨y, y.property.1⟩)
    (t.fiberPoint ⟨y, y.property.2⟩), IsLocallyConstant.iff_isOpen_fiber.mpr fun g ↦ ?_⟩
  have hs : Continuous (fun y : ↥(U ∩ V) ↦ g • s ⟨y, y.property.1⟩) :=
    (hc.continuous_const_smul g).comp (s.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have ht : Continuous (fun y : ↥(U ∩ V) ↦ t ⟨y, y.property.2⟩) :=
    t.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have hcomp : (σ.proj ∘ fun y : ↥(U ∩ V) ↦ t ⟨y, y.property.2⟩) =
      (σ.proj ∘ fun y : ↥(U ∩ V) ↦ g • s ⟨y, y.property.1⟩) := by
    funext y
    exact (t.proj_eq ⟨y, y.property.2⟩).trans
      ((hc.map_smul g).trans (s.proj_eq ⟨y, y.property.1⟩)).symm
  convert hc.isCoveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus ht hs hcomp using 1
  ext y
  exact hc.fiberEquivGroup_eq_iff _ _ g

/-- The transition acts on the first branch to give the second at every overlap point. -/
theorem transition_act (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    σ.involutive.toPermHom (s.transition t y) (s ⟨y, y.property.1⟩) = t ⟨y, y.property.2⟩ := by
  let := σ.mulAction
  rw [← σ.smul_apply]
  exact σ.isQuotientCoveringMap_proj.fiberEquivGroup_smul_self (s.fiberPoint ⟨y, y.property.1⟩)

/-- Freeness gives uniqueness of the integer unit relating two branches. -/
theorem transition_unique (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V))
    (g : ℤˣ) (hg : σ.involutive.toPermHom g (s ⟨y, y.property.1⟩) = t ⟨y, y.property.2⟩) :
    g = s.transition t y := by
  let := σ.mulAction
  rw [← σ.smul_apply] at hg
  exact ((σ.isQuotientCoveringMap_proj.fiberEquivGroup_eq_iff
    (s.fiberPoint ⟨y, y.property.1⟩) (t.fiberPoint ⟨y, y.property.2⟩) g).2 hg.symm).symm

open Classical in
/-- Sheet changes are identity precisely on the coincidence set. -/
theorem transition_apply (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    s.transition t y = if s ⟨y, y.property.1⟩ = t ⟨y, y.property.2⟩ then 1 else -1 := by
  split_ifs with h
  · exact (s.transition_unique t y 1 (by simpa using h)).symm
  · exact (s.transition_unique t y (-1) (by
      simpa [Function.Involutive.toPermHom_apply] using s.exchange t y h)).symm

/-- Sheet changes compose on the full triple overlap, without connectedness assumptions. -/
theorem transition_comp (s : σ.LocalBranch U) (t : σ.LocalBranch V)
    (r : σ.LocalBranch W) (y : ↥((U ∩ V) ∩ W)) :
    s.transition r ⟨y, y.property.1.1, y.property.2⟩ =
      t.transition r ⟨y, y.property.1.2, y.property.2⟩ * s.transition t ⟨y, y.property.1⟩ := by
  symm
  apply s.transition_unique r ⟨y, y.property.1.1, y.property.2⟩
  rw [map_mul, Equiv.Perm.mul_apply, s.transition_act t ⟨y, y.property.1⟩]
  exact t.transition_act r ⟨y, y.property.1.2, y.property.2⟩

/-- The complex sign of a sheet change on the actual overlap. -/
def sign (s : σ.LocalBranch U) (t : σ.LocalBranch V) : LocallyConstant ↥(U ∩ V) ℂ :=
  LocallyConstant.map (fun g : ℤˣ ↦ ((g : ℤ) : ℂ)) (s.transition t)

open Classical in
/-- Coincident branches have sign one; exchanged branches have sign minus one. -/
theorem sign_apply (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    s.sign t y = if s ⟨y, y.property.1⟩ = t ⟨y, y.property.2⟩ then 1 else -1 := by
  classical
  simp only [sign, LocallyConstant.map_apply, Function.comp_apply, transition_apply]
  split_ifs <;> simp

/-- Every transition sign has square one. -/
@[simp]
theorem sign_sq (s : σ.LocalBranch U) (t : σ.LocalBranch V) (y : ↥(U ∩ V)) :
    (s.sign t y) ^ 2 = 1 :=
  Int.cast_units_sq (R := ℂ) (s.transition t y)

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
  exact Ne.symm (σ.ne_self (s ⟨y, y.property.1⟩))

end LocalBranch

variable [T2Space M] [LocallyCompactSpace M]

/-- The quotient uses the existing quotient charts. -/
@[instance_reducible]
instance chartedSpace : ChartedSpace H σ.Quotient := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) n
  let := σ.isCancelSMul
  exact MulAction.instChartedSpaceQuotient (G := ℤˣ) (M := M)

/-- The existing quotient charts form a `C^n` manifold. -/
instance isManifold [IsManifold I n M] : IsManifold I n σ.Quotient := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) n
  let := σ.isCancelSMul
  infer_instance

/-- The native projection is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_proj [IsManifold I n M] : IsLocalDiffeomorph I I n σ.proj := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) n
  let := σ.isCancelSMul
  exact TauCeti.isLocalDiffeomorph_quotientMk (I := I) (G := ℤˣ) (M := M)

variable {σ} {U : Set σ.Quotient}

/-- Every continuous branch of the quotient projection is `C^n` on its domain. -/
theorem LocalBranch.contMDiffOn [IsManifold I n M] (s : σ.LocalBranch U) :
    ContMDiffOn I I n s.extend U := by
  have hcomp : ContMDiffOn I I n (σ.proj ∘ s.extend) U :=
    contMDiffOn_id.congr fun y hy ↦ by simpa only [Function.comp_apply, id_eq, s.extend_apply hy] using s.proj_eq ⟨y, hy⟩
  exact (σ.isLocalDiffeomorph_proj.isLocalDiffeomorphOn univ |>.comp_contMDiffOn_iff
    (fun _ _ ↦ mem_univ _) s.continuousOn_extend).1 hcomp

variable (σ)

/-- Two local branches marked by the two points above a specified center. -/
structure MarkedBranches (x : M) where
  /-- The common open neighborhood of the projected center. -/
  base : TopologicalSpace.Opens σ.Quotient
  /-- The projected center belongs to the common base set. -/
  mem_base : σ.proj x ∈ base
  /-- The branch marked by the chosen point. -/
  first : σ.LocalBranch (base : Set σ.Quotient)
  /-- The branch marked by the image of the chosen point under the involution. -/
  second : σ.LocalBranch (base : Set σ.Quotient)
  /-- The first branch is `C^n` on the entire common base set. -/
  contMDiffOn_first : ContMDiffOn I I n first.extend (base : Set σ.Quotient)
  /-- The second branch is `C^n` on the entire common base set. -/
  contMDiffOn_second : ContMDiffOn I I n second.extend (base : Set σ.Quotient)
  /-- The first branch has the prescribed value at the center. -/
  first_center : first ⟨σ.proj x, mem_base⟩ = x
  /-- The second branch has the other prescribed value at the center. -/
  second_center : second ⟨σ.proj x, mem_base⟩ = σ.map x
  /-- The involution exchanges the branches throughout the common base set. -/
  exchange : ∀ y, σ.map (first y) = second y
  /-- The involution exchanges the branches in the reverse direction. -/
  exchange_back : ∀ y, σ.map (second y) = first y
  /-- The images of the two branches over their common base set are disjoint. -/
  disjoint : Disjoint (range first) (range second)
  /-- Every fiber over the common base set consists of the two marked points. -/
  fiber : ∀ (y : ↥(base : Set σ.Quotient)) z, σ.proj z = y ↔ z = first y ∨ z = second y

variable {σ} in
/-- The two marked branches have sign minus one throughout their common open neighborhood. -/
@[simp]
theorem MarkedBranches.sign_second {x : M} (m : σ.MarkedBranches x)
    (y : ↥((m.base : Set σ.Quotient) ∩ (m.base : Set σ.Quotient))) :
    m.first.sign m.second y = -1 := by
  rw [LocalBranch.sign_apply, ite_eq_right]
  intro h
  exact σ.ne_self (m.first ⟨y, y.property.1⟩) ((m.exchange ⟨y, y.property.1⟩).trans h.symm)

private theorem nonemptyMarkedBranches [IsManifold I n M] (x : M) :
    Nonempty (σ.MarkedBranches x) := by
  let := σ.mulAction
  obtain ⟨t, hcenter, hmark, _⟩ :=
    σ.isQuotientCoveringMap_proj.isCoveringMap.exists_trivialization_contMDiffOn_symm
      σ.isLocalDiffeomorph_proj (mem_range_self x)
  let a : σ.proj ⁻¹' {σ.proj x} := ⟨x, rfl⟩
  let s : σ.LocalBranch t.baseSet :=
    ⟨fun y ↦ t.toOpenPartialHomeomorph.symm (y, a),
      continuousOn_iff_continuous_domRestrict.mp t.continuousOn_symm_prodMk_left,
      fun y ↦ t.proj_symm_apply' y.property⟩
  have hne (y : ↥(t.baseSet ∩ t.baseSet)) :
      s ⟨y, y.property.1⟩ ≠ s.flip ⟨y, y.property.2⟩ := (σ.ne_self _).symm
  exact ⟨{
    base := ⟨t.baseSet, t.open_baseSet⟩
    mem_base := hcenter
    first := s
    second := s.flip
    contMDiffOn_first := s.contMDiffOn
    contMDiffOn_second := s.flip.contMDiffOn
    first_center := hmark a
    second_center := congrArg σ.map (hmark a)
    exchange := fun _ ↦ rfl
    exchange_back := fun y ↦ σ.involutive (s y)
    disjoint := s.disjoint_range s.flip hne
    fiber := fun y z ↦ s.fiber_eq_or s.flip ⟨y, y.property, y.property⟩ (hne _) z }⟩

/-- The centered covering trivialization gives two `C^n` branches over one open neighborhood. -/
def markedBranches [IsManifold I n M] (x : M) : σ.MarkedBranches x :=
  Classical.choice (σ.nonemptyMarkedBranches x)

/-- A local branch on the actual source of a chart of the native quotient atlas. -/
def chartBranch {e : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) : σ.LocalBranch e.source := by
  let := σ.mulAction
  let := σ.contMDiffConstSMul
  let := ContMDiffConstSMul.continuousConstSMul (I := I) (Γ := ℤˣ) (M := M) n
  let := σ.isCancelSMul
  let h := TauCeti.exists_trans_eq_of_mem_atlas_quotient (G := ℤˣ) (H := H) (M := M) he
  let s := Classical.choose h
  have hs := Classical.choose_spec (Classical.choose_spec h)
  have hsource : e.source ⊆ s.source := by
    intro y hy
    rw [← hs.1] at hy
    exact hy.1
  exact ⟨fun y ↦ s y, continuousOn_iff_continuous_domRestrict.mp (s.continuousOn.mono hsource),
    fun y ↦ hs.2 y (hsource y.property)⟩

/-- Branches on native quotient charts are `C^n` on their entire chart domain. -/
theorem contMDiffOn_chartBranch [IsManifold I n M] {e : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) : ContMDiffOn I I n (σ.chartBranch he).extend e.source :=
  (σ.chartBranch he).contMDiffOn

/-- The locally constant complex sign on the actual domains of two quotient charts. -/
def chartSign {e f : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) (hf : f ∈ atlas H σ.Quotient) :
    LocallyConstant ↥(e.source ∩ f.source) ℂ :=
  (σ.chartBranch he).sign (σ.chartBranch hf)

/-- Evaluate the chart sign using the two chosen chart branches. -/
theorem chartSign_apply {e f : OpenPartialHomeomorph σ.Quotient H}
    (he : e ∈ atlas H σ.Quotient) (hf : f ∈ atlas H σ.Quotient)
    (y : ↥(e.source ∩ f.source)) :
    σ.chartSign he hf y = (σ.chartBranch he).sign (σ.chartBranch hf) y := by
  unfold chartSign
  rfl

/-- Signs on actual native chart domains have square one. -/
@[simp]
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

/-- The analytic involution exchanging the two copies of the complex two-plane. -/
def involution : FreeInvolution (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 0 → ℂ))
    ((Fin 2 → ℂ) × Fin 2) ω where
  map := (Diffeomorph.refl 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ω).prodCongr
    (Diffeomorph.ofDiscreteTopology 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ, Fin 0 → ℂ) ω
      (Equiv.swap (0 : Fin 2) 1))
  involutive := by
    rintro ⟨z, i⟩
    simp [Diffeomorph.coe_prodCongr]
  ne_self := by
    rintro ⟨z, i⟩ h
    have hi := congrArg Prod.snd h
    simp only [Diffeomorph.coe_prodCongr, Diffeomorph.coe_ofDiscreteTopology,
      Diffeomorph.coe_refl, Prod.map_apply, id_eq] at hi
    fin_cases i <;> simp at hi

/-- The nontrivial action sends the zero label to the one label. -/
@[simp]
theorem map_zero (z : Fin 2 → ℂ) : involution.map (z, 0) = (z, 1) := by
  simp [involution, Diffeomorph.coe_prodCongr]

/-- The nontrivial action sends the one label to the zero label. -/
@[simp]
theorem map_one (z : Fin 2 → ℂ) : involution.map (z, 1) = (z, 0) := by
  simp [involution, Diffeomorph.coe_prodCongr]

/-- Both labels give the same point of the native analytic quotient. -/
theorem proj_zero_eq_proj_one (z : Fin 2 → ℂ) : involution.proj (z, 0) = involution.proj (z, 1) := by
  apply (involution.proj_eq_iff _ _).2
  right
  exact (map_zero z).symm

/-- At either label the first centered branch takes its specified value. -/
theorem first_center (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.first ⟨involution.proj (z, i), m.mem_base⟩ = (z, i) :=
  (involution.markedBranches (z, i)).first_center

/-- At either label the second centered branch takes the other label. -/
theorem second_center (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.second ⟨involution.proj (z, i), m.mem_base⟩ = (z, Equiv.swap 0 1 i) := by
  dsimp only
  rw [(involution.markedBranches (z, i)).second_center]
  simp [involution, Diffeomorph.coe_prodCongr]

/-- The sign of the marked first branch with itself is one at both labels. -/
theorem sign_first (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.first.sign m.first ⟨involution.proj (z, i), m.mem_base, m.mem_base⟩ = 1 := by
  exact LocalBranch.sign_self _ _

/-- The sign of the two different marked branches is minus one at both labels. -/
theorem sign_second (z : Fin 2 → ℂ) (i : Fin 2) :
    let m := involution.markedBranches (z, i)
    m.first.sign m.second ⟨involution.proj (z, i), m.mem_base, m.mem_base⟩ = -1 := by
  exact (involution.markedBranches (z, i)).sign_second _

end ComplexPlaneSwap

end FreeInvolution

end TauCeti
