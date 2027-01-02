/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Transition
public import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import Mathlib.LinearAlgebra.Countable
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.GroupTower
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# The global Weil group

Let `K` be a number field with separable closure `Kˢ`. The global Weil group `W_K` is the inverse
limit of the relative Weil groups `W_{L/K}` over the finite Galois extensions `L/K` in `Kˢ`. It is a
locally compact Hausdorff group with a continuous homomorphism `W_K → Gal(Kˢ/K)`, whose range is
dense.

The transition maps `W_{M/K} → W_{L/K}` are determined only up to conjugation by an element of
`C_L`, and they are compatible only up to such conjugations. But a number field has countably many
finite extensions, so `Kˢ` is the union of a sequence `K₀ ⊆ K₁ ⊆ ⋯` of finite Galois extensions of
`K`, and along such a sequence the transition maps between consecutive terms form an inverse system.
Its limit is the definition of `W_K` used here. The sequence is a choice, and the API does not
mention it. For every finite Galois extension `L/K` with an embedding `ι : L → Kˢ` there is a map
`W_K → W_{L/K}`, which is an open quotient map with compact kernel, and these maps are compatible
with the transition maps up to conjugation by `C_L`. Every neighbourhood of `1` in `W_K` contains
the kernel of one of these maps, and `W_K` has the universal property of the limit for families of
homomorphisms to the `W_{L/K}` that are compatible up to conjugation by the `C_L`. So the choice of
the sequence does not matter.

## Main definitions

* `TauCeti.ClassFieldTheory.GlobalWeilGroup K`: the global Weil group `W_K`.
* `TauCeti.ClassFieldTheory.globalWeilToAbsolute K`: the continuous homomorphism from `W_K` to the
  absolute Galois group of `K`, as the Galois group of the separable closure `Kˢ`.
* `TauCeti.ClassFieldTheory.globalWeilToAbsoluteGaloisGroup K`: the same homomorphism, with values
  in the Galois group of the algebraic closure.
* `AlgHom.globalWeilToRelative ι`: the continuous homomorphism `W_K → W_{L/K}` for a finite Galois
  extension `L/K` with an embedding `ι : L → Kˢ`.

## Main results

* `TauCeti.ClassFieldTheory.denseRange_globalWeilToAbsolute`,
  `TauCeti.ClassFieldTheory.denseRange_globalWeilToAbsoluteGaloisGroup`: `W_K` has dense image in
  the absolute Galois group.
* `AlgHom.rightHom_globalWeilToRelative`: the maps from `W_K` to `W_{L/K}` and to the absolute
  Galois group are compatible.
* `AlgHom.isOpenQuotientMap_globalWeilToRelative`, `AlgHom.isProperMap_globalWeilToRelative`:
  `W_K → W_{L/K}` is an open quotient map with compact kernel.
* `AlgHom.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative`: compatibility with the
  transition maps.
* `AlgHom.exists_globalWeilToRelative_eq_conj`: the maps `W_K → W_{L/K}` for different embeddings of
  `L` in `Kˢ` differ by an inner automorphism.
* `AlgHom.ker_globalWeilToRelative_le_comp`: the kernel of `W_K → W_{M/K}` is contained in that of
  `W_K → W_{L/K}` if `L` embeds into `M`.
* `TauCeti.ClassFieldTheory.exists_ker_globalWeilToRelative_subset`: every neighbourhood of `1` in
  `W_K` contains the kernel of some `W_K → W_{L/K}`.
* `TauCeti.ClassFieldTheory.exists_comp_globalWeilToRelative_eq`: a continuous homomorphism from
  `W_K` whose image has no small subgroups, for instance a finite image in a T₁ group
  or a finite-dimensional complex representation, factors through some `W_{L/K}`.
* `TauCeti.ClassFieldTheory.globalWeilToAbsolute_eq_iff`: the image of `w ∈ W_K` in the absolute
  Galois group is determined by the images of `w` in the relative Weil groups.
* `TauCeti.ClassFieldTheory.exists_forall_isKerConj_globalWeilToRelative`,
  `TauCeti.ClassFieldTheory.exists_eq_conj_of_forall_isKerConj_globalWeilToRelative`: the universal
  property of `W_K`, existence and uniqueness up to conjugation.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open Filter NumberField TauCeti.GlobalNumberFields Topology

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-! ### The definition -/

private theorem exists_weilField : ∃ F : ℕ →o FiniteGaloisIntermediateField K (SeparableClosure K),
    ⨆ n, (F n : IntermediateField K (SeparableClosure K)) = ⊤ :=
  have : Countable K := .of_moduleFinite (R := ℚ)
  FiniteGaloisIntermediateField.exists_orderHom_iSup_eq_top K (SeparableClosure K)

/-- An increasing sequence of finite Galois extensions of `K` with union `Kˢ`. -/
private def weilField : ℕ →o FiniteGaloisIntermediateField K (SeparableClosure K) :=
  (exists_weilField K).choose

private theorem iSup_weilField :
    ⨆ n, (weilField K n : IntermediateField K (SeparableClosure K)) = ⊤ :=
  (exists_weilField K).choose_spec

private theorem monotone_weilField :
    Monotone fun n ↦ (weilField K n : IntermediateField K (SeparableClosure K)) :=
  fun _ _ h ↦ (weilField K).monotone h

private theorem exists_le_weilField (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] : ∃ n, L ≤ (weilField K n).toIntermediateField :=
  IntermediateField.exists_le_of_le_iSup_of_directed (monotone_weilField K).directed_le
    (by rw [iSup_weilField]; exact le_top)

/-- The inclusions between the terms of the sequence `weilField K`. -/
private abbrev weilInclusion {m n : ℕ} (h : m ≤ n) : weilField K m →ₐ[K] weilField K n :=
  IntermediateField.inclusion (monotone_weilField K h)

/-- The tower of the relative Weil groups along the sequence `weilField K`. -/
private def weilTower : GroupTower fun n ↦ RelativeGlobalWeilGroup K (weilField K n) :=
  fun n ↦ ((weilInclusion K n.le_succ).relativeGlobalWeilTransition : _ →* _)

private theorem weilTower_apply (n : ℕ) (w : RelativeGlobalWeilGroup K (weilField K (n + 1))) :
    weilTower K n w = (weilInclusion K n.le_succ).relativeGlobalWeilTransition w :=
  rfl

private theorem isOpenQuotientMap_weilTower (n : ℕ) : IsOpenQuotientMap (weilTower K n) :=
  (weilInclusion K n.le_succ).isOpenQuotientMap_relativeGlobalWeilTransition

private theorem isProperMap_weilTower (n : ℕ) : IsProperMap (weilTower K n) :=
  (weilInclusion K n.le_succ).isProperMap_relativeGlobalWeilTransition

/-- The **global Weil group** `W_K` of a number field `K`: the inverse limit of the relative Weil
groups `W_{L/K}` over the finite Galois extensions `L/K` in the separable closure of `K`. It is
constructed along a sequence of such extensions with union `Kˢ`, and
`AlgHom.globalWeilToRelative` gives its map to every `W_{L/K}`. -/
def GlobalWeilGroup : Type := (weilTower K).lim

@[no_expose]
instance : Group (GlobalWeilGroup K) := inferInstanceAs (Group (weilTower K).lim)

/-- The topology of the global Weil group is the inverse limit topology. -/
@[no_expose]
instance : TopologicalSpace (GlobalWeilGroup K) :=
  inferInstanceAs (TopologicalSpace (weilTower K).lim)

instance : IsTopologicalGroup (GlobalWeilGroup K) :=
  inferInstanceAs (IsTopologicalGroup (weilTower K).lim)

instance : T2Space (GlobalWeilGroup K) := inferInstanceAs (T2Space (weilTower K).lim)

instance : LocallyCompactSpace (GlobalWeilGroup K) :=
  (weilTower K).locallyCompactSpace_lim (isProperMap_weilTower K) 0

/-! ### The map to the absolute Galois group -/

/-- The projections `W_{Kₙ/K} → Gal(Kₙ/K)`, as a morphism of towers. -/
private def weilTowerHom : GroupTower.Hom (weilTower K)
    (IntermediateField.galoisGroupTower _ (monotone_weilField K)) where
  app n := (relativeGlobalWeilExtension K (weilField K n)).rightHom
  comm n w := by
    rw [IntermediateField.galoisGroupTower_def, weilTower_apply]
    exact ((weilInclusion K n.le_succ).rightHom_relativeGlobalWeilTransition w).symm

private theorem weilTowerHom_app (n : ℕ) :
    (weilTowerHom K).app n = (relativeGlobalWeilExtension K (weilField K n)).rightHom :=
  rfl

private theorem continuous_weilTowerHom (n : ℕ) : Continuous ((weilTowerHom K).app n) :=
  (isOpenQuotientMap_rightHom_relativeGlobalWeilExtension K (weilField K n)).continuous

/-- The continuous homomorphism `W_K → Gal(Kˢ/K)` from the global Weil group to the absolute Galois
group. -/
def globalWeilToAbsolute : GlobalWeilGroup K →ₜ* AbsoluteGaloisGroup K :=
  (weilTowerHom K).limToGaloisGroup (continuous_weilTowerHom K) (iSup_weilField K)

/-- **The global Weil group has dense image in the absolute Galois group.** -/
theorem denseRange_globalWeilToAbsolute : DenseRange (globalWeilToAbsolute K) :=
  (weilTowerHom K).denseRange_limToGaloisGroup _ _
    (fun n ↦ (isOpenQuotientMap_weilTower K n).surjective)
    fun n ↦ (relativeGlobalWeilExtension K (weilField K n)).rightHom_surjective.denseRange

/-- **The homomorphism from the global Weil group to the absolute Galois group** `Gal(Kᵃˡᵍ/K)`. It
is `TauCeti.ClassFieldTheory.globalWeilToAbsolute`, followed by the isomorphism from
`Gal(Kˢ/K)`. -/
def globalWeilToAbsoluteGaloisGroup : GlobalWeilGroup K →ₜ* Field.absoluteGaloisGroup K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.toContinuousMonoidHom.comp (globalWeilToAbsolute K)

variable {K} in
theorem globalWeilToAbsoluteGaloisGroup_apply (w : GlobalWeilGroup K) :
    globalWeilToAbsoluteGaloisGroup K w =
      (absoluteGaloisGroupRestrictEquiv K).symm (globalWeilToAbsolute K w) :=
  (rfl)

variable {K} in
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup (w : GlobalWeilGroup K) :
    absoluteGaloisGroupRestrictEquiv K (globalWeilToAbsoluteGaloisGroup K w) =
      globalWeilToAbsolute K w :=
  (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _

/-- **The global Weil group has dense image in `Gal(Kᵃˡᵍ/K)`.** -/
theorem denseRange_globalWeilToAbsoluteGaloisGroup :
    DenseRange (globalWeilToAbsoluteGaloisGroup K) := by
  have h : ⇑(globalWeilToAbsoluteGaloisGroup K) =
      (absoluteGaloisGroupRestrictEquiv K).symm ∘ globalWeilToAbsolute K :=
    funext globalWeilToAbsoluteGaloisGroup_apply
  rw [h]
  exact (absoluteGaloisGroupRestrictEquiv K).symm.surjective.denseRange.comp
    (denseRange_globalWeilToAbsolute K) (absoluteGaloisGroupRestrictEquiv K).symm.continuous

/-! ### The maps to the relative Weil groups -/

/-- The composite transition maps of the tower are the transition maps along the inclusions, up to
conjugation. -/
private theorem isKerConj_transitionOfLE {m n : ℕ} (h : m ≤ n) :
    (relativeGlobalWeilExtension K (weilField K m)).IsKerConj ((weilTower K).transitionOfLE h)
      (weilInclusion K h).relativeGlobalWeilTransition := by
  induction n, h using Nat.le_induction with
  | base =>
    have h : weilInclusion K (le_refl m) = AlgHom.id K _ := IntermediateField.inclusion_self
    rw [GroupTower.transitionOfLE_refl, h]
    exact (AlgHom.isKerConj_relativeGlobalWeilTransition_id K _).symm
  | succ n h ih =>
    have hcomp : (weilInclusion K n.le_succ).comp (weilInclusion K h) =
        weilInclusion K (h.trans n.le_succ) :=
      AlgHom.ext fun x ↦ IntermediateField.inclusion_inclusion (monotone_weilField K h)
        (monotone_weilField K n.le_succ) x
    rw [GroupTower.transitionOfLE_succ_right _ h, ← hcomp]
    -- `weilTower K n` is the transition map along `weilInclusion K n.le_succ` (`weilTower_apply`).
    exact (ih.comp (weilTower K n)).trans <|
      (weilInclusion K h).isKerConj_relativeGlobalWeilTransition_comp (weilInclusion K n.le_succ)

/-- The projections of the limit, as homomorphisms from the global Weil group. By definition
`GlobalWeilGroup K` is the limit of `weilTower K`, so the general results on limits of towers apply
to these projections as they stand. -/
private def weilProj (n : ℕ) :
    GlobalWeilGroup K →ₜ* RelativeGlobalWeilGroup K (weilField K n) :=
  ⟨(weilTower K).proj n, (weilTower K).continuous_proj n⟩

private theorem weilProj_apply (n : ℕ) (w : GlobalWeilGroup K) :
    weilProj K n w = (weilTower K).proj n w :=
  rfl

section Relative

variable {K} {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

variable (K) in
private theorem isOpenQuotientMap_weilProj (n : ℕ) : IsOpenQuotientMap (weilProj K n) :=
  (weilTower K).isOpenQuotientMap_proj (isOpenQuotientMap_weilTower K) n

variable (K) in
private theorem isProperMap_weilProj (n : ℕ) : IsProperMap (weilProj K n) :=
  (weilTower K).isProperMap_proj (isProperMap_weilTower K) n

private theorem weilProj_ext {w w' : GlobalWeilGroup K}
    (h : ∀ n, weilProj K n w = weilProj K n w') : w = w' :=
  (weilTower K).lim_ext h

omit [IsGalois K L] in
private theorem exists_algHom_weilField (ι : L →ₐ[K] SeparableClosure K) :
    ∃ (n : ℕ) (j : L →ₐ[K] weilField K n),
      (weilField K n : IntermediateField K (SeparableClosure K)).val.comp j = ι := by
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨n, hn⟩ := exists_le_weilField K ι.fieldRange
  exact ⟨n, (IntermediateField.inclusion hn).comp ι.equivFieldRange.toAlgHom,
    AlgHom.ext fun _ ↦ rfl⟩

/-- Two terms of the sequence `weilField K` that contain `L` give the same map from `W_K` to
`W_{L/K}`, up to conjugation. -/
private theorem isKerConj_weilProj {m n : ℕ} (j : L →ₐ[K] weilField K m) (k : L →ₐ[K] weilField K n)
    (h : (weilField K m : IntermediateField K (SeparableClosure K)).val.comp j =
      (weilField K n : IntermediateField K (SeparableClosure K)).val.comp k) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w : GlobalWeilGroup K ↦ j.relativeGlobalWeilTransition (weilProj K m w))
      fun w ↦ k.relativeGlobalWeilTransition (weilProj K n w) := by
  -- Both are the map through a common larger term.
  have key {m N : ℕ} (hmN : m ≤ N) (j : L →ₐ[K] weilField K m) :
      (relativeGlobalWeilExtension K L).IsKerConj
        (fun w : GlobalWeilGroup K ↦ j.relativeGlobalWeilTransition (weilProj K m w))
        fun w ↦ ((weilInclusion K hmN).comp j).relativeGlobalWeilTransition (weilProj K N w) := by
    have h (w : GlobalWeilGroup K) :
        (weilTower K).transitionOfLE hmN (weilProj K N w) = weilProj K m w :=
      (congrArg _ ((weilProj_apply K N w).trans ((weilTower K).proj_apply N w))).trans <|
        ((weilTower K).transitionOfLE_coe hmN w).trans
          ((weilProj_apply K m w).trans ((weilTower K).proj_apply m w)).symm
    simp only [← h]
    exact (((isKerConj_transitionOfLE K hmN).relativeGlobalWeilTransition j).trans
      (j.isKerConj_relativeGlobalWeilTransition_comp (weilInclusion K hmN))).comp (weilProj K N)
  have hjk : (weilInclusion K (le_max_left m n)).comp j =
      (weilInclusion K (le_max_right m n)).comp k :=
    AlgHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun h x)
  exact (key (le_max_left m n) j).trans (hjk ▸ (key (le_max_right m n) k).symm)

/-- **The map `W_K → W_{L/K}`** from the global Weil group to the relative Weil group of a finite
Galois extension `L/K`, for an embedding `ι : L → Kˢ`. It is a choice within its conjugacy class
under `C_L`, as are the transition maps between the relative Weil groups. -/
def _root_.AlgHom.globalWeilToRelative (ι : L →ₐ[K] SeparableClosure K) :
    GlobalWeilGroup K →ₜ* RelativeGlobalWeilGroup K L :=
  (exists_algHom_weilField ι).choose_spec.choose.relativeGlobalWeilTransition.comp (weilProj K _)

private theorem isKerConj_globalWeilToRelative (ι : L →ₐ[K] SeparableClosure K) {n : ℕ}
    (j : L →ₐ[K] weilField K n)
    (hj : (weilField K n : IntermediateField K (SeparableClosure K)).val.comp j = ι) :
    (relativeGlobalWeilExtension K L).IsKerConj ι.globalWeilToRelative
      fun w ↦ j.relativeGlobalWeilTransition (weilProj K n w) :=
  isKerConj_weilProj _ j ((exists_algHom_weilField ι).choose_spec.choose_spec.trans hj.symm)

/-- For the terms of the sequence `weilField K`, the map to the relative Weil group is the
projection of the limit, up to conjugation. -/
private theorem isKerConj_globalWeilToRelative_val (n : ℕ) :
    (relativeGlobalWeilExtension K (weilField K n)).IsKerConj
      (weilField K n : IntermediateField K (SeparableClosure K)).val.globalWeilToRelative
      (weilProj K n) :=
  (isKerConj_globalWeilToRelative _ (AlgHom.id K _) (AlgHom.comp_id _)).trans
    ((AlgHom.isKerConj_relativeGlobalWeilTransition_id K _).comp (weilProj K n))

private theorem rightHom_weilProj (n : ℕ) (w : GlobalWeilGroup K) :
    (relativeGlobalWeilExtension K (weilField K n)).rightHom (weilProj K n w) =
      (weilField K n : IntermediateField K (SeparableClosure K)).val.restrictNormalHom
        (globalWeilToAbsolute K w) := by
  -- `globalWeilToAbsolute K` is by definition the homomorphism `limToGaloisGroup` of the tower.
  have h : AlgEquiv.restrictNormalHom (weilField K n) (globalWeilToAbsolute K w) = _ :=
    (weilTowerHom K).restrictNormalHom_limToGaloisGroup (continuous_weilTowerHom K)
      (iSup_weilField K) w n
  rw [IntermediateField.restrictNormalHom_val, h, weilTowerHom_app]
  exact congrArg _ ((weilProj_apply K n w).trans ((weilTower K).proj_apply n w))

variable (K) in
private theorem globalWeilToAbsolute_eq_one_iff_forall_weilProj (w : GlobalWeilGroup K) :
    globalWeilToAbsolute K w = 1 ↔
      ∀ n, (relativeGlobalWeilExtension K (weilField K n)).rightHom (weilProj K n w) = 1 := by
  -- `globalWeilToAbsolute K` is by definition the homomorphism `limToGaloisGroup` of the tower.
  have h : globalWeilToAbsolute K w = 1 ↔ _ :=
    (weilTowerHom K).mem_ker_limToGaloisGroup_iff (continuous_weilTowerHom K) (iSup_weilField K)
  simp only [h, weilTowerHom_app, weilProj_apply, MonoidHom.mem_ker]

variable (ι : L →ₐ[K] SeparableClosure K)

/-- The map `W_K → W_{L/K}` lies over the restriction `Gal(Kˢ/K) → Gal(L/K)` along `ι`. -/
@[simp]
theorem _root_.AlgHom.rightHom_globalWeilToRelative (w : GlobalWeilGroup K) :
    (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative w) =
      ι.restrictNormalHom (globalWeilToAbsolute K w) := by
  have h := (exists_algHom_weilField ι).choose_spec.choose_spec
  rw [AlgHom.globalWeilToRelative, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    AlgHom.rightHom_relativeGlobalWeilTransition, rightHom_weilProj,
    AlgHom.restrictNormalHom_restrictNormalHom, h]

/-- **The map `W_K → W_{L/K}` is an open quotient map.** In particular it is surjective. -/
theorem _root_.AlgHom.isOpenQuotientMap_globalWeilToRelative :
    IsOpenQuotientMap ι.globalWeilToRelative :=
  (AlgHom.isOpenQuotientMap_relativeGlobalWeilTransition _).comp
    (isOpenQuotientMap_weilProj K _)

/-- **The map `W_K → W_{L/K}` is a proper map.** In particular its kernel is compact. -/
theorem _root_.AlgHom.isProperMap_globalWeilToRelative : IsProperMap ι.globalWeilToRelative :=
  (AlgHom.isProperMap_relativeGlobalWeilTransition _).comp
    (isProperMap_weilProj K _)

/-- **The maps from the global Weil group are compatible with the transition maps**
`W_{M/K} → W_{L/K}`, up to conjugation by an element of `C_L`. -/
theorem _root_.AlgHom.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative {M : Type}
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K)
    (j : L →ₐ[K] M) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ j.relativeGlobalWeilTransition (ι.globalWeilToRelative w))
      (ι.comp j).globalWeilToRelative := by
  obtain ⟨n, k, hk⟩ := exists_algHom_weilField ι
  exact ((isKerConj_globalWeilToRelative ι k hk).relativeGlobalWeilTransition j).trans
    (((j.isKerConj_relativeGlobalWeilTransition_comp k).comp (weilProj K n)).trans
      (isKerConj_globalWeilToRelative (ι.comp j) (k.comp j) (by rw [← hk, AlgHom.comp_assoc])).symm)

/-- For an automorphism `s` of `L` over `K`, with a lift `e` to `W_{L/K}`, the map `W_K → W_{L/K}`
for the embedding `ι ∘ s` is the map for `ι` followed by the conjugation by `e⁻¹`, up to conjugation
by an element of `C_L`. -/
theorem _root_.AlgHom.isKerConj_globalWeilToRelative_comp {e : RelativeGlobalWeilGroup K L}
    {s : Gal(L/K)} (he : (relativeGlobalWeilExtension K L).rightHom e = s) :
    (relativeGlobalWeilExtension K L).IsKerConj (ι.comp (s : L →ₐ[K] L)).globalWeilToRelative
      fun w ↦ e⁻¹ * ι.globalWeilToRelative w * e := by
  have h := (isKerConj_relativeGlobalWeilTransition_conj he).comp
    fun w ↦ e⁻¹ * ι.globalWeilToRelative w * e
  have h' (w) : e * (e⁻¹ * ι.globalWeilToRelative w * e) * e⁻¹ = ι.globalWeilToRelative w := by
    group
  simp only [h'] at h
  exact (ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative
    (s : L →ₐ[K] L)).symm.trans h

/-- **The map `W_K → W_{L/K}` does not depend on the embedding of `L` in `Kˢ`**, up to an inner
automorphism of `W_{L/K}`. -/
theorem _root_.AlgHom.exists_globalWeilToRelative_eq_conj (ι' : L →ₐ[K] SeparableClosure K) :
    ∃ x : RelativeGlobalWeilGroup K L, ∀ w,
      ι'.globalWeilToRelative w = x * ι.globalWeilToRelative w * x⁻¹ := by
  obtain ⟨s, rfl⟩ := ι.exists_comp_eq_of_normal ι'
  obtain ⟨e, he⟩ := (relativeGlobalWeilExtension K L).rightHom_surjective s
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 (ι.isKerConj_globalWeilToRelative_comp he)
  exact ⟨(relativeGlobalWeilExtension K L).inl c * e⁻¹, fun w ↦ (hc w).trans (by group)⟩

/-- The composites of the maps `W_K → W_{L/K}` with a homomorphism to a commutative monoid do not
depend on the embedding of `L` in `Kˢ`. -/
theorem _root_.AlgHom.map_globalWeilToRelative_eq {A : Type*} [CommMonoid A]
    (ι' : L →ₐ[K] SeparableClosure K) (f : RelativeGlobalWeilGroup K L →* A)
    (w : GlobalWeilGroup K) : f (ι.globalWeilToRelative w) = f (ι'.globalWeilToRelative w) := by
  obtain ⟨x, hx⟩ := ι'.exists_globalWeilToRelative_eq_conj ι
  exact isConj_iff_eq.1 (f.map_isConj (isConj_iff.2 ⟨x, (hx w).symm⟩)).symm

/-- For `L → M → Kˢ`, the kernel of `W_K → W_{M/K}` is contained in that of `W_K → W_{L/K}`. -/
theorem _root_.AlgHom.ker_globalWeilToRelative_le_comp {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M) :
    (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M).ker ≤
      ((ι.comp j).globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker := by
  intro w hw
  rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass] at hw ⊢
  rw [← (ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative j).eq_one_iff, hw, map_one]

/-- The map `W_K → W_{L/K}` of an embedding `ι : L → Kˢ` is the map of some finite Galois extension
`M` of `K` in `Kˢ` that contains the image of `ι`, followed by the transition map along `L → M`, up
to conjugation by an element of `C_L`. So statements about the finite Galois extensions of `K` in
`Kˢ` transfer to all finite Galois extensions of `K`. -/
theorem _root_.AlgHom.exists_val_comp_eq_and_globalWeilToRelative_eq_conj :
    ∃ (M : FiniteGaloisIntermediateField K (SeparableClosure K)) (i : L →ₐ[K] M)
      (c : IdeleClassGroup (𝓞 L) L), M.toIntermediateField.val.comp i = ι ∧
        ∀ w, ι.globalWeilToRelative w = (relativeGlobalWeilExtension K L).inl c *
          i.relativeGlobalWeilTransition (M.toIntermediateField.val.globalWeilToRelative w) *
            ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨n, i, hi⟩ := exists_algHom_weilField ι
  have h := (weilField K n).toIntermediateField.val
    |>.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative i
  rw [hi] at h
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 h.symm
  exact ⟨weilField K n, i, c, hi, hc⟩

end Relative

/-- The image `σ` of `w ∈ W_K` in the absolute Galois group is determined by the images of `w` in
the relative Weil groups: over each `W_{L/K}` it restricts to the image of `w` in `Gal(L/K)`. -/
theorem globalWeilToAbsolute_eq_iff {w : GlobalWeilGroup K} {σ : AbsoluteGaloisGroup K} :
    globalWeilToAbsolute K w = σ ↔
      ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        (relativeGlobalWeilExtension K L).rightHom
          (L.toIntermediateField.val.globalWeilToRelative w) =
            L.toIntermediateField.val.restrictNormalHom σ := by
  simp only [AlgHom.rightHom_globalWeilToRelative]
  refine ⟨fun h L ↦ by rw [h], fun h ↦ inv_mul_eq_one.1 <|
    eq_one_of_forall_restrictNormalHom_eq_one fun L ↦ ?_⟩
  rw [← IntermediateField.restrictNormalHom_val, map_mul, map_inv, h L, inv_mul_cancel]

/-- An element of the global Weil group has trivial image in the absolute Galois group exactly when
its image in `W_{L/K}` lies in `C_L`, for every finite Galois extension `L/K` in `Kˢ`. -/
theorem globalWeilToAbsolute_eq_one_iff {w : GlobalWeilGroup K} :
    globalWeilToAbsolute K w = 1 ↔
      ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        L.toIntermediateField.val.globalWeilToRelative w ∈
          (relativeGlobalWeilExtension K L).inl.range := by
  simp only [globalWeilToAbsolute_eq_iff, map_one, GroupExtension.range_inl_eq_ker_rightHom,
    MonoidHom.mem_ker]

private theorem mem_ker_globalWeilToRelative_iff (n : ℕ) (w : GlobalWeilGroup K) :
    (weilField K n : IntermediateField K (SeparableClosure K)).val.globalWeilToRelative w = 1 ↔
      w ∈ ((weilTower K).proj n).ker :=
  -- `weilProj K n` and `(weilTower K).proj n` have the same values (`weilProj_apply`).
  ((isKerConj_globalWeilToRelative_val n).eq_one_iff w).trans
    (MonoidHom.mem_ker (f := (weilTower K).proj n)).symm

/-- **The kernels of the maps to the relative Weil groups are arbitrarily small**: each
neighbourhood of `1` in `W_K` contains the kernel of `W_K → W_{L/K}` for some finite Galois
extension `L/K`. -/
theorem exists_ker_globalWeilToRelative_subset {s : Set (GlobalWeilGroup K)} (hs : s ∈ 𝓝 1) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ((L.toIntermediateField.val.globalWeilToRelative :
        GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker : Set (GlobalWeilGroup K)) ⊆ s := by
  obtain ⟨n, hn⟩ := ((weilTower K).eventually_ker_proj_subset hs).exists
  exact ⟨weilField K n, fun w hw ↦
    hn ((mem_ker_globalWeilToRelative_iff K n w).1 (MonoidHom.mem_ker.1 hw))⟩

/-- An element of the global Weil group is trivial if its images in the relative Weil groups
are. -/
theorem eq_one_of_forall_globalWeilToRelative_eq_one {w : GlobalWeilGroup K}
    (h : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      L.toIntermediateField.val.globalWeilToRelative w = 1) : w = 1 :=
  weilProj_ext fun n ↦
    ((mem_ker_globalWeilToRelative_iff K n w).1 (h _)).trans (map_one _).symm

/-- An element of the global Weil group is determined by its images in the relative Weil groups. -/
theorem eq_of_forall_globalWeilToRelative_eq {w w' : GlobalWeilGroup K}
    (h : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      L.toIntermediateField.val.globalWeilToRelative w =
        L.toIntermediateField.val.globalWeilToRelative w') : w = w' :=
  inv_mul_eq_one.1 <| eq_one_of_forall_globalWeilToRelative_eq_one K fun L ↦ by
    rw [map_mul, map_inv, h, inv_mul_cancel]

variable {K} in
/-- **Homomorphisms with no small subgroups in their image factor through a relative Weil group.**
This applies to continuous homomorphisms with finite image in a T₁ group, and to all continuous
homomorphisms to `GLₘ(ℂ)`. -/
theorem exists_comp_globalWeilToRelative_eq {H : Type*} [Group H] [TopologicalSpace H]
    (φ : GlobalWeilGroup K →ₜ* H)
    (hφ : HasNoSmallSubgroups (φ : GlobalWeilGroup K →* H).range) :
    ∃ (L : FiniteGaloisIntermediateField K (SeparableClosure K))
      (ψ : RelativeGlobalWeilGroup K L →ₜ* H),
      ∀ w, ψ (L.toIntermediateField.val.globalWeilToRelative w) = φ w := by
  obtain ⟨n, hn⟩ := ((weilTower K).eventually_ker_proj_le_ker φ hφ).exists
  let p : GlobalWeilGroup K →ₜ* RelativeGlobalWeilGroup K (weilField K n) :=
    (weilField K n : IntermediateField K (SeparableClosure K)).val.globalWeilToRelative
  have hp : (p : GlobalWeilGroup K →* RelativeGlobalWeilGroup K (weilField K n)).ker ≤
      (φ : GlobalWeilGroup K →* H).ker :=
    fun w hw ↦ hn ((mem_ker_globalWeilToRelative_iff K n w).1 (MonoidHom.mem_ker.1 hw))
  exact ⟨weilField K n, .liftOfIsQuotientMap p
    (AlgHom.isOpenQuotientMap_globalWeilToRelative _).isQuotientMap φ hp,
    fun w ↦ ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply p _ φ hp w⟩

/-! ### The universal property -/

/-- The image of the compact group `C_{Kₙ}¹` of idele classes of norm one in `W_{Kₙ/K}`. -/
private def weilNormOne (n : ℕ) : Subgroup (RelativeGlobalWeilGroup K (weilField K n)) :=
  (IdeleClassGroup.normOne (weilField K n)).map (relativeGlobalWeilExtension K (weilField K n)).inl

private theorem isCompact_weilNormOne (n : ℕ) :
    IsCompact (weilNormOne K n : Set (RelativeGlobalWeilGroup K (weilField K n))) :=
  (IdeleClassGroup.isCompact_normOne (weilField K n)).image
    (isOpenEmbedding_inl_relativeGlobalWeilExtension K (weilField K n)).continuous

private theorem weilNormOne_succ_le (n : ℕ) :
    weilNormOne K (n + 1) ≤ (weilNormOne K n).comap (weilTower K n) := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨d, hd, h⟩ := (weilInclusion K n.le_succ).exists_relativeGlobalWeilTransition_inl_eq c
  rw [Subgroup.mem_comap, weilTower_apply, h]
  exact ⟨d, IdeleClassGroup.mem_normOne_iff.2 (hd.trans (IdeleClassGroup.mem_normOne_iff.1 hc)),
    rfl⟩

variable {K}

private theorem exists_mem_weilNormOne_of_isKerConj {X : Type*} {n : ℕ}
    {f g : X → RelativeGlobalWeilGroup K (weilField K n)}
    (h : (relativeGlobalWeilExtension K (weilField K n)).IsKerConj f g) :
    ∃ a ∈ weilNormOne K n, ∀ x, f x = a * g x * a⁻¹ := by
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 h
  obtain ⟨d, hd, hdc⟩ := exists_mem_normOne_forall_conj_inl_eq (K := K) c
  exact ⟨_, ⟨d, hd, rfl⟩, fun x ↦ (hc x).trans (hdc _).symm⟩

private theorem isKerConj_of_mem_weilNormOne {X : Type*} {n : ℕ}
    {f g : X → RelativeGlobalWeilGroup K (weilField K n)}
    (h : ∃ a ∈ weilNormOne K n, ∀ x, f x = a * g x * a⁻¹) :
    (relativeGlobalWeilExtension K (weilField K n)).IsKerConj f g := by
  obtain ⟨_, ⟨c, -, rfl⟩, hc⟩ := h
  exact GroupExtension.isKerConj_iff.2 ⟨c, hc⟩

/-- **The universal property of the global Weil group: existence.** Let `H` be a group (or monoid)
with a topology, and let `f L : H → W_{L/K}` be continuous homomorphisms, for the finite Galois
extensions `L/K` in `Kˢ`, that are compatible with the transition maps up to conjugation by the
`C_L`. Then there is a continuous homomorphism `H → W_K` that induces every `f L`, up to conjugation
by `C_L`. It is unique up to conjugation
(`exists_eq_conj_of_forall_isKerConj_globalWeilToRelative`), and its composite with
`W_K → Gal(Kˢ/K)` is determined by the `f L` (`globalWeilToAbsolute_eq_iff`). -/
theorem exists_forall_isKerConj_globalWeilToRelative {H : Type*} [Monoid H] [TopologicalSpace H]
    (f : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      H →ₜ* RelativeGlobalWeilGroup K L)
    (hf : ∀ (L M : FiniteGaloisIntermediateField K (SeparableClosure K))
      (h : L.toIntermediateField ≤ M.toIntermediateField),
      (relativeGlobalWeilExtension K L).IsKerConj
        (fun x ↦ (IntermediateField.inclusion h).relativeGlobalWeilTransition (f M x)) (f L)) :
    ∃ φ : H →ₜ* GlobalWeilGroup K, ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      (relativeGlobalWeilExtension K L).IsKerConj
        (fun x ↦ L.toIntermediateField.val.globalWeilToRelative (φ x)) (f L) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : H →ₜ* GlobalWeilGroup K, ∀ n, ∃ a ∈ weilNormOne K n, ∀ x,
      weilProj K n (φ x) = a * f (weilField K n) x * a⁻¹ :=
    (weilTower K).exists_forall_proj_eq_conj
      (fun n ↦ (isOpenQuotientMap_weilTower K n).continuous) (isCompact_weilNormOne K)
      (weilNormOne_succ_le K) (fun n ↦ f (weilField K n))
      fun n ↦ by
        simp only [weilTower_apply]
        exact exists_mem_weilNormOne_of_isKerConj (hf _ _ (monotone_weilField K n.le_succ))
  refine ⟨φ, fun L ↦ ?_⟩
  -- Every `L` lies in some term of the sequence.
  obtain ⟨n, hL⟩ := exists_le_weilField K L.toIntermediateField
  have h₁ : (relativeGlobalWeilExtension K L).IsKerConj
      (fun x ↦ L.toIntermediateField.val.globalWeilToRelative (φ x))
      fun x ↦ (IntermediateField.inclusion hL).relativeGlobalWeilTransition (weilProj K n (φ x)) :=
    (isKerConj_globalWeilToRelative _ (IntermediateField.inclusion hL)
      (AlgHom.ext fun _ ↦ rfl)).comp φ
  have h₂ := (isKerConj_of_mem_weilNormOne (hφ n)).relativeGlobalWeilTransition
    (IntermediateField.inclusion hL)
  exact h₁.trans (h₂.trans (hf L (weilField K n) hL))

/-- **The universal property of the global Weil group: uniqueness.** If two maps
`φ, ψ : X → W_K`, for instance continuous homomorphisms, have the same composites with the maps
`W_K → W_{L/K}`, up to conjugation by the `C_L`, then `ψ` is the conjugate of `φ` by an
element of the kernel of `W_K → Gal(Kˢ/K)`. -/
theorem exists_eq_conj_of_forall_isKerConj_globalWeilToRelative {X : Type*}
    {φ ψ : X → GlobalWeilGroup K}
    (h : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      (relativeGlobalWeilExtension K L).IsKerConj
        (fun x ↦ L.toIntermediateField.val.globalWeilToRelative (ψ x))
        fun x ↦ L.toIntermediateField.val.globalWeilToRelative (φ x)) :
    ∃ z : GlobalWeilGroup K, globalWeilToAbsolute K z = 1 ∧ ∀ x, ψ x = z * φ x * z⁻¹ := by
  obtain ⟨z, hz, hφψ⟩ := (weilTower K).exists_eq_conj_of_forall_proj_eq_conj
    (fun n ↦ (isOpenQuotientMap_weilTower K n).continuous) (isCompact_weilNormOne K)
    (weilNormOne_succ_le K) (φ := φ) (ψ := ψ) fun n ↦
      exists_mem_weilNormOne_of_isKerConj (K := K) <|
        ((isKerConj_globalWeilToRelative_val (K := K) n).symm.comp ψ).trans <|
          (h (weilField K n)).trans
            ((isKerConj_globalWeilToRelative_val (K := K) n).comp φ)
  refine ⟨z, (globalWeilToAbsolute_eq_one_iff_forall_weilProj K z).2 fun n ↦ ?_, hφψ⟩
  obtain ⟨c, -, hc⟩ := hz n
  exact (congrArg _ ((weilProj_apply K n z).trans hc.symm)).trans (GroupExtension.rightHom_inl _ c)

end TauCeti.ClassFieldTheory
