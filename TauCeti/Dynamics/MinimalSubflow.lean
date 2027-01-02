/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Minimal
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Module.PUnit
import Mathlib.Order.Zorn
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Flows, factor maps, and minimal subflows

This file develops the basic topological dynamics of monoid and group actions: topological flows,
topological factor maps, minimal closed invariant subsets (minimal subflows), their existence via
Zorn's lemma, preservation under factor maps, closure under subflows and arbitrary products, and
Gottschalk's syndetic return-time characterization of minimal orbit closures.

## Main definitions

* `TauCeti.IsTopologicalFactorMap`: continuous surjective equivariant map between actions of `M`.
* `TauCeti.IsTopologicalFlow`: nonempty compact Hausdorff space with jointly continuous monoid
  action.
* `TauCeti.IsMinimalSubflow`: nonempty closed `SubMulAction` with minimal restricted action.
* `TauCeti.IsLeftSyndetic`: subset covered by finitely many left translates.
* `TauCeti.circleRotationAction`: `Multiplicative ℤ`-action on `AddCircle p` by rotation.

## Main results

* `MulAction.isMinimal_subMulAction_iff_closure_orbit_eq`,
  `MulAction.isMinimal_subMulAction_iff_minimal_closed`, and
  `MulAction.disjoint_or_eq_of_isMinimal`: characterizations and disjointness of closed minimal
  `SubMulAction`s.
* `MulAction.isMinimal_iff_iUnion_smul` and `MulAction.isMinimal_iff_exists_finset_iUnion_smul`:
  open-cover characterizations of minimal group actions.
* `MulAction.exists_isMinimal_subMulAction_le`, `MulAction.exists_isMinimal_subMulAction`, and
  `TauCeti.IsTopologicalFlow.exists_isMinimalSubflow`: existence of minimal subflows via Zorn's
  lemma.
* `TauCeti.IsTopologicalFactorMap.isMinimal`, `TauCeti.IsTopologicalFactorMap.of_isMinimal`,
  `TauCeti.IsTopologicalFactorMap.exists_isMinimal_subMulAction_image_eq`, and
  `TauCeti.IsTopologicalFactorMap.continuousSMul`: preservation of minimality, automatic
  surjectivity, lifting of minimal subflows, and descent of joint continuity along factor maps.
* `TauCeti.IsTopologicalFlow.subMulAction`, `TauCeti.IsTopologicalFlow.prod`,
  `TauCeti.IsTopologicalFlow.pi`, and `TauCeti.IsTopologicalFlow.of_isTopologicalFactorMap`:
  closure of topological flows under closed invariant subsets, products, and Hausdorff factors.
* `TauCeti.isLeftSyndetic_returnSet_of_isMinimal`,
  `TauCeti.isMinimal_subMulAction_iff_forall_isLeftSyndetic`, and
  `TauCeti.exists_forall_isLeftSyndetic_returnSet`: Gottschalk's theorem and Birkhoff recurrence.
* `TauCeti.isTopologicalFlow_circleRotation`, `TauCeti.isMinimal_circleRotation_iff`, and
  `TauCeti.isMinimal_circleRotation_coe_iff`: rotation of `AddCircle p` by `a` is a
  `Multiplicative ℤ`-flow for `p > 0`, and rotation by `(α : AddCircle p)` is minimal iff
  `Irrational (α / p)`.

## References

* J. Auslander, *Minimal Flows and Their Extensions*, North-Holland Mathematics Studies 153 (1988),
  Chapter 1.
* A. S. Kechris, V. G. Pestov, and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Section 1.
-/

public section

open Set Filter Topology
open scoped Pointwise

/-! ### Minimal closed invariant subsets -/

namespace MulAction

section SubMulAction

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X]

/-- A closed `SubMulAction` is minimal iff the ambient orbit closure of each of its points equals
the whole `SubMulAction`. -/
theorem isMinimal_subMulAction_iff_closure_orbit_eq {S : SubMulAction M X}
    (hS : IsClosed (S : Set X)) :
    IsMinimal M S ↔ ∀ x ∈ S, closure (orbit M x) = (S : Set X) := by
  refine ⟨fun _ x hx ↦ Subset.antisymm
    (closure_minimal (fun _ ⟨m, hm⟩ ↦ hm ▸ S.smul_mem m hx) hS) ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · exact SubMulAction.val_image_orbit (⟨x, hx⟩ : S) ▸
      Subtype.dense_iff.1 (dense_orbit M (⟨x, hx⟩ : S))
  · rw [Subtype.dense_iff, SubMulAction.val_image_orbit, h x.val x.property]

/-- A nonempty closed `SubMulAction` contained in a minimal `SubMulAction` equals it. -/
theorem eq_of_isMinimal_of_le {S T : SubMulAction M X} [IsMinimal M S]
    (hT : IsClosed (T : Set X)) (hTS : T ≤ S) (hne : (T : Set X).Nonempty) : T = S := by
  have ht_ne : (Subtype.val ⁻¹' (T : Set X) : Set S).Nonempty :=
    let ⟨x, hx⟩ := hne; ⟨⟨x, hTS hx⟩, hx⟩
  have ht_univ : (Subtype.val ⁻¹' (T : Set X) : Set S) = univ :=
    (eq_empty_or_univ_of_smul_invariant_closed M (hT.preimage continuous_subtypeVal)
      fun m _ ⟨x, hx, hmx⟩ ↦ hmx ▸ T.smul_mem m hx).resolve_left ht_ne.ne_empty
  exact le_antisymm hTS fun x hx ↦ mem_preimage.1 (ht_univ.symm ▸ mem_univ (⟨x, hx⟩ : S))

/-- Under an action by continuous maps, a closed `SubMulAction` is minimal iff it properly contains
no nonempty closed `SubMulAction`. -/
theorem isMinimal_subMulAction_iff_minimal_closed [ContinuousConstSMul M X]
    {S : SubMulAction M X} (hS : IsClosed (S : Set X)) :
    IsMinimal M S ↔
      ∀ T : SubMulAction M X, IsClosed (T : Set X) → T ≤ S → (T : Set X).Nonempty → T = S := by
  refine ⟨fun _ T hT hTS hne ↦ eq_of_isMinimal_of_le hT hTS hne, fun hmin ↦ ?_⟩
  refine (isMinimal_iff_isClosed_smul_invariant M).2 fun t ht hinv ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · let T : SubMulAction M X :=
      { carrier := Subtype.val '' t
        smul_mem' := fun m _ ⟨x, hx, hmx⟩ ↦ hmx ▸ ⟨m • x, hinv m (smul_mem_smul_set hx), rfl⟩ }
    have hTcl : IsClosed (T : Set X) := hS.isClosedEmbedding_subtypeVal.isClosedMap t ht
    have hTS : T ≤ S := fun _ ⟨x, _, hxs⟩ ↦ hxs ▸ x.property
    have hTeq : T = S := hmin T hTcl hTS (hne.image Subtype.val)
    refine Or.inr (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, hy, hyx⟩ := (SetLike.ext_iff.1 hTeq x.val).2 x.property
    exact Subtype.ext hyx ▸ hy

/-- Distinct closed minimal `SubMulAction`s are disjoint. -/
theorem disjoint_or_eq_of_isMinimal {S₁ S₂ : SubMulAction M X}
    (h₁ : IsClosed (S₁ : Set X)) (h₂ : IsClosed (S₂ : Set X))
    [IsMinimal M S₁] [IsMinimal M S₂] :
    Disjoint (S₁ : Set X) (S₂ : Set X) ∨ S₁ = S₂ := by
  by_cases hne : ((S₁ ⊓ S₂ : SubMulAction M X) : Set X).Nonempty
  · exact Or.inr <| (eq_of_isMinimal_of_le (h₁.inter h₂) inf_le_left hne).symm.trans
      (eq_of_isMinimal_of_le (h₁.inter h₂) inf_le_right hne)
  · exact Or.inl <| Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)

end SubMulAction

section OpenCovers

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A group action is minimal iff the translates of every nonempty open set cover the space. -/
theorem isMinimal_iff_iUnion_smul :
    IsMinimal G X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (⋃ g : G, g • U) = univ := by
  refine ⟨fun _ _ hU hne ↦ hU.iUnion_smul G hne, fun h ↦ ⟨fun x ↦ dense_iff_inter_open.2 ?_⟩⟩
  intro U hU hne
  obtain ⟨g, u, hu, hgu⟩ := mem_iUnion.1 ((h U hU hne).symm ▸ mem_univ x)
  exact ⟨u, hu, g⁻¹, inv_smul_eq_iff.2 hgu.symm⟩

/-- A continuous-scalar group action on a compact space is minimal iff every nonempty open set has
finitely many translates covering the space. -/
theorem isMinimal_iff_exists_finset_iUnion_smul [CompactSpace X] [ContinuousConstSMul G X] :
    IsMinimal G X ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ I : Finset G, (⋃ g ∈ I, g • U) = univ :=
  ⟨fun _ _ hU hne ↦ let ⟨I, hI⟩ := isCompact_univ.exists_finite_cover_smul G hU hne
      ⟨I, univ_subset_iff.1 hI⟩,
    fun h ↦ isMinimal_iff_iUnion_smul.2 fun U hU hne ↦
      let ⟨_, hI⟩ := h U hU hne
      eq_univ_of_forall fun x ↦ let ⟨g, _, hgx⟩ := mem_iUnion₂.1 (hI.symm ▸ mem_univ x)
        mem_iUnion.2 ⟨g, hgx⟩⟩

end OpenCovers

/-! ### Existence of minimal subflows -/

section Existence

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X] [ContinuousConstSMul M X]

/-- **Existence of a minimal subflow inside a nonempty compact closed invariant set** (Zorn's
lemma). Every nonempty compact closed `SubMulAction` contains a nonempty closed minimal
`SubMulAction`. Neither Hausdorff separation nor group inverses are needed. -/
theorem exists_isMinimal_subMulAction_le {S : SubMulAction M X}
    (hne : (S : Set X).Nonempty) (hSc : IsCompact (S : Set X)) (hScl : IsClosed (S : Set X)) :
    ∃ K : SubMulAction M X,
      K ≤ S ∧ (K : Set X).Nonempty ∧ IsClosed (K : Set X) ∧ IsMinimal M K := by
  let P : Set (Set X) := {t | t ⊆ S ∧ t.Nonempty ∧ IsClosed t ∧ ∀ m : M, m • t ⊆ t}
  have hSmem : (S : Set X) ∈ P :=
    ⟨Subset.rfl, hne, hScl, fun m _ ⟨x, hx, hmx⟩ ↦ hmx ▸ S.smul_mem m hx⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ P, ∀ s ∈ c, lb ⊆ s := by
    intro c hcP hc hcn
    have : Nonempty c := hcn.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := fun s hs t ht ↦
      (hc.total hs ht).elim (fun h ↦ ⟨s, hs, Subset.rfl, h⟩) fun h ↦ ⟨t, ht, h, Subset.rfl⟩
    have hne' : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun s hs ↦ let ⟨_, hne, _, _⟩ := hcP hs; hne)
        (fun s hs ↦ let ⟨hsub, _, hcl, _⟩ := hcP hs; hSc.of_isClosed_subset hcl hsub)
        (fun s hs ↦ let ⟨_, _, hcl, _⟩ := hcP hs; hcl)
    have hsub : ⋂₀ c ⊆ (S : Set X) :=
      let ⟨s, hs⟩ := hcn; let ⟨hsS, _, _, _⟩ := hcP hs; (sInter_subset_of_mem hs).trans hsS
    have hcl : IsClosed (⋂₀ c) := isClosed_sInter fun s hs ↦ let ⟨_, _, h, _⟩ := hcP hs; h
    have hinv : ∀ m : M, m • ⋂₀ c ⊆ ⋂₀ c := fun m _ ⟨x, hx, hmx⟩ s hs ↦
      let ⟨_, _, _, h⟩ := hcP hs; hmx ▸ h m (smul_mem_smul_set (hx s hs))
    exact ⟨⋂₀ c, ⟨hsub, hne', hcl, hinv⟩, fun s hs ↦ sInter_subset_of_mem hs⟩
  obtain ⟨m, hmS, hm⟩ := zorn_superset_nonempty P hchain (S : Set X) hSmem
  obtain ⟨-, hmne, hmcl, hminv⟩ := hm.prop
  let K : SubMulAction M X := ⟨m, fun g _ hx ↦ hminv g (smul_mem_smul_set hx)⟩
  refine ⟨K, hmS, hmne, hmcl, (isMinimal_subMulAction_iff_minimal_closed hmcl).2 ?_⟩
  intro T hTcl hTK hTne
  have hTmem : (T : Set X) ∈ P :=
    ⟨hTK.trans hmS, hTne, hTcl, fun g _ ⟨x, hx, hgx⟩ ↦ hgx ▸ T.smul_mem g hx⟩
  exact SetLike.coe_injective (Subset.antisymm hTK (hm.le_of_le hTmem hTK))

/-- **Existence of a minimal subflow.** Every nonempty compact space equipped with a monoid action
by continuous maps contains a nonempty closed minimal `SubMulAction`. -/
theorem exists_isMinimal_subMulAction [CompactSpace X] [Nonempty X] :
    ∃ K : SubMulAction M X, (K : Set X).Nonempty ∧ IsClosed (K : Set X) ∧ IsMinimal M K :=
  let ⟨K, _, hne, hcl, hmin⟩ :=
    exists_isMinimal_subMulAction_le (M := M) (S := (⊤ : SubMulAction M X))
      univ_nonempty isCompact_univ isClosed_univ
  ⟨K, hne, hcl, hmin⟩

/-- Under a monoid action by continuous maps, every compact orbit closure contains a nonempty
closed minimal `SubMulAction`. -/
theorem exists_isMinimal_subMulAction_subset_closure_orbit {x : X}
    (hc : IsCompact (closure (orbit M x))) :
    ∃ K : SubMulAction M X,
      (K : Set X) ⊆ closure (orbit M x) ∧ (K : Set X).Nonempty ∧ IsClosed (K : Set X) ∧
        IsMinimal M K :=
  exists_isMinimal_subMulAction_le
    (S := ⟨closure (orbit M x), fun m _ hy ↦ smul_closure_orbit_subset m x (smul_mem_smul_set hy)⟩)
    ⟨x, subset_closure (mem_orbit_self x)⟩ hc isClosed_closure

end Existence

end MulAction

/-! ### Topological factor maps -/

namespace TauCeti

/-- `IsTopologicalFactorMap M π` says that `π : X → Y` is continuous, surjective, and
`M`-equivariant. -/
structure IsTopologicalFactorMap (M : Type*) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SMul M X] [SMul M Y] (π : X → Y) : Prop where
  /-- Continuity of the factor map. -/ continuous : Continuous π
  /-- Surjectivity of the factor map. -/ surjective : Function.Surjective π
  /-- Equivariance of the factor map. -/ map_smul : ∀ (m : M) (x : X), π (m • x) = m • π x

namespace IsTopologicalFactorMap

section SMul

variable {M N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul M X] [SMul M Y] [SMul M Z] {π : X → Y} {σ : Y → Z}

/-- The identity map is a topological factor map. -/
protected theorem id : IsTopologicalFactorMap M (id : X → X) :=
  ⟨continuous_id, Function.surjective_id, fun _ _ ↦ rfl⟩

/-- Topological factor maps compose. -/
protected theorem comp (hσ : IsTopologicalFactorMap M σ) (hπ : IsTopologicalFactorMap M π) :
    IsTopologicalFactorMap M (σ ∘ π) :=
  ⟨hσ.continuous.comp hπ.continuous, hσ.surjective.comp hπ.surjective,
    fun m x ↦ by simp only [Function.comp_apply, hπ.map_smul, hσ.map_smul]⟩

/-- The inverse of an equivariant homeomorphism is a topological factor map. -/
theorem of_homeomorph_symm (e : X ≃ₜ Y) (he : ∀ (m : M) (x : X), e (m • x) = m • e x) :
    IsTopologicalFactorMap M e.symm :=
  ⟨e.continuous_invFun, e.symm.surjective, fun m y ↦ by
    rw [← e.symm_apply_apply (m • e.symm y), he, e.apply_symm_apply]⟩

/-- An injective topological factor map from a compact space to a Hausdorff space upgrades to an
equivariant homeomorphism. -/
noncomputable def homeomorphOfInjective [CompactSpace X] [T2Space Y]
    (hπ : IsTopologicalFactorMap M π) (hinj : Function.Injective π) : X ≃ₜ Y :=
  hπ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π ⟨hinj, hπ.surjective⟩)

/-- The underlying map of `homeomorphOfInjective` is `π`. -/
@[simp]
theorem coe_homeomorphOfInjective [CompactSpace X] [T2Space Y]
    (hπ : IsTopologicalFactorMap M π) (hinj : Function.Injective π) :
    ⇑(hπ.homeomorphOfInjective hinj) = π :=
  (rfl)

/-- The homeomorphism `homeomorphOfInjective` is `M`-equivariant. -/
theorem homeomorphOfInjective_smul [CompactSpace X] [T2Space Y]
    (hπ : IsTopologicalFactorMap M π) (hinj : Function.Injective π) (m : M) (x : X) :
    hπ.homeomorphOfInjective hinj (m • x) = m • hπ.homeomorphOfInjective hinj x :=
  hπ.map_smul m x

/-- The constant map from a nonempty space to `PUnit` is a topological factor map. -/
theorem toPUnit [Nonempty X] [SMul M PUnit] :
    IsTopologicalFactorMap M (fun _ : X ↦ PUnit.unit) :=
  ⟨continuous_const, fun _ ↦ ⟨Classical.arbitrary X, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The first projection `X × Y → X` is a topological factor map whenever `Y` is nonempty. -/
theorem fst [Nonempty Y] : IsTopologicalFactorMap M (Prod.fst : X × Y → X) :=
  ⟨continuous_fst, Prod.fst_surjective, fun _ _ ↦ rfl⟩

/-- The second projection `X × Y → Y` is a topological factor map whenever `X` is nonempty. -/
theorem snd [Nonempty X] : IsTopologicalFactorMap M (Prod.snd : X × Y → Y) :=
  ⟨continuous_snd, Prod.snd_surjective, fun _ _ ↦ rfl⟩

/-- Products of topological factor maps are topological factor maps for the diagonal action. -/
theorem prodMap {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    [SMul M X'] [SMul M Y'] {π' : X' → Y'}
    (hπ : IsTopologicalFactorMap M π) (hπ' : IsTopologicalFactorMap M π') :
    IsTopologicalFactorMap M (Prod.map π π') :=
  ⟨hπ.continuous.prodMap hπ'.continuous, hπ.surjective.prodMap hπ'.surjective,
    fun m p ↦ Prod.ext (hπ.map_smul m p.fst) (hπ'.map_smul m p.snd)⟩

/-- Coordinate evaluation on a product of nonempty spaces is a topological factor map. -/
theorem pi_eval {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    [∀ i, SMul M (F i)] [∀ i, Nonempty (F i)] (i : ι) :
    IsTopologicalFactorMap M (fun x : ∀ j, F j ↦ x i) :=
  ⟨continuous_apply i, Function.surjective_eval i, fun _ _ ↦ rfl⟩

/-- A componentwise family of topological factor maps gives a topological factor map on products. -/
theorem pi_map {ι : Type*} {F F' : ι → Type*} [∀ i, TopologicalSpace (F i)]
    [∀ i, TopologicalSpace (F' i)] [∀ i, SMul M (F i)] [∀ i, SMul M (F' i)]
    {πs : ∀ i, F i → F' i} (hπs : ∀ i, IsTopologicalFactorMap M (πs i)) :
    IsTopologicalFactorMap M (fun (x : ∀ i, F i) i ↦ πs i (x i)) := by
  refine ⟨continuous_pi fun i ↦ (hπs i).continuous.comp (continuous_apply i), fun y ↦ ?_,
    fun m x ↦ funext fun i ↦ (hπs i).map_smul m (x i)⟩
  choose x hx using fun i ↦ (hπs i).surjective (y i)
  exact ⟨x, funext hx⟩

/-- Restriction of scalars along a compatible map `f : N → M`. -/
theorem of_smul_eq [SMul N X] [SMul N Y] (hπ : IsTopologicalFactorMap M π) (f : N → M)
    (hX : ∀ (n : N) (x : X), f n • x = n • x) (hY : ∀ (n : N) (y : Y), f n • y = n • y) :
    IsTopologicalFactorMap N π :=
  ⟨hπ.continuous, hπ.surjective, fun n x ↦ by rw [← hX, hπ.map_smul, hY]⟩

/-- **Joint continuity descends along compact-to-Hausdorff factor maps.** If `X` is compact, `Y` is
Hausdorff, and `π : X → Y` is a topological factor map from a jointly continuous `M`-action on `X`,
then the `M`-action on `Y` is jointly continuous. No local compactness of `M` is required. -/
theorem continuousSMul [TopologicalSpace M] [CompactSpace X] [T2Space Y] [ContinuousSMul M X]
    (hπ : IsTopologicalFactorMap M π) : ContinuousSMul M Y := by
  have hq : Topology.IsQuotientMap (Prod.map (id : M → M) π) :=
    (isProperMap_id.prodMap hπ.continuous.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap hπ.continuous) (Function.surjective_id.prodMap hπ.surjective)
  refine ⟨hq.continuous_iff.2 ?_⟩
  convert hπ.continuous.comp (continuous_smul (M := M) (X := X)) using 1
  ext ⟨m, x⟩
  exact (hπ.map_smul m x).symm

end SMul

section Monoid

variable {M X Y : Type*} [Monoid M] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction M X] [MulAction M Y] {π : X → Y}

/-- **The image of a minimal action under a topological factor map is minimal.** -/
theorem isMinimal [MulAction.IsMinimal M X] (hπ : IsTopologicalFactorMap M π) :
    MulAction.IsMinimal M Y := ⟨fun y ↦ by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  have h := hπ.surjective.denseRange.comp (denseRange_smul M x) hπ.continuous
  simpa only [DenseRange, MulAction.orbit, Function.comp_def, hπ.map_smul] using h⟩

/-- **Automatic surjectivity into a minimal Hausdorff action.** Every continuous equivariant map
from a nonempty compact space into a Hausdorff minimal space is surjective, hence a factor map. -/
theorem of_isMinimal [CompactSpace X] [Nonempty X] [T2Space Y] [MulAction.IsMinimal M Y]
    (hcont : Continuous π) (hsmul : ∀ (m : M) (x : X), π (m • x) = m • π x) :
    IsTopologicalFactorMap M π := by
  refine ⟨hcont, ?_, hsmul⟩
  have hcl : IsClosed (range π) := (isCompact_range hcont).isClosed
  have hinv : ∀ m : M, m • range π ⊆ range π := fun m _ ⟨_, ⟨x, hx⟩, hmy⟩ ↦
    hmy ▸ hx ▸ ⟨m • x, hsmul m x⟩
  exact range_eq_univ.1 <|
    (eq_empty_or_univ_of_smul_invariant_closed M hcl hinv).resolve_left (range_nonempty π).ne_empty

/-- Restriction of a map continuous and equivariant on a nonempty compact `SubMulAction` into a
Hausdorff minimal space is a topological factor map. -/
theorem restrict_subMulAction_of_isMinimal [T2Space Y] [MulAction.IsMinimal M Y]
    {S : SubMulAction M X} (hne : (S : Set X).Nonempty) (hSc : IsCompact (S : Set X))
    (hcont : ContinuousOn π S) (hsmul : ∀ (m : M), ∀ x ∈ S, π (m • x) = m • π x) :
    IsTopologicalFactorMap M (fun x : S ↦ π x) :=
  letI : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  letI : Nonempty S := hne.to_subtype
  of_isMinimal hcont.domRestrict fun m x ↦ hsmul m x.val x.property

/-- **Lifting minimal closed subflows along a factor map.** Every nonempty closed minimal
`SubMulAction` of `Y` lifts to a nonempty closed minimal `SubMulAction` of `X` when `X` is compact
with continuous scalar actions and `Y` is Hausdorff. -/
theorem exists_isMinimal_subMulAction_image_eq [CompactSpace X] [T2Space Y]
    [ContinuousConstSMul M X] (hπ : IsTopologicalFactorMap M π)
    {K : SubMulAction M Y} (hKne : (K : Set Y).Nonempty) (hKcl : IsClosed (K : Set Y))
    [MulAction.IsMinimal M K] :
    ∃ S : SubMulAction M X, (S : Set X).Nonempty ∧ IsClosed (S : Set X) ∧
      MulAction.IsMinimal M S ∧ π '' (S : Set X) = (K : Set Y) := by
  let P : SubMulAction M X :=
    ⟨π ⁻¹' (K : Set Y), fun m x hx ↦ mem_preimage.2 (by rw [hπ.map_smul]; exact K.smul_mem m hx)⟩
  have hPne : (P : Set X).Nonempty := by
    obtain ⟨y, hy⟩ := hKne; obtain ⟨x, rfl⟩ := hπ.surjective y; exact ⟨x, hy⟩
  have hPcl : IsClosed (P : Set X) := hKcl.preimage hπ.continuous
  obtain ⟨S, hSP, hSne, hScl, hSmin⟩ :=
    MulAction.exists_isMinimal_subMulAction_le hPne hPcl.isCompact hPcl
  let T : SubMulAction M Y :=
    ⟨π '' (S : Set X), fun m _ ⟨x, hx, hmx⟩ ↦ hmx ▸ ⟨m • x, S.smul_mem m hx, hπ.map_smul m x⟩⟩
  have hTK : T ≤ K := fun _ ⟨_, hx, hxy⟩ ↦ hxy ▸ hSP hx
  exact ⟨S, hSne, hScl, hSmin, congrArg SetLike.coe (MulAction.eq_of_isMinimal_of_le
    (hScl.isCompact.image hπ.continuous).isClosed hTK (hSne.image π))⟩

end Monoid

end IsTopologicalFactorMap

/-! ### Topological flows and minimal subflows -/

/-- `IsTopologicalFlow G X` means `X` is a nonempty compact Hausdorff space equipped with a jointly
continuous action of a monoid `G`. -/
structure IsTopologicalFlow (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : Prop where
  /-- Compactness of the phase space. -/ compactSpace : CompactSpace X
  /-- Hausdorff separation of the phase space. -/ t2Space : T2Space X
  /-- Nonemptiness of the phase space. -/ nonempty : Nonempty X
  /-- Joint continuity of the action. -/ continuousSMul : ContinuousSMul G X

/-- `IsMinimalSubflow M S` means `S : SubMulAction M X` is nonempty, closed, and minimal. -/
structure IsMinimalSubflow (M : Type*) {X : Type*} [Monoid M] [TopologicalSpace X]
    [MulAction M X] (S : SubMulAction M X) : Prop where
  /-- Nonemptiness of the subflow. -/ nonempty : (S : Set X).Nonempty
  /-- Closedness of the subflow. -/ isClosed : IsClosed (S : Set X)
  /-- Minimality of the restricted action. -/ isMinimal : MulAction.IsMinimal M S

namespace IsTopologicalFlow

/-- Construct `IsTopologicalFlow G X` from the four typeclass instances. -/
theorem of_instances (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    IsTopologicalFlow G X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A nonempty closed invariant subset of a flow is a flow. -/
theorem subMulAction {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] (hX : IsTopologicalFlow G X) {S : SubMulAction G X}
    (hne : (S : Set X).Nonempty) (hScl : IsClosed (S : Set X)) : IsTopologicalFlow G S :=
  letI := hX.compactSpace; letI := hX.t2Space; letI := hX.continuousSMul
  ⟨isCompact_iff_compactSpace.1 hScl.isCompact, inferInstance, hne.to_subtype, inferInstance⟩

/-- A binary product of flows is a flow under the diagonal action. -/
theorem prod {G X Y : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hX : IsTopologicalFlow G X) (hY : IsTopologicalFlow G Y) :
    IsTopologicalFlow G (X × Y) :=
  letI := hX.compactSpace; letI := hY.compactSpace; letI := hX.t2Space; letI := hY.t2Space
  letI := hX.nonempty; letI := hY.nonempty; letI := hX.continuousSMul; letI := hY.continuousSMul
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- An arbitrary product of flows is a flow under the diagonal action. -/
theorem pi {G ι : Type*} {X : ι → Type*} [Monoid G] [TopologicalSpace G]
    [∀ i, TopologicalSpace (X i)] [∀ i, MulAction G (X i)]
    (hX : ∀ i, IsTopologicalFlow G (X i)) : IsTopologicalFlow G (∀ i, X i) :=
  letI := fun i ↦ (hX i).compactSpace; letI := fun i ↦ (hX i).t2Space
  letI := fun i ↦ (hX i).nonempty; letI := fun i ↦ (hX i).continuousSMul
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The one-point space `PUnit` is a flow for any action of any topological monoid. -/
theorem punit (G : Type*) [Monoid G] [TopologicalSpace G] [MulAction G PUnit] :
    IsTopologicalFlow G PUnit :=
  ⟨inferInstance, inferInstance, inferInstance,
    ⟨(continuous_const (y := PUnit.unit)).congr fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- A compact Hausdorff topological monoid acts on itself as a flow by left multiplication. -/
theorem self (G : Type*) [Monoid G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [ContinuousMul G] : IsTopologicalFlow G G :=
  ⟨inferInstance, inferInstance, ⟨1⟩, ⟨continuous_mul⟩⟩

/-- The Hausdorff image of a flow under a topological factor map is itself a flow. -/
theorem of_isTopologicalFactorMap {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MulAction G X] [MulAction G Y]
    (hX : IsTopologicalFlow G X) {π : X → Y} (hπ : IsTopologicalFactorMap G π) :
    IsTopologicalFlow G Y :=
  letI := hX.compactSpace; letI := hX.nonempty; letI := hX.continuousSMul
  ⟨isCompact_univ_iff.1 (hπ.surjective.range_eq ▸ isCompact_range hπ.continuous),
    inferInstance, ⟨π (Classical.arbitrary X)⟩, hπ.continuousSMul⟩

/-- Pulling back a `G`-flow along a continuous monoid homomorphism `φ : H →* G` gives an
`H`-flow. -/
theorem compHom {H G X : Type*} [Monoid H] [Monoid G] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] (hX : IsTopologicalFlow G X)
    {φ : H →* G} (hφ : Continuous φ) :
    letI : MulAction H X := MulAction.compHom X φ
    IsTopologicalFlow H X :=
  letI : MulAction H X := MulAction.compHom X φ; letI := hX.continuousSMul
  ⟨hX.compactSpace, hX.t2Space, hX.nonempty, MulAction.continuousSMul_compHom hφ⟩

/-- **Every topological flow of a monoid contains a minimal subflow**, which is itself a flow. -/
theorem exists_isMinimalSubflow {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] (hX : IsTopologicalFlow G X) :
    ∃ S : SubMulAction G X, IsMinimalSubflow G S ∧ IsTopologicalFlow G S :=
  letI := hX.compactSpace; letI := hX.nonempty; letI := hX.continuousSMul
  let ⟨S, hne, hcl, hmin⟩ := MulAction.exists_isMinimal_subMulAction (M := G) (X := X)
  ⟨S, ⟨hne, hcl, hmin⟩, hX.subMulAction hne hcl⟩

end IsTopologicalFlow

/-! ### Syndetic return sets and Gottschalk's characterization -/

/-- A subset `A` of a multiplicative type `G` is *left syndetic* if finitely many left translates of
`A` cover `G`. -/
def IsLeftSyndetic {G : Type*} [Mul G] (A : Set G) : Prop :=
  ∃ I : Finset G, (⋃ g ∈ I, g • A) = univ

/-- Characterization of `IsLeftSyndetic`: finitely many left translates cover `G`. -/
theorem isLeftSyndetic_iff {G : Type*} [Mul G] {A : Set G} :
    IsLeftSyndetic A ↔ ∃ I : Finset G, (⋃ g ∈ I, g • A) = univ :=
  Iff.rfl

namespace IsLeftSyndetic

variable {G : Type*} [Mul G]

/-- A left syndetic subset of a nonempty multiplicative type is nonempty. -/
theorem nonempty [Nonempty G] {A : Set G} (hA : IsLeftSyndetic A) : A.Nonempty := by
  obtain ⟨I, hI⟩ := isLeftSyndetic_iff.1 hA
  obtain ⟨_, -, a, ha, -⟩ := mem_iUnion₂.1 (hI.symm ▸ mem_univ (Classical.arbitrary G))
  exact ⟨a, ha⟩

/-- Any superset of a left syndetic set is left syndetic. -/
theorem mono {A B : Set G} (hA : IsLeftSyndetic A) (hAB : A ⊆ B) : IsLeftSyndetic B :=
  let ⟨I, hI⟩ := isLeftSyndetic_iff.1 hA
  isLeftSyndetic_iff.2 ⟨I, eq_univ_of_forall fun x ↦
    let ⟨g, hgI, hgx⟩ := mem_iUnion₂.1 (hI.symm ▸ mem_univ x)
    mem_iUnion₂.2 ⟨g, hgI, Set.smul_set_mono hAB hgx⟩⟩

end IsLeftSyndetic

section Gottschalk

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- In a compact minimal `G`-space with continuous scalar actions, the return set `{g | g • x ∈ U}`
of every point `x` to every neighborhood `U ∈ 𝓝 x` is left syndetic. -/
theorem isLeftSyndetic_returnSet_of_isMinimal [CompactSpace X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (x : X) {U : Set X} (hU : U ∈ 𝓝 x) :
    IsLeftSyndetic {g : G | g • x ∈ U} := by
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨I, hI⟩ :=
    (MulAction.isMinimal_iff_exists_finset_iUnion_smul (G := G)).1 inferInstance V hVo ⟨x, hxV⟩
  refine isLeftSyndetic_iff.2 ⟨I, eq_univ_of_forall fun h ↦ ?_⟩
  obtain ⟨f, hfI, v, hvV, hfv⟩ := mem_iUnion₂.1 (hI.symm ▸ mem_univ (h • x))
  refine mem_iUnion₂.2 ⟨f, hfI, f⁻¹ * h, ?_, by simp⟩
  rw [mem_ofPred_eq, mul_smul, inv_smul_eq_iff.2 hfv.symm]
  exact hVU hvV

/-- **Gottschalk's theorem (converse direction).** In a regular space with continuous scalar
actions, if every neighborhood of `x` has left syndetic return set, then the orbit closure of `x`
is minimal. -/
theorem isMinimal_subMulAction_of_forall_isLeftSyndetic [RegularSpace X] [ContinuousConstSMul G X]
    {x : X} {S : SubMulAction G X} (hS : (S : Set X) = closure (MulAction.orbit G x))
    (hsyn : ∀ U ∈ 𝓝 x, IsLeftSyndetic {g : G | g • x ∈ U}) : MulAction.IsMinimal G S := by
  have hScl : IsClosed (S : Set X) := hS.symm ▸ isClosed_closure
  refine (MulAction.isMinimal_subMulAction_iff_closure_orbit_eq hScl).2 fun y hy ↦ ?_
  have hySub : closure (MulAction.orbit G y) ⊆ (S : Set X) :=
    closure_minimal (fun _ ⟨g, hg⟩ ↦ hg ▸ S.smul_mem g hy) hScl
  refine Subset.antisymm hySub ?_
  suffices hx : x ∈ closure (MulAction.orbit G y) by
    rw [hS]
    refine closure_minimal ?_ isClosed_closure
    exact fun _ ⟨g, hg⟩ ↦ hg ▸ smul_closure_orbit_subset g y (smul_mem_smul_set hx)
  by_contra hxnot
  obtain ⟨C, hCnhds, hCcl, hCsub⟩ :=
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds hxnot)
  obtain ⟨I, hI⟩ := isLeftSyndetic_iff.1 (hsyn C hCnhds)
  have horb : MulAction.orbit G x ⊆ ⋃ f ∈ I, f • C := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨f, hfI, g, hgC, hfg⟩ := mem_iUnion₂.1 (hI.symm ▸ mem_univ h)
    refine mem_iUnion₂.2 ⟨f, hfI, g • x, hgC, ?_⟩
    dsimp only at hfg ⊢
    rw [smul_smul, ← smul_eq_mul, hfg]
  have hyU : y ∈ ⋃ f ∈ I, f • C :=
    closure_minimal horb (I.finite_toSet.isClosed_biUnion fun f _ ↦ hCcl.smul f) (hS ▸ hy)
  obtain ⟨f, -, c, hcC, hfc⟩ := mem_iUnion₂.1 hyU
  have hfy : f⁻¹ • y ∈ C := by
    rw [← hfc, inv_smul_smul]
    exact hcC
  exact hCsub hfy (subset_closure ⟨f⁻¹, rfl⟩)

/-- **Gottschalk's characterization of minimal orbit closures.** In a compact regular space (in
particular any compact Hausdorff space) with continuous scalar actions, the orbit closure of `x` is
minimal iff every neighborhood of `x` has left syndetic return set. -/
theorem isMinimal_subMulAction_iff_forall_isLeftSyndetic [CompactSpace X] [RegularSpace X]
    [ContinuousConstSMul G X] {x : X} {S : SubMulAction G X}
    (hS : (S : Set X) = closure (MulAction.orbit G x)) :
    MulAction.IsMinimal G S ↔ ∀ U ∈ 𝓝 x, IsLeftSyndetic {g : G | g • x ∈ U} := by
  refine ⟨fun _ _ hU ↦ ?_, isMinimal_subMulAction_of_forall_isLeftSyndetic hS⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 (hS.symm ▸ isClosed_closure).isCompact
  have hxS : x ∈ (S : Set X) := hS.symm ▸ subset_closure (MulAction.mem_orbit_self x)
  exact isLeftSyndetic_returnSet_of_isMinimal (⟨x, hxS⟩ : S)
    (continuous_subtypeVal.continuousAt hU)

/-- **Birkhoff recurrence (existence of almost periodic points).** Every nonempty compact space
equipped with a group action by continuous maps contains a point whose return set to every
neighborhood is left syndetic. -/
theorem exists_forall_isLeftSyndetic_returnSet [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] : ∃ x : X, ∀ U ∈ 𝓝 x, IsLeftSyndetic {g : G | g • x ∈ U} :=
  let ⟨K, ⟨x, hxK⟩, hKcl, _⟩ := MulAction.exists_isMinimal_subMulAction (M := G) (X := X)
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hKcl.isCompact
  ⟨x, fun _ hU ↦ isLeftSyndetic_returnSet_of_isMinimal (⟨x, hxK⟩ : K)
    (continuous_subtypeVal.continuousAt hU)⟩

end Gottschalk

/-! ### Circle rotations as `Multiplicative ℤ`-flows -/

section CircleRotation

/-- The action of `Multiplicative ℤ` on `AddCircle p` by rotation by `a`:
`n • x = Multiplicative.toAdd n • a + x`. -/
@[instance_reducible]
def circleRotationAction {p : ℝ} (a : AddCircle p) :
    MulAction (Multiplicative ℤ) (AddCircle p) :=
  MulAction.compHom (AddCircle p) (zmultiplesHom (AddCircle p) a).toMultiplicative

/-- Unfolding formula for `circleRotationAction`. -/
@[simp]
theorem circleRotationAction_smul {p : ℝ} (a x : AddCircle p) (n : Multiplicative ℤ) :
    letI := circleRotationAction a
    n • x = Multiplicative.toAdd n • a + x :=
  (rfl)

/-- Rotation of `AddCircle p` (`p > 0`) by any element `a` is a `Multiplicative ℤ`-flow. -/
theorem isTopologicalFlow_circleRotation {p : ℝ} [Fact (0 < p)] (a : AddCircle p) :
    letI := circleRotationAction a
    IsTopologicalFlow (Multiplicative ℤ) (AddCircle p) := by
  let _ := circleRotationAction a
  exact ⟨inferInstance, inferInstance, inferInstance,
    ⟨continuous_prod_of_discrete_left.2 fun n ↦ by
      simpa only [circleRotationAction_smul] using
        continuous_const_add (Multiplicative.toAdd n • a)⟩⟩

private theorem isMinimal_circleRotation_iff_denseRange {p : ℝ} (a : AddCircle p) :
    letI := circleRotationAction a
    MulAction.IsMinimal (Multiplicative ℤ) (AddCircle p) ↔
      DenseRange (fun n : ℤ ↦ n • a) := by
  let _ := circleRotationAction a
  refine ⟨fun _ ↦ ?_, fun hd ↦ ⟨fun x ↦ ?_⟩⟩
  · have h := denseRange_smul (Multiplicative ℤ) (0 : AddCircle p)
    have hEq : (range fun n : Multiplicative ℤ ↦ n • (0 : AddCircle p)) =
        range fun n : ℤ ↦ n • a := by
      simpa only [Function.comp_def, circleRotationAction_smul, add_zero] using
        Multiplicative.toAdd.surjective.range_comp (fun n : ℤ ↦ n • a)
    rwa [DenseRange, hEq] at h
  · have horb : MulAction.orbit (Multiplicative ℤ) x = range fun n : ℤ ↦ n • a + x := by
      simpa only [MulAction.orbit, Function.comp_def, circleRotationAction_smul] using
        Multiplicative.toAdd.surjective.range_comp (fun n : ℤ ↦ n • a + x)
    exact horb.symm ▸ (Homeomorph.addRight x).surjective.denseRange.comp hd
      (Homeomorph.addRight x).continuous

/-- Rotation of `AddCircle p` (`p > 0`) by `a` is minimal iff `a` has infinite additive order. -/
theorem isMinimal_circleRotation_iff {p : ℝ} [Fact (0 < p)] (a : AddCircle p) :
    letI := circleRotationAction a
    MulAction.IsMinimal (Multiplicative ℤ) (AddCircle p) ↔ addOrderOf a = 0 :=
  (isMinimal_circleRotation_iff_denseRange a).trans AddCircle.denseRange_zsmul_iff

/-- Rotation of `AddCircle p` by `(α : AddCircle p)` is minimal iff `α / p` is irrational. -/
theorem isMinimal_circleRotation_coe_iff {p : ℝ} (α : ℝ) :
    letI := circleRotationAction (α : AddCircle p)
    MulAction.IsMinimal (Multiplicative ℤ) (AddCircle p) ↔ Irrational (α / p) :=
  (isMinimal_circleRotation_iff_denseRange (α : AddCircle p)).trans
    AddCircle.denseRange_zsmul_coe_iff

end CircleRotation

end TauCeti

/-! ### Concrete checks and sharpness examples -/

section Examples

open TauCeti

-- Check 1: Rotation of the unit circle by `√2` is a minimal `Multiplicative ℤ`-flow.
example :
    letI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    letI := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
    IsTopologicalFlow (Multiplicative ℤ) (AddCircle (1 : ℝ)) ∧
      MulAction.IsMinimal (Multiplicative ℤ) (AddCircle (1 : ℝ)) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let _ := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
  exact ⟨isTopologicalFlow_circleRotation _,
    (isMinimal_circleRotation_coe_iff (Real.sqrt 2)).2 (by simpa using irrational_sqrt_two)⟩

-- Check 2: A product of two minimal flows is a flow, yet need not be minimal.
example :
    letI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    letI := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
    IsTopologicalFlow (Multiplicative ℤ) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
      ¬ MulAction.IsMinimal (Multiplicative ℤ) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let _ := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
  have hflow := isTopologicalFlow_circleRotation (Real.sqrt 2 : AddCircle (1 : ℝ))
  refine ⟨hflow.prod hflow, fun hmin ↦ ?_⟩
  let Δ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := {p | p.fst = p.snd}
  have hΔinv : ∀ n : Multiplicative ℤ, n • Δ ⊆ Δ := by
    rintro n _ ⟨⟨x, y⟩, hxy, rfl⟩; exact congrArg (n • ·) hxy
  rcases eq_empty_or_univ_of_smul_invariant_closed (Multiplicative ℤ)
      (isClosed_eq continuous_fst continuous_snd) hΔinv with h0 | hu
  · exact (Set.ext_iff.1 h0 (0, 0)).mp rfl
  · have hzero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      ((Set.ext_iff.1 hu (0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).2 (mem_univ _)).symm
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hzero
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
    omega

-- Sharpness 1: `[CompactSpace X]` is necessary in `exists_isMinimal_subMulAction`.
example :
    ¬ ∃ K : SubMulAction (Multiplicative ℕ) ℕ,
      (K : Set ℕ).Nonempty ∧ IsClosed (K : Set ℕ) ∧ MulAction.IsMinimal (Multiplicative ℕ) K := by
  rintro ⟨K, ⟨k, hk⟩, hKcl, hKmin⟩
  have hk1 : k + 1 ∈ K := by
    simpa [ofAdd_smul, vadd_eq_add, Nat.add_comm] using K.smul_mem (Multiplicative.ofAdd 1) hk
  have hmem : k ∈ closure (MulAction.orbit (Multiplicative ℕ) (k + 1)) :=
    ((MulAction.isMinimal_subMulAction_iff_closure_orbit_eq hKcl).1 hKmin (k + 1) hk1).symm ▸ hk
  rw [closure_discrete] at hmem
  obtain ⟨n, hn⟩ := hmem
  dsimp only at hn
  rw [← ofAdd_toAdd n, ofAdd_smul, vadd_eq_add] at hn
  omega

-- Sharpness 2: `hπ.surjective` is necessary in `IsTopologicalFactorMap.isMinimal`.
example :
    MulAction.IsMinimal Unit Unit ∧ Continuous (fun _ : Unit ↦ false) ∧
      (∀ (g x : Unit), (fun _ : Unit ↦ false) (g • x) = g • false) ∧
      ¬ MulAction.IsMinimal Unit Bool := by
  refine ⟨inferInstance, continuous_const, fun _ _ ↦ rfl, fun hmin ↦ ?_⟩
  have h := (MulAction.dense_orbit Unit false) true
  rw [closure_discrete] at h
  obtain ⟨_, hft⟩ := h
  exact Bool.false_ne_true hft

-- Sharpness 3: `[T2Space Y]` is necessary in `IsTopologicalFactorMap.of_isMinimal`.
example :
    letI : TopologicalSpace Bool := ⊤
    MulAction.IsMinimal Unit Bool ∧ Continuous (fun _ : Unit ↦ true) ∧
      (∀ (g x : Unit), (fun _ : Unit ↦ true) (g • x) = g • true) ∧
      ¬ Function.Surjective (fun _ : Unit ↦ true) := by
  let _ : TopologicalSpace Bool := ⊤
  refine ⟨⟨fun b ↦ dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ ↦ ?_⟩, continuous_const,
    fun _ _ ↦ rfl, fun hsurj ↦ let ⟨_, h⟩ := hsurj false; Bool.false_ne_true h.symm⟩
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact hy.elim
  · exact ⟨b, mem_univ b, MulAction.mem_orbit_self b⟩

-- Sharpness 4: `[CompactSpace X]` is necessary in `IsTopologicalFactorMap.of_isMinimal`.
example :
    letI := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
    MulAction.IsMinimal (Multiplicative ℤ) (AddCircle (1 : ℝ)) ∧
      Continuous (fun n : Multiplicative ℤ ↦ n • (0 : AddCircle (1 : ℝ))) ∧
      (∀ (m n : Multiplicative ℤ), (m • n) • (0 : AddCircle (1 : ℝ)) = m • (n • 0)) ∧
      ¬ Function.Surjective (fun n : Multiplicative ℤ ↦ n • (0 : AddCircle (1 : ℝ))) := by
  let _ := circleRotationAction (Real.sqrt 2 : AddCircle (1 : ℝ))
  refine ⟨(isMinimal_circleRotation_coe_iff (Real.sqrt 2)).2 (by simpa using irrational_sqrt_two),
    continuous_of_discreteTopology, fun m n ↦ mul_smul m n 0, fun hsurj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hsurj ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  simp only [circleRotationAction_smul, add_zero] at hn
  rw [← AddCircle.coe_zsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨k, hk⟩ := hn; simp only [zsmul_eq_mul, mul_one] at hk
  have hn0 : Multiplicative.toAdd n ≠ 0 := by
    intro h0; rw [h0] at hk
    have hk2 : (2 * k : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = -1)
    omega
  refine irrational_sqrt_two ⟨(2 * k + 1 : ℤ) / (2 * Multiplicative.toAdd n : ℤ), ?_⟩
  push_cast; rw [div_eq_iff (mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 hn0))]; linarith

-- Sharpness 5: `[RegularSpace X]` is needed in `isMinimal_subMulAction_of_forall_isLeftSyndetic`.
example :
    ((⊤ : SubMulAction Unit Prop) : Set Prop) = closure (MulAction.orbit Unit True) ∧
      (∀ U ∈ 𝓝 True, IsLeftSyndetic {g : Unit | g • True ∈ U}) ∧
      ¬ MulAction.IsMinimal Unit (⊤ : SubMulAction Unit Prop) := by
  refine ⟨?_, fun U hU ↦ isLeftSyndetic_iff.2 ⟨{1}, eq_univ_of_forall fun g ↦ mem_iUnion₂.2
      ⟨1, Finset.mem_singleton_self 1, g, by simpa using mem_of_mem_nhds hU, by simp⟩⟩, ?_⟩
  · symm
    refine eq_univ_of_forall fun p ↦ ?_
    by_cases hp : p
    · rw [eq_true hp]
      exact subset_closure (MulAction.mem_orbit_self True)
    · rw [eq_false hp, mem_closure_iff_nhds, nhds_false]
      intro U hU
      rw [Filter.mem_top.1 hU]
      exact ⟨True, mem_univ True, MulAction.mem_orbit_self True⟩
  · intro hmin
    have hd := MulAction.dense_orbit Unit (⟨False, mem_univ False⟩ : (⊤ : SubMulAction Unit Prop))
    have hU : IsOpen (Subtype.val ⁻¹' ({True} : Set Prop) : Set (⊤ : SubMulAction Unit Prop)) :=
      isOpen_singleton_true.preimage continuous_subtypeVal
    obtain ⟨⟨p, _⟩, hp, _, hg⟩ := dense_iff_inter_open.1 hd _ hU ⟨⟨True, mem_univ True⟩, rfl⟩
    have hfp : False = p := congrArg Subtype.val hg
    exact false_ne_true (hfp.trans hp)

end Examples
