/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.SetTheory.ZFC.Class.Collapse
import Mathlib.ModelTheory.Skolem

/-!
# The transitive collapse as an isomorphism of structures

Let `X` be a structure for the language of set theory whose membership is a well-founded, set-like
and extensional relation. The collapsing map `WellFounded.collapse` is then an isomorphism of
structures from `X` onto a transitive class of sets, so `X` satisfies the same formulas as that
class. This is how a well-founded model of set theory, such as an ultrapower of the universe, is
replaced by a transitive one. The transitive class is determined by `X`, and so is the isomorphism:
an isomorphism of structures between two transitive classes is the identity.

For a class of sets `X` that satisfies Extensionality, the collapse `ZFClass.collapseEquiv` is an
isomorphism onto a transitive class (or a transitive set `ZFClass.collapseSetEquiv` when `X` is
small). Consequently, an elementary embedding `f` from `X` into a model of Extensionality induces
an elementary embedding from the collapse of `X` into that model that agrees with `f` on every
element of any transitive subclass of `X` (and therefore fixes every such element when `f` is the
inclusion). Applying this to a countable elementary substructure of the universe yields countable
transitive models of `Theory.zfc` containing any prescribed countable transitive set.

## Main declarations

* `WellFounded.collapseEquiv`: the collapse as an isomorphism of structures for the language of set
  theory.
* `ZFClass.realize_extensionality_iff`: a class satisfies Extensionality exactly when its
  inherited membership relation is extensional.
* `ZFClass.collapseEquiv`, `ZFClass.collapseSetEquiv`: the collapse of a class satisfying
  Extensionality as an isomorphism onto a transitive class, or a transitive set when the class is
  small.
* `ZFClass.collapseSymmElementaryEmbedding`, `ZFClass.collapseSetSymmElementaryEmbedding`: the
  elementary embedding of the collapse induced by an elementary embedding of a class into a model
  of Extensionality.
* `ZFClass.IsTransitive.coe_equiv_apply`, `ZFClass.IsTransitive.eq_of_equiv`: transitive classes are
  rigid as structures for the language of set theory.
* `ZFSet.exists_countable_transitive_elementaryEmbedding`: every countable transitive set belongs
  to a countable transitive set elementarily embedded in the universe fixing it and its members.
* `ZFSet.exists_countable_transitive_model_zfc`: existence of a countable transitive model of
  `Theory.zfc`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6
  (Theorem 6.15, the Mostowski collapsing theorem) and Chapter 12 (countable transitive models).
-/

public section

universe u v

open FirstOrder Language Structure

namespace WellFounded

variable {X : Type v} [Language.set.Structure X] {r : X → X → Prop} [WellFounded r]
  [∀ x, Small.{u} {y // r y x}]

/-- **Mostowski's collapsing theorem for structures**: if the membership of a structure `X` for the
language of set theory is an extensional relation `r`, well-founded and set-like, then the
collapsing map is an isomorphism of structures from `X` onto the range of the collapsing map, a
transitive class by `WellFounded.isTransitive_range_collapse`. -/
noncomputable def collapseEquiv (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    X ≃[Language.set] (Set.range (collapse.{u} r) : ZFClass.{u}) where
  toEquiv := (collapseRelIso hext).toEquiv
  map_rel' := by
    rintro _ ⟨⟩ v
    rw [ZFClass.relMap_mem, hr, Function.comp_apply, Function.comp_apply]
    exact (collapseRelIso hext).map_rel_iff

/-- The isomorphism `WellFounded.collapseEquiv` is the collapsing map. -/
@[simp]
theorem coe_collapseEquiv_apply (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseEquiv.{u} hr hext x : ZFSet.{u}) = collapse r x :=
  coe_collapseRelIso_apply hext x

/-- The inverse of the isomorphism `WellFounded.collapseEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseEquiv_symm_apply_collapse
    (hr : ∀ v : Fin 2 → X, RelMap Language.mem v ↔ r (v 0) (v 1))
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseEquiv.{u} hr hext).symm ⟨collapse r x, Set.mem_range_self x⟩ = x :=
  collapseRelIso_symm_apply_collapse hext x

end WellFounded

namespace ZFClass.IsTransitive

variable {C D : ZFClass.{u}}

/-- **Transitive classes are rigid**: an isomorphism of structures for the language of set theory
between two transitive classes is the identity. By `ZFClass.IsTransitive.eq_of_equiv` the classes
are then equal. -/
theorem coe_equiv_apply (hC : C.IsTransitive) (hD : D.IsTransitive) (e : C ≃[Language.set] D)
    (x : C) : (e x : ZFSet.{u}) = x := by
  simpa only [Language.Equiv.toMemRelIso_apply] using hC.coe_relIso_apply hD e.toMemRelIso x

/-- Two transitive classes that are isomorphic as structures for the language of set theory are
equal. -/
theorem eq_of_equiv (hC : C.IsTransitive) (hD : D.IsTransitive) (e : C ≃[Language.set] D) :
    C = D :=
  hC.eq_of_relIso hD e.toMemRelIso

end ZFClass.IsTransitive

namespace ZFClass

variable {T X : ZFClass.{u}}

/-- A class of sets satisfies Extensionality exactly when its inherited membership relation is
extensional. -/
theorem realize_extensionality_iff :
    X ⊨ set.extensionality ↔
      ∀ x y : X, (∀ z : X, (z : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
        (z : ZFSet.{u}) ∈ (y : ZFSet.{u})) → x = y := by
  simp [set.realize_extensionality]

/-- The collapse of a class satisfying Extensionality, as an isomorphism of structures onto its
range (a transitive class by `ZFClass.isTransitive_range_collapse`). -/
noncomputable def collapseEquiv (hX : X ⊨ set.extensionality) :
    X ≃[Language.set] (Set.range X.collapse : ZFClass.{u}) where
  toEquiv := (X.collapseRelIso (realize_extensionality_iff.1 hX)).toEquiv
  map_rel' := by
    rintro _ ⟨⟩ v
    simp only [relMap_mem, Function.comp_apply]
    exact (X.collapseRelIso (realize_extensionality_iff.1 hX)).map_rel_iff

/-- The isomorphism `ZFClass.collapseEquiv` has underlying map `ZFClass.collapse`. -/
@[simp]
theorem coe_collapseEquiv_apply (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseEquiv hX x : ZFSet.{u}) = X.collapse x :=
  coe_collapseRelIso_apply (realize_extensionality_iff.1 hX) x

/-- The inverse of `ZFClass.collapseEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseEquiv_symm_apply_collapse (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseEquiv hX).symm ⟨X.collapse x, Set.mem_range_self x⟩ = x :=
  collapseRelIso_symm_apply_collapse (realize_extensionality_iff.1 hX) x

/-- The collapse of a small class satisfying Extensionality, as an isomorphism of structures onto
the transitive set `ZFSet.range X.collapse`. -/
noncomputable def collapseSetEquiv [Small.{u} X] (hX : X ⊨ set.extensionality) :
    X ≃[Language.set] ZFSet.range X.collapse where
  toEquiv := (X.collapseRelIso (realize_extensionality_iff.1 hX)).toEquiv.trans <|
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_range.trans ZFSet.mem_range.symm
  map_rel' := by
    rintro _ ⟨⟩ v
    simp only [ZFSet.relMap_mem_coe, relMap_mem, Function.comp_apply]
    exact (X.collapseRelIso (realize_extensionality_iff.1 hX)).map_rel_iff

/-- The isomorphism `ZFClass.collapseSetEquiv` has underlying map `ZFClass.collapse`. -/
@[simp]
theorem coe_collapseSetEquiv_apply [Small.{u} X] (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseSetEquiv hX x : ZFSet.{u}) = X.collapse x :=
  coe_collapseEquiv_apply hX x

/-- The inverse of `ZFClass.collapseSetEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseSetEquiv_symm_apply_collapse [Small.{u} X] (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseSetEquiv hX).symm ⟨X.collapse x, ZFSet.mem_range_self x⟩ = x :=
  collapseEquiv_symm_apply_collapse hX x

/-- An elementary embedding of a class `X` into a model `M` of Extensionality induces an
elementary embedding of the transitive class `Set.range X.collapse` into `M`. -/
noncomputable def collapseSymmElementaryEmbedding {M : Type*} [Language.set.Structure M]
    (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) :
    (Set.range X.collapse : ZFClass.{u}) ↪ₑ[Language.set] M :=
  f.comp (X.collapseEquiv ((f.map_sentence set.extensionality).2 hM)).symm.toElementaryEmbedding

/-- The embedding `ZFClass.collapseSymmElementaryEmbedding` sends the collapse of `x` to `f x`. -/
@[simp]
theorem collapseSymmElementaryEmbedding_apply_collapse {M : Type*} [Language.set.Structure M]
    (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) (x : X) :
    X.collapseSymmElementaryEmbedding f hM ⟨X.collapse x, Set.mem_range_self x⟩ = f x := by
  simp [collapseSymmElementaryEmbedding]

/-- On any element of a transitive subclass `T ⊆ X`, `ZFClass.collapseSymmElementaryEmbedding`
agrees with `f`. -/
theorem collapseSymmElementaryEmbedding_apply_of_isTransitive_subset
    {M : Type*} [Language.set.Structure M] (f : X ↪ₑ[Language.set] M)
    (hM : M ⊨ set.extensionality) (hT : T.IsTransitive) (hTX : T ⊆ X)
    (y : (Set.range X.collapse : ZFClass.{u})) (hy : (y : ZFSet.{u}) ∈ T) :
    X.collapseSymmElementaryEmbedding f hM y = f ⟨y.val, hTX hy⟩ := by
  have hy_eq : y = ⟨X.collapse ⟨y.val, hTX hy⟩, Set.mem_range_self _⟩ :=
    Subtype.ext (collapse_eq_of_isTransitive_subset hT hTX (x := ⟨y.val, hTX hy⟩) hy).symm
  conv_lhs => rw [hy_eq]
  rw [collapseSymmElementaryEmbedding_apply_collapse]

/-- An elementary embedding of a small class `X` into a model `M` of Extensionality induces an
elementary embedding of the transitive set `ZFSet.range X.collapse` into `M`. -/
noncomputable def collapseSetSymmElementaryEmbedding [Small.{u} X] {M : Type*}
    [Language.set.Structure M] (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) :
    ZFSet.range X.collapse ↪ₑ[Language.set] M :=
  f.comp (X.collapseSetEquiv ((f.map_sentence set.extensionality).2 hM)).symm.toElementaryEmbedding

/-- The embedding `ZFClass.collapseSetSymmElementaryEmbedding` sends the collapse of `x` to
`f x`. -/
@[simp]
theorem collapseSetSymmElementaryEmbedding_apply_collapse [Small.{u} X] {M : Type*}
    [Language.set.Structure M] (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) (x : X) :
    X.collapseSetSymmElementaryEmbedding f hM ⟨X.collapse x, ZFSet.mem_range_self x⟩ = f x := by
  simp [collapseSetSymmElementaryEmbedding]

/-- On any element of a transitive subclass `T ⊆ X`, `ZFClass.collapseSetSymmElementaryEmbedding`
agrees with `f`. -/
theorem collapseSetSymmElementaryEmbedding_apply_of_isTransitive_subset [Small.{u} X]
    {M : Type*} [Language.set.Structure M] (f : X ↪ₑ[Language.set] M)
    (hM : M ⊨ set.extensionality) (hT : T.IsTransitive) (hTX : T ⊆ X)
    (y : ZFSet.range X.collapse) (hy : (y : ZFSet.{u}) ∈ T) :
    X.collapseSetSymmElementaryEmbedding f hM y = f ⟨y.val, hTX hy⟩ := by
  have hy_eq : y = ⟨X.collapse ⟨y.val, hTX hy⟩, ZFSet.mem_range_self _⟩ :=
    Subtype.ext (collapse_eq_of_isTransitive_subset hT hTX (x := ⟨y.val, hTX hy⟩) hy).symm
  conv_lhs => rw [hy_eq]
  rw [collapseSetSymmElementaryEmbedding_apply_collapse]

end ZFClass

namespace ZFSet

/-- The cardinality of the language of set theory is at most `ℵ₀`. -/
private theorem card_language_set_le_aleph0 : Language.set.card ≤ Cardinal.aleph0 := by
  have : Subsingleton Language.set.Symbols := ⟨by
    rintro (⟨_, e⟩ | ⟨_, r₁⟩) (⟨_, e'⟩ | ⟨_, r₂⟩)
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · cases r₁; cases r₂; rfl⟩
  exact Cardinal.mk_le_aleph0

open Cardinal in
/-- Every countable class of sets is contained in a countable class that embeds elementarily into
the universe via the inclusion map. -/
private theorem exists_countable_elementary_class (s : Set ZFSet.{u}) (hs : s.Countable) :
    ∃ (X : ZFClass.{u}) (_ : Countable X) (f : X ↪ₑ[Language.set] ZFSet.{u}),
      s ⊆ X ∧ ∀ x : X, f x = x := by
  have hs_card : Cardinal.lift.{0} #s ≤ Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{0}) := by
    rw [Cardinal.lift_uzero, Cardinal.lift_aleph0]
    exact Cardinal.le_aleph0_iff_set_countable.2 hs
  have hlang : Cardinal.lift.{0} Language.set.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
    simpa only [Cardinal.lift_le] using card_language_set_le_aleph0
  have : Infinite ZFSet.{u} :=
    Infinite.of_injective (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) fun m n h ↦
      Nat.cast_injective (Ordinal.toZFSet_injective h)
  have hinf : Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #ZFSet.{u} := by
    rw [Cardinal.lift_uzero, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_le_mk ZFSet.{u}
  obtain ⟨S, hsS, hS⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq Language.set s
      (ℵ₀ : Cardinal.{0}) le_rfl hs_card hlang hinf
  let X : ZFClass.{u} := (S : Set ZFSet.{u})
  have hX_count : Countable X :=
    Cardinal.mk_le_aleph0_iff.1 (by simpa [X, Cardinal.lift_aleph0] using hS : #X = ℵ₀).le
  let eXS : X ≃[Language.set] S :=
    { toEquiv := Equiv.refl _
      map_rel' := by
        rintro _ ⟨⟩ v
        rw [relMap_mem_substructure, ZFClass.relMap_mem]
        rfl }
  refine ⟨X, hX_count, S.subtype.comp eXS.toElementaryEmbedding, hsS, fun x ↦ ?_⟩
  simp only [ElementaryEmbedding.comp_apply, Equiv.coe_toElementaryEmbedding]
  rfl

/-- **Countable transitive models**: for every countable transitive set `t`, there exist a
countable transitive set `N` with `t ∈ N` and an elementary embedding
`σ : N ↪ₑ[Language.set] ZFSet` fixing `t` and every member of `t`. -/
theorem exists_countable_transitive_elementaryEmbedding (t : ZFSet.{u}) (ht : t.IsTransitive)
    (htc : (t : Set ZFSet.{u}).Countable) :
    ∃ N : ZFSet.{u}, N.IsTransitive ∧ (N : Set ZFSet.{u}).Countable ∧ t ∈ N ∧
      ∃ σ : N ↪ₑ[Language.set] ZFSet.{u},
        ∀ y : N, (y : ZFSet.{u}) ∈ insert t t → σ y = y := by
  let s : Set ZFSet.{u} := insert t (t : Set ZFSet.{u})
  have hs_trans : ZFClass.IsTransitive s := ZFClass.isTransitive_iff_coe_subset.2 fun x hx y hy ↦ by
    rcases hx with rfl | hx
    · exact Or.inr hy
    · exact Or.inr (ht.mem_trans hy hx)
  obtain ⟨X, hX_count, f, hsS, hf_val⟩ := exists_countable_elementary_class s (htc.insert t)
  let : Countable X := hX_count
  let : Small.{u} X := Countable.toSmall X
  have hZFext : ZFSet.{u} ⊨ set.extensionality := by
    rw [set.realize_extensionality]
    exact fun _ _ h ↦ ZFSet.ext (by simpa only [ZFSet.relMap_mem, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h)
  refine ⟨ZFSet.range X.collapse, X.isTransitive_zfsetRange_collapse, ?_, ?_,
    X.collapseSetSymmElementaryEmbedding f hZFext, ?_⟩
  · rw [coe_range]
    exact Set.countable_range X.collapse
  · have htX : t ∈ X := hsS (Set.mem_insert _ _)
    exact mem_range.2 ⟨⟨t, htX⟩, ZFClass.collapse_eq_of_isTransitive_subset (X := X) hs_trans hsS
      (x := ⟨t, htX⟩) (Set.mem_insert _ _)⟩
  · intro y hy
    have hys : (y : ZFSet.{u}) ∈ s := by
      rcases mem_insert_iff.1 hy with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [X.collapseSetSymmElementaryEmbedding_apply_of_isTransitive_subset (T := s) f hZFext
      hs_trans hsS y hys, hf_val]

/-- There exists a countable transitive set satisfying `Theory.zfc`. -/
theorem exists_countable_transitive_model_zfc :
    ∃ N : ZFSet.{u}, N.IsTransitive ∧ (N : Set ZFSet.{u}).Countable ∧ N ⊨ Theory.zfc := by
  obtain ⟨N, hNt, hNc, -, σ, -⟩ :=
    exists_countable_transitive_elementaryEmbedding ∅ isTransitive_empty (by simp)
  exact ⟨N, hNt, hNc, (σ.theory_model_iff Theory.zfc).2 model_zfc⟩

end ZFSet
