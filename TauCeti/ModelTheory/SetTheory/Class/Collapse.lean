/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.SetTheory.ZFC.Class.Collapse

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
* `ZFClass.collapseEquiv`, `ZFClass.collapseSetEquiv`: the collapse of a class satisfying
  Extensionality as an isomorphism onto a transitive class, or a transitive set when the class is
  small.
* `FirstOrder.Language.ElementaryEmbedding.collapseSymmElementaryEmbedding`,
  `FirstOrder.Language.ElementaryEmbedding.collapseSetSymmElementaryEmbedding`: the elementary
  embedding of the collapse induced by an elementary embedding of a class into a model of
  Extensionality.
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

variable {X : ZFClass.{u}}

/-- The collapse of a class satisfying Extensionality, as an isomorphism of structures onto its
range (a transitive class by `WellFounded.isTransitive_range_collapse` and
`ZFClass.collapse_def`). -/
noncomputable def collapseEquiv (hX : X ⊨ set.extensionality) :
    X ≃[Language.set] (Set.range X.collapse : ZFClass.{u}) :=
  (equivOfEq (congrArg Set.range X.collapse_def.symm)).comp
    (WellFounded.collapseEquiv (r := fun a b : X ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}))
      ZFClass.relMap_mem (realize_extensionality_iff.1 hX))

/-- The isomorphism `ZFClass.collapseEquiv` has underlying map `ZFClass.collapse`. -/
@[simp]
theorem coe_collapseEquiv_apply (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseEquiv hX x : ZFSet.{u}) = X.collapse x := by
  rw [collapseEquiv, Language.Equiv.comp_apply, coe_equivOfEq_apply,
    WellFounded.coe_collapseEquiv_apply, ← X.collapse_def]

/-- The inverse of `ZFClass.collapseEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseEquiv_symm_apply_collapse (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseEquiv hX).symm ⟨X.collapse x, Set.mem_range_self x⟩ = x := by
  have h : (⟨X.collapse x, Set.mem_range_self x⟩ : (Set.range X.collapse : ZFClass.{u})) =
      X.collapseEquiv hX x :=
    Subtype.ext (coe_collapseEquiv_apply hX x).symm
  rw [h, Language.Equiv.symm_apply_apply]

/-- The canonical isomorphism of structures between the set range `ZFSet.range X.collapse` and
the class range `Set.range X.collapse`. -/
private noncomputable def collapseSetRangeEquiv (X : ZFClass.{u}) [Small.{u} X] :
    ZFSet.range X.collapse ≃[Language.set] (Set.range X.collapse : ZFClass.{u}) :=
  (equivOfEq (ZFSet.coe_range X.collapse)).comp (ZFSet.range X.collapse).coeClassEquiv

/-- The isomorphism `collapseSetRangeEquiv` preserves underlying set values. -/
private theorem coe_collapseSetRangeEquiv_apply (X : ZFClass.{u}) [Small.{u} X]
    (y : ZFSet.range X.collapse) :
    (collapseSetRangeEquiv X y : ZFSet.{u}) = y := by
  rw [collapseSetRangeEquiv, Language.Equiv.comp_apply, coe_equivOfEq_apply,
    ZFSet.coe_coeClassEquiv_apply]

/-- The collapse of a small class satisfying Extensionality, as an isomorphism of structures onto
the transitive set `ZFSet.range X.collapse`. -/
noncomputable def collapseSetEquiv [Small.{u} X] (hX : X ⊨ set.extensionality) :
    X ≃[Language.set] ZFSet.range X.collapse :=
  (collapseSetRangeEquiv X).symm.comp (X.collapseEquiv hX)

/-- The isomorphism `ZFClass.collapseSetEquiv` has underlying map `ZFClass.collapse`. -/
@[simp]
theorem coe_collapseSetEquiv_apply [Small.{u} X] (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseSetEquiv hX x : ZFSet.{u}) = X.collapse x := by
  have h := coe_collapseSetRangeEquiv_apply X (X.collapseSetEquiv hX x)
  rw [collapseSetEquiv, Language.Equiv.comp_apply, Language.Equiv.apply_symm_apply,
    coe_collapseEquiv_apply] at h
  exact h.symm

/-- The inverse of `ZFClass.collapseSetEquiv` sends the collapse of `x` to `x`. -/
@[simp]
theorem collapseSetEquiv_symm_apply_collapse [Small.{u} X] (hX : X ⊨ set.extensionality) (x : X) :
    (X.collapseSetEquiv hX).symm ⟨X.collapse x, ZFSet.mem_range_self x⟩ = x := by
  have h : (⟨X.collapse x, ZFSet.mem_range_self x⟩ : ZFSet.range X.collapse) =
      X.collapseSetEquiv hX x :=
    Subtype.ext (coe_collapseSetEquiv_apply hX x).symm
  rw [h, Language.Equiv.symm_apply_apply]

end ZFClass

namespace FirstOrder.Language.ElementaryEmbedding

variable {T X : ZFClass.{u}}

/-- An elementary embedding of a class `X` into a model `M` of Extensionality induces an
elementary embedding of the transitive class `Set.range X.collapse` into `M`. -/
noncomputable def collapseSymmElementaryEmbedding {M : Type*} [Language.set.Structure M]
    (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) :
    (Set.range X.collapse : ZFClass.{u}) ↪ₑ[Language.set] M :=
  f.comp (X.collapseEquiv ((f.map_sentence set.extensionality).2 hM)).symm.toElementaryEmbedding

/-- The embedding `FirstOrder.Language.ElementaryEmbedding.collapseSymmElementaryEmbedding` sends
the collapse of `x` to `f x`. -/
@[simp]
theorem collapseSymmElementaryEmbedding_apply_collapse {M : Type*} [Language.set.Structure M]
    (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) (x : X) :
    f.collapseSymmElementaryEmbedding hM ⟨X.collapse x, Set.mem_range_self x⟩ = f x := by
  simp [collapseSymmElementaryEmbedding]

/-- On any element of a transitive subclass `T ⊆ X`,
`FirstOrder.Language.ElementaryEmbedding.collapseSymmElementaryEmbedding` agrees with `f`. -/
theorem collapseSymmElementaryEmbedding_apply_of_isTransitive_subset
    {M : Type*} [Language.set.Structure M] (f : X ↪ₑ[Language.set] M)
    (hM : M ⊨ set.extensionality) (hT : T.IsTransitive) (hTX : T ⊆ X)
    (y : (Set.range X.collapse : ZFClass.{u})) (hy : (y : ZFSet.{u}) ∈ T) :
    f.collapseSymmElementaryEmbedding hM y = f ⟨y.val, hTX hy⟩ := by
  have hy_eq : y = ⟨X.collapse ⟨y.val, hTX hy⟩, Set.mem_range_self _⟩ :=
    Subtype.ext (ZFClass.collapse_eq_of_isTransitive_subset hT hTX (x := ⟨y.val, hTX hy⟩) hy).symm
  conv_lhs => rw [hy_eq]
  rw [collapseSymmElementaryEmbedding_apply_collapse]

/-- An elementary embedding of a small class `X` into a model `M` of Extensionality induces an
elementary embedding of the transitive set `ZFSet.range X.collapse` into `M`. -/
noncomputable def collapseSetSymmElementaryEmbedding [Small.{u} X] {M : Type*}
    [Language.set.Structure M] (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) :
    ZFSet.range X.collapse ↪ₑ[Language.set] M :=
  (f.collapseSymmElementaryEmbedding hM).comp
    (ZFClass.collapseSetRangeEquiv X).toElementaryEmbedding

/-- The embedding `FirstOrder.Language.ElementaryEmbedding.collapseSetSymmElementaryEmbedding`
sends the collapse of `x` to `f x`. -/
@[simp]
theorem collapseSetSymmElementaryEmbedding_apply_collapse [Small.{u} X] {M : Type*}
    [Language.set.Structure M] (f : X ↪ₑ[Language.set] M) (hM : M ⊨ set.extensionality) (x : X) :
    f.collapseSetSymmElementaryEmbedding hM ⟨X.collapse x, ZFSet.mem_range_self x⟩ = f x := by
  have h := ZFClass.collapseSetEquiv_symm_apply_collapse
    ((f.map_sentence set.extensionality).2 hM) x
  rw [ZFClass.collapseSetEquiv, Equiv.comp_symm, Equiv.symm_symm, Equiv.comp_apply] at h
  rw [collapseSetSymmElementaryEmbedding, collapseSymmElementaryEmbedding,
    ElementaryEmbedding.comp_apply, ElementaryEmbedding.comp_apply,
    Equiv.coe_toElementaryEmbedding, Equiv.coe_toElementaryEmbedding, h]

/-- On any element of a transitive subclass `T ⊆ X`,
`FirstOrder.Language.ElementaryEmbedding.collapseSetSymmElementaryEmbedding` agrees with `f`. -/
theorem collapseSetSymmElementaryEmbedding_apply_of_isTransitive_subset [Small.{u} X]
    {M : Type*} [Language.set.Structure M] (f : X ↪ₑ[Language.set] M)
    (hM : M ⊨ set.extensionality) (hT : T.IsTransitive) (hTX : T ⊆ X)
    (y : ZFSet.range X.collapse) (hy : (y : ZFSet.{u}) ∈ T) :
    f.collapseSetSymmElementaryEmbedding hM y = f ⟨y.val, hTX hy⟩ := by
  rw [collapseSetSymmElementaryEmbedding, ElementaryEmbedding.comp_apply,
    Equiv.coe_toElementaryEmbedding]
  have hy' : (ZFClass.collapseSetRangeEquiv X y : ZFSet.{u}) = y :=
    ZFClass.coe_collapseSetRangeEquiv_apply X y
  have := f.collapseSymmElementaryEmbedding_apply_of_isTransitive_subset hM hT hTX
    (ZFClass.collapseSetRangeEquiv X y) (hy' ▸ hy)
  exact this.trans (congrArg f (Subtype.ext hy'))

end FirstOrder.Language.ElementaryEmbedding

namespace ZFSet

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
  obtain ⟨X, hX_count, hsS, f, hf_val⟩ := ZFClass.exists_countable_elementary_class s (htc.insert t)
  have : Countable X := hX_count.to_subtype
  have : Small.{u} X := Countable.toSmall X
  have hZFext : ZFSet.{u} ⊨ set.extensionality := (Theory.zf_model_iff.1 inferInstance).1
  refine ⟨ZFSet.range X.collapse, X.isTransitive_zfsetRange_collapse, ?_, ?_,
    f.collapseSetSymmElementaryEmbedding hZFext, ?_⟩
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
    rw [f.collapseSetSymmElementaryEmbedding_apply_of_isTransitive_subset (T := s) hZFext
      hs_trans hsS y hys, hf_val]

/-- There exists a countable transitive set satisfying `Theory.zfc`. -/
theorem exists_countable_transitive_model_zfc :
    ∃ N : ZFSet.{u}, N.IsTransitive ∧ (N : Set ZFSet.{u}).Countable ∧ N ⊨ Theory.zfc := by
  obtain ⟨N, hNt, hNc, -, σ, -⟩ :=
    exists_countable_transitive_elementaryEmbedding ∅ isTransitive_empty (by simp)
  exact ⟨N, hNt, hNc, (σ.theory_model_iff Theory.zfc).2 model_zfc⟩

end ZFSet
