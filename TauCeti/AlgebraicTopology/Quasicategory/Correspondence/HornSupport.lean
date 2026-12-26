/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ConeRange
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ProperIntervals
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Join

/-!
# Support of an inner horn of interval diagrams

A chain lying over the horn omits some endpoint other than the missing
face index. The two outside faces cover the entire punctured base. The
other faces form a cone on the union of their punctured parts.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] [BoundedOrder α] {k : α}

/-- Chains all of whose endpoints lie in the given set. -/
def supportedFace (S : Set α) : (nerve (Poset.{u} α)).Subcomplex :=
  fullEnhancedSubcategory _ fun x ↦ supported S (nerveEquiv x)

omit [BoundedOrder α] in
lemma mem_supportedFace (S : Set α) {n : ℕ} (s : (nerve (Poset.{u} α)) _⦋n⦌) :
    s ∈ (supportedFace S).obj _ ↔ ∀ j, supported S (s.obj j) :=
  mem_fullEnhancedSubcategory_obj_iff_forall_fin _ _

/-- If both extremities are retained, the corresponding face is the cone
on its punctured part. -/
lemma range_subcone_face (S : Set α) (hl : ⊥ ∈ S) (hr : ⊤ ∈ S) :
    Subcomplex.range (nerveCone.subcone (least.{u} α) (face S)) = supportedFace S := by
  apply le_antisymm
  · rw [nerveCone.subcone_eq, supportedFace, join.range_le_fullEnhancedSubcategory_iff,
      nerveCone.inl_extend, nerveCone.inr_extend, range_le_fullEnhancedSubcategory_iff,
      range_le_fullEnhancedSubcategory_iff]
    exact ⟨fun _ ↦ ⟨hl, hr⟩, fun w ↦ w.property 0⟩
  · have h := nerveCone.range_le_subcone (supportedFace.{u} S).ι (face S)
    refine (Subfunctor.range_ι _).symm.le.trans (h ?_)
    intro Y j g e
    rintro ⟨⟨n⟩⟩ _ ⟨s, rfl⟩
    have hs : ((g ≫ (base α).ι).app _ s) ∈ (supportedFace S).obj _ := by
      rw [← e]
      exact (j.app _ s).property
    exact (mem_supportedFace S _).mp hs

/-- A horn misses one face, indexed by the interior point kept fixed. -/
def hornSupport (k : α) : (nerve (Poset.{u} α)).Subcomplex where
  obj _ := {s | ∃ r : α, r ≠ k ∧ ∀ i, supported {r}ᶜ (s.obj i)}
  map θ _ h := by
    obtain ⟨r, hr, hs⟩ := h
    exact ⟨r, hr, fun i ↦ hs (θ.unop.toOrderHom i)⟩

omit [BoundedOrder α] in
lemma mem_hornSupport {n : ℕ} (s : (nerve (Poset.{u} α)) _⦋n⦌) :
    s ∈ (hornSupport k).obj _ ↔ ∃ r : α, r ≠ k ∧ ∀ i, supported {r}ᶜ (s.obj i) :=
  Iff.rfl

/-- Indices of the prescribed interior faces. -/
def Interior (k : α) := {r : α // r ≠ ⊥ ∧ r ≠ ⊤ ∧ r ≠ k}

instance [Finite α] : Finite (Interior k) := by unfold Interior; infer_instance

/-- The union of the prescribed interior faces on proper intervals. -/
noncomputable def partialBase (k : α) : (base.{u} α : SSet).Subcomplex :=
  ⨆ r : Interior k, face {r.val}ᶜ

omit [BoundedOrder α] in
lemma supportedFace_le_hornSupport {r : α} (hr : r ≠ k) :
    supportedFace.{u} {r}ᶜ ≤ hornSupport k := by
  rintro ⟨⟨n⟩⟩ s hs
  exact ⟨r, hr, (mem_supportedFace _ s).mp hs⟩

/-- Every chain in the punctured base omits an outside endpoint. -/
lemma base_le_hornSupport (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤) :
    base.{u} α ≤ hornSupport k := by
  rintro ⟨⟨n⟩⟩ s hs
  have ht := (nerveCone.mem_base s (least α)).mp hs 0
  by_cases h : (OrderDual.ofDual (s.obj 0).down).fst = ⊥
  · have h' : (OrderDual.ofDual (s.obj 0).down).snd ≠ ⊤ := fun e ↦
      ht (ULift.ext (OrderDual.ofDual.injective
        (NonemptyInterval.toProd_injective (Prod.ext h e))))
    refine ⟨⊤, Ne.symm hk₁, fun i ↦ ?_⟩
    have he := (s.monotone (Fin.zero_le i)).2
    have hn : (OrderDual.ofDual (s.obj i).down).snd ≠ ⊤ :=
      fun e ↦ h' (le_antisymm le_top (e ▸ he))
    exact ⟨fun e ↦ hn (le_antisymm le_top (e ▸ (OrderDual.ofDual (s.obj i).down).fst_le_snd)),
      hn⟩
  · refine ⟨⊥, Ne.symm hk₀, fun i ↦ ?_⟩
    have he := (s.monotone (Fin.zero_le i)).1
    have hn : (OrderDual.ofDual (s.obj i).down).fst ≠ ⊥ :=
      fun e ↦ h (le_antisymm (e ▸ he) bot_le)
    exact ⟨hn, fun e ↦ hn (le_antisymm (e ▸ (OrderDual.ofDual (s.obj i).down).fst_le_snd)
      bot_le)⟩

/-- The support of an inner horn is the base together with a partial cone.
The hypothesis on the interior faces excludes the two-dimensional case. -/
theorem hornSupport_eq [Finite α] [Nonempty (Interior k)] (hk₀ : k ≠ ⊥) (hk₁ : k ≠ ⊤) :
    hornSupport.{u} k = base α ⊔
      Subcomplex.range (nerveCone.extend ((partialBase k).ι ≫ (base α).ι) (least α)) := by
  rw [← nerveCone.subcone_eq]
  apply le_antisymm
  · rintro ⟨⟨n⟩⟩ s ⟨r, hr, hs⟩
    by_cases he : r = ⊥ ∨ r = ⊤
    · left
      apply (nerveCone.mem_base s (least α)).mpr
      intro i hi
      have hh := hs i
      rw [hi] at hh
      exact he.elim (fun e ↦ hh.1 e.symm) (fun e ↦ hh.2 e.symm)
    · right
      have ha : r ≠ ⊥ := fun e ↦ he (.inl e)
      have hb : r ≠ ⊤ := fun e ↦ he (.inr e)
      have hh : s ∈ (supportedFace {r}ᶜ).obj _ := (mem_supportedFace _ _).mpr hs
      rw [← range_subcone_face _ (Ne.symm ha) (Ne.symm hb)] at hh
      exact (nerveCone.range_subcone_mono (least α)
        (le_iSup (fun t : Interior k ↦ face {t.val}ᶜ) ⟨r, ha, hb, hr⟩)) _ hh
  · refine sup_le (base_le_hornSupport hk₀ hk₁) ?_
    apply nerveCone.range_subcone_iSup_le
    intro r
    rw [range_subcone_face _ (Ne.symm r.property.1) (Ne.symm r.property.2.1)]
    exact supportedFace_le_hornSupport r.property.2.2

end SSet.properIntervals
