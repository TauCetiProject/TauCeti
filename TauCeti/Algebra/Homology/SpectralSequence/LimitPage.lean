/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.CategoryTheory.Subobject.Limits
import Mathlib.Order.Bounds.OrderIso
import TauCeti.Order.Bounds.Basic

/-!
# The limit page of a spectral sequence

When the cycle tower `{Z_r(pq) | r ≥ r₀}` has a greatest lower bound `Z_∞(pq)` and the boundary
tower `{B_r(pq) | r ≥ r₀}` has a least upper bound `B_∞(pq)` in `Subobject ((E.page r₀).X pq)`
(`HasLimitPageAt`), we have `B_∞(pq) ≤ Z_∞(pq)` and define the **limit page**
`E_∞(pq) = cokernel (Subobject.ofLE B_∞(pq) Z_∞(pq))` (`limitPage`, `limitPagePresentation`,
`limitPageπ`, `limitPageDesc`, `limitPageIsCokernel`).

* Existence at stabilising positions (`hasLimitPageAt_of_stabilisesAt`,
  `hasLimitPageAt_of_isZero_page_X`, `limitPageIsoPageX`) and globally under
  `[HasCountableProducts C] [HasCountableCoproducts C]`
  (`hasLimitPageAt_of_hasCountableProducts_of_hasCountableCoproducts`).
* Functoriality (`Hom.limitPageMap`, `limitPageIsoOfIso`, `limitPageFunctor`), rebasing invariance
  (`hasLimitPageAt_fromPage_iff`, `limitPageIsoFromPage`), and vanishing propagation
  (`isZero_limitPage_of_isZero_page_X`).

## References

* Stacks Project, Tag 011O (Definition 12.20.2).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001.
-/

public section

open CategoryTheory Limits
open TauCeti (SubquotientPresentation)

namespace CategoryTheory.SpectralSequence

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Defs

variable (E : SpectralSequence C c r₀) (pq : κ)

/-- `E` *has infinite cycles at `pq`* if the cycle tower `{Z_r(pq) | r ≥ r₀}` has a GLB in
`Subobject ((E.page r₀).X pq)`. -/
class HasInfiniteCyclesAt : Prop where
  exists_isGLB :
    ∃ Z, IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z

/-- `E` *has infinite boundaries at `pq`* if the boundary tower `{B_r(pq) | r ≥ r₀}` has a LUB in
`Subobject ((E.page r₀).X pq)`. -/
class HasInfiniteBoundariesAt : Prop where
  exists_isLUB :
    ∃ B, IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) B

/-- `E` *has a limit page at `pq`* if it has both infinite cycles and infinite boundaries at `pq`.
-/
class HasLimitPageAt : Prop extends E.HasInfiniteCyclesAt pq, E.HasInfiniteBoundariesAt pq

section Cycles

variable [E.HasInfiniteCyclesAt pq]

/-- The infinite-cycle subobject `Z_∞(pq) = ⋀_{r ≥ r₀} Z_r(pq)`. -/
noncomputable def infiniteCycles : Subobject ((E.page r₀).X pq) :=
  (HasInfiniteCyclesAt.exists_isGLB (E := E) (pq := pq)).choose

theorem isGLB_infiniteCycles :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (E.infiniteCycles pq) :=
  (HasInfiniteCyclesAt.exists_isGLB (E := E) (pq := pq)).choose_spec

theorem infiniteCycles_eq_of_isGLB {Z : Subobject ((E.page r₀).X pq)}
    (hZ : IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z) :
    E.infiniteCycles pq = Z := (E.isGLB_infiniteCycles pq).unique hZ

theorem infiniteCycles_le_cyclesSubobject (r : ℤ) (hr : r₀ ≤ r := by lia) :
    E.infiniteCycles pq ≤ E.cyclesSubobject pq r hr :=
  (E.isGLB_infiniteCycles pq).1 ⟨⟨r, hr⟩, rfl⟩

theorem le_infiniteCycles_iff {S : Subobject ((E.page r₀).X pq)} :
    S ≤ E.infiniteCycles pq ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), S ≤ E.cyclesSubobject pq r hr :=
  ⟨fun h r hr ↦ h.trans (E.infiniteCycles_le_cyclesSubobject pq r hr),
   fun h ↦ (E.isGLB_infiniteCycles pq).2 fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ h r hr⟩

end Cycles

section Boundaries

variable [E.HasInfiniteBoundariesAt pq]

/-- The infinite-boundary subobject `B_∞(pq) = ⋁_{r ≥ r₀} B_r(pq)`. -/
noncomputable def infiniteBoundaries : Subobject ((E.page r₀).X pq) :=
  (HasInfiniteBoundariesAt.exists_isLUB (E := E) (pq := pq)).choose

theorem isLUB_infiniteBoundaries :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (E.infiniteBoundaries pq) :=
  (HasInfiniteBoundariesAt.exists_isLUB (E := E) (pq := pq)).choose_spec

theorem infiniteBoundaries_eq_of_isLUB {B : Subobject ((E.page r₀).X pq)}
    (hB : IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      B) :
    E.infiniteBoundaries pq = B := (E.isLUB_infiniteBoundaries pq).unique hB

theorem boundariesSubobject_le_infiniteBoundaries (r : ℤ) (hr : r₀ ≤ r := by lia) :
    E.boundariesSubobject pq r hr ≤ E.infiniteBoundaries pq :=
  (E.isLUB_infiniteBoundaries pq).1 ⟨⟨r, hr⟩, rfl⟩

theorem infiniteBoundaries_le_iff {S : Subobject ((E.page r₀).X pq)} :
    E.infiniteBoundaries pq ≤ S ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), E.boundariesSubobject pq r hr ≤ S :=
  ⟨fun h r hr ↦ (E.boundariesSubobject_le_infiniteBoundaries pq r hr).trans h,
   fun h ↦ (E.isLUB_infiniteBoundaries pq).2 fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ h r hr⟩

end Boundaries

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]

/-- Infinite boundaries lie inside infinite cycles: `B_∞(pq) ≤ Z_∞(pq)`. -/
theorem infiniteBoundaries_le_infiniteCycles : E.infiniteBoundaries pq ≤ E.infiniteCycles pq :=
  (E.infiniteBoundaries_le_iff pq).mpr fun r₁ h₁ ↦ (E.le_infiniteCycles_iff pq).mpr fun r₂ h₂ ↦
    E.boundariesSubobject_le_cyclesSubobject pq r₁ r₂ h₁ h₂

/-- The limit page object `E_∞(pq) = Z_∞(pq) / B_∞(pq)` at position `pq`. -/
noncomputable def limitPage : C :=
  cokernel (Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
    (E.infiniteBoundaries_le_infiniteCycles pq))

/-- The canonical subquotient presentation of `E.limitPage pq` inside `(E.page r₀).X pq`. -/
noncomputable def limitPagePresentation :
    SubquotientPresentation ((E.page r₀).X pq) (E.limitPage pq) :=
  SubquotientPresentation.quotient (E.infiniteBoundaries pq) (E.infiniteCycles pq)
    (E.infiniteBoundaries_le_infiniteCycles pq)

@[simp]
theorem limitPagePresentation_B : (E.limitPagePresentation pq).B = E.infiniteBoundaries pq := by
  rw [limitPagePresentation, SubquotientPresentation.quotient_B]

@[simp]
theorem limitPagePresentation_Z : (E.limitPagePresentation pq).Z = E.infiniteCycles pq := by
  rw [limitPagePresentation, SubquotientPresentation.quotient_Z]

/-- The canonical projection `Z_∞(pq) ⟶ E_∞(pq)` out of the infinite cycle subobject. -/
noncomputable def limitPageπ : (E.infiniteCycles pq : C) ⟶ E.limitPage pq :=
  (Subobject.isoOfEq _ _ (E.limitPagePresentation_Z pq).symm).hom ≫
    (E.limitPagePresentation pq).π

@[reassoc]
theorem limitPageπ_eq :
    E.limitPageπ pq =
      Subobject.ofLE _ _ (E.limitPagePresentation_Z pq).ge ≫ (E.limitPagePresentation pq).π := by
  rw [limitPageπ, Subobject.isoOfEq_hom]

instance : Epi (E.limitPageπ pq) := by
  rw [limitPageπ]
  infer_instance

private theorem ofLE_infiniteBoundaries_comp_isoOfEq_hom :
    Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
        (E.infiniteBoundaries_le_infiniteCycles pq) ≫
      (Subobject.isoOfEq (E.infiniteCycles pq) (E.limitPagePresentation pq).Z
        (E.limitPagePresentation_Z pq).symm).hom =
      (Subobject.isoOfEq (E.infiniteBoundaries pq) (E.limitPagePresentation pq).B
          (E.limitPagePresentation_B pq).symm).hom ≫
        Subobject.ofLE (E.limitPagePresentation pq).B (E.limitPagePresentation pq).Z
          (E.limitPagePresentation pq).le := by
  simp only [Subobject.isoOfEq_hom, Subobject.ofLE_comp_ofLE]

@[reassoc (attr := simp)]
theorem ofLE_limitPageπ :
    Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
        (E.infiniteBoundaries_le_infiniteCycles pq) ≫ E.limitPageπ pq = 0 := by
  rw [limitPageπ, reassoc_of% E.ofLE_infiniteBoundaries_comp_isoOfEq_hom,
    SubquotientPresentation.ofLE_π, comp_zero]

/-- Descend a morphism out of `Z_∞(pq)` that vanishes on `B_∞(pq)` to `E_∞(pq)`. -/
noncomputable def limitPageDesc {Y : C} (f : (E.infiniteCycles pq : C) ⟶ Y)
    (hf : Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
        (E.infiniteBoundaries_le_infiniteCycles pq) ≫ f = 0) :
    E.limitPage pq ⟶ Y :=
  (E.limitPagePresentation pq).desc
    ((Subobject.isoOfEq _ _ (E.limitPagePresentation_Z pq).symm).inv ≫ f)
    (by
      have h :
          Subobject.ofLE (E.limitPagePresentation pq).B (E.limitPagePresentation pq).Z
              (E.limitPagePresentation pq).le ≫
            (Subobject.isoOfEq (E.infiniteCycles pq) (E.limitPagePresentation pq).Z
              (E.limitPagePresentation_Z pq).symm).inv =
            (Subobject.isoOfEq (E.infiniteBoundaries pq) (E.limitPagePresentation pq).B
                (E.limitPagePresentation_B pq).symm).inv ≫
              Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
                (E.infiniteBoundaries_le_infiniteCycles pq) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
          E.ofLE_infiniteBoundaries_comp_isoOfEq_hom]
      rw [reassoc_of% h, hf, comp_zero])

@[reassoc (attr := simp)]
theorem limitPageπ_desc {Y : C} (f : (E.infiniteCycles pq : C) ⟶ Y)
    (hf : Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
        (E.infiniteBoundaries_le_infiniteCycles pq) ≫ f = 0) :
    E.limitPageπ pq ≫ E.limitPageDesc pq f hf = f := by
  rw [limitPageπ, Category.assoc, limitPageDesc, SubquotientPresentation.π_desc,
    Iso.hom_inv_id_assoc]

/-- Morphisms out of `E.limitPage pq` are determined by precomposition with `E.limitPageπ pq`. -/
@[ext]
theorem limitPage_hom_ext {Y : C} {g₁ g₂ : E.limitPage pq ⟶ Y}
    (h : E.limitPageπ pq ≫ g₁ = E.limitPageπ pq ≫ g₂) : g₁ = g₂ :=
  (cancel_epi (E.limitPageπ pq)).mp h

/-- Descending `E.limitPageπ pq` out of `E.limitPage pq` gives the identity morphism. -/
@[simp]
theorem limitPageDesc_limitPageπ :
    E.limitPageDesc pq (E.limitPageπ pq) (E.ofLE_limitPageπ pq) = 𝟙 (E.limitPage pq) := by
  ext1
  simp

/-- `E.limitPageπ pq` is a cokernel of the inclusion `B_∞(pq) ⟶ Z_∞(pq)`. -/
noncomputable def limitPageIsCokernel :
    IsColimit (CokernelCofork.ofπ (E.limitPageπ pq) (E.ofLE_limitPageπ pq)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun f hf ↦ E.limitPageDesc pq f hf)
    (fun f hf ↦ E.limitPageπ_desc pq f hf)
    (fun f hf m hm ↦ E.limitPage_hom_ext pq (by rw [hm, E.limitPageπ_desc]))

/-- The limit page `E_∞(pq)` vanishes if and only if `B_∞(pq) = Z_∞(pq)`. -/
theorem isZero_limitPage_iff_infiniteBoundaries_eq_infiniteCycles :
    IsZero (E.limitPage pq) ↔ E.infiniteBoundaries pq = E.infiniteCycles pq := by
  simpa using (E.limitPagePresentation pq).isZero_iff_B_eq_Z

/-- If `(E.page r).X pq` vanishes on some page `r ≥ r₀`, then `E_∞(pq)` vanishes. -/
theorem isZero_limitPage_of_isZero_page_X (r : ℤ) (hr : r₀ ≤ r) (h : IsZero ((E.page r hr).X pq)) :
    IsZero (E.limitPage pq) :=
  (E.isZero_limitPage_iff_infiniteBoundaries_eq_infiniteCycles pq).mpr <|
    le_antisymm (E.infiniteBoundaries_le_infiniteCycles pq) <|
      (E.infiniteCycles_le_cyclesSubobject pq r hr).trans <|
        ((E.isZero_page_X_iff pq r hr).mp h).symm.trans_le
          (E.boundariesSubobject_le_infiniteBoundaries pq r hr)

end Defs

section Existence

variable (E : SpectralSequence C c r₀) (pq : κ)

/-- If differentials leaving `pq` vanish from page `s` onward, `Z_s(pq)` is the cycle GLB. -/
theorem isGLB_cyclesSubobject_of_forall_dFrom_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dFrom pq = 0) :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (E.cyclesSubobject pq s hs) :=
  ⟨fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ (le_total s r).elim
      (fun hsr ↦ (E.cyclesSubobject_eq_of_forall_dFrom_eq_zero pq hs h r hsr).ge)
      (fun hrs ↦ E.cyclesSubobject_anti pq hr hrs),
   fun _ hM ↦ hM ⟨⟨s, hs⟩, rfl⟩⟩

/-- If differentials entering `pq` vanish from page `s` onward, `B_s(pq)` is the boundary LUB. -/
theorem isLUB_boundariesSubobject_of_forall_dTo_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dTo pq = 0) :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (E.boundariesSubobject pq s hs) :=
  ⟨fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ (le_total s r).elim
      (fun hsr ↦ (E.boundariesSubobject_eq_of_forall_dTo_eq_zero pq hs h r hsr).le)
      (fun hrs ↦ E.boundariesSubobject_mono pq hr hrs),
   fun _ hM ↦ hM ⟨⟨s, hs⟩, rfl⟩⟩

/-- Regularity at `pq` implies that the greatest lower bound `Z_∞(pq)` exists. -/
theorem exists_isGLB_cyclesSubobject_of_isRegularAt (h : E.IsRegularAt pq) :
    ∃ Z, IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z := by
  obtain ⟨s, hs, h⟩ := (E.isRegularAt_iff pq).mp h
  exact ⟨E.cyclesSubobject pq s hs, E.isGLB_cyclesSubobject_of_forall_dFrom_eq_zero pq hs h⟩

/-- Coregularity at `pq` implies that the least upper bound `B_∞(pq)` exists. -/
theorem exists_isLUB_boundariesSubobject_of_isCoregularAt (h : E.IsCoregularAt pq) :
    ∃ B, IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦
      E.boundariesSubobject pq r.val r.property) B := by
  obtain ⟨s, hs, h⟩ := (E.isCoregularAt_iff pq).mp h
  exact ⟨E.boundariesSubobject pq s hs, E.isLUB_boundariesSubobject_of_forall_dTo_eq_zero pq hs h⟩

/-- Regularity at `pq` implies `E.HasInfiniteCyclesAt pq`. -/
theorem hasInfiniteCyclesAt_of_isRegularAt (h : E.IsRegularAt pq) : E.HasInfiniteCyclesAt pq where
  exists_isGLB := E.exists_isGLB_cyclesSubobject_of_isRegularAt pq h

/-- Coregularity at `pq` implies `E.HasInfiniteBoundariesAt pq`. -/
theorem hasInfiniteBoundariesAt_of_isCoregularAt (h : E.IsCoregularAt pq) :
    E.HasInfiniteBoundariesAt pq where
  exists_isLUB := E.exists_isLUB_boundariesSubobject_of_isCoregularAt pq h

/-- If `E` is both regular and coregular at `pq`, then `E` has a limit page at `pq`. -/
theorem hasLimitPageAt_of_isRegularAt_of_isCoregularAt (hreg : E.IsRegularAt pq)
    (hcoreg : E.IsCoregularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := E.hasInfiniteCyclesAt_of_isRegularAt pq hreg
  toHasInfiniteBoundariesAt := E.hasInfiniteBoundariesAt_of_isCoregularAt pq hcoreg

/-- If `E` stabilises at `pq` from page `s`, then `E` has a limit page at `pq`. -/
theorem hasLimitPageAt_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs) :
    E.HasLimitPageAt pq :=
  E.hasLimitPageAt_of_isRegularAt_of_isCoregularAt pq h.isRegularAt h.isCoregularAt

/-- If `(E.page r hr).X pq` vanishes on some page `r ≥ r₀`, then `E` has a limit page at `pq`. -/
theorem hasLimitPageAt_of_isZero_page_X {r : ℤ} (hr : r₀ ≤ r) (h : IsZero ((E.page r hr).X pq)) :
    E.HasLimitPageAt pq :=
  E.hasLimitPageAt_of_stabilisesAt pq hr (E.stabilisesAt_of_isZero_page_X pq r hr h)

/-- If differentials leaving `pq` vanish from page `s` onward, `Z_∞(pq) = Z_s(pq)`. -/
theorem infiniteCycles_eq_of_forall_dFrom_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dFrom pq = 0)
    [E.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq = E.cyclesSubobject pq s hs :=
  E.infiniteCycles_eq_of_isGLB pq (E.isGLB_cyclesSubobject_of_forall_dFrom_eq_zero pq hs h)

/-- If differentials entering `pq` vanish from page `s` onward, `B_∞(pq) = B_s(pq)`. -/
theorem infiniteBoundaries_eq_of_forall_dTo_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dTo pq = 0)
    [E.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq = E.boundariesSubobject pq s hs :=
  E.infiniteBoundaries_eq_of_isLUB pq (E.isLUB_boundariesSubobject_of_forall_dTo_eq_zero pq hs h)

/-- At a stabilising position `pq` from page `s`, `Z_∞(pq) = Z_s(pq)`. -/
theorem infiniteCycles_eq_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs)
    [E.HasInfiniteCyclesAt pq] : E.infiniteCycles pq = E.cyclesSubobject pq s hs :=
  E.infiniteCycles_eq_of_forall_dFrom_eq_zero pq hs fun _ ↦ h.dFrom_eq_zero

/-- At a stabilising position `pq` from page `s`, `B_∞(pq) = B_s(pq)`. -/
theorem infiniteBoundaries_eq_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs)
    [E.HasInfiniteBoundariesAt pq] : E.infiniteBoundaries pq = E.boundariesSubobject pq s hs :=
  E.infiniteBoundaries_eq_of_forall_dTo_eq_zero pq hs fun _ ↦ h.dTo_eq_zero

/-- With countable products, `kernelSubobject (Pi.lift (cokernel.π (Z_r).arrow))` is `Z_∞`. -/
theorem isGLB_cyclesSubobject_kernelSubobject_piLift [HasCountableProducts C] :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (kernelSubobject (Pi.lift fun r : {r : ℤ // r₀ ≤ r} ↦
        cokernel.π (E.cyclesSubobject pq r.val r.property).arrow)) :=
  Subobject.isGLB_kernelSubobject_piLift_of_isNormalMonoCategory
    (fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)

/-- With countable coproducts, `imageSubobject (Sigma.desc (B_r).arrow)` is the boundary LUB. -/
theorem isLUB_boundariesSubobject_imageSubobject_sigmaDesc [HasCountableCoproducts C] :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (imageSubobject (Sigma.desc fun r : {r : ℤ // r₀ ≤ r} ↦
        (E.boundariesSubobject pq r.val r.property).arrow)) :=
  Subobject.isLUB_imageSubobject_sigmaDesc
    (fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)

/-- Explicit presentation of `Z_∞(pq)` in an abelian category with countable products. -/
theorem infiniteCycles_eq_kernelSubobject_piLift [HasCountableProducts C]
    [E.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq = kernelSubobject (Pi.lift fun r : {r : ℤ // r₀ ≤ r} ↦
      cokernel.π (E.cyclesSubobject pq r.val r.property).arrow) :=
  E.infiniteCycles_eq_of_isGLB pq (E.isGLB_cyclesSubobject_kernelSubobject_piLift pq)

/-- Explicit presentation of `B_∞(pq)` in an abelian category with countable coproducts. -/
theorem infiniteBoundaries_eq_imageSubobject_sigmaDesc [HasCountableCoproducts C]
    [E.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq = imageSubobject (Sigma.desc fun r : {r : ℤ // r₀ ≤ r} ↦
      (E.boundariesSubobject pq r.val r.property).arrow) :=
  E.infiniteBoundaries_eq_of_isLUB pq (E.isLUB_boundariesSubobject_imageSubobject_sigmaDesc pq)

/-- With countable products, every spectral sequence has infinite cycles everywhere. -/
instance hasInfiniteCyclesAt_of_hasCountableProducts [HasCountableProducts C] :
    E.HasInfiniteCyclesAt pq where
  exists_isGLB := ⟨_, E.isGLB_cyclesSubobject_kernelSubobject_piLift pq⟩

/-- With countable coproducts, every spectral sequence has infinite boundaries everywhere. -/
instance hasInfiniteBoundariesAt_of_hasCountableCoproducts [HasCountableCoproducts C] :
    E.HasInfiniteBoundariesAt pq where
  exists_isLUB := ⟨_, E.isLUB_boundariesSubobject_imageSubobject_sigmaDesc pq⟩

/-- With countable products and coproducts, every spectral sequence has a limit page everywhere. -/
instance hasLimitPageAt_of_hasCountableProducts_of_hasCountableCoproducts
    [HasCountableProducts C] [HasCountableCoproducts C] : E.HasLimitPageAt pq where

/-- If `E` is regular at `pq` and `C` has countable coproducts, `E` has a limit page at `pq`. -/
theorem hasLimitPageAt_of_isRegularAt_of_hasCountableCoproducts [HasCountableCoproducts C]
    (hreg : E.IsRegularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := E.hasInfiniteCyclesAt_of_isRegularAt pq hreg

/-- If `E` is coregular at `pq` and `C` has countable products, `E` has a limit page at `pq`. -/
theorem hasLimitPageAt_of_hasCountableProducts_of_isCoregularAt [HasCountableProducts C]
    (hcoreg : E.IsCoregularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteBoundariesAt := E.hasInfiniteBoundariesAt_of_isCoregularAt pq hcoreg

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]

/-- At a stabilising position `pq` from page `s`, the boundary subobject of `limitPagePresentation`
agrees with that of `pagePresentation` at page `s`. -/
theorem limitPagePresentation_B_eq_pagePresentation_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) :
    (E.limitPagePresentation pq).B = (E.pagePresentation pq s hs).B := by
  rw [limitPagePresentation_B, pagePresentation_B, E.infiniteBoundaries_eq_of_stabilisesAt pq hs h]

/-- At a stabilising position `pq` from page `s`, the cycle subobject of `limitPagePresentation`
agrees with that of `pagePresentation` at page `s`. -/
theorem limitPagePresentation_Z_eq_pagePresentation_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) :
    (E.limitPagePresentation pq).Z = (E.pagePresentation pq s hs).Z := by
  rw [limitPagePresentation_Z, pagePresentation_Z, E.infiniteCycles_eq_of_stabilisesAt pq hs h]

/-- At a stabilising position `pq` from page `s`, the canonical iso `E.limitPage pq ≅ E_s(pq)`. -/
noncomputable def limitPageIsoPageX (s : ℤ) (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs) :
    E.limitPage pq ≅ (E.page s hs).X pq :=
  (E.limitPagePresentation pq).isoOfEq (E.pagePresentation pq s hs)
    (E.limitPagePresentation_B_eq_pagePresentation_of_stabilisesAt pq hs h)
    (E.limitPagePresentation_Z_eq_pagePresentation_of_stabilisesAt pq hs h)

/-- Compatibility of `limitPageIsoPageX` with `pageXIsoOfStabilises`. -/
theorem limitPageIsoPageX_trans_pageXIsoOfStabilises {s r : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) (hsr : s ≤ r) :
    E.limitPageIsoPageX pq s hs h ≪≫ E.pageXIsoOfStabilises pq s hs h r hsr =
      E.limitPageIsoPageX pq r (hs.trans hsr) (h.of_le hsr) := by
  rw [limitPageIsoPageX, limitPageIsoPageX, SubquotientPresentation.isoOfEq_trans_iso]
  exact SubquotientPresentation.isoOfEq_congr rfl
    (E.pagePresentation_eq_mapIso_pageXIsoOfStabilises pq s hs h r hsr).symm

/-- Compatibility of `limitPageIsoPageX` with `limitPageπ` and the page-`s` projection. -/
@[reassoc]
theorem limitPageπ_comp_limitPageIsoPageX_hom {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs) :
    E.limitPageπ pq ≫ (E.limitPageIsoPageX pq s hs h).hom =
      Subobject.ofLE (E.infiniteCycles pq) (E.pagePresentation pq s hs).Z
          (by rw [pagePresentation_Z, E.infiniteCycles_eq_of_stabilisesAt pq hs h]) ≫
        (E.pagePresentation pq s hs).π := by
  rw [limitPageπ_eq, Category.assoc, limitPageIsoPageX, SubquotientPresentation.π_isoOfEq_hom,
    Subobject.ofLE_comp_ofLE_assoc]

end Existence

section Functoriality

section

variable {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (pq : κ)

/-- A morphism `f : E ⟶ E'` maps `Z_∞(E, pq)` into `Z_∞(E', pq)`. -/
theorem Hom.exists_infiniteCycles_le [E.HasInfiniteCyclesAt pq] [E'.HasInfiniteCyclesAt pq] :
    (Subobject.exists ((f.hom r₀).f pq)).obj (E.infiniteCycles pq) ≤ E'.infiniteCycles pq :=
  (E'.le_infiniteCycles_iff pq).mpr fun r hr ↦
    ((Subobject.exists _).monotone (E.infiniteCycles_le_cyclesSubobject pq r hr)).trans
      (f.exists_cyclesSubobject_le pq r hr)

/-- Adjoint form: `Z_∞(E, pq)` lies below the pullback of `Z_∞(E', pq)`. -/
theorem Hom.infiniteCycles_le_pullback [E.HasInfiniteCyclesAt pq] [E'.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq ≤ (Subobject.pullback ((f.hom r₀).f pq)).obj (E'.infiniteCycles pq) :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mp (f.exists_infiniteCycles_le pq)

/-- A morphism `f : E ⟶ E'` maps `B_∞(E, pq)` into `B_∞(E', pq)`. -/
theorem Hom.exists_infiniteBoundaries_le
    [E.HasInfiniteBoundariesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (Subobject.exists ((f.hom r₀).f pq)).obj (E.infiniteBoundaries pq) ≤ E'.infiniteBoundaries pq :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mpr <|
    (E.infiniteBoundaries_le_iff pq).mpr fun r hr ↦
      (boundariesSubobject_le_pullback pq f r hr).trans
        ((Subobject.pullback _).monotone (E'.boundariesSubobject_le_infiniteBoundaries pq r hr))

/-- Adjoint form: `B_∞(E, pq)` lies below the pullback of `B_∞(E', pq)`. -/
theorem Hom.infiniteBoundaries_le_pullback
    [E.HasInfiniteBoundariesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq ≤
      (Subobject.pullback ((f.hom r₀).f pq)).obj (E'.infiniteBoundaries pq) :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mp (f.exists_infiniteBoundaries_le pq)

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
  [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]

/-- The morphism `E_∞(f, pq) : E.limitPage pq ⟶ E'.limitPage pq` induced by `f : E ⟶ E'`. -/
noncomputable def Hom.limitPageMap : E.limitPage pq ⟶ E'.limitPage pq :=
  (E.limitPagePresentation pq).mapInduced (E'.limitPagePresentation pq) ((f.hom r₀).f pq)
    (by simpa only [limitPagePresentation_Z] using f.exists_infiniteCycles_le pq)
    (by simpa only [limitPagePresentation_B] using f.exists_infiniteBoundaries_le pq)

/-- Compatibility of `limitPageMap` with `(limitPagePresentation pq).π`. -/
@[reassoc (attr := simp)]
theorem π_limitPageMap :
    (E.limitPagePresentation pq).π ≫ f.limitPageMap pq =
      (E.limitPagePresentation pq).liftZ (E'.limitPagePresentation pq) ((f.hom r₀).f pq)
          (by simpa only [limitPagePresentation_Z] using f.exists_infiniteCycles_le pq) ≫
        (E'.limitPagePresentation pq).π :=
  (E.limitPagePresentation pq).π_mapInduced _ _ _ _

/-- Compatibility of `limitPageMap` with `limitPageπ`. -/
@[reassoc (attr := simp)]
theorem limitPageπ_limitPageMap :
    E.limitPageπ pq ≫ f.limitPageMap pq =
      (E'.infiniteCycles pq).factorThru ((E.infiniteCycles pq).arrow ≫ (f.hom r₀).f pq)
          (Subobject.factors_of_exists_le (f.exists_infiniteCycles_le pq)) ≫
        E'.limitPageπ pq := by
  have h :
      Subobject.ofLE (E.infiniteCycles pq) (E.limitPagePresentation pq).Z
          (E.limitPagePresentation_Z pq).ge ≫
        (E.limitPagePresentation pq).liftZ (E'.limitPagePresentation pq) ((f.hom r₀).f pq)
          (by simpa only [limitPagePresentation_Z] using f.exists_infiniteCycles_le pq) =
        (E'.infiniteCycles pq).factorThru ((E.infiniteCycles pq).arrow ≫ (f.hom r₀).f pq)
            (Subobject.factors_of_exists_le (f.exists_infiniteCycles_le pq)) ≫
          Subobject.ofLE (E'.infiniteCycles pq) (E'.limitPagePresentation pq).Z
            (E'.limitPagePresentation_Z pq).ge := by
    rw [← cancel_mono (E'.limitPagePresentation pq).Z.arrow]
    simp
  rw [limitPageπ_eq, Category.assoc, π_limitPageMap, reassoc_of% h, limitPageπ_eq]

/-- Agreement of `limitPageMap` with `(f.hom s).f pq` at a stabilising position. -/
@[reassoc]
theorem Hom.limitPageMap_comp_limitPageIsoPageX_hom (s : ℤ) (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) (h' : E'.StabilisesAt pq s hs) :
    f.limitPageMap pq ≫ (E'.limitPageIsoPageX pq s hs h').hom =
      (E.limitPageIsoPageX pq s hs h).hom ≫ (f.hom s hs).f pq := by
  rw [Hom.limitPageMap, limitPageIsoPageX, limitPageIsoPageX,
    SubquotientPresentation.mapInduced_comp_isoOfEq_hom, f.mapInduced_pagePresentation pq s hs]

end

@[simp]
theorem limitPageMap_id (E : SpectralSequence C c r₀) (pq : κ)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq] :
    (𝟙 E : E ⟶ E).limitPageMap pq = 𝟙 (E.limitPage pq) := by
  dsimp only [Hom.limitPageMap]
  simpa only [id_hom, HomologicalComplex.id_f] using (E.limitPagePresentation pq).mapInduced_id

@[reassoc, simp]
theorem limitPageMap_comp {E E' E'' : SpectralSequence C c r₀} (f : E ⟶ E') (g : E' ⟶ E'')
    (pq : κ) [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]
    [E''.HasInfiniteCyclesAt pq] [E''.HasInfiniteBoundariesAt pq] :
    (f ≫ g).limitPageMap pq = f.limitPageMap pq ≫ g.limitPageMap pq :=
  (E.limitPagePresentation pq).mapInduced_comp (E'.limitPagePresentation pq)
    (E''.limitPagePresentation pq) ((f.hom r₀).f pq) ((g.hom r₀).f pq)
    (f.exists_infiniteCycles_le pq) (f.exists_infiniteBoundaries_le pq)
    (g.exists_infiniteCycles_le pq) (g.exists_infiniteBoundaries_le pq)

section

variable {E E' : SpectralSequence C c r₀} (e : E ≅ E') (pq : κ)
include e

private noncomputable def subobjectOrderIsoOfIso :
    Subobject ((E.page r₀).X pq) ≃o Subobject ((E'.page r₀).X pq) :=
  Subobject.mapIsoToOrderIso
    ((pageFunctor C c r₀ r₀ le_rfl ⋙ HomologicalComplex.eval C (c r₀) pq).mapIso e)

private theorem subobjectOrderIsoOfIso_apply (S : Subobject ((E.page r₀).X pq)) :
    subobjectOrderIsoOfIso e pq S = (Subobject.exists ((e.hom.hom r₀).f pq)).obj S := by
  rw [subobjectOrderIsoOfIso, Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map]
  simp only [Functor.mapIso_hom, pageFunctor_obj, Functor.comp_map, pageFunctor_map,
    HomologicalComplex.eval_map]

/-- Existence of infinite cycles at `pq` is transported along isomorphisms. -/
theorem hasInfiniteCyclesAt_of_iso [E.HasInfiniteCyclesAt pq] : E'.HasInfiniteCyclesAt pq := by
  let φ := subobjectOrderIsoOfIso e pq
  have hZ : φ '' (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) =
      Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E'.cyclesSubobject pq r.val r.property := by
    rw [← Set.range_comp]; congr 1; funext r
    exact (subobjectOrderIsoOfIso_apply e pq _).trans
      (exists_cyclesSubobject_eq_of_iso e pq r.val r.property)
  exact ⟨⟨φ (E.infiniteCycles pq), hZ ▸ (OrderIso.isGLB_image' φ).mpr (E.isGLB_infiniteCycles pq)⟩⟩

/-- Existence of infinite boundaries at `pq` is transported along isomorphisms. -/
theorem hasInfiniteBoundariesAt_of_iso [E.HasInfiniteBoundariesAt pq] :
    E'.HasInfiniteBoundariesAt pq := by
  let φ := subobjectOrderIsoOfIso e pq
  have hB : φ ''
      (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) =
      Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E'.boundariesSubobject pq r.val r.property := by
    rw [← Set.range_comp]; congr 1; funext r
    exact (subobjectOrderIsoOfIso_apply e pq _).trans
      (exists_boundariesSubobject_eq_of_iso e pq r.val r.property)
  exact ⟨⟨φ (E.infiniteBoundaries pq),
    hB ▸ (OrderIso.isLUB_image' φ).mpr (E.isLUB_infiniteBoundaries pq)⟩⟩

/-- Isomorphic spectral sequences have infinite cycles at the same positions. -/
theorem hasInfiniteCyclesAt_iff_of_iso :
    E.HasInfiniteCyclesAt pq ↔ E'.HasInfiniteCyclesAt pq :=
  ⟨fun _ ↦ hasInfiniteCyclesAt_of_iso e pq, fun _ ↦ hasInfiniteCyclesAt_of_iso e.symm pq⟩

/-- Isomorphic spectral sequences have infinite boundaries at the same positions. -/
theorem hasInfiniteBoundariesAt_iff_of_iso :
    E.HasInfiniteBoundariesAt pq ↔ E'.HasInfiniteBoundariesAt pq :=
  ⟨fun _ ↦ hasInfiniteBoundariesAt_of_iso e pq, fun _ ↦ hasInfiniteBoundariesAt_of_iso e.symm pq⟩

/-- Existence of a limit page at `pq` is transported along isomorphisms of spectral sequences. -/
theorem hasLimitPageAt_of_iso [E.HasLimitPageAt pq] : E'.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := hasInfiniteCyclesAt_of_iso e pq
  toHasInfiniteBoundariesAt := hasInfiniteBoundariesAt_of_iso e pq

/-- Isomorphic spectral sequences have limit pages at the same positions. -/
theorem hasLimitPageAt_iff_of_iso : E.HasLimitPageAt pq ↔ E'.HasLimitPageAt pq :=
  ⟨fun _ ↦ hasLimitPageAt_of_iso e pq, fun _ ↦ hasLimitPageAt_of_iso e.symm pq⟩

/-- An isomorphism `e : E ≅ E'` induces an isomorphism `E.limitPage pq ≅ E'.limitPage pq`. -/
noncomputable def limitPageIsoOfIso [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    E.limitPage pq ≅ E'.limitPage pq where
  hom := e.hom.limitPageMap pq
  inv := e.inv.limitPageMap pq
  hom_inv_id := by rw [← limitPageMap_comp, Iso.hom_inv_id, limitPageMap_id]
  inv_hom_id := by rw [← limitPageMap_comp, Iso.inv_hom_id, limitPageMap_id]

@[simp]
theorem limitPageIsoOfIso_hom [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (limitPageIsoOfIso e pq).hom = e.hom.limitPageMap pq := by rfl

@[simp]
theorem limitPageIsoOfIso_inv [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (limitPageIsoOfIso e pq).inv = e.inv.limitPageMap pq := by rfl

end

/-- Taking the limit page at `pq` as a functor `SpectralSequence C c r₀ ⥤ C`, when `C` has
countable products and countable coproducts. -/
@[expose, simps]
noncomputable def limitPageFunctor (C : Type u) [Category.{v} C] [Abelian C]
    [HasCountableProducts C] [HasCountableCoproducts C]
    {κ : Type*} (c : ℤ → ComplexShape κ) (r₀ : ℤ) (pq : κ) :
    SpectralSequence C c r₀ ⥤ C where
  obj E := E.limitPage pq
  map f := f.limitPageMap pq

end Functoriality

section Rebasing

section

variable (E : SpectralSequence C c r₀) (pq : κ)

private theorem isGLB_cyclesSubobject_iff_fromPage (s : ℤ) (hs : r₀ ≤ s)
    (Z : Subobject ((E.page r₀).X pq)) :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z ↔
      IsGLB (Set.range fun r : {r : ℤ // s ≤ r} ↦
        E.cyclesSubobject pq r.val (hs.trans r.property)) Z :=
  TauCeti.isGLB_antitone_tail_iff hs (fun r hr ↦ E.cyclesSubobject pq r hr)
    (fun hr hrr' ↦ E.cyclesSubobject_anti pq hr hrr') Z

private theorem isLUB_boundariesSubobject_iff_fromPage (s : ℤ) (hs : r₀ ≤ s)
    (B : Subobject ((E.page r₀).X pq)) :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) B ↔
      IsLUB (Set.range fun r : {r : ℤ // s ≤ r} ↦
        E.boundariesSubobject pq r.val (hs.trans r.property)) B :=
  TauCeti.isLUB_monotone_tail_iff hs (fun r hr ↦ E.boundariesSubobject pq r hr)
    (fun hr hrr' ↦ E.boundariesSubobject_mono pq hr hrr') B

private theorem range_cyclesSubobject_fromPage_eq (s : ℤ) (hs : r₀ ≤ s) :
    (Set.range fun r : {r : ℤ // s ≤ r} ↦ E.cyclesSubobject pq r.val (hs.trans r.property)) =
      (E.pagePresentation pq s hs).preimage ''
        (Set.range fun r : {r : ℤ // s ≤ r} ↦
          (E.fromPage s hs).cyclesSubobject pq r.val r.property) := by
  rw [← Set.range_comp]; congr 1; funext r
  exact E.cyclesSubobject_eq_preimage_fromPage pq s hs r.val r.property

private theorem range_boundariesSubobject_fromPage_eq (s : ℤ) (hs : r₀ ≤ s) :
    (Set.range fun r : {r : ℤ // s ≤ r} ↦ E.boundariesSubobject pq r.val (hs.trans r.property)) =
      (E.pagePresentation pq s hs).preimage ''
        (Set.range fun r : {r : ℤ // s ≤ r} ↦
          (E.fromPage s hs).boundariesSubobject pq r.val r.property) := by
  rw [← Set.range_comp]; congr 1; funext r
  exact E.boundariesSubobject_eq_preimage_fromPage pq s hs r.val r.property

/-- Rebasing invariance of `HasInfiniteCyclesAt`: `E.fromPage s hs` has infinite cycles at `pq` iff
`E` does. -/
theorem hasInfiniteCyclesAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasInfiniteCyclesAt pq ↔ E.HasInfiniteCyclesAt pq := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  have hZ := (E.pagePresentation pq s hs).exists_isGLB_preimage_iff
    (Set.range_nonempty fun r : {r : ℤ // s ≤ r} ↦
      (E.fromPage s hs).cyclesSubobject pq r.val r.property)
  rw [← E.range_cyclesSubobject_fromPage_eq pq s hs] at hZ
  have hZ' := hZ.symm.trans
    (exists_congr fun Z ↦ (E.isGLB_cyclesSubobject_iff_fromPage pq s hs Z).symm)
  exact ⟨fun ⟨z⟩ ↦ ⟨hZ'.mp z⟩, fun ⟨z⟩ ↦ ⟨hZ'.mpr z⟩⟩

/-- Rebasing invariance of `HasInfiniteBoundariesAt`: `E.fromPage s hs` has infinite boundaries at
`pq` iff `E` does. -/
theorem hasInfiniteBoundariesAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasInfiniteBoundariesAt pq ↔ E.HasInfiniteBoundariesAt pq := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  have hB := (E.pagePresentation pq s hs).exists_isLUB_preimage_iff
    (Set.range_nonempty fun r : {r : ℤ // s ≤ r} ↦
      (E.fromPage s hs).boundariesSubobject pq r.val r.property)
  rw [← E.range_boundariesSubobject_fromPage_eq pq s hs] at hB
  have hB' := hB.symm.trans
    (exists_congr fun B ↦ (E.isLUB_boundariesSubobject_iff_fromPage pq s hs B).symm)
  exact ⟨fun ⟨b⟩ ↦ ⟨hB'.mp b⟩, fun ⟨b⟩ ↦ ⟨hB'.mpr b⟩⟩

/-- Rebasing invariance of `HasLimitPageAt`: `E.fromPage s hs` has a limit page at `pq` iff `E`
does. -/
theorem hasLimitPageAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasLimitPageAt pq ↔ E.HasLimitPageAt pq :=
  ⟨fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mp h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mp h.toHasInfiniteBoundariesAt },
   fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr h.toHasInfiniteBoundariesAt }⟩

/-- Under rebasing to page `s ≥ r₀`, `Z_∞(E, pq)` is the preimage of `Z_∞(E.fromPage s, pq)`. -/
theorem infiniteCycles_eq_preimage_fromPage (s : ℤ) (hs : r₀ ≤ s) [E.HasInfiniteCyclesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq =
      (E.pagePresentation pq s hs).preimage ((E.fromPage s hs).infiniteCycles pq) := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  refine E.infiniteCycles_eq_of_isGLB pq ?_
  rw [E.isGLB_cyclesSubobject_iff_fromPage pq s hs, E.range_cyclesSubobject_fromPage_eq pq s hs]
  exact ((E.pagePresentation pq s hs).isGLB_preimage_iff (Set.range_nonempty _)).mpr
    ((E.fromPage s hs).isGLB_infiniteCycles pq)

/-- Under rebasing to page `s ≥ r₀`, `B_∞(E, pq)` is the preimage of `B_∞(E.fromPage s, pq)`. -/
theorem infiniteBoundaries_eq_preimage_fromPage (s : ℤ) (hs : r₀ ≤ s) [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq =
      (E.pagePresentation pq s hs).preimage ((E.fromPage s hs).infiniteBoundaries pq) := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  refine E.infiniteBoundaries_eq_of_isLUB pq ?_
  rw [E.isLUB_boundariesSubobject_iff_fromPage pq s hs,
    E.range_boundariesSubobject_fromPage_eq pq s hs]
  exact ((E.pagePresentation pq s hs).isLUB_preimage_iff (Set.range_nonempty _)).mpr
    ((E.fromPage s hs).isLUB_infiniteBoundaries pq)

/-- Under rebasing to page `s ≥ r₀`, the boundary subobject of `limitPagePresentation` agrees
with that of `(E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)`. -/
theorem limitPagePresentation_B_eq_trans_fromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    (E.limitPagePresentation pq).B =
      ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)).B := by
  rw [limitPagePresentation_B, SubquotientPresentation.trans_B, limitPagePresentation_B,
    E.infiniteBoundaries_eq_preimage_fromPage pq s hs]

/-- Under rebasing to page `s ≥ r₀`, the cycle subobject of `limitPagePresentation` agrees
with that of `(E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)`. -/
theorem limitPagePresentation_Z_eq_trans_fromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    (E.limitPagePresentation pq).Z =
      ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)).Z := by
  rw [limitPagePresentation_Z, SubquotientPresentation.trans_Z, limitPagePresentation_Z,
    E.infiniteCycles_eq_preimage_fromPage pq s hs]

/-- The canonical rebasing isomorphism `E.limitPage pq ≅ (E.fromPage s hs).limitPage pq`. -/
noncomputable def limitPageIsoFromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    E.limitPage pq ≅ (E.fromPage s hs).limitPage pq :=
  (E.limitPagePresentation pq).isoOfEq
    ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq))
    (E.limitPagePresentation_B_eq_trans_fromPage pq s hs)
    (E.limitPagePresentation_Z_eq_trans_fromPage pq s hs)

@[simp]
theorem limitPageIsoFromPage_self [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq] :
    E.limitPageIsoFromPage pq r₀ le_rfl = Iso.refl (E.limitPage pq) := by
  rw [limitPageIsoFromPage]
  exact SubquotientPresentation.isoOfEq_eq_refl
    (Eq.symm (by rw [pagePresentation_self, SubquotientPresentation.refl_trans]))

/-- Composition law for `limitPageIsoFromPage` through an intermediate page `s ≤ t`. -/
theorem limitPageIsoFromPage_trans (s t : ℤ) (hs : r₀ ≤ s) (hst : s ≤ t)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq]
    [(E.fromPage t (hs.trans hst)).HasInfiniteCyclesAt pq]
    [(E.fromPage t (hs.trans hst)).HasInfiniteBoundariesAt pq] :
    E.limitPageIsoFromPage pq s hs ≪≫ (E.fromPage s hs).limitPageIsoFromPage pq t hst =
      E.limitPageIsoFromPage pq t (hs.trans hst) := by
  rw [limitPageIsoFromPage, limitPageIsoFromPage, limitPageIsoFromPage,
    (E.pagePresentation pq s hs).isoOfEq_eq_trans, SubquotientPresentation.isoOfEq_trans]
  exact SubquotientPresentation.isoOfEq_congr rfl
    (by rw [← SubquotientPresentation.trans_assoc,
      ← E.pagePresentation_eq_comp_fromPage pq s hs t hst])

/-- Compatibility of `limitPageIsoFromPage` with `limitPageπ`. -/
@[reassoc]
theorem limitPageπ_comp_limitPageIsoFromPage_hom (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    E.limitPageπ pq ≫ (E.limitPageIsoFromPage pq s hs).hom =
      Subobject.ofLE (E.infiniteCycles pq)
          ((E.pagePresentation pq s hs).preimage ((E.fromPage s hs).infiniteCycles pq))
          (E.infiniteCycles_eq_preimage_fromPage pq s hs).le ≫
        (E.pagePresentation pq s hs).preimageπ ((E.fromPage s hs).infiniteCycles pq) ≫
        (E.fromPage s hs).limitPageπ pq := by
  simp only [limitPageπ_eq, Category.assoc, limitPageIsoFromPage,
    SubquotientPresentation.π_isoOfEq_hom, SubquotientPresentation.π_trans',
    (E.pagePresentation pq s hs).preimageπ_ofLE_assoc, Subobject.ofLE_comp_ofLE_assoc]

end

/-- Naturality of the rebasing isomorphism `limitPageIsoFromPage`. -/
@[reassoc]
theorem Hom.limitPageMap_comp_limitPageIsoFromPage_hom {E E' : SpectralSequence C c r₀}
    (f : E ⟶ E') (pq : κ) (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq]
    [(E'.fromPage s hs).HasInfiniteCyclesAt pq] [(E'.fromPage s hs).HasInfiniteBoundariesAt pq] :
    f.limitPageMap pq ≫ (E'.limitPageIsoFromPage pq s hs).hom =
      (E.limitPageIsoFromPage pq s hs).hom ≫ (f.fromPage s hs).limitPageMap pq := by
  -- Combine page-level and rebased limit-page naturality via `MapsTo.trans`.
  have hmaps := (pagePresentation_mapsTo pq f s hs).trans
    (SubquotientPresentation.mapsTo_mapInduced ((E.fromPage s hs).limitPagePresentation pq)
      ((E'.fromPage s hs).limitPagePresentation pq) ((f.hom s hs).f pq)
      (by simpa [Hom.fromPage_hom] using (f.fromPage s hs).exists_infiniteCycles_le pq)
      (by simpa [Hom.fromPage_hom] using (f.fromPage s hs).exists_infiniteBoundaries_le pq))
  rw [Hom.limitPageMap, Hom.limitPageMap, limitPageIsoFromPage, limitPageIsoFromPage,
    SubquotientPresentation.mapInduced_comp_isoOfEq_hom
      (hB := E.limitPagePresentation_B_eq_trans_fromPage pq s hs)
      (hZ := E.limitPagePresentation_Z_eq_trans_fromPage pq s hs)]
  simp only [Hom.fromPage_hom]
  exact congrArg (_ ≫ ·) (hmaps.mapInduced_eq _ _)

end Rebasing

end CategoryTheory.SpectralSequence
