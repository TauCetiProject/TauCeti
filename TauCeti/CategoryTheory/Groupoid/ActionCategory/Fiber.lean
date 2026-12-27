/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
import TauCeti.CategoryTheory.Comma.Groupoid

/-!
# Homotopy fibres of functors between action groupoids

Let `f : X → Y` be equivariant along a group homomorphism `φ : G → K`, and let `y : Y`. An object
of the homotopy fibre `CostructuredArrow (ActionCategory.map φ f) y` of the induced functor
`G ⋉ X ⥤ K ⋉ Y` is a point `x` of `X` together with a label `k ∈ K` satisfying `k • f x = y`, and
an arrow `(x, k) ⟶ (x', k')` is a label `g ∈ G` with `g • x = x'` and `k' * φ g = k`.

When `f` is injective the first condition follows from the second. The arrows are then governed by
`φ` alone: `(x, k)` and `(x', k')` are isomorphic exactly when `k` and `k'` lie in the same left
coset of the image of `φ`, and the automorphism group of every object is the kernel of `φ`. When
`f` is bijective every `k` occurs, so the isomorphism classes of the homotopy fibre are the left
cosets `K ⧸ φ.range`, for every `y`.

## Main declarations

* `CategoryTheory.ActionCategory.costructuredArrowMk`: the object `(x, k)` of the homotopy fibre.
* `CategoryTheory.ActionCategory.isIsomorphic_costructuredArrow_iff`: when two objects of the
  homotopy fibre are isomorphic.
* `CategoryTheory.ActionCategory.isoClassesCostructuredArrowEquiv`: the isomorphism classes of the
  homotopy fibre are the left cosets of the image of `φ`.
* `CategoryTheory.ActionCategory.autCostructuredArrowEquiv`: the automorphism group of an object of
  the homotopy fibre is the kernel of `φ`.
-/

public section

namespace CategoryTheory.ActionCategory

variable {G K : Type*} [Group G] [Group K] {X Y : Type*} [MulAction G X] [MulAction K Y]
  {φ : G →* K} {f : X →ₑ[φ] Y}

/-- The object of the homotopy fibre over `y` given by a point `x` and a label `k` carrying
`f x` to `y`. -/
def costructuredArrowMk {y : Y} (x : X) (k : K) (h : k • f x = y) :
    CostructuredArrow (map φ f) (objEquiv K Y y) :=
  CostructuredArrow.mk (Y := objEquiv G X x) <| Functor.Elements.homMk k <|
    (congrArg (k • ·) (back_map_obj φ f _)).trans h

@[simp]
theorem costructuredArrowMk_left {y : Y} (x : X) (k : K) (h : k • f x = y) :
    (costructuredArrowMk (φ := φ) x k h).left = objEquiv G X x :=
  (rfl)

@[simp]
theorem costructuredArrowMk_hom_hom {y : Y} (x : X) (k : K) (h : k • f x = y) :
    (costructuredArrowMk (φ := φ) x k h).hom.hom = k :=
  (rfl)

variable {c : ActionCategory K Y}

/-- The label of an object `(x, k)` of the homotopy fibre over `y` carries `f x` to `y`. -/
theorem costructuredArrow_hom_smul (a : CostructuredArrow (map φ f) c) :
    a.hom.hom • f a.left.back = c.back :=
  -- The functor whose category of elements is the action category acts on arrows by `•`.
  (congrArg (a.hom.hom • ·) (back_map_obj φ f _)).symm.trans a.hom.map_val

/-- The label of an arrow of the homotopy fibre relates the labels of its source and target. -/
theorem costructuredArrow_hom_mul {a b : CostructuredArrow (map φ f) c} (g : a ⟶ b) :
    b.hom.hom * φ g.left.hom = a.hom.hom := by
  rw [← CostructuredArrow.w g, ActionCategory.comp_hom, map_map_hom]

/-- When `f` is injective, a label `g` with `k' * φ g = k` is an arrow `(x, k) ⟶ (x', k')` of the
homotopy fibre. -/
def costructuredArrowHomMk (hf : Function.Injective f) {a b : CostructuredArrow (map φ f) c}
    (g : G) (hg : b.hom.hom * φ g = a.hom.hom) : a ⟶ b :=
  CostructuredArrow.homMk
    (Functor.Elements.homMk g <| hf <| by
      have ha := costructuredArrow_hom_smul a
      rw [← hg, mul_smul, ← map_smulₛₗ, ← costructuredArrow_hom_smul b] at ha
      exact smul_left_cancel _ ha)
    (Functor.Elements.hom_ext <| by rw [ActionCategory.comp_hom, map_map_hom]; exact hg)

@[simp]
theorem costructuredArrowHomMk_left_hom (hf : Function.Injective f)
    {a b : CostructuredArrow (map φ f) c} (g : G) (hg : b.hom.hom * φ g = a.hom.hom) :
    (costructuredArrowHomMk hf g hg).left.hom = g :=
  (rfl)

/-- When `f` is injective, two objects of the homotopy fibre are isomorphic exactly when their
labels lie in the same left coset of the image of `φ`. -/
theorem isIsomorphic_costructuredArrow_iff (hf : Function.Injective f)
    {a b : CostructuredArrow (map φ f) c} :
    IsIsomorphic a b ↔ (a.hom.hom : K ⧸ φ.range) = b.hom.hom := by
  rw [eq_comm, QuotientGroup.eq]
  refine ⟨fun ⟨g⟩ ↦ ⟨g.hom.left.hom, ?_⟩, fun ⟨g, hg⟩ ↦
    ⟨asIso (costructuredArrowHomMk hf g (by rw [hg, mul_inv_cancel_left]))⟩⟩
  rw [← costructuredArrow_hom_mul g.hom, inv_mul_cancel_left]

variable (c) in
/-- **The isomorphism classes of the homotopy fibre** over any point, for a bijective `f`, are the
left cosets of the image of `φ`: the class of `(x, k)` is the coset of `k`. -/
noncomputable def isoClassesCostructuredArrowEquiv (hf : Function.Bijective f) :
    _root_.Quotient (isIsomorphicSetoid (CostructuredArrow (map φ f) c)) ≃ K ⧸ φ.range :=
  Equiv.ofBijective
    (_root_.Quotient.lift (fun p ↦ (p.hom.hom : K ⧸ φ.range)) fun _ _ ↦
      (isIsomorphic_costructuredArrow_iff hf.injective).mp) <| by
    refine ⟨?_, fun k ↦ ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      exact _root_.Quotient.sound ((isIsomorphic_costructuredArrow_iff hf.injective).mpr h)
    · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective k
      obtain ⟨y, rfl⟩ := (objEquiv K Y).surjective c
      obtain ⟨x, hx⟩ := hf.surjective (k⁻¹ • y)
      exact ⟨⟦costructuredArrowMk x k (by rw [hx, smul_inv_smul])⟧, rfl⟩

@[simp]
theorem isoClassesCostructuredArrowEquiv_mk (hf : Function.Bijective f)
    (a : CostructuredArrow (map φ f) c) :
    isoClassesCostructuredArrowEquiv c hf ⟦a⟧ = (a.hom.hom : K ⧸ φ.range) :=
  (rfl)

/-- **The automorphisms of an object of the homotopy fibre**, for an injective `f`, are the kernel
of `φ`. -/
noncomputable def autCostructuredArrowEquiv (hf : Function.Injective f)
    (a : CostructuredArrow (map φ f) c) : Aut a ≃* φ.ker where
  toFun e := ⟨e.asIso.hom.left.hom, mul_eq_left.mp (costructuredArrow_hom_mul e.asIso.hom)⟩
  invFun g := .of (asIso (costructuredArrowHomMk hf g.val (by rw [g.property, mul_one])))
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_autCostructuredArrowEquiv_apply (hf : Function.Injective f)
    {a : CostructuredArrow (map φ f) c} (e : Aut a) :
    (autCostructuredArrowEquiv hf a e : G) = e.asIso.hom.left.hom :=
  (rfl)

@[simp]
theorem autCostructuredArrowEquiv_symm_apply_hom_left_hom (hf : Function.Injective f)
    {a : CostructuredArrow (map φ f) c} (g : φ.ker) :
    ((autCostructuredArrowEquiv hf a).symm g).asIso.hom.left.hom = g :=
  (rfl)

end CategoryTheory.ActionCategory
