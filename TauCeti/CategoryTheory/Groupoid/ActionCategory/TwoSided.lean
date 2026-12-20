/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.GroupTheory.DoubleCoset.TwoSided

/-!
# Action groupoids of two-sided actions

Let `φ : H →* G` and `ψ : K →* G` be homomorphisms of groups. The group `H × K` acts on `G` by
`(h, k) • g = φ h * g * (ψ k)⁻¹`. The action groupoid of this action has the double cosets of the
images as isomorphism classes. It also keeps the automorphisms, which the set of double cosets
loses: if `φ = ψ` is injective, then the automorphisms of `1` are the pairs `(h, h)`.

The construction is functorial. For morphisms `i : N ⟶ G` and `j : M ⟶ G` of group-valued functors,
the action groupoids of `N(X) × M(X)` on `G(X)` form a functor to groupoids. For the inclusions of
the positive loop group in the loop group, this is the presheaf of groupoids whose stackification is
the local Hecke stack.

## Main definitions

* `TauCeti.TwoSidedAct φ ψ`: the group `G` with the two-sided action of `H × K`.
* `TauCeti.TwoSidedAct.map`: the equivariant map of a compatible homomorphism.
* `TauCeti.TwoSidedAct.autOneEquiv`: the automorphisms of `1` are the diagonal pairs.
* `TauCeti.twoSidedActionGroupoid i j`: the functor of action groupoids of two-sided actions.

## Main results

* `TauCeti.TwoSidedAct.mem_stabilizer_iff`: `(h, k)` stabilizes `g` iff `φ h * g = g * ψ k`.
* `TauCeti.TwoSidedAct.nonempty_hom_iff`: two objects admit an arrow exactly when they are
  in the same double coset.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 2.1.
-/

public section

open CategoryTheory

namespace TauCeti

section Group

variable {H K G : Type*} [Group H] [Group K] [Group G]

namespace TwoSidedAct

variable {φ : H →* G} {ψ : K →* G}

/-- There is an arrow from `x` to `y` in the action groupoid exactly when `y` is in the double
coset of `x`. -/
theorem nonempty_hom_iff {x y : ActionCategory (H × K) (TwoSidedAct φ ψ)} :
    Nonempty (x ⟶ y) ↔ ∃ (h : H) (k : K), y.back.val = φ h * x.back.val * ψ k := by
  obtain ⟨x, rfl⟩ := (ActionCategory.objEquiv _ _).surjective x
  obtain ⟨y, rfl⟩ := (ActionCategory.objEquiv _ _).surjective y
  rw [ActionCategory.nonempty_hom_iff]
  constructor
  · rintro ⟨⟨h, k⟩, rfl⟩
    refine ⟨h, k⁻¹, ?_⟩
    change ((h, k) • x).val = φ h * x.val * ψ k⁻¹
    rw [val_smul, map_inv]
  · rintro ⟨h, k, hy⟩
    change y.val = φ h * x.val * ψ k at hy
    refine ⟨(h, k⁻¹), TwoSidedAct.ext ?_⟩
    simpa only [val_smul, map_inv, inv_inv] using hy.symm

/-- **The automorphisms of `1` are the diagonal pairs.** If `H` acts on the two sides through the
same injective homomorphism, then the automorphism group of `1` in the action groupoid is `H`, and
the label of the automorphism of `h` is `(h, h)`. -/
def autOneEquiv (hφ : Function.Injective φ) :
    H ≃* Aut (ActionCategory.objEquiv (H × H) (TwoSidedAct φ φ) ⟨1⟩) :=
  (stabilizerOneEquiv hφ).trans (ActionCategory.stabilizerMulEquivAut (H × H) _)

@[simp]
theorem autOneEquiv_apply_hom_hom (hφ : Function.Injective φ) (h : H) :
    (autOneEquiv hφ h).asIso.hom.hom = (h, h) := by
  rw [autOneEquiv, MulEquiv.trans_apply, ActionCategory.stabilizerMulEquivAut_apply_hom_hom,
    coe_stabilizerOneEquiv]

@[simp]
theorem autOneEquiv_symm_apply (hφ : Function.Injective φ)
    (e : Aut (ActionCategory.objEquiv (H × H) (TwoSidedAct φ φ) ⟨1⟩)) :
    (autOneEquiv hφ).symm e = (show H × H from e.asIso.hom.hom).1 := by
  obtain ⟨h, rfl⟩ := (autOneEquiv hφ).surjective e
  rw [MulEquiv.symm_apply_apply, autOneEquiv_apply_hom_hom]

end TwoSidedAct

end Group

universe w v u

variable {D : Type u} [Category.{v} D] {N M G : D ⥤ GrpCat.{w}} (i : N ⟶ G) (j : M ⟶ G)

-- Expose the object and arrow types so that the component formulas reduce definitionally.
/-- **The functor of action groupoids of a two-sided action.** Its value at `X` is the action
groupoid of `N(X) × M(X)` on `G(X)`, for the action `(n, m) • g = i n * g * (j m)⁻¹`. -/
@[expose] def twoSidedActionGroupoid : D ⥤ Grpd.{w, w} where
  obj X := Grpd.of (ActionCategory (N.obj X × M.obj X) (TwoSidedAct (i.app X).hom (j.app X).hom))
  map f := ActionCategory.map _ (TwoSidedAct.map (N.map f).hom (M.map f).hom (G.map f).hom
    (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
    fun m ↦ (ConcreteCategory.congr_hom (j.naturality f) m).symm)
  map_id X := (ActionCategory.map_congr (by ext <;> simp) fun g ↦
    TwoSidedAct.map_id (by intro x; simp) g).trans (ActionCategory.map_id _ _)
  map_comp f f' := by
    have : MonoidHom.CompTriple ((N.map f).hom.prodMap (M.map f).hom)
        ((N.map f').hom.prodMap (M.map f').hom)
        ((N.map (f ≫ f')).hom.prodMap (M.map (f ≫ f')).hom) := ⟨by ext <;> simp⟩
    refine (ActionCategory.map_congr rfl fun g ↦ ?_).trans (ActionCategory.map_comp _ _ _).symm
    rw [MulActionHom.comp_apply]
    exact TwoSidedAct.map_comp (by intro x; simp) g

@[simp]
theorem twoSidedActionGroupoid_obj (X : D) :
    (twoSidedActionGroupoid i j).obj X =
      Grpd.of (ActionCategory (N.obj X × M.obj X) (TwoSidedAct (i.app X).hom (j.app X).hom)) :=
  (rfl)

@[simp]
theorem twoSidedActionGroupoid_map {X Y : D} (f : X ⟶ Y) :
    (twoSidedActionGroupoid i j).map f =
      ActionCategory.map _ (TwoSidedAct.map (N.map f).hom (M.map f).hom (G.map f).hom
        (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
        fun m ↦ (ConcreteCategory.congr_hom (j.naturality f) m).symm) :=
  (rfl)

end TauCeti
