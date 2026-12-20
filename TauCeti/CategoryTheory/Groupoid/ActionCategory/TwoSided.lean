/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map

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

* `TauCeti.TwoSided φ ψ`: the group `G` with the two-sided action of `H × K`.
* `TauCeti.TwoSided.map`: the equivariant map of a homomorphism that is compatible with the actions.
* `TauCeti.TwoSided.autOneEquiv`: the automorphisms of `1` are the diagonal pairs.
* `TauCeti.twoSidedActionGroupoid i j`: the functor of action groupoids of two-sided actions.

## Main results

* `TauCeti.TwoSided.mem_stabilizer_iff`: `(h, k)` stabilizes `g` exactly when `φ h * g = g * ψ k`.
* `TauCeti.TwoSided.nonempty_hom_iff`: there is an arrow between two objects exactly when they are
  in the same double coset.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  arXiv:1603.05593, Section 2.1.
-/

public section

open CategoryTheory

namespace TauCeti

section Group

variable {H K G H' K' G' : Type*} [Group H] [Group K] [Group G] [Group H'] [Group K'] [Group G']

/-- A copy of the group `G`, on which the group `H × K` acts through the homomorphisms `φ : H →* G`
and `ψ : K →* G` by `(h, k) • g = φ h * g * (ψ k)⁻¹`. -/
@[ext]
structure TwoSided (φ : H →* G) (ψ : K →* G) where
  /-- The element of the group `G`. -/
  val : G

namespace TwoSided

variable {φ : H →* G} {ψ : K →* G} {φ' : H' →* G'} {ψ' : K' →* G'}

instance : SMul (H × K) (TwoSided φ ψ) where
  smul p g := ⟨φ p.1 * g.val * (ψ p.2)⁻¹⟩

@[simp]
theorem val_smul (p : H × K) (g : TwoSided φ ψ) :
    (p • g).val = φ p.1 * g.val * (ψ p.2)⁻¹ :=
  (rfl)

/-- **The two-sided action** `(h, k) • g = φ h * g * (ψ k)⁻¹`. -/
instance : MulAction (H × K) (TwoSided φ ψ) where
  one_smul g := TwoSided.ext (by simp)
  mul_smul p q g := TwoSided.ext (by simp [mul_assoc])

/-- A pair `(h, k)` stabilizes `g` exactly when `φ h * g = g * ψ k`. -/
theorem mem_stabilizer_iff {p : H × K} {g : TwoSided φ ψ} :
    p ∈ MulAction.stabilizer (H × K) g ↔ φ p.1 * g.val = g.val * ψ p.2 := by
  rw [MulAction.mem_stabilizer_iff, TwoSided.ext_iff, val_smul, mul_inv_eq_iff_eq_mul]

/-- There is an arrow from `x` to `y` in the action groupoid exactly when `y` is in the double
coset of `x`. -/
theorem nonempty_hom_iff {x y : ActionCategory (H × K) (TwoSided φ ψ)} :
    Nonempty (x ⟶ y) ↔ ∃ (h : H) (k : K), y.back.val = φ h * x.back.val * ψ k := by
  constructor
  · rintro ⟨f⟩
    have hf : (show H × K from f.hom) • x.back = y.back := f.map_val
    exact ⟨(show H × K from f.hom).1, (show H × K from f.hom).2⁻¹, by rw [← hf]; simp⟩
  · rintro ⟨h, k, hy⟩
    have hf : (h, k⁻¹) • x.back = y.back := TwoSided.ext (by rw [val_smul, hy]; simp)
    exact ⟨Functor.Elements.homMk (h, k⁻¹) hf⟩

/-- If `H` acts on the two sides through the same injective homomorphism, then the stabilizer of `1`
is `H`, embedded as the pairs `(h, h)`. -/
def stabilizerOneEquiv (hφ : Function.Injective φ) :
    H ≃* MulAction.stabilizer (H × H) (⟨1⟩ : TwoSided φ φ) where
  toFun h := ⟨(h, h), mem_stabilizer_iff.2 (by simp)⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    have h : φ p.val.1 = φ p.val.2 := by simpa using mem_stabilizer_iff.1 p.property
    exact Subtype.ext (Prod.ext rfl (hφ h))
  map_mul' _ _ := rfl

@[simp]
theorem coe_stabilizerOneEquiv (hφ : Function.Injective φ) (h : H) :
    (stabilizerOneEquiv hφ h : H × H) = (h, h) :=
  (rfl)

/-- **The automorphisms of `1` are the diagonal pairs.** If `H` acts on the two sides through the
same injective homomorphism, then the automorphism group of `1` in the action groupoid is `H`, and
the label of the automorphism of `h` is `(h, h)`. -/
def autOneEquiv (hφ : Function.Injective φ) :
    H ≃* Aut (ActionCategory.objEquiv (H × H) (TwoSided φ φ) ⟨1⟩) :=
  (stabilizerOneEquiv hφ).trans (ActionCategory.stabilizerMulEquivAut (H × H) _)

@[simp]
theorem autOneEquiv_apply_hom_hom (hφ : Function.Injective φ) (h : H) :
    (autOneEquiv hφ h).asIso.hom.hom = (h, h) := by
  rw [autOneEquiv, MulEquiv.trans_apply, ActionCategory.stabilizerMulEquivAut_apply_hom_hom,
    coe_stabilizerOneEquiv]

/-- A homomorphism `γ : G →* G'` that is compatible with `a : H →* H'` and `b : K →* K'` is
equivariant for the two-sided actions. -/
def map (a : H →* H') (b : K →* K') (γ : G →* G') (hφ : ∀ h, γ (φ h) = φ' (a h))
    (hψ : ∀ k, γ (ψ k) = ψ' (b k)) : TwoSided φ ψ →ₑ[a.prodMap b] TwoSided φ' ψ' where
  toFun g := ⟨γ g.val⟩
  map_smul' p g := TwoSided.ext (by simp [hφ, hψ])

@[simp]
theorem val_map (a : H →* H') (b : K →* K') (γ : G →* G') (hφ : ∀ h, γ (φ h) = φ' (a h))
    (hψ : ∀ k, γ (ψ k) = ψ' (b k)) (g : TwoSided φ ψ) : (map a b γ hφ hψ g).val = γ g.val :=
  (rfl)

end TwoSided

end Group

universe w v u

variable {D : Type u} [Category.{v} D] {N M G : D ⥤ GrpCat.{w}} (i : N ⟶ G) (j : M ⟶ G)

/-- **The functor of action groupoids of a two-sided action.** Its value at `X` is the action
groupoid of `N(X) × M(X)` on `G(X)`, for the action `(n, m) • g = i n * g * (j m)⁻¹`. -/
@[expose] def twoSidedActionGroupoid : D ⥤ Grpd.{w, w} where
  obj X := Grpd.of (ActionCategory (N.obj X × M.obj X) (TwoSided (i.app X).hom (j.app X).hom))
  map f := ActionCategory.map _ (TwoSided.map (N.map f).hom (M.map f).hom (G.map f).hom
    (fun n ↦ (ConcreteCategory.congr_hom (i.naturality f) n).symm)
    fun m ↦ (ConcreteCategory.congr_hom (j.naturality f) m).symm)
  map_id X := (ActionCategory.map_congr (by ext <;> simp) fun g ↦ TwoSided.ext (by
    rw [TwoSided.val_map]; simp)).trans (ActionCategory.map_id _ _)
  map_comp f f' := by
    have : MonoidHom.CompTriple ((N.map f).hom.prodMap (M.map f).hom)
        ((N.map f').hom.prodMap (M.map f').hom)
        ((N.map (f ≫ f')).hom.prodMap (M.map (f ≫ f')).hom) := ⟨by ext <;> simp⟩
    refine (ActionCategory.map_congr rfl fun g ↦ TwoSided.ext ?_).trans
      (ActionCategory.map_comp _ _ _).symm
    rw [MulActionHom.comp_apply, TwoSided.val_map, TwoSided.val_map, TwoSided.val_map]
    simp

end TauCeti
