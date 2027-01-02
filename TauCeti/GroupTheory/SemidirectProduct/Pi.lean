/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.End
public import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Semidirect products with a product of groups

Let a group `G` act on each group `N i` of a family through `φ i : G →* MulAut (N i)`. Then it acts
on the product `∀ i, N i`, coordinate by coordinate (`MonoidHom.piMulAut`). The semidirect product
`(∀ i, N i) ⋊ G` is the fibre product over `G` of the groups `N i ⋊ G`: an element is a family of
elements `x i` of `N i ⋊ G` with the same image in `G`, together with this image. The image has to
be recorded only if the family is empty.

The main example is the L-group of a product of reductive groups, which is the fibre product of the
L-groups of the factors over the Galois group.

## Main definitions

* `SemidirectProduct.piProj φ i`: the projection `(∀ i, N i) ⋊ G → N i ⋊ G`.
* `SemidirectProduct.piFiberProduct φ`: the fibre product of the groups `N i ⋊ G` over `G`.
* `SemidirectProduct.piEquiv φ`: the isomorphism from `(∀ i, N i) ⋊ G` to the fibre product.
* `SemidirectProduct.piLift`: the homomorphism to `(∀ i, N i) ⋊ G` given by homomorphisms to the
  groups `N i ⋊ G` with the same projection to `G`.
-/

public section

namespace SemidirectProduct

variable {ι G : Type*} {N : ι → Type*} [∀ i, Group (N i)] [Group G] (φ : ∀ i, G →* MulAut (N i))

/-- The projection of `(∀ i, N i) ⋊ G` to `N i ⋊ G`. -/
def piProj (i : ι) : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G →* N i ⋊[φ i] G :=
  map (Pi.evalMonoidHom N i) (.id G) fun _ ↦ MonoidHom.ext fun _ ↦
    MonoidHom.piMulAut_apply_apply ..

@[simp]
theorem piProj_left (i : ι) (x : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G) :
    (piProj φ i x).left = x.left i :=
  map_left ..

@[simp]
theorem piProj_right (i : ι) (x : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G) :
    (piProj φ i x).right = x.right :=
  map_right ..

@[simp]
theorem piProj_inl (i : ι) (n : ∀ i, N i) : piProj φ i (inl n) = inl (n i) :=
  map_inl ..

@[simp]
theorem piProj_inr (i : ι) (g : G) : piProj φ i (inr g) = inr g :=
  map_inr ..

@[simp]
theorem rightHom_comp_piProj (i : ι) : rightHom.comp (piProj φ i) = rightHom :=
  MonoidHom.ext (piProj_right φ i)

/-- **The fibre product** over `G` of the semidirect products `N i ⋊ G`: the families of elements
with a common image in `G`, together with this image. -/
def piFiberProduct : Subgroup ((∀ i, N i ⋊[φ i] G) × G) :=
  ⨅ i, ((rightHom.comp (Pi.evalMonoidHom (fun i ↦ N i ⋊[φ i] G) i)).comp (.fst _ G)).eqLocus
    (.snd _ G)

@[simp]
theorem mem_piFiberProduct {x : (∀ i, N i ⋊[φ i] G) × G} :
    x ∈ piFiberProduct φ ↔ ∀ i, (x.1 i).right = x.2 := by
  simp [piFiberProduct, Subgroup.mem_iInf]

/-- **The semidirect product with a product of groups is a fibre product**: an element of
`(∀ i, N i) ⋊ G` is a family of elements of the groups `N i ⋊ G` with a common image in `G`. -/
def piEquiv : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G ≃* piFiberProduct φ where
  toFun x := ⟨(fun i ↦ piProj φ i x, x.right), (mem_piFiberProduct φ).2 fun i ↦ piProj_right φ i x⟩
  invFun y := ⟨fun i ↦ (y.val.1 i).left, y.val.2⟩
  left_inv x := by ext <;> simp
  right_inv y := Subtype.ext <| Prod.ext (funext fun i ↦ SemidirectProduct.ext (piProj_left ..)
    ((piProj_right ..).trans ((mem_piFiberProduct φ).1 y.property i).symm)) rfl
  map_mul' x y := Subtype.ext <| Prod.ext (funext fun i ↦ map_mul (piProj φ i) x y) rfl

@[simp]
theorem coe_piEquiv_apply (x : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G) :
    (piEquiv φ x : (∀ i, N i ⋊[φ i] G) × G) = (fun i ↦ piProj φ i x, x.right) :=
  (rfl)

@[simp]
theorem piEquiv_symm_left (y : piFiberProduct φ) (i : ι) :
    ((piEquiv φ).symm y).left i = (y.val.1 i).left :=
  (rfl)

@[simp]
theorem piEquiv_symm_right (y : piFiberProduct φ) : ((piEquiv φ).symm y).right = y.val.2 :=
  (rfl)

@[simp]
theorem piProj_piEquiv_symm (y : piFiberProduct φ) (i : ι) :
    piProj φ i ((piEquiv φ).symm y) = y.val.1 i := by
  have h := congr(($((piEquiv φ).apply_symm_apply y)).val.1 i)
  rwa [coe_piEquiv_apply] at h

variable {φ}

/-- An element of `(∀ i, N i) ⋊ G` is determined by its projections to the groups `N i ⋊ G` and to
`G`. The hypothesis on the projections to `G` adds something only if the family is empty. -/
theorem pi_ext {x y : (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G} (h : ∀ i, piProj φ i x = piProj φ i y)
    (hr : x.right = y.right) : x = y :=
  (piEquiv φ).injective <| Subtype.ext <| by simp [h, hr]

variable {Γ : Type*} [MulOneClass Γ]

/-- **The universal property of the fibre product.** Homomorphisms `f i` to the groups `N i ⋊ G`
with the same projection `p` to `G` give a homomorphism to `(∀ i, N i) ⋊ G`. -/
def piLift (p : Γ →* G) (f : ∀ i, Γ →* N i ⋊[φ i] G) (hf : ∀ i, rightHom.comp (f i) = p) :
    Γ →* (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G :=
  (piEquiv φ).symm.toMonoidHom.comp <| ((MonoidHom.pi f).prod p).codRestrict (piFiberProduct φ)
    fun γ ↦ (mem_piFiberProduct φ).2 fun i ↦ DFunLike.congr_fun (hf i) γ

section

variable (p : Γ →* G) (f : ∀ i, Γ →* N i ⋊[φ i] G) (hf : ∀ i, rightHom.comp (f i) = p)

@[simp]
theorem piLift_left (γ : Γ) (i : ι) : (piLift p f hf γ).left i = (f i γ).left :=
  (rfl)

@[simp]
theorem piLift_right (γ : Γ) : (piLift p f hf γ).right = p γ :=
  (rfl)

@[simp]
theorem piProj_comp_piLift (i : ι) : (piProj φ i).comp (piLift p f hf) = f i :=
  MonoidHom.ext fun γ ↦ SemidirectProduct.ext (by simp) (by simp [← hf i])

@[simp]
theorem piProj_piLift (i : ι) (γ : Γ) : piProj φ i (piLift p f hf γ) = f i γ :=
  DFunLike.congr_fun (piProj_comp_piLift p f hf i) γ

@[simp]
theorem rightHom_comp_piLift : rightHom.comp (piLift p f hf) = p :=
  MonoidHom.ext fun γ ↦ by simp

end

/-- Every homomorphism to `(∀ i, N i) ⋊ G` is given by its projections. -/
theorem piLift_piProj_comp (g : Γ →* (∀ i, N i) ⋊[MonoidHom.piMulAut φ] G) :
    piLift (rightHom.comp g) (fun i ↦ (piProj φ i).comp g)
      (fun i ↦ by rw [← MonoidHom.comp_assoc, rightHom_comp_piProj]) = g :=
  MonoidHom.ext fun γ ↦ pi_ext (fun i ↦ by simp) (by simp)

end SemidirectProduct
