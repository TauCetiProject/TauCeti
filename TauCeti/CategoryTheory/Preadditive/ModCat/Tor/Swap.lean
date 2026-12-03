/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Swap
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

/-!
# Swapping the arguments of Tor

For an essentially small preadditive category `C`, a right module `G` and a left module `F`,
`Tor⁽ᶜ⁾ₙ(G, F) ≅ Tor⁽ᶜᵒᵖ⁾ₙ(F, G)` naturally in both modules
(`TauCeti.ModCat.torSwapIso`), where the left `C`-module `F` is viewed as a right
`Cᵒᵖ`-module through `TauCeti.ModCat.opOpEquiv`.

The balance isomorphism `TauCeti.ModCat.torIsoTorRightFlip` computes `Tor⁽ᶜ⁾ₙ(G, F)` by deriving
`- ⊗_C F` in `G`, and the swap `TauCeti.ModCat.tensorSwapIso` identifies `- ⊗_C F` with
`F ⊗_{Cᵒᵖ} -`, whose left derived functors are `Tor⁽ᶜᵒᵖ⁾ₙ(F, -)`. Consequently `Tor⁽ᶜ⁾ᵢ(G, -)`
vanishes identically exactly when `Tor⁽ᶜᵒᵖ⁾ᵢ(-, G)` does
(`TauCeti.ModCat.forall_isZero_tor_op_iff`).

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 2.7.2, pp. 58–59, for the balance of Tor.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  §1, pp. 93–94, for the swap of the tensor product over a category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The tensor product derived in the right module agrees with Tor over the opposite category,
naturally in the left module. -/
def torRightIsoTorOp (n : ℕ) :
    torRight (C := C) n ≅ (opOpEquiv.{w} C).functor ⋙ tor (C := Cᵒᵖ) n :=
  let e := (flipFunctor _ _ _).mapIso (tensorSwapIso (C := C))
  let eF (F : ModCat.{w} C) : tensor.flip.obj F ≅ tensor.obj ((opOpEquiv C).functor.obj F) :=
    e.app F
  let L (F : ModCat.{w} C) :
      (tensor.flip.obj F).leftDerived n ≅
        (tensor.obj ((opOpEquiv C).functor.obj F)).leftDerived n :=
    { hom := NatTrans.leftDerived (eF F).hom n
      inv := NatTrans.leftDerived (eF F).inv n
      hom_inv_id := by
        rw [← NatTrans.leftDerived_comp, (eF F).hom_inv_id, NatTrans.leftDerived_id]
      inv_hom_id := by
        rw [← NatTrans.leftDerived_comp, (eF F).inv_hom_id, NatTrans.leftDerived_id] }
  NatIso.ofComponents (fun F ↦ eqToIso (torRight_obj n F) ≪≫ L F)
    (fun {F F'} f ↦ by
      have h : tensor.flip.map f ≫ (eF F').hom =
          (eF F).hom ≫ tensor.map ((opOpEquiv C).functor.map f) :=
        e.hom.naturality f
      change (torRight n).map f ≫ eqToHom (torRight_obj n F') ≫
          NatTrans.leftDerived (eF F').hom n =
        (eqToHom (torRight_obj n F) ≫ NatTrans.leftDerived (eF F).hom n) ≫
          NatTrans.leftDerived (tensor.map ((opOpEquiv C).functor.map f)) n
      simp only [torRight_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      rw [← NatTrans.leftDerived_comp, ← NatTrans.leftDerived_comp, h])

/-- Swapping the two modules identifies Tor over `C` with Tor over `Cᵒᵖ`:
`Tor⁽ᶜ⁾ₙ(G, F) ≅ Tor⁽ᶜᵒᵖ⁾ₙ(F, G)`, naturally in the right module `G` and the left module `F`. -/
def torSwapIso (n : ℕ) :
    tor (C := C) n ≅ ((opOpEquiv.{w} C).functor ⋙ tor (C := Cᵒᵖ) n).flip :=
  torIsoTorRightFlip n ≪≫ (flipFunctor _ _ _).mapIso (torRightIsoTorOp n)

/-- `Tor⁽ᶜᵒᵖ⁾ᵢ(-, G)` vanishes on every right `Cᵒᵖ`-module exactly when `Tor⁽ᶜ⁾ᵢ(G, -)`
vanishes on every left `C`-module. -/
theorem forall_isZero_tor_op_iff (i : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (∀ F : ModCat.{w} Cᵒᵖᵒᵖ, IsZero (((tor i).obj F).obj G)) ↔
      ∀ F : ModCat.{w} C, IsZero (((tor i).obj G).obj F) := by
  refine ⟨fun h F ↦ (h _).of_iso (((torSwapIso i).app G).app F), fun h F ↦ ?_⟩
  -- Every right `Cᵒᵖ`-module comes from a left `C`-module.
  exact (h _).of_iso ((((torSwapIso i).app G).app ((opOpEquiv C).inverse.obj F)) ≪≫
    ((tor i).mapIso ((opOpEquiv C).counitIso.app F)).app G).symm

end TauCeti.ModCat
