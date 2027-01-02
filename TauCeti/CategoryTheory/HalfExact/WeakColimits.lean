/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.HalfExact.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Logic.Equiv.Nat
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.CategoryTheory.Limits.WeakLimits.WeakCoequalizers

/-!
# Half-exact functors on weak coequalizers and weak sequential colimits

A half-exact contravariant functor to types takes weak pushouts to weak pullbacks. If it also takes
coproducts to products, it is surjective onto the compatible families of the weak colimits built
from both. This file proves it for joint weak coequalizers and for weak colimits of sequences. No
uniqueness is claimed.

## Main results

* `CategoryTheory.Functor.IsHalfExact.exists_map_eq_of_weakCoequalizer`: let `F` take the coproducts
  of the `A j`, and of two copies of the `A j`, to products. An element equalized by a family of
  parallel pairs indexed by `J` comes from an element over their joint weak coequalizer.
* `CategoryTheory.Functor.IsHalfExact.exists_map_ι_eq`: if `C` has countable coproducts and `F`
  takes them to products, every compatible family over a sequence comes from an element over its
  weak colimit.

## References

* E. H. Brown, *Abstract homotopy theory*, Trans. Amer. Math. Soc. 119 (1965), 79–85.
-/

public section

universe w

open CategoryTheory Limits Opposite TauCeti

namespace CategoryTheory.Functor

/-- **A half-exact functor is surjective onto the elements equalized by a joint weak coequalizer.**
Let `F` be a half-exact contravariant functor to types which takes the coproducts of the `A j` and
of two copies of the `A j` to products, and `q : B ⟶ Q` a joint weak coequalizer of a family of
parallel pairs `f j, g j : A j ⟶ B`. Every element over `B` equalized by all pairs comes from an
element over `Q`. -/
theorem IsHalfExact.exists_map_eq_of_weakCoequalizer {C : Type*} [Category* C]
    {J : Type*} {A : J → C} [HasCoproduct fun p : J × Bool ↦ A p.1] [HasCoproduct A]
    {F : Cᵒᵖ ⥤ Type w} (hF : F.IsHalfExact)
    [PreservesLimit (Discrete.functor fun p : J × Bool ↦ op (A p.1)) F]
    [PreservesLimit (Discrete.functor fun j ↦ op (A j)) F] {B Q : C} {f g : ∀ j, A j ⟶ B}
    {q : B ⟶ Q}
    (hq : ∀ j, f j ≫ q = g j ≫ q)
    (hd : ∀ ⦃Z : C⦄ (h : B ⟶ Z), (∀ j, f j ≫ h = g j ≫ h) → ∃ d : Q ⟶ Z, q ≫ d = h)
    (b : F.obj (op B)) (hb : ∀ j, F.map (f j).op b = F.map (g j).op b) :
    ∃ x : F.obj (op Q), F.map q.op x = b := by
  obtain ⟨y, hy⟩ := (F.bijective_map_op_sigma_ι A).2 fun j ↦ F.map (f j).op b
  replace hy (j : J) : F.map (Sigma.ι A j).op y = F.map (f j).op b := congrFun hy j
  obtain ⟨x, hx, -⟩ := hF.exists_map_eq (isWeakPushout_of_weakCoequalizer hq hd) b y
    ((F.bijective_map_op_sigma_ι fun p : J × Bool ↦ A p.1).1 (funext (by
      simp [← map_comp_apply, ← op_comp, hb, hy])))
  exact ⟨x, hx⟩

/-- **A half-exact functor taking countable coproducts to products is surjective onto the compatible
families of a weak sequential colimit.** Let `C` have countable coproducts, and let `F` be a
half-exact contravariant functor to types which takes them to products. If `c` is a weak colimit of
`D : ℕ ⥤ C`, every family of elements of the `F(D n)` compatible with the restrictions comes from an
element of `F(c.pt)`. -/
theorem IsHalfExact.exists_map_ι_eq {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ Type w}
    (hF : F.IsHalfExact) [HasCoproductsOfShape ℕ C] [PreservesLimitsOfShape (Discrete ℕ) F]
    {D : ℕ ⥤ C} (c : Cocone D)
    (hc : ∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n)
    (x : ∀ n, F.obj (op (D.obj n)))
    (hx : ∀ n, F.map (D.map (homOfLE n.le_succ)).op (x (n + 1)) = x n) :
    ∃ y : F.obj (op c.pt), ∀ n, F.map (c.ι.app n).op y = x n := by
  let e : ℕ ≃ ℕ × Bool := Equiv.boolProdNatEquivNat.symm.trans (Equiv.prodComm _ _)
  have : HasCoproductsOfShape (ℕ × Bool) C :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence e)
  have : PreservesLimitsOfShape (Discrete (ℕ × Bool)) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence e) F
  obtain ⟨b, hb⟩ := (F.bijective_map_op_sigma_ι D.obj).2 x
  replace hb (n : ℕ) : F.map (Sigma.ι D.obj n).op b = x n := congrFun hb n
  -- `∐ D ⟶ c.pt` is a joint weak coequalizer of `D n ⟶ ∐ D` and `D n ⟶ D (n + 1) ⟶ ∐ D`.
  obtain ⟨y, hy⟩ := hF.exists_map_eq_of_weakCoequalizer (f := Sigma.ι D.obj)
    (g := fun n ↦ D.map (homOfLE n.le_succ) ≫ Sigma.ι D.obj (n + 1)) (q := Sigma.desc c.ι.app)
    (fun n ↦ by simp) (fun Z h hh ↦ by
      obtain ⟨d, hd⟩ := hc ⟨Z, NatTrans.ofSequence (fun n ↦ Sigma.ι D.obj n ≫ h)
        fun n ↦ by simpa using (hh n).symm⟩
      exact ⟨d, Sigma.hom_ext _ _ fun n ↦ by simpa using hd n⟩)
    b fun n ↦ by rw [op_comp, map_comp_apply, hb, hb, hx]
  exact ⟨y, fun n ↦ by rw [← hb n, ← hy, ← map_comp_apply, ← op_comp, Sigma.ι_comp_desc]⟩

end CategoryTheory.Functor
