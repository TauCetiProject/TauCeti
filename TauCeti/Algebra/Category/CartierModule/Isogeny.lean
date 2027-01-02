/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CartierModule.Basic
public import TauCeti.CategoryTheory.Preadditive.Isogeny
import TauCeti.Algebra.Category.CartierModule.Abelian
import TauCeti.CategoryTheory.Abelian.SerreClass.Isogeny

/-!
# Isogenies of Cartier modules

A morphism `f : M ⟶ N` of Cartier modules is an isogeny, that is, invertible up to a nonzero integer
in the category of Cartier modules, exactly when its underlying additive map is an isogeny of
abelian groups.

The inverse up to an integer does not come for free. If `g : N →+ M` satisfies `g ∘ f = n` and
`f ∘ g = n`, then `g` need not commute with `F` and `V`. But the defects `F g - g F` and `V g - g V`
take values in the kernel of `f`, which `n` kills. So `n • g` commutes with `F` and `V`, and it is
an inverse of `f` up to `n ^ 2`.

## Main definitions and results

* `TauCeti.CartierModule.nsmulApproxInverse`: the morphism `n • g` of Cartier modules, with both
  composites with `f` equal to `n ^ 2` (`TauCeti.CartierModule.comp_nsmulApproxInverse` and
  `TauCeti.CartierModule.nsmulApproxInverse_comp`).
* `TauCeti.CartierModule.isogenies_forget_map_iff`: a morphism of Cartier modules is an isogeny
  exactly when its underlying additive map is.
* `TauCeti.CartierModule.isogenies_iff`: a criterion in terms of elements.

## References

* B. Antieau, A. Mathew, M. Morrow and T. Nikolaus, *On the Beilinson fiber square*, Duke Math. J.
  171 (2022), Proposition 3.1 and its proof.
-/

public section

universe v

open CategoryTheory Preadditive

namespace TauCeti.CartierModule

variable {p : ℕ} {M N : CartierModule.{v} p}

/-! ### Inverses up to an integer -/

section ApproxInverse

variable (f : M ⟶ N) (g : N →+ M) (n : ℕ) (hgf : ∀ x, g (f.hom x) = n • x)
  (hfg : ∀ y, f.hom (g y) = n • y)

include hgf in
/-- If `g ∘ f = n`, then `n` kills the kernel of `f`. -/
private lemma nsmul_eq_nsmul_of_hom_eq {x x' : M} (h : f.hom x = f.hom x') : n • x = n • x' := by
  rw [← hgf, ← hgf, h]

/-- Let `f` be a morphism of Cartier modules and let `g` be an additive map in the other direction
with `g ∘ f = n` and `f ∘ g = n`. Then `n • g` is a morphism of Cartier modules, although `g` need
not be one. -/
def nsmulApproxInverse : N ⟶ M where
  hom := n • g
  map_F' y := by
    rw [smul_apply, smul_apply, map_nsmul]
    exact nsmul_eq_nsmul_of_hom_eq f g n hgf (by simp [hfg])
  map_V' y := by
    rw [smul_apply, smul_apply, map_nsmul]
    exact nsmul_eq_nsmul_of_hom_eq f g n hgf (by simp [hfg])

@[simp]
theorem nsmulApproxInverse_hom : (nsmulApproxInverse f g n hgf hfg).hom = n • g := (rfl)

/-- The morphism `n • g` is an inverse of `f` up to `n ^ 2`. -/
@[reassoc (attr := simp)]
theorem comp_nsmulApproxInverse : f ≫ nsmulApproxInverse f g n hgf hfg = n ^ 2 • 𝟙 M := by
  ext x
  simp [hgf, pow_two, mul_nsmul]

/-- The morphism `n • g` is an inverse of `f` up to `n ^ 2`. -/
@[reassoc (attr := simp)]
theorem nsmulApproxInverse_comp : nsmulApproxInverse f g n hgf hfg ≫ f = n ^ 2 • 𝟙 N := by
  ext y
  simp [hfg, pow_two, mul_nsmul]

end ApproxInverse

/-! ### Isogenies -/

variable (f : M ⟶ N)

/-- A morphism of Cartier modules is an isogeny exactly when its underlying homomorphism of abelian
groups is. -/
theorem isogenies_forget_map_iff :
    isogenies AddCommGrpCat ((forget p).map f) ↔ isogenies (CartierModule p) f := by
  rw [← inverseImage_isogenies (forget.{v} p), MorphismProperty.inverseImage_iff]

/-- A morphism `f : M ⟶ N` of Cartier modules is an isogeny exactly when there is a nonzero integer
`n` which kills the kernel of `f` and such that `n • y` is in the image of `f` for every `y` in
`N`. -/
theorem isogenies_iff :
    isogenies (CartierModule p) f ↔
      ∃ n : ℕ, n ≠ 0 ∧ (∀ x, f.hom x = 0 → n • x = 0) ∧ ∀ y, ∃ x, f.hom x = n • y :=
  (isogenies_forget_map_iff f).symm.trans (AddCommGrpCat.isogenies_iff _)

end TauCeti.CartierModule
