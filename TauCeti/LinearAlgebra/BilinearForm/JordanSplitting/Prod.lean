/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Basic
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-!
# Jordan splittings of orthogonal sums

Jordan splittings of two forms combine scale by scale into a Jordan splitting of their orthogonal
sum: if `N` is a Jordan splitting of a form `B` on `M` and `N'` one of a form `C`
on `M'`, then the products `N i × N' i` form a Jordan splitting of the block-diagonal form
`B.prod C` on `M × M'` (`LinearMap.BilinForm.IsJordanSplitting.prod`). This is how the Jordan
data of an orthogonal sum of lattices are read off those of the summands. In particular, for
units `a` and `b` the diagonal form `⟨π ^ k * a⟩ ⊕ ⟨π ^ l * b⟩` has the Jordan splitting whose
constituents of scales `π ^ k` and `π ^ l` are its two summands
(`LinearMap.BilinForm.isJordanSplitting_prod_toBilin'`).

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §91C.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {B : BilinForm R M} {C : BilinForm R M'} {π : R} {N : ℕ → Submodule R M}
  {N' : ℕ → Submodule R M'}

/-- **Jordan splittings of an orthogonal sum.** If `N` and `N'` are Jordan splittings of the
forms `B` and `C` with respect to `π`, then the products `N i × N' i` form a Jordan splitting of
the block-diagonal form `B.prod C`. -/
theorem IsJordanSplitting.prod (h : B.IsJordanSplitting π N) (h' : C.IsJordanSplitting π N') :
    (B.prod C).IsJordanSplitting π (fun i ↦ (N i).prod (N' i)) where
  isInternal := by
    obtain ⟨hind, htop⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).mp h.isInternal
    obtain ⟨hind', htop'⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N').mp h'.isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hind.prod hind', ?_⟩
    rw [TauCeti.iSup_prod_submodule, htop, htop', Submodule.prod_top]
  apply_eq_zero i j hij x hx y hy := by
    rw [prod_apply, h.apply_eq_zero i j hij _ hx.1 _ hy.1, h'.apply_eq_zero i j hij _ hx.2 _ hy.2,
      add_zero]
  isModular i := (h.isModular i).restrict_prod (h'.isModular i)

/-- **The diagonal Jordan splitting of `⟨π ^ k * a⟩ ⊕ ⟨π ^ l * b⟩`.** For units `a` and `b`, the
two summands are the constituents of scales `π ^ k` and `π ^ l` of a Jordan splitting. -/
theorem isJordanSplitting_prod_toBilin' {a b c d : R} (ha : IsUnit a) (hb : IsUnit b) {k l : ℕ}
    (hc : c = π ^ k * a) (hd : d = π ^ l * b) :
    ((Matrix.toBilin' !![c]).prod (Matrix.toBilin' !![d])).IsJordanSplitting π
      fun i ↦ Submodule.prod (if i = k then ⊤ else ⊥) (if i = l then ⊤ else ⊥) := by
  subst hc hd
  exact (isModular_toBilin'_mul ha).isJordanSplitting.prod
    (isModular_toBilin'_mul hb).isJordanSplitting

end LinearMap.BilinForm
