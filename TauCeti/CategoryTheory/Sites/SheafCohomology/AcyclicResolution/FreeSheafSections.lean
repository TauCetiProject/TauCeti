/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeSheafSections

/-!
# Exactness of section complexes with arbitrary coefficient universes

For a functor of free abelian sheaves `Φ`, morphisms `Φ V ⟶ F` identify with sections of `F`
over `V`. If `Extⁿ⁺¹(Φ V, F)` vanishes, the section complex of an acyclic resolution of `F` is
exact in degree `n + 1`. This applies both to ordinary free sheaves and to free sheaves on
universe-lifted representables, so coefficients need not live in the morphism universe of the
site.

The criterion is the sectionwise form of `CochainComplex.extMk_succ_eq_zero_iff`, which computes
Ext from an acyclic resolution. It allows affine vanishing with lifted coefficients to imply
vanishing of higher direct images.

## References

* The Stacks Project, Lemma 21.7.4 (tag 072W), higher direct images and local cohomology.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w v u

namespace TauCeti.CategoryTheory.FreeSheafSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If `Extⁿ⁺¹(Φ V, F)` vanishes and the terms of a resolution of `F` are acyclic for
`Hom(Φ V, -)`, every cycle of its section complex over `V` in degree `n + 1` is a boundary.
This applies to free sheaves on representables with coefficients in any universe. -/
lemma exists_d_hom_app_eq_of_resolution [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
    (e : FreeSheafSections Φ) {F : Sheaf J AddCommGrpCat.{w}}
    {K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ}
    (ι : F ⟶ K.X 0) [Mono ι] (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact) (hK : ∀ j, K.ExactAt (j + 1))
    (V : C) (hKV : ∀ j k, Subsingleton (Ext.{w'} (Φ.obj V) (K.X j) (k + 1))) (n : ℕ)
    (hF : Subsingleton (Ext.{w'} (Φ.obj V) F (n + 1)))
    (s : (K.X (n + 1)).obj.obj (op V))
    (hs : (K.d (n + 1) (n + 2)).hom.app (op V) s = 0) :
    ∃ t : (K.X n).obj.obj (op V), (K.d n (n + 1)).hom.app (op V) t = s := by
  let f := (e.equiv V (K.X (n + 1))).symm s
  have hf : f ≫ K.d (n + 1) (n + 1 + 1) = 0 := by
    simp only [f, e.equiv_symm_comp, hs, map_zero]
  obtain ⟨g, hg⟩ := (K.extMk_succ_eq_zero_iff ι hι hι' hK hKV f hf).1 (hF.elim _ _)
  refine ⟨e.equiv V (K.X n) g, ?_⟩
  rw [← e.equiv_comp, hg]
  exact (e.equiv V (K.X (n + 1))).apply_symm_apply s

end TauCeti.CategoryTheory.FreeSheafSections
