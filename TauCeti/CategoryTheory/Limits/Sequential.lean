/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Comparing the colimits of two isomorphic sequences

Let `F, G : ℕ ⥤ C` be sequences which are isomorphic, by isomorphisms of their terms that commute
with the maps from each term to the next. Let `c` be a colimit cocone of `F` and `d` a cocone of
`G`. This file shows that a map from the apex of `c` to that of `d`, compatible with the maps from
the terms, is an isomorphism if and only if `d` is a colimit cocone
(`CategoryTheory.Limits.IsColimit.isIso_iff_nonempty_isColimit_of_nat`). The isomorphism of
sequences is given by its components, so that no naturality for longer transitions has to be
checked.
-/

public section

namespace CategoryTheory.Limits.IsColimit

/-- Let `c` be a colimit cocone of a sequence `F`, and let `e n : F.obj n ≅ G.obj n` be isomorphisms
to the terms of a sequence `G` which commute with the maps from each term to the next. A map `f`
from the apex of `c` to the apex of a cocone `d` of `G`, which restricts on each term to `e n`
followed by the leg of `d`, is an isomorphism if and only if `d` is a colimit cocone. -/
theorem isIso_iff_nonempty_isColimit_of_nat {C : Type*} [Category* C] {F G : ℕ ⥤ C} {c : Cocone F}
    (hc : IsColimit c) (d : Cocone G) (e : ∀ n, F.obj n ≅ G.obj n)
    (he : ∀ n, F.map (homOfLE n.le_succ) ≫ (e (n + 1)).hom =
      (e n).hom ≫ G.map (homOfLE n.le_succ)) (f : c.pt ⟶ d.pt)
    (hf : ∀ n, c.ι.app n ≫ f = (e n).hom ≫ d.ι.app n) : IsIso f ↔ Nonempty (IsColimit d) := by
  let α : F ⟶ G := NatTrans.ofSequence (fun n ↦ (e n).hom) he
  let i : F ≅ G := NatIso.ofComponents e fun g ↦ α.naturality g
  have h : hc.desc ((Cocone.precompose i.hom).obj d) = f :=
    hc.hom_ext fun n ↦ (hc.fac _ n).trans (hf n).symm
  rw [← (precomposeHomEquiv i d).nonempty_congr, hc.nonempty_isColimit_iff_isIso_desc, h]

end CategoryTheory.Limits.IsColimit
