/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Congr

/-!
# Completing a flag by complete flags of its successive quotients

Let `E` be a finite locally free sheaf of rank `n + 1`. A complete flag has quotient ranks
`n, …, 1`. Given a family over `T` of partial flags, which keeps the positions `e : Fin m → Fin n`
of a complete flag, completing it amounts to choosing a complete flag in each successive quotient
`V / U`, for consecutive kernels `U ≤ V` including zero and the whole bundle at the ends. If `d`
steps are missing in a gap, then `V / U` has rank `d + 1` and its flags have quotient ranks
`d, …, 1`.

For example, retain a plane in a bundle of rank `n + 3`. A complete flag is then a line in the
plane together with a complete flag of the quotient, which has rank `n + 1`. The numbers of missing
steps are `![1, n]`, and the two lists of quotient ranks are `(1)` and `(n, …, 1)`.

* `FiniteLocallyFreeSheaf.rank_flagFamilyGapBundle_sub_val`: the successive quotient in a gap has
  rank one more than the number of missing steps.
* `FiniteLocallyFreeSheaf.pullbackCompleteFlagBundleForgetIsoPi`: the completions of a family are
  the product over `T` of the flag bundles of the successive quotients with ranks `d t, …, 1`.
* `FiniteLocallyFreeSheaf.completeFlagBundleForgetIsoPi`: the corresponding product for the
  universal partial flag, over the retained flag bundle.

The numbers `d t` come with an equation, so they can be given in simplified form. The formula
`StrictMono.gapCount_univ` computes them. In both products the projection to gap `t` forgets the
steps inserted in the other gaps, applies `FiniteLocallyFreeSheaf.flagFamilyGapIso` and rewrites
the list of ranks by `Scheme.Modules.flagBundleCongr`. In the other direction, the step of an
assembled flag at a position inserted in gap `t`, or at a retained position, is computed from the
flag in the factor `t`.

The products only use that the quotient ranks are `n, …, 1`. The ambient rank `N` can be any upper
bound for the retained ranks. With `N = n + 1` the flags are complete.

## Sources

See J.-P. Jouanolou, SGA 5, Exposé VII, §5, (5.1), and J. Weyman, *Cohomology of Vector Bundles
and Syzygies* (2003), proof of Theorem 4.1.8. Compare Q. Jiang, *Derived Grassmannians and derived
Schur functors*, arXiv:2212.10488v3, Corollary 4.35, in the classical setting with quotient ranks
in reverse order.

Adapted from `Grassmannians.Refinement.Relative` in Richard Eager's unpublished Lean formalization
of Grassmannians. The two products and their projection formulas specialize those of
`TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X T : Scheme.{u}} {N n m : ℕ} {e : Fin m → Fin n} (E : FiniteLocallyFreeSheaf X)

local notation "ranks" => fun i : Fin n ↦ n - Fin.val i
-- The ranks are antitone. The term proves this for `(n - ·) ∘ Fin.val`, which unfolds to `ranks`.
local notation "hq" => Antitone.comp_monotone antitone_const_tsub Fin.val_strictMono.monotone

section Family

variable (F : T ⟶ E.obj.flagBundle ((fun i : Fin n ↦ n - i.val) ∘ e))

/-- Let `E` have rank `n + 1` along a family keeping some steps of a complete flag. The successive
quotient in gap `t` has rank one more than `he.gapCount Finset.univ t`, the number of missing steps
there. The products below call this number `d t`. -/
theorem rank_flagFamilyGapBundle_sub_val
    (hE : ∀ x : T, E.rank
      ((F ≫ E.obj.flagBundleToBase ((fun i : Fin n ↦ n - i.val) ∘ e)) x) = n + 1)
    (he : StrictMono e) (t : Fin (m + 1)) (x : T) :
    (E.flagFamilyGapBundle F hE ((hq).comp_monotone he.monotone)
      (fun i ↦ (Nat.sub_le n (e i)).trans n.le_succ) t).rank x =
        he.gapCount Finset.univ t + 1 := by
  rw [rank_flagFamilyGapBundle, he.gapCount_univ_add_one]

variable (hE : ∀ x : T, E.rank
    ((F ≫ E.obj.flagBundleToBase ((fun i : Fin n ↦ n - i.val) ∘ e)) x) = N)
  (he : StrictMono e) (hb : ∀ i, n - (e i).val ≤ N) {d : Fin (m + 1) → ℕ}
  (hd : ∀ t, he.gapCount Finset.univ t = d t)

/-- **Completing a family of flags.** The flags of quotient ranks `n, …, 1` refining the family `F`
are the tuples of flags of its successive quotients, of quotient ranks `d t, …, 1` in gap `t`. Here
`d t` is the number of missing steps in the gap. -/
def pullbackCompleteFlagBundleForgetIsoPi :
    (Over.pullback F).obj (Over.mk (E.obj.flagBundleForget ranks he.monotone)) ≅
      ∏ᶜ fun t ↦ Over.mk
        ((E.flagFamilyGapBundle F hE ((hq).comp_monotone he.monotone) hb t).obj.flagBundleToBase
          fun i : Fin (d t) ↦ d t - i.val) :=
  E.pullbackFlagBundleForgetIsoPi F hE he hq hb ≪≫
    Pi.mapIso fun t ↦ Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]

/-- Projecting a completion to gap `t` forgets the steps inserted in every other gap and passes to
the successive quotient. -/
@[reassoc (attr := simp)]
theorem pullbackCompleteFlagBundleForgetIsoPi_hom_π (t : Fin (m + 1)) :
    (E.pullbackCompleteFlagBundleForgetIsoPi F hE he hb hd).hom ≫ Pi.π _ t =
      (Over.pullback F).map
          (E.obj.intermediateFlagBundleProjection ranks (he.gapSteps Finset.univ t)) ≫
        (E.flagFamilyGapIso F hE he hq hb Finset.univ t).hom ≫
          (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).hom := by
  simp [pullbackCompleteFlagBundleForgetIsoPi]

/-- Restricting an assembled completion to gap `t` inserts the chosen flag of the successive
quotient into the family. -/
@[reassoc (attr := simp)]
theorem pullbackCompleteFlagBundleForgetIsoPi_inv_map_intermediateFlagBundleProjection
    (t : Fin (m + 1)) :
    (E.pullbackCompleteFlagBundleForgetIsoPi F hE he hb hd).inv ≫
        (Over.pullback F).map
          (E.obj.intermediateFlagBundleProjection ranks (he.gapSteps Finset.univ t)) =
      Pi.π _ t ≫ (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).inv ≫
        (E.flagFamilyGapIso F hE he hq hb Finset.univ t).inv := by
  simp [Iso.inv_comp_eq]

/-- To compute an assembled completion at entry `j` of the intermediate list for gap `t`, insert the
flag chosen in that gap into the family and take step `j`. -/
@[reassoc (attr := simp)]
theorem pullbackCompleteFlagBundleForgetIsoPi_inv_left_fst_flagBundleπ (t : Fin (m + 1))
    (j : Fin (he.gapSteps Finset.univ t).length) :
    (E.pullbackCompleteFlagBundleForgetIsoPi F hE he hb hd).inv.left ≫
        pullback.fst (E.obj.flagBundleForget ranks he.monotone) F ≫
          E.obj.flagBundleπ ranks ((he.gapSteps Finset.univ t).entries j) =
      (Pi.π (C := Over T) _ t).left ≫
        (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).inv.left ≫
          (E.flagFamilyGapIso F hE he hq hb Finset.univ t).inv.left ≫
            pullback.fst (E.obj.intermediateFlagBundle ranks (he.gapSteps Finset.univ t)).hom F ≫
              E.obj.flagBundleπ ((ranks) ∘ (he.gapSteps Finset.univ t).entries) j := by
  rw [pullbackCompleteFlagBundleForgetIsoPi, Iso.trans_inv, Over.comp_left_assoc,
    pullbackFlagBundleForgetIsoPi_inv_left_fst_flagBundleπ, ← Over.comp_left_assoc,
    Pi.mapIso_inv_π, Over.comp_left_assoc]

end Family

variable (hE : ∀ y : E.obj.flagBundle ((fun i : Fin n ↦ n - i.val) ∘ e),
    E.rank (E.obj.flagBundleToBase ((fun i : Fin n ↦ n - i.val) ∘ e) y) = N)
  (he : StrictMono e) (hb : ∀ i, n - (e i).val ≤ N) {d : Fin (m + 1) → ℕ}
  (hd : ∀ t, he.gapCount Finset.univ t = d t)

/-- **Completing the universal flag.** The morphism forgetting steps of a flag of quotient ranks
`n, …, 1` is the product, over the retained flag bundle, of the flag bundles of the successive
quotients, of quotient ranks `d t, …, 1` in gap `t`. -/
def completeFlagBundleForgetIsoPi :
    Over.mk (E.obj.flagBundleForget ranks he.monotone) ≅
      ∏ᶜ fun t ↦ Over.mk
        ((E.flagFamilyGapBundle (p := (ranks) ∘ e) (𝟙 _) (by rwa [Category.id_comp])
          ((hq).comp_monotone he.monotone) hb t).obj.flagBundleToBase
            fun i : Fin (d t) ↦ d t - i.val) :=
  E.flagBundleForgetIsoPi hE he hq hb ≪≫
    Pi.mapIso fun t ↦ Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]

/-- The universal projection to gap `t` keeps the steps inserted there and passes to the successive
quotient over the identity family. -/
@[reassoc (attr := simp)]
theorem completeFlagBundleForgetIsoPi_hom_π (t : Fin (m + 1)) :
    (E.completeFlagBundleForgetIsoPi hE he hb hd).hom ≫ Pi.π _ t =
      E.obj.intermediateFlagBundleProjection ranks (he.gapSteps Finset.univ t) ≫
        Over.pullbackId.inv.app (E.obj.intermediateFlagBundle ranks (he.gapSteps Finset.univ t)) ≫
          (E.flagFamilyGapIso (q := ranks) (𝟙 _) (by rwa [Category.id_comp]) he hq hb
            Finset.univ t).hom ≫
            (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).hom := by
  rw [completeFlagBundleForgetIsoPi, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    flagBundleForgetIsoPi_hom_π_assoc]

/-- Restricting a flag assembled from a tuple of flags to gap `t` recovers the intermediate flag
with the steps inserted there. -/
@[reassoc (attr := simp)]
theorem completeFlagBundleForgetIsoPi_inv_intermediateFlagBundleProjection (t : Fin (m + 1)) :
    (E.completeFlagBundleForgetIsoPi hE he hb hd).inv ≫
        E.obj.intermediateFlagBundleProjection ranks (he.gapSteps Finset.univ t) =
      Pi.π _ t ≫ (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).inv ≫
        (E.flagFamilyGapIso (q := ranks) (𝟙 _) (by rwa [Category.id_comp]) he hq hb
          Finset.univ t).inv ≫
          Over.pullbackId.hom.app
            (E.obj.intermediateFlagBundle ranks (he.gapSteps Finset.univ t)) := by
  rw [completeFlagBundleForgetIsoPi, Iso.trans_inv, Category.assoc,
    flagBundleForgetIsoPi_inv_intermediateFlagBundleProjection, Pi.mapIso_inv_π_assoc]

/-- To compute a flag assembled from a tuple of flags at entry `j` of the intermediate list for gap
`t`, insert the flag chosen in that gap into the universal flag and take step `j`. -/
@[reassoc (attr := simp)]
theorem completeFlagBundleForgetIsoPi_inv_left_flagBundleπ (t : Fin (m + 1))
    (j : Fin (he.gapSteps Finset.univ t).length) :
    (E.completeFlagBundleForgetIsoPi hE he hb hd).inv.left ≫
        E.obj.flagBundleπ ranks ((he.gapSteps Finset.univ t).entries j) =
      (Pi.π (C := Over (E.obj.flagBundle ((ranks) ∘ e))) _ t).left ≫
        (Scheme.Modules.flagBundleCongr _ (hd t) fun i ↦ by simp [hd t]).inv.left ≫
          (E.flagFamilyGapIso (q := ranks) (𝟙 _) (by rwa [Category.id_comp]) he hq hb
            Finset.univ t).inv.left ≫
          pullback.fst (E.obj.intermediateFlagBundle ranks (he.gapSteps Finset.univ t)).hom (𝟙 _) ≫
            E.obj.flagBundleπ ((ranks) ∘ (he.gapSteps Finset.univ t).entries) j := by
  rw [completeFlagBundleForgetIsoPi, Iso.trans_inv, Over.comp_left_assoc,
    flagBundleForgetIsoPi_inv_left_flagBundleπ, ← Over.comp_left_assoc, Pi.mapIso_inv_π,
    Over.comp_left_assoc]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
