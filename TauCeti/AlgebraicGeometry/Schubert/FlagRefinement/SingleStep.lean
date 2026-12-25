/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Inserting a single missing step in a flag

Let `E` be a finite locally free sheaf on `X`, let `q` be a weakly decreasing list of `m + 1`
quotient ranks, and let `F : T ⟶ E.obj.flagBundle (q ∘ i.succAbove)` be a family of flags with
every step except the one at position `i`. Assume that `E` has constant rank `N` along the family
and that the retained ranks are at most `N`.

Let `U ≤ V` be the consecutive kernels of the family around the missing step, with zero and the
whole bundle at the ends. Refining the family to flags of ranks `q` amounts to choosing one kernel
`W` with `U ≤ W ≤ V`. The scheme of refinements is thus the relative Grassmannian over `T` of the
successive quotient `V / U`, with quotient rank `q i` minus the corank of `V`.

For example, retain a plane and a hyperplane in a bundle of rank four and insert a line in the
plane. Here `q = (3, 2, 1)` and `i = 0`, the successive quotient is the plane itself, and the
refinements are its quotients of rank `3 - 2 = 1`. Omitting the hyperplane instead, `i = 2`, the
successive quotient is that of the whole bundle by the plane, again with quotients of rank one.

* `FiniteLocallyFreeSheaf.flagFamilyStepIso` is the isomorphism over `T` between the refinements
  and the relative Grassmannian. By `flagFamilyStepIso_hom_left` it first passes to the flag of
  one step in the successive quotient given by `FiniteLocallyFreeSheaf.flagFamilyGapIso`, and then
  to its step by `AlgebraicGeometry.Scheme.Modules.flagBundleIsoGrassmannian`.
* `FiniteLocallyFreeSheaf.flagFamilyStepLift` inserts the universal kernel of the Grassmannian
  into the family. The square with the forgetful morphism is Cartesian by
  `isPullback_flagFamilyStepLift`. The retained steps are those of the family by
  `flagFamilyStepLift_flagBundleπ_succAbove`. The new step is described by
  `flagBundleπ_flagFamilyStepLift_flagBundleπ_self`.
* `FiniteLocallyFreeSheaf.flagBundleForgetStepIso` is the case of the universal retained flag,
  where `E` has rank `N` along the whole retained flag bundle.

The quotient rank `d` comes with an equation, so it can be given in simplified form.

## Sources

This is the case of one inserted step in the refinement formula in J.-P. Jouanolou, SGA 5,
Exposé VII, §5, (5.1). Compare Qingyuan Jiang, *Derived Grassmannians and derived Schur functors*,
Corollary 4.34(3) (arXiv:2212.10488v3), in the classical setting with quotient ranks in reverse
order.

Adapted from `Grassmannians.Refinement.RelativeSingle` in Richard Eager's unpublished Lean
formalization of Grassmannians. The universal case follows
`FiniteLocallyFreeSheaf.flagBundleForgetIsoPi` in
`TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X T : Scheme.{u}} {m N d : ℕ} {q : Fin (m + 1) → ℕ} {i : Fin (m + 1)}

variable (E : FiniteLocallyFreeSheaf X)

local notation "he" => Fin.strictMono_succAbove i
local notation "ranks" => StrictMono.gapRanks he Finset.univ i q
local notation "steps" => StrictMono.gapSteps he Finset.univ i

-- Only one gap is nonempty, so filling it already gives the entire flag.
private instance : IsIso (E.obj.intermediateFlagBundleProjection q steps) :=
  E.obj.isIso_intermediateFlagBundleProjection q _
    (StrictMono.bijective_gapSteps_succAbove_entries he _ (Finset.mem_univ i)).surjective

section Family

variable (F : T ⟶ E.obj.flagBundle (q ∘ i.succAbove))
  (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase (q ∘ i.succAbove)) x) = N)
  (hq : Antitone q) (hb : ∀ j, q (i.succAbove j) ≤ N)
  (hd : q i - Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i = d)

local notation "B" => E.flagFamilyGapBundle F hE (hq.comp_monotone (StrictMono.monotone he)) hb i

/-- **Refinement by one step.** Inserting the missing step `i` in the family `F` amounts to
choosing a quotient of rank `d` of the successive quotient around it, where `d` is `q i` minus the
next retained rank, or minus zero if `i` is the last step. -/
def flagFamilyStepIso :
    (Over.pullback F).obj (Over.mk (E.obj.flagBundleForget q (StrictMono.monotone he))) ≅
      Over.mk ((B).obj.grassmannianToBase d) :=
  (Over.pullback F).mapIso (asIso (E.obj.intermediateFlagBundleProjection q steps)) ≪≫
    E.flagFamilyGapIso F hE he hq hb Finset.univ i ≪≫
      (B).obj.flagBundleIsoGrassmannian ranks
        (StrictMono.gapCount_succAbove_self he _ (Finset.mem_univ i))
        (Fin.cast (StrictMono.gapCount_succAbove_self he _ (Finset.mem_univ i)).symm 0)
        ((StrictMono.gapRanks_succAbove he _ i q _).trans hd)

/-- The isomorphism restricts a refinement to the intermediate flag with every step, passes to the
flag of the successive quotient, and projects to its only step `j`. The rank of this step is
computed by `StrictMono.gapRanks_succAbove`. -/
theorem flagFamilyStepIso_hom_left (j : Fin (StrictMono.gapCount he Finset.univ i)) :
    (E.flagFamilyStepIso F hE hq hb hd).hom.left =
      ((Over.pullback F).map (E.obj.intermediateFlagBundleProjection q steps)).left ≫
        (E.flagFamilyGapIso F hE he hq hb Finset.univ i).hom.left ≫
          (B).obj.flagBundleπ ranks j ≫ eqToHom (congrArg (B).obj.grassmannian
            ((StrictMono.gapRanks_succAbove he _ i q j).trans hd)) := by
  have h := StrictMono.gapCount_succAbove_self he _ (Finset.mem_univ i)
  obtain rfl : j = Fin.cast h.symm 0 := by
    have := Fin.subsingleton_iff_le_one.mpr h.le
    exact Subsingleton.elim _ _
  simp [flagFamilyStepIso, flagBundleIsoGrassmannian_hom_left]

/-- The map from the relative Grassmannian of the successive quotient to the flag bundle of `E`.
It inserts the universal kernel in the family `F` as step `i`. -/
def flagFamilyStepLift : (B).obj.grassmannian d ⟶ E.obj.flagBundle q :=
  (E.flagFamilyStepIso F hE hq hb hd).inv.left ≫
    pullback.fst (E.obj.flagBundleForget q (StrictMono.monotone he)) F

/-- The inverse isomorphism inserts the universal kernel. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepIso_inv_left_fst :
    (E.flagFamilyStepIso F hE hq hb hd).inv.left ≫
        pullback.fst (E.obj.flagBundleForget q (StrictMono.monotone he)) F =
      E.flagFamilyStepLift F hE hq hb hd :=
  (rfl)

/-- Inserting the kernel given by the forward map recovers the refining flag. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepIso_hom_left_flagFamilyStepLift :
    (E.flagFamilyStepIso F hE hq hb hd).hom.left ≫ E.flagFamilyStepLift F hE hq hb hd =
      pullback.fst (E.obj.flagBundleForget q (StrictMono.monotone he)) F := by
  rw [← flagFamilyStepIso_inv_left_fst, Over.hom_left_inv_left_assoc]

/-- Inserting a flag of one step in the successive quotient by `flagFamilyGapIso` is inserting its
kernel, up to the enumeration of all steps by `StrictMono.gapSteps`. The inverse of
`flagFamilyGapIso` is computed by `flagFamilyGapIso_inv_left_fst`. -/
@[reassoc]
theorem flagBundleπ_flagFamilyStepLift_flagBundleForget
    (j : Fin (StrictMono.gapCount he Finset.univ i)) :
    (B).obj.flagBundleπ ranks j ≫ eqToHom (congrArg (B).obj.grassmannian
        ((StrictMono.gapRanks_succAbove he _ i q j).trans hd)) ≫
          E.flagFamilyStepLift F hE hq hb hd ≫ E.obj.flagBundleForget q (steps).entries_mono =
      (E.flagFamilyGapIso F hE he hq hb Finset.univ i).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q steps).hom F := by
  have h := E.flagFamilyStepIso_hom_left_flagFamilyStepLift F hE hq hb hd
  rw [E.flagFamilyStepIso_hom_left F hE hq hb hd j] at h
  rw [← cancel_epi (E.flagFamilyGapIso F hE he hq hb Finset.univ i).hom.left,
    ← cancel_epi ((Over.pullback F).map (E.obj.intermediateFlagBundleProjection q steps)).left]
  simp only [Category.assoc] at h
  rw [Over.hom_left_inv_left_assoc, reassoc_of% h]
  simp

/-- The new step `i` of the insertion is the inserted step of the intermediate flag. Its rank there
is identified with `q i` by `StrictMono.gapSteps_succAbove_entries_gapInsert`. The formula
`flagFamilyGapIso_inv_left_fst_flagBundleπ_assoc` expands the right-hand side. -/
@[reassoc]
theorem flagBundleπ_flagFamilyStepLift_flagBundleπ_self
    (j : Fin (StrictMono.gapCount he Finset.univ i)) :
    (B).obj.flagBundleπ ranks j ≫ eqToHom (congrArg (B).obj.grassmannian
        ((StrictMono.gapRanks_succAbove he _ i q j).trans hd)) ≫
          E.flagFamilyStepLift F hE hq hb hd ≫ E.obj.flagBundleπ q i =
      (E.flagFamilyGapIso F hE he hq hb Finset.univ i).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q steps).hom F ≫
          E.obj.flagBundleπ (q ∘ (steps).entries) (StrictMono.gapInsert he Finset.univ i j) ≫
            eqToHom (congrArg (E.obj.grassmannian ∘ q)
              (StrictMono.gapSteps_succAbove_entries_gapInsert he _ i j)) := by
  have h := eqToHom_naturality (E.obj.flagBundleπ q)
    (StrictMono.gapSteps_succAbove_entries_gapInsert he _ i j)
  rw [eqToHom_refl, Category.id_comp] at h
  rw [← h, ← E.obj.flagBundleForget_flagBundleπ_assoc q (steps).entries_mono,
    flagBundleπ_flagFamilyStepLift_flagBundleForget_assoc]

/-- Inserting one step exhibits the relative Grassmannian of the successive quotient as the
pullback of the forgetful morphism along the family. -/
theorem isPullback_flagFamilyStepLift :
    IsPullback (E.flagFamilyStepLift F hE hq hb hd) ((B).obj.grassmannianToBase d)
      (E.obj.flagBundleForget q (StrictMono.monotone he)) F := by
  rw [← flagFamilyStepIso_inv_left_fst]
  exact IsPullback.of_over_pullback_iso (E.flagFamilyStepIso F hE hq hb hd).symm

/-- Forgetting the inserted step recovers the family. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepLift_flagBundleForget :
    E.flagFamilyStepLift F hE hq hb hd ≫ E.obj.flagBundleForget q (StrictMono.monotone he) =
      (B).obj.grassmannianToBase d ≫ F :=
  (E.isPullback_flagFamilyStepLift F hE hq hb hd).w

/-- The retained steps are those of the family. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepLift_flagBundleπ_succAbove (j : Fin m) :
    E.flagFamilyStepLift F hE hq hb hd ≫ E.obj.flagBundleπ q (i.succAbove j) =
      (B).obj.grassmannianToBase d ≫ F ≫ E.obj.flagBundleπ (q ∘ i.succAbove) j := by
  rw [← E.obj.flagBundleForget_flagBundleπ q (StrictMono.monotone he),
    flagFamilyStepLift_flagBundleForget_assoc]

/-- Insertion lies over the base of `E`. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepLift_toBase :
    E.flagFamilyStepLift F hE hq hb hd ≫ E.obj.flagBundleToBase q =
      (B).obj.grassmannianToBase d ≫ F ≫ E.obj.flagBundleToBase (q ∘ i.succAbove) := by
  rw [← E.obj.flagBundleForget_toBase q (StrictMono.monotone he),
    flagFamilyStepLift_flagBundleForget_assoc]

end Family

variable (hE : ∀ y : E.obj.flagBundle (q ∘ i.succAbove),
    E.rank (E.obj.flagBundleToBase (q ∘ i.succAbove) y) = N)
  (hq : Antitone q) (hb : ∀ j, q (i.succAbove j) ≤ N)
  (hd : q i - Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i = d)

/-- **Forgetting one step.** The morphism forgetting step `i` is the relative Grassmannian of
the successive quotient around it on the retained flag bundle. -/
def flagBundleForgetStepIso :
    Over.mk (E.obj.flagBundleForget q (StrictMono.monotone he)) ≅
      Over.mk ((E.flagFamilyGapBundle (𝟙 _) (by rwa [Category.id_comp])
        (hq.comp_monotone (StrictMono.monotone he)) hb i).obj.grassmannianToBase d) :=
  have hE' : ∀ y, E.rank ((𝟙 _ ≫ E.obj.flagBundleToBase (q ∘ i.succAbove)) y) = N := by
    rwa [Category.id_comp]
  let H := E.isPullback_flagFamilyStepLift (𝟙 _) hE' hq hb hd
  have := H.isIso_fst_of_isIso
  (Over.isoMk (asIso (E.flagFamilyStepLift (𝟙 _) hE' hq hb hd))
    (H.w.trans (Category.comp_id _))).symm

/-- The inverse inserts the universal kernel in the universal retained flag. -/
@[simp]
theorem flagBundleForgetStepIso_inv_left :
    (E.flagBundleForgetStepIso hE hq hb hd).inv.left =
      E.flagFamilyStepLift (𝟙 _) (by rwa [Category.id_comp]) hq hb hd := by
  simp only [flagBundleForgetStepIso, Iso.symm_inv, Over.isoMk_hom_left, asIso_hom]

/-- Every flag is recovered by inserting its step `i` in the remaining flag. -/
@[reassoc (attr := simp)]
theorem flagBundleForgetStepIso_hom_left_flagFamilyStepLift :
    (E.flagBundleForgetStepIso hE hq hb hd).hom.left ≫
      E.flagFamilyStepLift (𝟙 _) (by rwa [Category.id_comp]) hq hb hd = 𝟙 _ := by
  rw [← E.flagBundleForgetStepIso_inv_left hE hq hb hd, Over.hom_left_inv_left]

/-- Inserting the universal kernel and then recovering it from the refined flag is the identity. -/
@[reassoc (attr := simp)]
theorem flagFamilyStepLift_flagBundleForgetStepIso_hom_left :
    E.flagFamilyStepLift (𝟙 _) (by rwa [Category.id_comp]) hq hb hd ≫
      (E.flagBundleForgetStepIso hE hq hb hd).hom.left = 𝟙 _ := by
  rw [← E.flagBundleForgetStepIso_inv_left hE hq hb hd]
  exact Over.inv_left_hom_left _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
