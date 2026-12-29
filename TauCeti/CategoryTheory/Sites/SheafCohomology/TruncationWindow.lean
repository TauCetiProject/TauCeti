/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda

/-!
# Uniform stabilization of truncation cohomology on a site

For a complex of abelian sheaves, the cohomology over an object of the site is computed by
the shifted additive coyoneda functor of its free abelian sheaf placed in degree zero.
The three vanishing groups in the proof of Stacks Project, Lemma 21.23.7 (Tag 0D6M),
give an explicit common bound for two adjacent degrees on every member of a family.
-/

public section

universe u v w

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory Limits Pretriangulated DerivedCategory DerivedCategory.TStructure

/-- A common stage for stabilization in degrees `m - 1` and `m`. The bound `b t`
controls the vanishing of the groups of total degree `t`. -/
def truncationCohomologyBound (b : ℤ → ℤ) (m : ℤ) : ℕ :=
  (1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))).toNat

example : truncationCohomologyBound (fun _ ↦ 0) 0 = 1 := by decide

example : truncationCohomologyBound (fun _ ↦ 0) (-3) = 4 := by decide

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
  (E : DerivedCategory A)

/-- The second arrow of the truncation triangle is the transition followed by the
comparison isomorphism from truncating the projection. -/
private lemma truncationTransition_fac (q : ℤ) :
    (t.natTransTruncGEOfLE q (q + 1) (by omega)).app E ≫
      (t.truncGE (q + 1)).map ((t.truncGEπ q).app E) =
        (t.truncGEπ (q + 1)).app ((t.truncGE q).obj E) := by
  apply t.from_truncGE_obj_ext
  rw [← Category.assoc, t.π_natTransTruncGEOfLE_app]
  exact ((t.truncGEπ (q + 1)).naturality ((t.truncGEπ q).app E)).symm

/-- Vanishing on the two adjacent shifts of the fibre makes the transition invertible
after applying a shifted homological functor. -/
private lemma isIso_truncationTransition (F : DerivedCategory A ⥤ AddCommGrpCat.{w})
    [F.IsHomological] [F.ShiftSequence ℤ] (q k : ℤ)
    (h₀ : IsZero ((F.shift k).obj ((singleFunctor A q).obj ((homologyFunctor A q).obj E))))
    (h₁ : IsZero ((F.shift (k + 1)).obj
      ((singleFunctor A q).obj ((homologyFunctor A q).obj E)))) :
    IsIso ((F.shift k).map ((t.natTransTruncGEOfLE q (q + 1) (by omega)).app E)) := by
  have hT := t.triangleLTGE_distinguished (q + 1) ((t.truncGE q).obj E)
  let e := (t.truncGELTIsoLTGE q (q + 1)).symm.app E ≪≫
    truncGETruncLTIsoSingleFunctor E q
  have hmono := (F.homologySequence_mono_shift_map_mor₂_iff _ hT k).mpr
    ((h₀.of_iso ((F.shift k).mapIso e)).eq_of_src _ _)
  have hepi := (F.homologySequence_epi_shift_map_mor₂_iff _ hT k (k + 1) rfl).mpr
    ((h₁.of_iso ((F.shift (k + 1)).mapIso e)).eq_of_tgt _ _)
  have hiso := t.isIso_truncGE_map_truncGEπ_app (q + 1) q (by omega) E
  have hcomp := congrArg (F.shift k).map (truncationTransition_fac E q)
  rw [Functor.map_comp] at hcomp
  have hsecond : IsIso ((F.shift k).map ((t.truncGEπ (q + 1)).app
      ((t.truncGE q).obj E))) := by
    -- Instance search needs the triangle projection used by the exact sequence.
    change IsIso ((F.shift k).map
      (((t.triangleLTGE (q + 1)).obj ((t.truncGE q).obj E)).mor₂))
    exact isIso_of_mono_of_epi _
  exact IsIso.of_isIso_fac_right hcomp

end

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- For a complex `E` of abelian sheaves, suppose that over every member `V i` the
cohomology of the sheaf `Hʲ(E)` vanishes in degrees `p > b (p + j)`. Then the canonical
transition from the truncation at `-n-1` to that at `-n` induces isomorphisms on
cohomology over `V i` in degrees `m - 1` and `m`, uniformly in `i`. The family need
not cover, since the argument applies separately to each member. -/
theorem truncationCohomologyWindow {ι : Type*} (V : ι → C)
    (E : DerivedCategory (Sheaf J AddCommGrpCat.{v})) (b : ℤ → ℤ) (m : ℤ)
    (hvan : ∀ i (p : ℕ) (j : ℤ), b (p + j) < p →
      IsZero (Sheaf.H'.{w} ((homologyFunctor _ j).obj E) p (V i)))
    (n : ℕ) (hn : truncationCohomologyBound b m ≤ n) (i : ι) :
    let F := preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
      ((freeYonedaSheafFunctor J).obj (V i))))
    let f := (t.natTransTruncGEOfLE (-(n : ℤ) - 1) (-(n : ℤ) - 1 + 1) (by omega)).app E
    IsIso ((F.shift (m - 1)).map f) ∧ IsIso ((F.shift m).map f) := by
  intro F f
  have hb : 1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))
      ≤ (n : ℤ) := by
    unfold truncationCohomologyBound at hn
    omega
  let q := -(n : ℤ) - 1
  let H := (homologyFunctor _ q).obj E
  have hz (k : ℤ) (hk : m - 1 ≤ k) (ht : b k < (n : ℤ) + 1 + k) :
      IsZero ((F.shift k).obj ((singleFunctor _ q).obj H)) := by
    let p := ((n : ℤ) + 1 + k).toNat
    have hp : (n : ℤ) + 1 + k = p := by omega
    -- The total degree in the bound is k since p + q = k.
    have hv := hvan i p q (by
      rw [show (p : ℤ) + q = k by omega, ← hp]
      exact ht)
    rw [sheafH'_eq] at hv
    let e := ((singleFunctors _).shiftIso ((n : ℤ) + 1) q 0 (by omega)).symm.app H
    exact hv.of_iso ((F.shift k).mapIso e ≪≫ (F.shiftIso _ _ _ hp).app _ ≪≫
      (Abelian.extFunctorObjIsoPreadditiveCoyoneda ((freeYonedaSheafFunctor J).obj (V i))
        p).symm.app H)
  have step (k : ℤ) (h₀ : m - 1 ≤ k) (h₁ : b k < (n : ℤ) + 1 + k)
      (h₂ : b (k + 1) < (n : ℤ) + 1 + (k + 1)) : IsIso ((F.shift k).map f) := by
    exact isIso_truncationTransition E F q k (hz k h₀ h₁) (hz (k + 1) (by omega) h₂)
  exact ⟨step (m - 1) le_rfl (by omega) (by rw [sub_add_cancel]; omega),
    step m (by omega) (by omega) (by omega)⟩

end TauCeti.CategoryTheory
