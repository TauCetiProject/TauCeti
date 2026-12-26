/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Baer.Ext

/-!
# Global dimension detected by cyclic modules

A cyclic module over a preadditive category `C` is a quotient of a representable. The global
dimension of `ModCat.{v} C` is at most `n` exactly when every cyclic module has projective
dimension at most `n` (`TauCeti.ModCat.globalDimension_le_iff_cyclic`). For modules over a
ring this is Auslander's bound of the global dimension by the cyclic modules `R ⧸ I`, stated as
`ModuleCat.hasProjectiveDimensionLE_of_quotients`.

The criterion also computes global dimension as the supremum over cyclic modules, and shows that
the global dimension is at most `n + 1` exactly when every subobject of a representable has
projective dimension at most `n`
(`TauCeti.ModCat.globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE`).
It assumes that `ModCat.{v} C` has enough injectives, as happens when `C` is essentially small
in the universe `v` and `ModCat.{v} C` is Grothendieck abelian.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*,
  Nagoya Math. J. 9 (1955), 67–77, Theorem 1 (a)–(b), for the ring case.
-/

public section

open CategoryTheory Limits Abelian

namespace TauCeti.ModCat

universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- **Auslander's cyclic-module criterion.** If `ModCat.{v} C` has enough injectives (for
instance when `C` is essentially small in the universe `v`), its global dimension is at most `n`
exactly when every quotient of a representable has projective dimension at most `n`. -/
theorem globalDimension_le_iff_cyclic [EnoughInjectives (ModCat.{v} C)] (n : ℕ) :
    Abelian.globalDimension (ModCat.{v} C) ≤ n ↔
      ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
        HasProjectiveDimensionLE (cokernel I.arrow) n := by
  let := HasExt.standard (ModCat.{v} C)
  refine ⟨fun h X I ↦ (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).mp h _,
    fun h ↦ (Abelian.globalDimension_le_iff_hasInjectiveDimensionLE _ n).mpr fun M ↦ ?_⟩
  refine (hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic M n).mpr fun X I ↦ ?_
  have := h X I
  exact HasProjectiveDimensionLT.subsingleton _ _ _ le_rfl M

/-- If `ModCat.{v} C` has enough injectives, its global dimension is the supremum of the
projective dimensions of the quotients of its representable modules. For the one-object category
of the opposite ring, this specializes to Auslander's theorem
`TauCeti.globalDimension_eq_iSup_cyclic`. -/
theorem globalDimension_eq_iSup_cyclic [EnoughInjectives (ModCat.{v} C)] :
    Abelian.globalDimension (ModCat.{v} C) =
      ⨆ (X : C) (I : Subobject ((yoneda C).obj X)), projectiveDimension (cokernel I.arrow) := by
  refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ Abelian.projectiveDimension_le_globalDimension _)
  let d (X : C) (I : Subobject ((yoneda C).obj X)) := projectiveDimension (cokernel I.arrow)
  induction h : ⨆ X, ⨆ I, d X I using WithBot.recBotCoe with
  | bot =>
    refine le_bot_iff.2 ((Abelian.globalDimension_eq_bot_iff _).2 fun M ↦ ?_)
    rw [IsZero.iff_id_eq_zero]
    apply isSeparating_yoneda
    rintro P ⟨X⟩ f
    have hq : IsZero (cokernel (⊥ : Subobject ((yoneda C).obj X)).arrow) :=
      (projectiveDimension_eq_bot_iff _).1 (le_bot_iff.1 (h ▸
        le_iSup₂ (f := d) X ⊥))
    rw [Subobject.bot_arrow] at hq
    have hP : IsZero ((yoneda C).obj X) := hq.of_iso cokernelZeroIsoTarget.symm
    exact hP.eq_of_src _ _
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      exact (globalDimension_le_iff_cyclic C n).2 fun X I ↦
        (projectiveDimension_le_iff _ n).1
          ((le_iSup₂ (f := d) X I).trans h.le)

/-- If `ModCat.{v} C` has enough injectives, its global dimension is at most `n + 1` exactly when
every subobject of every representable module has projective dimension at most `n`: the cyclic
module `Hom(-, X) ⧸ I` has projective dimension at most `n + 1` exactly when the kernel `I` of
the quotient map from the projective module `Hom(-, X)` has projective dimension at most `n`. -/
theorem globalDimension_le_succ_iff_forall_hasProjectiveDimensionLE
    [EnoughInjectives (ModCat.{v} C)] (n : ℕ) :
    Abelian.globalDimension (ModCat.{v} C) ≤ (n + 1 : ℕ) ↔
      ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
        HasProjectiveDimensionLE (I : ModCat.{v} C) n := by
  rw [globalDimension_le_iff_cyclic]
  refine forall₂_congr fun X I ↦ ?_
  have hS : (ShortComplex.mk I.arrow (cokernel.π I.arrow) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  exact hS.hasProjectiveDimensionLT_X₃_iff n (inferInstanceAs (Projective ((yoneda C).obj X)))

end TauCeti.ModCat
