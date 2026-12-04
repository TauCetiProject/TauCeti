/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.ExtDuality

import Mathlib.Algebra.Category.Grp.Zero

/-!
# Flat dimension through injective duals

Let `C` be an essentially small `R`-linear preadditive category, with `R` commutative, and let
`E` be an injective `R`-module. For a left module `F : ModCat C`, write `F^E` for its pointwise
dual `TauCeti.ModCat.dual R E`, a right module. `Tor`–`Ext` duality
(`TauCeti.ModCat.torExtDualityLinearEquiv`) identifies `Hom_R(Tor_n(G, F), E)` with
`Extⁿ(G, F^E)`.

When `E` is moreover a cogenerator, `Hom_R(-, E)` detects zero modules, so `Tor_n(G, F)`
vanishes exactly when `Extⁿ(G, F^E)` does (`TauCeti.ModCat.isZero_tor_iff_subsingleton_ext_dual`).
Comparing the `Tor` description of flat dimension (`TauCeti.ModCat.hasFlatDimensionLT_iff`) with
the `Ext` description of injective dimension then gives

* `TauCeti.ModCat.hasFlatDimensionLT_iff_hasInjectiveDimensionLT_dual`: `F` has flat dimension
  `< n` exactly when `F^E` has injective dimension `< n`;
* `TauCeti.ModCat.flatDimension_eq_injectiveDimension_dual`: the flat dimension of `F` equals
  the injective dimension of `F^E`.

For an injective `E` that is not a cogenerator only one inequality survives
(`TauCeti.ModCat.injectiveDimension_dual_le_flatDimension`). In degree zero these statements
recover Lambek's criterion `TauCeti.ModCat.flat_iff_injective_dual`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956),
  Ch. VI, §5, Proposition 5.1, p. 120, for the duality `Extⁿ(A, Hom(B, C)) ≅ Hom(Torₙ(A, B), C)`
  for injective `C`.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, formula (5.57), p. 184, for the ring case `fd(M) = id(M°)` with the character module `M°`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{v} R)

/-- If `Tor_n(G, F)` vanishes, then so does `Extⁿ(G, F^E)` for every injective `R`-module `E`. -/
theorem subsingleton_ext_dual_of_isZero_tor [Injective E] {n : ℕ} {G : ModCat.{v} Cᵒᵖ}
    {F : ModCat.{v} C} (h : IsZero (((tor n).obj G).obj F)) :
    Subsingleton (Abelian.Ext G ((dual R E).obj (op F)) n) := by
  have hT : IsZero (((linearTor (C := C) R n).obj G).obj F) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      (h.of_iso (((linearTorForgetIso (C := C) R n).app G).app F))
  exact (torExtDualityLinearEquiv R E n G F).subsingleton_congr.mp
    ⟨fun _ _ ↦ hT.eq_of_src _ _⟩

/-- For an injective cogenerator `E` of `R`-modules, `Tor_n(G, F)` vanishes exactly when
`Extⁿ(G, F^E)` does. -/
theorem isZero_tor_iff_subsingleton_ext_dual [Injective E] (hE : IsCoseparator E) (n : ℕ)
    (G : ModCat.{v} Cᵒᵖ) (F : ModCat.{v} C) :
    IsZero (((tor n).obj G).obj F) ↔ Subsingleton (Abelian.Ext G ((dual R E).obj (op F)) n) := by
  refine ⟨subsingleton_ext_dual_of_isZero_tor R E, fun h ↦ ?_⟩
  have := (torExtDualityLinearEquiv R E n G F).subsingleton_congr.mpr h
  -- A cogenerator admitting only the zero map out of `Tor_n(G, F)` forces it to vanish.
  have hT : IsZero (((linearTor (C := C) R n).obj G).obj F) := by
    rw [IsZero.iff_id_eq_zero]
    exact hE.def _ _ fun _ ↦ Subsingleton.elim _ _
  exact ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map_isZero hT).of_iso
    (((linearTorForgetIso (C := C) R n).app G).app F).symm

/-- If `F` has flat dimension `< n`, then its dual `F^E` into an injective `R`-module `E` has
injective dimension `< n`. -/
theorem HasFlatDimensionLT.hasInjectiveDimensionLT_dual [Injective E] {F : ModCat.{v} C} {n : ℕ}
    [F.HasFlatDimensionLT n] : HasInjectiveDimensionLT ((dual R E).obj (op F)) n :=
  (hasInjectiveDimensionLT_iff.{v} _ n).2 fun _ hi G _ ↦
    (subsingleton_ext_dual_of_isZero_tor R E (HasFlatDimensionLT.isZero_tor hi G)).elim _ _

/-- For an injective cogenerator `E` of `R`-modules, `F` has flat dimension `< n` exactly when
its dual `F^E` has injective dimension `< n`. -/
theorem hasFlatDimensionLT_iff_hasInjectiveDimensionLT_dual [Injective E] (hE : IsCoseparator E)
    (F : ModCat.{v} C) (n : ℕ) :
    F.HasFlatDimensionLT n ↔ HasInjectiveDimensionLT ((dual R E).obj (op F)) n := by
  rw [hasFlatDimensionLT_iff, hasInjectiveDimensionLT_iff.{v}]
  refine forall₂_congr fun i _ ↦ forall_congr' fun G ↦ ?_
  rw [isZero_tor_iff_subsingleton_ext_dual R E hE]
  exact subsingleton_iff_forall_eq 0

/-- The injective dimension of the dual `F^E` into an injective `R`-module `E` is at most the
flat dimension of `F`. -/
theorem injectiveDimension_dual_le_flatDimension [Injective E] (F : ModCat.{v} C) :
    injectiveDimension ((dual R E).obj (op F)) ≤ F.flatDimension := by
  refine le_of_forall_ge fun d hd ↦ ?_
  induction d with
  | bot =>
    rw [le_bot_iff, flatDimension_eq_bot_iff] at hd
    rw [le_bot_iff, injectiveDimension_eq_bot_iff]
    exact (dual R E).map_isZero hd.op
  | coe d =>
    induction d with
    | top => exact le_top
    | coe d =>
      rw [ENat.WithBot.coe_eq_natCast, flatDimension_le_iff] at hd
      rw [ENat.WithBot.coe_eq_natCast, injectiveDimension_le_iff]
      exact HasFlatDimensionLT.hasInjectiveDimensionLT_dual R E

/-- **Flat dimension through duals.** For an injective cogenerator `E` of `R`-modules, the flat
dimension of `F` equals the injective dimension of its dual `F^E`. -/
theorem flatDimension_eq_injectiveDimension_dual [Injective E] (hE : IsCoseparator E)
    (F : ModCat.{v} C) : F.flatDimension = injectiveDimension ((dual R E).obj (op F)) := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d with
  | bot =>
    simp only [le_bot_iff, flatDimension_eq_bot_iff, injectiveDimension_eq_bot_iff,
      isZero_dual_obj_iff R E hE]
  | coe d =>
    induction d with
    | top => simp
    | coe d =>
      rw [ENat.WithBot.coe_eq_natCast, flatDimension_le_iff, injectiveDimension_le_iff]
      exact hasFlatDimensionLT_iff_hasInjectiveDimensionLT_dual R E hE F (d + 1)

end TauCeti.ModCat
