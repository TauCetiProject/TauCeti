/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular

import Mathlib.Algebra.Order.SuccPred.WithBot
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Swap

/-!
# Weak global dimension of a preadditive category

For an essentially small preadditive category `C`, the weak global dimension
`TauCeti.ModCat.weakGlobalDimension C : WithBot ℕ∞` is the supremum of the flat dimensions of
the left `C`-modules. It is at most `n` exactly when `Tor_{n+1}(G, F)` vanishes for every right
module `G` and every left module `F`
(`TauCeti.ModCat.weakGlobalDimension_le_iff_forall_isZero_tor`), and it is `⊥` exactly when
every object of `C` is zero (`TauCeti.ModCat.weakGlobalDimension_eq_bot_iff`).

Since `Tor⁽ᶜ⁾ₙ(G, F) ≅ Tor⁽ᶜᵒᵖ⁾ₙ(F, G)` (`TauCeti.ModCat.torSwapIso`), the weak global
dimension makes no distinction between left and right modules:

* a right module `G` has flat dimension `≤ n` exactly when `Tor_{n+1}(G, -)` vanishes
  (`TauCeti.ModCat.hasFlatDimensionLE_iff_forall_isZero_tor_obj`);
* `C` and `Cᵒᵖ` have the same weak global dimension
  (`TauCeti.ModCat.weakGlobalDimension_op`);
* the weak global dimension is at most `n` iff every cyclic right module `Hom(X, -) ⧸ I`, with
  `I` finitely generated, has flat dimension `≤ n`, iff every finitely presented right module
  has flat dimension `≤ n` (`TauCeti.ModCat.weakGlobalDimension_le_tfae`).

The weak global dimension is bounded by the global dimension of `Mod C`
(`TauCeti.ModCat.weakGlobalDimension_le_globalDimension`), hence, by the symmetry, also by that of
`Mod Cᵒᵖ`, and by any uniform bound on the projective dimensions of finitely presented right
modules (`TauCeti.ModCat.weakGlobalDimension_le_of_finitelyPresented_hasProjectiveDimensionLE`).
The weak global dimension is a Morita invariant: essentially small preadditive categories with
equivalent module categories have the same weak global dimension
(`TauCeti.ModCat.weakGlobalDimension_eq_of_equivalence`), since such an equivalence preserves flat
dimension (`CategoryTheory.Equivalence.flatDimension_functor_obj`). In particular an additive
equivalence of essentially small preadditive categories preserves the weak global dimension
(`CategoryTheory.Equivalence.weakGlobalDimension_eq`). It is at most `0` exactly when
`C` is von Neumann regular
(`TauCeti.isVonNeumannRegularCategory_tfae`); hence when `Mod C` has global dimension at most `1`,
the weak global dimension is `1` exactly when `C` is not von Neumann regular, and then the global
dimension is `1` too
(`TauCeti.ModCat.weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularCategory`,
`TauCeti.ModCat.globalDimension_eq_one_of_not_isVonNeumannRegularCategory`). It is at most `2`
exactly when flat modules are closed under kernels (`TauCeti.ModCat.forall_flat_kernel_iff`), by
dimension shifting along `0 → ker f → F → im f → 0` and `0 → im f → F' → coker f → 0`.

The definition and its bound lemmas follow the global dimension
`CategoryTheory.Abelian.globalDimension` of an abelian category, and the proof of
`weakGlobalDimension_op`, which compares the bounds of both sides through the `Tor` criterion,
follows that of `CategoryTheory.Abelian.globalDimension_eq_iSup_injectiveDimension`.

## References

* M. Auslander, *On the dimension of modules and algebras (III)*, Nagoya Math. J. 9 (1955),
  67–77, §2, p. 70, for the weak global dimension of a ring and its left-right symmetry.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105, §4,
  p. 103, for the weak global dimension of a small preadditive category through `Tor` and its
  invariance under passing to the opposite category.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, Theorem (5.63), p. 185, and Theorem (5.69), p. 187, for the symmetry and the cyclic test,
  and §18A, pp. 481–482, for the Morita invariance of flat dimension and of the weak global
  dimension.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §2.3, Theorem, (2) ⇔ (3), p. 1651, for closure of flat modules under kernels.
* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, §5, Theorem 4,
  p. 359, for von Neumann regular functor categories.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u u'

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

variable (C) in
/-- The weak global dimension of an essentially small preadditive category `C`: the supremum of
the flat dimensions of the left `C`-modules. -/
def weakGlobalDimension : WithBot ℕ∞ :=
  ⨆ F : ModCat.{v} C, F.flatDimension

variable (C) in
/-- The weak global dimension is the supremum of the flat dimensions of the left modules. -/
theorem weakGlobalDimension_def :
    weakGlobalDimension C = ⨆ F : ModCat.{v} C, F.flatDimension :=
  (rfl)

/-- The flat dimension of each left module is bounded by the weak global dimension. -/
theorem flatDimension_le_weakGlobalDimension (F : ModCat.{v} C) :
    F.flatDimension ≤ weakGlobalDimension C :=
  le_iSup (fun F : ModCat.{v} C ↦ F.flatDimension) F

variable (C)

/-- The weak global dimension is at most `d` iff every left module has flat dimension at
most `d`. -/
theorem weakGlobalDimension_le_iff (d : WithBot ℕ∞) :
    weakGlobalDimension C ≤ d ↔ ∀ F : ModCat.{v} C, F.flatDimension ≤ d :=
  iSup_le_iff

/-- The weak global dimension is at most `n` iff every left module has flat dimension `≤ n`. -/
theorem weakGlobalDimension_le_iff_hasFlatDimensionLE (n : ℕ) :
    weakGlobalDimension C ≤ n ↔ ∀ F : ModCat.{v} C, F.HasFlatDimensionLE n := by
  simp only [weakGlobalDimension_le_iff, flatDimension_le_iff]

/-- The weak global dimension is at most `n` iff `Tor_{n+1}(G, F)` vanishes for every right
module `G` and every left module `F`. -/
theorem weakGlobalDimension_le_iff_forall_isZero_tor (n : ℕ) :
    weakGlobalDimension C ≤ n ↔
      ∀ (G : ModCat.{v} Cᵒᵖ) (F : ModCat.{v} C), IsZero (((tor (n + 1)).obj G).obj F) := by
  simp only [weakGlobalDimension_le_iff_hasFlatDimensionLE,
    hasFlatDimensionLE_iff_forall_isZero_tor]
  exact forall_comm

/-- The weak global dimension is at most `0` iff every left module is flat. -/
theorem weakGlobalDimension_le_zero_iff :
    weakGlobalDimension C ≤ 0 ↔ ∀ F : ModCat.{v} C, F.Flat := by
  rw [← (Nat.cast_zero (R := WithBot ℕ∞)), weakGlobalDimension_le_iff_hasFlatDimensionLE]
  exact forall_congr' fun F ↦ (flat_iff_hasFlatDimensionLE_zero F).symm

/-- The weak global dimension is `⊥` exactly when every object of `C` is zero. -/
theorem weakGlobalDimension_eq_bot_iff :
    weakGlobalDimension C = ⊥ ↔ ∀ X : C, IsZero X := by
  simp only [weakGlobalDimension, iSup_eq_bot, flatDimension_eq_bot_iff]
  refine ⟨fun h X ↦ IsZero.of_full_of_faithful_of_isZero (yoneda C) X (h _), fun h F ↦ ?_⟩
  have := (additiveFunctor_iff F.obj).1 F.property
  exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) F
    (Functor.isZero F.obj fun X ↦ F.obj.map_isZero (h X.unop).op)

/-- A preadditive category and its opposite have the same weak global dimension. -/
@[simp]
theorem weakGlobalDimension_op : weakGlobalDimension Cᵒᵖ = weakGlobalDimension C := by
  suffices h : ∀ d : WithBot ℕ∞, weakGlobalDimension Cᵒᵖ ≤ d ↔ weakGlobalDimension C ≤ d from
    ((h _).2 le_rfl).antisymm ((h _).1 le_rfl)
  intro d
  induction d using WithBot.recBotCoe with
  | bot =>
    simp only [le_bot_iff, weakGlobalDimension_eq_bot_iff]
    exact ⟨fun h X ↦ (h (op X)).unop, fun h X ↦ (h X.unop).op⟩
  | coe d =>
    induction d with
    | top => simp
    | coe n =>
      simp only [ENat.WithBot.coe_eq_natCast, weakGlobalDimension_le_iff_forall_isZero_tor]
      rw [forall_comm]
      exact forall_congr' fun G ↦ forall_isZero_tor_op_iff (n + 1) G

/-- The weak global dimension is bounded by the global dimension of the category of left
modules. -/
theorem weakGlobalDimension_le_globalDimension :
    weakGlobalDimension C ≤ Abelian.globalDimension (ModCat.{v} C) :=
  (weakGlobalDimension_le_iff C _).2 fun F ↦
    F.flatDimension_le_projectiveDimension.trans (Abelian.projectiveDimension_le_globalDimension F)

/-- Tests for the weak global dimension on right modules:
1. the weak global dimension of `C` is at most `n`;
2. every cyclic right module `Hom(X, -) ⧸ I`, with `I` finitely generated, has flat
   dimension `≤ n`;
3. every finitely presented right module has flat dimension `≤ n`. -/
theorem weakGlobalDimension_le_tfae (n : ℕ) :
    List.TFAE
      [weakGlobalDimension C ≤ n,
        ∀ ⦃X : C⦄ ⦃m : ℕ⦄ ⦃Y : Fin m → C⦄ (β : ∀ j, X ⟶ Y j),
          HasFlatDimensionLE (cokernel (coyonedaSpan β).arrow) n,
        ∀ G : ModCat.{v} Cᵒᵖ, IsFinitelyPresentedFunctor G.obj → HasFlatDimensionLE G n] := by
  tfae_have 1 → 3 := fun h G _ ↦ by
    rw [← weakGlobalDimension_op, weakGlobalDimension_le_iff_hasFlatDimensionLE] at h
    exact h G
  tfae_have 3 → 2 := fun h _ _ _ β ↦ h _ (isFinitelyPresentedFunctor_cokernel_coyonedaSpan_arrow β)
  tfae_have 2 → 1 := fun h ↦ (weakGlobalDimension_le_iff_hasFlatDimensionLE C n).2 fun F ↦
    ⟨fun i hi _ _ _ β ↦
      (hasFlatDimensionLT_iff_forall_isZero_tor_obj _ (n + 1)).1 (h β) i hi F⟩
  tfae_finish

/-- If every finitely presented right module has projective dimension `≤ n`, then the weak
global dimension is at most `n`. -/
theorem weakGlobalDimension_le_of_finitelyPresented_hasProjectiveDimensionLE (n : ℕ)
    (h : ∀ G : ModCat.{v} Cᵒᵖ, IsFinitelyPresentedFunctor G.obj → HasProjectiveDimensionLE G n) :
    weakGlobalDimension C ≤ n :=
  ((weakGlobalDimension_le_tfae C n).out 1 3).2 fun G hG ↦
    have := h G hG
    G.hasFlatDimensionLT_of_hasProjectiveDimensionLT (n + 1)

/-- Flat modules are closed under kernels exactly when the weak global dimension is at most `2`.
-/
theorem forall_flat_kernel_iff :
    (∀ ⦃F F' : ModCat.{v} C⦄ (f : F ⟶ F'), F.Flat → F'.Flat → (kernel f).Flat) ↔
      weakGlobalDimension C ≤ 2 := by
  refine ⟨fun h ↦ (weakGlobalDimension_le_iff_hasFlatDimensionLE C 2).2 fun M ↦ ?_,
    fun h F F' f hF _ ↦ ?_⟩
  · -- Resolve twice: `0 → K → P → M → 0` and `0 → K' → P' → K → 0`.
    let S := Projective.kernelShortComplex M
    let S' := Projective.kernelShortComplex S.X₁
    -- `K'` is also the kernel of the composite `P' → P` of projective modules.
    have : (kernel (S'.g ≫ S.f)).Flat := h _ inferInstance inferInstance
    have : S'.X₁.Flat := Flat.of_iso (kernelCompMono S'.g S.f)
    have : S.X₁.HasFlatDimensionLT 2 :=
      ((Projective.kernelShortComplex_shortExact S.X₁).hasFlatDimensionLT_X₃_iff 0).2
        inferInstance
    exact ((Projective.kernelShortComplex_shortExact M).hasFlatDimensionLT_X₃_iff 1).2 this
  · -- Split `f` into `0 → ker f → F → im f → 0` and `0 → im f → F' → coker f → 0`.
    have : (cokernel f).HasFlatDimensionLT 3 :=
      (weakGlobalDimension_le_iff_hasFlatDimensionLE C 2).1 h _
    have hI : (image f).HasFlatDimensionLT 2 :=
      ((ShortComplex.shortExact_image_ι_cokernel_π f).hasFlatDimensionLT_X₃_iff 1).1 this
    -- Instance search does not unfold the middle term of `kernelSequence f` to `F`.
    have : (ShortComplex.kernelSequence f).X₂.Flat := hF
    exact (flat_iff_hasFlatDimensionLE_zero _).2
      (((ShortComplex.kernelSequence_exact f).shortExact_factorThruImage.hasFlatDimensionLT_X₃_iff
        0).1 hI)

variable {C} in
/-- **The weak global dimension is a Morita invariant.** Essentially small preadditive categories
with equivalent module categories have the same weak global dimension. -/
theorem weakGlobalDimension_eq_of_equivalence {S : Type u'} [Category.{v} S] [Preadditive S]
    [EssentiallySmall.{v} S] (E : ModCat.{v} C ≌ ModCat.{v} S) :
    weakGlobalDimension C = weakGlobalDimension S := by
  refine le_antisymm ((weakGlobalDimension_le_iff C _).2 fun F ↦ ?_)
    ((weakGlobalDimension_le_iff S _).2 fun G ↦ ?_)
  · rw [← E.flatDimension_functor_obj]
    exact flatDimension_le_weakGlobalDimension _
  · rw [← E.symm.flatDimension_functor_obj]
    exact flatDimension_le_weakGlobalDimension _

end TauCeti.ModCat

namespace CategoryTheory.Equivalence

open TauCeti.ModCat

variable {S : Type u'} [Category.{v} S] [Preadditive S] [EssentiallySmall.{v} S]
  {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- An additive equivalence of essentially small preadditive categories preserves the weak global
dimension. -/
theorem weakGlobalDimension_eq (e : S ≌ C) [e.functor.Additive] :
    weakGlobalDimension S = weakGlobalDimension C :=
  (weakGlobalDimension_eq_of_equivalence e.restrictModCat).symm

end CategoryTheory.Equivalence

namespace TauCeti

open ModCat

/-- Characterizations of von Neumann regular categories:
1. `C` is von Neumann regular;
2. the weak global dimension of `C` is at most `0`;
3. every left module is flat;
4. every finitely presented left module is projective;
5. every principal submodule of a representable `Hom(-, Y)` is a direct summand. -/
theorem isVonNeumannRegularCategory_tfae (C : Type u) [Category.{v} C] [Preadditive C]
    [EssentiallySmall.{v} C] :
    List.TFAE
      [IsVonNeumannRegularCategory C,
        ModCat.weakGlobalDimension C ≤ 0,
        ∀ F : ModCat.{v} C, F.Flat,
        ∀ F : ModCat.{v} C, IsFinitelyPresentedFunctor F.obj → Projective F,
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsSplitMono (image.ι ((ModCat.yoneda C).map f))] := by
  tfae_have 1 ↔ 3 := isVonNeumannRegularCategory_iff_forall_flat
  tfae_have 2 ↔ 3 := weakGlobalDimension_le_zero_iff C
  tfae_have 1 ↔ 4 := isVonNeumannRegularCategory_iff_finitelyPresented_projective
  tfae_have 1 ↔ 5 := isVonNeumannRegularCategory_iff_isSplitMono_image_ι_yoneda_map
  tfae_finish

namespace ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- **The weak global dimension of a hereditary category.** If the modules over an essentially
small preadditive category `C` have global dimension at most `1`, the weak global dimension of `C`
is `1` exactly when `C` is not von Neumann regular: it is bounded by the global dimension, and it
is at most `0` exactly for von Neumann regular categories. -/
theorem weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularCategory
    (h : Abelian.globalDimension (ModCat.{v} C) ≤ 1) :
    weakGlobalDimension C = 1 ↔ ¬ IsVonNeumannRegularCategory C := by
  have hC := (isVonNeumannRegularCategory_tfae C).out 1 2
  exact ⟨fun h₁ hr ↦ zero_lt_one.not_ge (h₁ ▸ hC.1 hr), fun hr ↦
    ((weakGlobalDimension_le_globalDimension C).trans h).antisymm
      ((WithBot.one_le_iff_pos _).2 (not_le.1 (hr ∘ hC.2)))⟩

/-- **A hereditary category that is not von Neumann regular has global dimension `1`.** If the
modules over an essentially small preadditive category `C` have global dimension at most `1` and
`C` is not von Neumann regular, then they have global dimension exactly `1`. -/
theorem globalDimension_eq_one_of_not_isVonNeumannRegularCategory
    (h : Abelian.globalDimension (ModCat.{v} C) ≤ 1) (hC : ¬ IsVonNeumannRegularCategory C) :
    Abelian.globalDimension (ModCat.{v} C) = 1 :=
  h.antisymm <| (weakGlobalDimension_eq_one_iff_not_isVonNeumannRegularCategory h).2 hC ▸
    weakGlobalDimension_le_globalDimension C

end ModCat

end TauCeti
