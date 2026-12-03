/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Abelian.Projective.Dimension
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

The weak global dimension is bounded by the global dimensions of `Mod C` and of `Mod Cᵒᵖ`
(`TauCeti.ModCat.weakGlobalDimension_le_globalDimension`,
`TauCeti.ModCat.weakGlobalDimension_le_globalDimension_op`) and by any uniform bound on the
projective dimensions of finitely presented right modules
(`TauCeti.ModCat.weakGlobalDimension_le_of_forall_hasProjectiveDimensionLE`). It vanishes
exactly on von Neumann regular categories (`TauCeti.isVonNeumannRegularCategory_tfae`), and it is
at most `2` exactly when flat modules are closed under kernels
(`TauCeti.ModCat.forall_flat_kernel_iff`), by dimension shifting along
`0 → ker f → F → im f → 0` and `0 → im f → F' → coker f → 0`.

## References

* M. Auslander, *On the dimension of modules and algebras (III)*, Nagoya Math. J. 9 (1955),
  67–77, §2, p. 70, for the weak global dimension of a ring and its left-right symmetry.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105, §4,
  p. 103, for the weak global dimension of a small preadditive category through `Tor` and its
  invariance under passing to the opposite category.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, Theorem (5.63), p. 185, and Theorem (5.69), p. 187, for the symmetry and the cyclic test.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §2.3, Theorem, (2) ⇔ (3), p. 1651, for closure of flat modules under kernels.
* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, §5, Theorem 4,
  p. 359, for von Neumann regular functor categories.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- A right module `G` has flat dimension `< n` exactly when `Tor_i(G, F)` vanishes for every
left module `F` and every `i ≥ n`. -/
theorem hasFlatDimensionLT_iff_forall_isZero_tor_obj (G : ModCat.{v} Cᵒᵖ) (n : ℕ) :
    G.HasFlatDimensionLT n ↔
      ∀ i, n ≤ i → ∀ F : ModCat.{v} C, IsZero (((tor i).obj G).obj F) :=
  (hasFlatDimensionLT_iff G n).trans <| forall₂_congr fun i _ ↦ forall_isZero_tor_op_iff i G

/-- A right module `G` has flat dimension `≤ n` exactly when `Tor_{n+1}(G, F)` vanishes for every
left module `F`. -/
theorem hasFlatDimensionLE_iff_forall_isZero_tor_obj (G : ModCat.{v} Cᵒᵖ) (n : ℕ) :
    G.HasFlatDimensionLE n ↔ ∀ F : ModCat.{v} C, IsZero (((tor (n + 1)).obj G).obj F) :=
  (hasFlatDimensionLE_iff_forall_isZero_tor G n).trans (forall_isZero_tor_op_iff _ G)

omit [EssentiallySmall.{v} C] in
/-- A cyclic right module `Hom(X, -) ⧸ I`, with `I` a finitely generated right ideal, is finitely
presented. -/
theorem isFinitelyPresentedFunctor_cokernel_coyonedaSpan_arrow {X : C} {m : ℕ} {Y : Fin m → C}
    (β : ∀ j, X ⟶ Y j) : IsFinitelyPresentedFunctor (cokernel (coyonedaSpan β).arrow).obj := by
  let b := biproduct.desc fun j ↦ (yoneda Cᵒᵖ).map (β j).op
  rw [show coyonedaSpan β = imageSubobject b by rw [coyonedaSpan_eq, yonedaSpan_eq]]
  -- The cyclic module is the cokernel of `b`, a map between finite free right modules.
  let e : cokernel (imageSubobject b).arrow ≅ cokernel b :=
    cokernelIsoOfEq (imageSubobject_arrow b).symm ≪≫
      cokernelEpiComp (image.ι b) (imageSubobjectIso b).hom ≪≫ cokernelImageι b
  have hfp : IsFinitelyPresentedFunctor (cokernel b).obj :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mpr
      ⟨_, _, isFiniteFree_biproduct_yoneda _, isFiniteFree_yoneda_obj (op X), b,
        cokernel.π b, cokernel.condition b, ⟨cokernelIsCokernel b⟩⟩
  exact hfp.of_iso ((ObjectProperty.ι _).mapIso e).symm

variable (C) in
/-- The weak global dimension of an essentially small preadditive category `C`: the supremum of
the flat dimensions of the left `C`-modules. -/
def weakGlobalDimension : WithBot ℕ∞ :=
  ⨆ F : ModCat.{v} C, F.flatDimension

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
  by_contra hF
  obtain ⟨X, x, hx⟩ := exists_ne_zero_of_not_isZero F hF
  have : IsZero (F.obj.obj X) :=
    have := (additiveFunctor_iff F.obj).1 F.property
    F.obj.map_isZero (h X.unop).op
  exact hx ((AddCommGrpCat.subsingleton_of_isZero this).elim x 0)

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

/-- The weak global dimension is at most `n` iff every right module has flat dimension `≤ n`. -/
theorem weakGlobalDimension_le_iff_hasFlatDimensionLE_op (n : ℕ) :
    weakGlobalDimension C ≤ n ↔ ∀ G : ModCat.{v} Cᵒᵖ, G.HasFlatDimensionLE n := by
  rw [← weakGlobalDimension_op, weakGlobalDimension_le_iff_hasFlatDimensionLE]

/-- The weak global dimension is bounded by the global dimension of the category of left
modules. -/
theorem weakGlobalDimension_le_globalDimension :
    weakGlobalDimension C ≤ Abelian.globalDimension (ModCat.{v} C) :=
  (weakGlobalDimension_le_iff C _).2 fun F ↦
    F.flatDimension_le_projectiveDimension.trans (Abelian.projectiveDimension_le_globalDimension F)

/-- The weak global dimension is bounded by the global dimension of the category of right
modules. -/
theorem weakGlobalDimension_le_globalDimension_op :
    weakGlobalDimension C ≤ Abelian.globalDimension (ModCat.{v} Cᵒᵖ) :=
  weakGlobalDimension_op C ▸ weakGlobalDimension_le_globalDimension Cᵒᵖ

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
  tfae_have 1 → 3 := fun h G _ ↦ (weakGlobalDimension_le_iff_hasFlatDimensionLE_op C n).1 h G
  tfae_have 3 → 2 := fun h _ _ _ β ↦ h _ (isFinitelyPresentedFunctor_cokernel_coyonedaSpan_arrow β)
  tfae_have 2 → 1 := fun h ↦ (weakGlobalDimension_le_iff_hasFlatDimensionLE C n).2 fun F ↦
    ⟨fun i hi _ _ _ β ↦
      (hasFlatDimensionLT_iff_forall_isZero_tor_obj _ (n + 1)).1 (h β) i hi F⟩
  tfae_finish

/-- If every finitely presented right module has projective dimension `≤ n`, then the weak
global dimension is at most `n`. -/
theorem weakGlobalDimension_le_of_forall_hasProjectiveDimensionLE (n : ℕ)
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
    fun h F F' f _ _ ↦ ?_⟩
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
    let S₂ := ShortComplex.mk (image.ι f) (cokernel.π f)
      (image_ι_comp_eq_zero (cokernel.condition f))
    have hS₂ : S₂.ShortExact := ShortComplex.ShortExact.mk'
      (S₂.exact_of_f_is_kernel (ShortComplex.exact_cokernel f).isLimitImage')
      inferInstance inferInstance
    have : (cokernel f).HasFlatDimensionLT 3 :=
      (weakGlobalDimension_le_iff_hasFlatDimensionLE C 2).1 h _
    have hI : (image f).HasFlatDimensionLT 2 := (hS₂.hasFlatDimensionLT_X₃_iff 1).1 this
    let S₁ := ShortComplex.mk (kernel.ι f) (factorThruImage f)
      (by rw [← cancel_mono (image.ι f)]; simp)
    have hS₁ : S₁.ShortExact := ShortComplex.ShortExact.mk'
      (S₁.exact_of_f_is_kernel (isKernelOfComp (image.ι f) f (kernelIsKernel f) _ (image.fac f)))
      inferInstance inferInstance
    exact (flat_iff_hasFlatDimensionLE_zero _).2 ((hS₁.hasFlatDimensionLT_X₃_iff 0).1 hI)

end TauCeti.ModCat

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

end TauCeti
