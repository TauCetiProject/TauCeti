/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Weak

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.CountablyPresented
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cyclic
import TauCeti.CategoryTheory.Subobject.IndependentCoproduct
import TauCeti.Order.ModularLattice.CountablyGenerated

/-!
# Jensen's theorem: global dimension when ideals are countably generated

Let `C` be an essentially small preadditive category in which every submodule of every
representable module `Hom(-, X)` is countably generated; for the one-object category of the
opposite of a ring `A`, this says that every left ideal of `A` is countably generated, which holds
for instance when `A` is countable. Then the global dimension of `ModCat C` exceeds the weak global
dimension of `C` by at most one
(`TauCeti.ModCat.globalDimension_le_weakGlobalDimension_add_one`). Since the weak global dimension
does not distinguish `C` from `Cᵒᵖ`, the global dimension of left modules is then at most one more
than that of right modules (`TauCeti.ModCat.globalDimension_le_globalDimension_op_add_one`).

## Main results

* `TauCeti.ModCat.isCountablyGeneratedElement_subobject_sigma_yoneda`: under this hypothesis,
  every submodule of a countable coproduct of representable modules is countably generated.
* `TauCeti.ModCat.hasProjectiveDimensionLE_succ_of_hasFlatDimensionLE`: a countably generated
  module of flat dimension at most `n` has projective dimension at most `n + 1`; for `n = 0`, a
  countably generated flat module has projective dimension at most `1`.
* `TauCeti.ModCat.projectiveDimension_le_flatDimension_add_one`: the same, as an inequality of
  dimensions.
* `TauCeti.ModCat.globalDimension_le_weakGlobalDimension_add_one`: **Jensen's theorem**.
* `TauCeti.ModCat.globalDimension_le_globalDimension_op_add_one`: its left-right consequence.

## Proof

Countable generation is closed under extensions in the modular, compactly generated lattice of
submodules, so a submodule of a countable coproduct `∐ₖ Hom(-, Yₖ)` is countably generated, by
induction along its finite partial coproducts. Hence a countably generated module `M` has a
resolution `⋯ → P₁ → P₀ → M → 0` by countable coproducts of representables. If `M` has flat
dimension at most `n`, its `n`-th syzygy is flat and countably presented, so it has projective
dimension at most `1` (`TauCeti.ModCat.Flat.hasProjectiveDimensionLE_one_of_cokernel`), and `M`
has projective dimension at most `n + 1`. The global dimension is the supremum of the projective
dimensions of cyclic modules `Hom(-, X) ⧸ I` (`TauCeti.ModCat.globalDimension_eq_iSup_cyclic`),
which are countably generated.

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, §2: Lemma 1, Lemma 2, Theorem 1 and Corollary 1, pp. 98–101.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- **Jensen's lemma.** If every submodule of every representable module is countably generated,
then so is every submodule of a countable coproduct of representable modules. -/
theorem isCountablyGeneratedElement_subobject_sigma_yoneda
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S)
    {κ : Type*} [Countable κ] (Y : κ → C)
    [HasCoproduct fun k ↦ (yoneda C).obj (Y k)]
    (S : Subobject (∐ fun k ↦ (yoneda C).obj (Y k))) :
    IsCountablyGeneratedElement S := by
  let B := fun k ↦ (yoneda C).obj (Y k)
  have htop : ⨆ k, Subobject.mk (Sigma.ι B k) = ⊤ := by
    have h := congrArg (Submodule.orderIsoSubobject (∐ B)) (Submodule.iSup_range_sigma_ι_eq_top B)
    simp only [OrderIso.map_iSup, Submodule.orderIsoSubobject_range, OrderIso.map_top] at h
    exact (iSup_congr fun k ↦ (imageSubobject_mono (Sigma.ι B k)).symm).trans h
  refine isCountablyGeneratedElement_of_le_iSup (fun k x hx ↦ ?_) (htop ▸ le_top)
  -- The submodules below the `k`-th summand are the submodules of `Hom(-, Yₖ)`.
  let e : Subobject (B k) ≃o Set.Iic (Subobject.mk (Sigma.ι B k)) :=
    (Subobject.mapIsoToOrderIso (Subobject.underlyingIso (Sigma.ι B k)).symm).trans
      (Subobject.subobjectOrderIso _)
  have h := e.isCountablyGeneratedElement (hC (Y k) (e.symm ⟨x, hx⟩))
  rw [e.apply_symm_apply] at h
  exact Set.Iic.isCountablyGeneratedElement_iff.1 h

/-- The submodule `ker p` is a kernel of `p`. -/
private def isLimitKernelForkKer {M N : ModCat.{v} C} (p : M ⟶ N) :
    IsLimit (KernelFork.ofι (Submodule.ker p).ι (Submodule.ker_ι_comp p)) :=
  KernelFork.IsLimit.ofι _ _
    (fun φ hφ ↦ (Submodule.ker p).lift φ ((Submodule.range_le_ker_iff φ p).2 hφ))
    (fun φ hφ ↦ Submodule.lift_ι _ φ _)
    (fun φ hφ m hm ↦ by rw [← cancel_mono (Submodule.ker p).ι, hm, Submodule.lift_ι])

/-- A quotient `p` of a countable coproduct of representables has a kernel that is a quotient of
another countable coproduct of representables, and `0 ⟶ ker p ⟶ Q ⟶ M ⟶ 0` is short exact. -/
private theorem exists_epi_ker
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S)
    {M : ModCat.{v} C} {κ : Type} [Countable κ] {Y : κ → C}
    (p : (∐ fun k ↦ (yoneda C).obj (Y k)) ⟶ M) [Epi p] :
    ∃ (ι : Type) (_ : Countable ι) (Z : ι → C)
      (g : (∐ fun j ↦ (yoneda C).obj (Z j)) ⟶ (Submodule.ker p).toModCat), Epi g ∧
      (ShortComplex.mk (Submodule.ker p).ι p (Submodule.ker_ι_comp p)).ShortExact := by
  have hK : IsCountablyGeneratedElement (Submodule.ker p) := by
    rw [← (Submodule.orderIsoSubobject _).isCountablyGeneratedElement_iff]
    exact isCountablyGeneratedElement_subobject_sigma_yoneda hC Y _
  obtain ⟨ι, hι, Z, f, hf⟩ := (Submodule.isCountablyGeneratedElement_iff_exists_range_eq _).1 hK
  refine ⟨ι, hι, Z, (Submodule.ker p).lift f hf.le,
    ((Submodule.ker p).range_comp_ι_eq_iff _).1 (by rw [Submodule.lift_ι, hf]), ?_⟩
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (isLimitKernelForkKer p) }

/-- The induction behind `hasProjectiveDimensionLE_succ_of_hasFlatDimensionLE`, for a module
given as a quotient of a countable coproduct of representables. -/
private theorem hasProjectiveDimensionLE_succ_of_epi
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S) (n : ℕ) :
    ∀ (M : ModCat.{v} C) {κ : Type} [Countable κ] (Y : κ → C)
      (p : (∐ fun k ↦ (yoneda C).obj (Y k)) ⟶ M) [Epi p],
      HasFlatDimensionLE M n → HasProjectiveDimensionLE M (n + 1) := by
  induction n with
  | zero =>
    -- A countably presented flat module has projective dimension at most `1`.
    intro M κ _ Y p _ hM
    obtain ⟨ι, _, Z, g, _, hS⟩ := exists_epi_ker hC p
    have : M.Flat := (flat_iff_hasFlatDimensionLE_zero M).2 hM
    exact Flat.hasProjectiveDimensionLE_one_of_cokernel (cokernelEpiComp (Submodule.ker p).ι g ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso hS.exact.gIsCokernel)
  | succ n ih =>
    -- Dimension shifting along `0 ⟶ ker p ⟶ ∐ₖ Hom(-, Yₖ) ⟶ M ⟶ 0`.
    intro M κ _ Y p _ hM
    obtain ⟨ι, _, Z, g, _, hS⟩ := exists_epi_ker hC p
    have : Projective (∐ fun k ↦ (yoneda C).obj (Y k)) :=
      Projective.of_isColimit_cofan (coproductIsCoproduct _)
    have : (∐ fun k ↦ (yoneda C).obj (Y k)).Flat := flat_of_projective _
    have hK := ih _ Z g ((hS.hasFlatDimensionLT_X₃_iff n).1 hM)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 2) hK (hasProjectiveDimensionLT_of_ge _ 1 _ (by lia))

/-- **Jensen's theorem for modules.** If every submodule of every representable module is
countably generated, then a countably generated module of flat dimension at most `n` has
projective dimension at most `n + 1`. In particular (`n = 0`), a countably generated flat module
has projective dimension at most `1`. -/
theorem hasProjectiveDimensionLE_succ_of_hasFlatDimensionLE
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S)
    {M : ModCat.{v} C} (hM : IsCountablyGeneratedElement (⊤ : Subobject M)) (n : ℕ)
    [HasFlatDimensionLE M n] : HasProjectiveDimensionLE M (n + 1) := by
  have hM' : IsCountablyGeneratedElement (⊤ : Submodule M) := by
    rwa [← (Submodule.orderIsoSubobject M).isCountablyGeneratedElement_iff, OrderIso.map_top]
  obtain ⟨κ, _, Y, f, hf⟩ := (Submodule.isCountablyGeneratedElement_iff_exists_range_eq _).1 hM'
  have : Epi f := (Submodule.range_eq_top_iff f).1 hf
  exact hasProjectiveDimensionLE_succ_of_epi hC n M Y f inferInstance

/-- If every submodule of every representable module is countably generated, then the projective
dimension of a countably generated module exceeds its flat dimension by at most one. -/
theorem projectiveDimension_le_flatDimension_add_one
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S)
    {M : ModCat.{v} C} (hM : IsCountablyGeneratedElement (⊤ : Subobject M)) :
    projectiveDimension M ≤ flatDimension M + 1 := by
  induction h : flatDimension M using WithBot.recBotCoe with
  | bot =>
    rw [(projectiveDimension_eq_bot_iff M).2 ((flatDimension_eq_bot_iff M).1 h)]
    exact bot_le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => simp
    | coe n =>
      have : HasFlatDimensionLE M n := (flatDimension_le_iff M n).1 h.le
      exact ((projectiveDimension_le_iff M (n + 1)).2
        (hasProjectiveDimensionLE_succ_of_hasFlatDimensionLE hC hM n)).trans_eq (by norm_cast)

/-- **Jensen's theorem.** If every submodule of every representable module `Hom(-, X)` is
countably generated, then the global dimension of the category of left modules is at most one
more than the weak global dimension. -/
theorem globalDimension_le_weakGlobalDimension_add_one
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S) :
    Abelian.globalDimension (ModCat.{v} C) ≤ weakGlobalDimension C + 1 := by
  rw [globalDimension_eq_iSup_cyclic]
  refine iSup₂_le fun X I ↦ (projectiveDimension_le_flatDimension_add_one hC ?_).trans
    (add_le_add_left (flatDimension_le_weakGlobalDimension _) 1)
  -- The cyclic module `Hom(-, X) ⧸ I` is generated by one point.
  have h : IsCompactElement (⊤ : Submodule (cokernel I.arrow)) := by
    rw [← (Submodule.range_eq_top_iff _).2 (inferInstance : Epi (cokernel.π I.arrow)),
      Submodule.range_yoneda]
    exact Submodule.isCompactElement_spanSingleton _
  simpa using ((Submodule.orderIsoSubobject _).isCompactElement h).isCountablyGeneratedElement

/-- If every submodule of every representable module `Hom(-, X)` is countably generated, then the
global dimension of the category of left modules is at most one more than that of right modules.
-/
theorem globalDimension_le_globalDimension_op_add_one
    (hC : ∀ (X : C) (S : Subobject ((yoneda C).obj X)), IsCountablyGeneratedElement S) :
    Abelian.globalDimension (ModCat.{v} C) ≤ Abelian.globalDimension (ModCat.{v} Cᵒᵖ) + 1 :=
  (globalDimension_le_weakGlobalDimension_add_one hC).trans <| add_le_add_left
    ((weakGlobalDimension_op C).symm.trans_le (weakGlobalDimension_le_globalDimension Cᵒᵖ)) 1

end TauCeti.ModCat
