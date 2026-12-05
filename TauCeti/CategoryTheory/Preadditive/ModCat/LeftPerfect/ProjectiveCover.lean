/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover
public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.CategoryTheory.Preadditive.ModCat.Semiperfect

import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Coproduct
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TNilpotent
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective covers over left perfect categories

Over an essentially small left perfect preadditive category `C`, every module `M : ModCat C` has a
projective cover. Write `J(C)` for the radical of `C`. Since `J(C)` is T-nilpotent, Nakayama's
lemma for all modules makes `J(C) · M` superfluous in `M`, so the projection
`M ⟶ M ⧸ J(C) · M` is an essential epimorphism and a projective cover of `M ⧸ J(C) · M` lifts to
one of `M`. As `C` is semilocal, `M ⧸ J(C) · M` is a coproduct of simple modules `S i`, and as `C`
is semiperfect each `S i` has a projective cover `P i ⟶ S i`. The kernel of such a cover is
superfluous in the projective module `P i`, so it is `J(C) · P i`, and the cover is the quotient
map `P i ⟶ P i ⧸ J(C) · P i`. Cokernels commute with coproducts, so `∐ P i ⟶ ∐ S i` is the
quotient of `∐ P i` by `J(C) · ∐ P i`, which is again superfluous by Nakayama's lemma.

## Main results

* `TauCeti.ModCat.isEssentialEpi_sigmaMap_of_isTNilpotent`: if the radical of `C` is T-nilpotent,
  a coproduct of projective covers of modules killed by the radical is a projective cover.
* `TauCeti.IsLeftPerfectCategory.hasProjectiveCover`: over an essentially small left perfect
  category, every module has a projective cover.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.4, proof of (7) ⇒ (8), p. 109, for covariant functors,
  applied here to `Cᵒᵖ`.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Lemma 2.6, p. 473.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Proposition (24.12), pp. 362–363, for right modules over a ring.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ModCat

variable [EssentiallySmall.{v} C]

/-- A projective cover `q : P ⟶ S` vanishing on `J(C) · P` is a cokernel of the inclusion of
`J(C) · P`: its kernel is superfluous in the projective module `P`, hence lies in `J(C) · P`. -/
private noncomputable def isColimitCokernelCoforkOfIsEssentialEpi {P S : ModCat.{v} C}
    [Projective P] {q : P ⟶ S} (hq : IsEssentialEpi q)
    (w : ((jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P).ι ≫ q = 0) :
    IsColimit (CokernelCofork.ofπ q w) := by
  let K := (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P
  have := hq.epi
  have hker : Submodule.range (kernel.ι q) ≤ K := by
    refine le_jacobson_smul_of_isSuperfluous ?_
    rw [← OrderIso.isSuperfluous_iff (Submodule.orderIsoSubobject P),
      Submodule.orderIsoSubobject_range, imageSubobject_mono]
    exact (isEssentialEpi_iff_isSuperfluous_kernelSubobject q).1 hq
  refine Abelian.epiIsCokernelOfKernel _ (KernelFork.IsLimit.ofι _ w (fun g hg ↦ K.lift g ?_)
    (fun g hg ↦ K.lift_ι _ _) fun g hg m hm ↦ ?_)
  · rw [← kernel.lift_ι q g hg]
    exact (Submodule.range_comp_le _ _).trans hker
  · rw [← cancel_mono K.ι, hm, K.lift_ι]

/-- **Coproducts of projective covers modulo the radical.** Over an essentially small preadditive
category whose radical `J(C)` is T-nilpotent, let `q i : P i ⟶ S i` be projective covers of modules
on which `J(C)` acts by zero. Then `∐ q i : ∐ P i ⟶ ∐ S i` is an essential epimorphism, so a
projective cover of `∐ S i`. -/
theorem isEssentialEpi_sigmaMap_of_isTNilpotent
    (hJ : (jacobsonRadicalIdeal C : LeftMorphismIdeal C).IsTNilpotent) {ι : Type v}
    {P S : ι → ModCat.{v} C} [∀ i, Projective (P i)] (q : ∀ i, P i ⟶ S i)
    (hq : ∀ i, IsEssentialEpi (q i))
    (hS : ∀ i, (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul (S i) = ⊥) :
    IsEssentialEpi (Limits.Sigma.map q) := by
  let J : LeftMorphismIdeal C := jacobsonRadicalIdeal C
  -- Each `q i` vanishes on `J(C) · P i`, since `J(C)` acts by zero on `S i`.
  have w (i : ι) : (J.smul (P i)).ι ≫ q i = 0 := by
    rw [← Submodule.range_eq_bot_iff, ← le_bot_iff, ← hS i]
    exact J.range_smul_ι_comp_le (q i)
  let hc (i : ι) := isColimitCokernelCoforkOfIsEssentialEpi (hq i) (w i)
  -- The inclusion `∐ J(C) · P i ⟶ ∐ P i` is that of `J(C) · ∐ P i`, a superfluous submodule.
  let g := Limits.Sigma.map fun i ↦ (J.smul (P i)).ι
  have hι (i : ι) : (J.smul (P i)).ι ≫ Sigma.ι P i = Sigma.ι _ i ≫ g :=
    (Sigma.ι_map (fun i ↦ (J.smul (P i)).ι) i).symm
  have hgι : (J.sigmaSmulIso P).hom ≫ (J.smul (∐ P)).ι = g := J.sigmaSmulIso_hom_comp_ι P
  have : Mono g := by rw [← hgι]; infer_instance
  have hg : IsEssentialEpi (cokernel.π g) := by
    rw [isEssentialEpi_cokernel_π_iff, Subobject.mk_eq_mk_of_comm g _ _ hgι,
      ← Submodule.orderIsoSubobject_apply, OrderIso.isSuperfluous_iff]
    exact hJ.isSuperfluous_smul _
  -- Cokernels commute with coproducts, so `∐ S i` is the cokernel of `g`.
  let φ (i : ι) : S i ⟶ cokernel g := (hc i).desc (CokernelCofork.ofπ (Sigma.ι P i ≫ cokernel.π g)
    (by rw [← Category.assoc, hι, Category.assoc, cokernel.condition, comp_zero]))
  have hφ (i : ι) : q i ≫ φ i = Sigma.ι P i ≫ cokernel.π g :=
    (hc i).fac _ WalkingParallelPair.one
  let e := (coproductIsCoproduct S).coconePointUniqueUpToIso
    (isColimitCofanMkCokernelCofork hc (coproductIsCoproduct _) (coproductIsCoproduct P)
      (fun i ↦ (hι i).symm) (cokernelIsCokernel g) φ hφ)
  have he : Limits.Sigma.map q ≫ e.hom = cokernel.π g := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Sigma.ι_map_assoc, ← hφ]
    congr 1
    exact (coproductIsCoproduct S).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩
  rw [← Iso.eq_comp_inv] at he
  rw [he]
  exact hg.comp (isEssentialEpi_of_isIso _)

end ModCat

open ModCat in
/-- **Projective covers over left perfect categories.** Over an essentially small left perfect
preadditive category, every module has a projective cover. -/
theorem IsLeftPerfectCategory.hasProjectiveCover [EssentiallySmall.{v} C]
    [IsLeftPerfectCategory C] (M : ModCat.{v} C) : HasProjectiveCover M := by
  let J : LeftMorphismIdeal C := jacobsonRadicalIdeal C
  have hJ : J.IsTNilpotent := IsLeftPerfectCategory.isTNilpotent
  -- By Nakayama's lemma `M ⟶ M ⧸ J(C) · M` is essential, so it suffices to cover the quotient.
  refine HasProjectiveCover.of_isEssentialEpi
    ((Submodule.isEssentialEpi_cokernel_π_ι_iff _).2 (hJ.isSuperfluous_smul M)) ?_
  -- The quotient is a coproduct of simple modules `S i`, each with a projective cover `q i`.
  obtain ⟨ι, S, hS, ⟨e⟩⟩ :=
    (isSemisimple_iff_exists_iso_sigma _).1 (isSemisimple_cokernel_jacobson_smul M)
  choose P q hP hq using fun i ↦ have := hS i; (hasProjectiveCover_iff _).1
    (hasProjectiveCover_of_simple (S i))
  -- The radical acts by zero on each simple module.
  have hSJ (i : ι) : J.smul (S i) = ⊥ := by
    have : IsSimpleOrder (Submodule (S i)) :=
      (Submodule.orderIsoSubobject (S i)).isSimpleOrder_iff.2
        ((simple_iff_subobject_isSimpleOrder _).1 (hS i))
    exact le_bot_iff.1 isCoatom_bot.jacobson_smul_le
  exact (hasProjectiveCover_iff _).2 ⟨∐ P, Limits.Sigma.map q ≫ e.inv,
    Projective.of_isColimit_cofan (coproductIsCoproduct P),
    (isEssentialEpi_sigmaMap_of_isTNilpotent hJ q hq hSJ).comp (isEssentialEpi_of_isIso _)⟩

end TauCeti
