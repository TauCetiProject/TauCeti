/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.CategoryTheory.Preadditive.Telescope
import Mathlib.Algebra.Homology.ImageToKernel
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import TauCeti.CategoryTheory.Filtered.Countable
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Telescopes in abelian categories

When sequential colimits are exact the canonical telescope sequence is short exact.
A projective dimension bound for the coproduct then bounds the dimension of the colimit.
With enough injectives it suffices to bound the dimensions of the individual stages.

## References

* B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968),
  315–322, §1, Lemma 1.2.
-/

public section

universe v u

open CategoryTheory Limits CoproductsFromFiniteFiltered

namespace CategoryTheory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasColimitsOfShape (Discrete ℕ) 𝒜]

/-- The telescope map of a sequential diagram is a monomorphism when sequential colimits are
exact: a morphism that it kills has zero components on every finite subcoproduct. -/
theorem Functor.mono_telescopeMap_of_exact
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜]
    (D : ℕ ⥤ 𝒜) : Mono D.telescopeMap := by
  classical
  have : HasColimitsOfShape (Finset (Discrete ℕ)) 𝒜 :=
    Functor.Final.hasColimitsOfShape_of_final (IsFiltered.sequentialFunctor (Finset (Discrete ℕ)))
  have := hasExactColimitsOfShape_of_final 𝒜 (IsFiltered.sequentialFunctor (Finset (Discrete ℕ)))
  have := IsFiltered.isConnected (Finset (Discrete ℕ))
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg ↦ ?_
  rw [← Category.comp_id g]
  refine (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone
    D.obj).comp_eq_zero_of_comp_eq_zero D.telescopeMap (𝟙 _) (fun S {W} t ht ↦ ?_) g hg
  let i : (∐ fun s : S ↦ D.obj s.val.as) ⟶ ∐ D.obj := Sigma.desc fun s ↦ Sigma.ι D.obj s.val.as
  have hi' : (finiteSubcoproductsCocone D.obj).ι.app S = i := by
    rw [finiteSubcoproductsCocone_ι_app]
  -- Rewriting the leg leaves the source and target implicit in composition. Expose the
  -- finite coproduct and the cocone point so that reassociation sees the same objects.
  change W ⟶ ∐ fun s : S ↦ D.obj s.val.as at t
  rw [hi'] at ht ⊢
  change t ≫ i ≫ D.telescopeMap = 0 at ht
  change t ≫ i ≫ 𝟙 (∐ D.obj) = 0
  have hπ (j : ℕ) : (t ≫ i) ≫ Sigma.π D.obj j = 0 :=
    Functor.comp_π_eq_zero_of_comp_telescopeMap fun k _ ↦ by
      rw [Category.assoc, reassoc_of% ht, zero_comp]
  have hi : i ≫ ∑ j ∈ S.image Discrete.as, Sigma.π D.obj j ≫ Sigma.ι D.obj j = i :=
    Sigma.hom_ext _ _ fun s ↦ by
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      exact Sigma.ι_comp_sum_π_comp_ι D.obj (Finset.mem_image_of_mem Discrete.as s.property)
  rw [Category.comp_id, ← hi, ← Category.assoc, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Category.assoc, hπ, zero_comp]

/-- The telescope short complex of a colimit cocone over a sequential diagram is short exact
whenever sequential colimits are exact. -/
theorem Functor.shortExact_telescopeShortComplex_of_exact [HasColimitsOfShape ℕ 𝒜]
    [HasExactColimitsOfShape ℕ 𝒜] (D : ℕ ⥤ 𝒜) {c : Cocone D} (hc : IsColimit c) :
    (D.telescopeShortComplex c).ShortExact := by
  have : Mono (D.telescopeShortComplex c).f := by
    rw [D.telescopeShortComplex_f c]
    have := D.mono_telescopeMap_of_exact
    infer_instance
  let p : ∐ D.obj ⟶ c.pt := Sigma.desc fun i ↦ c.ι.app i
  have hp : D.telescopeMap ≫ p = 0 := Sigma.hom_ext _ _ fun i ↦ by
    simp [p, Preadditive.sub_comp]
  have hcp : IsColimit (CokernelCofork.ofπ p hp) :=
    CokernelCofork.IsColimit.ofπ _ hp
      (fun {Z} q hq ↦
        hc.desc ⟨Z, NatTrans.ofSequence (fun i ↦ Sigma.ι D.obj i ≫ q) fun i ↦ by
          simpa using D.map_comp_ι_comp_of_telescopeMap_comp_eq_zero hq i.le_succ⟩)
      (fun {Z} q hq ↦ Sigma.hom_ext _ _ fun i ↦ by simp [p, hc.fac])
      (fun {Z} q hq m hm ↦ hc.hom_ext fun i ↦ by
        have hi := Sigma.ι D.obj i ≫= hm
        simpa [p] using hi)
  have hdesc_g : (D.telescopeShortComplex c).g =
      eqToHom (D.telescopeShortComplex_X₂ c) ≫ p ≫ eqToHom (D.telescopeShortComplex_X₃ c).symm :=
    D.telescopeShortComplex_g c
  have hg : IsColimit (CokernelCofork.ofπ (D.telescopeShortComplex c).g
      (D.telescopeShortComplex c).zero) :=
    IsCokernel.ofIso _ hcp _ (eqToIso (D.telescopeShortComplex_X₁ c).symm)
      (eqToIso (D.telescopeShortComplex_X₂ c).symm) (eqToIso (D.telescopeShortComplex_X₃ c).symm)
      (by simp [D.telescopeShortComplex_f c]) (by simp [hdesc_g])
  have : Epi (D.telescopeShortComplex c).g :=
    have : Epi p := epi_of_isColimit_cofork hcp
    by rw [hdesc_g]; infer_instance
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ hg }

/-- Exact sequential colimits raise the projective dimension bound on the coproduct
of the stages by at most one. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit_nat_of_coproduct
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜] (D : ℕ ⥤ 𝒜) {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) [hcop : HasProjectiveDimensionLT (∐ D.obj) n] :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have hS := D.shortExact_telescopeShortComplex_of_exact hc
  rw [← D.telescopeShortComplex_X₃ c]
  exact hS.hasProjectiveDimensionLT_X₃ n
    (D.telescopeShortComplex_X₁ c ▸ hcop)
    (D.telescopeShortComplex_X₂ c ▸ hasProjectiveDimensionLT_of_ge (∐ D.obj) n (n + 1) n.le_succ)

/-- If sequential colimits are exact in an abelian category with enough injectives, then the
colimit of a sequential diagram of objects of projective dimension `< n` has projective dimension
`< n + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit_nat [EnoughInjectives 𝒜]
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜] (D : ℕ ⥤ 𝒜) {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (D.obj i) n) :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have := hasProjectiveDimensionLT_coproduct_of_enoughInjectives D.obj n h
  exact hasProjectiveDimensionLT_succ_of_isColimit_nat_of_coproduct D hc n

end CategoryTheory
