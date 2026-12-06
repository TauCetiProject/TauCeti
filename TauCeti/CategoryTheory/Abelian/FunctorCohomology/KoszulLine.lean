/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Koszul-exact pairs and the acyclicity criterion for lines

A map `i : X₁ → X₂` and an endomorphism `g : X₂ → X₂` of an additive group are *Koszul-exact*
(`KoszulExact i g`) if `i` is injective, every fixed point of `g` lies in `Set.range i`, and
`z ↦ g z - z` is surjective (`KoszulExact.iff_exact`). For a category `C` and
`Bℕ = SingleObj (Multiplicative ℕ)`, a morphism `a : Y ⟶ Prod.fst ⋙ U` is a *line* for
`F : C ⥤ AddCommGrpCat` (`IsLineFor F a`) if pulling back along `ℤ[a]` is bijective on `Extⁿ`.

Given a short exact sequence `0 ⟶ P ⟶^{f} P ⟶^{g} M ⟶ 0` in an abelian category, surjectivity of
`f ≫ ·` propagates higher-`Ext` vanishing (`subsingleton_ext_succ_of_surjective_precomp`),
fixed-point identification gives degree-`0` bijectivity (`bijective_of_fixed_mem_range`), and
`CorepresentableBy.isExtComparisonBijective_iff` then yields the acyclicity criterion
(`CorepresentableBy.isExtComparisonBijective_of_shortExact_koszulExact`,
`IsLineFor.of_shortExact_koszulExact`).

## References
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.IsLine`, `New.Variety.KoszulExact`,
  `New.Variety.IsLine.of_acyclic`), generalized to any short exact endomorphism resolution.
* G. Faltings (1988); P. Scholze (2013), Lemmas 4.5, 5.5; B. Bhatt–M. Morrow–P. Scholze (2018).
-/
public section
open CategoryTheory Abelian
universe t t' w v u v' u'
namespace CategoryTheory.Functor

/-- `(i, g)` is *Koszul-exact* if `i` is injective, every fixed point of `g` lies in `Set.range i`,
and `z ↦ g z - z` is surjective. -/
structure KoszulExact {X₁ X₂ : Type*} [AddGroup X₂] (i : X₁ → X₂) (g : X₂ → X₂) : Prop where
  injective : Function.Injective i
  fixed_mem_range : ∀ z : X₂, g z = z → z ∈ Set.range i
  surjective_sub : Function.Surjective fun z : X₂ ↦ g z - z

section KoszulExact
variable {X₁ X₂ : Type*} [AddGroup X₂] {i : X₁ → X₂} {g : X₂ → X₂}

/-- When `g` fixes `Set.range i`, a Koszul-exact pair identifies `Set.range i` with `Fix(g)`. -/
lemma KoszulExact.mem_range_iff (hK : KoszulExact i g) (hfix : ∀ x, g (i x) = i x) (z : X₂) :
    z ∈ Set.range i ↔ g z = z :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ hfix x, hK.fixed_mem_range z⟩

/-- When `g` fixes `Set.range i`, `(i, g)` is Koszul-exact iff `0 → X₁ →^{i} X₂ →^{g - 1} X₂ → 0`
is exact. -/
theorem KoszulExact.iff_exact (hfix : ∀ x, g (i x) = i x) :
    KoszulExact i g ↔
      Function.Injective i ∧ Function.Exact i (fun z ↦ g z - z) ∧
        Function.Surjective (fun z ↦ g z - z) := by
  refine ⟨fun h ↦ ⟨h.injective, fun z ↦ ?_, h.surjective_sub⟩,
    fun ⟨hinj, hex, hsurj⟩ ↦ ⟨hinj, fun z hz ↦ (hex z).mp (sub_eq_zero.mpr hz), hsurj⟩⟩
  rw [sub_eq_zero]
  exact (h.mem_range_iff hfix z).symm

end KoszulExact
end CategoryTheory.Functor

namespace CategoryTheory.ShortComplex.ShortExact
variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- If `S` is short exact, `Ext^{n+1}(S.X₁, F)` and `Ext^{n+1}(S.X₂, F)` vanish for all `n`, and
`S.f ≫ ·` on `Hom(-, F)` is surjective, then `Ext^{n+1}(S.X₃, F)` vanishes for all `n`. -/
theorem subsingleton_ext_succ_of_surjective_precomp [HasExt.{t} 𝒜]
    {S : ShortComplex 𝒜} (hS : S.ShortExact) {F : 𝒜}
    (h₁ : ∀ n : ℕ, Subsingleton (Ext.{t} S.X₁ F (n + 1)))
    (h₂ : ∀ n : ℕ, Subsingleton (Ext.{t} S.X₂ F (n + 1)))
    (hf : Function.Surjective fun h : S.X₂ ⟶ F ↦ S.f ≫ h) :
    ∀ n : ℕ, Subsingleton (Ext.{t} S.X₃ F (n + 1)) := by
  intro n
  have hzero : ∀ e : Ext.{t} S.X₃ F (n + 1), e = 0 := by
    intro e
    cases n with
    | zero =>
      have he : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 := (h₂ 0).elim _ _
      obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS F e he (add_zero 1)
      obtain ⟨h, hh : S.f ≫ h = Ext.addEquiv₀ z⟩ := hf (Ext.addEquiv₀ z)
      have hz : (Ext.mk₀ S.f).comp (Ext.mk₀ h) (zero_add 0) = z := by
        rw [Ext.mk₀_comp_mk₀, hh, Ext.mk₀_addEquiv₀_apply]
      rw [← hz, ← Ext.comp_assoc_of_second_deg_zero]
      simp
    | succ n =>
      have he : (Ext.mk₀ S.g).comp e (zero_add (n + 2)) = 0 := (h₂ (n + 1)).elim _ _
      obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS F e he (add_comm 1 (n + 1))
      rw [(h₁ n).elim z 0, Ext.comp_zero]
  exact ⟨fun x y ↦ by rw [hzero x, hzero y]⟩

/-- For a short exact sequence `0 ⟶ P ⟶^{f} P ⟶^{g} M ⟶ 0`, if `f ≫ h = γ h - h`, `g ≫ u ·` is
injective, and every fixed point of `γ` lies in `Set.range (g ≫ u ·)`, then `u` is bijective. -/
theorem bijective_of_fixed_mem_range {P M F : 𝒜} {f : P ⟶ P} {g : P ⟶ M} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) {X₁ : Type*} {u : X₁ → (M ⟶ F)}
    {γ : (P ⟶ F) → (P ⟶ F)} (hsub : ∀ h : P ⟶ F, f ≫ h = γ h - h)
    (hinj : Function.Injective fun x ↦ g ≫ u x)
    (hfix : ∀ h : P ⟶ F, γ h = h → h ∈ Set.range fun x ↦ g ≫ u x) :
    Function.Bijective u := by
  have : Epi g := hS.epi_g
  refine ⟨fun x₁ x₂ hx ↦ hinj (by simp [hx]), fun φ ↦ ?_⟩
  have hγ : γ (g ≫ φ) = g ≫ φ := by
    rw [← sub_eq_zero, ← hsub, ← Category.assoc, hfg, Limits.zero_comp]
  obtain ⟨x, hx⟩ := hfix (g ≫ φ) hγ
  exact ⟨x, cancel_epi g |>.mp hx⟩

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Functor

/-- **Acyclicity criterion for bijective `Ext` comparisons**: if `ℤ[Y]` sits in a short exact
sequence `0 ⟶ P ⟶^{f} P ⟶^{g} ℤ[Y] ⟶ 0` with `Ext^{n+1}(P, F') = 0` for all `n` and `f ≫ ·` has
the form `h ↦ γ h - h` forming a Koszul-exact pair with `g ≫ e.extComparisonValueHom φ β a ·`,
then the comparison along `ℤ[a]` is bijective in every degree. -/
theorem CorepresentableBy.isExtComparisonBijective_of_shortExact_koszulExact
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} {U : C ⥤ Type w}
    {Y : C' ⥤ Type w} {A : C} (e : U.CorepresentableBy A) (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    (a : Y ⟶ φ ⋙ U) {P : C' ⥤ AddCommGrpCat.{w}} {f : P ⟶ P} {g : P ⟶ Y ⋙ AddCommGrpCat.free}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hP : ∀ n : ℕ, Subsingleton (Ext.{t'} P F' (n + 1))) {γ : (P ⟶ F') → (P ⟶ F')}
    (hsub : ∀ h : P ⟶ F', f ≫ h = γ h - h)
    (hK : KoszulExact (fun x ↦ g ≫ e.extComparisonValueHom φ β a x) γ) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight a AddCommGrpCat.free ≫
        (Functor.associator φ U AddCommGrpCat.free).hom) := by
  rw [e.isExtComparisonBijective_iff]
  refine ⟨hS.bijective_of_fixed_mem_range hsub hK.injective hK.fixed_mem_range,
    hS.subsingleton_ext_succ_of_surjective_precomp hP hP fun k ↦ ?_⟩
  obtain ⟨h, hh⟩ := hK.surjective_sub k
  exact ⟨h, (hsub h).trans hh⟩

section Lines
variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  [HasExt.{t'} (C × SingleObj (Multiplicative ℕ) ⥤ AddCommGrpCat.{w})]
  {U : C ⥤ Type w} {Y : C × SingleObj (Multiplicative ℕ) ⥤ Type w}

/-- A morphism `a : Y ⟶ Prod.fst ⋙ U` on `C × Bℕ` is a *line* for `F` if pulling back along
`ℤ[a]` is bijective on `Extⁿ` in every degree. -/
def IsLineFor (F : C ⥤ AddCommGrpCat.{w})
    (a : Y ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ U) : Prop :=
  IsExtComparisonBijective.{t, t'} (Prod.fst C (SingleObj (Multiplicative ℕ)))
    (𝟙 (Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F))
    (Functor.whiskerRight a AddCommGrpCat.free ≫ (Functor.associator _ U AddCommGrpCat.free).hom)

/-- Unfolding characterization of `IsLineFor` as a bijective `Ext` comparison along `Prod.fst`. -/
theorem isLineFor_iff (F : C ⥤ AddCommGrpCat.{w})
    (a : Y ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ U) :
    IsLineFor.{t, t'} F a ↔
      IsExtComparisonBijective.{t, t'} (Prod.fst C (SingleObj (Multiplicative ℕ)))
        (𝟙 (Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F))
        (Functor.whiskerRight a AddCommGrpCat.free ≫
          (Functor.associator _ U AddCommGrpCat.free).hom) := Iff.rfl

/-- **Acyclicity criterion for lines on `C × Bℕ`**: specialization of
`CorepresentableBy.isExtComparisonBijective_of_shortExact_koszulExact` to `Prod.fst` and `𝟙 _`. -/
theorem IsLineFor.of_shortExact_koszulExact {F : C ⥤ AddCommGrpCat.{w}} {A : C}
    (e : U.CorepresentableBy A) (a : Y ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ U)
    {P : C × SingleObj (Multiplicative ℕ) ⥤ AddCommGrpCat.{w}} {f : P ⟶ P}
    {g : P ⟶ Y ⋙ AddCommGrpCat.free} {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hP : ∀ n : ℕ,
      Subsingleton (Ext.{t'} P (Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F) (n + 1)))
    {γ : (P ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F) →
      (P ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F)}
    (hsub : ∀ h : P ⟶ Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F, f ≫ h = γ h - h)
    (hK : KoszulExact (fun x ↦ g ≫ e.extComparisonValueHom
      (Prod.fst C (SingleObj (Multiplicative ℕ))) (𝟙 _) a x) γ) : IsLineFor.{t, t'} F a :=
  e.isExtComparisonBijective_of_shortExact_koszulExact (Prod.fst C (SingleObj (Multiplicative ℕ)))
    (𝟙 (Prod.fst C (SingleObj (Multiplicative ℕ)) ⋙ F)) a hS hP hsub hK

end Lines
end CategoryTheory.Functor
