/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import TauCeti.AlgebraicTopology.SimplexCategory.MorphismProperty
public import TauCeti.CategoryTheory.Limits.Shapes.Images
public import TauCeti.CategoryTheory.Skeletal

/-!
# Epi-mono factorizations in endpoint-preserving simplex categories

In each of `BotPreserving` (`Δ_⊥`), `TopPreserving` (`Δ_⊤`), and `EndpointPreserving` (`Δ_∂`),
monomorphisms and epimorphisms coincide with those in `SimplexCategory`—namely injective and
surjective monotone maps—and each category is skeletal, is a `StrongEpiCategory`, has only
identity endo-isomorphisms, and admits strong epi-mono factorizations together with monomorphism and
epimorphism induction principles on its restricted faces and degeneracies.

## References

* S. Schanuel, R. Street, *The free adjunction*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques 27 (1986), 81–83.
* E. Riehl, D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Advances in Mathematics 286 (2016), §3.3.
-/

public section

open CategoryTheory Limits Simplicial
open _root_.SimplexCategory

namespace TauCeti.SimplexCategory

private lemma exists_endpointPreserving_parallel_of_not_injective
    {x y : _root_.SimplexCategory} {f : x ⟶ y} (hf : ¬ Function.Injective f.toOrderHom) :
    ∃ g₁ g₂ : ⦋2⦌ ⟶ x, preservesEndpoints g₁ ∧ preservesEndpoints g₂ ∧ g₁ ≠ g₂ ∧
      g₁ ≫ f = g₂ ≫ f := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨a, b, hab, hne⟩ := hf
  let mk2 (v : Fin (x.len + 1)) : ⦋2⦌ ⟶ x :=
    Hom.mk ⟨fun t ↦ if t = 0 then 0 else if t = 1 then v else Fin.last x.len,
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
          first
          | exact absurd hij (by decide)
          | exact Fin.zero_le _
          | exact Fin.le_last _
          | exact le_rfl⟩
  refine ⟨mk2 a, mk2 b, (preservesEndpoints_iff _).2 ⟨(preservesBot_iff _).2 rfl,
      (preservesTop_iff _).2 rfl⟩,
    (preservesEndpoints_iff _).2 ⟨(preservesBot_iff _).2 rfl, (preservesTop_iff _).2 rfl⟩,
    ?_, ?_⟩
  · intro h
    exact hne (congrArg (fun k : ⦋2⦌ ⟶ x ↦ k.toOrderHom 1) h)
  · ext i : 3
    fin_cases i <;> simp [mk2, hab]

private lemma exists_parallel_of_not_mem_range
    {x z : _root_.SimplexCategory} {f : x ⟶ z} {y : Fin (z.len + 1)}
    (hy : ∀ t, f.toOrderHom t ≠ y) :
    ∃ g₁ g₂ : z ⟶ ⦋1⦌, g₁ ≠ g₂ ∧ f ≫ g₁ = f ≫ g₂ ∧
      (0 < y → preservesBot g₁ ∧ preservesBot g₂) ∧
      (y < Fin.last z.len → preservesTop g₁ ∧ preservesTop g₂) := by
  let g₁ : z ⟶ ⦋1⦌ := Hom.mk
    ⟨fun t ↦ if t < y then 0 else 1, fun t₁ t₂ ht ↦ by
      dsimp only
      split_ifs <;>
        first | exact le_rfl | exact Fin.zero_le _ | exact absurd (lt_of_le_of_lt ht ‹_›) ‹_›⟩
  let g₂ : z ⟶ ⦋1⦌ := Hom.mk
    ⟨fun t ↦ if t ≤ y then 0 else 1, fun t₁ t₂ ht ↦ by
      dsimp only
      split_ifs <;>
        first | exact le_rfl | exact Fin.zero_le _ | exact absurd (le_trans ht ‹_›) ‹_›⟩
  have hg₁ (t : Fin (z.len + 1)) : g₁.toOrderHom t = if t < y then 0 else 1 := rfl
  have hg₂ (t : Fin (z.len + 1)) : g₂.toOrderHom t = if t ≤ y then 0 else 1 := rfl
  refine ⟨g₁, g₂, ?_, ?_, fun h0 ↦ ?_, fun hl ↦ ?_⟩
  · intro h
    have hval := congrArg (fun k : z ⟶ ⦋1⦌ ↦ k.toOrderHom y) h
    simp only [hg₁, hg₂, lt_irrefl, ↓reduceIte, le_refl] at hval
    cases hval
  · ext t : 3
    have hlt : f.toOrderHom t < y ↔ f.toOrderHom t ≤ y :=
      lt_iff_le_and_ne.trans (and_iff_left (hy t))
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hg₁, hg₂, hlt]
  · simp only [preservesBot_iff, hg₁, hg₂, h0, ↓reduceIte, h0.le, and_self]
  · simp only [preservesTop_iff, hg₁, hg₂, not_lt_of_gt hl, ↓reduceIte,
      not_le_of_gt hl]
    exact ⟨rfl, rfl⟩

private theorem mono_iff_injective_of_le_preservesEndpoints
    {P : MorphismProperty _root_.SimplexCategory} [P.IsMultiplicative]
    (hP : preservesEndpoints ≤ P) {X Y : WideSubcategory P} {f : X ⟶ Y} :
    Mono f ↔ Function.Injective f.hom.toOrderHom := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hnot
    obtain ⟨g₁, g₂, hg₁, hg₂, hne, hcomp⟩ :=
      exists_endpointPreserving_parallel_of_not_injective hnot
    exact hne (congrArg InducedWideCategory.Hom.hom
      ((cancel_mono f).1 (WideSubcategory.hom_ext _ (f := (⟨g₁, hP _ hg₁⟩ : ⟨⦋2⦌⟩ ⟶ X) ≫ f)
        (g := (⟨g₂, hP _ hg₂⟩ : ⟨⦋2⦌⟩ ⟶ X) ≫ f) hcomp)))
  · have hmono : Mono ((wideSubcategoryInclusion P).map f) :=
      _root_.SimplexCategory.mono_iff_injective.mpr hf
    exact (wideSubcategoryInclusion P).mono_of_mono_map (f := f) hmono

private theorem epi_iff_surjective_wideSubcategory
    {P : MorphismProperty _root_.SimplexCategory} [P.IsMultiplicative]
    (hwitness : ∀ {x z : _root_.SimplexCategory} (f : x ⟶ z), P f →
      ∀ y : Fin (z.len + 1), (∀ t, f.toOrderHom t ≠ y) →
        ∃ g₁ g₂ : z ⟶ ⦋1⦌, P g₁ ∧ P g₂ ∧ g₁ ≠ g₂ ∧ f ≫ g₁ = f ≫ g₂)
    {X Y : WideSubcategory P} {f : X ⟶ Y} :
    Epi f ↔ Function.Surjective f.hom.toOrderHom := by
  refine ⟨fun hf y ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hnot
    obtain ⟨g₁, g₂, hg₁, hg₂, hne, hcomp⟩ :=
      hwitness f.hom f.property y (not_exists.mp hnot)
    exact hne (congrArg InducedWideCategory.Hom.hom
      ((cancel_epi f).1 (WideSubcategory.hom_ext _ (f := f ≫ (⟨g₁, hg₁⟩ : Y ⟶ ⟨⦋1⦌⟩))
        (g := f ≫ (⟨g₂, hg₂⟩ : Y ⟶ ⟨⦋1⦌⟩)) hcomp)))
  · have hepi : Epi ((wideSubcategoryInclusion P).map f) :=
      _root_.SimplexCategory.epi_iff_surjective.mpr hf
    exact (wideSubcategoryInclusion P).epi_of_epi_map (f := f) hepi

namespace BotPreserving

/-- A morphism in `Δ_⊥` is a monomorphism precisely when its underlying map is injective. -/
theorem mono_iff_injective {X Y : BotPreserving} {f : X ⟶ Y} :
    Mono f ↔ Function.Injective f.hom.toOrderHom :=
  mono_iff_injective_of_le_preservesEndpoints (fun _ _ _ h ↦ ((preservesEndpoints_iff _).1 h).1)

/-- A morphism in `Δ_⊥` is a monomorphism precisely when its underlying simplex map is. -/
theorem mono_iff_mono_hom {X Y : BotPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom :=
  mono_iff_injective.trans _root_.SimplexCategory.mono_iff_injective.symm

/-- A morphism in `Δ_⊥` is an epimorphism precisely when its underlying map is surjective. -/
theorem epi_iff_surjective {X Y : BotPreserving} {f : X ⟶ Y} :
    Epi f ↔ Function.Surjective f.hom.toOrderHom :=
  epi_iff_surjective_wideSubcategory (fun f hf y hy ↦ by
    obtain ⟨g₁, g₂, hne, hcomp, hbot, _⟩ := exists_parallel_of_not_mem_range hy
    have hy0 : 0 < y :=
      Fin.pos_iff_ne_zero.mpr fun h ↦ hy 0 (((preservesBot_iff f).1 hf).trans h.symm)
    exact ⟨g₁, g₂, (hbot hy0).1, (hbot hy0).2, hne, hcomp⟩)

/-- A morphism in `Δ_⊥` is an epimorphism precisely when its underlying simplex map is. -/
theorem epi_iff_epi_hom {X Y : BotPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom :=
  epi_iff_surjective.trans _root_.SimplexCategory.epi_iff_surjective.symm

/-- Monomorphisms in `Δ_⊥` cannot decrease dimension. -/
theorem len_le_of_mono {X Y : BotPreserving} (f : X ⟶ Y) [Mono f] : X.obj.len ≤ Y.obj.len :=
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  _root_.SimplexCategory.len_le_of_mono f.hom

/-- Epimorphisms in `Δ_⊥` cannot increase dimension. -/
theorem len_le_of_epi {X Y : BotPreserving} (f : X ⟶ Y) [Epi f] : Y.obj.len ≤ X.obj.len :=
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  _root_.SimplexCategory.len_le_of_epi f.hom

/-- Every endomorphism isomorphism in `Δ_⊥` is the identity. -/
theorem eq_id_of_isIso {X : BotPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  (wideSubcategoryInclusion preservesBot).eq_id_of_isIso
    (fun g _ ↦ _root_.SimplexCategory.eq_id_of_isIso g) f

/-- The category `Δ_⊥` is skeletal. -/
theorem skeletal : Skeletal BotPreserving :=
  _root_.SimplexCategory.skeletal.wideSubcategory preservesBot

instance : StrongEpiCategory BotPreserving :=
  MorphismProperty.strongEpiCategory_wideSubcategory preservesBot
    (fun f _ ↦ (mono_iff_mono_hom f).mp inferInstance)
    (fun f _ ↦ (epi_iff_epi_hom f).mp inferInstance)

/-- Every endomorphism monomorphism in `BotPreserving` is the identity. -/
theorem eq_id_of_mono {X : BotPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_mono f.hom

/-- Every endomorphism epimorphism in `BotPreserving` is the identity. -/
theorem eq_id_of_epi {X : BotPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_epi f.hom

instance : HasStrongEpiMonoFactorisations BotPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory preservesBot

/-- Monomorphism induction in `Δ_⊥`: a multiplicative morphism property containing all
restricted cofaces `BotPreserving.δ i` contains every monomorphism. -/
theorem mono_induction {motive : MorphismProperty BotPreserving} [motive.IsMultiplicative]
    (hδ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (BotPreserving.δ i))
    {X Y : BotPreserving} (f : X ⟶ Y) [Mono f] : motive f := by
  have : Mono f.hom := (mono_iff_mono_hom f).mp ‹Mono f›
  refine MorphismProperty.simplex_wideSubcategory_mono_induction motive (fun i hi ↦ ?_) f
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero ((preservesBot_δ_iff i).mp hi)
  convert hδ j using 1
  exact WideSubcategory.hom_ext _ (BotPreserving.δ_hom j).symm

/-- Epimorphism induction in `Δ_⊥`: a multiplicative morphism property containing all restricted
codegeneracies `BotPreserving.σ i` contains every epimorphism. -/
theorem epi_induction {motive : MorphismProperty BotPreserving} [motive.IsMultiplicative]
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (BotPreserving.σ i))
    {X Y : BotPreserving} (f : X ⟶ Y) [Epi f] : motive f := by
  have : Epi f.hom := (epi_iff_epi_hom f).mp ‹Epi f›
  refine MorphismProperty.simplex_wideSubcategory_epi_induction preservesBot_σ motive (fun i ↦ ?_) f
  convert hσ i using 1
  exact WideSubcategory.hom_ext _ (BotPreserving.σ_hom i).symm

end BotPreserving

namespace TopPreserving

/-- A morphism in `Δ_⊤` is a monomorphism precisely when its underlying map is injective. -/
theorem mono_iff_injective {X Y : TopPreserving} {f : X ⟶ Y} :
    Mono f ↔ Function.Injective f.hom.toOrderHom :=
  mono_iff_injective_of_le_preservesEndpoints (fun _ _ _ h ↦ ((preservesEndpoints_iff _).1 h).2)

/-- A morphism in `Δ_⊤` is a monomorphism precisely when its underlying simplex map is. -/
theorem mono_iff_mono_hom {X Y : TopPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom :=
  mono_iff_injective.trans _root_.SimplexCategory.mono_iff_injective.symm

/-- A morphism in `Δ_⊤` is an epimorphism precisely when its underlying map is surjective. -/
theorem epi_iff_surjective {X Y : TopPreserving} {f : X ⟶ Y} :
    Epi f ↔ Function.Surjective f.hom.toOrderHom :=
  epi_iff_surjective_wideSubcategory (fun {x z} f hf y hy ↦ by
    obtain ⟨g₁, g₂, hne, hcomp, _, htop⟩ := exists_parallel_of_not_mem_range hy
    have hyl : y < Fin.last z.len := Fin.lt_last_iff_ne_last.mpr fun h ↦
      hy (Fin.last x.len) (((preservesTop_iff f).1 hf).trans h.symm)
    exact ⟨g₁, g₂, (htop hyl).1, (htop hyl).2, hne, hcomp⟩)

/-- A morphism in `Δ_⊤` is an epimorphism precisely when its underlying simplex map is. -/
theorem epi_iff_epi_hom {X Y : TopPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom :=
  epi_iff_surjective.trans _root_.SimplexCategory.epi_iff_surjective.symm

/-- Monomorphisms in `Δ_⊤` cannot decrease dimension. -/
theorem len_le_of_mono {X Y : TopPreserving} (f : X ⟶ Y) [Mono f] : X.obj.len ≤ Y.obj.len :=
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  _root_.SimplexCategory.len_le_of_mono f.hom

/-- Epimorphisms in `Δ_⊤` cannot increase dimension. -/
theorem len_le_of_epi {X Y : TopPreserving} (f : X ⟶ Y) [Epi f] : Y.obj.len ≤ X.obj.len :=
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  _root_.SimplexCategory.len_le_of_epi f.hom

/-- Every endomorphism isomorphism in `Δ_⊤` is the identity. -/
theorem eq_id_of_isIso {X : TopPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  (wideSubcategoryInclusion preservesTop).eq_id_of_isIso
    (fun g _ ↦ _root_.SimplexCategory.eq_id_of_isIso g) f

/-- The category `Δ_⊤` is skeletal. -/
theorem skeletal : Skeletal TopPreserving :=
  _root_.SimplexCategory.skeletal.wideSubcategory preservesTop

instance : StrongEpiCategory TopPreserving :=
  MorphismProperty.strongEpiCategory_wideSubcategory preservesTop
    (fun f _ ↦ (mono_iff_mono_hom f).mp inferInstance)
    (fun f _ ↦ (epi_iff_epi_hom f).mp inferInstance)

/-- Every endomorphism monomorphism in `TopPreserving` is the identity. -/
theorem eq_id_of_mono {X : TopPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_mono f.hom

/-- Every endomorphism epimorphism in `TopPreserving` is the identity. -/
theorem eq_id_of_epi {X : TopPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_epi f.hom

instance : HasStrongEpiMonoFactorisations TopPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory preservesTop

/-- Monomorphism induction in `Δ_⊤`: a multiplicative morphism property containing all
restricted cofaces `TopPreserving.δ i` contains every monomorphism. -/
theorem mono_induction {motive : MorphismProperty TopPreserving} [motive.IsMultiplicative]
    (hδ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (TopPreserving.δ i))
    {X Y : TopPreserving} (f : X ⟶ Y) [Mono f] : motive f := by
  have : Mono f.hom := (mono_iff_mono_hom f).mp ‹Mono f›
  refine MorphismProperty.simplex_wideSubcategory_mono_induction motive (fun i hi ↦ ?_) f
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last ((preservesTop_δ_iff i).mp hi)
  convert hδ j using 1
  exact WideSubcategory.hom_ext _ (TopPreserving.δ_hom j).symm

/-- Epimorphism induction in `Δ_⊤`: a multiplicative morphism property containing all restricted
codegeneracies `TopPreserving.σ i` contains every epimorphism. -/
theorem epi_induction {motive : MorphismProperty TopPreserving} [motive.IsMultiplicative]
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (TopPreserving.σ i))
    {X Y : TopPreserving} (f : X ⟶ Y) [Epi f] : motive f := by
  have : Epi f.hom := (epi_iff_epi_hom f).mp ‹Epi f›
  refine MorphismProperty.simplex_wideSubcategory_epi_induction preservesTop_σ motive (fun i ↦ ?_) f
  convert hσ i using 1
  exact WideSubcategory.hom_ext _ (TopPreserving.σ_hom i).symm

end TopPreserving

namespace EndpointPreserving

/-- A morphism in `Δ_∂` is a monomorphism precisely when its underlying map is injective. -/
theorem mono_iff_injective {X Y : EndpointPreserving} {f : X ⟶ Y} :
    Mono f ↔ Function.Injective f.hom.toOrderHom :=
  mono_iff_injective_of_le_preservesEndpoints le_rfl

/-- A morphism in `Δ_∂` is a monomorphism precisely when its underlying simplex map is. -/
theorem mono_iff_mono_hom {X Y : EndpointPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom :=
  mono_iff_injective.trans _root_.SimplexCategory.mono_iff_injective.symm

/-- A morphism in `Δ_∂` is an epimorphism precisely when its underlying map is surjective. -/
theorem epi_iff_surjective {X Y : EndpointPreserving} {f : X ⟶ Y} :
    Epi f ↔ Function.Surjective f.hom.toOrderHom :=
  epi_iff_surjective_wideSubcategory (fun {x z} f hf y hy ↦ by
    obtain ⟨g₁, g₂, hne, hcomp, hbot, htop⟩ := exists_parallel_of_not_mem_range hy
    obtain ⟨hf₀, hf₁⟩ := (preservesEndpoints_iff f).1 hf
    have hy0 : 0 < y :=
      Fin.pos_iff_ne_zero.mpr fun h ↦ hy 0 (((preservesBot_iff f).1 hf₀).trans h.symm)
    have hyl : y < Fin.last z.len := Fin.lt_last_iff_ne_last.mpr fun h ↦
      hy (Fin.last x.len) (((preservesTop_iff f).1 hf₁).trans h.symm)
    exact ⟨g₁, g₂, (preservesEndpoints_iff _).2 ⟨(hbot hy0).1, (htop hyl).1⟩,
      (preservesEndpoints_iff _).2 ⟨(hbot hy0).2, (htop hyl).2⟩, hne, hcomp⟩)

/-- A morphism in `Δ_∂` is an epimorphism precisely when its underlying simplex map is. -/
theorem epi_iff_epi_hom {X Y : EndpointPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom :=
  epi_iff_surjective.trans _root_.SimplexCategory.epi_iff_surjective.symm

/-- Monomorphisms in `Δ_∂` cannot decrease dimension. -/
theorem len_le_of_mono {X Y : EndpointPreserving} (f : X ⟶ Y) [Mono f] : X.obj.len ≤ Y.obj.len :=
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  _root_.SimplexCategory.len_le_of_mono f.hom

/-- Epimorphisms in `Δ_∂` cannot increase dimension. -/
theorem len_le_of_epi {X Y : EndpointPreserving} (f : X ⟶ Y) [Epi f] : Y.obj.len ≤ X.obj.len :=
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  _root_.SimplexCategory.len_le_of_epi f.hom

/-- Every endomorphism isomorphism in `Δ_∂` is the identity. -/
theorem eq_id_of_isIso {X : EndpointPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  (wideSubcategoryInclusion preservesEndpoints).eq_id_of_isIso
    (fun g _ ↦ _root_.SimplexCategory.eq_id_of_isIso g) f

/-- The category `Δ_∂` is skeletal. -/
theorem skeletal : Skeletal EndpointPreserving :=
  _root_.SimplexCategory.skeletal.wideSubcategory preservesEndpoints

instance : StrongEpiCategory EndpointPreserving :=
  MorphismProperty.strongEpiCategory_wideSubcategory preservesEndpoints
    (fun f _ ↦ (mono_iff_mono_hom f).mp inferInstance)
    (fun f _ ↦ (epi_iff_epi_hom f).mp inferInstance)

/-- Every endomorphism monomorphism in `EndpointPreserving` is the identity. -/
theorem eq_id_of_mono {X : EndpointPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have := (mono_iff_mono_hom f).mp ‹Mono f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_mono f.hom

/-- Every endomorphism epimorphism in `EndpointPreserving` is the identity. -/
theorem eq_id_of_epi {X : EndpointPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have := (epi_iff_epi_hom f).mp ‹Epi f›
  apply WideSubcategory.hom_ext
  exact _root_.SimplexCategory.eq_id_of_epi f.hom

instance : HasStrongEpiMonoFactorisations EndpointPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory preservesEndpoints

/-- Monomorphism induction in `Δ_∂`: a multiplicative morphism property containing all
restricted inner cofaces `EndpointPreserving.δ i` contains every monomorphism. -/
theorem mono_induction {motive : MorphismProperty EndpointPreserving} [motive.IsMultiplicative]
    (hδ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (EndpointPreserving.δ i))
    {X Y : EndpointPreserving} (f : X ⟶ Y) [Mono f] : motive f := by
  have : Mono f.hom := (mono_iff_mono_hom f).mp ‹Mono f›
  refine MorphismProperty.simplex_wideSubcategory_mono_induction motive (fun {n} i hi ↦ ?_) f
  obtain ⟨h₀, h₁⟩ := (preservesEndpoints_δ_iff i).mp hi
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h₁
  cases n with
  | zero => exact (h₀ (congrArg Fin.castSucc (Fin.eq_zero j))).elim
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.castSucc_ne_zero_iff.mp h₀)
    convert hδ k using 1
    exact WideSubcategory.hom_ext _ (EndpointPreserving.δ_hom k).symm

/-- Epimorphism induction in `Δ_∂`: a multiplicative morphism property containing all restricted
codegeneracies `EndpointPreserving.σ i` contains every epimorphism. -/
theorem epi_induction {motive : MorphismProperty EndpointPreserving} [motive.IsMultiplicative]
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), motive (EndpointPreserving.σ i))
    {X Y : EndpointPreserving} (f : X ⟶ Y) [Epi f] : motive f := by
  have : Epi f.hom := (epi_iff_epi_hom f).mp ‹Epi f›
  refine MorphismProperty.simplex_wideSubcategory_epi_induction preservesEndpoints_σ motive
    (fun i ↦ ?_) f
  convert hσ i using 1
  exact WideSubcategory.hom_ext _ (EndpointPreserving.σ_hom i).symm

end EndpointPreserving

end TauCeti.SimplexCategory
