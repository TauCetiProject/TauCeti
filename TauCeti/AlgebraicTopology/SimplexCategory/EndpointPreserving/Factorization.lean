/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import TauCeti.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Factorizations and induction in endpoint-preserving simplex categories

The bottom-, top-, and endpoint-preserving wide subcategories `Δ_⊥`, `Δ_⊤`, and `Δ_∂`
of `SimplexCategory` inherit monomorphism and epimorphism characterizations, skeletality,
strong epimorphisms, strong epi-mono factorizations, and mono/epi induction principles from
`SimplexCategory`.

Every monomorphism and epimorphism in each of these categories is detected by its underlying
monotone map, i.e., injectivity and surjectivity respectively. In particular, every
epimorphism is strong and every morphism admits a unique strong epi-mono factorization.
Note that epimorphisms in `Δ_∂` need not split, since the unique map `⦋1⦌ ⟶ ⦋0⦌` has
no section preserving both endpoints.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial
open _root_.SimplexCategory

namespace TauCeti.SimplexCategory

section Helpers

private def stepLt {Y : SimplexCategory} (y : Fin (Y.len + 1)) : Y ⟶ ⦋1⦌ :=
  Hom.mk ⟨fun k ↦ if k < y then 0 else 1, fun a b hab ↦ by
    dsimp only
    split_ifs <;> simp_all; omega⟩

private lemma stepLt_apply {Y : SimplexCategory} (y k : Fin (Y.len + 1)) :
    (stepLt y).toOrderHom k = if k < y then 0 else 1 := rfl

private def stepLe {Y : SimplexCategory} (y : Fin (Y.len + 1)) : Y ⟶ ⦋1⦌ :=
  Hom.mk ⟨fun k ↦ if k ≤ y then 0 else 1, fun a b hab ↦ by
    dsimp only
    split_ifs <;> simp_all; omega⟩

private lemma stepLe_apply {Y : SimplexCategory} (y k : Fin (Y.len + 1)) :
    (stepLe y).toOrderHom k = if k ≤ y then 0 else 1 := rfl

private lemma comp_stepLt_eq_comp_stepLe {X Y : SimplexCategory} (f : X ⟶ Y)
    (y : Fin (Y.len + 1)) (hy : ∀ x, f.toOrderHom x ≠ y) :
    f ≫ stepLt y = f ≫ stepLe y := by
  apply Hom.ext
  ext x : 2
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, stepLt_apply, stepLe_apply]
  by_cases h₁ : f.toOrderHom x < y <;> by_cases h₂ : f.toOrderHom x ≤ y <;>
    simp only [h₁, h₂, ↓reduceIte]
  · exact absurd h₁.le h₂
  · exact absurd (le_antisymm h₂ (not_lt.mp h₁)) (hy x)

private lemma stepLt_ne_stepLe {Y : SimplexCategory} (y : Fin (Y.len + 1)) :
    stepLt y ≠ stepLe y := by
  intro h
  have hy := congrArg (fun k ↦ k.toOrderHom y) h
  simp [stepLt_apply, stepLe_apply] at hy

private lemma preservesBot_stepLt {Y : SimplexCategory} {y : Fin (Y.len + 1)} (hy : 0 < y) :
    preservesBot (stepLt y) := by
  rw [preservesBot_iff, stepLt_apply]
  simp [hy]

private lemma preservesBot_stepLe {Y : SimplexCategory} (y : Fin (Y.len + 1)) :
    preservesBot (stepLe y) := by
  rw [preservesBot_iff, stepLe_apply]
  simp

private lemma preservesTop_stepLt {Y : SimplexCategory} (y : Fin (Y.len + 1)) :
    preservesTop (stepLt y) := by
  rw [preservesTop_iff, stepLt_apply]
  simp [not_lt.mpr (Fin.le_last y)]

private lemma preservesTop_stepLe {Y : SimplexCategory} {y : Fin (Y.len + 1)}
    (hy : y < Fin.last Y.len) : preservesTop (stepLe y) := by
  rw [preservesTop_iff, stepLe_apply]
  simp [not_le.mpr hy]

private lemma epi_hom_of_epi {P : MorphismProperty SimplexCategory} [P.IsMultiplicative]
    {X Y : WideSubcategory P} (f : X ⟶ Y) (hf : Epi f)
    (hstep : ∀ y : Fin (Y.obj.len + 1), (∀ x, f.hom.toOrderHom x ≠ y) →
      P (stepLt y) ∧ P (stepLe y)) : Epi f.hom := by
  rw [SimplexCategory.epi_iff_surjective]
  by_contra hns
  obtain ⟨y, hy⟩ := not_forall.mp hns
  have hy' := not_exists.mp hy
  obtain ⟨hlt, hle⟩ := hstep y hy'
  exact stepLt_ne_stepLe y (congrArg (wideSubcategoryInclusion P).map
    (hf.left_cancellation ⟨stepLt y, hlt⟩ ⟨stepLe y, hle⟩
      (WideSubcategory.hom_ext _ (comp_stepLt_eq_comp_stepLe f.hom y hy'))))

end Helpers

namespace BotPreserving

private def botProbe {X : SimplexCategory} (a : Fin (X.len + 1)) : ⦋1⦌ ⟶ X :=
  Hom.mk ⟨fun i ↦ if i = 0 then 0 else a, fun i j hij ↦ by
    dsimp only
    split_ifs <;> simp_all⟩

private lemma botProbe_apply {X : SimplexCategory} (a : Fin (X.len + 1)) (i : Fin 2) :
    (botProbe a).toOrderHom i = if i = 0 then 0 else a := rfl

/-- Monomorphisms in `Δ_⊥` are precisely the morphisms whose underlying simplex map is monic. -/
@[simp]
theorem mono_iff_hom {X Y : BotPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ (wideSubcategoryInclusion preservesBot).mono_of_mono_map hf⟩
  rw [SimplexCategory.mono_iff_injective]
  intro a b hab
  have hcomp : homMk (botProbe a) rfl ≫ f = homMk (botProbe b) rfl ≫ f :=
    hom_ext' (OrderHom.ext _ _ (funext fun i ↦ by
      fin_cases i
      · simp [botProbe_apply]
      · simpa [botProbe_apply] using hab))
  have h := congrArg (fun k ↦ k.hom.toOrderHom 1) (hf.right_cancellation _ _ hcomp)
  simpa [botProbe_apply] using h

/-- Monomorphisms in `Δ_⊥` are precisely the injective bottom-preserving maps. -/
theorem mono_iff_injective {X Y : BotPreserving} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.toOrderHom := by
  rw [mono_iff_hom, SimplexCategory.mono_iff_injective]

instance {n : ℕ} (i : Fin (n + 1)) : Mono (δ i) :=
  (mono_iff_hom _).mpr (by rw [δ_hom]; infer_instance)

/-- Epimorphisms in `Δ_⊥` are precisely the morphisms whose underlying simplex map is epi. -/
@[simp]
theorem epi_iff_hom {X Y : BotPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom := by
  refine ⟨fun hf ↦ epi_hom_of_epi f hf fun y hy ↦ ?_,
    fun hf ↦ (wideSubcategoryInclusion preservesBot).epi_of_epi_map hf⟩
  have hy0 : 0 < y := Fin.pos_of_ne_zero fun h ↦ hy 0 (by simp [h])
  exact ⟨preservesBot_stepLt hy0, preservesBot_stepLe y⟩

/-- Epimorphisms in `Δ_⊥` are precisely the surjective bottom-preserving maps. -/
theorem epi_iff_surjective {X Y : BotPreserving} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom.toOrderHom := by
  rw [epi_iff_hom, SimplexCategory.epi_iff_surjective]

instance {n : ℕ} (i : Fin (n + 1)) : Epi (σ i) :=
  (epi_iff_hom _).mpr (by rw [σ_hom]; infer_instance)

/-- `Δ_⊥` is skeletal. -/
theorem skeletal : Skeletal BotPreserving :=
  MorphismProperty.skeletal_wideSubcategory_of_simplexCategory

/-- Every automorphism in `Δ_⊥` is the identity. -/
theorem eq_id_of_isIso {X : BotPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  MorphismProperty.eq_id_of_isIso_wideSubcategory f

/-- Every monic endomorphism in `Δ_⊥` is the identity. -/
theorem eq_id_of_mono {X : BotPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have : Mono f.hom := (mono_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_mono f.hom)

/-- Every epic endomorphism in `Δ_⊥` is the identity. -/
theorem eq_id_of_epi {X : BotPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have : Epi f.hom := (epi_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_epi f.hom)

instance : StrongEpiCategory BotPreserving where
  strongEpi_of_epi f _ := MorphismProperty.strongEpi_of_epi_hom
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›) f ((epi_iff_hom f).mp ‹_›)

instance : Limits.HasStrongEpiMonoFactorisations BotPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›)

/-- Any epi-mono factorization of a morphism in `Δ_⊥` has intermediate object `Limits.image`. -/
theorem image_eq {X Y Z : BotPreserving} {f : X ⟶ Z} {e : X ⟶ Y} [Epi e]
    {m : Y ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image f = Y := by
  have := strongEpi_of_epi e
  exact skeletal ⟨(Limits.image.isoStrongEpiMono e m fac).symm⟩

/-- In `Δ_⊥`, the monic factor of an epi-mono factorization equals `Limits.image.ι`. -/
theorem image_ι_eq {X Z : BotPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image.ι f = m := by
  have := strongEpi_of_epi e
  rw [← Limits.image.isoStrongEpiMono_hom_comp_ι e m fac,
    eq_id_of_isIso (Limits.image.isoStrongEpiMono e m fac).hom, Category.id_comp]

/-- In `Δ_⊥`, the epic factor of an epi-mono factorization equals `Limits.factorThruImage`. -/
theorem factorThruImage_eq {X Z : BotPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.factorThruImage f = e := by
  rw [← cancel_mono m, fac, ← image_ι_eq fac, Limits.image.fac]

/-- In `Δ_⊥`, a property of morphisms holding on identities and stable under precomposition
with restricted degeneracies holds for all epimorphisms. -/
theorem epi_induction {motive : MorphismProperty BotPreserving}
    (id : ∀ X, motive (𝟙 X))
    (σ_comp : ∀ {n : ℕ} {Y : BotPreserving} (g : mk n ⟶ Y) (i : Fin (n + 1)),
      motive g → motive (σ i ≫ g))
    {X Y : BotPreserving} (f : X ⟶ Y) [hf : Epi f] : motive f := by
  refine MorphismProperty.wideSubcategory_epi_induction motive preservesBot_σ id
    (fun {n Y} g i hg ↦ ?_) f ((epi_iff_hom f).mp hf)
  have hσ : (⟨SimplexCategory.σ i, preservesBot_σ i⟩ : mk (n + 1) ⟶ mk n) = σ i :=
    WideSubcategory.hom_ext _ (σ_hom i).symm
  rw [hσ]
  exact σ_comp g i hg

/-- In `Δ_⊥`, a property of morphisms holding on identities and stable under postcomposition
with restricted faces holds for all monomorphisms. -/
theorem mono_induction {motive : MorphismProperty BotPreserving}
    (id : ∀ X, motive (𝟙 X))
    (comp_δ : ∀ {X : BotPreserving} {n : ℕ} (g : X ⟶ mk n) (i : Fin (n + 1)),
      motive g → motive (g ≫ δ i))
    {X Y : BotPreserving} (f : X ⟶ Y) [hf : Mono f] : motive f := by
  refine MorphismProperty.wideSubcategory_mono_induction motive id ?_ f ((mono_iff_hom f).mp hf)
  intro X n g i hi hg
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero ((preservesBot_δ_iff i).mp hi)
  have hδ : (⟨SimplexCategory.δ j.succ, hi⟩ : mk n ⟶ mk (n + 1)) = δ j :=
    WideSubcategory.hom_ext _ (δ_hom j).symm
  rw [hδ]
  exact comp_δ g j hg

end BotPreserving

namespace TopPreserving

private def topProbe {X : SimplexCategory} (a : Fin (X.len + 1)) : ⦋1⦌ ⟶ X :=
  Hom.mk ⟨fun i ↦ if i = 0 then a else Fin.last _, fun i j hij ↦ by
    dsimp only
    split_ifs <;> simp_all [Fin.le_last]⟩

private lemma topProbe_apply {X : SimplexCategory} (a : Fin (X.len + 1)) (i : Fin 2) :
    (topProbe a).toOrderHom i = if i = 0 then a else Fin.last _ := rfl

/-- Monomorphisms in `Δ_⊤` are precisely the morphisms whose underlying simplex map is monic. -/
@[simp]
theorem mono_iff_hom {X Y : TopPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ (wideSubcategoryInclusion preservesTop).mono_of_mono_map hf⟩
  rw [SimplexCategory.mono_iff_injective]
  intro a b hab
  have hcomp : homMk (topProbe a) rfl ≫ f = homMk (topProbe b) rfl ≫ f :=
    hom_ext' (OrderHom.ext _ _ (funext fun i ↦ by
      fin_cases i
      · simpa [topProbe_apply] using hab
      · simp [topProbe_apply]))
  have h := congrArg (fun k ↦ k.hom.toOrderHom 0) (hf.right_cancellation _ _ hcomp)
  simpa [topProbe_apply] using h

/-- Monomorphisms in `Δ_⊤` are precisely the injective top-preserving maps. -/
theorem mono_iff_injective {X Y : TopPreserving} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.toOrderHom := by
  rw [mono_iff_hom, SimplexCategory.mono_iff_injective]

instance {n : ℕ} (i : Fin (n + 1)) : Mono (δ i) :=
  (mono_iff_hom _).mpr (by rw [δ_hom]; infer_instance)

/-- Epimorphisms in `Δ_⊤` are precisely the morphisms whose underlying simplex map is epi. -/
@[simp]
theorem epi_iff_hom {X Y : TopPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom := by
  refine ⟨fun hf ↦ epi_hom_of_epi f hf fun y hy ↦ ?_,
    fun hf ↦ (wideSubcategoryInclusion preservesTop).epi_of_epi_map hf⟩
  have hyl : y < Fin.last Y.obj.len :=
    lt_of_le_of_ne (Fin.le_last y) fun h ↦ hy (Fin.last X.obj.len) (by simp [h])
  exact ⟨preservesTop_stepLt y, preservesTop_stepLe hyl⟩

/-- Epimorphisms in `Δ_⊤` are precisely the surjective top-preserving maps. -/
theorem epi_iff_surjective {X Y : TopPreserving} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom.toOrderHom := by
  rw [epi_iff_hom, SimplexCategory.epi_iff_surjective]

instance {n : ℕ} (i : Fin (n + 1)) : Epi (σ i) :=
  (epi_iff_hom _).mpr (by rw [σ_hom]; infer_instance)

/-- `Δ_⊤` is skeletal. -/
theorem skeletal : Skeletal TopPreserving :=
  MorphismProperty.skeletal_wideSubcategory_of_simplexCategory

/-- Every automorphism in `Δ_⊤` is the identity. -/
theorem eq_id_of_isIso {X : TopPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  MorphismProperty.eq_id_of_isIso_wideSubcategory f

/-- Every monic endomorphism in `Δ_⊤` is the identity. -/
theorem eq_id_of_mono {X : TopPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have : Mono f.hom := (mono_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_mono f.hom)

/-- Every epic endomorphism in `Δ_⊤` is the identity. -/
theorem eq_id_of_epi {X : TopPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have : Epi f.hom := (epi_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_epi f.hom)

instance : StrongEpiCategory TopPreserving where
  strongEpi_of_epi f _ := MorphismProperty.strongEpi_of_epi_hom
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›) f ((epi_iff_hom f).mp ‹_›)

instance : Limits.HasStrongEpiMonoFactorisations TopPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›)

/-- Any epi-mono factorization of a morphism in `Δ_⊤` has intermediate object `Limits.image`. -/
theorem image_eq {X Y Z : TopPreserving} {f : X ⟶ Z} {e : X ⟶ Y} [Epi e]
    {m : Y ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image f = Y := by
  have := strongEpi_of_epi e
  exact skeletal ⟨(Limits.image.isoStrongEpiMono e m fac).symm⟩

/-- In `Δ_⊤`, the monic factor of an epi-mono factorization equals `Limits.image.ι`. -/
theorem image_ι_eq {X Z : TopPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image.ι f = m := by
  have := strongEpi_of_epi e
  rw [← Limits.image.isoStrongEpiMono_hom_comp_ι e m fac,
    eq_id_of_isIso (Limits.image.isoStrongEpiMono e m fac).hom, Category.id_comp]

/-- In `Δ_⊤`, the epic factor of an epi-mono factorization equals `Limits.factorThruImage`. -/
theorem factorThruImage_eq {X Z : TopPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.factorThruImage f = e := by
  rw [← cancel_mono m, fac, ← image_ι_eq fac, Limits.image.fac]

/-- In `Δ_⊤`, a property of morphisms holding on identities and stable under precomposition
with restricted degeneracies holds for all epimorphisms. -/
theorem epi_induction {motive : MorphismProperty TopPreserving}
    (id : ∀ X, motive (𝟙 X))
    (σ_comp : ∀ {n : ℕ} {Y : TopPreserving} (g : mk n ⟶ Y) (i : Fin (n + 1)),
      motive g → motive (σ i ≫ g))
    {X Y : TopPreserving} (f : X ⟶ Y) [hf : Epi f] : motive f := by
  refine MorphismProperty.wideSubcategory_epi_induction motive preservesTop_σ id
    (fun {n Y} g i hg ↦ ?_) f ((epi_iff_hom f).mp hf)
  have hσ : (⟨SimplexCategory.σ i, preservesTop_σ i⟩ : mk (n + 1) ⟶ mk n) = σ i :=
    WideSubcategory.hom_ext _ (σ_hom i).symm
  rw [hσ]
  exact σ_comp g i hg

/-- In `Δ_⊤`, a property of morphisms holding on identities and stable under postcomposition
with restricted faces holds for all monomorphisms. -/
theorem mono_induction {motive : MorphismProperty TopPreserving}
    (id : ∀ X, motive (𝟙 X))
    (comp_δ : ∀ {X : TopPreserving} {n : ℕ} (g : X ⟶ mk n) (i : Fin (n + 1)),
      motive g → motive (g ≫ δ i))
    {X Y : TopPreserving} (f : X ⟶ Y) [hf : Mono f] : motive f := by
  refine MorphismProperty.wideSubcategory_mono_induction motive id ?_ f ((mono_iff_hom f).mp hf)
  intro X n g i hi hg
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last ((preservesTop_δ_iff i).mp hi)
  have hδ : (⟨SimplexCategory.δ j.castSucc, hi⟩ : mk n ⟶ mk (n + 1)) = δ j :=
    WideSubcategory.hom_ext _ (δ_hom j).symm
  rw [hδ]
  exact comp_δ g j hg

end TopPreserving

namespace EndpointPreserving

private def endpointProbe {X : SimplexCategory} (a : Fin (X.len + 1)) : ⦋2⦌ ⟶ X :=
  Hom.mk ⟨fun i ↦ if i = 0 then 0 else if i = 1 then a else Fin.last _, fun i j hij ↦ by
    dsimp only
    fin_cases i <;> fin_cases j <;> simp_all [Fin.le_last]⟩

private lemma endpointProbe_apply {X : SimplexCategory} (a : Fin (X.len + 1)) (i : Fin 3) :
    (endpointProbe a).toOrderHom i = if i = 0 then 0 else if i = 1 then a else Fin.last _ := rfl

/-- Monomorphisms in `Δ_∂` are precisely the morphisms whose underlying simplex map is monic. -/
@[simp]
theorem mono_iff_hom {X Y : EndpointPreserving} (f : X ⟶ Y) : Mono f ↔ Mono f.hom := by
  refine ⟨fun hf ↦ ?_,
    fun hf ↦ (wideSubcategoryInclusion preservesEndpoints).mono_of_mono_map hf⟩
  rw [SimplexCategory.mono_iff_injective]
  intro a b hab
  have hcomp : homMk (endpointProbe a) rfl rfl ≫ f = homMk (endpointProbe b) rfl rfl ≫ f :=
    hom_ext' (OrderHom.ext _ _ (funext fun i ↦ by
      fin_cases i
      · simp [endpointProbe_apply]
      · simpa [endpointProbe_apply] using hab
      · simp [endpointProbe_apply]))
  have h := congrArg (fun k ↦ k.hom.toOrderHom 1) (hf.right_cancellation _ _ hcomp)
  simpa [endpointProbe_apply] using h

/-- Monomorphisms in `Δ_∂` are precisely the injective endpoint-preserving maps. -/
theorem mono_iff_injective {X Y : EndpointPreserving} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.toOrderHom := by
  rw [mono_iff_hom, SimplexCategory.mono_iff_injective]

/-- Epimorphisms in `Δ_∂` are precisely the morphisms whose underlying simplex map is epi. -/
@[simp]
theorem epi_iff_hom {X Y : EndpointPreserving} (f : X ⟶ Y) : Epi f ↔ Epi f.hom := by
  refine ⟨fun hf ↦ epi_hom_of_epi f hf fun y hy ↦ ?_,
    fun hf ↦ (wideSubcategoryInclusion preservesEndpoints).epi_of_epi_map hf⟩
  have hy0 : 0 < y := Fin.pos_of_ne_zero fun h ↦ hy 0 (by simp [h])
  have hyl : y < Fin.last Y.obj.len :=
    lt_of_le_of_ne (Fin.le_last y) fun h ↦ hy (Fin.last X.obj.len) (by simp [h])
  exact ⟨(preservesEndpoints_iff _).2 ⟨preservesBot_stepLt hy0, preservesTop_stepLt y⟩,
    (preservesEndpoints_iff _).2 ⟨preservesBot_stepLe y, preservesTop_stepLe hyl⟩⟩

/-- Epimorphisms in `Δ_∂` are precisely the surjective endpoint-preserving maps. -/
theorem epi_iff_surjective {X Y : EndpointPreserving} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom.toOrderHom := by
  rw [epi_iff_hom, SimplexCategory.epi_iff_surjective]

instance {n : ℕ} (i : Fin (n + 1)) : Mono (δ i) :=
  (mono_iff_hom _).mpr (by rw [δ_hom]; infer_instance)

instance {n : ℕ} (i : Fin (n + 1)) : Epi (σ i) :=
  (epi_iff_hom _).mpr (by rw [σ_hom]; infer_instance)

instance : Epi (toZero (mk 1)) := by
  rw [Subsingleton.elim (toZero (mk 1)) (σ 0)]
  infer_instance

/-- `Δ_∂` is skeletal. -/
theorem skeletal : Skeletal EndpointPreserving :=
  MorphismProperty.skeletal_wideSubcategory_of_simplexCategory

/-- Every automorphism in `Δ_∂` is the identity. -/
theorem eq_id_of_isIso {X : EndpointPreserving} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  MorphismProperty.eq_id_of_isIso_wideSubcategory f

/-- Every monic endomorphism in `Δ_∂` is the identity. -/
theorem eq_id_of_mono {X : EndpointPreserving} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have : Mono f.hom := (mono_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_mono f.hom)

/-- Every epic endomorphism in `Δ_∂` is the identity. -/
theorem eq_id_of_epi {X : EndpointPreserving} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have : Epi f.hom := (epi_iff_hom f).mp ‹_›
  exact WideSubcategory.hom_ext _ (SimplexCategory.eq_id_of_epi f.hom)

instance : StrongEpiCategory EndpointPreserving where
  strongEpi_of_epi f _ := MorphismProperty.strongEpi_of_epi_hom
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›) f ((epi_iff_hom f).mp ‹_›)

instance : Limits.HasStrongEpiMonoFactorisations EndpointPreserving :=
  MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory
    (fun m _ ↦ (mono_iff_hom m).mp ‹_›)

/-- Any epi-mono factorization of a morphism in `Δ_∂` has intermediate object `Limits.image`. -/
theorem image_eq {X Y Z : EndpointPreserving} {f : X ⟶ Z} {e : X ⟶ Y} [Epi e]
    {m : Y ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image f = Y := by
  have := strongEpi_of_epi e
  exact skeletal ⟨(Limits.image.isoStrongEpiMono e m fac).symm⟩

/-- In `Δ_∂`, the monic factor of an epi-mono factorization equals `Limits.image.ι`. -/
theorem image_ι_eq {X Z : EndpointPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.image.ι f = m := by
  have := strongEpi_of_epi e
  rw [← Limits.image.isoStrongEpiMono_hom_comp_ι e m fac,
    eq_id_of_isIso (Limits.image.isoStrongEpiMono e m fac).hom, Category.id_comp]

/-- In `Δ_∂`, the epic factor of an epi-mono factorization equals `Limits.factorThruImage`. -/
theorem factorThruImage_eq {X Z : EndpointPreserving} {f : X ⟶ Z} {e : X ⟶ Limits.image f} [Epi e]
    {m : Limits.image f ⟶ Z} [Mono m] (fac : e ≫ m = f) : Limits.factorThruImage f = e := by
  rw [← cancel_mono m, fac, ← image_ι_eq fac, Limits.image.fac]

/-- In `Δ_∂`, a property of morphisms holding on identities and stable under precomposition
with degeneracies holds for all epimorphisms. -/
theorem epi_induction {motive : MorphismProperty EndpointPreserving}
    (id : ∀ X, motive (𝟙 X))
    (σ_comp : ∀ {n : ℕ} {Y : EndpointPreserving} (g : mk n ⟶ Y) (i : Fin (n + 1)),
      motive g → motive (σ i ≫ g))
    {X Y : EndpointPreserving} (f : X ⟶ Y) [hf : Epi f] : motive f := by
  refine MorphismProperty.wideSubcategory_epi_induction motive preservesEndpoints_σ id
    (fun {n Y} g i hg ↦ ?_) f ((epi_iff_hom f).mp hf)
  have hσ : (⟨SimplexCategory.σ i, preservesEndpoints_σ i⟩ : mk (n + 1) ⟶ mk n) = σ i :=
    WideSubcategory.hom_ext _ (σ_hom i).symm
  rw [hσ]
  exact σ_comp g i hg

/-- In `Δ_∂`, a property of morphisms holding on identities and stable under postcomposition
with restricted inner faces holds for all monomorphisms. -/
theorem mono_induction {motive : MorphismProperty EndpointPreserving}
    (id : ∀ X, motive (𝟙 X))
    (comp_δ : ∀ {X : EndpointPreserving} {n : ℕ} (g : X ⟶ mk (n + 1)) (i : Fin (n + 1)),
      motive g → motive (g ≫ δ i))
    {X Y : EndpointPreserving} (f : X ⟶ Y) [hf : Mono f] : motive f := by
  refine MorphismProperty.wideSubcategory_mono_induction motive id ?_ f ((mono_iff_hom f).mp hf)
  intro X n g i hi hg
  obtain ⟨h₀, h₁⟩ := (preservesEndpoints_δ_iff i).mp hi
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h₁
  cases n with
  | zero => exact (h₀ (congrArg Fin.castSucc (Fin.eq_zero j))).elim
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.castSucc_ne_zero_iff.mp h₀)
    have hδ : (⟨SimplexCategory.δ k.succ.castSucc, hi⟩ : mk (n + 1) ⟶ mk (n + 2)) = δ k :=
      WideSubcategory.hom_ext _ (δ_hom k).symm
    rw [hδ]
    exact comp_δ g k hg

end EndpointPreserving

end TauCeti.SimplexCategory
