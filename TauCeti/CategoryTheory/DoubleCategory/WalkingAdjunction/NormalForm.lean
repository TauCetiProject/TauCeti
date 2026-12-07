/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Top
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Interval
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Factorization
public import TauCeti.CategoryTheory.Limits.Shapes.Images
public import TauCeti.CategoryTheory.EqToHom

/-!
# Normal-form factorization in the walking adjunction

Every 2-cell in any of the four hom-categories of `TauCeti.WalkingAdjunction` admits a unique
epi-mono factorization, in which the epimorphism is a composite of doubly whiskered counits and the
monomorphism is a composite of doubly whiskered units (the Schanuel–Street normal form).
Conversely, every composite of doubly whiskered units is a monomorphism and every composite of
doubly whiskered counits is an epimorphism; in particular, `unit` is not an epimorphism and
`counit` is not a monomorphism.

The proofs transport skeletality, strong epi-mono factorizations, and induction principles across
the four simplex isomorphisms `plusSimplexIso`, `botSimplexIso`, `topSimplexIso`, and
`intervalSimplexIso`, using the whiskered unit and counit actions on the four concrete ordinal
interpretations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

private theorem eq_f_comp_gf_loopPow (p : plus ⟶ minus) :
    p = f ≫ (g ≫ f).loopPow (botOrdinal.obj p).obj.len := by
  rw [f_comp_gf_loopPow, loopPow_comp_f_botOrdinal_obj]

private theorem eq_g_comp_fg_loopPow (p : minus ⟶ plus) :
    p = g ≫ (f ≫ g).loopPow (topOrdinal.obj p).obj.len := by
  rw [← gf_loopPow_comp_g, loopPow_comp_g_topOrdinal_obj]

/-- Each of the four hom-categories of the walking adjunction is skeletal. -/
theorem skeletal (a b : WalkingAdjunction) : Skeletal (a ⟶ b) := by
  cases a <;> cases b
  · exact plusOrdinal.skeletal_of_injective_obj
      (Function.LeftInverse.injective plusSimplex_obj_plusOrdinal_obj)
      _root_.AugmentedSimplexCategory.skeletal
  · exact botOrdinal.skeletal_of_injective_obj botOrdinal_obj_bijective.injective
      BotPreserving.skeletal
  · exact topOrdinal.skeletal_of_injective_obj topOrdinal_obj_bijective.injective
      TopPreserving.skeletal
  · exact intervalOrdinal.skeletal_of_injective_obj
      (Function.LeftInverse.injective intervalSimplex_obj_intervalOrdinal_obj)
      EndpointPreserving.skeletal

/-- Every endomorphism isomorphism in any hom-category of the walking adjunction is the
identity. -/
theorem eq_id_of_isIso {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [IsIso α] :
    α = 𝟙 p := by
  cases a <;> cases b
  · exact plusOrdinal.eq_id_of_isIso
      (fun g _ ↦ _root_.AugmentedSimplexCategory.eq_id_of_isIso g) α
  · exact botOrdinal.eq_id_of_isIso (fun g _ ↦ BotPreserving.eq_id_of_isIso g) α
  · exact topOrdinal.eq_id_of_isIso (fun g _ ↦ TopPreserving.eq_id_of_isIso g) α
  · exact intervalOrdinal.eq_id_of_isIso (fun g _ ↦ EndpointPreserving.eq_id_of_isIso g) α

instance strongEpiCategory (a b : WalkingAdjunction) : StrongEpiCategory (a ⟶ b) := by
  cases a <;> cases b
  · exact plusSimplex.strongEpiCategory_imp_of_isEquivalence
  · exact botSimplex.strongEpiCategory_imp_of_isEquivalence
  · exact topSimplex.strongEpiCategory_imp_of_isEquivalence
  · exact intervalSimplex.strongEpiCategory_imp_of_isEquivalence

instance hasStrongEpiMonoFactorisations (a b : WalkingAdjunction) :
    Limits.HasStrongEpiMonoFactorisations (a ⟶ b) := by
  cases a <;> cases b
  · exact plusSimplex.hasStrongEpiMonoFactorisations_imp_of_isEquivalence
  · exact botSimplex.hasStrongEpiMonoFactorisations_imp_of_isEquivalence
  · exact topSimplex.hasStrongEpiMonoFactorisations_imp_of_isEquivalence
  · exact intervalSimplex.hasStrongEpiMonoFactorisations_imp_of_isEquivalence

/-- Monomorphisms in the walking adjunction cannot decrease boundary path length. -/
theorem length_le_of_mono {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Mono α] :
    p.length ≤ q.length := by
  cases a <;> cases b
  · have h := _root_.AugmentedSimplexCategory.card_le_of_mono (plusOrdinal.map α)
    rw [length_eq_plusOrdinal_obj p, length_eq_plusOrdinal_obj q]
    omega
  · have h := BotPreserving.len_le_of_mono (botOrdinal.map α)
    rw [length_eq_botOrdinal_obj p, length_eq_botOrdinal_obj q]
    omega
  · have h := TopPreserving.len_le_of_mono (topOrdinal.map α)
    rw [length_eq_topOrdinal_obj p, length_eq_topOrdinal_obj q]
    omega
  · have h := EndpointPreserving.len_le_of_mono (intervalOrdinal.map α)
    rw [length_eq_intervalOrdinal_obj p, length_eq_intervalOrdinal_obj q]
    omega

/-- Epimorphisms in the walking adjunction cannot increase boundary path length. -/
theorem length_le_of_epi {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) [Epi α] :
    q.length ≤ p.length := by
  cases a <;> cases b
  · have h := _root_.AugmentedSimplexCategory.card_le_of_epi (plusOrdinal.map α)
    rw [length_eq_plusOrdinal_obj p, length_eq_plusOrdinal_obj q]
    omega
  · have h := BotPreserving.len_le_of_epi (botOrdinal.map α)
    rw [length_eq_botOrdinal_obj p, length_eq_botOrdinal_obj q]
    omega
  · have h := TopPreserving.len_le_of_epi (topOrdinal.map α)
    rw [length_eq_topOrdinal_obj p, length_eq_topOrdinal_obj q]
    omega
  · have h := EndpointPreserving.len_le_of_epi (intervalOrdinal.map α)
    rw [length_eq_intervalOrdinal_obj p, length_eq_intervalOrdinal_obj q]
    omega

/-- The generating unit is not an epimorphism. -/
theorem not_epi_unit : ¬ Epi unit := by
  intro h
  have hlen := length_le_of_epi unit
  simp only [length_comp, length_id, length_f, length_g] at hlen
  omega

/-- The generating counit is not a monomorphism. -/
theorem not_mono_counit : ¬ Mono counit := by
  intro h
  have hlen := length_le_of_mono counit
  simp only [length_comp, length_id, length_f, length_g] at hlen
  omega

private theorem plusOrdinal_obj_unit_src {a b k : ℕ} (h : a + b = k + 1) :
    plusOrdinal.obj (((f ≫ g).loopPow a ≫ 𝟙 plus) ≫ (f ≫ g).loopPow b) =
      inclusion.obj ⦋k⦌ := by
  rw [plusOrdinal_obj_eq, inclusion_obj, ← ofCard_succ]
  congr 1
  simp only [length_comp, length_id, length_fg_loopPow]
  omega

private theorem plusOrdinal_obj_unit_tgt {a b k : ℕ} (h : a + b = k + 1) :
    plusOrdinal.obj (((f ≫ g).loopPow a ≫ (f ≫ g)) ≫ (f ≫ g).loopPow b) =
      inclusion.obj ⦋k + 1⦌ := by
  rw [plusOrdinal_obj_eq, inclusion_obj, ← ofCard_succ]
  congr 1
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

private theorem botOrdinal_obj_unit_src (a b : ℕ) :
    botOrdinal.obj (((f ≫ g).loopPow a ≫ 𝟙 plus) ≫ ((f ≫ g).loopPow b ≫ f)) =
      BotPreserving.mk (a + b) := by
  rw [botOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_id, length_f, length_fg_loopPow]
  omega

private theorem botOrdinal_obj_unit_tgt (a b : ℕ) :
    botOrdinal.obj (((f ≫ g).loopPow a ≫ (f ≫ g)) ≫ ((f ≫ g).loopPow b ≫ f)) =
      BotPreserving.mk (a + b + 1) := by
  rw [botOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

private theorem intervalOrdinal_obj_unit_src (a b : ℕ) :
    intervalOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ 𝟙 plus) ≫ (f ≫ (g ≫ f).loopPow b)) =
      EndpointPreserving.mk (a + b + 1) := by
  rw [intervalOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_id, length_f, length_g, length_gf_loopPow]
  omega

private theorem intervalOrdinal_obj_unit_tgt (a b : ℕ) :
    intervalOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ (f ≫ g)) ≫ (f ≫ (g ≫ f).loopPow b)) =
      EndpointPreserving.mk (a + b + 2) := by
  rw [intervalOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_f, length_g, length_gf_loopPow]
  omega

private theorem plusOrdinal_obj_counit_src (a b : ℕ) :
    plusOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ (g ≫ f)) ≫ (g ≫ (f ≫ g).loopPow b)) =
      inclusion.obj ⦋a + b + 1⦌ := by
  rw [plusOrdinal_obj_eq, inclusion_obj, ← ofCard_succ]
  congr 1
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

private theorem plusOrdinal_obj_counit_tgt (a b : ℕ) :
    plusOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ 𝟙 minus) ≫ (g ≫ (f ≫ g).loopPow b)) =
      inclusion.obj ⦋a + b⦌ := by
  rw [plusOrdinal_obj_eq, inclusion_obj, ← ofCard_succ]
  congr 1
  simp only [length_comp, length_id, length_f, length_g, length_fg_loopPow]
  omega

private theorem botOrdinal_obj_counit_src (a b : ℕ) :
    botOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ (g ≫ f)) ≫ (g ≫ f).loopPow b) =
      BotPreserving.mk (a + b + 1) := by
  rw [botOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_f, length_g, length_fg_loopPow,
    length_gf_loopPow]
  omega

private theorem botOrdinal_obj_counit_tgt (a b : ℕ) :
    botOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b) =
      BotPreserving.mk (a + b) := by
  rw [botOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_id, length_f, length_fg_loopPow,
    length_gf_loopPow]
  omega

private theorem intervalOrdinal_obj_counit_src (a b : ℕ) :
    intervalOrdinal.obj (((g ≫ f).loopPow a ≫ (g ≫ f)) ≫ (g ≫ f).loopPow b) =
      EndpointPreserving.mk (a + b + 1) := by
  rw [intervalOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_f, length_g, length_gf_loopPow]
  omega

private theorem intervalOrdinal_obj_counit_tgt (a b : ℕ) :
    intervalOrdinal.obj (((g ≫ f).loopPow a ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b) =
      EndpointPreserving.mk (a + b) := by
  rw [intervalOrdinal_obj_eq]
  congr 1
  simp only [length_comp, length_id, length_gf_loopPow]
  omega

private theorem mono_of_unitGenerator_plus_plus (l r : plus ⟶ plus) :
    Mono ((l ◁ unit) ▷ r) := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (f ≫ g).loopPow a :=
    ⟨_, (fg_loopPow_length_div_two l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b :=
    ⟨_, (fg_loopPow_length_div_two r).symm⟩
  by_cases h0 : a + b = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    have hl0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero (f ≫ g)
    rw [hl0]
    have : Mono (WithInitial.starInitial.to (.of ⦋0⦌)) :=
      _root_.AugmentedSimplexCategory.mono_iff_injective.mpr fun x ↦ x.elim0
    exact plusOrdinal.mono_of_map_heq
      (by rw [Strict.comp_id, Strict.comp_id, plusOrdinal_obj_id])
      (by rw [Strict.id_comp, Strict.comp_id, ← Quiver.Path.loopPow_one (f ≫ g),
        plusOrdinal_obj_loopPow, ofCard_succ])
      plusOrdinal_map_unit_whiskered_zero
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have : Mono (inclusion.map (_root_.SimplexCategory.δ (n := k) ⟨b, by omega⟩)) :=
      (_root_.AugmentedSimplexCategory.mono_inclusion_map_iff _).mpr inferInstance
    exact plusOrdinal.mono_of_map_heq (plusOrdinal_obj_unit_src hk)
      (plusOrdinal_obj_unit_tgt hk) (plusOrdinal_map_unit_whiskered hk)

/-- Every doubly whiskered unit generator is a monomorphism. -/
theorem mono_of_unitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (h : UnitGenerator a b α) : Mono α := by
  rcases h with ⟨l, r⟩
  cases a with
  | plus =>
    cases b with
    | plus => exact mono_of_unitGenerator_plus_plus l r
    | minus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (f ≫ g).loopPow m :=
        ⟨_, (fg_loopPow_length_div_two l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = (f ≫ g).loopPow n ≫ f :=
        ⟨_, (loopPow_comp_f_botOrdinal_obj r).symm⟩
      have : Mono (BotPreserving.δ (n := m + n) ⟨n, by omega⟩) :=
        (BotPreserving.mono_iff_mono_hom _).mpr (by rw [BotPreserving.δ_hom]; infer_instance)
      exact botOrdinal.mono_of_map_heq (botOrdinal_obj_unit_src m n)
        (botOrdinal_obj_unit_tgt m n) (botOrdinal_map_unit_whiskered m n)
  | minus =>
    cases b with
    | plus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (g ≫ f).loopPow m ≫ g :=
        ⟨_, (loopPow_comp_g_topOrdinal_obj l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = (f ≫ g).loopPow n :=
        ⟨_, (fg_loopPow_length_div_two r).symm⟩
      have : Mono (TopPreserving.δ (n := m + n) ⟨n, by omega⟩) :=
        (TopPreserving.mono_iff_mono_hom _).mpr (by rw [TopPreserving.δ_hom]; infer_instance)
      exact topOrdinal.mono_of_map_heq (topOrdinal_obj_unit_whiskered_src m n)
        (topOrdinal_obj_unit_whiskered_tgt m n) (topOrdinal_map_unit_whiskered m n)
    | minus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (g ≫ f).loopPow m ≫ g :=
        ⟨_, (loopPow_comp_g_topOrdinal_obj l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = f ≫ (g ≫ f).loopPow n := ⟨_, eq_f_comp_gf_loopPow r⟩
      have : Mono (EndpointPreserving.δ (n := m + n) ⟨n, by omega⟩) :=
        (EndpointPreserving.mono_iff_mono_hom _).mpr
          (by rw [EndpointPreserving.δ_hom]; infer_instance)
      exact intervalOrdinal.mono_of_map_heq (intervalOrdinal_obj_unit_src m n)
        (intervalOrdinal_obj_unit_tgt m n) (intervalOrdinal_map_unit_whiskered m n)

/-- Every doubly whiskered counit generator is an epimorphism. -/
theorem epi_of_counitGenerator {a b : WalkingAdjunction} {p q : a ⟶ b} {α : p ⟶ q}
    (h : CounitGenerator a b α) : Epi α := by
  rcases h with ⟨l, r⟩
  cases a with
  | plus =>
    cases b with
    | plus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (f ≫ g).loopPow m ≫ f :=
        ⟨_, (loopPow_comp_f_botOrdinal_obj l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = g ≫ (f ≫ g).loopPow n := ⟨_, eq_g_comp_fg_loopPow r⟩
      have : Epi (inclusion.map (_root_.SimplexCategory.σ (n := m + n) ⟨n, by omega⟩)) :=
        (_root_.AugmentedSimplexCategory.epi_inclusion_map_iff _).mpr inferInstance
      exact plusOrdinal.epi_of_map_heq (plusOrdinal_obj_counit_src m n)
        (plusOrdinal_obj_counit_tgt m n) (plusOrdinal_map_counit_whiskered m n)
    | minus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (f ≫ g).loopPow m ≫ f :=
        ⟨_, (loopPow_comp_f_botOrdinal_obj l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = (g ≫ f).loopPow n :=
        ⟨_, (gf_loopPow_length_div_two r).symm⟩
      have : Epi (BotPreserving.σ (n := m + n) ⟨n, by omega⟩) :=
        (BotPreserving.epi_iff_epi_hom _).mpr (by rw [BotPreserving.σ_hom]; infer_instance)
      exact botOrdinal.epi_of_map_heq (botOrdinal_obj_counit_src m n)
        (botOrdinal_obj_counit_tgt m n) (botOrdinal_map_counit_whiskered m n)
  | minus =>
    cases b with
    | plus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (g ≫ f).loopPow m :=
        ⟨_, (gf_loopPow_length_div_two l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = (g ≫ f).loopPow n ≫ g :=
        ⟨_, (loopPow_comp_g_topOrdinal_obj r).symm⟩
      have : Epi (TopPreserving.σ (n := m + n) ⟨n, by omega⟩) :=
        (TopPreserving.epi_iff_epi_hom _).mpr (by rw [TopPreserving.σ_hom]; infer_instance)
      exact topOrdinal.epi_of_map_heq (topOrdinal_obj_counit_whiskered_src m n)
        (topOrdinal_obj_counit_whiskered_tgt m n) (topOrdinal_map_counit_whiskered m n)
    | minus =>
      obtain ⟨m, rfl⟩ : ∃ m, l = (g ≫ f).loopPow m :=
        ⟨_, (gf_loopPow_length_div_two l).symm⟩
      obtain ⟨n, rfl⟩ : ∃ n, r = (g ≫ f).loopPow n :=
        ⟨_, (gf_loopPow_length_div_two r).symm⟩
      have : Epi (EndpointPreserving.σ (n := m + n) ⟨n, by omega⟩) :=
        (EndpointPreserving.epi_iff_epi_hom _).mpr
          (by rw [EndpointPreserving.σ_hom]; infer_instance)
      exact intervalOrdinal.epi_of_map_heq (intervalOrdinal_obj_counit_src m n)
        (intervalOrdinal_obj_counit_tgt m n) (intervalOrdinal_map_counit_whiskered m n)

private theorem mem_unitGenerator_of_mono_plus_plus {p q : plus ⟶ plus} (α : p ⟶ q)
    [Mono α] : (UnitGenerator plus plus).multiplicativeClosure α := by
  have : Mono (plusOrdinal.map α) := plusOrdinal.map_mono α
  suffices hf : ((UnitGenerator plus plus).multiplicativeClosure.inverseImage
      (plusOrdinal ⋙ plusSimplex)) α by
    simpa only [plusOrdinal_comp_plusSimplex, MorphismProperty.inverseImage_id] using hf
  refine _root_.AugmentedSimplexCategory.mono_induction
    (motive := (UnitGenerator plus plus).multiplicativeClosure.inverseImage plusSimplex)
    ?_ (fun {n} i ↦ ?_) (plusOrdinal.map α)
  · exact MorphismProperty.map_of_heq_of_comp_eq_id _ plusOrdinal_comp_plusSimplex
      (.of _ (.unit (𝟙 plus) (𝟙 plus)))
      (by rw [Strict.comp_id, Strict.comp_id, plusOrdinal_obj_id])
      (by rw [Strict.id_comp, Strict.comp_id, ← Quiver.Path.loopPow_one (f ≫ g),
        plusOrdinal_obj_loopPow, ofCard_succ])
      plusOrdinal_map_unit_whiskered_zero
  · have hk : n + 1 - i.val + i.val = n + 1 := by omega
    exact MorphismProperty.map_of_heq_of_comp_eq_id _ plusOrdinal_comp_plusSimplex
      (.of _ (.unit _ _)) (plusOrdinal_obj_unit_src hk) (plusOrdinal_obj_unit_tgt hk)
      ((plusOrdinal_map_unit_whiskered hk).trans
        (Fin.heq_apply (fun {m} j ↦ inclusion.map (_root_.SimplexCategory.δ (n := m) j))
          rfl _ i rfl))

private theorem mem_unitGenerator_of_mono_plus_minus {p q : plus ⟶ minus} (α : p ⟶ q)
    [Mono α] : (UnitGenerator plus minus).multiplicativeClosure α := by
  have : Mono (botOrdinal.map α) := botOrdinal.map_mono α
  suffices hf : ((UnitGenerator plus minus).multiplicativeClosure.inverseImage
      (botOrdinal ⋙ botSimplex)) α by
    simpa only [botOrdinal_comp_botSimplex, MorphismProperty.inverseImage_id] using hf
  refine BotPreserving.mono_induction
    (motive := (UnitGenerator plus minus).multiplicativeClosure.inverseImage botSimplex)
    (fun {n} i ↦ ?_) (botOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ botOrdinal_comp_botSimplex
    (.of _ (.unit _ _))
    (by rw [botOrdinal_obj_unit_src, hk]) (by rw [botOrdinal_obj_unit_tgt, hk])
    ((botOrdinal_map_unit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ BotPreserving.δ (n := m) j) hk _ i rfl))

private theorem mem_unitGenerator_of_mono_minus_plus {p q : minus ⟶ plus} (α : p ⟶ q)
    [Mono α] : (UnitGenerator minus plus).multiplicativeClosure α := by
  have : Mono (topOrdinal.map α) := topOrdinal.map_mono α
  suffices hf : ((UnitGenerator minus plus).multiplicativeClosure.inverseImage
      (topOrdinal ⋙ topSimplex)) α by
    simpa only [topOrdinal_comp_topSimplex, MorphismProperty.inverseImage_id] using hf
  refine TopPreserving.mono_induction
    (motive := (UnitGenerator minus plus).multiplicativeClosure.inverseImage topSimplex)
    (fun {n} i ↦ ?_) (topOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ topOrdinal_comp_topSimplex
    (.of _ (.unit _ _))
    (by rw [topOrdinal_obj_unit_whiskered_src, hk]) (by rw [topOrdinal_obj_unit_whiskered_tgt, hk])
    ((topOrdinal_map_unit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ TopPreserving.δ (n := m) j) hk _ i rfl))

private theorem mem_unitGenerator_of_mono_minus_minus {p q : minus ⟶ minus} (α : p ⟶ q)
    [Mono α] : (UnitGenerator minus minus).multiplicativeClosure α := by
  have : Mono (intervalOrdinal.map α) := intervalOrdinal.map_mono α
  suffices hf : ((UnitGenerator minus minus).multiplicativeClosure.inverseImage
      (intervalOrdinal ⋙ intervalSimplex)) α by
    simpa only [intervalOrdinal_comp_intervalSimplex, MorphismProperty.inverseImage_id] using hf
  refine EndpointPreserving.mono_induction
    (motive := (UnitGenerator minus minus).multiplicativeClosure.inverseImage intervalSimplex)
    (fun {n} i ↦ ?_) (intervalOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ intervalOrdinal_comp_intervalSimplex
    (.of _ (.unit _ _))
    (by rw [intervalOrdinal_obj_unit_src, hk]) (by rw [intervalOrdinal_obj_unit_tgt, hk])
    ((intervalOrdinal_map_unit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ EndpointPreserving.δ (n := m) j) hk _ i rfl))

/-- A cell in the walking adjunction is a monomorphism precisely when it is a composite of
doubly whiskered unit generators. -/
theorem mono_iff_mem_unitGenerator_multiplicativeClosure
    {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    Mono α ↔ (UnitGenerator a b).multiplicativeClosure α := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · cases a <;> cases b
    · exact mem_unitGenerator_of_mono_plus_plus α
    · exact mem_unitGenerator_of_mono_plus_minus α
    · exact mem_unitGenerator_of_mono_minus_plus α
    · exact mem_unitGenerator_of_mono_minus_minus α
  · exact ((UnitGenerator a b).multiplicativeClosure_le_iff
      (MorphismProperty.monomorphisms (a ⟶ b))).mpr
      (fun _ _ _ hg ↦ mono_of_unitGenerator hg) _ h

private theorem mem_counitGenerator_of_epi_plus_plus {p q : plus ⟶ plus} (α : p ⟶ q)
    [Epi α] : (CounitGenerator plus plus).multiplicativeClosure α := by
  have : Epi (plusOrdinal.map α) := plusOrdinal.map_epi α
  suffices hf : ((CounitGenerator plus plus).multiplicativeClosure.inverseImage
      (plusOrdinal ⋙ plusSimplex)) α by
    simpa only [plusOrdinal_comp_plusSimplex, MorphismProperty.inverseImage_id] using hf
  refine _root_.AugmentedSimplexCategory.epi_induction
    (motive := (CounitGenerator plus plus).multiplicativeClosure.inverseImage plusSimplex)
    (fun {n} i ↦ ?_) (plusOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ plusOrdinal_comp_plusSimplex
    (.of _ (.counit _ _))
    (by rw [plusOrdinal_obj_counit_src, hk]) (by rw [plusOrdinal_obj_counit_tgt, hk])
    ((plusOrdinal_map_counit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ inclusion.map (_root_.SimplexCategory.σ (n := m) j))
        hk _ i rfl))

private theorem mem_counitGenerator_of_epi_plus_minus {p q : plus ⟶ minus} (α : p ⟶ q)
    [Epi α] : (CounitGenerator plus minus).multiplicativeClosure α := by
  have : Epi (botOrdinal.map α) := botOrdinal.map_epi α
  suffices hf : ((CounitGenerator plus minus).multiplicativeClosure.inverseImage
      (botOrdinal ⋙ botSimplex)) α by
    simpa only [botOrdinal_comp_botSimplex, MorphismProperty.inverseImage_id] using hf
  refine BotPreserving.epi_induction
    (motive := (CounitGenerator plus minus).multiplicativeClosure.inverseImage botSimplex)
    (fun {n} i ↦ ?_) (botOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ botOrdinal_comp_botSimplex
    (.of _ (.counit _ _))
    (by rw [botOrdinal_obj_counit_src, hk]) (by rw [botOrdinal_obj_counit_tgt, hk])
    ((botOrdinal_map_counit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ BotPreserving.σ (n := m) j) hk _ i rfl))

private theorem mem_counitGenerator_of_epi_minus_plus {p q : minus ⟶ plus} (α : p ⟶ q)
    [Epi α] : (CounitGenerator minus plus).multiplicativeClosure α := by
  have : Epi (topOrdinal.map α) := topOrdinal.map_epi α
  suffices hf : ((CounitGenerator minus plus).multiplicativeClosure.inverseImage
      (topOrdinal ⋙ topSimplex)) α by
    simpa only [topOrdinal_comp_topSimplex, MorphismProperty.inverseImage_id] using hf
  refine TopPreserving.epi_induction
    (motive := (CounitGenerator minus plus).multiplicativeClosure.inverseImage topSimplex)
    (fun {n} i ↦ ?_) (topOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ topOrdinal_comp_topSimplex
    (.of _ (.counit _ _))
    (by rw [topOrdinal_obj_counit_whiskered_src, hk])
    (by rw [topOrdinal_obj_counit_whiskered_tgt, hk])
    ((topOrdinal_map_counit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ TopPreserving.σ (n := m) j) hk _ i rfl))

private theorem mem_counitGenerator_of_epi_minus_minus {p q : minus ⟶ minus} (α : p ⟶ q)
    [Epi α] : (CounitGenerator minus minus).multiplicativeClosure α := by
  have : Epi (intervalOrdinal.map α) := intervalOrdinal.map_epi α
  suffices hf : ((CounitGenerator minus minus).multiplicativeClosure.inverseImage
      (intervalOrdinal ⋙ intervalSimplex)) α by
    simpa only [intervalOrdinal_comp_intervalSimplex, MorphismProperty.inverseImage_id] using hf
  refine EndpointPreserving.epi_induction
    (motive := (CounitGenerator minus minus).multiplicativeClosure.inverseImage intervalSimplex)
    (fun {n} i ↦ ?_) (intervalOrdinal.map α)
  have hk : n - i.val + i.val = n := by omega
  exact MorphismProperty.map_of_heq_of_comp_eq_id _ intervalOrdinal_comp_intervalSimplex
    (.of _ (.counit _ _))
    (by rw [intervalOrdinal_obj_counit_src, hk]) (by rw [intervalOrdinal_obj_counit_tgt, hk])
    ((intervalOrdinal_map_counit_whiskered (n - i.val) i.val).trans
      (Fin.heq_apply (fun {m} j ↦ EndpointPreserving.σ (n := m) j) hk _ i rfl))

/-- A cell in the walking adjunction is an epimorphism precisely when it is a composite of
doubly whiskered counit generators. -/
theorem epi_iff_mem_counitGenerator_multiplicativeClosure
    {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    Epi α ↔ (CounitGenerator a b).multiplicativeClosure α := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · cases a <;> cases b
    · exact mem_counitGenerator_of_epi_plus_plus α
    · exact mem_counitGenerator_of_epi_plus_minus α
    · exact mem_counitGenerator_of_epi_minus_plus α
    · exact mem_counitGenerator_of_epi_minus_minus α
  · exact ((CounitGenerator a b).multiplicativeClosure_le_iff
      (MorphismProperty.epimorphisms (a ⟶ b))).mpr
      (fun _ _ _ hg ↦ epi_of_counitGenerator hg) _ h

/-- **Normal-form existence**: every 2-cell in the walking adjunction factors as a composite of
doubly whiskered counits followed by a composite of doubly whiskered units. -/
theorem exists_normalForm {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    ∃ (r : a ⟶ b) (e : p ⟶ r) (m : r ⟶ q),
      (CounitGenerator a b).multiplicativeClosure e ∧
      (UnitGenerator a b).multiplicativeClosure m ∧
      e ≫ m = α := by
  obtain ⟨F⟩ := Limits.HasStrongEpiMonoFactorisations.has_fac α
  exact ⟨F.I, F.e, F.m,
    (epi_iff_mem_counitGenerator_multiplicativeClosure F.e).mp F.e_strong_epi.epi,
    (mono_iff_mem_unitGenerator_multiplicativeClosure F.m).mp F.m_mono, F.fac⟩

/-- Any two epi-mono factorizations of a 2-cell in the walking adjunction agree. -/
theorem epi_mono_factorization_unique {a b : WalkingAdjunction} {p q r₁ r₂ : a ⟶ b}
    {α : p ⟶ q} (e₁ : p ⟶ r₁) (m₁ : r₁ ⟶ q) [Epi e₁] [Mono m₁] (fac₁ : e₁ ≫ m₁ = α)
    (e₂ : p ⟶ r₂) (m₂ : r₂ ⟶ q) [Epi e₂] [Mono m₂] (fac₂ : e₂ ≫ m₂ = α) :
    ∃ h : r₁ = r₂, e₁ ≫ eqToHom h = e₂ ∧ m₁ = eqToHom h ≫ m₂ :=
  Limits.epi_mono_factorization_unique_of_skeletal (skeletal a b)
    (fun g _ ↦ eq_id_of_isIso g) e₁ m₁ fac₁ e₂ m₂ fac₂

/-- **Normal-form uniqueness**: any two normal-form factorizations of a 2-cell in the walking
adjunction into a composite of counits followed by a composite of units are equal. -/
theorem normalForm_unique {a b : WalkingAdjunction} {p q r₁ r₂ : a ⟶ b} {α : p ⟶ q}
    (e₁ : p ⟶ r₁) (m₁ : r₁ ⟶ q)
    (he₁ : (CounitGenerator a b).multiplicativeClosure e₁)
    (hm₁ : (UnitGenerator a b).multiplicativeClosure m₁) (fac₁ : e₁ ≫ m₁ = α)
    (e₂ : p ⟶ r₂) (m₂ : r₂ ⟶ q)
    (he₂ : (CounitGenerator a b).multiplicativeClosure e₂)
    (hm₂ : (UnitGenerator a b).multiplicativeClosure m₂) (fac₂ : e₂ ≫ m₂ = α) :
    ∃ h : r₁ = r₂, e₁ ≫ eqToHom h = e₂ ∧ m₁ = eqToHom h ≫ m₂ := by
  have := (epi_iff_mem_counitGenerator_multiplicativeClosure e₁).mpr he₁
  have := (mono_iff_mem_unitGenerator_multiplicativeClosure m₁).mpr hm₁
  have := (epi_iff_mem_counitGenerator_multiplicativeClosure e₂).mpr he₂
  have := (mono_iff_mem_unitGenerator_multiplicativeClosure m₂).mpr hm₂
  exact epi_mono_factorization_unique e₁ m₁ fac₁ e₂ m₂ fac₂

/-- Every endo-monomorphism in any hom-category of the walking adjunction is the identity. -/
theorem eq_id_of_mono {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [Mono α] :
    α = 𝟙 p := by
  cases a <;> cases b
  · exact plusOrdinal.eq_id_of_mono (fun g _ ↦ _root_.AugmentedSimplexCategory.eq_id_of_mono g) α
  · exact botOrdinal.eq_id_of_mono (fun g _ ↦ BotPreserving.eq_id_of_mono g) α
  · exact topOrdinal.eq_id_of_mono (fun g _ ↦ TopPreserving.eq_id_of_mono g) α
  · exact intervalOrdinal.eq_id_of_mono (fun g _ ↦ EndpointPreserving.eq_id_of_mono g) α

/-- Every endo-epimorphism in any hom-category of the walking adjunction is the identity. -/
theorem eq_id_of_epi {a b : WalkingAdjunction} {p : a ⟶ b} (α : p ⟶ p) [Epi α] :
    α = 𝟙 p := by
  cases a <;> cases b
  · exact plusOrdinal.eq_id_of_epi (fun g _ ↦ _root_.AugmentedSimplexCategory.eq_id_of_epi g) α
  · exact botOrdinal.eq_id_of_epi (fun g _ ↦ BotPreserving.eq_id_of_epi g) α
  · exact topOrdinal.eq_id_of_epi (fun g _ ↦ TopPreserving.eq_id_of_epi g) α
  · exact intervalOrdinal.eq_id_of_epi (fun g _ ↦ EndpointPreserving.eq_id_of_epi g) α

end TauCeti.WalkingAdjunction
