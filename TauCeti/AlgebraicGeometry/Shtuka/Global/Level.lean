/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Shtuka.Global.NoLeg
public import TauCeti.CategoryTheory.Aut.Torsor
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.CategoryTheory.Comma.Groupoid

/-!
# Level structures on global shtukas

Let `X` be a scheme over a finite field `k`, in the applications a smooth projective curve, and let
`i : N ⟶ X` be a morphism, in the applications the inclusion of a finite subscheme, the _level_. Let
`E = (E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m)` be a global shtuka of rank `n` over `S` whose legs avoid `N`. Then the
modifications are isomorphisms on `S × N`, and `E` restricts to a shtuka without legs on `N`. A
_full level structure_ on `E` along `N` is an isomorphism of this restriction with the trivial
shtuka. Equivalently, it is a family of trivializations `E_j|_{S × N} ≅ 𝒪^n`, for `0 ≤ j ≤ m`, that
are carried to each other by the modifications and are compatible with the isomorphism
`(Frob_S × id_X)^* E₀ ≅ E_m`. For a single bundle without Frobenius the corresponding notion is
`TauCeti.AlgebraicGeometry.vectorBundleLevelStack`.

Because of the Frobenius the group acting on level structures is small: over a connected `Spec Ω` it
is `GL_n(Γ(N, 𝒪_N))` and not `GL_n(Γ(Spec Ω × N, 𝒪))`. We prove that it acts simply transitively
on the level structures of a shtuka, and that level structures exist if `N` is finite over `k` and
`Ω` is a separably closed field. This is the statement on geometric points that forgetting the level
structure is a torsor under the finite group `GL_n(Γ(N, 𝒪_N))`.

## Main declarations

* `TauCeti.AlgebraicGeometry.LegsAvoid`: the condition that the legs avoid `N`, and
  `TauCeti.AlgebraicGeometry.legsAvoid_iff_disjoint`: for separated `X` it says that the images of
  the legs in `X` do not meet the image of `N`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.restrictLevel`: restriction of shtukas to `N`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure`: level structures, with
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.trivialization` and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.ofTrivialization` to pass to compatible
  trivializations and back;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.restrict`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.baseChange`: restriction to a smaller level
  and base change in `S`, which are functorial (`restrict_id`, `restrict_restrict`,
  `baseChange_id`, `baseChange_baseChange`), commute with each other (`restrict_baseChange`) and are
  natural in the shtuka (`restrict_mapIso_trans`, `baseChange_mapIso_trans`);
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.existsUnique_smul_eq`: over a connected
  `Spec Ω` the action of `GL_n(Γ(N, 𝒪_N))` is simply transitive, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.restrict_smul`: it is compatible with
  restriction to a smaller level, and by
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.baseChange_smul` with base change;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.nonempty`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.card_eq`: existence and number of level
  structures over a separably closed field;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.finite`: over a connected `Spec Ω` there
  are only finitely many level structures if `N` is finite over `k`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.WithLevel`: the groupoid of shtukas with level structure.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits Matrix

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist frobeniusTwistIso
  frobeniusTwistIso_hom_app_free_comp_pullbackFreeIso_hom pullbackFreeIso
  pullback_map_frobeniusTwistIso_hom_app_comp_pullbackCompIsoOfCommSq_hom_app)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {I : Type w} {I' : Type w'} [Fintype I] [Fintype I'] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f)} {N N' : Over (Spec (.of k))}

namespace GlobalShtuka

/-- The morphism `id_S × i : S × N ⟶ S × X` of a morphism `i : N ⟶ X` over `k`. It abbreviates
`Over.pullbackLeftMap S.hom i`, with target written as `pullback S.hom f`, so its projections are
computed by `Over.pullbackLeftMap_fst` and `Over.pullbackLeftMap_snd`. -/
abbrev levelMap (S : Over (Spec (.of k))) (i : N ⟶ Over.mk f) :
    pullback S.hom N.hom ⟶ pullback S.hom f :=
  Over.pullbackLeftMap S.hom i

/-- The morphisms `id_S × i` are compatible with composition. This is `Over.pullbackLeftMap_comp`
for a morphism `i'` which is equal to the composite. -/
lemma levelMap_comp {i : N ⟶ Over.mk f} {i' : N' ⟶ Over.mk f} {u : N' ⟶ N} (hu : u ≫ i = i') :
    levelMap S u ≫ levelMap S i = levelMap S i' := by
  rw [← hu, levelMap, levelMap, levelMap, Over.pullbackLeftMap_comp]

/-- The morphism `id_S × i` lies over `i`. -/
lemma levelMap_commSq (S : Over (Spec (.of k))) (i : N ⟶ Over.mk f) :
    CommSq (levelMap S i) (pullback.snd S.hom N.hom) (pullback.snd S.hom f) i.left :=
  ⟨Over.pullbackLeftMap_snd S.hom i⟩

/-- The morphisms `id × i` commute with base change along `ψ : S' ⟶ S`. -/
lemma levelMap_comp_baseChangeMap (i : N ⟶ Over.mk f) (ψ : S' ⟶ S) :
    levelMap S' i ≫ baseChangeMap f ψ = baseChangeMap N.hom ψ ≫ levelMap S i := by
  apply pullback.hom_ext <;> simp [levelMap, Over.pullbackLeftMap_def]

/-- The partial Frobenius endomorphisms `Frob_S × id` commute with `id_S × i`. -/
lemma partialFrobenius_comp_levelMap (ha : Nat.card k = p ^ a) (i : N ⟶ Over.mk f) :
    partialFrobenius (IsPullback.of_hasPullback S.hom N.hom).flip ha ≫ levelMap S i =
      levelMap S i ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha := by
  have h : levelMap S i = pullback.mapSnd S.hom f N.hom i.left (Over.w i) := by
    rw [levelMap, Over.pullbackLeftMap_def, pullback.mapSnd_def]
    -- The structure morphism of `Over.mk f` is `f` by definition.
    rfl
  rw [h, partialFrobenius_comp_mapSnd]

/-- `S × N` is mapped into an open `U` of `S × X` if and only if it is mapped into the preimage of
`U` under the partial Frobenius `Frob_S × id_X`. -/
theorem levelMap_preimage_partialFrobenius_preimage_eq_top_iff (ha : Nat.card k = p ^ a)
    (i : N ⟶ Over.mk f) {U : (Limits.pullback S.hom f).Opens} :
    levelMap S i ⁻¹ᵁ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ U = ⊤ ↔
      levelMap S i ⁻¹ᵁ U = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, ← partialFrobenius_comp_levelMap,
    Scheme.Hom.preimage_eq_top_iff_range_subset, Scheme.Hom.preimage_eq_top_iff_range_subset,
    Scheme.Hom.comp_base, TopCat.coe_comp, (Scheme.Hom.surjective _).range_comp]

end GlobalShtuka

section LegsAvoid

open GlobalShtuka (levelMap levelMap_comp levelMap_comp_baseChangeMap)

/-- The legs `x` **avoid** `i : N ⟶ X` if all the modifications of a shtuka with legs `x` are
defined on the image of `S × N` in `S × X`. For separated `X` this says that the images of the legs
in `X` do not meet the image of `N`, see `legsAvoid_iff_disjoint`. -/
def LegsAvoid (c : I → Fin m) (x : I → (S ⟶ Over.mk f)) (i : N ⟶ Over.mk f) : Prop :=
  ∀ j, levelMap S i ⁻¹ᵁ legsCompl c x j = ⊤

/-- The legs avoid `N` if and only if `S × N` is mapped into the open `legsCompl c x j` for every
block `j`. -/
lemma legsAvoid_iff {i : N ⟶ Over.mk f} :
    LegsAvoid c x i ↔ ∀ j, levelMap S i ⁻¹ᵁ legsCompl c x j = ⊤ := Iff.rfl

/-- Let `X` be separated over `k`. The legs avoid `N` if and only if the image of no leg in `X`
meets the image of `N`. In particular this does not depend on the partition of the legs. -/
theorem legsAvoid_iff_disjoint [IsSeparated f] {i : N ⟶ Over.mk f} :
    LegsAvoid c x i ↔ ∀ b, Disjoint (Set.range (x b).left) (Set.range i.left) := by
  simp only [legsAvoid_iff, Set.disjoint_left, ← top_le_iff, le_iff_mem_imp_mem]
  constructor
  · rintro h b _ ⟨s, rfl⟩ ⟨t, ht⟩
    -- The point `(s, t)` of `S ×_X N`, seen in `S × N`, is mapped to the graph of the leg `x b`.
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback s t ht.symm
    let l : pullback (x b).left i.left ⟶ pullback S.hom N.hom :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← Over.w (x b), ← Over.w i, ← pullback.condition_assoc])
    have hl : l ≫ levelMap S i = pullback.fst _ _ ≫ graphSection (x b) :=
      pullback.hom_ext (by simp [l, levelMap, Over.pullbackLeftMap_def])
        (by simp [l, levelMap, Over.pullbackLeftMap_def, pullback.condition])
    refine mem_legsCompl_iff.mp (h (c b) (x := l w) trivial) b rfl
      ⟨pullback.fst (x b).left i.left w, ?_⟩
    exact congr($hl.symm w)
  · rintro h j z -
    refine mem_legsCompl_iff.mpr fun b _ ⟨s, hs⟩ ↦ h b ⟨s, rfl⟩ ⟨pullback.snd S.hom N.hom z, ?_⟩
    have h₁ : pullback.snd S.hom f (levelMap S i z) = i.left (pullback.snd S.hom N.hom z) :=
      congr($(Over.pullbackLeftMap_snd S.hom i) z)
    rw [← h₁, ← hs]
    exact congr($(graphSection_snd (x b)) s)

/-- If the legs avoid `N`, they avoid every `N'` over `N`. -/
theorem LegsAvoid.comp {i : N ⟶ Over.mk f} (h : LegsAvoid c x i) (u : N' ⟶ N) :
    LegsAvoid c x (u ≫ i) := fun j ↦ by
  rw [← levelMap_comp rfl, Scheme.Hom.comp_preimage, legsAvoid_iff.mp h j,
    Scheme.Hom.preimage_top]

/-- If there are no legs, they avoid every `N`. -/
theorem LegsAvoid.of_isEmpty [IsEmpty I] (c : I → Fin m) (x : I → (S ⟶ Over.mk f))
    (i : N ⟶ Over.mk f) : LegsAvoid c x i := fun j ↦ by
  rw [legsCompl_eq_top x isEmptyElim, Scheme.Hom.preimage_top]

/-- If the legs `x` over `S` avoid `N`, so do their base changes along `ψ : S' ⟶ S`. -/
theorem LegsAvoid.baseChange {i : N ⟶ Over.mk f} (h : LegsAvoid c x i) (ψ : S' ⟶ S) :
    LegsAvoid c (fun b ↦ ψ ≫ x b) i := fun j ↦ by
  refine top_le_iff.mp (le_trans ?_
    ((levelMap S' i).preimage_mono (preimage_legsCompl_le_comp c ψ x j)))
  rw [← Scheme.Hom.comp_preimage, levelMap_comp_baseChangeMap, Scheme.Hom.comp_preimage,
    legsAvoid_iff.mp h j, Scheme.Hom.preimage_top]

end LegsAvoid

namespace GlobalShtuka

variable {i : N ⟶ Over.mk f}

variable (i) in
/-- **Restriction of a global shtuka to `N`.** If the legs avoid `i : N ⟶ X`, restricting the
bundles, the modifications and the Frobenius isomorphism to `S × N` gives a shtuka on `N` without
legs. -/
-- Exposed, since the types of the trivializations of a level structure are computed from the
-- bundles of the restriction.
@[expose]
def restrictLevel (h : LegsAvoid c x i) :
    GlobalShtuka ha c n x ⥤
      GlobalShtuka ha (PEmpty.elim : PEmpty.{1} → Fin m) n
        (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)) :=
  GlobalShtuka.pullback (levelMap S i) (partialFrobenius_comp_levelMap ha i)
    fun j ↦ le_top.trans (legsAvoid_iff.mp h j).ge

section

variable (h : LegsAvoid c x i)

@[simp] theorem restrictLevel_obj_chain (E : GlobalShtuka ha c n x) :
    ((restrictLevel i h).obj E).chain =
      (ModificationChain.pullback (levelMap S i)
        fun j ↦ le_top.trans (legsAvoid_iff.mp h j).ge).obj E.chain := (rfl)

@[simp] theorem restrictLevel_obj_frobeniusIso (E : GlobalShtuka ha c n x) :
    ((restrictLevel i h).obj E).frobeniusIso =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
          ⟨partialFrobenius_comp_levelMap ha i⟩).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (levelMap S i)).mapIso E.frobeniusIso :=
  pullback_obj_frobeniusIso _ _ _ E

@[simp] theorem restrictLevel_map_hom_hom {E F : GlobalShtuka ha c n x} (g : E ⟶ F) :
    ((restrictLevel i h).map g).hom.hom =
      (ModificationChain.pullback (levelMap S i)
        fun j ↦ le_top.trans (legsAvoid_iff.mp h j).ge).map g.hom.hom := (rfl)

end

-- In the declarations below `N` is also read as `Over.mk N.hom`, which is definitionally equal to
-- it, so that `u : N' ⟶ N` can take the place of `i : N ⟶ Over.mk f`.
/-- Restricting a shtuka to `N` and then to `N'`, for a morphism `u : N' ⟶ N` over `X`, is
restricting it to `N'`. -/
def restrictLevelComp (h : LegsAvoid c x i) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i')
    (h' : LegsAvoid c x i') :
    restrictLevel (ha := ha) (n := n) i h ⋙ restrictLevel (f := N.hom) u (.of_isEmpty _ _ _) ≅
      restrictLevel i' h' :=
  pullbackCompIsoOfEq _ (levelMap_comp hu) _

/-! On bundles, `restrictLevelComp` is the comparison of the pullback along `id_S × i'` with the
successive pullbacks along `id_S × i` and `id_S × u`. -/

@[simp] theorem restrictLevelComp_hom_app_hom_hom_app (h : LegsAvoid c x i) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c x i') (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) : ((restrictLevelComp h u hu h').hom.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp hu)).hom.app
        (E.chain.bundle j).obj :=
  pullbackCompIsoOfEq_hom_app_hom_hom_app _ _ _ E j

@[simp] theorem restrictLevelComp_inv_app_hom_hom_app (h : LegsAvoid c x i) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c x i') (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) : ((restrictLevelComp h u hu h').inv.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp hu)).inv.app
        (E.chain.bundle j).obj :=
  pullbackCompIsoOfEq_inv_app_hom_hom_app _ _ _ E j

/-- Restriction of shtukas to `N` commutes with base change along `ψ : S' ⟶ S`. -/
def baseChangeRestrictLevel (h : LegsAvoid c x i) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) :
    baseChange (ha := ha) (n := n) ψ hx ⋙ restrictLevel i h' ≅
      restrictLevel i h ⋙ baseChange (f := N.hom) ψ fun j ↦ le_top.trans_eq (by
        rw [legsCompl_eq_top _ isEmptyElim, Scheme.Hom.preimage_top]) :=
  pullbackCompIsoOfEq _ (levelMap_comp_baseChangeMap i ψ) _ ≪≫ (pullbackCompIsoOfEq _ rfl _).symm

/-! On bundles, `baseChangeRestrictLevel` is the comparison of pullbacks around the square
`levelMap_comp_baseChangeMap`. -/

@[simp] theorem baseChangeRestrictLevel_hom_app_hom_hom_app (h : LegsAvoid c x i) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    ((baseChangeRestrictLevel h ψ hx h').hom.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨levelMap_comp_baseChangeMap i ψ⟩).hom.app
        (E.chain.bundle j).obj := by
  rw [FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_eq]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congr($(pullbackCompIsoOfEq_hom_app_hom_hom_app _ _ _ E j) ≫
    $(pullbackCompIsoOfEq_inv_app_hom_hom_app _ _ _ E j))

@[simp] theorem baseChangeRestrictLevel_inv_app_hom_hom_app (h : LegsAvoid c x i) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (E : GlobalShtuka ha c n x) (j : Fin (m + 1)) :
    ((baseChangeRestrictLevel h ψ hx h').inv.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨levelMap_comp_baseChangeMap i ψ⟩).inv.app
        (E.chain.bundle j).obj := by
  rw [FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_eq]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congr($(pullbackCompIsoOfEq_hom_app_hom_hom_app _ _ _ E j) ≫
    $(pullbackCompIsoOfEq_inv_app_hom_hom_app _ _ _ E j))

/-- A **full level structure** along `i : N ⟶ X` on a global shtuka `E` whose legs avoid `N`: an
isomorphism of the restriction of `E` to `S × N` with the trivial shtuka. An isomorphism `e : E ≅ F`
carries the level structure `φ` of `F` to `(restrictLevel i h).mapIso e ≪≫ φ`. -/
abbrev LevelStructure (h : LegsAvoid c x i) (E : GlobalShtuka ha c n x) :=
  (restrictLevel i h).obj E ≅ trivial ha (PEmpty.elim : PEmpty.{1} → Fin m) n
    (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom))

namespace LevelStructure

variable {h : LegsAvoid c x i} {E : GlobalShtuka ha c n x}

/-- The trivialization of the restriction to `S × N` of the `j`-th bundle of a shtuka with a level
structure. -/
def trivialization (φ : LevelStructure h E) (j : Fin (m + 1)) :
    (FiniteLocallyFreeSheaf.pullback (levelMap S i)).obj (E.chain.bundle j).obj ≅
      FiniteLocallyFreeSheaf.free (pullback S.hom N.hom) (ULift.{u} (Fin n)) :=
  (forget _ _ _ _ ⋙ ModificationChain.bundleFunctor n _ j ⋙
    FixedRank.toFiniteLocallyFree _ n).mapIso φ

-- `(trivialization φ j).hom` and `(trivialization φ j).inv` are the `simp` normal forms, in which
-- the restriction, the base change and the group action on level structures are computed below. So
-- the next two lemmas are not `simp` lemmas.
theorem trivialization_hom (φ : LevelStructure h E) (j : Fin (m + 1)) :
    (trivialization φ j).hom = φ.hom.hom.hom.app j := (rfl)

theorem trivialization_inv (φ : LevelStructure h E) (j : Fin (m + 1)) :
    (trivialization φ j).inv = φ.inv.hom.hom.app j := (rfl)

/-- The trivializations of a level structure are carried to each other by the modifications, which
are defined on all of `S × N`. -/
theorem modification_hom_comp_trivialization (φ : LevelStructure h E) (j : Fin m) :
    (((restrictLevel i h).obj E).chain.modification j).hom ≫
        (FiniteLocallyFreeSheaf.pullback (legsCompl _ _ j).ι).map (trivialization φ j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback (legsCompl _ _ j).ι).map
        (trivialization φ j.castSucc).hom := by
  rw [trivialization_hom, trivialization_hom]
  -- The bundles of the trivial chain are `𝒪^n`, and those of the restriction to `N` are the
  -- pulled-back bundles, by definition.
  exact (φ.hom.hom.hom.comm j).trans
    ((congrArg (_ ≫ ·) (ModificationChain.trivial_modification_hom j)).trans (Category.comp_id _))

/-- The trivializations of a level structure are compatible with the Frobenius isomorphism. On the
left the Frobenius isomorphism of `E` is restricted to `S × N`; on the right the trivialization of
the first bundle is pulled back along `Frob_S × id_N`. -/
theorem frobeniusIso_hom_comp_trivialization (φ : LevelStructure h E) :
    ((restrictLevel i h).obj E).frobeniusIso.hom ≫ (trivialization φ (Fin.last m)).hom =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom N.hom).flip ha)).map
          (trivialization φ 0).hom ≫ (pullbackFreeIso _ _).hom := by
  have hφ := frobeniusIso_hom_app_last φ.hom
  rw [trivial_frobeniusIso] at hφ
  rw [trivialization_hom, trivialization_hom]
  -- As in `modification_hom_comp_trivialization`, the bundles agree by definition.
  exact hφ

/-- The trivializations of a level structure are carried to each other by the modifications, seen
as isomorphisms of bundles on `S × N`. -/
@[reassoc]
theorem globalModification_hom_comp_trivialization (φ : LevelStructure h E) (j : Fin m) :
    (((restrictLevel i h).obj E).chain.globalModification j (legsCompl_eq_top _ isEmptyElim)).hom ≫
        (trivialization φ j.succ).hom = (trivialization φ j.castSucc).hom :=
  (ModificationChain.globalModification_hom_comp_eq_iff _ _ _).2
    (modification_hom_comp_trivialization φ j)

/-- **A level structure is a compatible family of trivializations.** Trivializations of the
restrictions to `S × N` of all the bundles of a shtuka that are carried to each other by the
modifications and are compatible with the Frobenius isomorphism define a level structure. -/
def ofTrivialization
    (e : ∀ j, (FiniteLocallyFreeSheaf.pullback (levelMap S i)).obj (E.chain.bundle j).obj ≅
      FiniteLocallyFreeSheaf.free (pullback S.hom N.hom) (ULift.{u} (Fin n)))
    (he : ∀ j, (((restrictLevel i h).obj E).chain.modification j).hom ≫
        (FiniteLocallyFreeSheaf.pullback (legsCompl _ _ j).ι).map (e j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback (legsCompl _ _ j).ι).map (e j.castSucc).hom)
    (hF : ((restrictLevel i h).obj E).frobeniusIso.hom ≫ (e (Fin.last m)).hom =
      (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom N.hom).flip ha)).map (e 0).hom ≫
          (pullbackFreeIso _ _).hom) : LevelStructure h E :=
  isoTrivialMk e he hF

@[simp] theorem trivialization_ofTrivialization (e) (he) (hF) (j : Fin (m + 1)) :
    trivialization (ofTrivialization (h := h) (E := E) e he hF) j = e j :=
  Iso.ext ((trivialization_hom _ j).trans
    (isoTrivialMk_hom_hom_hom_app (E := (restrictLevel i h).obj E) e he hF j))

/-- A level structure is determined by the trivialization of any one of the bundles. -/
theorem ext_of_trivialization {φ ψ : LevelStructure h E} (j : Fin (m + 1))
    (hj : trivialization φ j = trivialization ψ j) : φ = ψ :=
  Iso.ext <| (forget _ _ _ _).map_injective <| ModificationChain.hom_ext_of_app
    (fun _ ↦ inferInstance) j <|
      (trivialization_hom φ j).symm.trans <| congr(($hj).hom).trans (trivialization_hom ψ j)

/-- A level structure is recovered from its trivializations. -/
@[simp] theorem ofTrivialization_trivialization (φ : LevelStructure h E) :
    ofTrivialization (trivialization φ) (modification_hom_comp_trivialization φ)
      (frobeniusIso_hom_comp_trivialization φ) = φ :=
  ext_of_trivialization 0 (trivialization_ofTrivialization _ _ _ 0)

/-- The trivializations of the level structure of `E` obtained from a level structure `φ` of `F` and
an isomorphism `e : E ≅ F` are the restrictions of `e` to `S × N` followed by the trivializations of
`φ`. -/
@[simp] theorem trivialization_mapIso_trans_hom {F : GlobalShtuka ha c n x} (e : E ≅ F)
    (φ : LevelStructure h F) (j : Fin (m + 1)) :
    (trivialization (E := E) ((restrictLevel i h).mapIso e ≪≫ φ) j).hom =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (e.hom.hom.hom.app j) ≫
        (trivialization φ j).hom := by
  rw [trivialization_hom, trivialization_hom]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congrArg (· ≫ _) (ModificationChain.pullback_map_app _ _ _ j)

/-- The inverse form of `trivialization_mapIso_trans_hom`. -/
@[simp] theorem trivialization_mapIso_trans_inv {F : GlobalShtuka ha c n x} (e : E ≅ F)
    (φ : LevelStructure h F) (j : Fin (m + 1)) :
    (trivialization (E := E) ((restrictLevel i h).mapIso e ≪≫ φ) j).inv =
      (trivialization φ j).inv ≫
        (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (e.inv.hom.hom.app j) := by
  rw [trivialization_inv, trivialization_inv]
  -- As in `trivialization_mapIso_trans_hom`.
  exact congrArg (_ ≫ ·) (ModificationChain.pullback_map_app _ _ _ j)

/-- The restriction of a level structure along `N` to `N'`, for a morphism `u : N' ⟶ N` over `X`,
for instance for closed subschemes `N' ⊆ N` of `X`. -/
def restrict (φ : LevelStructure h E) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i')
    (h' : LegsAvoid c x i') : LevelStructure h' E :=
  ((restrictLevelComp h u hu h').app E).symm ≪≫
    (restrictLevel (f := N.hom) u (.of_isEmpty _ _ _)).mapIso φ ≪≫ pullbackTrivialIso _ _ _

/-- The trivializations of the restriction of a level structure to `N'` are the pullbacks of its
trivializations. -/
@[simp] theorem trivialization_restrict_hom (φ : LevelStructure h E) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c x i') (j : Fin (m + 1)) :
    (trivialization (φ.restrict u hu h') j).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp hu)).inv.app
          (E.chain.bundle j).obj ≫
        (FiniteLocallyFreeSheaf.pullback (levelMap S u)).map (trivialization φ j).hom ≫
          (pullbackFreeIso (levelMap S u) _).hom := by
  rw [trivialization_hom, trivialization_hom]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congrArg₂ (· ≫ ·) (restrictLevelComp_inv_app_hom_hom_app h u hu h' E j)
    (congrArg (_ ≫ ·) (pullbackTrivialIso_hom_hom_hom_app _ _ _ j))

/-- The inverse form of `trivialization_restrict_hom`. -/
@[simp] theorem trivialization_restrict_inv (φ : LevelStructure h E) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c x i') (j : Fin (m + 1)) :
    (trivialization (φ.restrict u hu h') j).inv =
      (pullbackFreeIso (levelMap S u) _).inv ≫
        (FiniteLocallyFreeSheaf.pullback (levelMap S u)).map (trivialization φ j).inv ≫
          (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp hu)).hom.app
            (E.chain.bundle j).obj :=
  (congrArg Iso.inv (Iso.ext
    (β := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp hu)).symm.app
        (E.chain.bundle j).obj ≪≫
      (FiniteLocallyFreeSheaf.pullback (levelMap S u)).mapIso (trivialization φ j) ≪≫
        pullbackFreeIso _ _)
    (trivialization_restrict_hom φ u hu h' j))).trans (by simp)

/-- The base change along `ψ : S' ⟶ S` of a level structure. -/
def baseChange (φ : LevelStructure h E) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) : LevelStructure h' ((GlobalShtuka.baseChange ψ hx).obj E) :=
  ((baseChangeRestrictLevel h ψ hx h').app E) ≪≫
    (GlobalShtuka.baseChange (f := N.hom) ψ _).mapIso φ ≪≫ pullbackTrivialIso _ _ _

/-- The trivializations of the base change of a level structure are the pullbacks of its
trivializations. -/
@[simp] theorem trivialization_baseChange_hom (φ : LevelStructure h E) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (j : Fin (m + 1)) :
    (trivialization (φ.baseChange ψ hx h') j).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨levelMap_comp_baseChangeMap i ψ⟩).hom.app
          (E.chain.bundle j).obj ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap N.hom ψ)).map (trivialization φ j).hom ≫
          (pullbackFreeIso (baseChangeMap N.hom ψ) _).hom := by
  rw [trivialization_hom, trivialization_hom]
  -- As in `trivialization_restrict_hom`, components are compared factor by factor.
  exact congrArg₂ (· ≫ ·) (baseChangeRestrictLevel_hom_app_hom_hom_app h ψ hx h' E j)
    (congrArg (_ ≫ ·) (pullbackTrivialIso_hom_hom_hom_app _ _ _ j))

/-- The inverse form of `trivialization_baseChange_hom`. -/
@[simp] theorem trivialization_baseChange_inv (φ : LevelStructure h E) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (j : Fin (m + 1)) :
    (trivialization (φ.baseChange ψ hx h') j).inv =
      (pullbackFreeIso (baseChangeMap N.hom ψ) _).inv ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap N.hom ψ)).map (trivialization φ j).inv ≫
          (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
            ⟨levelMap_comp_baseChangeMap i ψ⟩).inv.app (E.chain.bundle j).obj :=
  (congrArg Iso.inv (Iso.ext
    (β := (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
        ⟨levelMap_comp_baseChangeMap i ψ⟩).app (E.chain.bundle j).obj ≪≫
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap N.hom ψ)).mapIso (trivialization φ j) ≪≫
        pullbackFreeIso _ _)
    (trivialization_baseChange_hom φ ψ hx h' j))).trans (by simp)

/-- Under the isomorphism `E_m ≅ E₀^τ ≅ Frob_S^* E₀`, the trivialization of the last bundle `E_m` of
a shtuka is the trivialization of `Frob_S^* E₀` for the base change of the level structure along the
`q`-power Frobenius of `S`. -/
theorem pullback_map_frobeniusIso_inv_comp_trivialization_baseChange
    {x' : I' → (S ⟶ Over.mk f)} (φ : LevelStructure h E)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ
      legsCompl c x j) (h' : LegsAvoid c' x' i) :
    (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (E.frobeniusIso.inv ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 0).obj) ≫
      (trivialization (φ.baseChange (qPowerFrobeniusOver k a ha S) hx h') 0).hom =
        (trivialization φ (Fin.last m)).hom := by
  have h₀ := frobeniusIso_hom_comp_trivialization φ
  rw [restrictLevel_obj_frobeniusIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h₀
  have h₁ := pullback_map_frobeniusTwistIso_hom_app_comp_pullbackCompIsoOfCommSq_hom_app
    (partialFrobenius_comp_levelMap (S := S) ha i) (E.chain.bundle 0).obj
  have h₂ := (frobeniusTwistIso N.hom S ha).hom.naturality (trivialization φ 0).hom
  have h₃ := frobeniusTwistIso_hom_app_free_comp_pullbackFreeIso_hom
    (f := N.hom) (S := S) (ha := ha) (ULift.{u} (Fin n))
  rw [trivialization_baseChange_hom, Functor.map_comp, Category.assoc, reassoc_of% h₁]
  -- This is `h₀` up to associativity. The composites in `h₀` are typed by the bundles of
  -- `(restrictLevel i h).obj E`, which are the pulled-back bundles only by unfolding
  -- `restrictLevel`, so `rw [Category.assoc]` does not apply.
  have h₄ : (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
        ⟨partialFrobenius_comp_levelMap ha i⟩).hom.app (E.chain.bundle 0).obj ≫
          (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map E.frobeniusIso.hom ≫
            (trivialization φ (Fin.last m)).hom =
      (frobeniusTwist N.hom S ha).map (trivialization φ 0).hom ≫ (pullbackFreeIso _ _).hom :=
    (Category.assoc _ _ _).symm.trans h₀
  -- Naturality of `frobeniusTwistIso` moves the trivialization to the Frobenius twist, where `h₄`
  -- applies.
  have h₅ := ((reassoc_of% h₂.symm) (pullbackFreeIso _ _).hom).trans (congrArg (_ ≫ ·) h₃)
  refine (congrArg (_ ≫ _ ≫ ·) (h₅.trans h₄.symm)).trans ?_
  rw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

/-- Restriction to `N'` commutes with transporting a level structure along an isomorphism of
shtukas. -/
@[simp] theorem restrict_mapIso_trans {F : GlobalShtuka ha c n x} (e : E ≅ F)
    (φ : LevelStructure h F) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i')
    (h' : LegsAvoid c x i') :
    restrict (E := E) ((restrictLevel i h).mapIso e ≪≫ φ) u hu h' =
      (restrictLevel i' h').mapIso e ≪≫ φ.restrict u hu h' := by
  have hn := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp (S := S) hu)).inv.naturality
    (e.hom.hom.hom.app 0)
  simp only [Functor.comp_map] at hn
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_restrict_hom, trivialization_mapIso_trans_hom, Functor.map_comp,
    Category.assoc, reassoc_of% hn]

/-- Base change commutes with transporting a level structure along an isomorphism of shtukas. -/
@[simp] theorem baseChange_mapIso_trans {F : GlobalShtuka ha c n x} (e : E ≅ F)
    (φ : LevelStructure h F) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) :
    baseChange (E := E) ((restrictLevel i h).mapIso e ≪≫ φ) ψ hx h' =
      (restrictLevel i h').mapIso ((GlobalShtuka.baseChange ψ hx).mapIso e) ≪≫
        φ.baseChange ψ hx h' := by
  have hn := (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
    ⟨levelMap_comp_baseChangeMap i ψ⟩).hom.naturality (e.hom.hom.hom.app 0)
  simp only [Functor.comp_map] at hn
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_baseChange_hom, trivialization_mapIso_trans_hom, Functor.map_comp,
    Category.assoc, Functor.mapIso_hom, baseChange_map_hom_hom, ModificationChain.pullback_map_app]
  -- The bundles of a base change are pulled-back bundles by definition.
  exact (reassoc_of% hn.symm) _

/-- Restricting a level structure to `N'` and then to `N''` is restricting it to `N''`. -/
@[simp] theorem restrict_restrict (φ : LevelStructure h E) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f}
    (hu : u ≫ i = i') (h' : LegsAvoid c x i') {N'' : Over (Spec (.of k))} (v : N'' ⟶ N')
    {i'' : N'' ⟶ Over.mk f} (hv : v ≫ i' = i'') (h'' : LegsAvoid c x i'') :
    (φ.restrict u hu h').restrict v hv h'' =
      φ.restrict (v ≫ u) (by rw [Category.assoc, hu, hv]) h'' := by
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_restrict_hom]
  exact FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_inv_app_comp_map_comp_pullbackFreeIso_hom
    (levelMap_comp (f := N.hom) rfl) _ _ _ _

/-- Restricting a level structure along the identity of `N` does not change it. -/
@[simp] theorem restrict_id (φ : LevelStructure h E) (hi : 𝟙 N ≫ i = i) :
    φ.restrict (𝟙 N) hi h = φ := by
  -- Restriction along `𝟙 N` is idempotent, and it is injective, since `id_S × 𝟙 N` is an
  -- isomorphism.
  have : IsIso (levelMap (f := N.hom) S (𝟙 N)) := by
    rw [levelMap, Over.pullbackLeftMap_id]
    infer_instance
  have hφ : (φ.restrict (𝟙 N) hi h).restrict (𝟙 N) hi h = φ.restrict (𝟙 N) hi h := by
    simp only [restrict_restrict, Category.comp_id]
  have h₀ := (trivialization_restrict_hom _ (𝟙 N) hi h 0).symm.trans
    (congr((trivialization $hφ 0).hom).trans (trivialization_restrict_hom φ (𝟙 N) hi h 0))
  rw [cancel_epi, cancel_mono] at h₀
  exact ext_of_trivialization 0 (Iso.ext (Functor.map_injective _ h₀))

/-- Restriction of level structures to a smaller level commutes with base change in `S`. -/
theorem restrict_baseChange (φ : LevelStructure h E) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i')
    (h₁ : LegsAvoid c' x' i') (h₂ : LegsAvoid c x i') :
    (φ.baseChange ψ hx h').restrict u hu h₁ = (φ.restrict u hu h₂).baseChange ψ hx h₁ := by
  have h₀ :=
    FiniteLocallyFreeSheaf.pullback_map_pullbackCompIsoOfCommSq_comp_pullbackFreeIso_hom_of_comp_eq
      ⟨levelMap_comp_baseChangeMap i ψ⟩ ⟨levelMap_comp_baseChangeMap i' ψ⟩
      ⟨levelMap_comp_baseChangeMap (f := N.hom) u ψ⟩ (levelMap_comp hu) (levelMap_comp hu)
      (trivialization φ 0).hom
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_restrict_hom, trivialization_baseChange_hom]
  -- The bundles of a base change are pulled-back bundles by definition.
  exact h₀

/-- The base change of a level structure along the identity of `S`, with the same legs, is the given
level structure, transported along the isomorphism `baseChangeId` of the underlying shtukas. -/
@[simp] theorem baseChange_id (φ : LevelStructure h E)
    (hx : ∀ j, legsCompl c x j ≤ baseChangeMap f (𝟙 S) ⁻¹ᵁ legsCompl c x j) :
    φ.baseChange (𝟙 S) hx h =
      (restrictLevel i h).mapIso
        ((baseChangeId fun _ ↦ le_rfl).app E ≪≫ restrictRefl.app E) ≪≫ φ := by
  have hn := (FiniteLocallyFreeSheaf.pullbackIsoIdOfEq (baseChangeMap_id N.hom S)).hom.naturality
    (trivialization φ 0).hom
  have hsq := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_of_eq_id
    (baseChangeMap_id N.hom S) (baseChangeMap_id f S) ⟨levelMap_comp_baseChangeMap i (𝟙 S)⟩
    (E.chain.bundle 0).obj
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  have hc : ((baseChangeId (c' := c) (y := x) fun _ ↦ le_rfl).app E ≪≫
        restrictRefl.app E).hom.hom.hom.app 0 =
      (FiniteLocallyFreeSheaf.pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app
        (E.chain.bundle 0).obj :=
    (congrArg₂ (· ≫ ·)
      ((congrArg (ModificationChain.Hom.app · 0) (baseChangeId_hom_app_hom_hom _ E)).trans
        (ModificationChain.pullbackIsoRestrictOfEq_hom_app_app _ _ E.chain 0))
      ((congrArg (ModificationChain.Hom.app · 0) (restrictRefl_hom_app_hom_hom E)).trans
        (ModificationChain.restrictRefl_hom_app_app E.chain 0))).trans (Category.comp_id _)
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_baseChange_hom, trivialization_mapIso_trans_hom, hc]
  rw [← FiniteLocallyFreeSheaf.pullbackIsoIdOfEq_hom_app_free (baseChangeMap_id N.hom S), hn,
    reassoc_of% hsq]
  -- The two sides differ by applications of the identity functor.
  rfl

/-- The base change of a level structure along `ψ` and then along `ψ'` is its base change along
`ψ' ≫ ψ`, transported along the isomorphism `baseChangeComp` of the underlying shtukas. -/
@[simp] theorem baseChange_baseChange {S'' : Over (Spec (.of k))} {I'' : Type*} [Fintype I'']
    {c'' : I'' → Fin m} {x'' : I'' → (S'' ⟶ Over.mk f)}
    (φ : LevelStructure h E) (ψ : S' ⟶ S)
    (hx : ∀ j, legsCompl c' x' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (h' : LegsAvoid c' x' i) (ψ' : S'' ⟶ S')
    (hx' : ∀ j, legsCompl c'' x'' j ≤ baseChangeMap f ψ' ⁻¹ᵁ legsCompl c' x' j)
    (h'' : LegsAvoid c'' x'' i) :
    (φ.baseChange ψ hx h').baseChange ψ' hx' h'' =
      (restrictLevel i h'').mapIso ((baseChangeComp ψ' ψ hx hx').app E) ≪≫
        φ.baseChange (ψ' ≫ ψ) (fun j ↦
          ((hx' j).trans ((baseChangeMap f ψ').preimage_mono (hx j))).trans_eq
            (by rw [baseChangeMap_comp, Scheme.Hom.comp_preimage])) h'' := by
  have h₀ := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_comp_map_of_comp_eq
    (baseChangeMap_comp N.hom ψ' ψ).symm (baseChangeMap_comp f ψ' ψ).symm
    ⟨levelMap_comp_baseChangeMap i ψ'⟩ ⟨levelMap_comp_baseChangeMap i ψ⟩
    ⟨levelMap_comp_baseChangeMap i (ψ' ≫ ψ)⟩ (trivialization φ 0).hom
  replace h₀ := congr($h₀ ≫ (pullbackFreeIso (baseChangeMap N.hom (ψ' ≫ ψ)) _).hom)
  simp only [Category.assoc,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom] at h₀
  rw [← Functor.map_comp_assoc, Category.assoc] at h₀
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_baseChange_hom, trivialization_mapIso_trans_hom, Iso.app_hom,
    baseChangeComp_hom_app_hom_hom, ModificationChain.pullbackCompIsoOfEq_hom_app_app]
  -- The bundles of a base change are pulled-back bundles by definition.
  exact h₀

section Spec

variable {Ω : Type u} [CommRing Ω] [Algebra k Ω]
  {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)} {h : LegsAvoid c y i}
  {E : GlobalShtuka ha c n y}

section Connected

variable [ConnectedSpace (PrimeSpectrum Ω)]

variable (m ha n N Ω) in
/-- For a `k`-algebra `Ω` with connected spectrum, the group acting on level structures along `N`
over `Spec Ω` is `GL_n(Γ(N, 𝒪_N))`. -/
abbrev levelGroupMulEquiv : GL (Fin n) Γ(N.left, ⊤) ≃* Aut (trivial ha
    (PEmpty.elim : PEmpty.{1} → Fin m) n
      (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk N.hom))) :=
  generalLinearGroupMulEquivAutTrivial (f := N.hom) fun _ ↦ inferInstance

/-- **Simple transitivity.** Let `Ω` be a `k`-algebra with connected spectrum. The group
`GL_n(Γ(N, 𝒪_N))` acts simply transitively on the level structures along `N` of a shtuka over
`Spec Ω`. -/
theorem existsUnique_smul_eq (φ ψ : LevelStructure h E) :
    ∃! A : GL (Fin n) Γ(N.left, ⊤), levelGroupMulEquiv m ha n N Ω A • φ = ψ :=
  ((levelGroupMulEquiv m ha n N Ω).bijective.existsUnique_iff (p := fun σ ↦ σ • φ = ψ)).mp
    (Iso.existsUnique_smul_eq φ ψ)

/-- A matrix `A` of functions on `N` acts on the trivializations of a level structure by composition
with the pullback of `A` to `Spec Ω × N`. -/
@[simp] theorem trivialization_smul_hom (A : GL (Fin n) Γ(N.left, ⊤)) (φ : LevelStructure h E)
    (j : Fin (m + 1)) :
    (trivialization (levelGroupMulEquiv m ha n N Ω A • φ) j).hom = (trivialization φ j).hom ≫
      FiniteLocallyFreeSheaf.freeMatrixHom
        ((A.val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop).submatrix
          ULift.down ULift.down) := by
  rw [trivialization_hom, trivialization_hom, Aut.smul_iso_hom]
  -- Components of a composite of morphisms of shtukas are composites of components, by definition.
  exact congrArg (_ ≫ ·) (generalLinearGroupMulEquivAutTrivial_apply_asIso_hom_hom_hom_app _ A j)

/-- The inverse form of `trivialization_smul_hom`. -/
@[simp] theorem trivialization_smul_inv (A : GL (Fin n) Γ(N.left, ⊤)) (φ : LevelStructure h E)
    (j : Fin (m + 1)) :
    (trivialization (levelGroupMulEquiv m ha n N Ω A • φ) j).inv =
      FiniteLocallyFreeSheaf.freeMatrixHom
        (((A⁻¹).val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop).submatrix
          ULift.down ULift.down) ≫ (trivialization φ j).inv := by
  rw [trivialization_inv, trivialization_inv, Aut.smul_iso_inv]
  -- As in `trivialization_smul_hom`.
  exact congrArg (· ≫ _) (generalLinearGroupMulEquivAutTrivial_apply_asIso_inv_hom_hom_app _ A j)

/-- Restriction of level structures along `u : N' ⟶ N` is equivariant for the map
`GL_n(Γ(N, 𝒪_N)) → GL_n(Γ(N', 𝒪_{N'}))`. -/
@[simp] theorem restrict_smul (A : GL (Fin n) Γ(N.left, ⊤)) (φ : LevelStructure h E) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c y i') :
    restrict (levelGroupMulEquiv m ha n N Ω A • φ) u hu h' =
      levelGroupMulEquiv m ha n N' Ω (A.map u.left.appTop.hom) • φ.restrict u hu h' := by
  have hsnd : (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop ≫
        (levelMap (Over.mk (Spec.algebraMap k Ω)) u).appTop =
      u.left.appTop ≫ (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N'.hom).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (Over.pullbackLeftMap_snd _ u)
  -- Pulling `A` back to `Spec Ω × N` and then to `Spec Ω × N'` is pulling it back to `N'` first.
  have hA : ((A.val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop).submatrix
        ULift.down.{u} ULift.down.{u}).map (levelMap (Over.mk (Spec.algebraMap k Ω)) u).appTop =
      ((A.map u.left.appTop.hom).val.map
        (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N'.hom).appTop).submatrix
          ULift.down ULift.down := by
    ext a b
    simpa only [Matrix.map_apply, Matrix.submatrix_apply, GeneralLinearGroup.map_apply,
      CommRingCat.comp_apply] using congr($hsnd (A.val a.down b.down))
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_restrict_hom, trivialization_smul_hom, Functor.map_comp, Category.assoc,
    FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom, hA]

/-- Base change of level structures along a morphism `Spec Ω' ⟶ Spec Ω` of connected bases is
equivariant for the action of `GL_n(Γ(N, 𝒪_N))`. -/
@[simp] theorem baseChange_smul {Ω' : Type u} [CommRing Ω'] [Algebra k Ω']
    [ConnectedSpace (PrimeSpectrum Ω')] {y' : I' → (Over.mk (Spec.algebraMap k Ω') ⟶ Over.mk f)}
    (A : GL (Fin n) Γ(N.left, ⊤)) (φ : LevelStructure h E)
    (ψ : Over.mk (Spec.algebraMap k Ω') ⟶ Over.mk (Spec.algebraMap k Ω))
    (hx : ∀ j, legsCompl c' y' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c y j)
    (h' : LegsAvoid c' y' i) :
    baseChange (levelGroupMulEquiv m ha n N Ω A • φ) ψ hx h' =
      levelGroupMulEquiv m ha n N Ω' A • φ.baseChange ψ hx h' := by
  -- Pulling `A` back to `Spec Ω × N` and then to `Spec Ω' × N` is pulling it back to `Spec Ω' × N`.
  have hA : ((A.val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop).submatrix
        ULift.down.{u} ULift.down.{u}).map (baseChangeMap N.hom ψ).appTop =
      (A.val.map (pullback.snd (Over.mk (Spec.algebraMap k Ω')).hom N.hom).appTop).submatrix
        ULift.down ULift.down := by
    ext a b
    simp only [← baseChangeMap_snd N.hom ψ, Scheme.Hom.comp_appTop, Matrix.map_apply,
      Matrix.submatrix_apply, CommRingCat.comp_apply]
  refine ext_of_trivialization 0 (Iso.ext ?_)
  simp only [trivialization_baseChange_hom, trivialization_smul_hom, Functor.map_comp,
    Category.assoc, FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom, hA]
  -- `simp` does not reassociate here, since the bundles of a base change are pulled-back bundles
  -- only by definition.
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Connected

/-- **Finiteness.** Let `N` be finite over `k` and let `Ω` be a `k`-algebra with connected (or
empty) spectrum. A global shtuka over `Spec Ω` whose legs avoid `N` has only finitely many level
structures along `N`. -/
instance finite [PreconnectedSpace (PrimeSpectrum Ω)] [IsFinite N.hom] (h : LegsAvoid c y i)
    (E : GlobalShtuka ha c n y) : Finite (LevelStructure h E) := by
  have : Finite k := Nat.finite_of_card_ne_zero (ha ▸ pow_ne_zero a (Fact.out : p.Prime).ne_zero)
  -- The ring of functions on `N` is a finite `k`-algebra.
  let : Algebra k Γ(N.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ N.hom.appTop).hom.toAlgebra
  have : Module.Finite k Γ(N.left, ⊤) := N.hom.moduleFinite_appTop rfl
  have : Finite Γ(N.left, ⊤) := Module.finite_of_finite k
  let t := ofBundleFreeIso ha (PEmpty.elim : PEmpty.{1} → Fin m) n
    (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk N.hom))
  -- The endomorphisms of the trivial shtuka come from the matrices of functions on `N`, and two
  -- level structures differ by such an endomorphism.
  have : Finite (FixedRank.free N.left n ⟶ FixedRank.free N.left n) :=
    .of_injective (fun u ↦ FiniteLocallyFreeSheaf.freeMatrixHomEquiv.symm u.hom) fun _ _ hu ↦
      ObjectProperty.hom_ext _ (FiniteLocallyFreeSheaf.freeMatrixHomEquiv.symm.injective hu)
  have := Finite.of_surjective (t.homCongr t ∘ (ofBundle ha _ n _).map)
    ((t.homCongr t).surjective.comp (Functor.map_surjective _))
  obtain _ | ⟨⟨φ⟩⟩ := isEmpty_or_nonempty (LevelStructure h E)
  · infer_instance
  · exact .of_injective (fun ψ : LevelStructure h E ↦ φ.inv ≫ ψ.hom)
      fun _ _ hψ ↦ Iso.ext ((cancel_epi _).mp hψ)

end Spec

section SepClosed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsFinite N.hom]
  {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)}

/-- **Existence.** Let `N` be finite over `k` and let `Ω` be a separably closed extension of `k`.
Every global shtuka over `Spec Ω` whose legs avoid `N` has a level structure along `N`. -/
instance nonempty (h : LegsAvoid c y i) (E : GlobalShtuka ha c n y) :
    Nonempty (LevelStructure h E) :=
  nonempty_iso_trivial (fun _ ↦ legsCompl_eq_top _ isEmptyElim) _

/-- Let `N` be finite over `k` and let `Ω` be a separably closed extension of `k`. A global shtuka
over `Spec Ω` whose legs avoid `N` has as many level structures along `N` as there are elements of
`GL_n(Γ(N, 𝒪_N))`. This number is finite and not zero, by `finite` and `nonempty`. -/
theorem card_eq (h : LegsAvoid c y i) (E : GlobalShtuka ha c n y) :
    Nat.card (LevelStructure h E) = Nat.card (GL (Fin n) Γ(N.left, ⊤)) := by
  obtain ⟨φ⟩ := nonempty h E
  exact (Nat.card_congr (.ofBijective _
    ((Function.bijective_iff_existsUnique _).mpr (existsUnique_smul_eq φ)))).symm

end SepClosed

end LevelStructure

section WithLevel

variable (ha n) in
/-- The groupoid of **global shtukas with full level structure** along `i : N ⟶ X`: pairs of a
global shtuka whose legs avoid `N` and a level structure on it, with the isomorphisms of shtukas
that are compatible with the level structures. -/
abbrev WithLevel (h : LegsAvoid c x i) : Type _ :=
  CostructuredArrow (restrictLevel (ha := ha) (n := n) i h).core
    (Core.mk (trivial ha (PEmpty.elim : PEmpty.{1} → Fin m) n
      (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom))))

namespace WithLevel

variable {h : LegsAvoid c x i}

/-- Global shtukas with level structure form a groupoid. This is not an instance, because instance
search finds it from `CostructuredArrow.isGroupoid`. -/
theorem isGroupoid : IsGroupoid (WithLevel ha n h) := inferInstance

/-- The shtuka underlying a shtuka with level structure. -/
abbrev shtuka (E : WithLevel ha n h) : GlobalShtuka ha c n x := E.left.of

/-- The level structure of a shtuka with level structure. -/
abbrev levelStructure (E : WithLevel ha n h) : LevelStructure h E.shtuka := E.hom.iso

/-- The shtuka `E` with the level structure `φ`. -/
abbrev mk (E : GlobalShtuka ha c n x) (φ : LevelStructure h E) : WithLevel ha n h :=
  CostructuredArrow.mk (Y := Core.mk E) ⟨φ⟩

@[simp] theorem shtuka_mk (E : GlobalShtuka ha c n x) (φ : LevelStructure h E) :
    (mk E φ).shtuka = E := rfl

@[simp] theorem levelStructure_mk (E : GlobalShtuka ha c n x) (φ : LevelStructure h E) :
    (mk E φ).levelStructure = φ := rfl

/-- A morphism of shtukas with level structure carries the level structure of the target to that of
the source. -/
theorem mapIso_trans_levelStructure {E F : WithLevel ha n h} (g : E ⟶ F) :
    (restrictLevel i h).mapIso g.left.iso ≪≫ F.levelStructure = E.levelStructure :=
  congr(($(CostructuredArrow.w g)).iso)

/-- An isomorphism of shtukas that carries the level structure of the target to that of the source
is a morphism of shtukas with level structure. -/
def homMk {E F : WithLevel ha n h} (e : E.shtuka ≅ F.shtuka)
    (he : (restrictLevel i h).mapIso e ≪≫ F.levelStructure = E.levelStructure) : E ⟶ F :=
  CostructuredArrow.homMk ⟨e⟩ (Core.hom_ext congr(($he).hom))

@[simp] theorem homMk_left_iso {E F : WithLevel ha n h} (e : E.shtuka ≅ F.shtuka)
    (he : (restrictLevel i h).mapIso e ≪≫ F.levelStructure = E.levelStructure) :
    (homMk e he).left.iso = e := (rfl)

/-- A morphism of shtukas with level structure is determined by the underlying morphism of
shtukas. -/
theorem hom_ext {E F : WithLevel ha n h} {g g' : E ⟶ F} (hg : g.left.iso.hom = g'.left.iso.hom) :
    g = g' :=
  CostructuredArrow.hom_ext _ _ (Core.hom_ext hg)

/-- An isomorphism of shtukas that carries the level structure of the target to that of the source
is an isomorphism of shtukas with level structure. -/
def isoMk {E F : WithLevel ha n h} (e : E.shtuka ≅ F.shtuka)
    (he : (restrictLevel i h).mapIso e ≪≫ F.levelStructure = E.levelStructure) : E ≅ F :=
  CostructuredArrow.isoMk (Core.isoMk e) (Core.hom_ext congr(($he).hom))

@[simp] theorem isoMk_hom_left_iso {E F : WithLevel ha n h} (e : E.shtuka ≅ F.shtuka)
    (he : (restrictLevel i h).mapIso e ≪≫ F.levelStructure = E.levelStructure) :
    (isoMk e he).hom.left.iso = e := (rfl)

@[simp] theorem isoMk_inv_left_iso {E F : WithLevel ha n h} (e : E.shtuka ≅ F.shtuka)
    (he : (restrictLevel i h).mapIso e ≪≫ F.levelStructure = E.levelStructure) :
    (isoMk e he).inv.left.iso = e.symm := (rfl)

end WithLevel

end WithLevel

end GlobalShtuka
end
end TauCeti.AlgebraicGeometry
