/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import TauCeti.Algebra.Module.LinearMap.BigOperators
import TauCeti.NumberTheory.HeckeRing.LinearExtension

/-!
# Towers with legs and the action of a Hecke ring

Let `(K, Δ)` be a Hecke pair in a group `G` and `C` a category. A **Hecke tower** is an object `Z`
of `C` (the base) with a system of objects `W_i` (the covers), `i` in a preorder, and for each `i`
morphisms `p_q : W_i ⟶ Z` (the legs) for the cosets `q ∈ G ⧸ K`. On a set `s_i` of cosets, which
contains any given coset `g K`, `g ∈ Δ`, for all large `i`, the legs behave as the maps
`x ↦ x q` do on a tower of quotients: for `g ∈ Δ` some `f : W_i ⟶ W_j` has `f ≫ p_q = p_{g q}` for
`q ∈ s_j`, and a finite group `Δ_i` acts on `W_i`, each element acting on the legs as an element
of `K`.

Let `F` be a contravariant functor from `C` to modules such that the pull-back along `p_1` is
injective with image containing the `Δ_i`-invariants, for every `i`, and suppose that the preorder
of levels is nonempty and directed. Then the double cosets `D = ⊔_x x K` contained in `Δ` act on
`F(Z)`: there is one endomorphism `T_D` of `F(Z)` with `F(p_1) ∘ T_D = ∑_x F(p_x)` on every level
whose set `s_i` contains the cosets `x K`. The operators satisfy the multiplication rule of the
Hecke ring: for a commutative ring `S`, an element `m` of the free module on `Δ / K` and
`P_i(m) = ∑_q m(q) ⊗ F(p_q)` in `S ⊗ Hom(F(Z), F(W_i))`, `P_i(m D) = P_i(m) T_D` for all large `i`.
So `∑_D c_D D ↦ ∑_D c_D T_D` is a ring homomorphism from the Hecke ring `𝕋 Δ K ℤ` to the
endomorphisms of `F(Z)`, with `P_i(m x) = P_i(m) T_x` for every `x` in the Hecke ring. The
operators are natural in `F`.

## Main definitions

* `TauCeti.HeckeTower Δ K I C`: a Hecke tower.
* `TauCeti.HeckeTower.legPullback T F i q`: the pull-back `F(p_q) : F(Z) → F(W_i)`.
* `TauCeti.HeckeTower.HasDescent T F`: the condition on `F`.
* `TauCeti.HeckeTower.legSum T F S i`: the map `P_i`.
* `TauCeti.HeckeTower.heckeOperator hF D`: the operator `T_D`.
* `TauCeti.HeckeTower.heckeAction hF`: the ring homomorphism `x ↦ T_x` on the Hecke ring.

## Main results

* `TauCeti.HeckeTower.legPullback_one_comp_heckeOperator`: `F(p_1) ∘ T_D = ∑_x F(p_x)`.
* `TauCeti.HeckeTower.legPullback_one_comp_heckeOperator_mk`: the same for any representatives.
* `TauCeti.HeckeTower.heckeOperator_one`: `T_K = 1`.
* `TauCeti.HeckeTower.app_comp_heckeOperator`: naturality of `T_D` in `F`.
* `TauCeti.HeckeTower.eventually_legSum_op_single_smul`: `P_i(m D) = P_i(m) T_D` for large `i`.
* `TauCeti.HeckeTower.eventually_legSum_op_prod_smul`: the same for a product of double cosets.
* `TauCeti.HeckeTower.eventually_legSum_op_smul`: `P_i(m x) = P_i(m) T_x` for `x` in the Hecke
  ring.
* `TauCeti.HeckeTower.heckeAction_single`, `TauCeti.HeckeTower.heckeAction_list_prod`,
  `TauCeti.HeckeTower.heckeOperator_mul_heckeOperator`: the action of a double coset, of a word
  in double cosets, and the product of two operators.
* `TauCeti.HeckeTower.commute_heckeOperator`: `T_D` and `T_{D'}` commute if `D` and `D'` do.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1 and §7.2.

## Attribution

Adapted from the fields `base`, `cover`, `legIndices`, `leg`, `one_mem`, `eventually_translate`,
`deckGroup`, `deck` and `deck_comp_leg` of `New.Variety.Model`, from
`New.Variety.Model.legPullback`,
`New.Variety.Model.IsHeckeAction`, `New.Variety.Model.exists_legPullback_comp_eq_cosetSum`,
`New.Variety.Model.eventually_cosetSum_mul_prod_of_legPullback_comp` and
`New.Variety.Model.exists_isHeckeAction` in `src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann
Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the tower is one of schemes over a ring, the pair is that of a principal level in the unitary
similitudes, and the operators are those of the elements `τ_{w,j}` of the group ring at split
places; here the pair and the category are arbitrary and every double coset acts.
-/

public section
noncomputable section

open CategoryTheory DoubleCoset Filter Opposite TensorProduct
open scoped HeckeCosetModule

namespace TauCeti

/-- A **Hecke tower** for the submonoid `Δ` and the subgroup `K` of a group `G`: a base `Z` and
covers `W_i`, `i ∈ I`, in a category `C`, with legs `p_q : W_i ⟶ Z` for `q ∈ G ⧸ K`, sets
`legIndices i` of cosets on which the legs are controlled, and finite groups acting on the
covers. -/
structure HeckeTower {G : Type*} [Group G] (Δ : Submonoid G) (K : Subgroup G) (I : Type*)
    [Preorder I] (C : Type*) [Category C] where
  /-- The base `Z`. -/
  base : C
  /-- The cover `W_i` at level `i`. -/
  cover : I → C
  /-- The set `s_i` of cosets whose legs the other fields describe. -/
  legIndices : I → Set (G ⧸ K)
  /-- The legs `p_q : W_i ⟶ Z`. -/
  leg (i : I) : G ⧸ K → (cover i ⟶ base)
  /-- The coset `K` lies in every `s_i`. -/
  one_mem (i : I) : ((1 : G) : G ⧸ K) ∈ legIndices i
  /-- For `g ∈ Δ` and a level `j`, every large level `i` has `g K ∈ s_i` and a morphism
  `f : W_i ⟶ W_j` with `f ≫ p_q = p_{g q}` for all `q ∈ s_j`. -/
  eventually_translate {g : G} (hg : g ∈ Δ) (j : I) :
    ∀ᶠ i in atTop, (g : G ⧸ K) ∈ legIndices i ∧
      ∃ f : cover i ⟶ cover j, ∀ q ∈ legIndices j, f ≫ leg j q = leg i (g • q)
  /-- The deck group `Δ_i` of `W_i`. -/
  deckGroup : I → Type*
  /-- `Δ_i` is a group. -/
  [groupDeckGroup (i : I) : Group (deckGroup i)]
  /-- `Δ_i` is finite. -/
  [finiteDeckGroup (i : I) : Finite (deckGroup i)]
  /-- The action of `Δ_i` on `W_i`. -/
  deck (i : I) : deckGroup i →* Aut (cover i)
  /-- Each `δ ∈ Δ_i` acts on the legs as some `κ ∈ K`: `δ ≫ p_q = p_{κ q}` for `q ∈ s_i`. -/
  exists_deck_comp_leg (i : I) (δ : deckGroup i) :
    ∃ κ ∈ K, ∀ q ∈ legIndices i, (deck i δ).asIso.hom ≫ leg i q = leg i (κ • q)

namespace HeckeTower

attribute [instance] groupDeckGroup finiteDeckGroup

variable {G : Type*} [Group G] {Δ : Submonoid G} {K : Subgroup G} {I : Type*} [Preorder I]
  {C : Type*} [Category C] (T : HeckeTower Δ K I C) {k : Type*} [CommRing k]
  (F : Cᵒᵖ ⥤ ModuleCat k)

/-! ### Pull-back along the legs -/

/-- The pull-back `F(p_q) : F(Z) → F(W_i)` along the leg at the coset `q`. -/
def legPullback (i : I) (q : G ⧸ K) : F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i)) :=
  (F.map (T.leg i q).op).hom

/-- The defining equation of `TauCeti.HeckeTower.legPullback`. -/
theorem legPullback_def (i : I) (q : G ⧸ K) : T.legPullback F i q = (F.map (T.leg i q).op).hom :=
  (rfl)

/-- A deck transformation does not change the leg at `1`: it acts on the legs as an element of
`K`, which fixes the coset `K`. -/
@[reassoc (attr := simp)]
theorem deck_comp_leg_one (i : I) (δ : T.deckGroup i) :
    (T.deck i δ).asIso.hom ≫ T.leg i ((1 : G) : G ⧸ K) = T.leg i ((1 : G) : G ⧸ K) := by
  obtain ⟨κ, hκ, h⟩ := T.exists_deck_comp_leg i δ
  rw [h _ (T.one_mem i), MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact congrArg _ (QuotientGroup.eq.2 (by simpa using K.inv_mem hκ))

/-- `F` **has descent** along the tower: for every level `i`, the pull-back along the leg at `1` is
injective, and its image contains the invariants of the deck group. -/
structure HasDescent : Prop where
  /-- The pull-back along the leg at `1` is injective. -/
  injective (i : I) : Function.Injective (T.legPullback F i ((1 : G) : G ⧸ K))
  /-- An invariant of the deck group is a pull-back along the leg at `1`. -/
  mem_range (i : I) (y : F.obj (op (T.cover i))) :
    (∀ δ : T.deckGroup i, (F.map (T.deck i δ).asIso.hom.op).hom y = y) →
      y ∈ (T.legPullback F i ((1 : G) : G ⧸ K)).range

variable {T F}

/-- For `g ∈ Δ` and a level `j`, on every large level the legs at `g q`, `q ∈ s_j`, are obtained
from those of level `j` by one linear map. -/
theorem eventually_exists_comp_legPullback {g : G} (hg : g ∈ Δ) (j : I) :
    ∀ᶠ i in atTop, ∃ φ : F.obj (op (T.cover j)) →ₗ[k] F.obj (op (T.cover i)),
      ∀ q ∈ T.legIndices j, φ ∘ₗ T.legPullback F j q = T.legPullback F i (g • q) := by
  filter_upwards [T.eventually_translate hg j] with i ⟨_, f, hf⟩
  refine ⟨(F.map f.op).hom, fun q hq ↦ ?_⟩
  rw [legPullback_def, legPullback_def, ← hf q hq, op_comp, F.map_comp, ModuleCat.hom_comp]

/-! ### The operators of the double cosets -/

section Operator

variable [IsHeckeTriple Δ K K]

/-- If the cosets of the double coset `D` lie in `s_i`, the sum of the pull-backs along their legs
factors through the pull-back along the leg at `1`. -/
private theorem exists_legPullback_one_comp_eq (hF : T.HasDescent F) {i : I} (D : HeckeCoset Δ K K)
    (hD : ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i) :
    ∃ t : Module.End k (F.obj (op T.base)), T.legPullback F i ((1 : G) : G ⧸ K) ∘ₗ t =
      ∑ x : DecompQuotient K K (D.rep : G),
        T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K) := by
  set P := ∑ x : DecompQuotient K K (D.rep : G),
    T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K) with hP
  -- the sum is invariant under the deck group, which permutes the cosets of `D`
  have h_inv (y : F.obj (op T.base)) (δ : T.deckGroup i) :
      (F.map (T.deck i δ).asIso.hom.op).hom (P y) = P y := by
    obtain ⟨κ, hκ, hδ⟩ := T.exists_deck_comp_leg i δ
    have h (x : DecompQuotient K K (D.rep : G)) :
        (F.map (T.deck i δ).asIso.hom.op).hom ∘ₗ
            T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K) =
          T.legPullback F i (κ • (((x.out : G) * D.rep : G) : G ⧸ K)) := by
      rw [legPullback_def, legPullback_def, ← hδ _ (hD x), op_comp, F.map_comp,
        ModuleCat.hom_comp]
    rw [← LinearMap.comp_apply, hP, LinearMap.comp_finsetSum]
    simp only [h, MulAction.Quotient.smul_coe, smul_eq_mul]
    rw [(Subgroup.isCosetSystem_out_mul K K (D.rep : G)).sum_mul_left hκ
      fun q ↦ T.legPullback F i q]
  exact ⟨P.codRestrictOfInjective _ (hF.injective i) fun y ↦ hF.mem_range i _ (h_inv y),
    P.codRestrictOfInjective_comp _ (hF.injective i) _⟩

/-- An endomorphism `t` with `F(p_1) ∘ t = ∑_x F(p_x)` on one level satisfies the translate of this
equation by any `g ∈ Δ` on all large levels. -/
private theorem eventually_legPullback_comp_of_eq {j : I} {D : HeckeCoset Δ K K}
    (hD : ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices j)
    {t : Module.End k (F.obj (op T.base))}
    (ht : T.legPullback F j ((1 : G) : G ⧸ K) ∘ₗ t = ∑ x : DecompQuotient K K (D.rep : G),
      T.legPullback F j (((x.out : G) * D.rep : G) : G ⧸ K)) {g : G} (hg : g ∈ Δ) :
    ∀ᶠ i in atTop, T.legPullback F i (g : G ⧸ K) ∘ₗ t = ∑ x : DecompQuotient K K (D.rep : G),
      T.legPullback F i ((g * (x.out * D.rep) : G) : G ⧸ K) := by
  filter_upwards [eventually_exists_comp_legPullback (T := T) (F := F) hg j] with i ⟨φ, hφ⟩
  have h := congrArg (φ ∘ₗ ·) ht
  simp only [← LinearMap.comp_assoc, LinearMap.comp_finsetSum, hφ _ (T.one_mem j),
    hφ _ (hD _)] at h
  simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] using h

variable (T) in
/-- Every large level contains the cosets of a given double coset in its set `s_i`. -/
theorem eventually_forall_mem_legIndices (D : HeckeCoset Δ K K) :
    ∀ᶠ i in atTop, ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i := by
  cases isEmpty_or_nonempty I
  · simp [filter_eq_bot_of_isEmpty]
  · exact Filter.eventually_all.2 fun x ↦ (T.eventually_translate (Δ.mul_mem
      (IsHeckeTriple.mem_of_mem_left K x.out.property) D.rep.property)
        (Classical.arbitrary I)).mono fun _ h ↦ h.1

variable [Nonempty I] [IsDirectedOrder I]

private theorem exists_heckeOperator (hF : T.HasDescent F) (D : HeckeCoset Δ K K) :
    ∃ t : Module.End k (F.obj (op T.base)), ∃ i : I,
      (∀ x : DecompQuotient K K (D.rep : G),
        (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i) ∧
      T.legPullback F i ((1 : G) : G ⧸ K) ∘ₗ t = ∑ x : DecompQuotient K K (D.rep : G),
        T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K) := by
  obtain ⟨i, hi⟩ := (T.eventually_forall_mem_legIndices D).exists
  obtain ⟨t, ht⟩ := exists_legPullback_one_comp_eq hF D hi
  exact ⟨t, i, hi, ht⟩

/-- The **Hecke operator** `T_D` of a double coset `D ⊆ Δ` on `F(Z)`, for a functor `F` with
descent and a nonempty directed preorder of levels: the endomorphism with
`F(p_1) ∘ T_D = ∑_x F(p_x)`, where `D = ⊔_x x K`, on every level whose set `s_i` contains the
cosets `x K` (`TauCeti.HeckeTower.legPullback_one_comp_heckeOperator`). -/
def heckeOperator (hF : T.HasDescent F) (D : HeckeCoset Δ K K) :
    Module.End k (F.obj (op T.base)) :=
  (exists_heckeOperator hF D).choose

/-- **Translates of the defining equation of `T_D`.** For `g ∈ Δ`, on all large levels
`F(p_g) ∘ T_D = ∑_x F(p_{g x})`, where `D = ⊔_x x K`. -/
theorem eventually_legPullback_comp_heckeOperator (hF : T.HasDescent F) (D : HeckeCoset Δ K K)
    {g : G} (hg : g ∈ Δ) :
    ∀ᶠ i in atTop, T.legPullback F i (g : G ⧸ K) ∘ₗ heckeOperator hF D =
      ∑ x : DecompQuotient K K (D.rep : G),
        T.legPullback F i ((g * (x.out * D.rep) : G) : G ⧸ K) := by
  obtain ⟨i, hi, ht⟩ := (exists_heckeOperator hF D).choose_spec
  exact eventually_legPullback_comp_of_eq hi ht hg

/-- `T_D` is the only endomorphism `t` with `F(p_1) ∘ t = ∑_x F(p_x)` on some level whose set `s_i`
contains the cosets `x K` of `D`. -/
theorem eq_heckeOperator (hF : T.HasDescent F) (D : HeckeCoset Δ K K) {i : I}
    (hD : ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i)
    {t : Module.End k (F.obj (op T.base))}
    (ht : T.legPullback F i ((1 : G) : G ⧸ K) ∘ₗ t = ∑ x : DecompQuotient K K (D.rep : G),
      T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K)) :
    t = heckeOperator hF D := by
  -- compare the two on a deep level, where the pull-back along the leg at `1` is injective
  obtain ⟨j, h₁, h₂⟩ := ((eventually_legPullback_comp_of_eq hD ht Δ.one_mem).and
    (eventually_legPullback_comp_heckeOperator hF D Δ.one_mem)).exists
  exact (LinearMap.cancel_left (hF.injective j)).1 (h₁.trans h₂.symm)

/-- **The Hecke operator is the sum over the legs of its double coset**: on every level whose set
`s_i` contains the cosets `x K` of `D = ⊔_x x K`, `F(p_1) ∘ T_D = ∑_x F(p_x)`. -/
theorem legPullback_one_comp_heckeOperator (hF : T.HasDescent F) (D : HeckeCoset Δ K K) {i : I}
    (hD : ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i) :
    T.legPullback F i ((1 : G) : G ⧸ K) ∘ₗ heckeOperator hF D =
      ∑ x : DecompQuotient K K (D.rep : G),
        T.legPullback F i (((x.out : G) * D.rep : G) : G ⧸ K) := by
  obtain ⟨t, ht⟩ := exists_legPullback_one_comp_eq hF D hD
  rwa [← eq_heckeOperator hF D hD ht]

/-- The defining equation of `T_D`, `D = K g K`, for any system of representatives: if the cosets
`b_u K`, `u ∈ U`, are distinct, fill `K g K` and lie in `s_i`, then
`F(p_1) ∘ T_D = ∑_u F(p_{b_u})`. -/
theorem legPullback_one_comp_heckeOperator_mk (hF : T.HasDescent F) {g : Δ} {i : I} {U : Type*}
    [Fintype U] {b : U → G} (hb : K.IsCosetSystem K (g : G) b)
    (hbi : ∀ u, (b u : G ⧸ K) ∈ T.legIndices i) :
    T.legPullback F i ((1 : G) : G ⧸ K) ∘ₗ heckeOperator hF (HeckeCoset.mk K K g) =
      ∑ u, T.legPullback F i (b u : G ⧸ K) := by
  have hc := (Subgroup.isCosetSystem_congr_of_mem (HeckeCoset.rep_mk_mem_doubleCoset g)).1
    (Subgroup.isCosetSystem_out_mul K K ((HeckeCoset.mk K K g).rep : G))
  obtain ⟨e, he⟩ := hc.exists_equiv hb
  rw [legPullback_one_comp_heckeOperator hF _ fun x ↦ he x ▸ hbi (e x)]
  exact Fintype.sum_equiv e _ _ fun x ↦ congrArg (T.legPullback F i) (he x).symm

/-- **The identity double coset acts as the identity**: `T_K = 1`. -/
@[simp]
theorem heckeOperator_one (hF : T.HasDescent F) : heckeOperator hF 1 = 1 := by
  let i := Classical.arbitrary I
  have h := legPullback_one_comp_heckeOperator_mk hF (g := 1) (Subgroup.isCosetSystem_one K)
    fun _ ↦ T.one_mem i
  rw [Fintype.sum_unique] at h
  rw [HeckeCoset.one_def]
  exact (LinearMap.cancel_left (hF.injective i)).1 (h.trans (LinearMap.comp_id _).symm)

/-- **Naturality of the Hecke operators**: for a natural transformation `η : F ⟶ F'` of functors
with descent, `η_Z ∘ T_D = T_D ∘ η_Z`. -/
theorem app_comp_heckeOperator {F' : Cᵒᵖ ⥤ ModuleCat k} (η : F ⟶ F') (hF : T.HasDescent F)
    (hF' : T.HasDescent F') (D : HeckeCoset Δ K K) :
    (η.app (op T.base)).hom ∘ₗ heckeOperator hF D =
      heckeOperator hF' D ∘ₗ (η.app (op T.base)).hom := by
  obtain ⟨i, hi⟩ := (T.eventually_forall_mem_legIndices D).exists
  -- the pull-backs along the legs commute with `η`
  have hη (q : G ⧸ K) : T.legPullback F' i q ∘ₗ (η.app (op T.base)).hom =
      (η.app (op (T.cover i))).hom ∘ₗ T.legPullback F i q := by
    rw [legPullback_def, legPullback_def, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      η.naturality]
  refine (LinearMap.cancel_left (hF'.injective i)).1 ?_
  rw [← LinearMap.comp_assoc, hη, LinearMap.comp_assoc, legPullback_one_comp_heckeOperator hF D hi,
    ← LinearMap.comp_assoc, legPullback_one_comp_heckeOperator hF' D hi, LinearMap.comp_finsetSum,
    LinearMap.finsetSum_comp]
  simp only [hη]

end Operator

/-! ### Sums of legs and the word identity -/

variable (T F) in
/-- The element `P_i(m) = ∑_q m(q) ⊗ F(p_q)` of `S ⊗ Hom(F(Z), F(W_i))` for an element `m` of the
free `S`-module on `Δ / K`. -/
def legSum (S : Type*) [CommRing S] (i : I) :
    LeftCosetModule Δ K S →ₗ[S]
      S ⊗[ℤ] (F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) :=
  Finsupp.linearCombination S fun q ↦ 1 ⊗ₜ T.legPullback F i ((q.rep : G) : G ⧸ K)

/-- `P_i(c · g K) = c ⊗ F(p_g)`. -/
@[simp]
theorem legSum_single_mk (S : Type*) [CommRing S] (i : I) (g : Δ) (c : S) :
    T.legSum F S i (Finsupp.single (HeckeCoset.mk ⊥ K g) c) =
      c ⊗ₜ T.legPullback F i ((g : G) : G ⧸ K) := by
  rw [legSum, Finsupp.linearCombination_single, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    QuotientGroup.eq.2 (HeckeCoset.inv_rep_mul_mem g)]

variable (T F) in
/-- Precomposition with an endomorphism `t` of `F(Z)`, on `S ⊗ Hom(F(Z), F(W_i))`:
`c ⊗ u ↦ c ⊗ (u ∘ t)`. -/
def precomp (S : Type*) [CommRing S] (i : I) (t : Module.End k (F.obj (op T.base))) :
    S ⊗[ℤ] (F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) →ₗ[S]
      S ⊗[ℤ] (F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) :=
  (LinearMap.lcomp k (F.obj (op (T.cover i))) t).toAddMonoidHom.toIntLinearMap.baseChange S

/-- `(c ⊗ u) t = c ⊗ (u ∘ t)`. -/
@[simp]
theorem precomp_tmul (S : Type*) [CommRing S] (i : I) (t : Module.End k (F.obj (op T.base)))
    (c : S) (u : F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) :
    T.precomp F S i t (c ⊗ₜ u) = c ⊗ₜ (u ∘ₗ t) :=
  (rfl)

@[simp]
theorem precomp_one (S : Type*) [CommRing S] (i : I) : T.precomp F S i 1 = LinearMap.id := by
  ext u
  simp [Module.End.one_eq_id]

theorem precomp_mul (S : Type*) [CommRing S] (i : I) (t t' : Module.End k (F.obj (op T.base))) :
    T.precomp F S i (t * t') = T.precomp F S i t' ∘ₗ T.precomp F S i t := by
  ext u
  simp [Module.End.mul_eq_comp, LinearMap.comp_assoc]

@[simp]
theorem precomp_zero (S : Type*) [CommRing S] (i : I) : T.precomp F S i 0 = 0 := by
  ext u
  simp

theorem precomp_add (S : Type*) [CommRing S] (i : I) (t t' : Module.End k (F.obj (op T.base))) :
    T.precomp F S i (t + t') = T.precomp F S i t + T.precomp F S i t' := by
  ext u
  simp [LinearMap.comp_add, TensorProduct.tmul_add]

theorem precomp_smul (S : Type*) [CommRing S] (i : I) (c : ℤ)
    (t : Module.End k (F.obj (op T.base))) :
    T.precomp F S i (c • t) = c • T.precomp F S i t := by
  ext u
  simp [-zsmul_eq_mul, LinearMap.comp_smul, TensorProduct.tmul_smul]

variable [IsHeckeTriple Δ K K] [Nonempty I] [IsDirectedOrder I]

/-- **The multiplication rule**: for a double coset `D` and an element `m` of the free module on
`Δ / K`, `P_i(m D) = P_i(m) T_D` on all large levels `i`. -/
theorem eventually_legSum_op_single_smul (hF : T.HasDescent F) {S : Type*} [CommRing S]
    (D : HeckeCoset Δ K K) (m : LeftCosetModule Δ K S) :
    ∀ᶠ i in atTop, T.legSum F S i (MulOpposite.op (HeckeCosetModule.single S D 1) • m) =
      T.precomp F S i (heckeOperator hF D) (T.legSum F S i m) := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ h₁ h₂ =>
    filter_upwards [h₁, h₂] with i h₁ h₂
    rw [smul_add, map_add, map_add, map_add, h₁, h₂]
  | single q c =>
    filter_upwards [eventually_legPullback_comp_heckeOperator hF D q.rep.property] with i hi
    -- `(g K) D = ∑_x g x K` for `D = ⊔_x x K`
    rw [LeftCosetModule.single_smul_single, mul_one, HeckeCoset.smulOrbit_eq_image,
      Finset.sum_image (HeckeCoset.smulOrbit_map_injective D.rep q.rep).injOn, map_sum]
    conv_rhs => rw [← HeckeCoset.mk_rep q]
    simp only [legSum_single_mk, precomp_tmul, hi, TensorProduct.tmul_sum, mul_assoc]

/-- **The word identity**: a product `D_1 ⋯ D_r` of double cosets in the Hecke ring acts on the
sums of legs as the product `T_{D_1} ⋯ T_{D_r}` of the operators, on all large levels. -/
theorem eventually_legSum_op_prod_smul (hF : T.HasDescent F) {S : Type*} [CommRing S]
    (L : List (HeckeCoset Δ K K)) (m : LeftCosetModule Δ K S) :
    ∀ᶠ i in atTop, T.legSum F S i
        (MulOpposite.op (L.map fun D ↦ HeckeCosetModule.single S D 1).prod • m) =
      T.precomp F S i (L.map (heckeOperator hF)).prod (T.legSum F S i m) := by
  induction L generalizing m with
  | nil => simp
  | cons D L ih =>
    filter_upwards [ih (MulOpposite.op (HeckeCosetModule.single S D 1) • m),
      eventually_legSum_op_single_smul hF D m] with i h₁ h₂
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, MulOpposite.op_mul,
      mul_smul, h₁, h₂, precomp_mul, LinearMap.comp_apply]

/-- The linear extension `∑_D c_D D ↦ ∑_D c_D T_D` of the Hecke operators. -/
private def heckeLinear (hF : T.HasDescent F) : 𝕋 Δ K ℤ →ₗ[ℤ] Module.End k (F.obj (op T.base)) :=
  Finsupp.linearCombination ℤ (heckeOperator hF)

private theorem heckeLinear_single (hF : T.HasDescent F) (D : HeckeCoset Δ K K) (c : ℤ) :
    heckeLinear hF (HeckeCosetModule.single ℤ D c) = c • heckeOperator hF D :=
  HeckeCosetModule.sum_single_index ℤ (zero_smul ℤ _)

private theorem eventually_legSum_op_smul_heckeLinear (hF : T.HasDescent F) (x : 𝕋 Δ K ℤ)
    (m : LeftCosetModule Δ K ℤ) :
    ∀ᶠ i in atTop, T.legSum F ℤ i (MulOpposite.op x • m) =
      T.precomp F ℤ i (heckeLinear hF x) (T.legSum F ℤ i m) := by
  induction x using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd x y hx hy =>
    filter_upwards [hx, hy] with i hx hy
    rw [MulOpposite.op_add, add_smul, map_add, hx, hy, map_add, precomp_add, LinearMap.add_apply]
  | hsingle D c =>
    filter_upwards [eventually_legSum_op_single_smul hF D m] with i h
    rw [← HeckeCosetModule.smul_single_one, MulOpposite.op_smul, smul_assoc, map_smul, h,
      map_smul, precomp_smul, LinearMap.smul_apply, heckeLinear_single, one_smul]

omit [IsHeckeTriple Δ K K] [Nonempty I] [IsDirectedOrder I] in
/-- An equation `P_i(K) t = P_i(K) t'` of sums of legs at the coset `K` gives `t = t'`. -/
private theorem eq_of_precomp_legSum (hF : T.HasDescent F) {i : I}
    {t t' : Module.End k (F.obj (op T.base))}
    (h : T.precomp F ℤ i t (T.legSum F ℤ i (Finsupp.single (HeckeCoset.mk ⊥ K 1) 1)) =
      T.precomp F ℤ i t' (T.legSum F ℤ i (Finsupp.single (HeckeCoset.mk ⊥ K 1) 1))) :
    t = t' := by
  simp only [legSum_single_mk, precomp_tmul, OneMemClass.coe_one] at h
  have h' := congrArg (TensorProduct.lid ℤ _) h
  simp only [TensorProduct.lid_tmul, one_smul] at h'
  exact (LinearMap.cancel_left (hF.injective i)).1 h'

private theorem heckeLinear_mul (hF : T.HasDescent F) (x y : 𝕋 Δ K ℤ) :
    heckeLinear hF (x * y) = heckeLinear hF x * heckeLinear hF y := by
  refine LinearMap.map_mul_of_basis _ (fun D₁ D₂ ↦ ?_) x y
  -- compare `D₁ D₂` and the word `[D₁, D₂]`, applied to the coset `K`, on a deep level
  obtain ⟨i, h₁, h₂⟩ := ((eventually_legSum_op_smul_heckeLinear hF
    (HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1)
    (Finsupp.single (HeckeCoset.mk ⊥ K 1) 1)).and (eventually_legSum_op_prod_smul hF [D₁, D₂]
      (Finsupp.single (HeckeCoset.mk ⊥ K 1) (1 : ℤ)))).exists
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h₂
  have e₁ := heckeLinear_single hF D₁ 1
  have e₂ := heckeLinear_single hF D₂ 1
  rw [one_smul] at e₁ e₂
  -- `map_mul_of_basis` reads `heckeLinear` with the ring's additive structure on the Hecke ring,
  -- which is the same up to unfolding instances, so the equations are used by `exact`
  exact (eq_of_precomp_legSum hF (h₁.symm.trans h₂)).trans (congrArg₂ (· * ·) e₁ e₂).symm

/-- **The action of the Hecke ring** on `F(Z)`: the ring homomorphism
`∑_D c_D D ↦ ∑_D c_D T_D` from the Hecke ring of the pair `(K, Δ)` to the endomorphisms of `F(Z)`,
for a functor `F` with descent and a nonempty directed preorder of levels. -/
def heckeAction (hF : T.HasDescent F) : 𝕋 Δ K ℤ →+* Module.End k (F.obj (op T.base)) where
  toFun := heckeLinear hF
  map_one' := by rw [HeckeCosetModule.one_def, heckeLinear_single, one_smul, heckeOperator_one]
  map_mul' := heckeLinear_mul hF
  map_zero' := map_zero _
  map_add' := map_add _

/-- A multiple `c D` of a double coset acts as `c T_D`. -/
@[simp]
theorem heckeAction_single (hF : T.HasDescent F) (D : HeckeCoset Δ K K) (c : ℤ) :
    heckeAction hF (HeckeCosetModule.single ℤ D c) = c • heckeOperator hF D :=
  heckeLinear_single hF D c

/-- **The product of two Hecke operators**: `T_D T_{D'} = ∑_E c_E T_E`, where
`D D' = ∑_E c_E E` in the Hecke ring. -/
theorem heckeOperator_mul_heckeOperator (hF : T.HasDescent F) (D D' : HeckeCoset Δ K K) :
    heckeOperator hF D * heckeOperator hF D' =
      heckeAction hF (HeckeCosetModule.single ℤ D 1 * HeckeCosetModule.single ℤ D' 1) := by
  rw [map_mul, heckeAction_single, heckeAction_single, one_smul, one_smul]

/-- **The multiplication rule for the Hecke ring**: for `x` in the Hecke ring and an element `m`
of the free module on `Δ / K`, `P_i(m x) = P_i(m) T_x` on all large levels `i`. -/
theorem eventually_legSum_op_smul (hF : T.HasDescent F) (x : 𝕋 Δ K ℤ)
    (m : LeftCosetModule Δ K ℤ) :
    ∀ᶠ i in atTop, T.legSum F ℤ i (MulOpposite.op x • m) =
      T.precomp F ℤ i (heckeAction hF x) (T.legSum F ℤ i m) :=
  eventually_legSum_op_smul_heckeLinear hF x m

/-- A word `D_1 ⋯ D_r` in double cosets acts as the product `T_{D_1} ⋯ T_{D_r}`. -/
theorem heckeAction_list_prod (hF : T.HasDescent F) (L : List (HeckeCoset Δ K K)) :
    heckeAction hF (L.map fun D ↦ HeckeCosetModule.single ℤ D 1).prod =
      (L.map (heckeOperator hF)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- **The operators of commuting double cosets commute.** -/
theorem commute_heckeOperator (hF : T.HasDescent F) {D D' : HeckeCoset Δ K K}
    (h : Commute (HeckeCosetModule.single ℤ D 1) (HeckeCosetModule.single ℤ D' 1)) :
    Commute (heckeOperator hF D) (heckeOperator hF D') := by
  simpa using h.map (heckeAction hF)

/-- The constant tower on an object `X`: every cover is `X` and every leg is the identity, for the
pair `(⊤, ⊤)`, which has one coset. -/
example {G : Type*} [Group G] {C : Type*} [Category C] (X : C) :
    HeckeTower (⊤ : Submonoid G) (⊤ : Subgroup G) Unit C where
  base := X
  cover _ := X
  legIndices _ := Set.univ
  leg _ _ := 𝟙 X
  one_mem _ := Set.mem_univ _
  eventually_translate _ _ :=
    Eventually.of_forall fun _ ↦ ⟨Set.mem_univ _, 𝟙 X, fun _ _ ↦ Category.id_comp _⟩
  deckGroup _ := Unit
  deck _ := 1
  exists_deck_comp_leg _ _ := ⟨1, Subgroup.one_mem _, fun _ _ ↦ by simp⟩

end HeckeTower

end TauCeti
