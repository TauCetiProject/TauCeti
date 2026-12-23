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
injective with image containing the `Δ_i`-invariants, for every `i`. Then the double cosets
`D = ⊔_x x K` contained in `Δ` act on `F(Z)`: there is one endomorphism `T_D` of `F(Z)` with
`F(p_1) ∘ T_D = ∑_x F(p_x)` on every level whose set `s_i` contains the cosets `x K`. The operators
satisfy the multiplication rule of the Hecke ring: for a commutative ring `S`, an element `m` of
the free module on `Δ / K` and `P_i(m) = ∑_q m(q) ⊗ F(p_q)` in `S ⊗ Hom(F(Z), F(W_i))`,
`P_i(m D) = P_i(m) T_D` for all large `i`. So a product of double cosets acts as the product of the
operators, and `T_D` and `T_{D'}` commute when `D` and `D'` commute in the Hecke ring.

## Main definitions

* `TauCeti.HeckeTower Δ K I C`: a Hecke tower.
* `TauCeti.HeckeTower.legPullback T F i q`: the pull-back `F(p_q) : F(Z) → F(W_i)`.
* `TauCeti.HeckeTower.HasDescent T F`: the condition on `F`.
* `TauCeti.HeckeTower.legSum T F S i`: the map `P_i`.
* `TauCeti.HeckeTower.heckeOperator hF D`: the operator `T_D`.

## Main results

* `TauCeti.HeckeTower.legPullback_one_comp_heckeOperator`: `F(p_1) ∘ T_D = ∑_x F(p_x)`.
* `TauCeti.HeckeTower.legPullback_one_comp_heckeOperator_mk`: the same for any representatives.
* `TauCeti.HeckeTower.eventually_legSum_op_single_smul`: `P_i(m D) = P_i(m) T_D` for large `i`.
* `TauCeti.HeckeTower.eventually_legSum_op_prod_smul`: the same for a product of double cosets.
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

/-- Left translation by `κ ∈ K` permutes the left cosets in a double coset of `K`. -/
private theorem sum_smul_mk_out_mul {M : Type*} [AddCommMonoid M] (g : G)
    [Fintype (DecompQuotient K K g)] {κ : G} (hκ : κ ∈ K) (φ : G ⧸ K → M) :
    ∑ x : DecompQuotient K K g, φ (κ • (((x.out : G) * g : G) : G ⧸ K)) =
      ∑ x : DecompQuotient K K g, φ (((x.out : G) * g : G) : G ⧸ K) := by
  refine Fintype.sum_equiv (MulAction.toPerm (⟨κ, hκ⟩ : K)) _ _ fun x ↦ congrArg φ ?_
  -- the representative of `κ x` is `κ` times that of `x`, up to the stabilizer of `g K`
  have hx : ((⟨κ, hκ⟩ * x.out : K) : DecompQuotient K K g) =
      (((MulAction.toPerm (⟨κ, hκ⟩ : K)) x).out : K) := by
    rw [QuotientGroup.out_eq', MulAction.toPerm_apply]
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  have h := conj_mem_of_mk_eq g hx
  rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
  simpa [mul_assoc] using h

variable [IsHeckeTriple Δ K K]

private theorem linearMap_comp_sum {k M₁ M₂ M₃ ι : Type*} [CommRing k] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [Module k M₁] [Module k M₂] [Module k M₃] (s : Finset ι)
    (f : M₂ →ₗ[k] M₃) (g : ι → M₁ →ₗ[k] M₂) : f ∘ₗ ∑ i ∈ s, g i = ∑ i ∈ s, f ∘ₗ g i :=
  LinearMap.ext fun x ↦ by simp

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
    rw [← LinearMap.comp_apply, hP, linearMap_comp_sum]
    simp only [h]
    rw [sum_smul_mk_out_mul (D.rep : G) hκ fun q ↦ T.legPullback F i q]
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
  simp only [← LinearMap.comp_assoc, linearMap_comp_sum, hφ _ (T.one_mem j), hφ _ (hD _)] at h
  simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] using h

variable [Nonempty I] [IsDirectedOrder I]

variable (T) in
omit [IsDirectedOrder I] in
/-- Every large level contains the cosets of a given double coset in its set `s_i`. -/
theorem eventually_forall_mem_legIndices (D : HeckeCoset Δ K K) :
    ∀ᶠ i in atTop, ∀ x : DecompQuotient K K (D.rep : G),
      (((x.out : G) * D.rep : G) : G ⧸ K) ∈ T.legIndices i :=
  Filter.eventually_all.2 fun x ↦ (T.eventually_translate (Δ.mul_mem
    (IsHeckeTriple.mem_of_mem_left K x.out.property) D.rep.property)
      (Classical.arbitrary I)).mono fun _ h ↦ h.1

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
descent: the endomorphism with `F(p_1) ∘ T_D = ∑_x F(p_x)`, where `D = ⊔_x x K`, on every level
whose set `s_i` contains the cosets `x K`
(`TauCeti.HeckeTower.legPullback_one_comp_heckeOperator`). -/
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

/-- Two systems of representatives of the left cosets in `K g K` give the same sums over cosets. -/
private theorem sum_eq_sum_of_isCosetSystem {M U V : Type*} [AddCommMonoid M] [Fintype U]
    [Fintype V] {g : G} {b : U → G} {c : V → G} (hb : K.IsCosetSystem K g b)
    (hc : K.IsCosetSystem K g c) (φ : G ⧸ K → M) :
    ∑ u, φ (b u : G ⧸ K) = ∑ v, φ (c v : G ⧸ K) := by
  have hr : Set.range (fun u ↦ (b u : G ⧸ K)) = Set.range fun v ↦ (c v : G ⧸ K) :=
    (Subgroup.isCosetSystem_iff_injective_and_range_eq.1 hb).2.trans
      (Subgroup.isCosetSystem_iff_injective_and_range_eq.1 hc).2.symm
  refine Fintype.sum_equiv ((Equiv.ofInjective _ hb.injective).trans
    ((Equiv.subtypeEquivProp (congrArg (fun s x ↦ x ∈ s) hr)).trans
      (Equiv.ofInjective _ hc.injective).symm)) _ _ fun u ↦
      congrArg φ (Eq.symm ?_)
  exact Equiv.apply_ofInjective_symm hc.injective _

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
  rw [legPullback_one_comp_heckeOperator hF _ fun x ↦ ?_]
  · exact sum_eq_sum_of_isCosetSystem hc hb fun q ↦ T.legPullback F i q
  · -- the coset of `x` is one of the `b_u K`
    have hx := Set.mem_range_self (f := fun x : DecompQuotient K K
      ((HeckeCoset.mk K K g).rep : G) ↦ (((x.out : G) * (HeckeCoset.mk K K g).rep : G) : G ⧸ K)) x
    rw [(Subgroup.isCosetSystem_iff_injective_and_range_eq.1 hc).2,
      ← (Subgroup.isCosetSystem_iff_injective_and_range_eq.1 hb).2] at hx
    obtain ⟨u, hu⟩ := hx
    exact hu ▸ hbi u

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
/-- Composition on the right with an endomorphism `t` of `F(Z)`, on `S ⊗ Hom(F(Z), F(W_i))`:
`c ⊗ u ↦ c ⊗ (u ∘ t)`. -/
def rightComp (S : Type*) [CommRing S] (i : I) (t : Module.End k (F.obj (op T.base))) :
    S ⊗[ℤ] (F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) →ₗ[S]
      S ⊗[ℤ] (F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) :=
  (LinearMap.lcomp k (F.obj (op (T.cover i))) t).toAddMonoidHom.toIntLinearMap.baseChange S

/-- `(c ⊗ u) t = c ⊗ (u ∘ t)`. -/
@[simp]
theorem rightComp_tmul (S : Type*) [CommRing S] (i : I) (t : Module.End k (F.obj (op T.base)))
    (c : S) (u : F.obj (op T.base) →ₗ[k] F.obj (op (T.cover i))) :
    T.rightComp F S i t (c ⊗ₜ u) = c ⊗ₜ (u ∘ₗ t) :=
  (rfl)

@[simp]
theorem rightComp_one (S : Type*) [CommRing S] (i : I) : T.rightComp F S i 1 = LinearMap.id := by
  ext u
  simp [Module.End.one_eq_id]

theorem rightComp_mul (S : Type*) [CommRing S] (i : I) (t t' : Module.End k (F.obj (op T.base))) :
    T.rightComp F S i (t * t') = T.rightComp F S i t' ∘ₗ T.rightComp F S i t := by
  ext u
  simp [Module.End.mul_eq_comp, LinearMap.comp_assoc]

variable [IsHeckeTriple Δ K K] [Nonempty I] [IsDirectedOrder I]

/-- **The multiplication rule**: for a double coset `D` and an element `m` of the free module on
`Δ / K`, `P_i(m D) = P_i(m) T_D` on all large levels `i`. -/
theorem eventually_legSum_op_single_smul (hF : T.HasDescent F) {S : Type*} [CommRing S]
    (D : HeckeCoset Δ K K) (m : LeftCosetModule Δ K S) :
    ∀ᶠ i in atTop, T.legSum F S i (MulOpposite.op (HeckeCosetModule.single S D 1) • m) =
      T.rightComp F S i (heckeOperator hF D) (T.legSum F S i m) := by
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
    simp only [legSum_single_mk, rightComp_tmul, hi, TensorProduct.tmul_sum, mul_assoc]

/-- **The word identity**: a product `D_1 ⋯ D_r` of double cosets in the Hecke ring acts on the
sums of legs as the product `T_{D_1} ⋯ T_{D_r}` of the operators, on all large levels. -/
theorem eventually_legSum_op_prod_smul (hF : T.HasDescent F) {S : Type*} [CommRing S]
    (L : List (HeckeCoset Δ K K)) (m : LeftCosetModule Δ K S) :
    ∀ᶠ i in atTop, T.legSum F S i
        (MulOpposite.op (L.map fun D ↦ HeckeCosetModule.single S D 1).prod • m) =
      T.rightComp F S i (L.map (heckeOperator hF)).prod (T.legSum F S i m) := by
  induction L generalizing m with
  | nil => simp
  | cons D L ih =>
    filter_upwards [ih (MulOpposite.op (HeckeCosetModule.single S D 1) • m),
      eventually_legSum_op_single_smul hF D m] with i h₁ h₂
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, MulOpposite.op_mul,
      mul_smul, h₁, h₂, rightComp_mul, LinearMap.comp_apply]

/-- **The operators of commuting double cosets commute.** -/
theorem commute_heckeOperator (hF : T.HasDescent F) {D D' : HeckeCoset Δ K K}
    (h : Commute (HeckeCosetModule.single ℤ D 1) (HeckeCosetModule.single ℤ D' 1)) :
    Commute (heckeOperator hF D) (heckeOperator hF D') := by
  -- compare the words `D D'` and `D' D`, applied to the coset `K`, on a deep level
  obtain ⟨i, h₁, h₂⟩ := ((eventually_legSum_op_prod_smul hF [D, D']
    (Finsupp.single (HeckeCoset.mk ⊥ K 1) (1 : ℤ))).and (eventually_legSum_op_prod_smul hF [D', D]
      (Finsupp.single (HeckeCoset.mk ⊥ K 1) (1 : ℤ)))).exists
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    legSum_single_mk, rightComp_tmul, OneMemClass.coe_one] at h₁ h₂
  rw [h.eq, h₂] at h₁
  have h₃ := congrArg (TensorProduct.lid ℤ _) h₁
  simp only [TensorProduct.lid_tmul, one_smul] at h₃
  exact ((LinearMap.cancel_left (hF.injective i)).1 h₃).symm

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
