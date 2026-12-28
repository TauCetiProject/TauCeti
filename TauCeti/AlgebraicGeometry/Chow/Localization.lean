/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.OpenRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.RatEquivClosure
import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# The localization sequence for Chow groups

Let `k` be a field, `X` a scheme locally of finite type over `k`, `j : U ⟶ X` an open immersion
and `i : Z ⟶ X` a closed immersion whose image is the complement of the image of `j`. This file
proves that the sequence of Chow groups

`CH_n(Z) → CH_n(X) → CH_n(U) → 0`

of pushforward along `i` and restriction along `j` is exact (Fulton, *Intersection Theory*,
Proposition 1.8; [Stacks, Lemma 42.19.3](https://stacks.math.columbia.edu/tag/02RX)). The
cycle-level sequence is `Chow.range_cyclesPushforward_eq_ker_cyclesRestrict`; what is added here is
the behaviour of rational equivalence under restriction to `U` and under closure in `X`.

* `Chow.cyclesRestrict_mem_ratEquiv`: restriction of cycles to `U` preserves rational
  equivalence.
* `Chow.ChowGroup.restrict k j`: the restriction `CH_n(X) →+ CH_n(U)`, with
  `Chow.ChowGroup.restrict_cycleClass`, `Chow.ChowGroup.restrict_id`,
  `Chow.ChowGroup.restrict_comp` and `Chow.ChowGroup.restrict_surjective`.
* `Chow.ChowGroup.exact_pushforward_restrict`: the **localization sequence**: the sequence
  `CH_n(Z) → CH_n(X) → CH_n(U)` is exact; with `Chow.ChowGroup.restrict_surjective` this is the
  exactness of `CH_n(Z) → CH_n(X) → CH_n(U) → 0`.

## Implementation notes

Two constructions on families of rational functions carry the proofs:

* the restriction `(W_a ∩ U, r_a|_{W_a ∩ U})` to `U` of a family `(W_a, r_a)` on `X`, obtained by
  intersecting the members with `U` and discarding those disjoint from `U`. Its cycle is the
  restriction of the cycle of the family, since orders of vanishing are local;
* the closure `Chow.RatEquivFamily.closure` in `X` of a family `(W_b, r_b)` on `U`: the
  scheme-theoretic images of the immersions `W_b ⟶ U ⟶ X`, which contain `W_b` as a dense open
  subscheme, with the same rational functions. Its cycle restricts to the cycle of the original
  family.
-/

public section

open AlgebraicGeometry Order CategoryTheory CategoryTheory.Limits Topology

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X U V : Scheme.{u}}
  [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

namespace RatEquivFamily

variable {n : ℤ}

section Restrict

variable (j : U ⟶ X) [IsOpenImmersion j] (F : RatEquivFamily X n)

/-- A member of a family meeting an open subscheme meets it in an integral scheme. -/
private lemma isIntegral_pullback (a : F.ι) [Nonempty ↥(pullback (F.i a) j)] :
    IsIntegral (pullback (F.i a) j) :=
  isIntegral_of_isOpenImmersion (pullback.fst (F.i a) j)

/-- The restriction of a family to an open subscheme `j : U ⟶ X`: the members `W_a` meeting `U`,
intersected with `U` (the pullbacks of `i_a` along `j`), with the restrictions of the rational
functions. -/
private noncomputable def restrict : RatEquivFamily U n where
  ι := {a : F.ι // Nonempty ↥(pullback (F.i a) j)}
  W a := pullback (F.i a.val) j
  i a := pullback.snd (F.i a.val) j
  isIntegral a :=
    haveI : Nonempty ↥(pullback (F.i a.val) j) := a.property
    isIntegral_pullback j F a.val
  genericPoint_mem a := by
    have : Nonempty ↥(pullback (F.i a.val) j) := a.property
    have := isIntegral_pullback j F a.val
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (pullback.snd (F.i a.val) j),
      ← height_apply_of_surjectiveOnStalks k j, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion, Scheme.Hom.height_apply_eq_height]
    exact mem_pointsOfDimension.mp (F.genericPoint_mem a.val)
  r a :=
    haveI : Nonempty ↥(pullback (F.i a.val) j) := a.property
    haveI := isIntegral_pullback j F a.val
    haveI := (pullback.fst (F.i a.val) j).isDominant_of_isOpenMap
      (pullback.fst (F.i a.val) j).isOpenEmbedding.isOpenMap
    Units.map (pullback.fst (F.i a.val) j).functionFieldMap.hom (F.r a.val)
  locallyFinite := by
    simp_rw [Scheme.Pullback.range_snd]
    exact (F.locallyFinite.preimage_continuous j.continuous).comp_injective Subtype.val_injective

variable {j F} in
/-- On `U`, the summands of the restricted family are the restrictions of the summands. -/
private lemma component_restrict_apply [IsLocallyNoetherian X] [IsLocallyNoetherian U]
    (a : {a : F.ι // Nonempty ↥(pullback (F.i a) j)}) (u : U) :
    (F.restrict k j).component a u = F.component a.val (j u) := by
  by_cases hu : u ∈ Set.range (pullback.snd (F.i a.val) j)
  · obtain ⟨p, rfl⟩ := hu
    have : Nonempty ↥(pullback (F.i a.val) j) := a.property
    have := isIntegral_pullback j F a.val
    have := (pullback.fst (F.i a.val) j).isDominant_of_isOpenMap
      (pullback.fst (F.i a.val) j).isOpenEmbedding.isOpenMap
    have h : j (pullback.snd (F.i a.val) j p) = F.i a.val (pullback.fst (F.i a.val) j p) := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    refine ((F.restrict k j).component_apply a p).trans ?_
    rw [h, component_apply]
    simp only [restrict, Units.coe_map, MonoidHom.coe_ofClass]
    exact (pullback.fst (F.i a.val) j).ord_functionFieldMap_of_isIso_stalkMap (w := p) _
  · rw [(F.restrict k j).component_apply_eq_zero_of_notMem_range a hu, eq_comm]
    rw [Scheme.Pullback.range_snd, Set.mem_preimage] at hu
    exact F.component_apply_eq_zero_of_notMem_range a.val hu

/-- **Restriction of a rational equivalence.** The cycle of the restriction of a family to an open
subscheme `j : U ⟶ X` is the restriction of its cycle: `(Σ_a (i_a)_* div r_a)|_U` is
`Σ_a (W_a ∩ U ⟶ U)_* div (r_a|_{W_a ∩ U})`. -/
private lemma cycle_restrict [IsLocallyNoetherian X] [IsLocallyNoetherian U] :
    (F.restrict k j).cycle =
      Function.locallyFinsupp.comap j j.continuous j.isOpenEmbedding.injective F.cycle := by
  ext u
  rw [cycle_apply, Function.locallyFinsupp.comap_apply, cycle_apply]
  refine (finsum_congr fun a ↦ component_restrict_apply k a u).trans ?_
  classical
  refine (finsum_subtype_eq_finsum_cond (f := fun a ↦ F.component a (j u)) _).trans
    (finsum_congr fun a ↦ ?_)
  rw [finsum_eq_if]
  split_ifs with ha
  · rfl
  · rw [not_nonempty_iff, Scheme.isEmpty_pullback_iff] at ha
    exact (F.component_apply_eq_zero_of_notMem_range a (ha.notMem_of_mem_right ⟨u, rfl⟩)).symm

end Restrict

end RatEquivFamily

section ChowGroup

variable (j : U ⟶ X) [IsOpenImmersion j] [IsLocallyNoetherian X] [IsLocallyNoetherian U] {n : ℤ}

/-- Restriction of cycles to an open subscheme preserves rational equivalence: the restriction of
`Σ_a (i_a)_* div r_a` is the cycle of the restricted family. -/
lemma cyclesRestrict_mem_ratEquiv {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesRestrict k j α ∈ RatEquiv U n := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  refine mem_ratEquiv_iff.mpr ⟨F.restrict k j, Function.locallyFinsuppWithin.ext fun u ↦ ?_⟩
  rw [F.cycle_restrict k j, Function.locallyFinsupp.comap_apply, cyclesRestrict_apply, hF]

namespace ChowGroup

/-- The restriction `CH_n(X) →+ CH_n(U)` of Chow groups along an open immersion over a field,
induced by the restriction of cycles `[V] ↦ [V ∩ U]`. -/
noncomputable def restrict : ChowGroup X n →+ ChowGroup U n :=
  lift (cycleClass.comp (cyclesRestrict k j)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesRestrict_mem_ratEquiv k j hα)

/-- The restriction of the class of a cycle is the class of its restriction. -/
@[simp]
lemma restrict_cycleClass (α : cyclesOfDimension X n) :
    restrict k j (cycleClass α) = cycleClass (cyclesRestrict k j α) :=
  lift_cycleClass _ _ α

/-- Restriction commutes with the identification of Chow groups in equal dimensions. -/
@[simp]
lemma restrict_congr {n' : ℤ} (h : n = n') (a : ChowGroup X n) :
    restrict k j (congr h a) = congr h (restrict k j a) := by
  subst h
  simp

variable (X) in
/-- Restriction along the identity is the identity. -/
@[simp]
lemma restrict_id : restrict k (𝟙 X) = AddMonoidHom.id (ChowGroup X n) := by
  ext α
  simp [cyclesRestrict_id]

/-- Restriction of Chow groups is functorial: `(j' ≫ j)^* = j'^* ∘ j^*`. -/
lemma restrict_comp [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [IsLocallyNoetherian V] (j' : V ⟶ U) [IsOpenImmersion j'] :
    restrict k (j' ≫ j) = (restrict k j').comp (restrict k j : ChowGroup X n →+ _) := by
  ext α
  simp [cyclesRestrict_comp]

/-- Restriction of Chow groups to an open subscheme is surjective. -/
lemma restrict_surjective : Function.Surjective (restrict k j : ChowGroup X n → ChowGroup U n) := by
  intro β
  obtain ⟨β, rfl⟩ := cycleClass_surjective β
  obtain ⟨α, rfl⟩ := cyclesRestrict_surjective k j β
  exact ⟨cycleClass α, restrict_cycleClass k j α⟩

/-- **The localization sequence for Chow groups.** If the image of a closed immersion `i : Z ⟶ X`
is the complement of the image of an open immersion `j : U ⟶ X`, of schemes locally of finite type
over a field, then the sequence `CH_n(Z) → CH_n(X) → CH_n(U)` of pushforward along `i` and
restriction along `j` is exact; restriction is moreover surjective
(`Chow.ChowGroup.restrict_surjective`). A cycle on `X` whose restriction to `U` is rationally
equivalent to zero differs from a cycle supported on `Z` by the closure in `X` of that rational
equivalence (Fulton, *Intersection Theory*, Proposition 1.8; Stacks, Lemma 42.19.3 (02RX)). -/
@[stacks 02RX]
theorem exact_pushforward_restrict {Z : Scheme.{u}} [IsLocallyNoetherian Z] (i : Z ⟶ X)
    [IsClosedImmersion i] (hij : Set.range i = (Set.range j)ᶜ) :
    Function.Exact (pushforward i : ChowGroup Z n →+ ChowGroup X n) (restrict k j) := by
  have hexact := range_cyclesPushforward_eq_ker_cyclesRestrict k i j hij (n := n)
  intro y
  obtain ⟨α, rfl⟩ := cycleClass_surjective y
  rw [restrict_cycleClass, cycleClass_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨G, hG⟩ := mem_ratEquiv_iff.mp h
    -- the closure in `X` of the rational equivalence `G` on `U`
    let G' : RatEquivFamily X n := G.closure j (d := 0)
      (fun u ↦ by rw [height_apply_of_surjectiveOnStalks k j, Nat.cast_zero, add_zero]) (by simp)
    let γ : cyclesOfDimension X n := ⟨G'.cycle, G'.cycle_mem_cyclesOfDimension k⟩
    have hγ : γ ∈ RatEquiv X n := mem_ratEquiv_iff.mpr ⟨G', rfl⟩
    have hres : α - γ ∈ (cyclesRestrict k j (n := n)).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      refine Subtype.ext (Function.locallyFinsuppWithin.ext fun u ↦ ?_)
      rw [cyclesRestrict_apply, cyclesRestrict_apply]
      calc (α : AlgebraicCycle X ℤ) (j u) = G.cycle u := by rw [hG, cyclesRestrict_apply]
        _ = _ := (G.cycle_closure_apply j _ _ u).symm
    rw [← hexact] at hres
    obtain ⟨β, hβ⟩ := hres
    refine ⟨cycleClass β, ?_⟩
    rw [pushforward_cycleClass, hβ, map_sub, cycleClass_eq_zero_iff.mpr hγ, sub_zero]
  · rintro ⟨β, hβ⟩
    obtain ⟨β, rfl⟩ := cycleClass_surjective β
    rw [pushforward_cycleClass, cycleClass_eq_cycleClass_iff] at hβ
    have hzero : cyclesRestrict k j (cyclesPushforward i β) = 0 :=
      AddMonoidHom.mem_ker.mp (hexact ▸ ⟨β, rfl⟩)
    have := cyclesRestrict_mem_ratEquiv k j (neg_mem hβ)
    rwa [neg_sub, map_sub, hzero, sub_zero] at this

end ChowGroup

end ChowGroup

end TauCeti.AlgebraicGeometry.Chow

