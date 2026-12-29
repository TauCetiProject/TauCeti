/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.ProperInterval
public import TauCeti.AlgebraicTopology.TitsBuilding.SteinbergModule
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The poset of layers of a vector space

A *layer* of a vector space `V` over a division ring `K` is a pair of subspaces `W₀ ≤ W₁` of `V`
other than `(0, V)`. Layers are ordered by `(W₀, W₁) ≤ (W₀', W₁')` when `W₀' ≤ W₀ ≤ W₁ ≤ W₁'`. In
other words, they are the proper closed intervals of the lattice of subspaces of `V`, and the
excluded pair `(0, V)` would be a greatest element.

The nerve of the poset of layers is, in homology, the unreduced suspension of the Tits building of
`V`. So for `V` of dimension `m ≥ 1` its reduced homology is concentrated in degree `m - 1`, where
it is the Steinberg module of `V`, compatibly with semilinear equivalences. For `m = 1` there are
two layers, `(0, 0)` and `(V, V)`, which are not comparable, and all automorphisms of `V` fix both.
For `V = 0` there are no layers.

Let `R` be a Dedekind domain with field of fractions `K`, and `P` a projective `R`-module of rank
`m`. The poset of layers of `P ⊗ K` describes the category of the objects of rank less than `m` over
`P` in Quillen's Q-construction, so its homology governs the filtration of the Q-construction by
rank.

## Main declarations

* `TauCeti.LayerPoset K V`: the poset of layers of `V`.
* `TauCeti.LayerPoset.map`: the order isomorphism given by a semilinear equivalence.
* `TauCeti.LayerPoset.glAction`: the action of the linear automorphisms of `V`.
* `TauCeti.LayerPoset.equivBoolOfFinrankEqOne`: a line has exactly two layers.
* `TauCeti.LayerPoset.exactAt_augmentedChainComplex_nerve`: the reduced homology of the nerve of
  the poset of layers vanishes outside degree `finrank K V - 1`.
* `TauCeti.LayerPoset.homologyIsoSteinbergModule`: in that degree it is the Steinberg module, and
  `TauCeti.LayerPoset.homologyIsoSteinbergModule_hom_congr_hom` is its equivariance;
  `TauCeti.LayerPoset.homologyIsoSteinbergModule_hom_coefficientMap` is its naturality in the
  coefficients.

The cover of the layers by those with `W₀ ≠ 0` and those with `W₁ ≠ V` is
`TauCeti.ProperInterval.lowerPart_sup_upperPart`.

## References

* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Section 1.
* B. Kahn, *Around Quillen's theorem A*, arXiv:1108.2441v3, Section 4.3.
* F. Sun, *Algebraic K-theory and modular symbols*, arXiv:1604.04700v1, pp. 5–6.
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe v v' u'

namespace TauCeti

/-- The poset of layers of a vector space `V`: the pairs of subspaces `W₀ ≤ W₁` other than `(0, V)`,
where `(W₀, W₁) ≤ (W₀', W₁')` when `W₀' ≤ W₀` and `W₁ ≤ W₁'`. -/
abbrev LayerPoset (K : Type*) (V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] : Type _ :=
  ProperInterval (Submodule K V)

namespace LayerPoset

section Map

variable {K L M V W X : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup X] [Module M X]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : L →+* M} {τ' : M →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {ρ : K →+* M} {ρ' : M →+* K} [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]
  [RingHomCompTriple σ τ ρ] [RingHomCompTriple τ' σ' ρ']

/-- A semilinear equivalence sends a layer `(W₀, W₁)` to the layer of the images of `W₀` and `W₁`.
-/
def map (e : V ≃ₛₗ[σ] W) : LayerPoset K V ≃o LayerPoset L W :=
  (Submodule.orderIsoMapComap e).properInterval

/-- The map of layers is that of proper intervals induced by the isomorphism of the lattices of
subspaces. -/
lemma map_def (e : V ≃ₛₗ[σ] W) : map e = (Submodule.orderIsoMapComap e).properInterval := (rfl)

@[simp]
lemma fst_map_apply (e : V ≃ₛₗ[σ] W) (I : LayerPoset K V) :
    (map e I).val.fst = I.val.fst.map (e : V →ₛₗ[σ] W) := by
  simp [map]

@[simp]
lemma snd_map_apply (e : V ≃ₛₗ[σ] W) (I : LayerPoset K V) :
    (map e I).val.snd = I.val.snd.map (e : V →ₛₗ[σ] W) := by
  simp [map]

@[simp]
lemma map_refl : map (LinearEquiv.refl K V) = .refl _ := by
  ext <;> simp

@[simp]
lemma map_trans (e : V ≃ₛₗ[σ] W) (e' : W ≃ₛₗ[τ] X) :
    map (e.trans e' : V ≃ₛₗ[ρ] X) = (map e).trans (map e') := by
  ext <;> simp

@[simp]
lemma map_symm (e : V ≃ₛₗ[σ] W) : (map e).symm = map e.symm := by
  rw [map_def, map_def, OrderIso.properInterval_symm]
  exact congrArg _ (OrderIso.ext (funext (Submodule.orderIsoMapComap_symm_apply' e)))

variable (K V) in
/-- The action of the linear automorphisms of `V` on the poset of layers of `V`. -/
def glAction : (V ≃ₗ[K] V) →* (LayerPoset K V ≃o LayerPoset K V) where
  toFun e := map e
  map_one' := map_refl
  map_mul' e e' := map_trans e' e

@[simp]
lemma glAction_apply (e : V ≃ₗ[K] V) : glAction K V e = map e := (rfl)

/-- The layers of a line are not comparable with each other. -/
lemma le_iff_eq_of_finrank_eq_one (h : finrank K V = 1) {I J : LayerPoset K V} :
    I ≤ J ↔ I = J :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.le_iff_eq

/-- A line `V` has exactly two layers: `(0, 0)`, which corresponds to `false`, and `(V, V)`, which
corresponds to `true`. -/
def equivBoolOfFinrankEqOne (h : finrank K V = 1) : LayerPoset K V ≃ Bool :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.equivBool _

@[simp]
lemma equivBoolOfFinrankEqOne_symm_apply_false (h : finrank K V = 1) :
    ((equivBoolOfFinrankEqOne h).symm false).val = .pure ⊥ :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.equivBool_symm_apply_false

@[simp]
lemma equivBoolOfFinrankEqOne_symm_apply_true (h : finrank K V = 1) :
    ((equivBoolOfFinrankEqOne h).symm true).val = .pure ⊤ :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.equivBool_symm_apply_true

@[simp]
lemma equivBoolOfFinrankEqOne_apply_eq_true_iff (h : finrank K V = 1) {I : LayerPoset K V} :
    equivBoolOfFinrankEqOne h I = true ↔ I.val.fst = ⊤ :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.equivBool_apply_eq_true_iff

@[simp]
lemma equivBoolOfFinrankEqOne_apply_eq_false_iff (h : finrank K V = 1) {I : LayerPoset K V} :
    equivBoolOfFinrankEqOne h I = false ↔ I.val.fst = ⊥ :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  ProperInterval.equivBool_apply_eq_false_iff

/-- The identification of the layers of a line with two points is compatible with semilinear
equivalences. In particular the automorphisms of a line fix both of its layers. -/
@[simp]
lemma equivBoolOfFinrankEqOne_map_apply (e : V ≃ₛₗ[σ] W) (h : finrank L W = 1)
    (I : LayerPoset K V) :
    equivBoolOfFinrankEqOne h (map e I) =
      equivBoolOfFinrankEqOne (e.finrank_eqₛₗ.trans h) I :=
  have := isSimpleModule_iff_finrank_eq_one.2 h
  have := isSimpleModule_iff_finrank_eq_one.2 (e.finrank_eqₛₗ.trans h)
  (Submodule.orderIsoMapComap e).equivBool_properInterval_apply I

end Map

variable {K : Type*} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A] [Abelian A] [AB4OfSize.{v} A] (R : A)

variable (K V) in
/-- The reduced homology of the nerve of the poset of layers of `V` vanishes outside degree
`finrank K V - 1`; the degrees of the augmented chain complex are larger by one. If `V` is
infinite-dimensional, then `finrank K V = 0` and the theorem gives the vanishing in all degrees
`≥ 0`; the case `k = 0` excluded by `hk` is then `SSet.augmentedChainComplex_exactAt_zero`. -/
theorem exactAt_augmentedChainComplex_nerve {k : ℕ} (hk : k ≠ finrank K V) :
    ((nerve (LayerPoset K V)).augmentedChainComplex R).ExactAt k := by
  obtain h | h := subsingleton_or_nontrivial V
  · obtain _ | n := k
    · exact (hk finrank_zero_of_subsingleton.symm).elim
    · exact SSet.augmentedChainComplex_exactAt_succ_of_not_nonempty _
        (mt nerveEquiv.nonempty_congr.1 (not_nonempty_iff.2 inferInstance)) R n
  obtain _ | n := k
  · have : (nerve (LayerPoset K V)).Nonempty := nerveEquiv.nonempty_congr.2 inferInstance
    exact SSet.augmentedChainComplex_exactAt_zero _ R
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine IsZero.of_iso ?_ (ProperInterval.augmentedHomologyIso (Submodule K V) R n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases hn : n = finrank K V - 1
  · -- The remaining case is `n = 0` with `V` infinite-dimensional, whose building is nonempty.
    have hV : ¬ Module.Finite K V := fun _ ↦ hk (by have := finrank_pos (R := K) (M := V); lia)
    obtain rfl : n = 0 := by rw [hn, finrank_of_not_finite hV]
    have := titsBuilding.nonempty_iff.2 (Cardinal.one_lt_aleph0.trans_le
      (not_lt.1 (mt rank_lt_aleph0_iff.1 hV)))
    exact SSet.augmentedChainComplex_exactAt_zero _ R
  · exact exactAt_augmentedChainComplex_titsBuilding K V R hn

/-- **The homology of the poset of layers is the Steinberg module.** For `V` of dimension `n + 1`,
the reduced homology of the nerve of the poset of layers of `V` in degree `n` is the Steinberg
module of `V`. For `n = 0` this is the reduced homology of two points, and the Steinberg module
is `R`. -/
def homologyIsoSteinbergModule {n : ℕ} (h : finrank K V = n + 1) :
    ((nerve (LayerPoset K V)).augmentedChainComplex R).homology (n + 1) ≅ steinbergModule K V R :=
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by lia)
  ProperInterval.augmentedHomologyIso (Submodule K V) R n ≪≫
    (steinbergModule.homologyIso R (by lia)).symm

/-- The identification with the Steinberg module is the suspension isomorphism, followed by the
description of the Steinberg module as the reduced homology of the Tits building. -/
lemma homologyIsoSteinbergModule_def [Nontrivial V] {n : ℕ} (h : finrank K V = n + 1) :
    homologyIsoSteinbergModule R h =
      ProperInterval.augmentedHomologyIso (Submodule K V) R n ≪≫
        (steinbergModule.homologyIso R (by lia)).symm := (rfl)

/-- The identification of the homology of the poset of layers with the Steinberg module is
compatible with semilinear equivalences. In particular it is equivariant for the action of the
linear automorphisms of `V`. -/
@[reassoc (attr := simp)]
lemma homologyIsoSteinbergModule_hom_congr_hom {L : Type*} {W : Type v} [DivisionRing L]
    [AddCommGroup W] [Module L W] {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) {n : ℕ} (h : finrank K V = n + 1) :
    (homologyIsoSteinbergModule R h).hom ≫ (steinbergModule.congr R e).hom =
      HomologicalComplex.homologyMap
          (SSet.augmentedChainComplexMap (nerveMap (map e).monotone.functor) R) (n + 1) ≫
        (homologyIsoSteinbergModule R (e.finrank_eqₛₗ.symm.trans h)).hom := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by lia)
  have : Nontrivial W := e.symm.toEquiv.nontrivial
  have hn : finrank L W - 1 = n := by rw [← e.finrank_eqₛₗ, h, Nat.add_sub_cancel]
  rw [← cancel_mono (steinbergModule.homologyIso R hn).hom]
  simp only [homologyIsoSteinbergModule_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, steinbergModule.congr_hom_homologyIso_hom,
    Iso.inv_hom_id_assoc, titsBuilding.congr_hom, map_def]
  exact (ProperInterval.homologyMap_augmentedHomologyIso_hom
    (Submodule.orderIsoMapComap e) R n).symm

/-- The identification of the homology of the poset of layers with the Steinberg module is natural
in the coefficients. -/
@[reassoc (attr := simp)]
lemma homologyIsoSteinbergModule_hom_coefficientMap {R R' : A} (φ : R ⟶ R') {n : ℕ}
    (h : finrank K V = n + 1) :
    (homologyIsoSteinbergModule R h).hom ≫ steinbergModule.coefficientMap K V φ =
      HomologicalComplex.homologyMap (((SSet.augmentedChainComplexFunctor A).map φ).app
        (nerve (LayerPoset K V))) (n + 1) ≫ (homologyIsoSteinbergModule R' h).hom := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by lia)
  have hn : finrank K V - 1 = n := by lia
  rw [← cancel_mono (steinbergModule.homologyIso R' hn).hom]
  simp only [homologyIsoSteinbergModule_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, steinbergModule.coefficientMap_homologyIso_hom,
    Iso.inv_hom_id_assoc]
  exact ProperInterval.augmentedHomologyIso_hom_coefficient_naturality (Submodule K V) φ n

end LayerPoset

end TauCeti
