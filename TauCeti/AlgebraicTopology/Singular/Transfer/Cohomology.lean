/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree

/-!
# Cohomological transfer

Over a field, transposing singular homology transfer through the Kronecker isomorphism gives a
cohomological transfer. For a covering with constant fibre cardinality `d`, transfer after
pullback is multiplication by `d`. For a quotient covering by a finite group, pullback after
transfer is the sum of all deck pullbacks.

For a quotient by a group of order two in characteristic different from two, pullback therefore
identifies the cohomology of the base with the fixed eigenspace of either nonidentity deck
transformation. Its inverse is one half of cohomological transfer.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.G, Proposition 3G.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped BigOperators

universe w

namespace IsCoveringMap

variable {k : Type w} [Field k] {E B : TopCat.{w}} {p : E ⟶ B}

local notation "Kmod" => ModuleCat.of k k
local notation "Hk" => fun X n => TopCat.singularCohomology Kmod k Kmod X n
local notation "pull" => fun f n =>
  ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := Kmod) (k := k) (M := Kmod) f n)

/-- Cohomological transfer, obtained by transposing singular homology transfer through the
Kronecker isomorphism. -/
def cohomologyTransfer (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (n : ℕ) : Hk E n →ₗ[k] Hk B n :=
  (B.singularCohomologyDualEquiv n).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (HomologicalComplex.homologyMap (hp.singularTransfer hfin Kmod) n).hom ∘ₗ
    (E.singularCohomologyDualEquiv n).toLinearMap

/-- The defining Kronecker adjunction for cohomological transfer. -/
theorem cohomologyTransfer_eval (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) (x : Hk E n)
    (z : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj Kmod).obj B)) :
    B.singularCohomologyDualEquiv n (hp.cohomologyTransfer hfin n x) z =
      E.singularCohomologyDualEquiv n x
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Kmod) n).hom z) := by
  simp only [cohomologyTransfer, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  -- The remaining goal evaluates `Module.Dual.transpose` at `z`. `Module.Dual.transpose_apply`
  -- does not rewrite it: `z` is typed in the singular homology functor's object, and the homology
  -- map of the transfer only accepts it after unfolding `singularHomologyFunctor`
  -- (`singularHomologyFunctor_obj_obj_eq_toSSet_homology` is `rfl`), so the evaluation is closed
  -- definitionally.
  rfl

/-- Transfer after pullback along a constant `d`-sheeted covering is multiplication by `d`. -/
theorem cohomologyTransfer_pullback (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card ↥(p ⁻¹' {b}) = d)
    (n : ℕ) (x : Hk B n) : hp.cohomologyTransfer hfin n (pull p n x) = d • x := by
  apply (B.singularCohomologyDualEquiv n).injective
  ext z
  -- `z` lies in the singular homology functor's object, whereas the transfer formula is stated on
  -- the homology of the singular chain complex. The two types agree only after unfolding
  -- `singularHomologyFunctor` (`singularHomologyFunctor_obj_obj_eq_toSSet_homology` is `rfl`), and
  -- no rewrite can retype a bound class, so `z'` names the same class at the formula's type.
  let z' : ↑(HomologicalComplex.homology ((TopCat.toSSet.obj B).chainComplex Kmod) n) := z
  have hz := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (hp.homologyMap_singularTransfer_comp_homologyMap hfin Kmod hd n)) z'
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at hz
  rw [cohomologyTransfer_eval, TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    Module.Dual.transpose_apply, map_nsmul]
  -- The left side is `x` evaluated on the left side of `hz`: the homology functor's map is the
  -- simplicial homology map by `singularHomologyFunctor_obj_map`, which holds by `rfl`.
  exact (congrArg (B.singularCohomologyDualEquiv n x) hz).trans (map_nsmul _ d z')

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {k : Type w} [Field k] {E B : TopCat.{w}} {p : E ⟶ B}
  {G : Type*} [Group G] [Fintype G] [MulAction G E]

local notation "Kmod" => ModuleCat.of k k
local notation "Hk" => fun X n => TopCat.singularCohomology Kmod k Kmod X n
local notation "pull" => fun f n =>
  ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := Kmod) (k := k) (M := Kmod) f n)

/-- Pullback after cohomological transfer is the sum of all deck pullbacks. -/
theorem pullback_cohomologyTransfer (h : IsQuotientCoveringMap p G)
    (n : ℕ) (x : Hk E n) :
    pull p n (h.isCoveringMap.cohomologyTransfer h.finite_fiber n x) =
      ∑ g : G, pull (h.deckMap g) n x := by
  classical
  apply (E.singularCohomologyDualEquiv n).injective
  ext z
  -- `z` lies in the singular homology functor's object, whereas the deck-transformation formula is
  -- stated on the homology of the singular chain complex. The two types agree only after unfolding
  -- `singularHomologyFunctor` (`singularHomologyFunctor_obj_obj_eq_toSSet_homology` is `rfl`), and
  -- no rewrite can retype a bound class, so `z'` names the same class at the formula's type.
  let z' : ↑(HomologicalComplex.homology ((TopCat.toSSet.obj E).chainComplex Kmod) n) := z
  have hz := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (h.homologyMap_comp_singularTransfer Kmod n)) z'
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at hz
  rw [map_sum, LinearMap.sum_apply, TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    Module.Dual.transpose_apply]
  -- Both steps evaluate through `singularHomologyFunctor_obj_map`, which holds by `rfl`: the
  -- homology functor's maps are the simplicial homology maps appearing in `hz`.
  refine (h.isCoveringMap.cohomologyTransfer_eval h.finite_fiber n x _).trans ?_
  refine (congrArg (E.singularCohomologyDualEquiv n x) hz).trans ?_
  refine (map_sum (E.singularCohomologyDualEquiv n x) _ _).trans
    (Finset.sum_congr rfl fun g _ => ?_)
  -- Evaluating the transposed homology map is the displayed composite, again through
  -- `singularHomologyFunctor_obj_map`.
  exact (congrArg (fun φ => φ z)
    (TopCat.singularCohomologyDualEquiv_singularCohomologyMap (h.deckMap g) n x)).symm

/-- For a quotient by a group of order two, pullback after transfer is the sum of the identity
and the chosen nonidentity deck pullback. -/
theorem pullback_cohomologyTransfer_of_card_eq_two (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ) (x : Hk E n) :
    pull p n (h.isCoveringMap.cohomologyTransfer h.finite_fiber n x) =
      x + pull (h.deckMap s) n x := by
  classical
  rw [h.pullback_cohomologyTransfer]
  have huniv : (Finset.univ : Finset G) = {1, s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_pair hs.symm]
  rw [huniv, Finset.sum_pair hs.symm, h.deckMap_one]
  simp

/-- Every deck transformation of a quotient by a group of order two acts involutively on
cohomology. -/
theorem involutive_deckPullback (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) :
    Function.Involutive (pull (h.deckMap s) n) := by
  have hh : h.deckMap s ≫ h.deckMap s = 𝟙 E := by
    ext x
    exact h.involutive_deckMap hcard s x
  intro x
  exact TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id hh x

/-- Pullback identifies the base with the fixed deck eigenspace for a two-sheeted quotient in
characteristic different from two. Its inverse is one half of cohomological transfer. -/
@[expose]
def cohomologyEquivFixed (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (h2 : (2 : k) ≠ 0) (n : ℕ) :
    Hk B n ≃ₗ[k] Module.End.eigenspace (pull (h.deckMap s) n) 1 where
  toLinearMap := LinearMap.codRestrict _ (pull p n) fun x => by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have hh := TopCat.singularCohomologyMap_comp (R := Kmod) (k := k) (M := Kmod)
      (h.deckMap s) p n
    rw [h.deckMap_comp_projection] at hh
    exact (ConcreteCategory.congr_hom hh x).symm
  invFun y := (2 : k)⁻¹ • h.isCoveringMap.cohomologyTransfer h.finite_fiber n y
  left_inv x := by
    dsimp only [LinearMap.toFun_eq_coe, LinearMap.codRestrict_apply]
    have hd b := (h.natCard_fiber b).trans (Nat.card_eq_fintype_card.trans hcard)
    rw [IsCoveringMap.cohomologyTransfer_pullback _ _ hd,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
    norm_num [h2]
  right_inv y := by
    apply Subtype.ext
    dsimp only [LinearMap.toFun_eq_coe, LinearMap.codRestrict_apply]
    have hy := Module.End.mem_eigenspace_iff.1 y.property
    rw [map_smul, h.pullback_cohomologyTransfer_of_card_eq_two hcard hs, hy, one_smul,
      ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- The fixed-space equivalence is the actual pullback after forgetting the subtype. -/
@[simp]
theorem cohomologyEquivFixed_apply_coe (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (h2 : (2 : k) ≠ 0)
    (n : ℕ) (x : Hk B n) :
    (h.cohomologyEquivFixed hcard hs h2 n x : Hk E n) = pull p n x :=
  rfl

/-- The inverse fixed-space equivalence is one half of cohomological transfer. -/
@[simp]
theorem cohomologyEquivFixed_symm_apply (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (h2 : (2 : k) ≠ 0)
    (n : ℕ) (y : Module.End.eigenspace (pull (h.deckMap s) n) 1) :
    (h.cohomologyEquivFixed hcard hs h2 n).symm y =
      (2 : k)⁻¹ • h.isCoveringMap.cohomologyTransfer h.finite_fiber n y :=
  rfl

end IsQuotientCoveringMap
