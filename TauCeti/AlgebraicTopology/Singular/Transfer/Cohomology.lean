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
  -- Evaluation of `Module.Dual.transpose` is definitionally the displayed right-hand side.
  rfl

/-- Transfer after pullback along a constant `d`-sheeted covering is multiplication by `d`. -/
theorem cohomologyTransfer_pullback (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card ↥(p ⁻¹' {b}) = d)
    (n : ℕ) (x : Hk B n) : hp.cohomologyTransfer hfin n (pull p n x) = d • x := by
  apply (B.singularCohomologyDualEquiv n).injective
  ext z
  have h := hp.homologyMap_singularTransfer_comp_homologyMap hfin Kmod hd n
  let z' : ↑(HomologicalComplex.homology ((TopCat.toSSet.obj B).chainComplex Kmod) n) := z
  have hz := LinearMap.congr_fun (congrArg (fun f => f.hom) h) z'
  -- Evaluate the categorical `ℕ`-multiple of the identity in the underlying module.
  change (SSet.homologyMap (TopCat.toSSet.map p) Kmod n).hom
    ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Kmod) n).hom z') = d • z' at hz
  rw [cohomologyTransfer_eval, TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    Module.Dual.transpose_apply]
  change (B.singularCohomologyDualEquiv n x)
      ((SSet.homologyMap (TopCat.toSSet.map p) Kmod n).hom
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Kmod) n).hom z')) =
    (B.singularCohomologyDualEquiv n (d • x)) z'
  rw [hz, map_nsmul]
  change (B.singularCohomologyDualEquiv n x) (d • z') =
    d • (B.singularCohomologyDualEquiv n x) z'
  exact map_nsmul (B.singularCohomologyDualEquiv n x) d z'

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
  have hhom := h.homologyMap_comp_singularTransfer Kmod n
  let z' : ↑(HomologicalComplex.homology ((TopCat.toSSet.obj E).chainComplex Kmod) n) := z
  have hhom' := congrArg (fun f => f.hom) hhom
  rw [ModuleCat.hom_comp] at hhom'
  have hsum :
      (∑ g : G, SSet.homologyMap (TopCat.toSSet.map (h.deckMap g)) Kmod n).hom =
        ∑ g : G, (SSet.homologyMap (TopCat.toSSet.map (h.deckMap g)) Kmod n).hom :=
    ModuleCat.hom_sum _ Finset.univ
  rw [hsum] at hhom'
  have hz := LinearMap.congr_fun hhom' z'
  simp only [LinearMap.comp_apply] at hz
  -- Evaluate the categorical finite sum in the underlying module.
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
  change (B.singularCohomologyDualEquiv n
      (h.isCoveringMap.cohomologyTransfer h.finite_fiber n x))
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj Kmod).map p).hom z) =
    (E.singularCohomologyDualEquiv n (∑ g : G, pull (h.deckMap g) n x)) z
  rw [IsCoveringMap.cohomologyTransfer_eval]
  change (E.singularCohomologyDualEquiv n x)
      ((HomologicalComplex.homologyMap
        (h.isCoveringMap.singularTransfer h.finite_fiber Kmod) n).hom
          ((SSet.homologyMap (TopCat.toSSet.map p) Kmod n).hom z')) =
    (E.singularCohomologyDualEquiv n (∑ g : G, pull (h.deckMap g) n x)) z'
  rw [hz, map_sum]
  have hmaps :
      (∑ g : G, (SSet.homologyMap (TopCat.toSSet.map (h.deckMap g)) Kmod n).hom) z' =
        ∑ g : G, (SSet.homologyMap (TopCat.toSSet.map (h.deckMap g)) Kmod n).hom z' := by
    simp
  rw [hmaps]
  change (E.singularCohomologyDualEquiv n x)
      (∑ g : G, (((singularHomologyFunctor (ModuleCat.{w} k) n).obj Kmod).map
        (h.deckMap g)).hom z) =
    (∑ g : G, E.singularCohomologyDualEquiv n (pull (h.deckMap g) n x)) z
  have hduals :
      (∑ g : G, E.singularCohomologyDualEquiv n (pull (h.deckMap g) n x)) z =
        ∑ g : G, (E.singularCohomologyDualEquiv n (pull (h.deckMap g) n x)) z := by
    simp
  rw [map_sum]
  rw [hduals]
  apply Finset.sum_congr rfl
  intro g _
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    Module.Dual.transpose_apply]
  rfl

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
    -- This is the left-inverse field of the displayed linear equivalence.
    change (2 : k)⁻¹ • h.isCoveringMap.cohomologyTransfer h.finite_fiber n (pull p n x) = x
    have hd b := (h.natCard_fiber b).trans (Nat.card_eq_fintype_card.trans hcard)
    rw [IsCoveringMap.cohomologyTransfer_pullback _ _ hd,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
    norm_num [h2]
  right_inv y := by
    apply Subtype.ext
    -- This is equality of the underlying cohomology classes in the fixed eigenspace.
    change pull p n ((2 : k)⁻¹ •
      h.isCoveringMap.cohomologyTransfer h.finite_fiber n y) = y.val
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
