/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Rational intersection pairings of two-sheeted covers

The dual of singular homology transfer supplies a cohomological transfer. For a marked
two-sheeted quotient covering, the composites of transfer and pullback are multiplication by
two on the base and the sum of the identity and deck pullback on the cover.

Consequently pullback identifies base cohomology with the positive deck eigenspace, and half
the transfer is its inverse. For compact smooth oriented four-manifolds, the positively
oriented projection has degree two and sends the cover fundamental class to twice that of
the base. The marked orientation-preserving deck map has degree one. Cup naturality then
identifies the base intersection form with the half-scaled fixed-space pairing and makes the
positive and negative eigenspaces orthogonal.

## Main declarations

* `IsCoveringMap.rationalCohomologyTransfer`: transfer through the rational Kronecker isomorphism.
* `IsQuotientCoveringMap.rationalCohomologyEquivFixed`: pullback onto the positive deck eigenspace.
* `IsQuotientCoveringMap.rationalDeckProjection`: the averaging projections of the involution.
* `TauCeti.Manifold.Orientation.rationalIntersectionForm_fixed`: comparison with the fixed pairing.
* `TauCeti.Manifold.Orientation.rationalIntersectionForm_pos_neg`: orthogonality for the cover form.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.G, Proposition 3G.1.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, arXiv:1412.7744v2, §3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped BigOperators

local notation "Qmod" => ModuleCat.of ℚ ℚ
local notation "Hq" => fun X n => TopCat.singularCohomology Qmod ℚ Qmod X n
local notation "HqF" => fun n => Functor.obj (singularHomologyFunctor (ModuleCat ℚ) n) Qmod
local notation "pull" => fun f n =>
  ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := Qmod) (k := ℚ) (M := Qmod) f n)

namespace IsCoveringMap

variable {E B : TopCat.{0}} {p : E ⟶ B}

/-- Rational cohomological transfer, obtained by transposing singular homology transfer
through the Kronecker isomorphism. -/
def rationalCohomologyTransfer (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (n : ℕ) : Hq E n →ₗ[ℚ] Hq B n :=
  (B.singularCohomologyDualEquiv n).symm.toLinearMap ∘ₗ
    Module.Dual.transpose (HomologicalComplex.homologyMap (hp.singularTransfer hfin Qmod) n).hom ∘ₗ
    (E.singularCohomologyDualEquiv n).toLinearMap

private theorem rationalCohomologyTransfer_eval (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) (x : Hq E n) (z : (HqF n).obj B) :
    B.singularCohomologyDualEquiv n (hp.rationalCohomologyTransfer hfin n x) z =
      E.singularCohomologyDualEquiv n x
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Qmod) n).hom z) := by
  simp only [rationalCohomologyTransfer, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Transfer after pullback along a two-sheeted covering multiplies every class by two. -/
theorem rationalCohomologyTransfer_pullback (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (hd : ∀ b, Nat.card ↥(p ⁻¹' {b}) = 2)
    (n : ℕ) (x : Hq B n) : hp.rationalCohomologyTransfer hfin n (pull p n x) = (2 : ℚ) • x := by
  apply (B.singularCohomologyDualEquiv n).injective
  ext z
  have h :
      HomologicalComplex.homologyMap (hp.singularTransfer hfin Qmod) n ≫ (HqF n).map p =
        (2 : ℕ) • 𝟙 ((HqF n).obj B) :=
    hp.homologyMap_singularTransfer_comp_homologyMap hfin Qmod hd n
  have hz := ConcreteCategory.congr_hom h z
  change ((HqF n).map p).hom
    ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Qmod) n).hom z) = (2 : ℕ) • z at hz
  rw [two_nsmul] at hz
  change B.singularCohomologyDualEquiv n
    (hp.rationalCohomologyTransfer hfin n (TopCat.singularCohomologyMap p n x)) z = _
  rw [rationalCohomologyTransfer_eval, TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
  change (B.singularCohomologyDualEquiv n x) (((HqF n).map p).hom
    ((HomologicalComplex.homologyMap (hp.singularTransfer hfin Qmod) n).hom z)) = _
  rw [hz, map_add, map_smul, LinearMap.smul_apply, two_smul]

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E B : TopCat.{0}} {p : E ⟶ B} {G : Type*} [Group G] [MulAction G E]

/-- The map of the cover defined by an element of the quotient covering action. -/
@[expose] def deckMap (h : IsQuotientCoveringMap p G) (g : G) : E ⟶ E :=
  TopCat.ofHom ⟨(g • ·), h.continuous_const_smul g⟩

@[simp]
theorem deckMap_apply (h : IsQuotientCoveringMap p G) (g : G) (x : E) :
    h.deckMap g x = g • x := rfl

private theorem deckMap_comp_projection (h : IsQuotientCoveringMap p G) (g : G) :
    h.deckMap g ≫ p = p := by
  ext x
  exact h.map_smul g

variable [Fintype G]

private theorem homologyMap_comp_transfer_two (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ) :
    (HqF n).map p ≫
        HomologicalComplex.homologyMap (h.isCoveringMap.singularTransfer h.finite_fiber Qmod) n =
      𝟙 _ + (HqF n).map (h.deckMap s) := by
  classical
  have huniv : (Finset.univ : Finset G) = {1, s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_pair hs.symm]
  rw [TauCeti.singularHomologyFunctor_obj_map_eq_homologyMap Qmod n p,
    TauCeti.singularHomologyFunctor_obj_map_eq_homologyMap Qmod n (h.deckMap s)]
  change HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map p) Qmod) n ≫
    _ = _
  rw [← HomologicalComplex.homologyMap_comp, h.chainComplexMap_comp_singularTransfer,
    huniv, Finset.sum_pair hs.symm, HomologicalComplex.homologyMap_add]
  congr 1
  change SSet.homologyMap (TopCat.toSSet.map (h.deckMap 1)) Qmod n = 𝟙 _
  have h1 : h.deckMap (1 : G) = 𝟙 E := by ext x; simp
  rw [h1, CategoryTheory.Functor.map_id, SSet.homologyMap_id]

/-- Pullback after transfer is the sum of the identity and the nontrivial deck pullback. -/
theorem pullback_rationalCohomologyTransfer (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ) (x : Hq E n) :
    pull p n (h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n x) =
      x + pull (h.deckMap s) n x := by
  apply (E.singularCohomologyDualEquiv n).injective
  ext z
  have hz := ConcreteCategory.congr_hom (h.homologyMap_comp_transfer_two hcard hs n) z
  change (HomologicalComplex.homologyMap (h.isCoveringMap.singularTransfer h.finite_fiber Qmod)
    n).hom (((HqF n).map p).hom z) = z + ((HqF n).map (h.deckMap s)).hom z at hz
  change E.singularCohomologyDualEquiv n
    (TopCat.singularCohomologyMap p n
      (h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n x))
    z = E.singularCohomologyDualEquiv n (x + TopCat.singularCohomologyMap (h.deckMap s) n x) z
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap, Module.Dual.transpose_apply,
    LinearMap.comp_apply, IsCoveringMap.rationalCohomologyTransfer_eval, hz]
  rw [map_add (E.singularCohomologyDualEquiv n), LinearMap.add_apply,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
  exact map_add (E.singularCohomologyDualEquiv n x) _ _

/-- Every deck element of a two-sheeted quotient acts as an involution. -/
theorem involutive_deckMap (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) : Function.Involutive (h.deckMap s) := by
  have hs2 : s * s = 1 := by
    have hg : s ^ Fintype.card G = 1 := pow_card_eq_one
    rwa [hcard, pow_two] at hg
  intro x
  change s • (s • x) = x
  rw [← mul_smul, hs2, one_smul]

/-- The marked deck transformation of a two-sheeted quotient acts involutively on cohomology. -/
theorem involutive_deckPullback (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) :
    Function.Involutive (pull (h.deckMap s) n) := by
  have hh : h.deckMap s ≫ h.deckMap s = 𝟙 E := by
    ext x
    exact h.involutive_deckMap hcard s x
  intro x
  exact TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id hh x

/-- The actual pullback identifies the base with the positive deck eigenspace, with inverse
one half of the cohomological transfer. -/
def rationalCohomologyEquivFixed (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ) :
    Hq B n ≃ₗ[ℚ] (Module.End.eigenspace (pull (h.deckMap s) n) 1) where
  toLinearMap := LinearMap.codRestrict _ (pull p n) fun x => by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have hh := TopCat.singularCohomologyMap_comp (R := Qmod) (k := ℚ) (M := Qmod)
      (h.deckMap s) p n
    rw [h.deckMap_comp_projection] at hh
    exact (ConcreteCategory.congr_hom hh x).symm
  invFun y := (1 / 2 : ℚ) • h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n y
  left_inv x := by
    change (1 / 2 : ℚ) •
      h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n (pull p n x) = x
    have hd b := (h.natCard_fiber b).trans (Nat.card_eq_fintype_card.trans hcard)
    rw [IsCoveringMap.rationalCohomologyTransfer_pullback _ _ hd, smul_smul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
  right_inv y := by
    apply Subtype.ext
    change pull p n ((1 / 2 : ℚ) •
      h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n y) = y.val
    have hy := Module.End.mem_eigenspace_iff.1 y.property
    rw [map_smul, h.pullback_rationalCohomologyTransfer hcard hs, hy, one_smul,
      ← two_smul ℚ, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]

/-- The fixed-space equivalence applies the projection's actual pullback. -/
@[simp]
theorem rationalCohomologyEquivFixed_apply_coe (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ) (x : Hq B n) :
    (h.rationalCohomologyEquivFixed hcard hs n x : Hq E n) = pull p n x := by
  rfl

/-- The inverse of the fixed-space equivalence is half of transfer. -/
@[simp]
theorem rationalCohomologyEquivFixed_symm_apply (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1) (n : ℕ)
    (y : Module.End.eigenspace (pull (h.deckMap s) n) 1) :
    (h.rationalCohomologyEquivFixed hcard hs n).symm y =
      (1 / 2 : ℚ) • h.isCoveringMap.rationalCohomologyTransfer h.finite_fiber n y := by
  rfl

end IsQuotientCoveringMap

namespace IsQuotientCoveringMap

variable {E B : TopCat.{0}} {p : E ⟶ B} {G : Type*} [Group G] [Fintype G] [MulAction G E]

/-- The averaging projector onto the deck eigenspace of sign `ε = ±1`. -/
def rationalDeckProjection (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) {ε : ℚ} (hε : ε * ε = 1) :
    Hq E n →ₗ[ℚ] (Module.End.eigenspace (pull (h.deckMap s) n) ε) :=
  Module.End.eigenProjOfInvolutive (h.involutive_deckPullback hcard s n) hε

/-- The projector of sign `ε` averages a class with `ε` times its deck pullback. -/
theorem rationalDeckProjection_apply_coe (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) {ε : ℚ} (hε : ε * ε = 1) (x : Hq E n) :
    (h.rationalDeckProjection hcard s n hε x : Hq E n) =
      (1 / 2 : ℚ) • (x + ε • pull (h.deckMap s) n x) := by
  rw [rationalDeckProjection, Module.End.coe_eigenProjOfInvolutive_apply, invOf_eq_inv, one_div]

/-- The two deck eigenspace projections add up to the identity. -/
theorem rationalDeckProjection_add_neg (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) (x : Hq E n) :
    (h.rationalDeckProjection hcard s n (show (1 : ℚ) * 1 = 1 by norm_num) x : Hq E n) +
      (h.rationalDeckProjection hcard s n (show (-1 : ℚ) * -1 = 1 by norm_num) x : Hq E n) =
      x :=
  Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg
    (h.involutive_deckPullback hcard s n) (μ := 1) (by norm_num) (by norm_num) x

/-- The positive and negative deck eigenspaces are complementary. -/
theorem isCompl_rationalDeckEigenspaces (h : IsQuotientCoveringMap p G)
    (hcard : Fintype.card G = 2) (s : G) (n : ℕ) :
    IsCompl (Module.End.eigenspace (pull (h.deckMap s) n) 1)
      (Module.End.eigenspace (pull (h.deckMap s) n) (-1)) :=
  TauCeti.isCompl_eigenspace_one_neg_one (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0))
    (h.involutive_deckPullback hcard s n)

variable (h : IsQuotientCoveringMap p G) {s : G}

private theorem cupPairing_scale {X : TopCat.{0}} (c : ℚ) (μ : (HqF 4).obj X)
    (x y : Hq X 2) :
    X.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) (c • μ) x y =
      c * X.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ x y := by
  simp only [TopCat.singularCupPairing_apply, map_smul, smul_eq_mul]

/-- Pulling back both arguments multiplies the base cup pairing by the covering degree. -/
theorem rationalCupPairing_pullback
    (μE : (HqF 4).obj E) (μB : (HqF 4).obj B)
    (hμ : ((HqF 4).map p).hom μE = (2 : ℚ) • μB) (x y : Hq B 2) :
    E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μE (pull p 2 x) (pull p 2 y) =
      2 * B.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μB x y := by
  change E.singularCupPairing ℚ _ μE (TopCat.singularCohomologyMap p 2 x)
    (TopCat.singularCohomologyMap p 2 y) = _
  rw [TopCat.singularCupPairing_naturality]
  change B.singularCupPairing ℚ _ (((HqF 4).map p).hom μE) x y = _
  rw [hμ, cupPairing_scale]

/-- The base cup pairing is half of the cover pairing restricted along the fixed-space
equivalence, for fundamental classes normalized by the degree of the projection. -/
theorem rationalCupPairing_fixed (hcard : Fintype.card G = 2) (hs : s ≠ 1)
    (μE : (HqF 4).obj E) (μB : (HqF 4).obj B) (hμ : ((HqF 4).map p).hom μE = (2 : ℚ) • μB)
    (x y : Hq B 2) :
    B.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μB x y =
      (1 / 2 : ℚ) * E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μE
        (h.rationalCohomologyEquivFixed hcard hs 2 x)
        (h.rationalCohomologyEquivFixed hcard hs 2 y) := by
  change _ = 1 / 2 * E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μE (pull p 2 x) (pull p 2 y)
  rw [rationalCupPairing_pullback μE μB hμ]
  ring

omit [Fintype G] in
/-- The two rational deck eigenspaces are orthogonal for the cup pairing when the deck action
fixes the orientation class. -/
theorem rationalCupPairing_pos_neg (μ : (HqF 4).obj E)
    (hμ : ((HqF 4).map (h.deckMap s)).hom μ = μ)
    (x : (Module.End.eigenspace (pull (h.deckMap s) 2) 1))
    (y : (Module.End.eigenspace (pull (h.deckMap s) 2) (-1))) :
    E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ x y = 0 := by
  have hx := Module.End.mem_eigenspace_iff.1 x.property
  have hy := Module.End.mem_eigenspace_iff.1 y.property
  have hnat := TopCat.singularCupPairing_naturality ℚ (h.deckMap s)
    (show 2 + 2 = 4 from rfl) μ x.val y.val
  change E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ
      (pull (h.deckMap s) 2 x) (pull (h.deckMap s) 2 y) =
    E.singularCupPairing ℚ (show 2 + 2 = 4 from rfl)
      (((HqF 4).map (h.deckMap s)).hom μ) x.val y.val at hnat
  rw [hμ, hx, hy, one_smul, neg_one_smul, map_neg] at hnat
  linarith

end IsQuotientCoveringMap

open Set Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I 1 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [ChartedSpace F N] [IsManifold J 1 N]
  {n : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)
  (o : Manifold.Orientation I M (Fin (n + 1))) (o' : Manifold.Orientation J N (Fin (n + 1)))

private theorem localIndex_eq_one_of_orientationPreserving
    (f : C(M, N)) {x : M} (hx : IsOrientationPreservingAt o o' f x) :
    (o.toHomologicalOrientation hE).localIndex (o'.toHomologicalOrientation hF) f x = 1 := by
  rw [localIndex_toHomologicalOrientation hE hF o o' f hx.isInvertible_mfderiv,
    orientationSign_of_isOrientationPreservingAt hx]

variable {G : Type*} [Group G] [Fintype G] [MulAction G M]

/-- At every point of the base the local homological degree is the number of sheets, with the
orientations of the covering and base specified in the hypothesis. -/
theorem localDegree_twoSheetedQuotient (f : C(M, N)) (hq : IsQuotientCoveringMap f G)
    (hcard : Fintype.card G = 2) (hor : ∀ x, IsOrientationPreservingAt o o' f x) (y : N) :
    (o.toHomologicalOrientation hE).localDegree (o'.toHomologicalOrientation hF) hE f y = 2 := by
  have hf : (f ⁻¹' {y}).Finite := @Set.toFinite _ _ (hq.finite_fiber y)
  rw [HomologicalOrientation.localDegree_eq_sum_localIndex _ _ hE hF f hf]
  simp only [localIndex_eq_one_of_orientationPreserving hE hF o o' f (hor _),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Set.ncard_eq_toFinset_card (f ⁻¹' {y}) hf).symm.trans
    ((hq.natCard_fiber y).trans (Nat.card_eq_fintype_card.trans hcard))

omit [T2Space N] [Fintype G] in
/-- An orientation-preserving deck transformation has local homological degree one. -/
theorem localDegree_deckMap {f : C(M, N)} (hq : IsQuotientCoveringMap f G)
    (s : G) (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) (y : M) :
    (o.toHomologicalOrientation hE).localDegree (o.toHomologicalOrientation hE) hE
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom y = 1 := by
  let hq' : IsQuotientCoveringMap (TopCat.ofHom f) G := hq
  let g := IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq' s
  have hg : Function.Bijective g := MulAction.bijective s
  obtain ⟨x, rfl⟩ := hg.surjective y
  have hf : g.hom ⁻¹' {g x} = {x} := by
    ext z
    change g z = g x ↔ z = x
    exact ⟨fun hz => hg.injective hz, fun hz => congrArg g hz⟩
  rw [HomologicalOrientation.localDegree_eq_localIndex _ _ hE hE g.hom hf]
  exact localIndex_eq_one_of_orientationPreserving hE hE o o g.hom (hor x)

/-- The oriented projection has homological degree two on a nonempty base. -/
theorem homologicalDegree_twoSheetedQuotient [Nonempty N] (f : C(M, N))
    (hq : IsQuotientCoveringMap f G) (hcard : Fintype.card G = 2)
    (hor : ∀ x, IsOrientationPreservingAt o o' f x) :
    (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hF) hE f = 2 := by
  rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ‹Nonempty N›]
  exact localDegree_twoSheetedQuotient hE hF o o' f hq hcard hor _

omit [T2Space N] [Fintype G] in
/-- An orientation-preserving deck transformation has homological degree one
on a nonempty cover. -/
theorem homologicalDegree_deckMap [Nonempty M] {f : C(M, N)}
    (hq : IsQuotientCoveringMap f G) (s : G)
    (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) :
    (o.toHomologicalOrientation hE).degree (o.toHomologicalOrientation hE) hE
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom = 1 := by
  rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ‹Nonempty M›]
  exact localDegree_deckMap hE o hq s hor _

section Compact

variable [CompactSpace M] [CompactSpace N]

private theorem map_fundamentalClassOver_of_localDegree
    (f : C(M, N)) (d : ℤ) (hd : ∀ y, (o.toHomologicalOrientation hE).localDegree
      (o'.toHomologicalOrientation hF) hE f y = d) :
    ((HqF (n + 1)).map (TopCat.ofHom f)).hom
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ) =
      d • (o'.toHomologicalOrientation hF).fundamentalClassOver hF ℚ := by
  let a := o.toHomologicalOrientation hE
  let b := o'.toHomologicalOrientation hF
  let c : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) :
      ModuleCat.{0} ℤ) := a.mapFundamentalClass hE f
  have h : c = d • b.fundamentalClass hF := by
    have hz := b.eq_fundamentalClass hF
      (γ := c - d • b.fundamentalClass hF + b.fundamentalClass hF)
      fun y => by
        rw [map_add, map_sub, map_zsmul, show c = a.mapFundamentalClass hE f from rfl,
          a.singularHomologyToLocalHomology_mapFundamentalClass b hE,
          b.singularHomologyToLocalHomology_fundamentalClass, hd y, sub_self, zero_add]
    exact sub_eq_zero.mp (add_right_cancel (hz.trans (zero_add _).symm))
  dsimp only [c] at h
  rw [HomologicalOrientation.mapFundamentalClass_def] at h
  rw [HomologicalOrientation.fundamentalClassOver_def,
    HomologicalOrientation.fundamentalClassOver_def]
  refine (ConcreteCategory.congr_hom ((TopCat.of M).restrictScalarsHomologyMap_naturality
    (Int.castRingHom ℚ) (ModuleCat.uliftUnitToRestrictScalars _) (TopCat.ofHom f) (n + 1))
    (a.fundamentalClass hE)).symm.trans ?_
  exact (congrArg ((TopCat.of N).restrictScalarsHomologyMap (Int.castRingHom ℚ)
    (ModuleCat.uliftUnitToRestrictScalars _) (n + 1)).hom h).trans (map_zsmul _ _ _)

/-- The projection of a positively oriented two-sheeted cover sends its rational fundamental
class to twice that of the base, also for a disconnected cover. -/
theorem map_fundamentalClassOver_twoSheetedQuotient (f : C(M, N)) (hq : IsQuotientCoveringMap f G)
    (hcard : Fintype.card G = 2) (hor : ∀ x, IsOrientationPreservingAt o o' f x) :
    ((HqF (n + 1)).map (TopCat.ofHom f)).hom
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ) =
      (2 : ℚ) • (o'.toHomologicalOrientation hF).fundamentalClassOver hF ℚ := by
  simpa only [two_zsmul, two_smul] using map_fundamentalClassOver_of_localDegree hE hF o o' f 2
    (localDegree_twoSheetedQuotient hE hF o o' f hq hcard hor)

omit [CompactSpace N] [T2Space N] [Fintype G] in
/-- The marked orientation-preserving deck action fixes the rational fundamental class. -/
theorem map_fundamentalClassOver_deckMap {f : C(M, N)} (hq : IsQuotientCoveringMap f G)
    (s : G) (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) :
    ((HqF (n + 1)).map (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s)).hom
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ) =
      (o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ := by
  simpa only [one_zsmul, TopCat.ofHom_hom] using map_fundamentalClassOver_of_localDegree hE hE o o
    (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom 1
    (localDegree_deckMap hE o hq s hor)

end Compact

end TauCeti.Manifold.Orientation

namespace TauCeti.Manifold.Orientation

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I 1 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [ChartedSpace F N] [IsManifold J 1 N]
  [CompactSpace M] [CompactSpace N]
  (hE : finrank ℝ E = 4) (hF : finrank ℝ F = 4)
  (o : Manifold.Orientation I M (Fin 4)) (o' : Manifold.Orientation J N (Fin 4))
  {G : Type*} [Group G] [Fintype G] [MulAction G M]
  {f : C(M, N)} (hq : IsQuotientCoveringMap (TopCat.ofHom f) G)

/-- The middle intersection form of the base is the half-scaled cover form on its fixed
cohomology, via actual pullback, for the specified orientations. -/
theorem rationalIntersectionForm_fixed (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1)
    (hor : ∀ x, IsOrientationPreservingAt o o' f x) (x y : Hq (TopCat.of N) 2) :
    (TopCat.of N).singularCupPairing ℚ (show 2 + 2 = 4 from rfl)
        ((o'.toHomologicalOrientation hF).fundamentalClassOver hF ℚ) x y =
      (1 / 2 : ℚ) * (TopCat.of M).singularCupPairing ℚ (show 2 + 2 = 4 from rfl)
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ)
        (hq.rationalCohomologyEquivFixed hcard hs 2 x)
        (hq.rationalCohomologyEquivFixed hcard hs 2 y) :=
  hq.rationalCupPairing_fixed hcard hs _ _
    (map_fundamentalClassOver_twoSheetedQuotient hE hF o o' f hq hcard hor) x y

omit [CompactSpace N] [T2Space N] [Fintype G] in
/-- The two deck eigenspaces of the cover's middle cohomology are orthogonal for its
intersection form when the deck action preserves its specified orientation. -/
theorem rationalIntersectionForm_pos_neg (s : G)
    (hor : ∀ x, IsOrientationPreservingAt o o (hq.deckMap s).hom x)
    (x : Module.End.eigenspace (pull (hq.deckMap s) 2) 1)
    (y : Module.End.eigenspace (pull (hq.deckMap s) 2) (-1)) :
    (TopCat.of M).singularCupPairing ℚ (show 2 + 2 = 4 from rfl)
      ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ) x y = 0 :=
  hq.rationalCupPairing_pos_neg _ (map_fundamentalClassOver_deckMap hE o hq s hor) x y

end TauCeti.Manifold.Orientation
