/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.RayShift
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.ChartExcision
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The local map of a homology theory is determined by its coefficient map

For a string of n adjacent degrees, local homology at a point of an
n-manifold in the last degree is the coefficient object in the first degree.
Excision and suspension can be performed simultaneously for any
two homology theories. This makes the comparison natural in every morphism
between them, without the dimension or additivity axioms.
-/

public noncomputable section

open CategoryTheory Limits Module

universe u

namespace TopPair.HomologyPretheory

/-- At a point in a singleton, the punctured subspace is empty. -/
def puncturePointIso (E : Type u) [TopologicalSpace E] [Zero E] [Subsingleton E] :
    ofSubset (X := TopCat.of E) {0}ᶜ ≅ ofTopCat (TopCat.of PUnit.{u + 1}) := by
  let P := ofSubset (X := TopCat.of E) {0}ᶜ
  haveI : IsEmpty P.snd := ⟨fun p ↦ p.property (Subsingleton.elim _ _)⟩
  let f : P ⟶ ofTopCat (TopCat.of PUnit.{u + 1}) := TopPair.ofHom
    (TopCat.const PUnit.unit) (TopCat.ofHom (⟨isEmptyElim,
      continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x⟩ :
      C(P.snd, PEmpty.{u + 1}))) (by ext x; exact isEmptyElim x)
  let g : ofTopCat (TopCat.of PUnit.{u + 1}) ⟶ P := TopPair.ofHom
    (TopCat.const (Y := TopCat.of E) 0) (TopCat.isInitialPEmpty.to _) (by ext x; cases x)
  exact ⟨f, g, TopPair.hom_ext_of_fst _ (by ext x; exact @Subsingleton.elim E _ _ _),
    TopPair.hom_ext_of_fst _ (by ext x; exact @Subsingleton.elim PUnit.{u + 1} _ _ _)⟩

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι} (H K : HomologyPretheory.{u} C c)
  [H.HasPairSequence] [H.IsHomotopyInvariant] [H.HasExcisionIso]
  [K.HasPairSequence] [K.IsHomotopyInvariant] [K.HasExcisionIso]

/-- At the origin in dimension n, a simultaneous choice of coefficient coordinates
intertwines all homology transformations from H to K. -/
theorem exists_punctureIso {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (s : ℕ → ι) (hs : ∀ k < n, c.Rel (s (k + 1)) (s k)) (hn : finrank ℝ E = n) :
    ∃ (e : (H.Hₚ (s n)).obj (ofSubset (X := TopCat.of E) {0}ᶜ) ≅
        (H.H (s 0)).obj (TopCat.of PUnit.{u + 1}))
      (e' : (K.Hₚ (s n)).obj (ofSubset (X := TopCat.of E) {0}ᶜ) ≅
        (K.H (s 0)).obj (TopCat.of PUnit.{u + 1})),
      ∀ f : H ⟶ K, e.hom ≫ (f.hom (s 0)).app _ = (f.homₚ (s n)).app _ ≫ e'.hom := by
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.mp hn
    let P := TopCat.of PUnit.{u + 1}
    refine ⟨(H.Hₚ (s 0)).mapIso (puncturePointIso E) ≪≫ ((H.iso (s 0)).app P).symm,
      (K.Hₚ (s 0)).mapIso (puncturePointIso E) ≪≫ ((K.iso (s 0)).app P).symm, fun f ↦ ?_⟩
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
    rw [← (f.homₚ (s 0)).naturality_assoc, ← inv_hom_iso_homₚ_app f (s 0) P]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  | succ n ih =>
    let F := ULift.{u} (Fin n) → ℝ
    have hF : finrank ℝ F = n := by simp [F]
    let t : E ≃L[ℝ] (F × ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_prod, hF, finrank_self])
    let e : ofSubset (X := TopCat.of E) {0}ᶜ ≅ ofSubset (X := TopCat.of (F × ℝ)) {0}ᶜ :=
      ofSubsetIso t.toHomeomorph (fun x ↦ (t.map_ne_zero_iff).symm)
    obtain ⟨a, b, hab⟩ := ih (fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)) hF
    have hsn := hs n (Nat.lt_succ_self n)
    refine ⟨(H.Hₚ _).mapIso e ≪≫ H.punctureShift F hsn ≪≫ a,
      (K.Hₚ _).mapIso e ≪≫ K.punctureShift F hsn ≪≫ b, fun f ↦ ?_⟩
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [hab f, Hom.punctureShift_hom_naturality_assoc, (f.homₚ _).naturality_assoc]

variable {M E : Type u} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- Local homology at a point of an n-manifold in degree s(n) computes the
coefficient object in degree s(0), naturally for every transformation from H to K. -/
theorem exists_localCoefficientIso
    (s : ℕ → ι) (hs : ∀ k < n, c.Rel (s (k + 1)) (s k)) (hn : finrank ℝ E = n) (x : M) :
    ∃ (e : (H.Hₚ (s n)).obj (ofSubset ({x}ᶜ : Set (TopCat.of M))) ≅
        (H.H (s 0)).obj (TopCat.of PUnit.{u + 1}))
      (e' : (K.Hₚ (s n)).obj (ofSubset ({x}ᶜ : Set (TopCat.of M))) ≅
        (K.H (s 0)).obj (TopCat.of PUnit.{u + 1})),
      ∀ f : H ⟶ K, e.hom ≫ (f.hom (s 0)).app _ = (f.homₚ (s n)).app _ ≫ e'.hom := by
  have := ChartedSpace.t1Space E M
  let p₀ := chartAt E x
  have hx : x ∈ p₀.source := mem_chart_source E x
  let p : ofSubset ({p₀ x}ᶜ : Set (TopCat.of E)) ≅ ofSubset (X := TopCat.of E) {0}ᶜ :=
    ofSubsetIso (Homeomorph.addRight (-(p₀ x))) fun y ↦ by
      change y ≠ p₀ x ↔ y + -p₀ x ≠ 0
      rw [← sub_eq_add_neg, sub_ne_zero]
  obtain ⟨a, b, hab⟩ := H.exists_punctureIso K s hs hn
  refine ⟨H.chartIso (s n) p₀ hx ≪≫ (H.Hₚ (s n)).mapIso p ≪≫ a,
    K.chartIso (s n) p₀ hx ≪≫ (K.Hₚ (s n)).mapIso p ≪≫ b, fun f ↦ ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [hab f, (f.homₚ (s n)).naturality_assoc, Hom.chartIso_hom_naturality_assoc]

variable {H K}

/-- Two transformations agreeing in degree s(0) on a point agree on the
local groups in degree s(n) of any manifold. -/
theorem Hom.local_eq_of_point_eq (f g : H ⟶ K)
    (s : ℕ → ι) (hs : ∀ k < n, c.Rel (s (k + 1)) (s k)) (hn : finrank ℝ E = n) (x : M)
    (h : (f.hom (s 0)).app (TopCat.of PUnit.{u + 1}) =
      (g.hom (s 0)).app (TopCat.of PUnit.{u + 1})) :
    (f.homₚ (s n)).app (ofSubset ({x}ᶜ : Set (TopCat.of M))) = (g.homₚ (s n)).app _ := by
  obtain ⟨_, b, hab⟩ := H.exists_localCoefficientIso K s hs hn x
  rw [← cancel_mono b.hom, ← hab f, ← hab g, h]

/-- A coefficient isomorphism in degree s(0) gives a local isomorphism in
the shifted degree. -/
theorem Hom.isIso_local_of_point (f : H ⟶ K)
    (s : ℕ → ι) (hs : ∀ k < n, c.Rel (s (k + 1)) (s k)) (hn : finrank ℝ E = n) (x : M)
    [IsIso ((f.hom (s 0)).app (TopCat.of PUnit.{u + 1}))] :
    IsIso ((f.homₚ (s n)).app (ofSubset ({x}ᶜ : Set (TopCat.of M)))) := by
  obtain ⟨a, b, hab⟩ := H.exists_localCoefficientIso K s hs hn x
  rw [(Iso.eq_comp_inv b).mpr (hab f).symm]
  infer_instance

/-- A coefficient epimorphism in degree s(0) induces a local epimorphism. -/
theorem Hom.epi_local_of_point (f : H ⟶ K)
    (s : ℕ → ι) (hs : ∀ k < n, c.Rel (s (k + 1)) (s k)) (hn : finrank ℝ E = n) (x : M)
    [Epi ((f.hom (s 0)).app (TopCat.of PUnit.{u + 1}))] :
    Epi ((f.homₚ (s n)).app (ofSubset ({x}ᶜ : Set (TopCat.of M)))) := by
  obtain ⟨a, b, hab⟩ := H.exists_localCoefficientIso K s hs hn x
  rw [(Iso.eq_comp_inv b).mpr (hab f).symm]
  infer_instance

end TopPair.HomologyPretheory
end
