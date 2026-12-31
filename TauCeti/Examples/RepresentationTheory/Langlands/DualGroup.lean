/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.GraphAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RepresentationTheory.Langlands.LGroup.PinnedAction
import TauCeti.RepresentationTheory.Langlands.LHom.OfPointHom
import TauCeti.RepresentationTheory.Langlands.LHom.Profinite

/-!
# Checks for the L-groups of reductive groups

Let `G` be a reductive group over a field `k`, and let the absolute Galois group `Γ_k`, or a group
`W` over it, act on the dual group of `G` over `ℤ` by a lift of the dual action to a pinned group.
The general results on L-groups and L-homomorphisms assume that the group acts through a finite
quotient, or that an open subgroup acts trivially. These checks show that they apply to `G`.

* The L-group of `G` is a topological group, in the Galois form and in the Weil form.
* If `W → Γ_k` has dense range, then the L-group maps to the points of the finite form
  `G^∨ ⋊ Gal(k'/k)`, where `k'` is a finite Galois extension over which `G` splits.
* With complex coefficients, every L-homomorphism of Galois forms with target the L-group of `G` is
  admissible, and so is its inflation to the Weil form.
* If the pinned torus of the dual group of the source has root groups, then an L-homomorphism over
  an infinite field is determined by its point homomorphism.
* For a quasi-split unitary group and a field of characteristic two, an element `w` of `W` which
  acts by the graph automorphism gives an element `(1, w)` which is not semisimple. So the identity
  would not be admissible in characteristic two.

## References

* A. Borel, *Automorphic L-functions*, §§2, 8 and 15.1.
-/

namespace TauCeti.Langlands.DualGroupChecks

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.SplitMaximalTorus.RootModel

open scoped TensorProduct

universe u v

section AbsoluteRootData

variable {k : Type v} [Field k] {G : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)
  {H : _root_.CommHopfAlgCat ℤ} [Algebra.FiniteType ℤ H] [Algebra.Smooth ℤ H] {r : ℕ}
  {p : Pinning ℤ H r} {N : p.torus.RootModel p.borel D.base.flip}

/-- The L-group of `G` is a topological group, for every continuous `f : W → Γ_k`. -/
example {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {f : W →* Field.absoluteGaloisGroup k} (hf : Continuous f) {a : W →* D.base.basedAut}
    (ha : ∀ w, (a w : D.rootDatum.Aut) = D.galoisAction (f w))
    (L : N.PinnedAction (D.base.dualGaloisAction a)) (E : Type*) [CommRing E] [TopologicalSpace E]
    [IsTopologicalSemiring E] : IsTopologicalGroup (LGroup L.coordinate E) :=
  LGroup.isTopologicalGroup (D.isOpen_ker_coordinate ha L hf) E

/-- With complex coefficients, L-homomorphisms of Galois forms to the L-group of `G` are admissible,
and so are their pull-backs, for example the inflations to the Weil form. -/
example {a : Field.absoluteGaloisGroup k →* D.base.basedAut}
    (ha : ∀ γ, (a γ : D.rootDatum.Aut) = D.galoisAction γ)
    (L : N.PinnedAction (D.base.dualGaloisAction a)) {A : _root_.CommHopfAlgCat ℂ}
    {σ : Field.absoluteGaloisGroup k →* Aut A} (φ : LHom σ (baseChangeAction ℂ L.coordinate))
    {W : Type*} [Group W] [TopologicalSpace W] (ι : W →ₜ* Field.absoluteGaloisGroup k) :
    have := D.finite_range_coordinate (f := .id _) ha L
    φ.IsAdmissible ∧ (φ.comap ι).IsAdmissible :=
  have := D.finite_range_coordinate (f := .id _) ha L
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (NonarchimedeanGroup Gal(AlgebraicClosure k/k))
  ⟨φ.isAdmissible_of_compactSpace, φ.isAdmissible_of_compactSpace.comap⟩

end AbsoluteRootData

/-- The L-group of `G` maps to the points of the finite form `G^∨ ⋊ Gal(k'/k)` for the splitting
field `k'`, and `(1, w)` goes to the constant point given by the restriction of `f w` to `k'`. -/
example {k : Type} [Field k] {G : FiniteTypeCommHopfAlgCat.{0, 0} k} {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) {H : _root_.CommHopfAlgCat ℤ}
    [Algebra.FiniteType ℤ H] [Algebra.Smooth ℤ H] {r : ℕ} {p : Pinning ℤ H r}
    {N : p.torus.RootModel p.borel D.base.flip} {W : Type*} [Group W] [TopologicalSpace W]
    {f : W →* Field.absoluteGaloisGroup k} (hf : DenseRange f) {a : W →* D.base.basedAut}
    (ha : ∀ w, (a w : D.rootDatum.Aut) = D.galoisAction (f w))
    (L : N.PinnedAction (D.base.dualGaloisAction a)) (E : Type) [CommRing E] :
    ∃ (ρ : Gal(D.splittingField/k) →* Aut H)
      (F : LGroup L.coordinate E →*
        WithConv ((ConstantGroup.action ρ).coordinateHopfAlgebra →ₐ[ℤ] E)),
      ∀ w, F (inr w) = ConstantGroup.semidirectPoint ρ E (inr (D.restrictSplittingField (f w))) :=
  ⟨_, LGroup.toFiniteForm <| D.descendSplittingField_coordinate_comp ha L
    (D.restrictSplittingField_comp_surjective hf), LGroup.toFiniteForm_inr _⟩

/-- An L-homomorphism over an infinite field is determined by its point homomorphism, if the pinned
torus of the source has root groups. -/
example {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
    {p : Pinning R H r} {ι Y : Type*} [AddCommGroup Y]
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : p.torus.RootGroups P)
    {E : Type u} [Field E] [Infinite E] [Algebra R E] [TopologicalSpace E] [IsTopologicalSemiring E]
    [ConnectedSpace (PrimeSpectrum (E ⊗[R] H))] {W : Type*} [Group W]
    [TopologicalSpace W] (σ : W →* Aut H) {B : _root_.CommHopfAlgCat.{u} E} (τ : W →* Aut B) :
    Function.Injective (LHom.pointHom : LHom (baseChangeAction E σ) τ → _) :=
  LHom.pointHom_injective (D.vanishingIdeal_top_baseChange E)

/-- For the dual group `GL_{n+1}` of a quasi-split unitary group and a field `E` of characteristic
two, the element `(1, w)` is not semisimple if `w` acts by the graph automorphism. -/
example {W : Type*} [Group W] {ε : W →* ℤˣ} {w : W} (hw : ε w = -1) (n : ℕ) {E : Type} [Field E]
    [CharP E 2] :
    ¬ LGroup.IsSemisimple (inr w : LGroup (baseChangeAction E
      (GeneralLinear.unitaryDualPinnedAction ℤ n ε).coordinate) E) := by
  have : Finite ((GeneralLinear.diagonalRootBase.{0} n).oppositionAction.comp ε).range :=
    MonoidHom.finite_range_comp _ _
  have h1 : RootPairing.oppositionAut (GeneralLinear.diagonalRootDatum.{0} (n + 1))
      (GeneralLinear.diagonalRootBase n) ≠ 1 := fun h ↦ by
    have h' := DFunLike.congr_fun
      (GeneralLinear.oppositionAut_smul_single.{0} (.up (Fin.last n)) 1) ⟨0⟩
    rw [h, one_smul] at h'
    by_cases hn : Fin.last n = 0 <;> simp [hn] at h'
  have h2 : orderOf ((GeneralLinear.diagonalRootBase.{0} n).dualGaloisAction
      ((GeneralLinear.diagonalRootBase.{0} n).oppositionAction.comp ε) w) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← map_pow, RootPairing.Base.dualGaloisAction_apply, MonoidHom.comp_apply, map_pow, hw,
        neg_one_sq, map_one, map_one]
    · rw [RootPairing.Base.dualGaloisAction_apply, MonoidHom.comp_apply, hw,
        RootPairing.Base.oppositionAction_neg_one, Ne, EmbeddingLike.map_eq_one_iff]
      exact fun h ↦ h1 (congrArg Subtype.val h)
  rw [LGroup.isSemisimple_inr_iff_of_pinnedAction, h2, not_not]
  exact CharP.cast_eq_zero E 2

end TauCeti.Langlands.DualGroupChecks
