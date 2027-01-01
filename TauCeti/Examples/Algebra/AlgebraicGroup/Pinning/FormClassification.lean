/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Involution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Commutative
public import TauCeti.Algebra.AlgebraicGroup.Pinning.FormClassification
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic

/-!
# Forms of `SL₂`, of `PGL₂` and of the real multiplicative group

These checks apply the classification of the forms of a split group by their outer classes.

The Dynkin diagram of `SL₂` and `PGL₂` has no symmetries and their maximal torus has rank one, so
their pinnings have no nontrivial automorphisms. Hence all their forms are inner, and the split
group is the only form which is a pinned twist.

A split torus has no nontrivial inner automorphisms, so its forms are all pinned twists. The
multiplicative group over `ℝ` has a form that is not split, in which complex conjugation acts
through the inversion.
-/

public section

open CategoryTheory
open scoped TauCeti.CommHopfAlgCat

namespace TauCeti.PinningFormExamples

open GaloisPoints (IsInnerTwist)

universe u

section RankOne

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [CharZero L]

/-- After extension of the base field, a pinned group of rank one with a simple root has no
nontrivial pinned automorphisms. -/
theorem subsingleton_pinnedAut_baseChange {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] (P : Pinning k H 1) {α : ULift.{u} (Fin 1) →₀ ℤ}
    (hα : P.torus.IsSimpleRoot P.borel α) : Subsingleton (P.baseChange L).pinnedAut :=
  (P.baseChange L).subsingleton_pinnedAut_of_isPositiveRoot
    ((P.isSimpleRoot_baseChange_iff L α).2 hα).isPositiveRoot

instance : Subsingleton ((SpecialLinear.standardPinning k 1).baseChange L).pinnedAut :=
  subsingleton_pinnedAut_baseChange _ (SpecialLinear.standardPinningSimpleRootEquiv 0).property

instance : Subsingleton ((ProjectiveGeneralLinear.standardPinning k 1).baseChange L).pinnedAut :=
  subsingleton_pinnedAut_baseChange _
    (ProjectiveGeneralLinear.standardPinningSimpleRootEquiv k 1 0).property

variable [IsAlgClosed L] [IsGalois k L] {H₁ : CommHopfAlgCat.{u} k}

/-- Every form of `SL₂` is an inner form. -/
example (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅
    CommHopfAlgCat.baseChange (K := L) (SpecialLinear.coordinateHopfAlgebra k 2)) :
    IsInnerTwist e :=
  (SpecialLinear.standardPinning k 1).isInnerTwist_of_subsingleton_pinnedAut e

/-- Every form of `PGL₂` is an inner form. -/
example (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅
    CommHopfAlgCat.baseChange (K := L) (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) :
    IsInnerTwist e :=
  (ProjectiveGeneralLinear.standardPinning k 1).isInnerTwist_of_subsingleton_pinnedAut e

/-- The only pinned twist of `SL₂` is `SL₂`. -/
example : (SpecialLinear.standardPinning k 1).pinnedForms L = {1} :=
  (SpecialLinear.standardPinning k 1).pinnedForms_eq_singleton_of_subsingleton_pinnedAut

end RankOne

section RealTorus

/-- A commutative group over `ℝ` with a pinning whose inversion is not trivial has a form, split by
`ℂ`, which is not isomorphic to it over `ℝ`: complex conjugation acts through the inversion. -/
theorem exists_form_isEmpty_iso_of_isCocomm {H : CommHopfAlgCat.{0} ℝ} [Algebra.FiniteType ℝ H]
    [Algebra.Smooth ℝ H] [Coalgebra.IsCocomm ℝ H] {r : ℕ} (P : Pinning ℝ H r)
    (hH : CommHopfAlgCat.antipodeAction H (.ofAdd 1) ≠ 1) :
    ∃ (H₁ : CommHopfAlgCat.{0} ℝ)
      (_ : CommHopfAlgCat.baseChange (K := ℂ) H₁ ≅ CommHopfAlgCat.baseChange (K := ℂ) H),
      IsEmpty (H₁ ≅ H) := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℝ ℂ := IsAlgClosure.isGalois ℝ ℂ
  have hG : Nat.card Gal(ℂ/ℝ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]
  let ε : Gal(ℂ/ℝ) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2) hG (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let ψ : Gal(ℂ/ℝ) →* Aut (CommHopfAlgCat.baseChange (K := ℂ) H) :=
    ((CommHopfAlgCat.baseChangeFunctor (K := ℂ)).mapAut H).comp
      ((CommHopfAlgCat.antipodeAction H).comp ε.toMonoidHom)
  let φ : Gal(ℂ/ℝ) →ₜ* (P.baseChange ℂ).pinnedAut :=
    ⟨ψ.codRestrict _ fun σ ↦ by rw [Pinning.pinnedAut_eq_top_of_isCocomm]; exact Subgroup.mem_top _,
      continuous_of_discreteTopology⟩
  obtain ⟨H₁, e, he⟩ := P.exists_formCocycle_eq_of_continuousMonoidHom φ
  refine ⟨H₁, e, not_nonempty_iff.1 fun h ↦ hH ?_⟩
  have h₁ := (Pinning.isPinnedTwist_of_formCocycle_eq he).nonempty_iso_iff_outerAction_eq_one.1 h
  rw [Pinning.outerAction_eq_of_formCocycle_eq he] at h₁
  have h₂ : ψ (ε.symm (.ofAdd 1)) = 1 :=
    congrArg Subtype.val (DFunLike.congr_fun h₁ (ε.symm (.ofAdd 1)))
  have h₃ : (CommHopfAlgCat.baseChangeFunctor (K := ℂ)).mapAut H
      (CommHopfAlgCat.antipodeAction H (.ofAdd 1)) = 1 := by
    simpa [ψ] using h₂
  refine Aut.ext_asIso_hom (CommHopfAlgCat.baseChangeMap_injective_hom (K := ℂ)
    (algebraMap ℝ ℂ).injective ?_)
  have h₄ := congrArg (fun a : Aut _ ↦ a.asIso.hom) h₃
  beta_reduce at h₄
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map,
    Aut.one_asIso, Iso.refl_hom] at h₄
  rw [h₄, Aut.one_asIso, Iso.refl_hom, ← CommHopfAlgCat.baseChangeFunctor_map]
  exact ((CommHopfAlgCat.baseChangeFunctor (K := ℂ)).map_id H).symm

/-- The inversion of the real multiplicative group is not the identity. -/
theorem antipodeAction_ofAdd_one_ne_one :
    CommHopfAlgCat.antipodeAction (GeneralLinear.coordinateHopfAlgebra ℝ 1) (.ofAdd 1) ≠ 1 := by
  intro h
  let g := (GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 1).symm
    (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero))
  have hg : g⁻¹ = g := by
    refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
    have hx := congrArg (fun a : Aut (GeneralLinear.coordinateHopfAlgebra ℝ 1) ↦
      g.ofConv (a.asIso.hom.hom x)) h
    simpa using hx
  have h₁ := congrArg (fun x ↦ (GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 1 x).val 0 0)
    (inv_eq_iff_mul_eq_one.1 hg)
  norm_num [g] at h₁

/-- **A real torus which is not split.** There is a group over `ℝ` which becomes isomorphic to the
multiplicative group over `ℂ`, but is not isomorphic to it over `ℝ`. -/
theorem exists_form_isEmpty_iso :
    ∃ (H₁ : CommHopfAlgCat.{0} ℝ) (_ : CommHopfAlgCat.baseChange (K := ℂ) H₁ ≅
      CommHopfAlgCat.baseChange (K := ℂ) (GeneralLinear.coordinateHopfAlgebra ℝ 1)),
      IsEmpty (H₁ ≅ GeneralLinear.coordinateHopfAlgebra ℝ 1) :=
  exists_form_isEmpty_iso_of_isCocomm (GeneralLinear.standardPinning ℝ 0)
    antipodeAction_ofAdd_one_ne_one

end RealTorus

end TauCeti.PinningFormExamples
