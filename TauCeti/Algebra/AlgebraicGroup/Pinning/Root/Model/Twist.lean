/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Twist
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist

/-!
# The based root datum of a twist by pinned automorphisms

Let `G` be a split reductive group over a perfect field `k` with a pinning, and let `(P, b)` be its
based root datum. Let `φ` be an action of the absolute Galois group of `k` on `(P, b)`, lifted to an
action on `G` by pinned automorphisms over `k`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`), and let `G₁` be the form of `G` whose cocycle
is this action. This file shows that `G₁` is quasi-split, and that `φ` is the Galois action on the
based root datum of `G₁`.

The second statement holds for every absolute root datum `D` of `G₁`, so for every maximal torus of
`G₁` over `k`: there is an equivalence of based root data from `(P, b)` to that of `D` which carries
`φ` to the Galois action of `D`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.exists_isBorel_of_formCocycle_eq`: the Borel
  subgroup of the pinning descends to the form.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.exists_equiv_galoisAction_eq`: the Galois action
  on the based root datum of the form is `φ`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1 and §7.2.
* T. A. Springer, *Reductive groups*, §3.
-/

public section

open CategoryTheory RootPairing
open scoped TauCeti.CommHopfAlgCat

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}

variable {φ : Field.absoluteGaloisGroup k →* b.basedAut} (L : M.PinnedAction φ)
  {H₁ : FiniteTypeCommHopfAlgCat.{u, u} k}
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H}
  [PerfectField k]
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
      CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) L.coordinate σ)

include he

/-- **A twist by pinned automorphisms is quasi-split**: the Borel subgroup of the pinning descends
to a Borel subgroup of the form over `k`. -/
theorem exists_isBorel_of_formCocycle_eq :
    ∃ B : HopfIdeal k H₁.obj, B.IsBorel k H₁.obj ∧
      CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) B =
        (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
          p.borel).comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  obtain ⟨B, hB, -⟩ := e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective p.borel
    fun σ x hx ↦ by
      obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
      rw [he]
      exact CommHopfAlgCat.baseChangeAction_asIso_hom_mem_baseChangeHopfIdeal
        (fun f ↦ (L.coordinate_mem_borel_iff σ f).mpr) hx
  refine ⟨B, HopfIdeal.IsBorelOver.isBorel_of_baseChange (L := AlgebraicClosure k) ?_, hB⟩
  rw [hB, ← Pinning.baseChange_borel]
  exact (p.baseChange (AlgebraicClosure k)).isBorel.comapOfIso e

/-- **The Galois action on the based root datum of a twist by pinned automorphisms.** If the cocycle
of a form `G₁` is a pinned action which lifts the action `φ` on the based root datum `(P, b)`, then
for every absolute root datum `D` of `G₁` there is an equivalence of based root data from `(P, b)`
to that of `D` which carries `φ` to the Galois action. -/
theorem exists_equiv_galoisAction_eq
    {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] (D : AbsoluteRootData H₁ ι' X' Y') :
    ∃ f : P.Equiv D.rootDatum, b.map f = D.base ∧
      ∀ σ, D.galoisAction σ = f.autCongr (φ σ) := by
  let E := P.equivMapDual (.refl ι) M.characterEquiv
  let φ' : Field.absoluteGaloisGroup k →* (P.mapDual (.refl ι) M.characterEquiv).Aut :=
    E.autCongr.toMonoidHom.comp (b.basedAut.subtype.comp φ)
  have hρ (σ) : p.torus.coordinateMap.hom.comp (L.coordinate σ).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative
        (φ' σ).weightEquiv.toAddMonoidHom)).comp p.torus.coordinateMap.hom := by
    refine (L.coordinateMap_comp_coordinate σ).trans ?_
    congr 2
    refine MonoidHom.ext fun x ↦ (M.characterAut_apply _ x.toAdd).trans ?_
    have h := E.autCongr_smul (φ σ : P.Aut) (M.characterEquiv.symm x.toAdd)
    rw [equivMapDual_weightEquiv, LinearEquiv.apply_symm_apply] at h
    exact congrArg Multiplicative.ofAdd h.symm
  let D₁ : AbsoluteRootData H₁ ι (ULift.{u} (Fin r) →₀ ℤ) _ :=
    .ofSplitForm (H := FiniteTypeCommHopfAlgCat.of k H)
      p.reductive.reductiveCommHopfAlgProperty p.torus (P.mapDual (.refl ι) M.characterEquiv)
      (b.map E)
      (by simpa only [RootPairing.mapDual_root_apply, Equiv.refl_symm, Equiv.refl_apply] using
        M.range_root_eq)
      (by exact fun i _ ↦ M.exists_mem_weylGroup_reflection i) e L.coordinate φ' he hρ
  have hgal (σ) : D₁.galoisAction σ = E.autCongr (φ σ) :=
    DFunLike.congr_fun (AbsoluteRootData.galoisAction_ofSplitForm (φ := φ') (b := b.map E)
      _ _ _ _ _ _ _ _ _ fun σ ↦ (Base.autCongr_mem_basedAut_map_iff E).mpr (φ σ).property) σ
  let F : (P.mapDual (.refl ι) M.characterEquiv).Equiv D.rootDatum := D₁.comparison D (.refl _)
  refine ⟨Equiv.comp F E, ?_, fun σ ↦ ?_⟩
  · exact (Base.map_comp b F E).trans (D₁.map_base_comparison D (.refl _))
  · rw [Equiv.autCongr_comp]
    refine (DFunLike.congr_fun (D₁.autCongr_comparison_comp_galoisAction D
      (GaloisPoints.isInnerTwist_refl _ _)) σ).symm.trans ?_
    exact congrArg _ (hgal σ)

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction
