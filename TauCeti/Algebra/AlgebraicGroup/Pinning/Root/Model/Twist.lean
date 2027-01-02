/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Twist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Twist
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist

/-!
# The based root datum of a twist by pinned automorphisms

Let `G` be a split reductive group over a perfect field `k` with a pinning, and let `(P, b)` be its
based root datum. Let `φ` be an action of the absolute Galois group of `k` on `(P, b)`, lifted to an
action on `G` by pinned automorphisms over `k`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`), and let `G₁` be the form of `G` whose cocycle
is this action. Then `G₁` is a pinned twist of `G` (`TauCeti.Pinning.IsPinnedTwist`), so it is
quasi-split by `TauCeti.Pinning.IsPinnedTwist.exists_isBorel`. This file also shows that `φ` is the
Galois action on the based root datum of `G₁`.

The second statement holds for every absolute root datum `D` of `G₁`, so for every maximal torus of
`G₁` over `k`: there is an equivalence of based root data from `(P, b)` to that of `D` which carries
`φ` to the Galois action of `D`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.isPinnedTwist`: a twist by a pinned action is a
  pinned twist.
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

/-- **A twist by a pinned action is a pinned twist**: if every value of the cocycle of a form is the
base change of the automorphism by which some `q` acts, for an action of a monoid `Q` by pinned
automorphisms over `k`, then the cocycle takes values in the pinned automorphisms. -/
theorem isPinnedTwist {K : Type u} [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    {H₁ : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Monoid Q] {a : Q →* b.basedAut}
    (L : M.PinnedAction a)
    {e : CommHopfAlgCat.baseChange (K := K) H₁ ≅ CommHopfAlgCat.baseChange (K := K) H}
    (he : ∀ σ : K ≃ₐ[k] K, ∃ q,
      e.formCocycle σ = CommHopfAlgCat.baseChangeAction K L.coordinate q) :
    p.IsPinnedTwist e := by
  refine Pinning.isPinnedTwist_iff.mpr fun σ ↦ ?_
  obtain ⟨q, hq⟩ := he σ
  rw [hq, ← PinnedAction.baseChange_coordinate]
  exact (L.baseChange K).coordinate_mem_pinnedAut q

variable {φ : Field.absoluteGaloisGroup k →* b.basedAut} (L : M.PinnedAction φ)
  {H₁ : FiniteTypeCommHopfAlgCat.{u, u} k}
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H}
  [PerfectField k]
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
      CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) L.coordinate σ)

include he in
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
  have hφ' (σ) : (φ' σ).weightEquiv.toAddEquiv = M.characterCongr M (φ σ : P.Aut) :=
    (M.eq_characterCongr_iff M).mpr fun x ↦ by
      have h := E.autCongr_smul (φ σ : P.Aut) x
      rw [equivMapDual_weightEquiv, ← Equiv.weightHom_apply_eq_smul,
        ← Equiv.weightHom_apply_eq_smul] at h
      exact h
  have hρ (σ) : p.torus.coordinateMap.hom.comp (L.coordinate σ).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative
        (φ' σ).weightEquiv.toAddMonoidHom)).comp p.torus.coordinateMap.hom := by
    have h := congrArg (·.hom) (L.isPinnedIso_coordinate σ).hom_comp_coordinateMap
    rw [← hφ'] at h
    simp only [CommHopfAlgCat.hom_comp, SplitTorus.hom_characterCoordinateRingIso_hom,
      MonoidAlgebra.domCongrBialgEquiv_toBialgHom] at h
    exact h
  let D₁ : AbsoluteRootData H₁ ι (ULift.{u} (Fin r) →₀ ℤ) _ :=
    .ofTwist (H := FiniteTypeCommHopfAlgCat.of k H)
      p.reductive.reductiveCommHopfAlgProperty p.torus (P.mapDual (.refl ι) M.characterEquiv)
      (b.map E)
      (by simpa only [RootPairing.mapDual_root_apply, Equiv.refl_symm, Equiv.refl_apply] using
        M.range_root_eq)
      (by exact fun i _ ↦ M.exists_mem_weylGroup_reflection i) e L.coordinate φ' he hρ
  -- By `rootDatum_ofTwist` and `base_ofTwist`, which hold by definition, the root datum of `D₁` is
  -- `P.mapDual (.refl ι) M.characterEquiv`, the target of `E`, and its base is `b.map E`. The types
  -- of `D₁.galoisAction σ` and of the comparison `F` depend on them, so these equations cannot be
  -- rewritten there. Instead `hgal` and `F` are stated with the computed root datum, and the steps
  -- below with `exact` use the facts about `D₁` up to this definitional equality.
  have hgal (σ) : D₁.galoisAction σ = E.autCongr (φ σ) :=
    DFunLike.congr_fun (AbsoluteRootData.galoisAction_ofTwist (φ := φ') (b := b.map E)
      _ _ _ _ _ _ _ _ _ fun σ ↦ (Base.autCongr_mem_basedAut_map_iff E).mpr (φ σ).property) σ
  let F : (P.mapDual (.refl ι) M.characterEquiv).Equiv D.rootDatum := D₁.comparison D (.refl _)
  refine ⟨Equiv.comp F E, ?_, fun σ ↦ ?_⟩
  · exact (Base.map_comp b F E).trans (D₁.map_base_comparison D (.refl _))
  · rw [Equiv.autCongr_comp]
    refine (DFunLike.congr_fun (D₁.autCongr_comparison_comp_galoisAction D
      (GaloisPoints.isInnerTwist_refl _ _)) σ).symm.trans ?_
    exact congrArg _ (hgal σ)

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction
