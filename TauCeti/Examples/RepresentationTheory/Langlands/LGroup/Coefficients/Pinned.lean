/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.GraphAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Dual.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField
import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Pinned
import TauCeti.RepresentationTheory.Langlands.LGroup.Reductive

/-!
# Checks for L-groups over different coefficient fields

Let `G` be a reductive group over a field `k`, and let `W` be a group over the absolute Galois group
of `k`. The checks compare L-groups `G^∨ ⋊ W` whose dual groups are chosen separately.

* An isomorphism `φ : ℂ ≃ PadicAlgCl ℓ` of fields identifies the L-group of `G` over `ℂ` with the
  one over `PadicAlgCl ℓ`. The identification is `φ` on the coordinates of the dual torus, and it
  matches the semisimple elements.
* Inner forms have isomorphic L-groups over `K`, and so do two choices of a maximal torus and a
  Borel subgroup in the same group.
* For the dual group `GL_{n+1}` of a quasi-split unitary group, extension of coefficients applies
  `R → S` to the entries of a matrix.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1 and §3.
-/

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup.PinnedCoefficientChecks

universe u v

/-- **The L-groups of `G` over `ℂ` and over `PadicAlgCl ℓ` are isomorphic** along an isomorphism `φ`
of these fields. -/
example {k : Type v} [Field k] {G : FiniteTypeCommHopfAlgCat.{v, v} k} {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) {W : Type*} [Group W]
    (f : W →* Field.absoluteGaloisGroup k) {ℓ : ℕ} [Fact ℓ.Prime] (φ : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ F : D.LGroup (D.dualRootModel ℂ) f ℂ ≃*
        D.LGroup (D.dualRootModel (PadicAlgCl ℓ)) f (PadicAlgCl ℓ),
      (∀ x, (F x).right = x.right) ∧ (∀ w, F (inr w) = inr w) ∧
      (∀ t, F (inl ((D.dualRootModel ℂ).torusPoints t)) =
        inl ((D.dualRootModel (PadicAlgCl ℓ)).torusPoints
          ((Units.map (φ : ℂ →* PadicAlgCl ℓ)).comp t))) ∧
      ∀ x, IsSemisimple (F x) ↔ IsSemisimple x := by
  algebraize [φ.toRingHom]
  refine ⟨MulEquiv.ofBijective
    (pinnedBaseChange (D.isPinnedIso_dualGroupBaseChangeIso ℂ (PadicAlgCl ℓ))
      (D.dualGroupAction _ f) (D.dualGroupAction _ f) fun _ ↦ by simp)
    (pinnedBaseChange_bijective _ _ _ _ φ.bijective), fun x ↦ ?_, fun w ↦ ?_, fun t ↦ ?_,
    fun x ↦ ?_⟩
  · rw [MulEquiv.ofBijective_apply, pinnedBaseChange_right]
  · rw [MulEquiv.ofBijective_apply, pinnedBaseChange_inr]
  · rw [MulEquiv.ofBijective_apply, pinnedBaseChange_inl_torusPoints]
    congr 2
    ext y
    simp [RingHom.algebraMap_toAlgebra]
  · rw [MulEquiv.ofBijective_apply, isSemisimple_pinnedBaseChange_iff]

/-- **Inner forms have isomorphic L-groups**, also if their dual groups are chosen separately. For
`e` the identity, this compares two choices of a maximal torus and a Borel subgroup of `G`. -/
noncomputable example {k : Type v} [Field k] {G G' : FiniteTypeCommHopfAlgCat.{v, v} k}
    {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    (D : AbsoluteRootData G ι X Y) (D' : AbsoluteRootData G' ι' X' Y')
    {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G'.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj}
    (he : GaloisPoints.IsInnerTwist e) {W : Type*} [Group W]
    (f : W →* Field.absoluteGaloisGroup k) (K : Type u) [Field K] [CharZero K] :
    D.LGroup (D.dualRootModel K) f K ≃* D'.LGroup (D'.dualRootModel K) f K :=
  congr (AbsoluteRootData.dualGroupCongr K (D.map_base_comparison D' e)) (.refl _)
    (fun w ↦ AbsoluteRootData.coordinate_hom_comp_dualGroupCongr_hom K _ _ _ <| by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, AbsoluteRootData.coe_basedGaloisAction_apply,
        AbsoluteRootData.coe_basedGaloisAction_apply]
      exact (DFunLike.congr_fun (D.autCongr_comparison_comp_galoisAction D' he) (f w)).symm) K

/-- For the L-group of a quasi-split unitary group, extension of coefficients from `R` to `S`
applies the map `R → S` to the entries of a matrix in `GL_{n+1}(R)`. -/
example {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [CharZero S]
    [Algebra R S] (n : ℕ) {W : Type*} [Group W] (ε : W →* ℤˣ)
    (x : LGroup (GeneralLinear.unitaryDualPinnedAction R n ε).coordinate R) :
    GeneralLinear.pointsMulEquiv (n + 1)
        (pinnedBaseChange (GeneralLinear.isPinnedIso_baseChange_dualRootModel R n S)
          (GeneralLinear.unitaryDualPinnedAction R n ε)
          (GeneralLinear.unitaryDualPinnedAction S n ε) (fun _ ↦ by simp) x).left =
      (GeneralLinear.pointsMulEquiv (n + 1) x.left).map (algebraMap R S) := by
  rw [pinnedBaseChange_left, GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
    BialgHom.mapDomain_apply]
  exact GeneralLinear.pointToGeneralLinear_pointsBaseChange R S (n + 1) x.left

end TauCeti.Langlands.LGroup.PinnedCoefficientChecks
