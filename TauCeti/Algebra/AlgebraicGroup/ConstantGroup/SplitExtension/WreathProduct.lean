/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.WreathProduct
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProductResolution
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Submodule
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.FreeComodules

/-!
# Tensor generation for the semidirect product of a power of a group with a finite group

Let `G = Spec H` be an affine group over a commutative ring `R`, let `κ` be a finite set, and let a
finite group `Γ` act on the power `G ^ κ` through the wreath product `Aut H ≀ Sym(κ)`, that is, by
permutations of the factors and by automorphisms of each factor. Let `U` be a representation of `G`
on a finite projective `R`-module whose thick tensor hull contains enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`). We show that the same holds for a
representation of `G ^ κ ⋊ Γ`, if the automorphisms of the factors which occur preserve enough of
the subcoalgebras of `H` in question. There is no condition if `Γ` only permutes the factors. The
order of `Γ` is not assumed to be invertible in `R`.

The product of copies of one subcoalgebra `S` of `H` is a subcoalgebra of the coordinate ring of
`G ^ κ` which is stable under permutations of the factors. So the criterion
`TauCeti.ConstantGroup.IsSplitExtension.containsEnoughFreeComodules_tensorThickHull` applies.

For example, let `F'/F` be a finite separable extension of fields with Galois closure `K`, let `Γ`
be the Galois group of `K/F`, and let `κ` be the set of embeddings of `F'` in `K` over `F`. The dual
group of the Weil restriction from `F'` to `F` of a split reductive group is a power `G ^ κ`, and
`G ^ κ ⋊ Γ` is its L-group.

## Main results

* `TauCeti.ConstantGroup.exists_containsEnoughFreeComodules_tensorThickHull_wreathTensorPower`: the
  case of an action through the wreath product.
* `TauCeti.ConstantGroup.exists_containsEnoughFreeComodules_tensorThickHull_permutedPower`: the case
  of a permutation action.

## References

* A. Borel, *Automorphic L-functions*, §5, for the L-group of a Weil restriction.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty MonoidalCategory Limits TauCeti.FGComoduleCat
  CommHopfAlgCat

universe u

namespace TauCeti.ConstantGroup

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {κ : Type*} [Finite κ]
  {Γ : Type u} [Group Γ] [Finite Γ]

/-- **Tensor generation for an action through the wreath product.** Let `Γ` act on `G ^ κ` through
`ψ : Γ → Aut H ≀ Sym(κ)`. Let `U` be a representation of `G` on a finite projective module, such
that the thick tensor hull of `U` contains the free comodules over arbitrarily large submodules of
`H` which are stable under the automorphisms of the factors occurring in `ψ`. Then there is a
representation of `G ^ κ ⋊ Γ` on a finite projective module whose thick tensor hull contains enough
free comodules. -/
theorem exists_containsEnoughFreeComodules_tensorThickHull_wreathTensorPower
    (ψ : Γ →* WreathProduct (Aut H) κ) {U : FGComoduleCat.{u, u, u} R H} (hU : isProjective R H U)
    (h : ∀ T : Submodule R H, T.FG → ∃ S, T ≤ S ∧
      (∀ γ k, S.map ((ψ γ).left k).asIso.hom.hom.toAlgHom.toLinearMap ≤ S) ∧
        (tensorThickHull U).ContainsFreeComodulesOver S) :
    ∃ V : FGComoduleCat.{u, u, u} R
        (action ((wreathTensorPower R H κ).comp ψ)).coordinateHopfAlgebra,
      isProjective R _ V ∧ (tensorThickHull V).ContainsEnoughFreeComodules := by
  have hsplit : (tensorThickHull U).ContainsEnoughFreeComodules :=
    containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mpr fun T hT ↦
      (h T hT).imp fun _ hS ↦ ⟨hS.1, hS.2.2⟩
  have := hsplit.hasSplitFiniteSubcoalgebras
  let φ := (wreathTensorPower R H κ).comp ψ
  let ρ : Representation R Γ (tensorPower R H κ) :=
    (AlgEquiv.toLinearMapHom R _).comp ((autToAlgEquiv (tensorPower R H κ)).comp φ)
  have hρ (γ : Γ) (x : tensorPower R H κ) : ρ γ x = (φ γ).asIso.hom.hom x := by
    simp only [ρ, MonoidHom.comp_apply, AlgEquiv.toLinearMapHom_apply_apply, autToAlgEquiv_apply]
  have hL := isSplitExtension_semidirectProduct φ ρ hρ
  let W : FGComoduleCat.{u, u, u} R (tensorPower R H κ) :=
    ⨁ fun k ↦ (corestrict (includeFactor R (fun _ : κ ↦ H) k).hom.toCoalgHom).obj U
  let Ind := FGComoduleCat.inducedFunctor.{u, u, u, u} hL.isRightTransversal
  refine ⟨Ind.obj W ⊞ Ind.obj (𝟙_ _), ?_, hL.containsEnoughFreeComodules_tensorThickHull
    fun T hT ↦ ?_⟩
  · have hW : isProjective R (tensorPower R H κ) W := (prop_biproduct_iff _).mpr fun k ↦
      (CoalgHom.isProjective_corestrict_obj_iff _ U).mpr hU
    exact IsLinearlySplitThick.prop_biprod
      (isProjective_inducedFunctor_obj hL.isRightTransversal hW)
      (isProjective_inducedFunctor_obj hL.isRightTransversal (isProjective R _).prop_unit)
  · obtain ⟨M, hM, hTM⟩ := exists_fg_le_finprod_map_includeFactor R (fun _ : κ ↦ H) hT
    obtain ⟨S, hMS, hψ, hS⟩ := h (⨆ k, M k) (Submodule.fg_iSup _ hM)
    refine ⟨_, hTM.trans (finprod_le_finprod (Set.toFinite _) (Set.toFinite _)
        fun k ↦ Submodule.map_mono ((le_iSup M k).trans hMS)),
      fun γ x hx ↦ ?_,
      (ContainsFreeComodulesOver.sumsOfExternalTensors fun _ ↦ hS).mono
        (sumsOfExternalTensors_le_tensorThickHull fun _ ↦ le_rfl)⟩
    rw [Submodule.mem_comap, hρ]
    exact map_wreathTensorPower_finprod_le (ψ γ) (hψ γ) (Submodule.mem_map_of_mem hx)

/-- **Tensor generation for permuted powers.** Let the finite group `Γ` act on the finite set `κ`,
and so on `G ^ κ` by permutations of the factors. Let `U` be a representation of `G` on a finite
projective module whose thick tensor hull contains enough free comodules. Then `G ^ κ ⋊ Γ` also has
such a representation. -/
theorem exists_containsEnoughFreeComodules_tensorThickHull_permutedPower [MulAction Γ κ]
    {U : FGComoduleCat.{u, u, u} R H} (hU : isProjective R H U)
    (h : (tensorThickHull U).ContainsEnoughFreeComodules) :
    ∃ V : FGComoduleCat.{u, u, u} R (action ((wreathTensorPower R H κ).comp
        (SemidirectProduct.inr.comp (MulAction.toPermHom Γ κ)))).coordinateHopfAlgebra,
      isProjective R _ V ∧ (tensorThickHull V).ContainsEnoughFreeComodules :=
  exists_containsEnoughFreeComodules_tensorThickHull_wreathTensorPower _ hU fun T hT ↦ by
    obtain ⟨S, hTS, hS⟩ :=
      containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mp h T hT
    refine ⟨S, hTS, fun γ k ↦ le_of_eq ?_, hS⟩
    simp [TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id]

end TauCeti.ConstantGroup
