/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Subcoalgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Induced
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Induced.Finite

/-!
# Enough free comodules for a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` over a commutative ring
`R`, in the sense of `TauCeti.ConstantGroup.IsSplitExtension`; for example `L = N ⋊ Γ`. Assume that
the coordinate ring of `L` is flat over `R`, so that induction from `N` to `L` is defined. This file
passes from classes of representations of `N` which contain enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`) to such classes for `L`, by induction.
The order of `Γ` is not assumed to be invertible in `R`.

Let `S` be a split finite subcoalgebra of the coordinate ring of `N` which is stable under `Γ`. Then
the functions on `L` whose restrictions to the translates of `N` lie in `S` form a split finite
subcoalgebra `S'` (`BialgHom.cosetSubmodule`). Let `F` be a finite free comodule over
`S'`. Its restriction to `N` is a comodule over `S`, so it is a quotient of a finite free comodule
`W` over `S`. The quotient map extends to a surjective morphism `Ind W → F`
(`TauCeti.ConstantGroup.IsSplitExtension.inducedDesc`). Both are comodules over `S'`, and `F` is
projective over `S'`. So `F` is a retract of `Ind W`.

Suppose that every finitely generated submodule of the coordinate ring of `N` lies in such an `S`
for which the free comodules over `S` lie in the thick tensor hull of a representation `U` of `N`.
Induction maps this hull to the thick tensor hull of `Ind U ⊞ Ind 𝟙`
(`TauCeti.ConstantGroup.IsSplitExtension.tensorThickHull_le_inverseImage_inducedFunctor`), which
therefore contains enough free comodules.

The hypothesis that the subcoalgebras `S` are stable under `Γ` is essential for this argument. It
says more than that the thick tensor hull of `U` contains enough free comodules. It holds for the
permutations of the factors of a power of a group, see
`TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.WreathProduct`.

## Main results

The names are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`.

* `containsFreeComodulesOver_cosetSubmodule`: the free comodules over `S'` are retracts of
  representations induced from free comodules over `S`.
* `containsEnoughFreeComodules`: enough free comodules for `L`.
* `containsEnoughFreeComodules_tensorThickHull`: the thick tensor hull of `Ind U ⊞ Ind 𝟙` contains
  enough free comodules.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1, for resolutions of representations of the L-group.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.
-/

public section

open BialgHom CategoryTheory CategoryTheory.ObjectProperty MonoidalCategory Limits WithConv
  TauCeti.Comodule TauCeti.FGComoduleCat
open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ConstantGroup.IsSplitExtension

universe u v

section Free

variable {R : Type u} [CommRing R] {C : Type v} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C] {D : Type v} [CommSemiring D] [Bialgebra R D] {Γ : Type*} [Group Γ] [Finite Γ]
  {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
  (h : IsSplitExtension f s ρ)

/-- **Free comodules over the coordinate ring of a split extension.** Let `𝒲` be a class of
representations of `N` which contains the free comodules over a split finite subcoalgebra `S` of the
coordinate ring, and let `S` be stable under `Γ`. Then a class of representations of `L` which is
closed under retracts contains the free comodules over `f.cosetSubmodule s S`, if it contains the
representations induced from the objects of `𝒲`. -/
theorem containsFreeComodulesOver_cosetSubmodule {S : Submodule R D}
    (hρ : ∀ γ, S ≤ S.comap (ρ γ)) {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R D)}
    (hS : 𝒲.ContainsFreeComodulesOver S) {𝒲' : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}
    [𝒲'.IsStableUnderRetracts]
    (hInd : 𝒲 ≤ 𝒲'.inverseImage
      (FGComoduleCat.inducedFunctor.{u, v, v, max u v} h.isRightTransversal)) :
    𝒲'.ContainsFreeComodulesOver (f.cosetSubmodule s S) := by
  obtain ⟨E, _, _, _, _, _, i, r, hr, rfl, hE⟩ := containsFreeComodulesOver_iff.mp hS
  obtain ⟨E', _, _, _, _, _, j, r', hr', hj⟩ := h.exists_split_range_eq_cosetSubmodule hr hρ
  rw [← hj]
  -- The restriction to `N` of a comodule over `E'` is a comodule over `E`.
  have hfj : LinearMap.range (f.toCoalgHom.comp j).toLinearMap ≤ LinearMap.range i.toLinearMap := by
    rintro - ⟨x, rfl⟩
    have hx := mem_cosetSubmodule.mp (hj.le (LinearMap.mem_range_self _ x)) 1
    rw [map_one, BialgHom.restrictMulRight_one, BialgHom.coe_toAlgHom,
      CoalgHom.coe_toLinearMap] at hx
    rwa [CoalgHom.coe_toLinearMap, CoalgHom.comp_apply, BialgHom.coe_toCoalgHom]
  refine .of_exists_surjective j hr' fun n ↦ ?_
  let X := FGComoduleCat.free R E' (Fin n → R)
  -- By definition `corestrict` does not change the underlying modules, here and for `W` below.
  obtain ⟨V, ⟨e⟩⟩ := i.exists_corestrict_iso_of_leftInverse hr
    ((corestrict (f.toCoalgHom.comp j)).obj X) fun x ↦ by
      rw [corestrict_obj_coact]
      exact (f.toCoalgHom.comp j).corestrictCoact_mem_range_lTensor (M := X) hfj x
  obtain ⟨m, p, hp⟩ := exists_free_surjective V
  -- So it is a quotient of a free comodule `W` over `E`, and `X` is a quotient of `Ind W`.
  let W := (corestrict i).obj (FGComoduleCat.free R E (Fin m → R))
  let e' := e ≪≫ (j.corestrictCompIso f.toCoalgHom).app X
  let q : W ⟶ (corestrict f.toCoalgHom).obj ((corestrict j).obj X) := (corestrict i).map p ≫ e'.hom
  have hp' : Function.Surjective ((corestrict i).map p) := fun v ↦
    (hp v).imp fun w hw ↦ (corestrict_map_apply i p w).trans hw
  have hq : Function.Surjective q := by
    rw [ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso e'.hom).surjective.comp hp'
  have hW (x : W) : coact (R := R) (C := D) x ∈
      LinearMap.range ((LinearMap.range i.toLinearMap).subtype.lTensor W) := by
    rw [corestrict_obj_coact]
    exact i.corestrictCoact_mem_range_lTensor (M := FGComoduleCat.free R E (Fin m → R))
      (Submodule.range_subtype _).ge x
  refine ⟨_, hInd _ (hE m), fun w ↦ ?_, h.exists_inducedFunctor_obj_surjective hq⟩
  -- The module underlying `(inducedFunctor _).obj W` is by definition `induced f.toCoalgHom W`.
  have hw := h.coact_induced_mem_range_lTensor_cosetSubmodule hρ hW w
  rw [inducedFunctor_obj_coact, LinearMap.lTensor_def]
  rw [LinearMap.lTensor_def] at hw
  exact TensorProduct.range_map_mono le_rfl ((Submodule.range_subtype _).trans hj.symm).le hw

/-- **Enough free comodules for a split extension.** Let `𝒲` be a class of representations of `N`
which contains the free comodules over arbitrarily large `Γ`-stable submodules of the coordinate
ring. Then a class of representations of `L` which is closed under retracts contains enough free
comodules, if it contains the representations induced from the objects of `𝒲`. -/
theorem containsEnoughFreeComodules {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R D)}
    (h𝒲 : ∀ T : Submodule R D, T.FG →
      ∃ S, T ≤ S ∧ (∀ γ, S ≤ S.comap (ρ γ)) ∧ 𝒲.ContainsFreeComodulesOver S)
    {𝒲' : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)} [𝒲'.IsStableUnderRetracts]
    (hInd : 𝒲 ≤ 𝒲'.inverseImage
      (FGComoduleCat.inducedFunctor.{u, v, v, max u v} h.isRightTransversal)) :
    𝒲'.ContainsEnoughFreeComodules :=
  containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mpr fun N hN ↦ by
    obtain ⟨T, hT, hNT⟩ := exists_fg_le_cosetSubmodule f s hN
    obtain ⟨S, hTS, hρ, hS⟩ := h𝒲 T hT
    exact ⟨_, hNT.trans (cosetSubmodule_mono hTS),
      h.containsFreeComodulesOver_cosetSubmodule hρ hS hInd⟩

end Free

section ThickHull

variable {R : Type u} [CommRing R] {C D : Type u} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C] [CommSemiring D] [Bialgebra R D] {Γ : Type*} [Group Γ] [Finite Γ]
  {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D}
  (h : IsSplitExtension f s ρ)

/-- **Tensor generation for a split extension.** Let `U` be a representation of `N` such that its
thick tensor hull contains the free comodules over arbitrarily large `Γ`-stable submodules of the
coordinate ring. Then the thick tensor hull of `Ind U ⊞ Ind 𝟙` contains enough free comodules for
`L`. -/
theorem containsEnoughFreeComodules_tensorThickHull {U : FGComoduleCat.{u, u, u} R D}
    (hU : ∀ T : Submodule R D, T.FG →
      ∃ S, T ≤ S ∧ (∀ γ, S ≤ S.comap (ρ γ)) ∧ (tensorThickHull U).ContainsFreeComodulesOver S) :
    letI Ind := FGComoduleCat.inducedFunctor h.isRightTransversal
    (tensorThickHull (Ind.obj U ⊞ Ind.obj (𝟙_ _))).ContainsEnoughFreeComodules :=
  h.containsEnoughFreeComodules hU <| h.tensorThickHull_le_inverseImage_inducedFunctor
    ((tensorThickHull _).prop_of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
      (tensorThickHull_self _))
    ((tensorThickHull _).prop_of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
      (tensorThickHull_self _))

end ThickHull

end TauCeti.ConstantGroup.IsSplitExtension
