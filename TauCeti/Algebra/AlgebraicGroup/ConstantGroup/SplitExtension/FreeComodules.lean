/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Subcoalgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Induced
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Induced

/-!
# Enough free comodules for a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` over a commutative ring
`R`, in the sense of `TauCeti.ConstantGroup.IsSplitExtension`; for example `L = N ⋊ Γ`. This file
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
Since `Ind (X ⊗ Y)` is a retract of `Ind X ⊗ Ind Y`, induction maps this hull to the thick
tensor hull of `Ind U ⊞ Ind 𝟙`, which therefore contains enough free comodules.

The hypothesis that the subcoalgebras `S` are stable under `Γ` is essential for this argument. It
says more than that the thick tensor hull of `U` contains enough free comodules. It holds for the
permutations of the factors of a power of a group, see
`TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.WreathProduct`.

## Main results

The names are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`.

* `containsFreeComodulesOver_cosetSubmodule`: the free comodules over `S'` are retracts of
  representations induced from free comodules over `S`.
* `containsEnoughFreeComodules`: enough free comodules for `L`.
* `tensorThickHull_le_inverseImage_inducedFunctor`: induction and thick tensor hulls.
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

section Coefficients

variable {R C D Γ : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C]
  [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R D M] {S : Submodule R D}

include h in
/-- **Matrix coefficients of an induced representation.** Let `S` be a submodule of the
coordinate ring of `N` which is stable under `Γ`. If the coaction of `M` takes values in `M ⊗ S`,
then the coaction of `Ind M` takes values in `Ind M ⊗ f.cosetSubmodule s S`. -/
theorem coact_induced_mem_range_lTensor_cosetSubmodule (hρ : ∀ γ, S ≤ S.comap (ρ γ))
    (hM : ∀ m : M, coact m ∈ LinearMap.range (S.subtype.lTensor M)) (F : induced f.toCoalgHom M) :
    coact (R := R) (C := C) F ∈
      LinearMap.range ((f.cosetSubmodule s S).subtype.lTensor (induced f.toCoalgHom M)) := by
  have hs := h.isRightTransversal
  rw [LinearMap.lTensor_def]
  refine (hs.mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor _).mpr fun δ ↦ ?_
  rw [← LinearMap.lTensor_def]
  refine (mem_range_lTensor_induced_iff hs _).mpr fun γ ↦ ?_
  obtain ⟨t, ht⟩ := hM (inducedEquivPi M hs (basePointsRepresentation (H := C) _ (s δ) F) γ)
  have hres : S.subtype ∘ₗ (ρ γ⁻¹).restrict (hρ γ⁻¹) = ρ γ⁻¹ ∘ₗ S.subtype := by
    ext
    simp
  refine ⟨((ρ γ⁻¹).restrict (hρ γ⁻¹)).lTensor M t, ?_⟩
  rw [f.lTensor_restrictMulRight_coact, h.rTensor_inducedEquivPi_corestrictCoact, ← ht,
    ← LinearMap.lTensor_comp_apply, hres, LinearMap.lTensor_comp_apply]

end Coefficients

universe u v w x

section Free

variable {R : Type u} [CommRing R] {C : Type v} [CommSemiring C] [HopfAlgebra R C]
  [Module.Flat R C] {Γ : Type*} [Group Γ] [Finite Γ] {s : Γ →* WithConv (C →ₐ[R] R)}

/-- Let `q : W → V` be a surjective morphism of representations of `N`, where `V` is a
representation of `L`. Then `V` is a quotient of the representation induced from `W`. -/
theorem exists_inducedFunctor_obj_surjective {D : Type w} [CommSemiring D] [Bialgebra R D]
    {f : C →ₐc[R] D} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
    {W : FGComoduleCat.{u, w, max v x} R D} {V : FGComoduleCat.{u, v, max v x} R C}
    {q : W ⟶ (corestrict f.toCoalgHom).obj V}
    (hq : Function.Surjective q) :
    ∃ p : (FGComoduleCat.inducedFunctor h.isRightTransversal).obj W ⟶ V,
      Function.Surjective p :=
  let := Fintype.ofFinite Γ
  let := Corestrict (M := V) f.toCoalgHom
  let q' : Hom R D W V := q.hom
  ⟨ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) (h.inducedDesc q')),
    h.inducedDesc_surjective (q := q') hq⟩

variable {D : Type v} [CommSemiring D] [Bialgebra R D] {f : C →ₐc[R] D} {ρ : Representation R Γ D}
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
    rwa [map_one, BialgHom.restrictMulRight_one] at hx
  refine .of_exists_surjective j hr' fun n ↦ ?_
  let X := FGComoduleCat.free R E' (Fin n → R)
  obtain ⟨V, ⟨e⟩⟩ := i.exists_corestrict_iso_of_leftInverse hr
    ((corestrict (f.toCoalgHom.comp j)).obj X)
      ((f.toCoalgHom.comp j).corestrictCoact_mem_range_lTensor (M := X) hfj)
  obtain ⟨m, p, hp⟩ := exists_free_surjective V
  -- So it is a quotient of a free comodule `W` over `E`, and `X` is a quotient of `Ind W`.
  let W := (corestrict i).obj (FGComoduleCat.free R E (Fin m → R))
  let e' := e ≪≫ (j.corestrictCompIso f.toCoalgHom).app X
  let q : W ⟶ (corestrict f.toCoalgHom).obj ((corestrict j).obj X) := (corestrict i).map p ≫ e'.hom
  have hq : Function.Surjective q := by
    rw [ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso e'.hom).surjective.comp hp
  have hW (x : W) : coact (R := R) (C := D) x ∈
      LinearMap.range ((LinearMap.range i.toLinearMap).subtype.lTensor W) :=
    i.corestrictCoact_mem_range_lTensor (M := FGComoduleCat.free R E (Fin m → R))
      (Submodule.range_subtype _).ge x
  refine ⟨_, hInd _ (hE m), fun w ↦ ?_, h.exists_inducedFunctor_obj_surjective hq⟩
  have hw := h.coact_induced_mem_range_lTensor_cosetSubmodule hρ hW w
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

attribute [local instance] TauCeti.Comodule.tensor in
/-- The representation induced from a tensor product is a retract of the tensor product of the
induced representations. -/
theorem nonempty_retract_inducedFunctor_obj_tensorObj (X Y : FGComoduleCat.{u, u, u} R D) :
    Nonempty (Retract ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj (X ⊗ Y))
      ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj X ⊗
        (FGComoduleCat.inducedFunctor h.isRightTransversal).obj Y)) := by
  obtain ⟨i, r, hr⟩ := h.exists_leftInverse_induced_tensor (M := X) (M' := Y)
  exact ⟨⟨ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) i),
    ObjectProperty.homMk (ComoduleCat.ofHom (R := R) (C := C) r),
    hom_ext_toLinearMap (LinearMap.ext hr)⟩⟩

/-- **Induction and thick tensor hulls.** A linearly split thick class of representations of `L`
which is closed under tensor products contains the representations induced from the thick tensor
hull of `U`, if it contains those induced from `U` and from the trivial representation. -/
theorem tensorThickHull_le_inverseImage_inducedFunctor {U : FGComoduleCat.{u, u, u} R D}
    {P : ObjectProperty (FGComoduleCat.{u, u, u} R C)} [P.IsLinearlySplitThick] [TensorLE P P P]
    (hU : P ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj U))
    (h₁ : P ((FGComoduleCat.inducedFunctor h.isRightTransversal).obj (𝟙_ _))) :
    tensorThickHull U ≤ P.inverseImage (FGComoduleCat.inducedFunctor h.isRightTransversal) := by
  have := IsLinearlySplitThick.inverseImage (Q := P)
    (FGComoduleCat.inducedFunctor.{u, u, u, u} h.isRightTransversal)
    (·.induced h.isRightTransversal)
  refine tensorThickHull_le_iff_forall_tensorPow.mpr fun n ↦ ?_
  induction n with
  | zero => exact h₁
  | succ n ih =>
    rw [tensorPow_succ]
    obtain ⟨t⟩ := h.nonempty_retract_inducedFunctor_obj_tensorObj U (tensorPow U n)
    exact P.prop_of_retract t (P.prop_tensor hU ih)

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
