/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Contraction
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.LinearAlgebra.Dual.Transfer
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars as a right adjoint of restriction, along a perfect trace

Extension of scalars along `R → S` is left adjoint to restriction. Restriction also has a right
adjoint, coextension `M ↦ Hom_R(S, M)`. When `S` is finite projective over `R`, coextension is
`Hom_R(S, R) ⊗[R] M`, and an `R`-linear functional `t : S → R` whose multiplication pairing
`(a, b) ↦ t (a * b)` is perfect identifies `Hom_R(S, R)` with `S`. So such a `t` makes extension of
scalars right adjoint to restriction as well (`ModuleCat.restrictExtendScalarsAdj`).

The counit is the contraction `S ⊗[R] M → M`, `s ⊗ m ↦ t s • m`. For finite families `x`, `y` in
`S` with `s = ∑ i, t (s * x i) • y i` for all `s`, such as a basis `y` and its dual basis `x`, the
map `N → S ⊗[R] M` corresponding to `φ : N → M` is `n ↦ ∑ i, x i ⊗ φ (y i • n)`. The value `t 1`
does not enter, and it can be zero: this is the case for the trace of a finite separable field
extension whose degree is divisible by the characteristic.

## Main declarations

* `ModuleCat.restrictExtendScalarsAdj`: the adjunction `restrictScalars ⊣ extendScalars` attached
  to `t`.
* `ModuleCat.restrictExtendScalarsAdj_counit_app_apply_tmul`: the counit sends `s ⊗ m` to
  `t s • m`.
* `ModuleCat.restrictExtendScalarsAdj_counit_app_smul_homEquiv`: the map `N → S ⊗[R] M`
  corresponding to `φ` is characterized by its contractions.
* `ModuleCat.restrictExtendScalarsAdj_homEquiv_apply_eq_sum`: the formula with dual families.
* `ModuleCat.restrictExtendScalarsAdj_unit_app_apply_eq_sum`: the unit `n ↦ ∑ i, x i ⊗ y i • n`.
* `ModuleCat.eq_of_forall_restrictExtendScalarsAdj_counit_app_smul_eq`: elements of `S ⊗[R] M` are
  separated by the contractions of their `S`-multiples.

## References

* L. Kadison, *New Examples of Frobenius Extensions*, University Lecture Series 14, AMS, 1999,
  Chapter 1.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

universe v u₁ u₂

namespace ModuleCat

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S] (t : S →ₗ[R] R)

/-- `t`, on `S` with its scalars restricted along `algebraMap R S`. -/
private noncomputable abbrev restrictFunctional :
    (restrictScalars (algebraMap R S)).obj (of S S) →ₗ[R] R :=
  t ∘ₗ (restrictScalarsAlgebraMapIso (R := R) (S := S) S).hom.hom

private theorem restrictFunctional_apply (s : S) : restrictFunctional t s = t s :=
  -- `s` is regarded as an element of the restriction of `S`, which has the same elements by
  -- definition.
  congrArg t (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) S s)

private theorem extendScalarsContraction_restrictFunctional_tmul (M : ModuleCat.{max v u₂} R)
    (s : S) (m : M) :
    (Hom.hom : ((restrictScalars (algebraMap R S)).obj ((extendScalars (algebraMap R S)).obj M) ⟶ M)
      → _) ((extendScalarsContraction (restrictFunctional t)).app M)
        (s ⊗ₜ[R, algebraMap R S] m) = t s • m :=
  (extendScalarsContraction_app_tmul (restrictFunctional t) M s m).trans
    (congrArg (· • m) (restrictFunctional_apply t s))

private theorem extendScalarsContraction_restrictFunctional_apply (M : ModuleCat.{max v u₂} R)
    (x : (extendScalars (algebraMap R S)).obj M) :
    (extendScalarsContraction (restrictFunctional t)).app M x =
      TensorProduct.lift ((LinearMap.lsmul R M).comp t) ((extendScalarsAlgebraMapIso M).hom x) := by
  obtain ⟨y, rfl⟩ : ∃ y, (extendScalarsAlgebraMapIso M).inv y = x := ⟨_, Iso.hom_inv_id_apply _ x⟩
  rw [Iso.inv_hom_id_apply]
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
    rw [extendScalarsAlgebraMapIso_inv_tmul]
    exact extendScalarsContraction_restrictFunctional_tmul t M s m
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]
    exact map_add _ _ _

variable [Module.Finite R S] [Module.Projective R S] [((LinearMap.mul R S).compr₂ t).IsPerfPair]

/-- Composing with the contraction along `t`, as an equivalence of morphism types. -/
private noncomputable def contractionHomEquiv (N : ModuleCat.{max v u₂} S)
    (M : ModuleCat.{max v u₂} R) :
    (N ⟶ (extendScalars (algebraMap R S)).obj M) ≃
      ((restrictScalars (algebraMap R S)).obj N ⟶ M) :=
  letI : Module R N := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  -- `N` and its restriction of scalars have the same carrier, with this `R`-action, by definition.
  letI c : ((restrictScalars (algebraMap R S)).obj N ⟶ M) ≃ (N →ₗ[R] M) :=
    homEquiv (M := (restrictScalars (algebraMap R S)).obj N) (N := M)
  ((extendScalarsAlgebraMapIso M).homToEquiv.trans homEquiv).trans <|
    ((TensorProduct.lift ((LinearMap.lsmul R M).comp t)).homTransferEquiv (A := S) (M := N)
      (t.bijective_smulPairing_lift_lsmul_comp
        t.bijective_smulPairing_of_isPerfPair)).toEquiv.trans c.symm

private theorem contractionHomEquiv_apply {N : ModuleCat.{max v u₂} S} {M : ModuleCat.{max v u₂} R}
    (ψ : N ⟶ (extendScalars (algebraMap R S)).obj M) :
    contractionHomEquiv t N M ψ =
      (restrictScalars (algebraMap R S)).map ψ ≫
        (extendScalarsContraction (restrictFunctional t)).app M := by
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  ext n
  -- `contractionHomEquiv` is a chain of equivalences through `N →ₗ[R] M`, for the module structure
  -- on `N` chosen inside its definition. By definition its value at `n` is that of
  -- `homTransferEquiv`; the two sides have different carrier types, so the facts are chained
  -- instead of rewritten.
  exact (LinearMap.homTransferEquiv_apply _ (t.bijective_smulPairing_lift_lsmul_comp
    t.bijective_smulPairing_of_isPerfPair) (ψ ≫ (extendScalarsAlgebraMapIso M).hom).hom n).trans
      (extendScalarsContraction_restrictFunctional_apply t M (ψ n)).symm

private theorem contractionHomEquiv_symm_apply {N : ModuleCat.{max v u₂} S}
    {M : ModuleCat.{max v u₂} R} (φ : (restrictScalars (algebraMap R S)).obj N ⟶ M) (n : N) :
    letI : Module R N := Module.compHom N (algebraMap R S)
    haveI : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    letI g : N →ₗ[R] M := φ.hom
    (contractionHomEquiv t N M).symm φ n = (extendScalarsAlgebraMapIso M).inv
      (((TensorProduct.lift ((LinearMap.lsmul R M).comp t)).homTransferEquiv (A := S)
        (t.bijective_smulPairing_lift_lsmul_comp
          t.bijective_smulPairing_of_isPerfPair)).symm g n) :=
  -- By definition: the inverse of a chain of equivalences is the chain of their inverses, and the
  -- module structure on `N` is the one chosen in `contractionHomEquiv`.
  rfl

/-- Let `S` be a finite projective `R`-algebra and `t : S → R` an `R`-linear functional whose
multiplication pairing `(a, b) ↦ t (a * b)` is perfect. Then extension of scalars is right adjoint
to restriction of scalars, with counit `s ⊗ m ↦ t s • m`. -/
noncomputable def restrictExtendScalarsAdj :
    restrictScalars.{max v u₂} (algebraMap R S) ⊣
      extendScalars.{u₁, u₂, max v u₂} (algebraMap R S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv N M := (contractionHomEquiv t N M).symm
      homEquiv_naturality_left_symm f g := by
        rw [Equiv.symm_symm, Equiv.symm_symm, contractionHomEquiv_apply, contractionHomEquiv_apply,
          Functor.map_comp, Category.assoc]
      homEquiv_naturality_right {N M M'} f g := by
        have h := (extendScalarsContraction (restrictFunctional t)).naturality g
        rw [Functor.comp_map, Functor.id_map] at h
        rw [Equiv.symm_apply_eq, contractionHomEquiv_apply, Functor.map_comp, Category.assoc, h,
          ← Category.assoc, ← contractionHomEquiv_apply, Equiv.apply_symm_apply] }

/-- The counit is the tensor contraction along `t`. -/
theorem restrictExtendScalarsAdj_counit :
    (restrictExtendScalarsAdj t).counit = extendScalarsContraction
      (t ∘ₗ (restrictScalarsAlgebraMapIso (R := R) (S := S) S).hom.hom) := by
  ext M : 2
  rw [← Adjunction.homEquiv_symm_id, restrictExtendScalarsAdj, Adjunction.mkOfHomEquiv_homEquiv,
    Equiv.symm_symm, contractionHomEquiv_apply, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The counit of the adjunction along `t` sends `s ⊗ m` to `t s • m`. -/
@[simp]
theorem restrictExtendScalarsAdj_counit_app_apply_tmul (M : ModuleCat.{max v u₂} R) (s : S)
    (m : M) :
    (Hom.hom : ((restrictScalars (algebraMap R S)).obj ((extendScalars (algebraMap R S)).obj M) ⟶ M)
      → _) ((restrictExtendScalarsAdj t).counit.app M) (s ⊗ₜ[R, algebraMap R S] m) = t s • m := by
  rw [restrictExtendScalarsAdj_counit]
  exact extendScalarsContraction_restrictFunctional_tmul t M s m

/-- The map from the restriction of `N` to `M` corresponding to `ψ : N ⟶ S ⊗[R] M` is `ψ` followed
by the contraction along `t`. -/
theorem restrictExtendScalarsAdj_homEquiv_symm_apply {N : ModuleCat.{max v u₂} S}
    {M : ModuleCat.{max v u₂} R} (ψ : N ⟶ (extendScalars (algebraMap R S)).obj M) (n : N) :
    ((restrictExtendScalarsAdj t).homEquiv N M).symm ψ n =
      (restrictExtendScalarsAdj t).counit.app M (ψ n) := by
  rw [Adjunction.homEquiv_counit]
  exact (ModuleCat.comp_apply _ _ _).trans
    (congrArg _ (ModuleCat.restrictScalars.map_apply (algebraMap R S) ψ n))

/-- The map `N ⟶ S ⊗[R] M` corresponding to `φ` is characterized by its contractions: that of
`s` times the image of `n` is `φ (s • n)`. -/
@[simp]
theorem restrictExtendScalarsAdj_counit_app_smul_homEquiv {N : ModuleCat.{max v u₂} S}
    {M : ModuleCat.{max v u₂} R} (φ : (restrictScalars (algebraMap R S)).obj N ⟶ M) (s : S)
    (n : N) :
    (Hom.hom : ((restrictScalars (algebraMap R S)).obj ((extendScalars (algebraMap R S)).obj M) ⟶ M)
      → _) ((restrictExtendScalarsAdj t).counit.app M)
        (s • (restrictExtendScalarsAdj t).homEquiv N M φ n) = φ (s • n) := by
  rw [← map_smul]
  exact (restrictExtendScalarsAdj_homEquiv_symm_apply t _ (s • n)).symm.trans
    congr($(((restrictExtendScalarsAdj t).homEquiv N M).symm_apply_apply φ) (s • n))

/-- Two elements of `S ⊗[R] M` are equal if the contractions along `t` of all their `S`-multiples
are equal. -/
theorem eq_of_forall_restrictExtendScalarsAdj_counit_app_smul_eq {M : ModuleCat.{max v u₂} R}
    {x y : (extendScalars (algebraMap R S)).obj M}
    (h : ∀ s : S, (restrictExtendScalarsAdj t).counit.app M (s • x) =
      (restrictExtendScalarsAdj t).counit.app M (s • y)) : x = y := by
  apply (extendScalarsAlgebraMapIso M).toLinearEquiv.injective
  apply (t.bijective_smulPairing_lift_lsmul_comp (F := M)
    t.bijective_smulPairing_of_isPerfPair).injective
  ext s
  rw [LinearMap.smulPairing_apply, LinearMap.smulPairing_apply, ← map_smul, ← map_smul]
  rw [restrictExtendScalarsAdj_counit] at h
  exact (extendScalarsContraction_restrictFunctional_apply t M _).symm.trans
    ((h s).trans (extendScalarsContraction_restrictFunctional_apply t M _))

/-- The map `N ⟶ S ⊗[R] M` corresponding to `φ`, in terms of finite families with
`∑ i, t (s * x i) • y i = s`, such as a basis `y` of `S` over `R` and its dual basis `x` for the
pairing of `t`. -/
theorem restrictExtendScalarsAdj_homEquiv_apply_eq_sum {N : ModuleCat.{max v u₂} S}
    {M : ModuleCat.{max v u₂} R} (φ : (restrictScalars (algebraMap R S)).obj N ⟶ M)
    {ι : Type*} [Fintype ι] (x y : ι → S) (hxy : ∀ s, ∑ i, t (s * x i) • y i = s) (n : N) :
    (restrictExtendScalarsAdj t).homEquiv N M φ n =
      ∑ i, x i ⊗ₜ[R, algebraMap R S] φ (y i • n) := by
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  rw [restrictExtendScalarsAdj, Adjunction.mkOfHomEquiv_homEquiv]
  let g : N →ₗ[R] M := φ.hom
  refine (contractionHomEquiv_symm_apply t φ n).trans ?_
  rw [t.homTransferEquiv_lift_lsmul_comp_symm_apply t.bijective_smulPairing_of_isPerfPair x y hxy g,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ extendScalarsAlgebraMapIso_inv_tmul M _ _

/-- The unit of the adjunction along `t` sends `n` to `∑ i, x i ⊗ y i • n`, for finite families `x`
and `y` as in `restrictExtendScalarsAdj_homEquiv_apply_eq_sum`. -/
theorem restrictExtendScalarsAdj_unit_app_apply_eq_sum (N : ModuleCat.{max v u₂} S)
    {ι : Type*} [Fintype ι] (x y : ι → S) (hxy : ∀ s, ∑ i, t (s * x i) • y i = s) (n : N) :
    -- `y i • n`, as an element of the restriction of scalars of `N`
    let z (i : ι) : (restrictScalars (algebraMap R S)).obj N := (y i • n : N)
    (restrictExtendScalarsAdj t).unit.app N n = ∑ i, x i ⊗ₜ[R, algebraMap R S] z i := by
  intro z
  rw [← Adjunction.homEquiv_id]
  refine (restrictExtendScalarsAdj_homEquiv_apply_eq_sum t (𝟙 _) x y hxy n).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (x i ⊗ₜ[R, algebraMap R S] ·) (ModuleCat.id_apply _ (z i))

end ModuleCat
