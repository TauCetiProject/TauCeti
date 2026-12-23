/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Full
public import TauCeti.Algebra.Coalgebra.Comodule.Free.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Resolution
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Split
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Bounded
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ExternalTensor
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Resolutions by external tensor products

Let `B₁` and `B₂` be coalgebras over a commutative ring `R` which have split finite subcoalgebras,
for instance `R ⊗ A₁` and `R ⊗ A₂` for coalgebras `A₁`, `A₂` that are free over a principal ideal
domain `k`, and `R` any commutative `k`-algebra. Let `V` be a comodule over `B₁ ⊗ B₂` which is
finite and projective over `R`. This file constructs a resolution of `V`, in general unbounded to
the left, by external tensor products `M ⊠ N` of finite projective comodules over `B₁` and `B₂`,
such that the matrix coefficients of all of the `M`, and of all of the `N`, lie in one finite
subcoalgebra of `B₁`, and of `B₂` respectively. If `W` is another comodule over `B₁ ⊗ B₂` which is
finite and projective over `R`, then a morphism `V → W` lifts to a morphism of such resolutions with
common subcoalgebras. Throughout, a comodule or coalgebra is called finite or projective if its
underlying `R`-module is.

For coordinate rings of affine group schemes `G₁` and `G₂` this resolves representations of
`G₁ × G₂` by exterior products. If `T` is a split torus in `G₁ × G₂`, only finitely many weights of
`T` occur in the whole resolution. The condition on the groups is that their coordinate rings have
split finite subcoalgebras (`TauCeti.HasSplitFiniteSubcoalgebras`). This holds for coordinate rings
which are free over a principal ideal domain such as `ℤ` or `ℤ_ℓ`, and for extensions of scalars of
these. The groups can be disconnected, and no orders are inverted.

The construction is as follows. The matrix coefficients of `V` lie in `D₁ ⊗ D₂` for split finite
projective subcoalgebras `D₁` and `D₂`, so `V` is a comodule over `D₁ ⊗ D₂`. There it has the free
resolution `TauCeti.ComoduleCat.freeResolution`, and the free comodules over `D₁ ⊗ D₂` are external
tensor products of free comodules over `D₁` and `D₂`.

## Main declarations

* `TauCeti.ComoduleCat.IsExternalTensorWithCoefficientsIn`: external tensor products of finite
  projective comodules with matrix coefficients in given subcoalgebras.
* `TauCeti.ComoduleCat.IsExternalTensorResolution`: resolutions with terms of this form.
* `TauCeti.ComoduleCat.exists_isExternalTensorResolution`: existence for a finite projective
  comodule, if `B₁` and `B₂` have split finite subcoalgebras.
* `TauCeti.ComoduleCat.exists_isExternalTensorResolution_map`: existence for a morphism of finite
  projective comodules, under the same condition.
* `TauCeti.ComoduleCat.IsExternalTensorWithCoefficientsIn.exists_finset_forall_weightSpace_eq_bot`:
  a finite set of weights which contains the weights of all external tensor products with matrix
  coefficients in given finitely generated subcoalgebras.
* `TauCeti.ComoduleCat.IsExternalTensorResolution.exists_finset_forall_weightSpace_eq_bot`:
  the same for the terms of all resolutions with matrix coefficients in these subcoalgebras.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section IX.2 and
  the proof of Proposition IX.5.1, where representations of powers of a dual group are resolved by
  exterior products. The construction here uses the coalgebra structure only, and no highest weight
  theory.
* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v₁ v₂ w

attribute [local instance] Comodule.externalTensor

section CommSemiring

variable {R : Type u} [CommSemiring R]
  {B₁ : Type v₁} [AddCommMonoid B₁] [Module R B₁] [Coalgebra R B₁]
  {B₂ : Type v₂} [AddCommMonoid B₂] [Module R B₂] [Coalgebra R B₂]

/-- The `B₁ ⊗ B₂`-comodule `X` is isomorphic to an external tensor product `M ⊠ N` of comodules over
`B₁` and `B₂` which are finite and projective over `R`, and whose matrix coefficients lie in `E₁`
and in `E₂`. -/
def IsExternalTensorWithCoefficientsIn (E₁ : Subcoalgebra R B₁) (E₂ : Subcoalgebra R B₂)
    (X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) : Prop :=
  ∃ (M : ComoduleCat.{u, v₁, max u v₁ v₂ w} R B₁) (N : ComoduleCat.{u, v₂, max u v₁ v₂ w} R B₂),
    Module.Finite R M ∧ Module.Projective R M ∧ Module.Finite R N ∧ Module.Projective R N ∧
    (∀ (φ : Module.Dual R M) (m : M), Comodule.matrixCoefficient φ m ∈ E₁) ∧
    (∀ (φ : Module.Dual R N) (n : N), Comodule.matrixCoefficient φ n ∈ E₂) ∧
    Nonempty (X ≅ of R (B₁ ⊗[R] B₂) (M ⊗[R] N))

/-- The defining property of `IsExternalTensorWithCoefficientsIn`. -/
theorem isExternalTensorWithCoefficientsIn_iff {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂}
    {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)} :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X ↔
      ∃ (M : ComoduleCat.{u, v₁, max u v₁ v₂ w} R B₁)
        (N : ComoduleCat.{u, v₂, max u v₁ v₂ w} R B₂),
        Module.Finite R M ∧ Module.Projective R M ∧ Module.Finite R N ∧ Module.Projective R N ∧
        (∀ (φ : Module.Dual R M) (m : M), Comodule.matrixCoefficient φ m ∈ E₁) ∧
        (∀ (φ : Module.Dual R N) (n : N), Comodule.matrixCoefficient φ n ∈ E₂) ∧
        Nonempty (X ≅ of R (B₁ ⊗[R] B₂) (M ⊗[R] N)) :=
  .rfl

/-- A comodule isomorphic to the external tensor product of two finite projective comodules `M` and
`N`, with matrix coefficients in `E₁` and `E₂`, satisfies `IsExternalTensorWithCoefficientsIn`. -/
theorem IsExternalTensorWithCoefficientsIn.of_externalTensor_iso {E₁ : Subcoalgebra R B₁}
    {E₂ : Subcoalgebra R B₂} {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (M : ComoduleCat.{u, v₁, max u v₁ v₂ w} R B₁) (N : ComoduleCat.{u, v₂, max u v₁ v₂ w} R B₂)
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (hM : ∀ (φ : Module.Dual R M) (m : M), Comodule.matrixCoefficient φ m ∈ E₁)
    (hN : ∀ (φ : Module.Dual R N) (n : N), Comodule.matrixCoefficient φ n ∈ E₂)
    (e : X ≅ of R (B₁ ⊗[R] B₂) (M ⊗[R] N)) :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X :=
  ⟨M, N, inferInstance, inferInstance, inferInstance, inferInstance, hM, hN, ⟨e⟩⟩

/-- The property `IsExternalTensorWithCoefficientsIn E₁ E₂` is invariant under isomorphism. -/
theorem IsExternalTensorWithCoefficientsIn.of_iso {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂}
    {X Y : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (h : IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X) (e : X ≅ Y) :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ Y := by
  obtain ⟨M, N, hM, hM', hN, hN', hE₁, hE₂, ⟨i⟩⟩ := h
  exact ⟨M, N, hM, hM', hN, hN', hE₁, hE₂, ⟨e.symm ≪≫ i⟩⟩

/-- The property `IsExternalTensorWithCoefficientsIn E₁ E₂` is monotone in `E₁` and `E₂`. -/
theorem IsExternalTensorWithCoefficientsIn.mono {E₁ F₁ : Subcoalgebra R B₁}
    {E₂ F₂ : Subcoalgebra R B₂} {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (h : IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X) (h₁ : E₁ ≤ F₁) (h₂ : E₂ ≤ F₂) :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} F₁ F₂ X := by
  obtain ⟨M, N, hM, hM', hN, hN', hE₁, hE₂, e⟩ := h
  exact ⟨M, N, hM, hM', hN, hN', fun φ m ↦ h₁ (hE₁ φ m), fun φ n ↦ h₂ (hE₂ φ n), e⟩

/-- An external tensor product of finite projective comodules is finite. -/
theorem IsExternalTensorWithCoefficientsIn.finite {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂}
    {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (h : IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X) : Module.Finite R X := by
  obtain ⟨M, N, _, _, _, _, _, _, ⟨e⟩⟩ := h
  exact .equiv (isoToLinearEquiv R _ e).symm

/-- An external tensor product of finite projective comodules is projective. -/
theorem IsExternalTensorWithCoefficientsIn.projective {E₁ : Subcoalgebra R B₁}
    {E₂ : Subcoalgebra R B₂} {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (h : IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X) : Module.Projective R X := by
  obtain ⟨M, N, _, _, _, _, _, _, ⟨e⟩⟩ := h
  exact .of_equiv (isoToLinearEquiv R _ e).symm

/-- The matrix coefficients of an external tensor product of finite projective comodules with
coefficients in `E₁` and `E₂` lie in the image of `E₁ ⊗ E₂`. -/
theorem IsExternalTensorWithCoefficientsIn.matrixCoefficient_mem {E₁ : Subcoalgebra R B₁}
    {E₂ : Subcoalgebra R B₂} {X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)}
    (h : IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X) (φ : Module.Dual R X) (x : X) :
    Comodule.matrixCoefficient φ x ∈
      LinearMap.range (TensorProduct.mapIncl E₁.toSubmodule E₂.toSubmodule) := by
  obtain ⟨M, N, _, _, _, _, hM, hN, ⟨e⟩⟩ := h
  have hφ : φ = (φ ∘ₗ e.inv.toLinearMap) ∘ₗ e.hom.toLinearMap := by
    rw [LinearMap.comp_assoc, ← toLinearMap_comp, e.hom_inv_id, toLinearMap_id, LinearMap.comp_id]
  rw [hφ, ← Comodule.matrixCoefficient_map]
  exact Comodule.matrixCoefficient_externalTensor_mem_range_mapIncl hM hN _ _

/-- Let `E₁` and `E₂` be subcoalgebras of `B₁` and `B₂` which are finitely generated as `R`-modules,
and let `f : B₁ ⊗ B₂ → R[G]` be a coalgebra map. There is a finite set `S` of weights which contains
the weights along `f` of every external tensor product of finite projective comodules with matrix
coefficients in `E₁` and `E₂`. -/
theorem IsExternalTensorWithCoefficientsIn.exists_finset_forall_weightSpace_eq_bot {G : Type*}
    {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂} (hE₁ : E₁.toSubmodule.FG)
    (hE₂ : E₂.toSubmodule.FG) (f : B₁ ⊗[R] B₂ →ₗc[R] MonoidAlgebra R G) :
    ∃ S : Finset G, ∀ X : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂),
      IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ X →
        ∀ g ∉ S, DiagonalizableGroup.weightSpace X f g = ⊥ := by
  have : Module.Finite R E₁.toSubmodule := Module.Finite.iff_fg.mpr hE₁
  have : Module.Finite R E₂.toSubmodule := Module.Finite.iff_fg.mpr hE₂
  obtain ⟨S, hS⟩ := DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot f
    (Module.Finite.iff_fg.mp (inferInstance :
      Module.Finite R (LinearMap.range (TensorProduct.mapIncl E₁.toSubmodule E₂.toSubmodule))))
  refine ⟨S, fun X hX g hg ↦ ?_⟩
  have : Module.Projective R X := hX.projective
  exact hS X hX.matrixCoefficient_mem g hg

variable {D₁ : Type v₁} [AddCommMonoid D₁] [Module R D₁] [Coalgebra R D₁]
  [Module.Finite R D₁] [Module.Projective R D₁]
  {D₂ : Type v₂} [AddCommMonoid D₂] [Module R D₂] [Coalgebra R D₂]
  [Module.Finite R D₂] [Module.Projective R D₂]

attribute [local instance] Comodule.free

/-- Let `D₁` and `D₂` be finite projective coalgebras mapping to `B₁` and `B₂`. The free comodule
over `D₁ ⊗ D₂` on a finite projective module, corestricted to `B₁ ⊗ B₂`, is an external tensor
product of finite projective comodules, with matrix coefficients in the images of `D₁` and `D₂`. -/
theorem isExternalTensorWithCoefficientsIn_corestrict_free (i₁ : D₁ →ₗc[R] B₁) (i₂ : D₂ →ₗc[R] B₂)
    (K : Type max u v₁ v₂ w) [AddCommMonoid K] [Module R K] [Module.Finite R K]
    [Module.Projective R K] :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} ((⊤ : Subcoalgebra R D₁).map i₁)
      ((⊤ : Subcoalgebra R D₂).map i₂)
      ((corestrict (Coalgebra.TensorProduct.map i₁ i₂)).obj
        (of R (D₁ ⊗[R] D₂) (WithConv (Module.Dual R (D₁ ⊗[R] D₂)) ⊗[R] K))) := by
  let M₀ := of R D₁ (WithConv (Module.Dual R D₁) ⊗[R] K)
  let N₀ := of R D₂ (WithConv (Module.Dual R D₂) ⊗[R] ULift.{max v₁ v₂ w} R)
  let e₁ := externalTensorFreeIso R D₁ D₂ K (ULift.{max v₁ v₂ w} R)
  let e₂ := freeIsoOfLinearEquiv R (D₁ ⊗[R] D₂)
    ((ULift.moduleEquiv : ULift.{max v₁ v₂ w} R ≃ₗ[R] R).lTensor K ≪≫ₗ TensorProduct.rid R K)
  refine .of_externalTensor_iso ((corestrict i₁).obj M₀) ((corestrict i₂).obj N₀) ?_ ?_ ?_
  · exact fun φ m ↦ Subcoalgebra.mem_toSubmodule.mp <| (Subcoalgebra.map_top_toSubmodule i₁).symm ▸
      matrixCoefficient_corestrict_mem_range i₁ M₀ φ m
  · exact fun φ n ↦ Subcoalgebra.mem_toSubmodule.mp <| (Subcoalgebra.map_top_toSubmodule i₂).symm ▸
      matrixCoefficient_corestrict_mem_range i₂ N₀ φ n
  · refine (corestrict (Coalgebra.TensorProduct.map i₁ i₂)).mapIso (e₁ ≪≫ e₂).symm ≪≫ eqToIso ?_
    -- After unfolding `corestrict` on objects, both sides are bundled from the module `M₀ ⊗ N₀`,
    -- and `externalTensor_corestrict` identifies their coactions.
    rw [corestrict_obj, corestrict_obj, corestrict_obj, ← Comodule.externalTensor_corestrict]

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R]
  {B₁ : Type v₁} [AddCommMonoid B₁] [Module R B₁] [Coalgebra R B₁]
  {B₂ : Type v₂} [AddCommMonoid B₂] [Module R B₂] [Coalgebra R B₂]

/-- The complex `K` with augmentation `ε : K.X 0 ⟶ V` is a resolution of `V`, all of whose terms are
external tensor products of finite projective comodules with matrix coefficients in the fixed
subcoalgebras `E₁` and `E₂`. -/
structure IsExternalTensorResolution (E₁ : Subcoalgebra R B₁) (E₂ : Subcoalgebra R B₂)
    (K : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ)
    {V : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)} (ε : K.X 0 ⟶ V) : Prop where
  /-- Every term is an external tensor product with coefficients in `E₁` and `E₂`. -/
  isExternalTensor_X (n : ℕ) :
    IsExternalTensorWithCoefficientsIn.{u, v₁, v₂, w} E₁ E₂ (K.X n)
  /-- The augmentation is surjective. -/
  surjective : Function.Surjective ε
  /-- The augmented complex is exact at the degree zero term. -/
  exact_zero : Function.Exact (K.d 1 0) ε
  /-- The complex is exact in positive degrees. -/
  exact_succ (n : ℕ) : Function.Exact (K.d (n + 2) (n + 1)) (K.d (n + 1) n)

/-- A resolution with matrix coefficients in `E₁` and `E₂` is one with matrix coefficients in all
larger subcoalgebras. -/
theorem IsExternalTensorResolution.mono {E₁ F₁ : Subcoalgebra R B₁} {E₂ F₂ : Subcoalgebra R B₂}
    {K : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ}
    {V : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)} {ε : K.X 0 ⟶ V}
    (h : IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K ε) (h₁ : E₁ ≤ F₁) (h₂ : E₂ ≤ F₂) :
    IsExternalTensorResolution.{u, v₁, v₂, w} F₁ F₂ K ε :=
  { h with isExternalTensor_X n := (h.isExternalTensor_X n).mono h₁ h₂ }

/-- Composing the augmentation of a resolution of `V` with an isomorphism `V ≅ W` gives a resolution
of `W`. -/
theorem IsExternalTensorResolution.comp_iso {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂}
    {K : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ}
    {V W : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)} {ε : K.X 0 ⟶ V}
    (h : IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K ε) (e : V ≅ W) :
    IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K (ε ≫ e.hom) where
  isExternalTensor_X := h.isExternalTensor_X
  surjective := by
    rw [ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso e.hom).surjective.comp h.surjective
  exact_zero := by
    rw [ConcreteCategory.coe_comp]
    exact h.exact_zero.comp_injective _ (ConcreteCategory.bijective_of_isIso e.hom).injective
      (map_zero _)
  exact_succ := h.exact_succ

/-- Let `D₁` and `D₂` be finite projective coalgebras mapping to `B₁` and `B₂`. The free resolution
of a comodule over `D₁ ⊗ D₂` which is finite and projective over `R`, corestricted to `B₁ ⊗ B₂`, is
a resolution by external tensor products of finite projective comodules, with matrix coefficients in
the images of `D₁` and `D₂`. -/
theorem isExternalTensorResolution_corestrict_freeResolution
    {D₁ : Type v₁} [AddCommMonoid D₁] [Module R D₁] [Coalgebra R D₁]
    [Module.Finite R D₁] [Module.Projective R D₁]
    {D₂ : Type v₂} [AddCommMonoid D₂] [Module R D₂] [Coalgebra R D₂]
    [Module.Finite R D₂] [Module.Projective R D₂] (i₁ : D₁ →ₗc[R] B₁) (i₂ : D₂ →ₗc[R] B₂)
    (V : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (D₁ ⊗[R] D₂)) [Module.Finite R V]
    [Module.Projective R V] :
    IsExternalTensorResolution.{u, v₁, v₂, w} ((⊤ : Subcoalgebra R D₁).map i₁)
      ((⊤ : Subcoalgebra R D₂).map i₂)
      (((corestrict (Coalgebra.TensorProduct.map i₁ i₂)).mapHomologicalComplex _).obj
        ((freeResolution.{u, max v₁ v₂, w} R (D₁ ⊗[R] D₂)).obj V))
      ((corestrict (Coalgebra.TensorProduct.map i₁ i₂)).map
        (freeResolutionAugmentation.{u, max v₁ v₂, w} V)) where
  isExternalTensor_X n := by
    obtain ⟨K, _, _, ⟨e⟩⟩ := exists_freeResolution_X_iso.{u, max v₁ v₂, w} V n
    rw [freeOnUnderlying_obj] at e
    exact (isExternalTensorWithCoefficientsIn_corestrict_free.{u, v₁, v₂, w} i₁ i₂ K).of_iso
      ((corestrict (Coalgebra.TensorProduct.map i₁ i₂)).mapIso e.symm)
  -- By definition, `corestrict` changes neither the underlying modules nor the underlying functions
  -- of morphisms (`corestrict_obj` and `corestrict_map_apply`). So each of the remaining conditions
  -- is the condition for the free resolution itself.
  surjective := freeResolutionAugmentation_surjective.{u, max v₁ v₂, w} V
  exact_zero := by
    rw [Functor.mapHomologicalComplex_obj_d]
    exact freeResolution_exact_zero.{u, max v₁ v₂, w} V
  exact_succ n := by
    rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d]
    exact freeResolution_exact_succ.{u, max v₁ v₂, w} V n

/-- **Only finitely many weights occur in resolutions by external tensor products with matrix
coefficients in finitely generated subcoalgebras.** Let `E₁` and `E₂` be finitely generated as
`R`-modules. For a coalgebra map `f : B₁ ⊗ B₂ → R[G]`, for instance the restriction of functions to
a split torus with character lattice `G`, there is a finite set `S` of weights which contains the
weights along `f` of every term of every resolution by external tensor products with matrix
coefficients in `E₁` and `E₂`. -/
theorem IsExternalTensorResolution.exists_finset_forall_weightSpace_eq_bot {G : Type*}
    {E₁ : Subcoalgebra R B₁} {E₂ : Subcoalgebra R B₂} (hE₁ : E₁.toSubmodule.FG)
    (hE₂ : E₂.toSubmodule.FG) (f : B₁ ⊗[R] B₂ →ₗc[R] MonoidAlgebra R G) :
    ∃ S : Finset G,
      ∀ (K : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ)
        (V : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) (ε : K.X 0 ⟶ V),
        IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K ε →
          ∀ n, ∀ g ∉ S, DiagonalizableGroup.weightSpace (K.X n) f g = ⊥ := by
  obtain ⟨S, hS⟩ := IsExternalTensorWithCoefficientsIn.exists_finset_forall_weightSpace_eq_bot.{
    u, v₁, v₂, w} hE₁ hE₂ f
  exact ⟨S, fun K _ _ h n ↦ hS (K.X n) (h.isExternalTensor_X n)⟩

/-- **Morphisms lift to resolutions by external tensor products.** Let `B₁` and `B₂` have split
finite subcoalgebras. A morphism between comodules over `B₁ ⊗ B₂` which are finite and projective
over `R` lifts to a morphism between some resolutions of them by external tensor products of finite
projective comodules, with matrix coefficients in common finite subcoalgebras of `B₁` and `B₂`. -/
theorem exists_isExternalTensorResolution_map [HasSplitFiniteSubcoalgebras R B₁]
    [HasSplitFiniteSubcoalgebras R B₂]
    {V W : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)} [Module.Finite R V]
    [Module.Projective R V] [Module.Finite R W] [Module.Projective R W] (f : V ⟶ W) :
    ∃ (E₁ : Subcoalgebra R B₁) (E₂ : Subcoalgebra R B₂)
      (K L : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ)
      (ε : K.X 0 ⟶ V) (η : L.X 0 ⟶ W) (φ : K ⟶ L),
      Module.Finite R E₁.toSubmodule ∧ Module.Finite R E₂.toSubmodule ∧
      IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K ε ∧
      IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ L η ∧ φ.f 0 ≫ η = ε ≫ f := by
  obtain ⟨P, hP, hVP⟩ :=
    (Comodule.coact (R := R) (C := B₁ ⊗[R] B₂) (M := V)).exists_fg_forall_mem_range_lTensor
  obtain ⟨Q, hQ, hWQ⟩ :=
    (Comodule.coact (R := R) (C := B₁ ⊗[R] B₂) (M := W)).exists_fg_forall_mem_range_lTensor
  obtain ⟨D₁, _, _, _, i₁, r₁, D₂, _, _, _, i₂, r₂, _, _, _, _, hr₁, hr₂, h⟩ :=
    HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg (hP.sup hQ)
  let j := Coalgebra.TensorProduct.map i₁ i₂
  have hr := Coalgebra.TensorProduct.leftInverse_map hr₁ hr₂
  obtain ⟨V', ⟨eV⟩⟩ := exists_corestrict_iso_of_leftInverse hr V fun v ↦
    TensorProduct.range_map_mono le_rfl
      (P.range_subtype.trans_le (le_sup_left.trans h)) (hVP v)
  obtain ⟨W', ⟨eW⟩⟩ := exists_corestrict_iso_of_leftInverse hr W fun w ↦
    TensorProduct.range_map_mono le_rfl
      (Q.range_subtype.trans_le (le_sup_right.trans h)) (hWQ w)
  -- `corestrict` keeps the underlying module (`corestrict_obj`), so finiteness and projectivity of
  -- the corestrictions of `V'` and `W'` are those of `V'` and `W'`.
  have : Module.Finite R V' := .equiv (isoToLinearEquiv R _ eV).symm
  have : Module.Projective R V' := .of_equiv (isoToLinearEquiv R _ eV).symm
  have : Module.Finite R W' := .equiv (isoToLinearEquiv R _ eW).symm
  have : Module.Projective R W' := .of_equiv (isoToLinearEquiv R _ eW).symm
  have := full_corestrict_of_leftInverse.{u, max v₁ v₂, max v₁ v₂, max u v₁ v₂ w} hr
  obtain ⟨g, hg⟩ := (corestrict j).map_surjective (eV.hom ≫ f ≫ eW.inv)
  have h₁ := (isExternalTensorResolution_corestrict_freeResolution.{u, v₁, v₂, w} i₁ i₂ V').comp_iso
    eV
  have h₂ := (isExternalTensorResolution_corestrict_freeResolution.{u, v₁, v₂, w} i₁ i₂ W').comp_iso
    eW
  refine ⟨_, _, _, _, _, _, ((corestrict j).mapHomologicalComplex _).map
    ((freeResolution.{u, max v₁ v₂, w} R (D₁ ⊗[R] D₂)).map g), ?_, ?_, h₁, h₂, ?_⟩
  · rw [Subcoalgebra.map_top_toSubmodule]
    infer_instance
  · rw [Subcoalgebra.map_top_toSubmodule]
    infer_instance
  · have hn := congrArg (corestrict j).map
      (freeResolution_map_f_zero_comp_augmentation.{u, max v₁ v₂, w} g)
    rw [Functor.map_comp, Functor.map_comp, hg] at hn
    rw [Functor.mapHomologicalComplex_map_f, ← Category.assoc, hn]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Existence of resolutions by external tensor products.** Let `B₁` and `B₂` have split finite
subcoalgebras. A comodule over `B₁ ⊗ B₂` which is finite and projective over `R` has a resolution by
external tensor products of finite projective comodules, with matrix coefficients in one finite
subcoalgebra of `B₁` and one finite subcoalgebra of `B₂`. -/
theorem exists_isExternalTensorResolution [HasSplitFiniteSubcoalgebras R B₁]
    [HasSplitFiniteSubcoalgebras R B₂]
    (V : ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) [Module.Finite R V]
    [Module.Projective R V] :
    ∃ (E₁ : Subcoalgebra R B₁) (E₂ : Subcoalgebra R B₂)
      (K : ChainComplex (ComoduleCat.{u, max v₁ v₂, max u v₁ v₂ w} R (B₁ ⊗[R] B₂)) ℕ)
      (ε : K.X 0 ⟶ V),
      Module.Finite R E₁.toSubmodule ∧ Module.Finite R E₂.toSubmodule ∧
      IsExternalTensorResolution.{u, v₁, v₂, w} E₁ E₂ K ε := by
  obtain ⟨E₁, E₂, K, _, ε, _, _, h₁, h₂, h, _⟩ :=
    exists_isExternalTensorResolution_map.{u, v₁, v₂, w} (𝟙 V)
  exact ⟨E₁, E₂, K, ε, h₁, h₂, h⟩

end CommRing

end TauCeti.ComoduleCat
