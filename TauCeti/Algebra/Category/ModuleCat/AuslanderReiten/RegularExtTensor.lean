/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtTransposeTensor
public import TauCeti.Algebra.Category.ModuleCat.Ext.LeftRegular
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BimodAdjunction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.ChangeBase

/-!
# `Ext¹` as a tensor product with `Ext¹` into the regular module

Let `X` be a left module over a `k`-algebra `A` with a projective resolution `0 → P₁ → P₀ → X → 0`
by finitely generated projective modules. Then the comparison
`Ext¹_A(X, A) ⊗_A M → Ext¹_A(X, M)`, `e ⊗ m ↦ (a ↦ a • m)_* e`, of `TauCeti.regularExtTensorHom` is
bijective for every left `A`-module `M` (`TauCeti.regularExtTensorHom_one_bijective`), so that
`Ext¹_A(X, M) ≃ Ext¹_A(X, A) ⊗_A M` naturally in `M` (`TauCeti.regularExtTensorEquivExt`). Here
`A` acts on the right of `Ext¹_A(X, A)` through right multiplication on `A`
(`ModuleCat.LeftRegularExt`). The proof compares both sides with the tensor product of `M` with the
Auslander--Reiten transpose of the resolution (`TauCeti.transposeTensorEquivExt`). For `X = D A`
over a hereditary Artin algebra this describes the inverse Auslander--Reiten translate as tensoring
with `Ext¹_A(D A, A)`.

If a ring `B` acts on `X` through `ρ : B →+* (End X)ᵐᵒᵖ`, then `Ext¹_A(X, A)` is a
`(B, A)`-bimodule and the comparison is `B`-linear and still bijective
(`TauCeti.sourceActionRegularExtTensorHom_one_bijective`). This gives a natural isomorphism

`Ext¹_A(X, A) ⊗_A - ≅ Ext¹_A(X, -)`

of functors from left `A`-modules to left `B`-modules (`TauCeti.bimodLeftFunctorRegularExtIso`),
and hence the adjunction `Ext¹_A(X, -) ⊣ Hom_B(Ext¹_A(X, A), -)`
(`TauCeti.extWithSourceActionFunctorAdjunction`), transported from the tensor-hom adjunction
`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`. For `X = D A` and `B = A` acting through
the right `A`-module structure of `D A`, over a hereditary Artin algebra the module `Ext¹_A(D A, M)`
is isomorphic to the inverse Auslander--Reiten translate `τ⁻ M` for each finitely generated `M`
(`ModuleCat.nonempty_linearEquiv_arInverseTranslate_ext_of_hereditary`), and hence
`τ⁻ M ≅ Ext¹_A(D A, A) ⊗_A M`
(`ModuleCat.nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj_of_hereditary`).

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Section 2.3 and Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u v

open scoped ModuleCat.LeftRegularExt

namespace TauCeti

open scoped ModuleCat.Algebra MulOpposite

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {k : Type*} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

section Resolution

variable {S : ShortComplex (ModuleCat.{max u v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]

/- The comparison with the transpose is evaluated at a module `N` kept as a variable. For the
lifted regular module `ModuleCat.of A (ULift A)` the carrier reduces to `ULift A`, on which instance
search finds the `k`-action of `ULift` instead of the action through `A` that
`TauCeti.transposeTensorEquivExt` uses, so the regular module only ever enters by substitution. -/

/-- The transpose of `P₁ → P₀` maps to `Ext¹_A(X, N)` by `t ↦ Φ(t ⊗ n)`, for the comparison `Φ`
of `TauCeti.transposeTensorEquivExt`. -/
private def transposeToExt (N : ModuleCat.{max u v} A) (n : N) :
    AuslanderReitenTranspose S.f.hom →ₗ[k] Ext S.X₃ N 1 :=
  (transposeTensorEquivExt k hS N).toLinearMap ∘ₗ (BalancedTensorProduct.mk k A).flip n

private theorem transposeToExt_apply (N : ModuleCat.{max u v} A) (n : N)
    (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS N n t =
      transposeTensorEquivExt k hS N (BalancedTensorProduct.tmul k A t n) := by
  simp [transposeToExt]

private theorem transposeToExt_op_smul (N : ModuleCat.{max u v} A) (n : N) (a : A)
    (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS N n (MulOpposite.op a • t) =
      transposeToExt (k := k) hS N (a • n) t := by
  rw [transposeToExt_apply, transposeToExt_apply, BalancedTensorProduct.balance]

private theorem transposeToExt_comp_mk₀ {N N' : ModuleCat.{max u v} A} (g : N ⟶ N') (n : N)
    (t : AuslanderReitenTranspose S.f.hom) :
    (transposeToExt (k := k) hS N n t).comp (Ext.mk₀ g) (add_zero 1) =
      transposeToExt (k := k) hS N' (g n) t := by
  rw [transposeToExt_apply, transposeToExt_apply, ← transposeTensorEquivExt_lTensor,
    BalancedTensorProduct.lTensor_tmul]

private theorem transposeToExt_surjective (N : ModuleCat.{max u v} A) (n : N)
    (hn : ∀ x : N, ∃ a : A, a • n = x) :
    Function.Surjective (transposeToExt (k := k) hS N n) := by
  intro x
  obtain ⟨z, rfl⟩ := (transposeTensorEquivExt k hS N).surjective x
  induction z using BalancedTensorProduct.induction_on with
  | ht t r =>
    obtain ⟨a, rfl⟩ := hn r
    exact ⟨MulOpposite.op a • t, by rw [transposeToExt_op_smul, transposeToExt_apply]⟩
  | ha x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hy
    exact ⟨t + t', by rw [map_add, ht, ht', map_add]⟩

private theorem transposeToRegularExt_smul (a : A) (t : AuslanderReitenTranspose S.f.hom) :
    transposeToExt (k := k) hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1)
        (MulOpposite.op a • t) =
      MulOpposite.op a •
        transposeToExt (k := k) hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1) t := by
  rw [Ext.leftRegular_smul_eq_comp_mk₀, transposeToExt_comp_mk₀, transposeToExt_op_smul]
  congr 2
  exact ULift.ext (by simp)

/-- Tensoring `t ↦ Φ(t ⊗ 1)` with `M`. -/
private def transposeTensorToRegularExtTensor (M : ModuleCat.{max u v} A) :
    BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M →ₗ[k]
      BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M :=
  BalancedTensorProduct.map (transposeToExt hS (ModuleCat.of A (ULift.{v} A)) (ULift.up 1))
    LinearMap.id (transposeToRegularExt_smul hS) (fun _ _ ↦ rfl)

private theorem transposeTensorToRegularExtTensor_surjective (M : ModuleCat.{max u v} A) :
    Function.Surjective (transposeTensorToRegularExtTensor (k := k) hS M) := by
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht e m =>
    obtain ⟨t, ht⟩ := transposeToExt_surjective (k := k) hS (ModuleCat.of A (ULift.{v} A))
      (ULift.up 1) (fun x ↦ ⟨x.down, ULift.ext (mul_one x.down)⟩) e
    exact ⟨BalancedTensorProduct.tmul k A t m, by
      rw [transposeTensorToRegularExtTensor, BalancedTensorProduct.map_tmul, LinearMap.id_apply,
        ht]⟩
  | ha x y hx hy =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨w', hw'⟩ := hy
    exact ⟨w + w', by rw [map_add, hw, hw']⟩

/-- Through `t ↦ Φ(t ⊗ 1)`, the comparison `TauCeti.regularExtTensorHom` becomes the comparison
`TauCeti.transposeTensorEquivExt` with the transpose. -/
private theorem regularExtTensorHom_transposeTensorToRegularExtTensor (M : ModuleCat.{max u v} A)
    (z : BalancedTensorProduct k A (AuslanderReitenTranspose S.f.hom) M) :
    regularExtTensorHom k S.X₃ M 1 (transposeTensorToRegularExtTensor (k := k) hS M z) =
      transposeTensorEquivExt k hS M z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht t m =>
    rw [transposeTensorToRegularExtTensor, BalancedTensorProduct.map_tmul, LinearMap.id_apply,
      regularExtTensorHom_tmul, transposeToExt_comp_mk₀, transposeToExt_apply]
    congr 2
    simp
  | ha x y hx hy => simp only [map_add, hx, hy]

include hS in
/-- **`Ext¹` into the regular module computes every `Ext¹`.** If `X` has a projective resolution
`0 → P₁ → P₀ → X → 0` with `P₀` and `P₁` finitely generated, the comparison
`Ext¹_A(X, A) ⊗_A M → Ext¹_A(X, M)` of `TauCeti.regularExtTensorHom` is bijective for every left
module `M`. -/
theorem regularExtTensorHom_one_bijective (M : ModuleCat.{max u v} A) :
    Function.Bijective (regularExtTensorHom k S.X₃ M 1) := by
  refine ⟨fun z z' hzz' ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := transposeTensorToRegularExtTensor_surjective hS M z
    obtain ⟨w', rfl⟩ := transposeTensorToRegularExtTensor_surjective hS M z'
    rw [regularExtTensorHom_transposeTensorToRegularExtTensor,
      regularExtTensorHom_transposeTensorToRegularExtTensor] at hzz'
    rw [(transposeTensorEquivExt k hS M).injective hzz']
  · obtain ⟨w, rfl⟩ := (transposeTensorEquivExt k hS M).surjective y
    exact ⟨_, regularExtTensorHom_transposeTensorToRegularExtTensor hS M w⟩

variable (k) in
/-- **`Ext¹_A(X, -)` is tensoring with `Ext¹_A(X, A)`.** If `X` has a projective resolution
`0 → P₁ → P₀ → X → 0` with `P₀` and `P₁` finitely generated, then for every left module `M` the
class of `e ⊗ m` in `Ext¹_A(X, A) ⊗_A M` corresponds to the pushforward of `e` along `a ↦ a • m`
(`TauCeti.regularExtTensorEquivExt_apply`). This is natural in `M`
(`TauCeti.regularExtTensorHom_lTensor`). -/
def regularExtTensorEquivExt (M : ModuleCat.{max u v} A) :
    BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M ≃ₗ[k] Ext S.X₃ M 1 :=
  LinearEquiv.ofBijective (regularExtTensorHom k S.X₃ M 1) (regularExtTensorHom_one_bijective hS M)

/-- The equivalence `TauCeti.regularExtTensorEquivExt` is the comparison
`TauCeti.regularExtTensorHom`. -/
@[simp]
theorem regularExtTensorEquivExt_apply (M : ModuleCat.{max u v} A)
    (z : BalancedTensorProduct k A (Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) M) :
    regularExtTensorEquivExt k hS M z = regularExtTensorHom k S.X₃ M 1 z :=
  (rfl)

end Resolution

end TauCeti

/-! The source-action form is stated over `ℤ`, as are the tensor products of
`TauCeti.BalancedTensorProduct.bimodLeftFunctor`, so it lies outside the scope of the local
instance `ModuleCat.moduleOfAlgebra` and of `ModuleCat.Algebra`, which would otherwise also act on
modules through `ℤ`. -/

namespace TauCeti

open TauCeti.Abelian

attribute [local instance 100] BalancedTensorProduct.leftModule

variable {A : Type u} [Ring A]

section SourceAction

variable {S : ShortComplex (ModuleCat.{max u v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]
  {B : Type*} [Semiring B] (ρ : B →+* (End S.X₃)ᵐᵒᵖ)

include hS in
/-- For any commutative ring `R` over which `A` is an algebra, the `B`-linear comparison
`Ext¹_A(X, A) ⊗_A M → Ext¹_A(X, M)` of `TauCeti.sourceActionRegularExtTensorHom` is bijective. -/
private theorem sourceActionRegularExtTensorHom_one_bijective_of_algebra (R : Type*) [CommRing R]
    [Algebra R A] (M : ModuleCat.{max u v} A) :
    Function.Bijective (sourceActionRegularExtTensorHom ρ M 1) := by
  -- The comparison formed over `ℤ` factors through the comparison `TauCeti.regularExtTensorHom`
  -- formed over `R`, after forgetting the action of `B` and changing the ground ring of the tensor
  -- product from `ℤ` to `R`. The lemma is stated for a general `R`, used only for `R = ℤ`, so that
  -- the action of `R` on `M` through `A` (`ModuleCat.moduleOfAlgebra`) is kept apart from the
  -- canonical action of `ℤ`.
  -- `R` acts on Ext through the `R`-linear structure of `ModuleCat A`, and on `M` through `A`.
  let : Linear R (ModuleCat.{max u v} A) := ModuleCat.Algebra.instLinear
  let := ModuleCat.moduleOfAlgebra R M
  have := ModuleCat.isScalarTower_moduleOfAlgebra R M
  -- Forget the action of `B` on the first factor, then change the ground ring from `ℤ` to `R`.
  let c₁ := BalancedTensorProduct.congr (A := A)
    (ExtWithSourceAction.toExt (Y := ModuleCat.of A (ULift.{v} A)) (n := 1) ρ).toIntLinearEquiv
    (LinearEquiv.refl ℤ M)
    (fun a e ↦ by
      rw [AddEquiv.coe_toIntLinearEquiv]
      exact ExtWithSourceAction.toExt_leftRegular_smul ρ (MulOpposite.op a) e)
    (fun _ _ ↦ by rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply])
  let c₂ := BalancedTensorProduct.changeBaseLinearEquiv ℤ R (A := A)
    (M := Ext S.X₃ (ModuleCat.of A (ULift.{v} A)) 1) (N := M)
  have hc (e : ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1) (m : M) :
      RestrictScalars.addEquiv ℤ R _ (c₂ (c₁ (BalancedTensorProduct.tmul ℤ A e m))) =
        BalancedTensorProduct.tmul R A (ExtWithSourceAction.toExt ρ e) m := by
    rw [BalancedTensorProduct.congr_tmul, AddEquiv.coe_toIntLinearEquiv, LinearEquiv.refl_apply,
      BalancedTensorProduct.changeBaseLinearEquiv_tmul, AddEquiv.apply_symm_apply]
  have h : ⇑(sourceActionRegularExtTensorHom ρ M 1) = (ExtWithSourceAction.toExt ρ).symm ∘
      regularExtTensorHom R S.X₃ M 1 ∘ RestrictScalars.addEquiv ℤ R _ ∘ c₂ ∘ c₁ := by
    funext z
    simp only [Function.comp_apply]
    rw [AddEquiv.eq_symm_apply]
    induction z using BalancedTensorProduct.induction_on with
    | ht e m =>
      rw [toExt_sourceActionRegularExtTensorHom_tmul, hc, regularExtTensorHom_tmul]
    | ha x y hx hy => simp only [map_add, hx, hy]
  rw [h]
  exact (ExtWithSourceAction.toExt ρ).symm.bijective.comp
    ((regularExtTensorHom_one_bijective hS M).comp
      ((RestrictScalars.addEquiv ℤ R _).bijective.comp (c₂.bijective.comp c₁.bijective)))

include hS in
/-- **`Ext¹` into the regular module computes every `Ext¹`, compatibly with a source action.** If
`X` has a projective resolution `0 → P₁ → P₀ → X → 0` with `P₀` and `P₁` finitely generated, then
for every action `ρ` of `B` on `X` and every left module `M`, the `B`-linear comparison
`Ext¹_A(X, A) ⊗_A M → Ext¹_A(X, M)` of `TauCeti.sourceActionRegularExtTensorHom` is bijective. -/
theorem sourceActionRegularExtTensorHom_one_bijective (M : ModuleCat.{max u v} A) :
    Function.Bijective (sourceActionRegularExtTensorHom ρ M 1) :=
  sourceActionRegularExtTensorHom_one_bijective_of_algebra hS ρ ℤ M

end SourceAction

section SourceActionFunctor

variable {S : ShortComplex (ModuleCat.{max u v} A)} (hS : S.ShortExact)
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]
  {B : Type*} [Ring B] (ρ : B →+* (End S.X₃)ᵐᵒᵖ)

/-- **`Ext¹_A(X, -)` is tensoring with the bimodule `Ext¹_A(X, A)`.** If `X` has a projective
resolution `0 → P₁ → P₀ → X → 0` with `P₀` and `P₁` finitely generated and `B` acts on `X`, then
`Ext¹_A(X, A)` is a `(B, A)`-bimodule and `Ext¹_A(X, A) ⊗_A - ≅ Ext¹_A(X, -)` as functors from left
`A`-modules to left `B`-modules. The component at `M` is the comparison
`TauCeti.sourceActionRegularExtTensorHom`, sending `e ⊗ m` to the pushforward of `e` along
`a ↦ a • m`. -/
def bimodLeftFunctorRegularExtIso :
    BalancedTensorProduct.bimodLeftFunctor B A
        (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1) ≅
      ExtWithSourceAction.functor ρ 1 :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofBijective (sourceActionRegularExtTensorHom ρ M 1)
      (sourceActionRegularExtTensorHom_one_bijective hS ρ M)).toModuleIso)
    (fun g ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
      (congrArg (sourceActionRegularExtTensorHom ρ _ 1)
        (BalancedTensorProduct.lTensorLeft_apply ℤ _ B g.hom z)).trans
        (sourceActionRegularExtTensorHom_lTensor ρ g 1 z)))

/-- The components of `TauCeti.bimodLeftFunctorRegularExtIso` are the comparisons
`TauCeti.sourceActionRegularExtTensorHom`. -/
@[simp]
theorem bimodLeftFunctorRegularExtIso_hom_app_hom (M : ModuleCat.{max u v} A) :
    ((bimodLeftFunctorRegularExtIso hS ρ).hom.app M).hom = sourceActionRegularExtTensorHom ρ M 1 :=
  (rfl)

/-- **`Ext¹_A(X, -)` is left adjoint to `Hom_B(Ext¹_A(X, A), -)`.** If `X` has a projective
resolution `0 → P₁ → P₀ → X → 0` with `P₀` and `P₁` finitely generated and `B` acts on `X`, the
functor `Ext¹_A(X, -)` to left `B`-modules is left adjoint to `Hom_B(Ext¹_A(X, A), -)`, transported
from the tensor–Hom adjunction `TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction` along
`TauCeti.bimodLeftFunctorRegularExtIso`. -/
def extWithSourceActionFunctorAdjunction :
    ExtWithSourceAction.functor ρ 1 ⊣ BalancedTensorProduct.bimodHomRight B A
      (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1) :=
  (BalancedTensorProduct.bimodLeftHomAdjunction B A _).ofNatIsoLeft
    (bimodLeftFunctorRegularExtIso hS ρ)

/-- The hom-equivalence of `TauCeti.extWithSourceActionFunctorAdjunction` is that of
`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`, after precomposing with the comparison
`TauCeti.bimodLeftFunctorRegularExtIso`. -/
theorem extWithSourceActionFunctorAdjunction_homEquiv_apply {M : ModuleCat.{max u v} A}
    {N : ModuleCat B} (f : (ExtWithSourceAction.functor ρ 1).obj M ⟶ N) :
    (extWithSourceActionFunctorAdjunction hS ρ).homEquiv M N f =
      (BalancedTensorProduct.bimodLeftHomAdjunction B A _).homEquiv M N
        ((bimodLeftFunctorRegularExtIso hS ρ).hom.app M ≫ f) :=
  Adjunction.homEquiv_ofNatIsoLeft_apply _ _ f

/-- The inverse hom-equivalence of `TauCeti.extWithSourceActionFunctorAdjunction` is that of
`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`, followed by the inverse of the comparison
`TauCeti.bimodLeftFunctorRegularExtIso`. -/
theorem extWithSourceActionFunctorAdjunction_homEquiv_symm_apply {M : ModuleCat.{max u v} A}
    {N : ModuleCat B}
    (f : M ⟶ (BalancedTensorProduct.bimodHomRight B A
      (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1)).obj N) :
    ((extWithSourceActionFunctorAdjunction hS ρ).homEquiv M N).symm f =
      (bimodLeftFunctorRegularExtIso hS ρ).inv.app M ≫
        ((BalancedTensorProduct.bimodLeftHomAdjunction B A _).homEquiv M N).symm f :=
  Adjunction.homEquiv_ofNatIsoLeft_symm_apply _ _ f

end SourceActionFunctor

end TauCeti
