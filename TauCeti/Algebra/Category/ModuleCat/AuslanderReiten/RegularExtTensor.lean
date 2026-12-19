/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtTransposeTensor
public import TauCeti.Algebra.Category.ModuleCat.Ext.LeftRegular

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
