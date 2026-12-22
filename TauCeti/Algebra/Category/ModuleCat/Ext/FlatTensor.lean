/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.Flat.Hom

/-!
# `Ext` with coefficients in a flat tensor product

Let `R` be a commutative ring, `N` an `R`-module and `X`, `Y` two `R`-modules. Composing with the
maps `Y → N ⊗[R] Y`, `y ↦ x ⊗ y`, for `x ∈ N`, gives an `R`-linear map
`N ⊗[R] Extⁿ(X, Y) → Extⁿ(X, N ⊗[R] Y)` (`ModuleCat.tensorExt`). It is compatible with
precomposition by classes in `Ext(X', X)` (`ModuleCat.precompOfLinear_comp_tensorExt`), so it is a
morphism of the long exact sequences in the first variable.

When `R` is Noetherian, `X` is finite and `N` is flat, it is bijective
(`ModuleCat.tensorExt_bijective`, `ModuleCat.tensorExtEquiv`): `Ext` out of a finite module
commutes with flat tensor products in the coefficients. In degree zero this is the statement for
linear maps out of a finitely presented module (`TensorProduct.lTensorHomToHomLTensor_bijective`),
which holds over any commutative ring (`ModuleCat.tensorExt_zero_bijective`).
In higher degrees it follows by dimension shifting: for a surjection `Rᵐ → X` with kernel `K`,
which is finite as `R` is Noetherian, the long exact sequences give exact rows
`Extⁿ(Rᵐ, -) → Extⁿ(K, -) → Extⁿ⁺¹(X, -) → 0`, tensoring with `N` preserves the first, and the five
lemma applies.

The comparison is the input for local cohomology, which is a colimit of the groups
`Extⁿ(R ⧸ Iᵗ, -)`: over a Noetherian ring, local cohomology commutes with flat tensor products
(`localCohomology.tensorIso`).

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press (1986), Theorem 7.11.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian TensorProduct

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] (N : Type u) [AddCommGroup N] [Module R N]

/-- The comparison map `N ⊗[R] Extⁿ(X, Y) → Extⁿ(X, N ⊗[R] Y)`, sending `x ⊗ e` to `e` followed
by the map `Y → N ⊗[R] Y`, `y ↦ x ⊗ y` (`ModuleCat.tensorExt_tmul`). -/
def tensorExt (X Y : ModuleCat.{u} R) (n : ℕ) :
    N ⊗[R] Ext.{u} X Y n →ₗ[R] Ext.{u} X (of R (N ⊗[R] Y)) n :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x e ↦ e.comp (Ext.mk₀ (ofHom (TensorProduct.mk R N Y x))) (add_zero n))
    (fun x x' e ↦ by simp [ModuleCat.ofHom_add, Ext.mk₀_add])
    (fun r x e ↦ by
      rw [map_smul, show ofHom (r • TensorProduct.mk R N Y x) = r • ofHom (TensorProduct.mk R N Y x)
        from hom_ext (by simp), Ext.mk₀_smul, Ext.comp_smul])
    (fun x e e' ↦ by simp)
    (fun r x e ↦ by simp)

@[simp]
theorem tensorExt_tmul {X Y : ModuleCat.{u} R} {n : ℕ} (x : N) (e : Ext.{u} X Y n) :
    tensorExt N X Y n (x ⊗ₜ e) =
      e.comp (Ext.mk₀ (ofHom (TensorProduct.mk R N Y x))) (add_zero n) :=
  (rfl)

/-- `ModuleCat.tensorExt` commutes with precomposition by a class `α ∈ Extᵐ(X', X)`. For `m = 0`
this is its naturality in `X`; for `m = 1` and `α` the class of a short exact sequence, it is its
compatibility with the connecting maps of the long exact sequences in the first variable. -/
theorem precompOfLinear_comp_tensorExt {X X' Y : ModuleCat.{u} R} {m n p : ℕ}
    (α : Ext.{u} X' X m) (h : m + n = p) :
    α.precompOfLinear R (of R (N ⊗[R] Y)) h ∘ₗ tensorExt N X Y n =
      tensorExt N X' Y p ∘ₗ (α.precompOfLinear R Y h).lTensor N :=
  TensorProduct.ext' fun x e ↦ by simp

variable {N}

/-- In degree zero, `ModuleCat.tensorExt` is bijective for `X` finitely presented and `N` flat:
through `Ext⁰ = Hom` it is the map `N ⊗[R] (X →ₗ[R] Y) → (X →ₗ[R] N ⊗[R] Y)` of
`TensorProduct.lTensorHomToHomLTensor_bijective`. -/
theorem tensorExt_zero_bijective [Module.Flat R N] (X Y : ModuleCat.{u} R)
    [Module.FinitePresentation R X] : Function.Bijective (tensorExt N X Y 0) := by
  let e₁ : Ext.{u} X Y 0 ≃ₗ[R] (X →ₗ[R] Y) := Ext.linearEquiv₀.trans homLinearEquiv
  let e₂ : Ext.{u} X (of R (N ⊗[R] Y)) 0 ≃ₗ[R] (X →ₗ[R] N ⊗[R] Y) :=
    Ext.linearEquiv₀.trans homLinearEquiv
  have key : tensorExt N X Y 0 ∘ₗ (e₁.lTensor N).symm.toLinearMap =
      e₂.symm.toLinearMap ∘ₗ lTensorHomToHomLTensor (RingHom.id R) X N Y :=
    TensorProduct.ext' fun x g ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_lTensor, LinearEquiv.coe_lTensor, LinearMap.lTensor_tmul, tensorExt_tmul,
        e₁, e₂, LinearEquiv.trans_symm, LinearEquiv.trans_apply, Ext.linearEquiv₀_symm_apply,
        homLinearEquiv_symm_apply, AddEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
        AddEquiv.coe_toEquiv_symm, Ext.mk₀_comp_mk₀]
      refine congrArg Ext.mk₀ (hom_ext (LinearMap.ext fun y ↦ ?_))
      -- `simp` does not match `homLinearEquiv_symm_apply` and `homAddEquiv_symm_apply_hom`
      -- against the module instance of `of R (N ⊗[R] Y)` on the right, so they are used by `rw`.
      rw [homLinearEquiv_symm_apply, AddEquiv.invFun_eq_symm, homAddEquiv_symm_apply_hom]
      simp
  have h : Function.Bijective (tensorExt N X Y 0 ∘ₗ (e₁.lTensor N).symm.toLinearMap) := by
    rw [key]
    exact e₂.symm.bijective.comp (TensorProduct.lTensorHomToHomLTensor_bijective X N Y)
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at h
  exact (Function.Bijective.of_comp_iff _ (e₁.lTensor N).symm.bijective).1 h

/-- **`Ext` out of a finite module commutes with flat tensor products.** Over a Noetherian ring
`R`, for `X` finite and `N` flat, the map `N ⊗[R] Extⁿ(X, Y) → Extⁿ(X, N ⊗[R] Y)` sending `x ⊗ e`
to `e` followed by `y ↦ x ⊗ y` is bijective. -/
theorem tensorExt_bijective [IsNoetherianRing R] [Module.Flat R N] (X Y : ModuleCat.{u} R)
    [Module.Finite R X] (n : ℕ) : Function.Bijective (tensorExt N X Y n) := by
  induction n generalizing X with
  | zero =>
    have := Module.finitePresentation_of_finite R X
    exact tensorExt_zero_bijective X Y
  | succ n ih =>
    -- Dimension shifting along `0 → K → Rᵐ → X → 0`, where `K` is finite as `R` is Noetherian.
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R X
    have hS := π.shortExact_shortComplexKer hπ
    -- The long exact sequence in the first variable, for any coefficient module `Z`: the
    -- connecting map is onto because `Rᵐ` is projective.
    have hexact (Z : ModuleCat.{u} R) :
        Function.Exact ((Ext.mk₀ π.shortComplexKer.f).precompOfLinear R Z (zero_add n))
          (hS.extClass.precompOfLinear R Z (add_comm 1 n)) :=
      (ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS Z n (n + 1) (add_comm 1 n))
    have hsurj (Z : ModuleCat.{u} R) :
        Function.Surjective (hS.extClass.precompOfLinear R Z (add_comm 1 n)) := fun x ↦
      Ext.contravariant_sequence_exact₃ hS Z x (Ext.eq_zero_of_projective _) (add_comm 1 n)
    exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
      (f₁ := ((Ext.mk₀ π.shortComplexKer.f).precompOfLinear R Y (zero_add n)).lTensor N)
      (f₂ := (hS.extClass.precompOfLinear R Y (add_comm 1 n)).lTensor N)
      (g₁ := (Ext.mk₀ π.shortComplexKer.f).precompOfLinear R (of R (N ⊗[R] Y)) (zero_add n))
      (g₂ := hS.extClass.precompOfLinear R (of R (N ⊗[R] Y)) (add_comm 1 n))
      (i₁ := tensorExt N π.shortComplexKer.X₂ Y n) (i₂ := tensorExt N π.shortComplexKer.X₁ Y n)
      (i₃ := tensorExt N π.shortComplexKer.X₃ Y (n + 1))
      (precompOfLinear_comp_tensorExt N _ _) (precompOfLinear_comp_tensorExt N _ _)
      (lTensor_exact N (hexact Y) (hsurj Y)) (hexact _) (ih _).2 (ih _)
      (LinearMap.lTensor_surjective N (hsurj Y)) (hsurj _)

variable (N) in
/-- **`Ext` out of a finite module commutes with flat tensor products**, as a linear equivalence
`N ⊗[R] Extⁿ(X, Y) ≃ Extⁿ(X, N ⊗[R] Y)` given by `ModuleCat.tensorExt`. -/
def tensorExtEquiv [IsNoetherianRing R] [Module.Flat R N] (X Y : ModuleCat.{u} R)
    [Module.Finite R X] (n : ℕ) :
    N ⊗[R] Ext.{u} X Y n ≃ₗ[R] Ext.{u} X (of R (N ⊗[R] Y)) n :=
  LinearEquiv.ofBijective (tensorExt N X Y n) (tensorExt_bijective X Y n)

@[simp]
theorem tensorExtEquiv_apply [IsNoetherianRing R] [Module.Flat R N] {X Y : ModuleCat.{u} R}
    [Module.Finite R X] {n : ℕ} (t : N ⊗[R] Ext.{u} X Y n) :
    tensorExtEquiv N X Y n t = tensorExt N X Y n t :=
  LinearEquiv.ofBijective_apply _ _

@[simp]
theorem tensorExtEquiv_toLinearMap [IsNoetherianRing R] [Module.Flat R N] {X Y : ModuleCat.{u} R}
    [Module.Finite R X] {n : ℕ} :
    (tensorExtEquiv N X Y n).toLinearMap = tensorExt N X Y n :=
  LinearMap.ext tensorExtEquiv_apply

end ModuleCat
