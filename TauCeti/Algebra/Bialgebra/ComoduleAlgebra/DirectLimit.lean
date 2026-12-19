/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.DirectLimit

/-!
# Directed colimits of comodule algebras

Let `(Hᵢ, fᵢⱼ)` be a directed system of `R`-bialgebras, and let `(Aᵢ, gᵢⱼ)` be a directed system of
`R`-algebras. Let each `Aᵢ` be a right `Hᵢ`-comodule algebra, and let the transition maps respect
the coactions. Then the colimit `DirectLimit A g` is a right comodule algebra over the bialgebra
`DirectLimit H f` (`DirectLimit.instBialgebra`). Its coaction is the unique linear map whose
restriction to each `Aᵢ` is the coaction of `Aᵢ`.

For commutative algebras this is the action of an inverse limit of affine group schemes `Spec Hᵢ`
on an inverse limit of affine schemes `Spec Aᵢ`, for example on a tower of torsors.

## Main definitions

* `TauCeti.ComoduleAlgebra.directLimitCoact`: the coaction on the colimit.
* `TauCeti.ComoduleAlgebra.directLimit`: the comodule algebra structure on the colimit.

## Main results

* `TauCeti.ComoduleAlgebra.directLimitCoact_mk`: the coaction on the image of a stage.
* `TauCeti.ComoduleAlgebra.directLimitCoact_unique`: the restrictions to the stages determine the
  coaction.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §4.1, for comodule algebras.
-/

public section

open TensorProduct Coalgebra

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

variable {R : Type*} [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {H A : ι → Type*} [∀ i, Semiring (H i)] [∀ i, Bialgebra R (H i)] [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] [∀ i, ComoduleAlgebra R (H i) (A i)]
  (f : ∀ i j, i ≤ j → H i →ₐc[R] H j) [DirectedSystem H (f · · ·)]
  (g : ∀ i j, i ≤ j → A i →ₐ[R] A j) [DirectedSystem A (g · · ·)]

/-- The coaction on a directed colimit of comodule algebras. The hypothesis `hg` says that the
transition maps respect the coactions. -/
noncomputable def directLimitCoact
    (hg : ∀ i j h x, coact (R := R) (C := H j) (g i j h x) =
      TensorProduct.map (g i j h).toLinearMap (f i j h : H i →ₗ[R] H j) (coact x)) :
    DirectLimit A g →ₗ[R] DirectLimit A g ⊗[R] DirectLimit H f :=
  DirectLimit.Module.lift R ι A g
    (fun i ↦
      TensorProduct.map (DirectLimit.Module.of R ι A g i) (DirectLimit.Module.of R ι H f i) ∘ₗ
        coact (R := R) (C := H i))
    fun i j h x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, TensorProduct.map_map]
      congr 2
      · ext y
        exact DirectLimit.Module.of_f (f := g)
      · ext y
        exact DirectLimit.Module.of_f (f := f)

variable {f g}
  (hg : ∀ i j h x, coact (R := R) (C := H j) (g i j h x) =
    TensorProduct.map (g i j h).toLinearMap (f i j h : H i →ₗ[R] H j) (coact x))

/-- The coaction of the colimit on the image of a stage. -/
@[simp]
theorem directLimitCoact_mk (i : ι) (x : A i) :
    directLimitCoact f g hg ⟦⟨i, x⟩⟧ =
      TensorProduct.map (DirectLimit.Module.of R ι A g i) (DirectLimit.Module.of R ι H f i)
        (coact x) :=
  (rfl)

/-- A linear map that restricts to the coaction on every stage is the coaction of the colimit. -/
theorem directLimitCoact_unique {ρ : DirectLimit A g →ₗ[R] DirectLimit A g ⊗[R] DirectLimit H f}
    (hρ : ∀ i (x : A i), ρ ⟦⟨i, x⟩⟧ =
      TensorProduct.map (DirectLimit.Module.of R ι A g i) (DirectLimit.Module.of R ι H f i)
        (coact x)) : ρ = directLimitCoact f g hg :=
  DirectLimit.Module.hom_ext fun i ↦ LinearMap.ext fun x ↦
    (hρ i x).trans (directLimitCoact_mk hg i x).symm

/-- A directed colimit of comodule algebras is a comodule algebra over the colimit of the
bialgebras. -/
@[instance_reducible]
noncomputable def directLimit : ComoduleAlgebra R (DirectLimit H f) (DirectLimit A g) where
  coact := directLimitCoact f g hg
  coassoc := by
    refine DirectLimit.Module.hom_ext fun i ↦ LinearMap.ext fun x ↦ ?_
    let a := DirectLimit.Module.of R ι A g i
    let b := DirectLimit.Module.of R ι H f i
    -- Both sides are the image of the corresponding side of the coassociativity law for `A i`.
    have hl (t : A i ⊗[R] H i) : TensorProduct.assoc R _ _ _
        ((directLimitCoact f g hg).rTensor _ (TensorProduct.map a b t)) =
          TensorProduct.map a (TensorProduct.map b b)
            (TensorProduct.assoc R _ _ _ ((coact (R := R) (C := H i)).rTensor _ t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul y z =>
        rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          DirectLimit.Module.of_apply, directLimitCoact_mk]
        induction coact (R := R) (C := H i) y using TensorProduct.inductionOn with
        | tmul u v => simp [a, b]
        | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hr (t : A i ⊗[R] H i) : (comul (R := R) (A := DirectLimit H f)).lTensor _
        (TensorProduct.map a b t) =
          TensorProduct.map a (TensorProduct.map b b)
            ((comul (R := R) (A := H i)).lTensor _ t) := by
      induction t using TensorProduct.inductionOn with
      | tmul y z => simp [a, b]
      | add y z hy hz => simp only [map_add, hy, hz]
    exact (hl (coact x)).trans ((congrArg _ (Comodule.coassoc_apply x)).trans (hr (coact x)).symm)
  lTensor_counit_comp_coact := by
    refine DirectLimit.Module.hom_ext fun i ↦ LinearMap.ext fun x ↦ ?_
    have h (t : A i ⊗[R] H i) : (counit (R := R) (A := DirectLimit H f)).lTensor _
        (TensorProduct.map (DirectLimit.Module.of R ι A g i) (DirectLimit.Module.of R ι H f i) t) =
          (DirectLimit.Module.of R ι A g i).rTensor R
            ((counit (R := R) (A := H i)).lTensor _ t) := by
      induction t using TensorProduct.inductionOn with
      | tmul y z => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    exact (h (coact x)).trans (by simp)
  coact_one := by
    have i := Classical.arbitrary ι
    rw [DirectLimit.one_def i, directLimitCoact_mk, coact_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, Algebra.TensorProduct.one_def]
    simp [DirectLimit.one_def i]
  coact_mul a b := by
    induction a, b using DirectLimit.induction₂ with | _ i x y
    have h := map_mul (Algebra.TensorProduct.map (DirectLimit.Algebra.of A g i)
      (DirectLimit.Algebra.of H f i)) (coact (R := R) (C := H i) x) (coact y)
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map] at h
    rw [DirectLimit.mul_def, directLimitCoact_mk, directLimitCoact_mk, directLimitCoact_mk,
      coact_mul]
    exact h

/-- The coaction of the comodule algebra `TauCeti.ComoduleAlgebra.directLimit` is
`TauCeti.ComoduleAlgebra.directLimitCoact`. -/
theorem directLimit_coact : (directLimit hg).toComodule.coact = directLimitCoact f g hg :=
  (rfl)

end TauCeti.ComoduleAlgebra
