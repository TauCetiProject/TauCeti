/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.DirectLimit
import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Directed colimits of comodule algebras

Let `(Hᵢ, fᵢⱼ)` be a directed system of `R`-bialgebras, and let `(Aᵢ, gᵢⱼ)` be a directed system of
`R`-algebras. Let each `Aᵢ` be a right `Hᵢ`-comodule algebra, and let the transition maps respect
the coactions. Then the colimit `DirectLimit A g` is a right comodule algebra over the bialgebra
`DirectLimit H f` (`DirectLimit.instBialgebra`). Its coaction is the unique linear map whose
restriction to each `Aᵢ` is the coaction of `Aᵢ` followed by the maps to the colimits.

For commutative algebras this is the action of an inverse limit of affine monoid schemes `Spec Hᵢ`
(group schemes when the `Hᵢ` are Hopf algebras) on an inverse limit of affine schemes `Spec Aᵢ`,
for example on a tower of torsors.

## Main definitions

* `TauCeti.ComoduleAlgebra.directLimitCoact`: the coaction on the colimit.
* `TauCeti.ComoduleAlgebra.directLimit`: the comodule algebra structure on the colimit.

## Main results

* `TauCeti.ComoduleAlgebra.directLimitCoact_mk`: the coaction on the image of a stage.
* `TauCeti.ComoduleAlgebra.directLimitCoact_unique`: the restrictions to the stages determine the
  coaction.
* `TauCeti.ComoduleAlgebra.coact_directLimit`: the coaction of the comodule algebra structure.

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

/-- The coaction of the colimit, composed with the map from a stage. -/
private theorem directLimitCoact_comp_of (i : ι) :
    directLimitCoact f g hg ∘ₗ DirectLimit.Module.of R ι A g i =
      TensorProduct.map (DirectLimit.Module.of R ι A g i) (DirectLimit.Module.of R ι H f i) ∘ₗ
        coact (R := R) (C := H i) :=
  LinearMap.ext (directLimitCoact_mk hg i)

/-- The coaction of the colimit on the image of a stage, through the algebra morphism induced by
the maps to the colimits. -/
private theorem directLimitCoact_mk_eq_algebraMap (i : ι) (x : A i) :
    directLimitCoact f g hg ⟦⟨i, x⟩⟧ =
      Algebra.TensorProduct.map (DirectLimit.Algebra.of A g i) (DirectLimit.Algebra.of H f i)
        (coact (R := R) (C := H i) x) := by
  rw [directLimitCoact_mk, ← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    DirectLimit.Algebra.toLinearMap_of, DirectLimit.Algebra.toLinearMap_of,
    TensorProduct.AlgebraTensorModule.map_eq]

/-- A directed colimit of comodule algebras is a comodule algebra over the colimit of the
bialgebras. -/
@[instance_reducible]
noncomputable def directLimit : ComoduleAlgebra R (DirectLimit H f) (DirectLimit A g) where
  coact := directLimitCoact f g hg
  coassoc := by
    refine DirectLimit.Module.hom_ext fun i ↦ ?_
    -- On the stage `i`, replace both coactions of the colimit by the coaction of `A i`.
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc,
      directLimitCoact_comp_of, ← LinearMap.comp_assoc _ _ (LinearMap.rTensor _ _),
      LinearMap.rTensor_comp_map, directLimitCoact_comp_of]
    -- Move the associator past the maps to the colimits, and use the law for `A i`.
    rw [← LinearMap.map_comp_rTensor, LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← TensorProduct.map_map_comp_assoc_eq, LinearMap.comp_assoc, Comodule.coassoc]
    -- Move the comultiplication of `H i` past the maps to the colimits.
    rw [← LinearMap.comp_assoc, LinearMap.map_comp_lTensor, ← DirectLimit.comul_comp_of,
      ← LinearMap.lTensor_comp_map, LinearMap.comp_assoc]
  lTensor_counit_comp_coact := by
    refine DirectLimit.Module.hom_ext fun i ↦ ?_
    rw [LinearMap.comp_assoc, directLimitCoact_comp_of, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp_map, DirectLimit.counit_comp_of, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_assoc, Comodule.lTensor_counit_comp_coact]
    ext
    simp
  coact_one := by
    rw [DirectLimit.one_def (Classical.arbitrary ι), directLimitCoact_mk_eq_algebraMap, coact_one,
      map_one]
  coact_mul a b := by
    induction a, b using DirectLimit.induction₂ with | _ i x y
    simp_rw [DirectLimit.mul_def, directLimitCoact_mk_eq_algebraMap, coact_mul, map_mul]

/-- The coaction of the comodule algebra `TauCeti.ComoduleAlgebra.directLimit` is
`TauCeti.ComoduleAlgebra.directLimitCoact`. -/
@[simp]
theorem coact_directLimit (x : DirectLimit A g) :
    letI := directLimit hg
    coact (R := R) (C := DirectLimit H f) x = directLimitCoact f g hg x :=
  (rfl)

end TauCeti.ComoduleAlgebra
