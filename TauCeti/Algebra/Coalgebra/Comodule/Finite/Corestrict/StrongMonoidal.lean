/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Corestriction along a bialgebra map is monoidal

For finitely generated right comodules over bialgebras over a commutative base semiring,
corestriction applies the bialgebra map to the coefficients of the coaction. The unit
and tensor comparisons act as identities on the underlying modules. These comparisons
supply the monoidal structure for the restriction functors used in categorical Hecke data.

## Main results

* `TauCeti.FGComoduleCat.instMonoidalCorestrict`: the monoidal structure on corestriction.
* `TauCeti.FGComoduleCat.corestrict_ε_toLinearMap`, `corestrict_η_toLinearMap`,
  `corestrict_μ_toLinearMap`, `corestrict_δ_toLinearMap`: the structure maps are identities on
  the underlying modules. `corestrict_ε_apply`, `corestrict_η_apply`, `corestrict_μ_apply` and
  `corestrict_δ_apply` state the same on elements, for use with `rw`. Use
  `Functor.Monoidal.εIso` and `Functor.Monoidal.μIso` for the comparison isomorphisms.

## References

* `TauCeti.FGComoduleCat.isoOfLinearEquiv` supplies both directions of each comparison.
* `CategoryTheory.Functor.CoreMonoidal.toMonoidal` supplies the monoidal structure.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

-- The bundled tensor product `tensor` unfolds to `M ⊗[R] N` with this coaction.
attribute [local instance] Comodule.tensor

/-- Corestriction along a bialgebra map is monoidal with identity comparisons on carriers. -/
noncomputable instance instMonoidalCorestrict :
    (corestrict.{u, v, w, u} (R := R) f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfLinearEquiv (LinearEquiv.refl R R) <| by
        -- Unbundled restatement, as in `tensorLeftUnitor`: both units are `R` with the trivial
        -- coaction.
        let : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
        let : Comodule R D R := Comodule.trivial (R := R) (C := D) (M := R)
        have h : Comodule.coact (R := R) (C := D) (M := R) =
            Comodule.corestrictCoact (R := R) (C := C) (D := D) (M := R) f.toCoalgHom :=
          Eq.symm (Comodule.corestrictCoact_trivial (R := R) (M := R) f)
        simp only [LinearEquiv.refl_toLinearMap]
        -- Both sides are the same coaction on the common carrier, up to unfolding `corestrict`.
        exact h
      μIso M N := isoOfLinearEquiv (LinearEquiv.refl R (M ⊗[R] N)) <| by
        -- The tensor notation hides the named objects required by tensor_coact.
        have h : Comodule.coact (R := R) (C := D)
              (M := tensor R D ((corestrict f.toCoalgHom).obj M)
                ((corestrict f.toCoalgHom).obj N)) =
            Comodule.coact (R := R) (C := D)
              (M := (corestrict f.toCoalgHom).obj (tensor R C M N)) := by
          rw [tensor_coact, corestrict_obj_coact, Comodule.corestrictCoact_eq_lTensor,
            tensor_coact]
          -- Bundling a corestriction preserves its module and chosen coaction.
          exact Comodule.tensorCoact_corestrict (R := R) (M := M) (N := N) f
        -- `simp` cannot rewrite `TensorProduct.map_id` here: the two sides live on the carriers
        -- of different bundled objects. The statement for coactions on `M ⊗[R] N` closes it.
        exact (fun _ _ hρσ ↦ by subst hρσ; simp :
          ∀ ρ σ : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] D, ρ = σ →
            TensorProduct.map (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap LinearMap.id ∘ₗ ρ =
              σ ∘ₗ (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap) _ _ h
      -- Both comparisons are identities. After `toLinearMap_comp` and the `toLinearMap` lemmas
      -- for the associator and the unitors, each law holds by definition on pure tensors.
      μIso_hom_natural_left _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp]
        rfl
      μIso_hom_natural_right _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp]
        rfl
      associativity _ _ _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, associator_hom_toLinearMap]
        exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      left_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, leftUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality _ := hom_ext_toLinearMap <| by
        simp only [toLinearMap_comp, corestrict_map_toLinearMap, rightUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl }

/-- The unit map of corestriction is the identity on the underlying module `R`. -/
@[simp]
theorem corestrict_ε_toLinearMap :
    (Functor.LaxMonoidal.ε (corestrict.{u, v, w, u} f.toCoalgHom)).hom.toLinearMap =
      LinearMap.id :=
  (rfl)

/-- The inverse unit map of corestriction is the identity on the underlying module `R`. -/
@[simp]
theorem corestrict_η_toLinearMap :
    (Functor.OplaxMonoidal.η (corestrict.{u, v, w, u} f.toCoalgHom)).hom.toLinearMap =
      LinearMap.id :=
  (rfl)

/-- The tensor map of corestriction is the identity on the underlying tensor product. -/
@[simp]
theorem corestrict_μ_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (Functor.LaxMonoidal.μ (corestrict f.toCoalgHom) M N).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse tensor map of corestriction is the identity on the underlying tensor product. -/
@[simp]
theorem corestrict_δ_toLinearMap (M N : FGComoduleCat.{u, v, u} R C) :
    (Functor.OplaxMonoidal.δ (corestrict f.toCoalgHom) M N).hom.toLinearMap = LinearMap.id :=
  (rfl)

-- The element lemmas below are not `@[simp]`. The `@[simp]` lemmas `corestrict_obj_coe` and
-- `corestrict_obj_obj` rewrite the carrier types in their left-hand sides, so `simp` cannot use
-- them. Use them with `rw`.

/-- The unit map of corestriction sends `r` to `r`. -/
theorem corestrict_ε_apply (r : R) :
    Functor.LaxMonoidal.ε (corestrict.{u, v, w, u} f.toCoalgHom) r = r :=
  (rfl)

/-- The inverse unit map of corestriction sends `r` to `r`. -/
theorem corestrict_η_apply (r : R) :
    Functor.OplaxMonoidal.η (corestrict.{u, v, w, u} f.toCoalgHom) r = r :=
  (rfl)

/-- The tensor map of corestriction sends `m ⊗ₜ n` to `m ⊗ₜ n`. -/
theorem corestrict_μ_apply (M N : FGComoduleCat.{u, v, u} R C) (m : M) (n : N) :
    Functor.LaxMonoidal.μ (corestrict f.toCoalgHom) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n :=
  (rfl)

/-- The inverse tensor map of corestriction sends `m ⊗ₜ n` to `m ⊗ₜ n`. -/
theorem corestrict_δ_apply (M N : FGComoduleCat.{u, v, u} R C) (m : M) (n : N) :
    Functor.OplaxMonoidal.δ (corestrict f.toCoalgHom) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n :=
  (rfl)

end TauCeti.FGComoduleCat
