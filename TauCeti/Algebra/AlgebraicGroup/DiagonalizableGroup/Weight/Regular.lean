/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

/-!
# Weights of the regular comodule

Let `π : C → R[X]` be a surjective coalgebra morphism. This file proves that every element of `X`
occurs as a weight of the regular comodule of `C` after corestriction along `π`. When `C` is the
coordinate ring of an affine group `G` and `π` presents a closed diagonalizable subgroup `D(X)`,
this says that every character of `D(X)` is a weight of `D(X)` on the functions on `G`.

The weight submodules of the regular comodule determine `π`, which need not be surjective, because
`π` sends a vector `c` of weight `x` to `ε(c) • x`.

## Main results

* `TauCeti.DiagonalizableGroup.weightSpace_regular_ne_bot`: every index occurs as a weight of the
  regular comodule when the coalgebra morphism to `R[X]` is surjective.
* `TauCeti.DiagonalizableGroup.eq_of_forall_weightSpace_self_eq`: a coalgebra morphism to `R[X]` is
  determined by its weight submodules in the regular comodule.
-/

public section

namespace TauCeti.DiagonalizableGroup

variable {R C X : Type*} [CommSemiring R] [Nontrivial R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C]

/-- **Every index is a weight of the regular comodule.** If the coalgebra morphism `π : C → R[X]`
is surjective, the regular comodule of `C` has a nonzero vector of weight `x` for every `x`. For a
closed diagonalizable subgroup `D(X)` of an affine group `G`, every character of `D(X)` occurs as a
weight of the functions on `G`. -/
theorem weightSpace_regular_ne_bot (π : C →ₗc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (x : X) : weightSpace C π x ≠ ⊥ := by
  let _ : Comodule R (MonoidAlgebra R X) C := Comodule.Corestrict (M := C) π
  -- `π` maps the weight space of `x` onto the weight space of `x` in the regular comodule of
  -- `R[X]`, which contains the monomial of `x`.
  have h := π.toComoduleHom.weightSpace_eq_map_of_surjective
    (fun y ↦ (hπ y).imp fun c hc ↦ (π.toComoduleHom_apply c).trans hc) x
  intro hbot
  rw [weightSpace_eq_comoduleWeightSpace] at hbot
  rw [hbot, Submodule.map_bot] at h
  have hx : MonoidAlgebra.single x (1 : R) ∈
      Comodule.weightSpace R X (MonoidAlgebra R X) x := by
    simp [Comodule.mem_weightSpace]
  rw [h, Submodule.mem_bot, MonoidAlgebra.single_eq_zero] at hx
  exact one_ne_zero hx

omit [Nontrivial R] in
/-- **A coalgebra morphism to `R[X]` is determined by the weights of the regular comodule.** For an
affine group `G`, a homomorphism `D(X) → G` is determined by its weight spaces on the functions on
`G`. -/
theorem eq_of_forall_weightSpace_self_eq {π π' : C →ₗc[R] MonoidAlgebra R X}
    (h : ∀ x, weightSpace C π x = weightSpace C π' x) : π = π' := by
  let _ := Classical.decEq X
  ext1 c
  have hc : c ∈ ⨆ x, weightSpace C π x :=
    (isInternal_weightSpace C π).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  | mem x v hv =>
    rw [map_eq_counit_smul_single_of_mem_weightSpace π hv,
      map_eq_counit_smul_single_of_mem_weightSpace π' (h x ▸ hv)]

end TauCeti.DiagonalizableGroup
