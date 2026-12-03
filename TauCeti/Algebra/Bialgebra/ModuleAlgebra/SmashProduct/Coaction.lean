/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# The smash product as a comodule algebra

For a left module algebra `A` over a bialgebra `H`, the smash product `A # H` is a right
`H`-comodule algebra, with coaction `ρ(a # h) = Σ (a # h₁) ⊗ h₂`. Under the identification
`SmashProduct.linearEquivTensor` of `A # H` with `A ⊗ H`, this is the cofree coaction
`id ⊗ Δ` (`TauCeti.Comodule.cofree`): the comodule structure only sees the `H` factor, while
the algebra structure twists the product by the action. That the coaction is nevertheless
multiplicative comes from the universal property of the smash product: the pair
`a ↦ (a # 1) ⊗ 1` and `h ↦ Σ (1 # h₁) ⊗ h₂` is smash-compatible by coassociativity.

The coaction is what makes `A # H`-modules of the form `M ⊗ H` available: a module over a comodule
algebra `B` gives a `B`-module structure on `M ⊗ H` through `ρ : B → B ⊗ H`, which is how
hopfological homotopy categories of `A # H`-modules are built.

## Main declarations

* `TauCeti.LeftModuleAlgebra.SmashProduct.instComoduleAlgebra`: `A # H` is a right
  `H`-comodule algebra.
* `SmashProduct.smashCompatible_includeLeft_includeA_map_includeH_comul` and
  `SmashProduct.coactAlgHom_eq_lift`: the coaction is the algebra map induced by the pair
  `a ↦ (a # 1) ⊗ 1`, `h ↦ Σ (1 # h₁) ⊗ h₂`.
* `SmashProduct.rTensor_linearEquivTensor_coact`: under `A # H ≃ A ⊗ H` the coaction is the
  cofree coaction `id ⊗ Δ`.
* `SmashProduct.coact_pure`, `SmashProduct.coact_includeA`, `SmashProduct.coact_includeH`: the
  coaction on `a # h`, on `a # 1` and on `1 # h`.
* `SmashProduct.coinvariants_eq_range_includeA`: the coinvariants of `A # H` are exactly the
  image of `A`.
* `SmashProduct.coact_map`: the map `A # H → B # H` induced by an equivariant algebra map is
  colinear.

## References

* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), Definition 2.4.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §4.1 (smash products) and
  Chapter 7 (crossed products, of which `A # H` is the case of trivial cocycle).
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra TensorProduct

namespace TauCeti

namespace LeftModuleAlgebra

namespace SmashProduct

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] {μ : LeftModuleAlgebra R H A}

/-! ### The coaction as an algebra map -/

/-- The pair `a ↦ (a # 1) ⊗ 1`, `h ↦ Σ (1 # h₁) ⊗ h₂` of algebra maps into `(A # H) ⊗ H` is
smash-compatible, by coassociativity. The induced algebra map is the coaction of `A # H`
(`SmashProduct.coactAlgHom_eq_lift`). -/
theorem smashCompatible_includeLeft_includeA_map_includeH_comul :
    μ.SmashCompatible (Algebra.TensorProduct.includeLeft.comp (includeA (μ := μ)))
      ((Algebra.TensorProduct.map (includeH (μ := μ)) (AlgHom.id R H)).comp
        (Bialgebra.comulAlgHom R H)) := by
  refine smashCompatible_iff.mpr fun h a => ?_
  -- Both sides are images of the two bracketings of `Δ² h` under the same linear map.
  let T : H ⊗[R] (H ⊗[R] H) →ₗ[R] SmashProduct μ ⊗[R] H :=
    (LinearMap.mul' R (SmashProduct μ) ∘ₗ TensorProduct.map
      ((includeA (μ := μ)).toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ μ.action.toLinearMap)
      (includeH (μ := μ)).toLinearMap).rTensor H ∘ₗ
      (TensorProduct.assoc R H H H).symm.toLinearMap
  have hc (x : H) : comul (R := R) x = ∑ i ∈ (ℛ R x).index, (ℛ R x).left i ⊗ₜ (ℛ R x).right i :=
    (ℛ R x).eq.symm
  have := congrArg T (sum_tmul_tmul_eq (ℛ R h) (fun i => ℛ R ((ℛ R h).left i))
    (fun i => ℛ R ((ℛ R h).right i)))
  simpa [T, map_sum, hc, Finset.sum_mul, Finset.mul_sum,
    includeH_mul_includeA (ℛ R ((ℛ R h).left _)), TensorProduct.sum_tmul] using this

section Cofree

attribute [local instance] Comodule.cofree

/-- The algebra map induced by the pair `a ↦ (a # 1) ⊗ 1`, `h ↦ Σ (1 # h₁) ⊗ h₂` is the cofree
coaction `id ⊗ Δ` transported from `A ⊗ H`. -/
private theorem toLinearMap_lift_eq_transportCoact :
    (lift _ _ (smashCompatible_includeLeft_includeA_map_includeH_comul (μ := μ))).toLinearMap =
      Comodule.transportCoact (C := H) (linearEquivTensor μ).symm := by
  refine LinearMap.ext fun x => ?_
  induction x using inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | pure a h =>
    simp [← (ℛ R h).eq, map_sum, Finset.mul_sum, TensorProduct.tmul_sum,
      includeA_mul_includeH]

/-! ### The comodule algebra structure -/

/-- The smash product `A # H` is a right `H`-comodule algebra, with coaction
`a # h ↦ Σ (a # h₁) ⊗ h₂`. -/
noncomputable instance instComoduleAlgebra : ComoduleAlgebra R H (SmashProduct μ) where
  coact := (lift _ _ smashCompatible_includeLeft_includeA_map_includeH_comul).toLinearMap
  coassoc := by
    simpa only [Comodule.transport_coact, ← toLinearMap_lift_eq_transportCoact] using
      (Comodule.Transport (R := R) (C := H) (M := A ⊗[R] H) (N := SmashProduct μ)
        (linearEquivTensor μ).symm).coassoc
  lTensor_counit_comp_coact := by
    simpa only [Comodule.transport_coact, ← toLinearMap_lift_eq_transportCoact] using
      (Comodule.Transport (R := R) (C := H) (M := A ⊗[R] H) (N := SmashProduct μ)
        (linearEquivTensor μ).symm).lTensor_counit_comp_coact
  coact_one := map_one (lift _ _ smashCompatible_includeLeft_includeA_map_includeH_comul)
  coact_mul := map_mul (lift _ _ smashCompatible_includeLeft_includeA_map_includeH_comul)

end Cofree

/-- The coaction of `A # H` is the algebra map induced, through the universal property of the
smash product, by the pair `a ↦ (a # 1) ⊗ 1`, `h ↦ Σ (1 # h₁) ⊗ h₂`. -/
theorem coactAlgHom_eq_lift :
    ComoduleAlgebra.coactAlgHom R H (SmashProduct μ) =
      lift _ _ smashCompatible_includeLeft_includeA_map_includeH_comul :=
  -- The coaction field of `instComoduleAlgebra` is this map, by definition.
  AlgHom.toLinearMap_injective ((ComoduleAlgebra.toLinearMap_coactAlgHom R H _).trans (rfl))

/-! ### The coaction on generators -/

/-- The coaction `a # h ↦ Σ (a # h₁) ⊗ h₂`, in any representation of `Δ h`. -/
theorem coact_pure {h : H} {ι : Type*} (r : Repr R h ι) (a : A) :
    Comodule.coact (R := R) (C := H) (pure (μ := μ) a h) =
      ∑ i ∈ r.index, pure a (r.left i) ⊗ₜ[R] r.right i := by
  rw [← ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_eq_lift, lift_pure]
  simp [← r.eq, map_sum, Finset.mul_sum, includeA_mul_includeH]

/-- Elements `a # 1` are coinvariant. -/
@[simp]
theorem coact_includeA (a : A) :
    Comodule.coact (R := R) (C := H) (includeA (μ := μ) a) = includeA a ⊗ₜ[R] 1 := by
  rw [← ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_eq_lift, lift_includeA]
  simp

/-- The inclusion `h ↦ 1 # h` is colinear for the regular coaction of `H`. -/
@[simp]
theorem coact_includeH (h : H) :
    Comodule.coact (R := R) (C := H) (includeH (μ := μ) h) =
      (includeH (μ := μ)).toLinearMap.rTensor H (comul h) := by
  rw [← ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_eq_lift, lift_includeH, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := R) h using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Under the identification `A # H ≃ A ⊗ H`, the coaction is the cofree coaction `id ⊗ Δ`. -/
theorem rTensor_linearEquivTensor_coact (x : SmashProduct μ) :
    (linearEquivTensor μ).toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) x) =
      Comodule.cofreeCoact R H A (linearEquivTensor μ x) := by
  induction x using inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | pure a h =>
    simp [coact_pure (ℛ R h), ← (ℛ R h).eq, map_sum, TensorProduct.tmul_sum]

/-! ### Coinvariants and functoriality -/

/-- The coinvariants of `A # H` are exactly the elements `a # 1`. -/
theorem coinvariants_eq_range_includeA :
    ComoduleAlgebra.coinvariants R H (SmashProduct μ) = (includeA (μ := μ)).range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · let := Comodule.cofree R H A
    have hfix : linearEquivTensor μ x ∈ Comodule.fixedSubcomodule R H (A ⊗[R] H) := by
      rw [Comodule.mem_fixedSubcomodule, Comodule.cofree_coact, ← Comodule.cofreeCoact_def,
        ← rTensor_linearEquivTensor_coact, ComoduleAlgebra.mem_coinvariants.1 hx]
      simp
    refine (AlgHom.mem_range _).2 ⟨TensorProduct.rid R A
      ((counit (R := R) (A := H)).lTensor A (linearEquivTensor μ x)),
      (linearEquivTensor μ).injective ?_⟩
    rw [linearEquivTensor_includeA]
    exact (Comodule.mem_fixedSubcomodule_cofree_iff _).1 hfix
  · rintro _ ⟨a, rfl⟩
    exact ComoduleAlgebra.mem_coinvariants.2 (coact_includeA a)

/-- The map `A # H → B # H` induced by an equivariant algebra map `A → B` is colinear. -/
theorem coact_map {B : Type*} [Semiring B] [Algebra R B] {ν : LeftModuleAlgebra R H B}
    (f : Hom μ ν) (x : SmashProduct μ) :
    Comodule.coact (R := R) (C := H) (map f x) =
      (map f).toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) x) := by
  induction x using inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | pure a h => simp [coact_pure (ℛ R h), map_sum]

end SmashProduct

end LeftModuleAlgebra

end TauCeti
