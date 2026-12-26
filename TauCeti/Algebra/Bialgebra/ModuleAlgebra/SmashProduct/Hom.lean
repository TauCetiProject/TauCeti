/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct.Module
public import TauCeti.Algebra.HopfAlgebra.Integral.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.Hom

/-!
# Qi's Hom action on `A`-linear maps

Let `H` be a Hopf algebra over a commutative semiring `R` with bijective antipode `S`, and `A` a
left `H`-module algebra. For two `R`-modules `M` and `N` carrying compatible `A`- and
`H`-actions, that is, two modules over the smash product `A # H`, the `R`-linear maps `M → N`
carry Qi's action `(h • g)(m) = ∑ h₂ • g(S⁻¹(h₁) • m)` (`TauCeti.BialgebraModule.LinHom`). The
`A`-linear maps form an `H`-submodule `TauCeti.LeftModuleAlgebra.relLinHom` of this module: this is
Qi's `H`-module `Hom_A(M, N)`. Its `H`-invariant elements, the `g` with `h • g = ε(h) g`, are
exactly the `A # H`-linear maps (Qi, Lemma 5.2).

For a left integral `Λ` of `H`, every `Λ • g` is invariant, so `g ↦ Λ • g` sends `A`-linear maps
to `A # H`-linear maps (`TauCeti.LeftModuleAlgebra.SmashProduct.integralSmul`), compatibly with
pre- and postcomposition by `A # H`-linear maps, so the maps `Λ • g` form a two-sided ideal. For
a finite-dimensional Hopf algebra over a field and a nonzero left integral, Qi (Lemma 5.4)
identifies them with the hopfologically null-homotopic maps, those factoring through a module
`X ⊗ H`, whose quotient gives the morphisms of the relative stable category `C(A, H)`; for the
trivial module algebra `A = R` this is the description of the stable module category behind
`TauCeti.HopfModuleCat.integralSmul`.

The submodule property rests on the inverse antipode reversing the coproduct,
`Δ(S⁻¹(h)) = ∑ S⁻¹(h₂) ⊗ S⁻¹(h₁)` (`TauCeti.HopfAlgebra.comul_inverseAntipode`): for `A`-linear `g`,
both `(h • g)(a • m)` and `a • (h • g)(m)` expand to `∑ h₃ • ((S⁻¹(h₂) · a) • g(S⁻¹(h₁) • m))`.

## Main declarations

* `TauCeti.LeftModuleAlgebra.relLinHom`: the `H`-submodule `Hom_A(M, N)` of `Hom_R(M, N)`.
* `TauCeti.LeftModuleAlgebra.relLinHomEquiv`: its identification with `M →ₗ[A] N`.
* `TauCeti.LeftModuleAlgebra.relLinHomEquiv_smul_apply_eq_sum`: Qi's action on `A`-linear maps.
* `TauCeti.LeftModuleAlgebra.relLinHom_forall_smul_eq_counit_smul_iff`: the invariant `A`-linear
  maps are the `H`-equivariant ones.
* `TauCeti.LeftModuleAlgebra.SmashProduct.relLinHom_forall_smul_eq_counit_smul_iff`: the
  invariant `A`-linear maps are the `A # H`-linear maps (Qi, Lemma 5.2).
* `TauCeti.LeftModuleAlgebra.SmashProduct.integralSmul`: the `A # H`-linear map `Λ • g`.

## References

* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), Definition 5.1, Lemma 5.2 and
  Lemma 5.4.
-/

public noncomputable section

open scoped TensorProduct
open Coalgebra TauCeti.HopfAlgebra TauCeti.BialgebraModule

namespace TauCeti.LeftModuleAlgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring A] [Algebra R A] (μ : LeftModuleAlgebra R H A) {M N : Type*}
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))

/-! ### Qi's action on `A`-linear maps -/

section Compatible

variable [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module H M] [IsScalarTower R H M] [μ.IsCompatibleAction M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [Module H N] [IsScalarTower R H N] [μ.IsCompatibleAction N]

variable {μ} in
/-- Moving `a` past `h` in a module with compatible actions: `a • (h • n)` is
`∑ h₂ • ((S⁻¹(h₁) · a) • n)`, in any finite representation `∑ᵢ h₁ᵢ ⊗ h₂ᵢ` of the coproduct of
`h`. -/
theorem IsCompatibleAction.smul_smul_eq_sum_inverseAntipode {h : H} {ι : Type*} (𝓡 : Repr R h ι)
    (a : A) (n : N) :
    a • h • n = ∑ i ∈ 𝓡.index, 𝓡.right i • (μ.action (inverseAntipode hS (𝓡.left i)) a • n) := by
  let 𝓡₂ := fun i => Repr.arbitrary R (𝓡.right i)
  -- The right side is `∑ (h₂₁ S⁻¹(h₁) · a) • h₂₂ • n`, the image of
  -- `∑ h₂₁ S⁻¹(h₁) ⊗ h₂₂ = 1 ⊗ h` under `x ⊗ y ↦ (x · a) • y • n`.
  let Φ : H ⊗[R] H →ₗ[R] N := TensorProduct.lift <| LinearMap.flip LinearMap.applyₗ |>.compl₁₂
    ((Algebra.lsmul R R N).toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ μ.action.toLinearMap)
    ((LinearMap.toSpanSingleton H N n).restrictScalars R)
  have key := congrArg Φ (sum_mul_inverseAntipode_tmul_eq hS 𝓡 𝓡₂)
  simp only [Φ, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    AlgHom.coe_toLinearMap, Function.comp_apply, map_mul, LinearMap.applyₗ_apply_apply,
    mul_apply_eq_comp, LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply,
    LinearMap.flip_apply, Algebra.lsmul_coe, map_one, one_apply_eq_self] at key
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsCompatibleAction.smul_smul_eq_sum (μ := μ) (𝓡₂ i)]

include μ in
variable (M N) in
/-- Qi's `H`-module `Hom_A(M, N)`: the `A`-linear maps, as an `H`-submodule of the `R`-linear maps
`Hom_R(M, N)` under Qi's action `(h • g)(m) = ∑ h₂ • g(S⁻¹(h₁) • m)`. -/
def relLinHom : Submodule H (LinHom R H M N hS) where
  carrier := {g | ∀ (a : A) (m : M),
    linHomEquiv R H M N hS g (a • m) = a • linHomEquiv R H M N hS g m}
  zero_mem' := by simp
  add_mem' hf hg a m := by simp [hf a m, hg a m]
  smul_mem' h g hg a m := by
    let 𝓡 := Repr.arbitrary R h
    let 𝓡₁ := fun i => Repr.arbitrary R (𝓡.left i)
    let 𝓡₂ := fun i => Repr.arbitrary R (𝓡.right i)
    set G := linHomEquiv R H M N hS g
    -- Both sides are `∑ h₃ • ((S⁻¹(h₂) · a) • g(S⁻¹(h₁) • m))`, the image of the two sides of
    -- coassociativity under `x ⊗ (y ⊗ z) ↦ z • ((S⁻¹(y) · a) • g(S⁻¹(x) • m))`.
    let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] N := TensorProduct.lift <| LinearMap.applyₗ.compl₁₂
      (G ∘ₗ (LinearMap.toSpanSingleton H M m).restrictScalars R ∘ₗ inverseAntipode hS)
      (TensorProduct.lift <| (LinearMap.mul R (Module.End R N)).flip.compl₁₂
        ((Algebra.lsmul R R N).toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ μ.action.toLinearMap ∘ₗ
          inverseAntipode hS)
        (Algebra.lsmul R R N).toLinearMap)
    have key := congrArg Φ (sum_tmul_tmul_eq 𝓡 𝓡₁ 𝓡₂)
    simp only [Φ, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      AlgHom.coe_toLinearMap, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
      LinearMap.flip_apply, LinearMap.mul_apply_apply, mul_apply_eq_comp, Algebra.lsmul_coe] at key
    rw [linHomEquiv_smul_apply_eq_sum 𝓡, linHomEquiv_smul_apply_eq_sum 𝓡, Finset.smul_sum]
    calc ∑ i ∈ 𝓡.index, 𝓡.right i • G (inverseAntipode hS (𝓡.left i) • a • m)
        = ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index, 𝓡.right i •
            (μ.action (inverseAntipode hS ((𝓡₁ i).right j)) a •
              G (inverseAntipode hS ((𝓡₁ i).left j) • m)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [IsCompatibleAction.smul_smul_eq_sum (μ := μ) ((𝓡₁ i).inverseAntipode hS), map_sum,
            Finset.smul_sum]
          simp [show ∀ (b : A) (x : M), G (b • x) = b • G x from hg]
      _ = ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index, (𝓡₂ i).right j •
            (μ.action (inverseAntipode hS ((𝓡₂ i).left j)) a •
              G (inverseAntipode hS (𝓡.left i) • m)) := key
      _ = ∑ i ∈ 𝓡.index, a • 𝓡.right i • G (inverseAntipode hS (𝓡.left i) • m) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [IsCompatibleAction.smul_smul_eq_sum_inverseAntipode (μ := μ) hS (𝓡₂ i)]

/-- Membership in `Hom_A(M, N)` is `A`-linearity of the underlying map. -/
@[simp]
theorem mem_relLinHom_iff (g : LinHom R H M N hS) :
    g ∈ μ.relLinHom M N hS ↔
      ∀ (a : A) (m : M), linHomEquiv R H M N hS g (a • m) = a • linHomEquiv R H M N hS g m :=
  Iff.rfl

/-- The `A`-linear map underlying an element of `Hom_A(M, N)`. -/
private def relLinHomToLinearMap (g : μ.relLinHom M N hS) : M →ₗ[A] N where
  toFun := linHomEquiv R H M N hS g
  map_add' := map_add _
  map_smul' := g.property

private theorem relLinHomToLinearMap_apply (g : μ.relLinHom M N hS) (m : M) :
    relLinHomToLinearMap μ hS g m = linHomEquiv R H M N hS g m :=
  rfl

variable (M N) in
/-- The identification of Qi's `Hom_A(M, N)` with the `A`-linear maps `M →ₗ[A] N`, as an
`R`-linear equivalence. -/
def relLinHomEquiv : μ.relLinHom M N hS ≃ₗ[R] (M →ₗ[A] N) where
  toFun := relLinHomToLinearMap μ hS
  invFun g := ⟨(linHomEquiv R H M N hS).symm (g.restrictScalars R), fun a m => by simp⟩
  map_add' g g' := LinearMap.ext fun m => by simp [relLinHomToLinearMap_apply]
  map_smul' r g := LinearMap.ext fun m => by
    simp [relLinHomToLinearMap_apply]
  left_inv g := Subtype.ext <| LinHom.ext fun m => by simp [relLinHomToLinearMap_apply]
  right_inv g := LinearMap.ext fun m => by simp [relLinHomToLinearMap_apply]

/-- The `A`-linear map attached to an element of `Hom_A(M, N)` is its underlying map. -/
@[simp]
theorem relLinHomEquiv_apply (g : μ.relLinHom M N hS) (m : M) :
    μ.relLinHomEquiv M N hS g m = linHomEquiv R H M N hS g m :=
  relLinHomToLinearMap_apply μ hS g m

/-- The element of `Hom_A(M, N)` attached to an `A`-linear map has that map as underlying map. -/
@[simp]
theorem linHomEquiv_relLinHomEquiv_symm_apply (g : M →ₗ[A] N) (m : M) :
    linHomEquiv R H M N hS ((μ.relLinHomEquiv M N hS).symm g : LinHom R H M N hS) m = g m := by
  simp [relLinHomEquiv]

/-- Qi's action on `A`-linear maps, in any finite representation `∑ᵢ h₁ᵢ ⊗ h₂ᵢ` of the coproduct
of `h`: `(h • g)(m) = ∑ᵢ h₂ᵢ • g(S⁻¹(h₁ᵢ) • m)`. -/
theorem relLinHomEquiv_smul_apply_eq_sum {h : H} {ι : Type*} (𝓡 : Repr R h ι)
    (g : μ.relLinHom M N hS) (m : M) :
    μ.relLinHomEquiv M N hS (h • g) m =
      ∑ i ∈ 𝓡.index, 𝓡.right i • μ.relLinHomEquiv M N hS g (inverseAntipode hS (𝓡.left i) • m) :=
  linHomEquiv_smul_apply_eq_sum 𝓡 (g : LinHom R H M N hS) m

/-- The fixed points of Qi's action on `Hom_A(M, N)` are the `H`-equivariant `A`-linear maps. -/
theorem relLinHom_forall_smul_eq_counit_smul_iff (g : μ.relLinHom M N hS) :
    (∀ h : H, h • g = counit (R := R) h • g) ↔
      μ.relLinHomEquiv M N hS g ∈ equivariantLinearMaps R H A M N := by
  simp only [mem_equivariantLinearMaps, relLinHomEquiv_apply,
    ← LinHom.forall_smul_eq_counit_smul_iff, ← Subtype.coe_inj, Submodule.coe_smul,
    Submodule.coe_smul_of_tower]

end Compatible

/-! ### Smash-product modules -/

namespace SmashProduct

variable {μ} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module H M] [IsScalarTower R H M] [Module (SmashProduct μ) M] [μ.IsSmashModule M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [Module H N] [IsScalarTower R H N] [Module (SmashProduct μ) N] [μ.IsSmashModule N]

/-- Qi, Lemma 5.2: an `A`-linear map is fixed by Qi's action exactly when it is
`A # H`-linear. -/
theorem relLinHom_forall_smul_eq_counit_smul_iff (g : μ.relLinHom M N hS) :
    (∀ h : H, h • g = counit (R := R) h • g) ↔
      ∀ (z : SmashProduct μ) (m : M),
        μ.relLinHomEquiv M N hS g (z • m) = z • μ.relLinHomEquiv M N hS g m := by
  rw [LeftModuleAlgebra.relLinHom_forall_smul_eq_counit_smul_iff, mem_equivariantLinearMaps]
  refine ⟨fun hg z m => by
    simpa only [mkLinearMap_apply] using (mkLinearMap (μ := μ) _ hg).map_smul z m,
    fun hg h m => ?_⟩
  simpa using hg (includeH h) m

variable {Λ : H}

/-- Under Qi's action, a left integral multiple `Λ • g` of an `A`-linear map is fixed. -/
private theorem integral_smul_relLinHom_mem (hΛ : Λ ∈ leftIntegral R H)
    (g : μ.relLinHom M N hS) :
    μ.relLinHomEquiv M N hS (Λ • g) ∈ equivariantLinearMaps R H A M N :=
  (LeftModuleAlgebra.relLinHom_forall_smul_eq_counit_smul_iff μ hS (Λ • g)).1 fun h => by
    rw [smul_smul, mem_leftIntegral_iff.mp hΛ h, smul_assoc]

variable (μ M N) in
/-- For a left integral `Λ`, the `A # H`-linear map `Λ • g : M → N` attached to an `A`-linear map
`g`, where `Λ` acts by Qi's action `(h • g)(m) = ∑ h₂ • g(S⁻¹(h₁) • m)`. It is `A # H`-linear
because `h * Λ = ε(h) Λ`. Its image is a two-sided ideal (`integralSmul_comp`,
`comp_integralSmul`), which, for a finite-dimensional Hopf algebra over a field and nonzero `Λ`,
Qi (Lemma 5.4) identifies with the hopfologically null-homotopic maps. -/
def integralSmul (hΛ : Λ ∈ leftIntegral R H) :
    (M →ₗ[A] N) →ₗ[R] (M →ₗ[SmashProduct μ] N) where
  toFun g := mkLinearMap (μ.relLinHomEquiv M N hS (Λ • (μ.relLinHomEquiv M N hS).symm g))
    ((mem_equivariantLinearMaps _).1 (integral_smul_relLinHom_mem hS hΛ _))
  map_add' g g' := LinearMap.ext fun m => by simp
  map_smul' r g := LinearMap.ext fun m => by
    simp only [map_smul, mkLinearMap_apply, RingHom.id_apply, LinearMap.smul_apply]
    rw [smul_comm Λ r, map_smul, LinearMap.smul_apply]

/-- `integralSmul` is Qi's action of `Λ` on the `A`-linear map. -/
@[simp]
theorem integralSmul_apply (hΛ : Λ ∈ leftIntegral R H) (g : M →ₗ[A] N) (m : M) :
    integralSmul μ M N hS hΛ g m =
      μ.relLinHomEquiv M N hS (Λ • (μ.relLinHomEquiv M N hS).symm g) m :=
  mkLinearMap_apply _ _ m

/-- `integralSmul` in any finite representation `∑ᵢ Λ₁ᵢ ⊗ Λ₂ᵢ` of the coproduct of `Λ`:
`(Λ • g)(m) = ∑ᵢ Λ₂ᵢ • g(S⁻¹(Λ₁ᵢ) • m)`. -/
theorem integralSmul_apply_eq_sum (hΛ : Λ ∈ leftIntegral R H) {ι : Type*}
    (𝓡 : Repr R Λ ι) (g : M →ₗ[A] N) (m : M) :
    integralSmul μ M N hS hΛ g m =
      ∑ i ∈ 𝓡.index, 𝓡.right i • g (inverseAntipode hS (𝓡.left i) • m) := by
  simp [relLinHomEquiv_smul_apply_eq_sum μ hS 𝓡]

section Comp

variable {M' N' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [Module H M'] [IsScalarTower R H M'] [Module (SmashProduct μ) M'] [μ.IsSmashModule M']
  [AddCommMonoid N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
  [Module H N'] [IsScalarTower R H N'] [Module (SmashProduct μ) N'] [μ.IsSmashModule N']

/-- Integral multiples are stable under precomposition with `A # H`-linear maps:
`(Λ • g) ∘ f = Λ • (g ∘ f)`. -/
theorem integralSmul_comp (hΛ : Λ ∈ leftIntegral R H) (g : M →ₗ[A] N)
    (f : M' →ₗ[SmashProduct μ] M) :
    integralSmul μ M N hS hΛ g ∘ₗ f =
      integralSmul μ M' N hS hΛ (g ∘ₗ (linearMapEquiv R μ M' M f : M' →ₗ[A] M)) := by
  have hf := (mem_equivariantLinearMaps _).1 (linearMapEquiv R μ M' M f).property
  simp only [linearMapEquiv_apply_coe] at hf
  ext m
  simp [integralSmul_apply_eq_sum hS hΛ (Repr.arbitrary R Λ), hf]

/-- Integral multiples are stable under postcomposition with `A # H`-linear maps:
`f ∘ (Λ • g) = Λ • (f ∘ g)`. -/
theorem comp_integralSmul (hΛ : Λ ∈ leftIntegral R H) (g : M →ₗ[A] N)
    (f : N →ₗ[SmashProduct μ] N') :
    f ∘ₗ integralSmul μ M N hS hΛ g =
      integralSmul μ M N' hS hΛ ((linearMapEquiv R μ N N' f : N →ₗ[A] N') ∘ₗ g) := by
  have hf := (mem_equivariantLinearMaps _).1 (linearMapEquiv R μ N N' f).property
  simp only [linearMapEquiv_apply_coe] at hf
  ext m
  simp [integralSmul_apply_eq_sum hS hΛ (Repr.arbitrary R Λ), hf]

end Comp

end SmashProduct

end TauCeti.LeftModuleAlgebra
