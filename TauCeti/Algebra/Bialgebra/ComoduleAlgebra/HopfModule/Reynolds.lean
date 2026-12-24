/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Splitting

/-!
# Coinvariants of relative Hopf modules over a linearly reductive bialgebra

Let `H` be a linearly reductive bialgebra over a field `k`, let `A` be an `H`-comodule algebra and
let `B` be a commutative algebra acting on `A` by coinvariants. For commutative `H` and `A` this
describes a linearly reductive group acting on an affine scheme `Spec A` over `Spec B`. This file
shows that taking the coinvariants of a relative Hopf module commutes with every base change over
`B`, without any flatness hypothesis.

## Main declarations

* `TauCeti.Coalgebra.IsLinearlyReductive.reynoldsHopfModule`: the Reynolds operator of a
  relative Hopf module, as a `B`-linear map onto the coinvariants.
* `TauCeti.Coalgebra.IsLinearlyReductive.range_lTensor_coinvariants_subtype` and
  `TauCeti.Coalgebra.IsLinearlyReductive.lTensor_coinvariants_subtype_injective`: for a `B`-module
  `M`, the natural map `M ⊗[B] N^{co H} → M ⊗[B] N` is injective, and its image consists of the
  coinvariants of `M ⊗[B] N`.
* `TauCeti.Coalgebra.IsLinearlyReductive.smul_top_inf_coinvariants`: `J N ∩ N^{co H} = J N^{co H}`
  for an ideal `J` of `B`.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_isHopfModuleHom_comp_eq`: equivariant maps out of
  `A ⊗[k] V` lift along equivariant surjections.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* S. Mukai, *An Introduction to Invariants and Moduli*, Cambridge University Press (2003), §4.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Coalgebra.IsLinearlyReductive

open Comodule IsRelativeHopfModule

universe u v w

section Coinvariants

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : IsLinearlyReductive.{u, v, u} k H)
  {A B N : Type*} [Semiring A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N] [CommSemiring B] [Algebra k B] [Algebra B A]
  [Module B N] [IsScalarTower B A N] [IsScalarTower k B N]
  (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants k H A)

/-- Contracting the coaction of a relative Hopf module against Sweedler's invariant integral,
as a `B`-linear map, is the Reynolds operator. -/
private theorem rid_lTensor_coactLinearMap (n : N) :
    TensorProduct.AlgebraTensorModule.rid k B N
        (TensorProduct.AlgebraTensorModule.lTensor B N
          (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
          (coactLinearMap B N hB n)) =
      hH.reynolds N n := by
  have h : ∀ y : N ⊗[k] H,
      TensorProduct.AlgebraTensorModule.rid k B N
          (TensorProduct.AlgebraTensorModule.lTensor B N
            (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) y) =
        TensorProduct.rid k N
          ((sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top).lTensor N y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul m h => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, coactLinearMap_apply, reynolds_apply, coactComponent_apply,
    LinearMap.tensorComponent_def]
  rfl

variable (B N) in
/-- The **Reynolds operator** of a relative Hopf module `N`, as a `B`-linear map onto the
coinvariants, for an algebra `B` acting on `A` by coinvariants. -/
noncomputable def reynoldsHopfModule : N →ₗ[B] coinvariants B N hB :=
  LinearMap.codRestrict (coinvariants B N hB)
    ((TensorProduct.AlgebraTensorModule.rid k B N).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.lTensor B N
        (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top) ∘ₗ
      coactLinearMap B N hB)
    fun n ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        rid_lTensor_coactLinearMap hH hB, mem_coinvariants]
      exact hH.coact_reynolds n

/-- The underlying element of `reynoldsHopfModule` is given by the Reynolds operator. -/
@[simp]
theorem coe_reynoldsHopfModule_apply (n : N) :
    (hH.reynoldsHopfModule B N hB n : N) = hH.reynolds N n :=
  rid_lTensor_coactLinearMap hH hB n

/-- The Reynolds operator of a relative Hopf module fixes the coinvariants. -/
@[simp]
theorem reynoldsHopfModule_apply_coe (n : coinvariants B N hB) :
    hH.reynoldsHopfModule B N hB n = n :=
  Subtype.ext <| (hH.coe_reynoldsHopfModule_apply hB (n : N)).trans <|
    hH.reynolds_apply_of_mem_fixedSubcomodule <| mem_fixedSubcomodule.mpr <|
      (mem_coinvariants hB).mp n.property

variable (M : Type*) [AddCommMonoid M] [Module B M]

include hH in
/-- For a `B`-module `M`, the natural map `M ⊗[B] N^{co H} → M ⊗[B] N` is injective. -/
theorem lTensor_coinvariants_subtype_injective :
    Function.Injective ((coinvariants B N hB).subtype.lTensor M) := by
  have h : hH.reynoldsHopfModule B N hB ∘ₗ (coinvariants B N hB).subtype = LinearMap.id :=
    LinearMap.ext fun n ↦ hH.reynoldsHopfModule_apply_coe hB n
  refine Function.LeftInverse.injective (g := (hH.reynoldsHopfModule B N hB).lTensor M)
    fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
    LinearMap.id_apply]

include hH in
/-- **Coinvariants commute with base change.** For a `B`-module `M`, the image of
`M ⊗[B] N^{co H} → M ⊗[B] N` consists of the elements on which the coaction of `N` is trivial. -/
theorem range_lTensor_coinvariants_subtype :
    LinearMap.range ((coinvariants B N hB).subtype.lTensor M) =
      LinearMap.eqLocus ((coactLinearMap B N hB).lTensor M)
        (((TensorProduct.AlgebraTensorModule.mk k B N H).flip 1).lTensor M) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have h : coactLinearMap B N hB ∘ₗ (coinvariants B N hB).subtype =
        (TensorProduct.AlgebraTensorModule.mk k B N H).flip 1 ∘ₗ
          (coinvariants B N hB).subtype :=
      LinearMap.ext fun n ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, coactLinearMap_apply]
        exact (mem_coinvariants hB).mp n.property
    rw [LinearMap.mem_eqLocus, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h]
  · intro x hx
    let c : N ⊗[k] H →ₗ[B] N :=
      (TensorProduct.AlgebraTensorModule.rid k B N).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor B N
          (sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    have hδ : (coinvariants B N hB).subtype ∘ₗ hH.reynoldsHopfModule B N hB =
        c ∘ₗ coactLinearMap B N hB :=
      LinearMap.ext fun _ ↦ rfl
    have hι : c ∘ₗ (TensorProduct.AlgebraTensorModule.mk k B N H).flip 1 = LinearMap.id :=
      LinearMap.ext fun n ↦ by simp [c, sweedlerIntegral_one]
    refine ⟨(hH.reynoldsHopfModule B N hB).lTensor M x, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hδ, LinearMap.lTensor_comp,
      LinearMap.comp_apply, LinearMap.mem_eqLocus.mp hx, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hι, LinearMap.lTensor_id, LinearMap.id_apply]

include hH in
/-- For an ideal `J` of `B`, the coinvariants in `J N` are `J N^{co H}`. -/
theorem smul_top_inf_coinvariants (J : Ideal B) :
    J • (⊤ : Submodule B N) ⊓ coinvariants B N hB = J • coinvariants B N hB := by
  refine le_antisymm (fun n hn ↦ ?_)
    (le_inf (Submodule.smul_mono le_rfl le_top) Submodule.smul_le_right)
  have hr : LinearMap.range (hH.reynoldsHopfModule B N hB) = ⊤ :=
    LinearMap.range_eq_top.mpr fun m ↦ ⟨m, hH.reynoldsHopfModule_apply_coe hB m⟩
  have h : (J • (⊤ : Submodule B N)).map
      ((coinvariants B N hB).subtype ∘ₗ hH.reynoldsHopfModule B N hB) =
        J • coinvariants B N hB := by
    rw [Submodule.map_comp, Submodule.map_smul'', Submodule.map_top, hr, Submodule.map_smul'',
      Submodule.map_top, Submodule.range_subtype]
  rw [← h]
  exact ⟨n, hn.left, congrArg Subtype.val (hH.reynoldsHopfModule_apply_coe hB ⟨n, hn.right⟩)⟩

end Coinvariants

section Lift

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : IsLinearlyReductive.{u, v, u} k H)
  {A V : Type*} [CommSemiring A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommMonoid V] [Module k V] [Comodule k H V]
  {N P : Type w} [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Comodule k H N] [IsRelativeHopfModule k H A N]
  [AddCommMonoid P] [Module k P] [Module A P] [IsScalarTower k A P] [Comodule k H P]

include hH in
/-- **Equivariant maps lift along equivariant surjections.** Let `p : N → P` be a surjective
`A`-linear map that is also a morphism of comodules `q`, where `N` is a relative Hopf module. Then
each equivariant `A`-linear map `A ⊗[k] V → P` is the composite of `p` with an equivariant
`A`-linear map `A ⊗[k] V → N`. -/
theorem exists_isHopfModuleHom_comp_eq {p : N →ₗ[A] P} (q : Comodule.Hom k H N P)
    (hqp : ∀ n, q n = p n) (hp : Function.Surjective p) {f : A ⊗[k] V →ₗ[A] P}
    (hf : IsHopfModuleHom k H f) :
    ∃ g : A ⊗[k] V →ₗ[A] N, IsHopfModuleHom k H g ∧ p ∘ₗ g = f := by
  have : Epi (ComoduleCat.ofHom (f := q)) :=
    ConcreteCategory.epi_of_surjective _ fun x ↦ (hp x).imp fun n hn ↦ (hqp n).trans hn
  have := ComoduleCat.isSplitEpi_of_isLinearlyReductive hH (ComoduleCat.ofHom (f := q))
  let s : Comodule.Hom k H P N := section_ (ComoduleCat.ofHom (f := q))
  have hs (x : P) : q (s x) = x :=
    ConcreteCategory.congr_hom (IsSplitEpi.id (ComoduleCat.ofHom (f := q))) x
  refine ⟨(s.comp hf.restrict).toLinearMap.liftBaseChange A,
    isHopfModuleHom_liftBaseChange _, ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul, Comodule.Hom.coe_toLinearMap,
    Comodule.Hom.comp_apply, ← hqp, hs, IsHopfModuleHom.restrict_apply, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Lift

end TauCeti.Coalgebra.IsLinearlyReductive
