/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Invariants and base change of the affine quotient

Let `A` be a commutative comodule algebra over a bialgebra `H`, with coinvariants `A₀`. For every
flat commutative `A₀`-algebra `B`, the coinvariants of the base change `B ⊗[A₀] A` are `B`.

For linearly reductive bialgebras, flatness is not needed. Let `H` be a linearly reductive bialgebra
over a field `k` and `A` a commutative `H`-comodule algebra with coinvariants `A₀`. For every
commutative `A₀`-algebra `B`, the coinvariants of the base change `B ⊗[A₀] A` are `B`. For
commutative `H` this says that forming the affine quotient `Spec A → Spec A₀` by the linearly
reductive affine monoid `Spec H` commutes with every base change `Spec B → Spec A₀`.

## Main definitions

* `TauCeti.ComoduleAlgebra.coinvariantsBaseChangeEquivOfFlat`: the algebra equivalence between a
  flat `B` and the coinvariants of `B ⊗[A₀] A`.
* `TauCeti.ComoduleAlgebra.coinvariantsBaseChangeEquiv`: the same equivalence for every `B`, over a
  linearly reductive bialgebra.

## Main results

* `TauCeti.Coalgebra.IsLinearlyReductive.reynolds_baseChange_tmul`: the Reynolds operator of a base
  change acts on the second factor.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2, Theorem 1.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

universe u v w

section Flat

variable {R H A : Type*} [CommRing R] [Ring H] [Bialgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A] (B : Type*) [CommRing B] [Algebra R B]
  [Algebra (coinvariants R H A) B] [IsScalarTower R (coinvariants R H A) B]
  [Module.Flat (coinvariants R H A) B]

/-- For a flat algebra `B` over the coinvariants `A₀` of `A`, the map `b ↦ b ⊗ 1` from `B` to the
coinvariants of `B ⊗[A₀] A` is bijective. -/
private theorem bijective_codRestrict_algebraMap_of_flat :
    letI := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
    Function.Bijective ((IsScalarTower.toAlgHom R B (B ⊗[coinvariants R H A] A)).codRestrict
      (coinvariants R H (B ⊗[coinvariants R H A] A)) (by
        simpa only [IsScalarTower.toAlgHom_apply] using
          algebraMap_mem_coinvariants_baseChange algebraMap_coinvariants_mem)) := by
  let := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
  have hal (b : B) : algebraMap B (B ⊗[coinvariants R H A] A) b = b ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  refine ⟨(AlgHom.injective_codRestrict _ _ _).2 fun b c h ↦ ?_, fun z ↦ ?_⟩
  · rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, hal, hal] at h
    exact Algebra.TensorProduct.includeLeft_injective (S := B) (A := B) (B := A)
      (FaithfulSMul.algebraMap_injective (coinvariants R H A) A) (by simpa using h)
  let f : A →ₗ[coinvariants R H A] A ⊗[R] H :=
    (coactAlgHomOver _ algebraMap_coinvariants_mem).toLinearMap
  let g : A →ₗ[coinvariants R H A] A ⊗[R] H :=
    (Algebra.TensorProduct.includeLeft : A →ₐ[coinvariants R H A] A ⊗[R] H).toLinearMap
  -- `z` lies in the equalizer of the base changes of the coaction and of `a ↦ a ⊗ 1`.
  have hz : z.val ∈ LinearMap.eqLocus (TensorProduct.AlgebraTensorModule.lTensor B B f)
      (TensorProduct.AlgebraTensorModule.lTensor B B g) := by
    have h := mem_coinvariants.1 z.property
    rw [coact_baseChange, baseChangeCoact_apply,
      ← TauCeti.Algebra.TensorProduct.assoc_symm_map_id_includeLeft,
      EmbeddingLike.apply_eq_iff_eq, ← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.toLinearMap_map, Algebra.TensorProduct.toLinearMap_map] at h
    exact LinearMap.mem_eqLocus.2 h
  obtain ⟨y, hy⟩ := (LinearMap.tensorEqLocusEquiv B B f g).surjective ⟨z, hz⟩
  replace hy : (LinearMap.eqLocus f g).subtype.lTensor B y = z := by
    simpa using congrArg Subtype.val hy
  -- So `z` is a sum of tensors `b ⊗ a = a • b ⊗ 1` with `a` a coinvariant.
  suffices ∃ b : B, algebraMap B (B ⊗[coinvariants R H A] A) b = z from
    this.imp fun b hb ↦ Subtype.ext (by
      rw [AlgHom.coe_codRestrict, IsScalarTower.toAlgHom_apply, hb])
  rw [← hy]
  clear hy hz
  induction y with
  | tmul b a =>
    have ha : (a : A) ∈ coinvariants R H A :=
      mem_coinvariants.2 <| (coactAlgHomOver_apply _ algebraMap_coinvariants_mem _).symm.trans
        (LinearMap.mem_eqLocus.1 a.property)
    refine ⟨(⟨a, ha⟩ : coinvariants R H A) • b, ?_⟩
    simp [hal, TensorProduct.smul_tmul, Subalgebra.smul_def]
  | add x y hx hy =>
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := hx, hy
    exact ⟨b + c, by rw [map_add, map_add, hb, hc]⟩

/-- **Invariants commute with flat base change.** For a commutative comodule algebra `A` with
coinvariants `A₀` and a flat commutative `A₀`-algebra `B`, the map `b ↦ b ⊗ 1` is an equivalence
between `B` and the coinvariants of the base change `B ⊗[A₀] A`. The bialgebra need not be linearly
reductive. -/
noncomputable def coinvariantsBaseChangeEquivOfFlat :
    letI := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
    B ≃ₐ[R] coinvariants R H (B ⊗[coinvariants R H A] A) :=
  letI := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
  AlgEquiv.ofBijective _ (bijective_codRestrict_algebraMap_of_flat B)

variable {B}

/-- The equivalence `B ≃ (B ⊗[A₀] A)^{co H}` for flat `B` sends `b` to `b ⊗ 1`. -/
@[simp]
theorem coe_coinvariantsBaseChangeEquivOfFlat (b : B) :
    letI := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
    (coinvariantsBaseChangeEquivOfFlat (R := R) (H := H) (A := A) B b : B ⊗[coinvariants R H A] A) =
      b ⊗ₜ 1 := by
  simp only [coinvariantsBaseChangeEquivOfFlat, AlgEquiv.ofBijective_apply, AlgHom.coe_codRestrict,
    IsScalarTower.toAlgHom_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- The inverse of `B ≃ (B ⊗[A₀] A)^{co H}` for flat `B` sends an invariant `z` to the element `b`
with `b ⊗ 1 = z`. -/
@[simp]
theorem coinvariantsBaseChangeEquivOfFlat_symm_tmul_one :
    letI := baseChange (R := R) (H := H) (A := A) B algebraMap_coinvariants_mem
    ∀ z : coinvariants R H (B ⊗[coinvariants R H A] A),
      ((coinvariantsBaseChangeEquivOfFlat (R := R) (H := H) (A := A) B).symm z ⊗ₜ 1 :
        B ⊗[coinvariants R H A] A) = z := by
  intro z
  rw [← coe_coinvariantsBaseChangeEquivOfFlat, AlgEquiv.apply_symm_apply]

end Flat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {A : Type w} [CommSemiring A]
  [Algebra k A] [ComoduleAlgebra k H A]

/-- **The Reynolds operator of a base change** acts on the second factor: for an algebra `C` that
acts on `A` by coinvariants, the Reynolds operator of `B ⊗[C] A` sends `b ⊗ a` to `b ⊗ R(a)`. -/
@[simp]
theorem _root_.TauCeti.Coalgebra.IsLinearlyReductive.reynolds_baseChange_tmul
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) {B C : Type*} [CommSemiring C] [Algebra k C]
    [Algebra C A] [IsScalarTower k C A] [CommSemiring B] [Algebra k B] [Algebra C B]
    [IsScalarTower k C B] (hC : ∀ c : C, algebraMap C A c ∈ coinvariants k H A) (b : B) (a : A) :
    letI := baseChange B hC
    hH.reynolds (B ⊗[C] A) (b ⊗ₜ a) = b ⊗ₜ hH.reynolds A a := by
  let := baseChange B hC
  simpa only [baseChangeMkHom_apply] using (hH.map_reynolds (baseChangeMkHom hC b) a).symm

variable (B : Type*) [CommSemiring B] [Algebra k B] [Algebra (coinvariants k H A) B]
  [IsScalarTower k (coinvariants k H A) B]

/-- The map `b ↦ b ⊗ 1` from `B` to the coinvariants of `B ⊗[A₀] A` is bijective. -/
private theorem bijective_codRestrict_algebraMap
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
    Function.Bijective ((IsScalarTower.toAlgHom k B (B ⊗[coinvariants k H A] A)).codRestrict
      (coinvariants k H (B ⊗[coinvariants k H A] A)) (by
        simpa only [IsScalarTower.toAlgHom_apply] using
          algebraMap_mem_coinvariants_baseChange algebraMap_coinvariants_mem)) := by
  let := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
  -- `ρ` is the base change to `B` of the Reynolds retraction `A → A₀`.
  let ρ : B ⊗[coinvariants k H A] A →ₗ[coinvariants k H A] B :=
    (TensorProduct.rid _ B).toLinearMap ∘ₗ (hH.reynoldsCoinvariants A).lTensor B
  have hρ (b : B) (a : A) : ρ (b ⊗ₜ a) = hH.reynoldsCoinvariants A a • b := by
    simp only [ρ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul]
  have hal (b : B) : algebraMap B (B ⊗[coinvariants k H A] A) b = b ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  -- The Reynolds operator of `B ⊗ A` is `ρ`.
  have hR (z : B ⊗[coinvariants k H A] A) :
      hH.reynolds (B ⊗[coinvariants k H A] A) z = algebraMap B _ (ρ z) := by
    induction z with
    | tmul b a =>
      have ha : hH.reynolds A a = hH.reynoldsCoinvariants A a • (1 : A) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one, hH.coe_reynoldsCoinvariants_apply]
      rw [hH.reynolds_baseChange_tmul algebraMap_coinvariants_mem, ha, ← TensorProduct.smul_tmul,
        hρ, hal]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine Function.bijective_iff_has_inverse.2 ⟨fun z ↦ ρ z, fun b ↦ ?_, fun z ↦ Subtype.ext ?_⟩
  · simp only [AlgHom.coe_codRestrict, IsScalarTower.toAlgHom_apply, hal, hρ,
      hH.reynoldsCoinvariants_one, one_smul]
  · rw [AlgHom.coe_codRestrict, IsScalarTower.toAlgHom_apply, ← hR,
      hH.reynolds_apply_of_mem_coinvariants z.property]

/-- **Invariants of a linearly reductive group commute with base change.** For a comodule algebra
`A` over a linearly reductive bialgebra `H` and a commutative algebra `B` over the coinvariants
`A₀` of `A`, the map `b ↦ b ⊗ 1` is an equivalence between `B` and the coinvariants of the base
change `B ⊗[A₀] A`. -/
noncomputable def coinvariantsBaseChangeEquiv
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
    B ≃ₐ[k] coinvariants k H (B ⊗[coinvariants k H A] A) :=
  letI := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
  AlgEquiv.ofBijective _ (bijective_codRestrict_algebraMap B hH)

variable {B}

/-- The equivalence `B ≃ (B ⊗[A₀] A)^{co H}` sends `b` to `b ⊗ 1`. -/
@[simp]
theorem coe_coinvariantsBaseChangeEquiv (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (b : B) :
    letI := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
    (coinvariantsBaseChangeEquiv (A := A) B hH b : B ⊗[coinvariants k H A] A) = b ⊗ₜ 1 := by
  simp only [coinvariantsBaseChangeEquiv, AlgEquiv.ofBijective_apply, AlgHom.coe_codRestrict,
    IsScalarTower.toAlgHom_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- The inverse of `B ≃ (B ⊗[A₀] A)^{co H}` sends an invariant `z` to the element `b` with
`b ⊗ 1 = z`. -/
@[simp]
theorem coinvariantsBaseChangeEquiv_symm_tmul_one
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B algebraMap_coinvariants_mem
    ∀ z : coinvariants k H (B ⊗[coinvariants k H A] A),
      ((coinvariantsBaseChangeEquiv (A := A) B hH).symm z ⊗ₜ 1 : B ⊗[coinvariants k H A] A) =
        z := by
  intro z
  rw [← coe_coinvariantsBaseChangeEquiv hH, AlgEquiv.apply_symm_apply]

end TauCeti.ComoduleAlgebra
