/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds

/-!
# Invariants of a linearly reductive group commute with base change

Let `H` be a linearly reductive bialgebra over a field `k` and `A` a commutative `H`-comodule
algebra with coinvariants `A₀`. For every commutative `A₀`-algebra `B`, the coinvariants of the base
change `B ⊗[A₀] A` are `B`. No flatness of `B` over `A₀` is needed. For commutative `H` this says
that forming the affine quotient `Spec A → Spec A₀` by the linearly reductive affine monoid `Spec H`
commutes with every base change `Spec B → Spec A₀`.

## Main definitions

* `TauCeti.ComoduleAlgebra.coinvariantsBaseChangeEquiv`: the algebra equivalence between `B` and the
  coinvariants of `B ⊗[A₀] A`.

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

/-- The value of the map `b ↦ b ⊗ 1` from `B` to the coinvariants of `B ⊗[A₀] A`. -/
private theorem coe_codRestrict_toAlgHom (b : B) :
    -- `algebraMap A₀ A a` is `(a : A)` by definition, so `a.property` proves its invariance.
    letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
    ((IsScalarTower.toAlgHom k B (B ⊗[coinvariants k H A] A)).codRestrict
      (coinvariants k H (B ⊗[coinvariants k H A] A))
      (algebraMap_mem_coinvariants_baseChange fun a ↦ a.property) b :
        B ⊗[coinvariants k H A] A) = b ⊗ₜ 1 := by
  let := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
  refine (AlgHom.coe_codRestrict _ _ _ b).trans ?_
  rw [IsScalarTower.toAlgHom_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- The map `b ↦ b ⊗ 1` from `B` to the coinvariants of `B ⊗[A₀] A` is bijective. -/
private theorem bijective_codRestrict_algebraMap
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
    Function.Bijective ((IsScalarTower.toAlgHom k B (B ⊗[coinvariants k H A] A)).codRestrict
      (coinvariants k H (B ⊗[coinvariants k H A] A))
      (algebraMap_mem_coinvariants_baseChange fun a ↦ a.property)) := by
  have hB : ∀ a : coinvariants k H A, algebraMap (coinvariants k H A) A a ∈ coinvariants k H A :=
    fun a ↦ a.property
  let := baseChange (R := k) (H := H) (A := A) B hB
  -- The Reynolds operator is a retraction `r : A → A₀` over `A₀`; `ρ` is its base change to `B`.
  let r : A →ₗ[coinvariants k H A] coinvariants k H A :=
    { toFun a := ⟨hH.reynolds A a, hH.reynolds_mem_coinvariants a⟩
      map_add' a b := Subtype.ext <| by simp only [AddMemClass.coe_add, map_add]
      map_smul' a b := Subtype.ext <| by
        simpa only [RingHom.id_apply, Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul] using
          hH.reynolds_mul_of_mem_coinvariants a.property (b : A) }
  have hrA (a : A) : (r a : A) = hH.reynolds A a := by
    simp only [r, LinearMap.coe_mk, AddHom.coe_mk]
  let ρ : B ⊗[coinvariants k H A] A →ₗ[coinvariants k H A] B :=
    (TensorProduct.rid _ B).toLinearMap ∘ₗ r.lTensor B
  have hρ (b : B) (a : A) : ρ (b ⊗ₜ a) = r a • b := by
    simp [ρ]
  have hr : r 1 = 1 := Subtype.ext <| by rw [hrA, hH.reynolds_one, OneMemClass.coe_one]
  have hal (b : B) : algebraMap B (B ⊗[coinvariants k H A] A) b = b ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  -- The Reynolds operator of `B ⊗ A` is `ρ`.
  have hR (z : B ⊗[coinvariants k H A] A) :
      hH.reynolds (B ⊗[coinvariants k H A] A) z = algebraMap B _ (ρ z) := by
    induction z with
    | tmul b a =>
      have ha : hH.reynolds A a = r a • (1 : A) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one, hrA]
      rw [hH.reynolds_baseChange_tmul hB, ha, ← TensorProduct.smul_tmul, hρ, hal]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine ⟨fun b c hbc ↦ ?_, fun z ↦ ⟨ρ z, Subtype.ext ?_⟩⟩
  swap
  · rw [coe_codRestrict_toAlgHom, ← hal, ← hR, hH.reynolds_apply_of_mem_coinvariants z.property]
  have h (b : B) : ρ (algebraMap B _ b) = b := by
    rw [hal, hρ, hr, one_smul]
  have hv := congrArg Subtype.val hbc
  rw [coe_codRestrict_toAlgHom, coe_codRestrict_toAlgHom, ← hal, ← hal] at hv
  rw [← h b, ← h c, hv]

/-- **Invariants of a linearly reductive group commute with base change.** For a comodule algebra
`A` over a linearly reductive bialgebra `H` and a commutative algebra `B` over the coinvariants
`A₀` of `A`, the map `b ↦ b ⊗ 1` is an equivalence between `B` and the coinvariants of the base
change `B ⊗[A₀] A`. -/
noncomputable def coinvariantsBaseChangeEquiv
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
    B ≃ₐ[k] coinvariants k H (B ⊗[coinvariants k H A] A) :=
  letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
  AlgEquiv.ofBijective _ (bijective_codRestrict_algebraMap B hH)

variable {B}

/-- The equivalence `B ≃ (B ⊗[A₀] A)^{co H}` sends `b` to `b ⊗ 1`. -/
@[simp]
theorem coe_coinvariantsBaseChangeEquiv (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (b : B) :
    letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
    (coinvariantsBaseChangeEquiv (A := A) B hH b : B ⊗[coinvariants k H A] A) = b ⊗ₜ 1 := by
  rw [coinvariantsBaseChangeEquiv, AlgEquiv.ofBijective_apply]
  exact coe_codRestrict_toAlgHom B b

/-- The inverse of `B ≃ (B ⊗[A₀] A)^{co H}` sends an invariant `z` to the element `b` with
`b ⊗ 1 = z`. -/
@[simp]
theorem coinvariantsBaseChangeEquiv_symm_tmul_one
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    letI := baseChange (R := k) (H := H) (A := A) B fun a : coinvariants k H A ↦ a.property
    ∀ z : coinvariants k H (B ⊗[coinvariants k H A] A),
      ((coinvariantsBaseChangeEquiv (A := A) B hH).symm z ⊗ₜ 1 : B ⊗[coinvariants k H A] A) =
        z := by
  intro z
  rw [← coe_coinvariantsBaseChangeEquiv hH, AlgEquiv.apply_symm_apply]

end TauCeti.ComoduleAlgebra
