/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.BaseChangeSubmodule

/-!
# Group-like elements of flat coalgebras over a unique factorization domain

Let `C` be a flat coalgebra over a unique factorization domain `R` with fraction field `K`, for
instance the coordinate algebra of a flat affine group scheme over `R`. Every group-like element of
`K ⊗[R] C` comes from a group-like element of `C`: characters of the generic fibre extend to the
model. Indeed, if `x` is group-like with `d • x = 1 ⊗ a`, then `d • Δ a = a ⊗ a`, so `a` is
divisible by every prime factor of `d`. Hence a morphism of generic fibres `K ⊗[R] D → K ⊗[R] C`
is integral as soon as `D` is spanned by group-like elements.

## Main results

* `IsGroupLikeElem.exists_one_tmul_eq`: group-like elements of the generic fibre are integral.
* `TauCeti.Subcoalgebra.exists_one_tmul_eq_apply_one_tmul`: morphisms of generic fibres out of a
  coalgebra spanned by group-like elements are integral.
-/

public section

open Coalgebra
open scoped TensorProduct nonZeroDivisors

variable {R C K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Flat R C]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Characters extend to a flat model.** Every group-like element of the generic fibre
`K ⊗[R] C` of a flat coalgebra `C` over a unique factorization domain `R` comes from a group-like
element of `C`. -/
theorem IsGroupLikeElem.exists_one_tmul_eq {x : K ⊗[R] C} (hx : IsGroupLikeElem K x) :
    ∃ a : C, IsGroupLikeElem R a ∧ 1 ⊗ₜ[R] a = x := by
  obtain ⟨⟨a, d, hd⟩, hda⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K C 1) x
  replace hda : algebraMap R K d • x = 1 ⊗ₜ[R] a := by
    simpa only [Submonoid.mk_smul, TensorProduct.mk_apply, algebraMap_smul] using hda
  replace hd : d ≠ 0 := nonZeroDivisors.ne_zero hd
  -- It suffices to find `a` with `1 ⊗ a = x`: it is then group-like by flatness.
  suffices h : ∃ a : C, 1 ⊗ₜ[R] a = x by
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, (TauCeti.isGroupLikeElem_one_tmul_iff_of_flat a).1 hx, rfl⟩
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact absurd rfl hd
  | h₂ u hu =>
    obtain ⟨u, rfl⟩ := hu
    exact ⟨(↑u⁻¹ : R) • a, by
      rw [TensorProduct.tmul_smul, ← hda, algebraMap_smul, smul_smul, u.inv_mul, one_smul]⟩
  | h₃ d p hd0 hp ih =>
    -- Compare the comultiplications of `(p * d) • x` and `1 ⊗ a`.
    have key : (p * d) • comul (R := R) a = a ⊗ₜ[R] a := by
      apply Module.Flat.tensorProduct_mk_injective (R := R) (S := K) (M := C ⊗[R] C)
      let e := TensorProduct.AlgebraTensorModule.distribBaseChange R K C C
      apply e.injective
      have h : e (1 ⊗ₜ[R] comul a) = algebraMap R K (p * d) • x ⊗ₜ[K] x := by
        rw [← TauCeti.Coalgebra.baseChange_comul_tmul, ← hda, map_smul, hx.comul_eq_tmul_self]
      calc e (1 ⊗ₜ[R] ((p * d) • comul a))
          = algebraMap R K (p * d) • e (1 ⊗ₜ[R] comul a) := by
            rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul]
        _ = (algebraMap R K (p * d) • x) ⊗ₜ[K] (algebraMap R K (p * d) • x) := by
            rw [h, TensorProduct.smul_tmul_smul, smul_smul]
        _ = e (1 ⊗ₜ[R] (a ⊗ₜ[R] a)) := by
            rw [hda, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    -- The right-hand side is divisible by the prime `p`, hence so is `a`.
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    have ha : a ∈ Ideal.span {p} • (⊤ : Submodule R C) := by
      rw [← or_self_iff (a := a ∈ _), ← Module.Flat.tmul_mem_smul_top_iff, ← key, mul_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) Submodule.mem_top
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at ha
    obtain ⟨b, -, rfl⟩ := ha
    refine ih b ?_ hd0
    rw [TensorProduct.tmul_smul, map_mul, mul_smul, algebraMap_smul] at hda
    have : Module.IsTorsionFree R (K ⊗[R] C) := .trans_faithfulSMul R K _
    exact smul_right_injective _ hp.ne_zero hda

/-- **Morphisms to a diagonalizable group extend to flat models.** Let `C` and `D` be coalgebras
over a unique factorization domain `R` with fraction field `K`, with `C` flat and `D` spanned by
group-like elements. Every morphism `K ⊗[R] D → K ⊗[R] C` of coalgebras carries `D` into `C`. -/
theorem TauCeti.Subcoalgebra.exists_one_tmul_eq_apply_one_tmul {D F : Type*} [AddCommGroup D]
    [Module R D] [Coalgebra R D] (hD : groupLikeSetSpan (R := R) (C := D) Set.univ = ⊤)
    [FunLike F (K ⊗[R] D) (K ⊗[R] C)] [CoalgHomClass F K (K ⊗[R] D) (K ⊗[R] C)] (φ : F) (d : D) :
    ∃ c : C, 1 ⊗ₜ[R] c = φ (1 ⊗ₜ[R] d) := by
  let f : D →ₗ[R] K ⊗[R] C :=
    (φ : K ⊗[R] D →ₗ[K] K ⊗[R] C).restrictScalars R ∘ₗ TensorProduct.mk R K D 1
  suffices h : f.range ≤ (TensorProduct.mk R K C 1).range from h ⟨d, rfl⟩
  rw [LinearMap.range_eq_map, ← groupLikeSetSpan_eq_top_iff_span_eq_top.1 hD,
    Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨c, -, hc⟩ := ((g.isGroupLikeElem_val.one_tmul K).map φ).exists_one_tmul_eq
  exact ⟨c, hc⟩
