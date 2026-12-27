/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Cyclic

/-!
# Invariant vectors of the dual comodule

Let `H` be a Hopf algebra over `R` and let `M` be a finite projective `H`-comodule. This file
describes the invariant vectors of the dual comodule of `M`, and shows that the dual of a comodule
with trivial coaction has trivial coaction.

A functional `φ : V → k` is an invariant vector of the dual comodule when it is a comodule morphism
to the trivial comodule, that is, when `(φ ⊗ id) (coact v) = φ v ⊗ 1`. In this form the notion needs
neither an antipode nor finiteness. Over a field, a comodule morphism that sends `m` to an
invariant vector `n` restricts to such a functional times `n` on a finite-dimensional subcomodule
that contains `m`.

## Main results

* `TauCeti.Comodule.mem_fixedSubcomodule_dual_iff`: the invariant functionals, in terms of matrix
  coefficients.
* `TauCeti.Comodule.mem_fixedSubcomodule_dual_iff_forall_rTensor_coact`: the invariant functionals,
  in terms of the coaction of `M`.
* `TauCeti.Comodule.fixedSubcomodule_dual_eq_top`: the dual of a trivial coaction is trivial.
* `TauCeti.Comodule.fixedSubcomodule_corestrict_dual_eq_top`: the version for the restriction along
  a morphism of bialgebras.
* `TauCeti.Comodule.Hom.exists_finite_subcomodule_invariant_dual`: an invariant vector in the
  image of a comodule morphism gives an invariant functional on a finite-dimensional subcomodule.
-/

public section

universe u v w

namespace TauCeti.Comodule

section Dual

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

attribute [local instance] dual

/-- **Invariant functionals.** A functional `φ` is an invariant vector of the dual comodule exactly
when the antipode sends each matrix coefficient `c(φ, m)` to the scalar `φ m`. -/
theorem mem_fixedSubcomodule_dual_iff {φ : Module.Dual R M} :
    φ ∈ fixedSubcomodule R H (Module.Dual R M) ↔
      ∀ m, HopfAlgebra.antipode R (matrixCoefficient (C := H) φ m) = φ m • (1 : H) := by
  rw [mem_fixedSubcomodule, dual_coact, ← (dualTensorHom_bijective (R := R)).1.eq_iff,
    LinearMap.ext_iff]
  simp only [dualTensorHom_dualCoact_apply, dualTensorHom_apply]

/-- A functional `φ` is an invariant vector of the dual comodule exactly when it is invariant:
`(φ ⊗ id) (coact m) = φ m ⊗ 1` for all `m`. -/
theorem mem_fixedSubcomodule_dual_iff_forall_rTensor_coact {φ : Module.Dual R M} :
    φ ∈ fixedSubcomodule R H (Module.Dual R M) ↔
      ∀ m : M, φ.rTensor H (coact (R := R) (C := H) m) = φ m ⊗ₜ[R] 1 := by
  have key (m : M) : φ.rTensor H (coact (R := R) (C := H) m) = φ m ⊗ₜ[R] 1 ↔
      matrixCoefficient (C := H) φ m = φ m • (1 : H) := by
    rw [matrixCoefficient_def, ← (TensorProduct.lid R H).injective.eq_iff, TensorProduct.lid_tmul,
      LinearMap.rTensor_def]
  simp only [mem_fixedSubcomodule_dual_iff, key]
  refine ⟨fun h m ↦ ?_, fun h m ↦ by rw [h, map_smul, HopfAlgebra.antipode_one]⟩
  -- Apply `S(h₍₁₎) h₍₂₎ = ε(h)` to the matrix coefficient `h` of `φ` and `m`.
  have hS : HopfAlgebra.antipode R ∘ₗ matrixCoefficientLinear (C := H) φ =
      LinearMap.toSpanSingleton R H 1 ∘ₗ φ := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, matrixCoefficientLinear_apply, h, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply]
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (matrixCoefficient (C := H) φ m)
  rw [comul_matrixCoefficient, ← LinearMap.rTensor_def, ← LinearMap.rTensor_comp_apply, hS,
    counit_matrixCoefficient, Algebra.algebraMap_eq_smul_one] at hm
  rw [← hm, matrixCoefficient_def]
  induction coact (R := R) (C := H) m with
  | tmul n a => simp [Algebra.smul_def]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The dual of a comodule with trivial coaction has trivial coaction. -/
theorem fixedSubcomodule_dual_eq_top (h : fixedSubcomodule R H M = ⊤) :
    fixedSubcomodule R H (Module.Dual R M) = ⊤ := by
  refine Subcomodule.ext fun φ ↦ iff_of_true (mem_fixedSubcomodule_dual_iff.mpr fun m ↦ ?_)
    (Subcomodule.mem_top φ)
  rw [matrixCoefficient_def, fixedSubcomodule_eq_top_iff.mp h m]
  simp

/-- If a comodule has trivial coaction after corestriction along a morphism of bialgebras, then so
does its dual. -/
theorem fixedSubcomodule_corestrict_dual_eq_top {K : Type*} [Semiring K] [HopfAlgebra R K]
    (f : H →ₐc[R] K)
    (h : letI := Corestrict (M := M) f.toCoalgHom; fixedSubcomodule R K M = ⊤) :
    letI := Corestrict (M := Module.Dual R M) f.toCoalgHom
    fixedSubcomodule R K (Module.Dual R M) = ⊤ := by
  rw [corestrict_dual]
  let _ := Corestrict (M := M) f.toCoalgHom
  exact fixedSubcomodule_dual_eq_top h

end Dual

section Field

open scoped TensorProduct

variable {k C M N : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] [One C]
  [AddCommMonoid M] [Module k M] [Comodule k C M] [AddCommMonoid N] [Module k N] [Comodule k C N]

/-- **Invariant functionals from invariant vectors.** Let `f : M → N` be a comodule morphism over a
field that sends `m` to an invariant vector. Then `m` lies in a finite-dimensional
subcomodule `V` of `M` on which `f` is `v ↦ φ v • f m` for an invariant functional `φ` on `V`. -/
theorem Hom.exists_finite_subcomodule_invariant_dual (f : Hom k C M N) {m : M}
    (hm : f m ∈ fixedSubcomodule k C N) :
    ∃ (V : Subcomodule k C M) (φ : Module.Dual k V), Module.Finite k V ∧ m ∈ V ∧
      (∀ v : V, f v = φ v • f m) ∧
      ∀ v : V, φ.rTensor C (coact (R := k) (C := C) v) = φ v ⊗ₜ[k] 1 := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  -- `f` maps the subcomodule that `m` generates into the line of `f m`.
  let V : Subcomodule k C M := .cyclic k C m
  have hV (v : V) : f v ∈ k ∙ f m :=
    Subcomodule.map_cyclic_le_span_of_rTensor_coact_eq
      ((f.map_coact_apply m).trans (Comodule.mem_fixedSubcomodule.1 hm)) ⟨v, v.property, rfl⟩
  by_cases h0 : f m = 0
  · refine ⟨V, 0, inferInstance, Subcomodule.self_mem_cyclic m, fun v ↦ ?_, fun v ↦ by simp⟩
    simpa [h0] using hV v
  let ι : k →ₗ[k] N := LinearMap.toSpanSingleton k N (f m)
  have hι : Function.Injective ι := smul_left_injective k h0
  let φ : Module.Dual k V := LinearMap.codRestrictOfInjective (f.comp V.subtype).toLinearMap ι hι
    fun v ↦ by simpa [ι] using Submodule.mem_span_singleton.1 (hV v)
  have hφ : ι ∘ₗ φ = (f.comp V.subtype).toLinearMap := LinearMap.codRestrictOfInjective_comp ..
  have hfφ (v : V) : f v = φ v • f m := by simpa [ι] using (LinearMap.congr_fun hφ v).symm
  refine ⟨V, φ, inferInstance, Subcomodule.self_mem_cyclic m, hfφ, fun v ↦
    Module.Flat.rTensor_preserves_injective_linearMap ι hι ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hφ, LinearMap.rTensor_def,
    Hom.map_coact_apply, Hom.comp_apply, Subcomodule.subtype_apply, hfφ, map_smul,
    Comodule.mem_fixedSubcomodule.1 hm, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
  simp [ι]

end Field

end TauCeti.Comodule
