/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.TwistedDual
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Transpose
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The contravariant dual of a module over a specialized integral form

Let `U_R` be the specialization of Lusztig's integral form over a commutative
`ℤ[v, v⁻¹]`-algebra `R`, and let `M` be a left `U_R`-module. The linear forms on `M` are a left
`U_R`-module by `(u φ)(m) = φ(τ(u) m)`, where `τ` is the anti-involution of `U_R` that exchanges the
`Eᵢ^(n)` and the `Fᵢ^(n)` and fixes the torus. This is the contravariant dual of `M`. In contrast to
the dual formed with the antipode, it needs no Hopf algebra structure on `U_R`, and it has the
weights of `M` and not their negatives.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ContravariantDual`: the contravariant dual, which is
  `TauCeti.GradedModuleCat.TwistedDual` for the anti-involution `τ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.contravariantDual`: if `M` is the sum of
  subspaces `M_μ` that satisfy the weight laws, then so do the subspaces of the contravariant dual
  of the linear forms that vanish on `M_λ` for every `λ ≠ μ`.
-/

public section

noncomputable section

open LaurentPolynomial MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]

/-- The contravariant dual of a `U_R`-module `M`: the linear forms on `M`, on which `u ∈ U_R` acts
by `(u φ)(m) = φ(τ(u) m)`. -/
abbrev ContravariantDual (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (M : Type*) [AddCommGroup M] [Module R M] :=
  GradedModuleCat.TwistedDual (specializedTranspose D R).toAlgHom M

namespace ContravariantDual

variable {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

/-- `Eᵢ^(n)` acts on the contravariant dual by the transpose of `Fᵢ^(n)`. -/
theorem specializedDividedE_smul_apply (i : ι) (n : ℕ) (φ : ContravariantDual D R M) (m : M) :
    (specializedDividedE D R i n • φ) m = φ (specializedDividedF D R i n • m) := by
  simp

/-- `Fᵢ^(n)` acts on the contravariant dual by the transpose of `Eᵢ^(n)`. -/
theorem specializedDividedF_smul_apply (i : ι) (n : ℕ) (φ : ContravariantDual D R M) (m : M) :
    (specializedDividedF D R i n • φ) m = φ (specializedDividedE D R i n • m) := by
  simp

/-- The toral generators act on the contravariant dual by their transposes. -/
theorem specializedToral_smul_apply (a : ToralIndex ι Y) (φ : ContravariantDual D R M) (m : M) :
    (specializedToral D R a • φ) m = φ (specializedToral D R a • m) := by
  simp

end ContravariantDual

section Weights

variable {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M]

variable (D) in
/-- The linear forms in the contravariant dual that vanish on `M_λ` for every `λ ≠ μ`. -/
def contravariantDualPiece (w : X → Submodule k M) (μ : X) :
    Submodule k (ContravariantDual D k M) :=
  (⨆ (ν : X) (_ : ν ≠ μ), w ν).dualAnnihilator.comap
    (GradedModuleCat.TwistedDual.toDual (specializedTranspose D k).toAlgHom M).toLinearMap

/-- A linear form is in the piece at `μ` if it vanishes on `M_λ` for every `λ ≠ μ`. -/
@[simp]
theorem mem_contravariantDualPiece {w : X → Submodule k M} {μ : X}
    {φ : ContravariantDual D k M} :
    φ ∈ contravariantDualPiece D w μ ↔ ∀ ν ≠ μ, ∀ m ∈ w ν, φ m = 0 := by
  simp only [contravariantDualPiece, Submodule.mem_comap, Submodule.dualAnnihilator_iSup_eq,
    Submodule.mem_iInf, Submodule.mem_dualAnnihilator, LinearEquiv.coe_toLinearMap,
    GradedModuleCat.TwistedDual.toDual_apply]

variable [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- If `u` is fixed by `τ`, acts on `M_μ` by the scalar `c` and preserves every `M_λ`, then it acts
by `c` on the linear forms that vanish on `M_λ` for every `λ ≠ μ`, if the `M_λ` span `M`. -/
private theorem smul_eq_smul_of_mem_contravariantDualPiece {w : X → Submodule k M}
    (hw : ⨆ μ, w μ = ⊤) {u : IntegralFormBaseChange D k}
    (hu : specializedTranspose D k u = op u) {μ : X} {c : k} (hc : ∀ m ∈ w μ, u • m = c • m)
    (hp : ∀ ν, ∀ m ∈ w ν, u • m ∈ w ν) {φ : ContravariantDual D k M}
    (hφ : φ ∈ contravariantDualPiece D w μ) : u • φ = c • φ := by
  rw [mem_contravariantDualPiece] at hφ
  refine (GradedModuleCat.TwistedDual.toDual _ M).injective
    (Submodule.hom_ext_of_iSup_eq_top hw fun ν m hm => ?_)
  rw [GradedModuleCat.TwistedDual.toDual_apply, GradedModuleCat.TwistedDual.toDual_apply,
    GradedModuleCat.TwistedDual.smul_apply_base, GradedModuleCat.TwistedDual.smul_apply,
    AlgEquiv.toAlgHom_apply, hu, unop_op]
  by_cases h : ν = μ
  · subst h
    rw [hc m hm, map_smul]
  · rw [hφ ν h _ (hp ν m hm), hφ ν h m hm, smul_zero]

/-- **The contravariant dual has the same weights**: let `M` be the sum of subspaces `M_μ` that
satisfy the weight laws. Then the subspaces of the linear forms that vanish on `M_λ` for every
`λ ≠ μ` satisfy the weight laws in the contravariant dual. No finiteness is assumed. -/
theorem SatisfiesWeightLaws.contravariantDual {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (hw : ⨆ μ, w μ = ⊤) :
    SatisfiesWeightLaws D (ContravariantDual D k M) (contravariantDualPiece D w) where
  k_smul hφ y := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.k_smul hm y)
    (fun ν _ hm => h.k_smul hm y ▸ (w ν).smul_mem _ hm) hφ
  toralBinomial_smul hφ y c n := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.toralBinomial_smul hm y c n)
    (fun ν _ hm => h.toralBinomial_smul hm y c n ▸ (w ν).smul_mem _ hm) hφ
  simpleToralBinomial_smul hφ i n := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.simpleToralBinomial_smul hm i n)
    (fun ν _ hm => h.simpleToralBinomial_smul hm i n ▸ (w ν).smul_mem _ hm) hφ
  dividedE_smul_mem hφ i r := by
    rw [mem_contravariantDualPiece] at hφ ⊢
    intro ν hν m hm
    rw [ContravariantDual.specializedDividedE_smul_apply]
    exact hφ _ (fun e => hν (sub_eq_iff_eq_add.1 e)) _ (h.dividedF_smul_mem hm i r)
  dividedF_smul_mem hφ i r := by
    rw [mem_contravariantDualPiece] at hφ ⊢
    intro ν hν m hm
    rw [ContravariantDual.specializedDividedF_smul_apply]
    exact hφ _ (fun e => hν (eq_sub_iff_add_eq.2 e)) _ (h.dividedE_smul_mem hm i r)

end Weights

end TauCeti.QuantizedEnvelopingAlgebra
