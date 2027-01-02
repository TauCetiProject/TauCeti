/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.TwistedDual
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Transpose

import TauCeti.LinearAlgebra.Submodule.Vanishing

/-!
# The contravariant dual of a module over a specialized integral form

Let `U_R` be the specialization of Lusztig's integral form over a commutative
`ℤ[v, v⁻¹]`-algebra `R`, and let `M` be a left `U_R`-module. The linear forms on `M` are a left
`U_R`-module by `(u φ)(m) = φ(τ(u) m)`, where `τ` is the anti-involution of `U_R` that exchanges the
`Eᵢ^(n)` and the `Fᵢ^(n)` and fixes the torus. This is the contravariant dual of `M`. In contrast to
the dual formed with the antipode, it needs no Hopf algebra structure on `U_R`.

For a family of submodules `M_μ` of `M` this file also defines the submodules of the contravariant
dual of the linear forms that vanish on `M_λ` for every `λ ≠ μ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ContravariantDual`: the contravariant dual, which is
  `TauCeti.GradedModuleCat.TwistedDual` for the anti-involution `τ`.
* `TauCeti.QuantizedEnvelopingAlgebra.contravariantDualPiece`: the linear forms that vanish on `M_λ`
  for every `λ ≠ μ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.contravariantDualPiece_piece_eq`: if `M` is graded by the
  `M_μ`, then the piece at `μ` is the piece of degree `-μ` of the graded dual
  `TauCeti.InternalGrading.dualPiece`.
* `TauCeti.QuantizedEnvelopingAlgebra.smul_eq_smul_of_mem_contravariantDualPiece`: if the `M_λ` span
  `M`, and `τ(u)` preserves them and acts on `M_μ` by the scalar `c`, then `u` acts by `c` on the
  piece at `μ`.

## Provenance

The proof of `smul_eq_smul_of_mem_contravariantDualPiece` follows the one for the dual formed with
the antipode on Tau Ceti main, `TauCeti.BialgebraModule.smul_eq_smul_of_mem_map_dual_piece`. The two
share the lemma `Submodule.comp_eq_smul_of_iSup_eq_top`.

## References

* H. H. Andersen, C. Stroppel, D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21--59, arXiv:1503.00224, Section 2A, for the duality `D` of
  finite-dimensional type-1 modules. There the anti-automorphism is the composite of the antipode
  with the automorphism that exchanges `Eᵢ` and `Fᵢ`. It differs from `τ` by signs and by factors in
  the torus.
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

variable {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M]

variable (D) in
/-- The linear forms in the contravariant dual that vanish on `M_λ` for every `λ ≠ μ`. -/
def contravariantDualPiece (w : X → Submodule R M) (μ : X) :
    Submodule R (ContravariantDual D R M) :=
  (⨆ (ν : X) (_ : ν ≠ μ), w ν).dualAnnihilator.comap
    (GradedModuleCat.TwistedDual.toDual (specializedTranspose D R).toAlgHom M).toLinearMap

/-- A linear form is in the piece at `μ` if it vanishes on `M_λ` for every `λ ≠ μ`. -/
@[simp]
theorem mem_contravariantDualPiece {w : X → Submodule R M} {μ : X}
    {φ : ContravariantDual D R M} :
    φ ∈ contravariantDualPiece D w μ ↔ ∀ ν ≠ μ, ∀ m ∈ w ν, φ m = 0 := by
  simp only [contravariantDualPiece, Submodule.mem_comap, Submodule.dualAnnihilator_iSup_eq,
    Submodule.mem_iInf, Submodule.mem_dualAnnihilator, LinearEquiv.coe_toLinearMap,
    GradedModuleCat.TwistedDual.toDual_apply]

variable (D) in
/-- For a graded module, the piece at `μ` of the contravariant dual is the piece of degree `-μ` of
the graded dual. -/
theorem contravariantDualPiece_piece_eq [DecidableEq X] (G : InternalGrading R M X) (μ : X) :
    contravariantDualPiece D G.piece μ =
    (G.dualPiece (-μ)).comap
      (GradedModuleCat.TwistedDual.toDual (specializedTranspose D R).toAlgHom M).toLinearMap := by
  ext φ
  simp only [mem_contravariantDualPiece, Submodule.mem_comap, InternalGrading.mem_dualPiece_iff,
    neg_neg, LinearEquiv.coe_toLinearMap, GradedModuleCat.TwistedDual.toDual_apply]
  exact ⟨fun h ν m hm hν => h ν hν m hm, fun h ν hν m hm => h ν m hm hν⟩

/-- Let the submodules `M_λ` span `M`, and let `τ(u) = u'`. If `u'` acts on `M_μ` by the scalar `c`
and maps `M_λ` into itself for every `λ ≠ μ`, then `u` acts by `c` on the linear forms in the
contravariant dual that vanish on `M_λ` for every `λ ≠ μ`. -/
theorem smul_eq_smul_of_mem_contravariantDualPiece [Module (IntegralFormBaseChange D R) M]
    [IsScalarTower R (IntegralFormBaseChange D R) M] {w : X → Submodule R M} (hw : ⨆ ν, w ν = ⊤)
    {u u' : IntegralFormBaseChange D R} (hu : specializedTranspose D R u = op u') {μ : X} {c : R}
    (hc : ∀ m ∈ w μ, u' • m = c • m) (hp : ∀ ν ≠ μ, ∀ m ∈ w ν, u' • m ∈ w ν)
    {φ : ContravariantDual D R M} (hφ : φ ∈ contravariantDualPiece D w μ) : u • φ = c • φ := by
  have h := Submodule.comp_eq_smul_of_iSup_eq_top (T := Algebra.lsmul R R M u')
    (φ := GradedModuleCat.TwistedDual.toDual _ M φ) hw
    (by simpa using mem_contravariantDualPiece.1 hφ) hc hp
  ext m
  simpa [hu] using LinearMap.congr_fun h m

end TauCeti.QuantizedEnvelopingAlgebra
