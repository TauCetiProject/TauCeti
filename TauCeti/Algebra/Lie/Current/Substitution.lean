/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Current.Topology

import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.RingTheory.LaurentSeries.Substitution.Lattice

/-!
# Coordinate changes on formal currents

A formal coordinate `φ = a X + ⋯` over a commutative ring `R` acts on `R⸨X⸩ ⊗[R] L` by
substituting `φ` in the scalar series. This is a continuous Lie automorphism, preserves every order
submodule, and preserves the residue cocycle of every invariant symmetric form. Thus the cocycle
defining an affine central extension is independent of the formal parameter, and twisting a
projective action of the currents by a coordinate change keeps its commutator relations
(`TauCeti.CurrentAlgebra.comp_substLieEquiv_mul_sub_mul_eq_add_smul`,
`TauCeti.CurrentAlgebra.comp_substLieEquiv_mul_sub_mul`).

The construction uses Mathlib's `LieAlgebra.ExtendScalars.map` and the Laurent-series
substitution equivalence. Coordinates multiply by composition of parameters, so the
induced automorphisms reverse products: substitution by `φ * ψ` first substitutes `φ`
and then `ψ`. The inverse is substitution by the inverse coordinate.

No finiteness assumption on `L` is needed.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the
  coordinate-invariant residue cocycle of current algebras.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open Topology

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

-- Use the same coefficientwise scalar action as the current-algebra tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- Substitution by a formal coordinate, as a Lie automorphism of formal currents. -/
def substLieEquiv (φ : FormalCoordinate R) : currentAlgebra R L ≃ₗ⁅R⁆ currentAlgebra R L :=
  -- The substitution automorphism for the coefficientwise algebra instance used by currents.
  let e := LaurentSeries.substAlgEquivRestrictScalars R φ
  { _root_.LieAlgebra.ExtendScalars.map e.toAlgHom
      (LieHom.id : L →ₗ⁅R⁆ L),
    TensorProduct.congr e.toLinearEquiv
      (LinearEquiv.refl R L) with }

/-- Coordinate changes substitute in the scalar factor of a pure tensor. -/
@[simp]
theorem substLieEquiv_tmul (φ : FormalCoordinate R) (f : R⸨X⸩) (x : L) :
    substLieEquiv (L := L) φ (f ⊗ₜ x) = LaurentSeries.substAlgEquiv φ f ⊗ₜ x :=
  congrArg (· ⊗ₜ x) (LaurentSeries.substAlgEquivRestrictScalars_apply R φ f)

/-- Substitution in currents is the map `σ_φ ⊗ 1` on `R⸨X⸩ ⊗[R] L`. -/
theorem substLieEquiv_apply (φ : FormalCoordinate R) (u : currentAlgebra R L) :
    substLieEquiv φ u =
      (LaurentSeries.substAlgEquivRestrictScalars R φ).toAlgHom.toLinearMap.rTensor L u := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Substitution reverses composition of formal parameters. -/
theorem substLieEquiv_mul_apply (φ ψ : FormalCoordinate R) (u : currentAlgebra R L) :
    substLieEquiv (φ * ψ) u = substLieEquiv ψ (substLieEquiv φ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp [LaurentSeries.substAlgEquiv_mul, AlgEquiv.mul_apply]
  | add u v hu hv => simp [hu, hv]

@[simp]
theorem substLieEquiv_one (u : currentAlgebra R L) :
    substLieEquiv (1 : FormalCoordinate R) u = u := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp
  | add u v hu hv => simp [hu, hv]

/-- The inverse coordinate induces the inverse current automorphism. -/
@[simp]
theorem substLieEquiv_symm (φ : FormalCoordinate R) :
    (substLieEquiv (L := L) φ).symm = substLieEquiv φ⁻¹ := by
  apply LieEquiv.ext
  intro u
  apply (substLieEquiv φ).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [LieEquiv.apply_symm_apply, ← substLieEquiv_mul_apply, inv_mul_cancel, substLieEquiv_one]

/-- Coordinate changes preserve every lower order bound. -/
theorem substLieEquiv_mem_orderSubmodule (φ : FormalCoordinate R) {N : ℤ}
    {u : currentAlgebra R L} (hu : u ∈ orderSubmodule R L N) :
    substLieEquiv φ u ∈ orderSubmodule R L N := by
  rw [orderSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [substLieEquiv_tmul]
    apply tmul_mem_orderSubmodule
    rwa [← LaurentSeries.mem_lattice_iff_le_orderTop (R := R),
      LaurentSeries.substAlgEquiv_mem_lattice_iff, LaurentSeries.mem_lattice_iff_le_orderTop]
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul a u _ hu => simpa only [map_smul] using (orderSubmodule R L N).smul_mem a hu

/-- Membership in each order submodule is invariant under coordinate changes. -/
@[simp]
theorem substLieEquiv_mem_orderSubmodule_iff (φ : FormalCoordinate R) (N : ℤ)
    (u : currentAlgebra R L) :
    substLieEquiv φ u ∈ orderSubmodule R L N ↔ u ∈ orderSubmodule R L N := by
  refine ⟨fun hu ↦ ?_, substLieEquiv_mem_orderSubmodule φ⟩
  have h := substLieEquiv_mem_orderSubmodule φ⁻¹ hu
  rwa [← substLieEquiv_symm, LieEquiv.symm_apply_apply] at h

/-- Coordinate changes are continuous in the order topology. -/
theorem continuous_substLieEquiv (φ : FormalCoordinate R) :
    Continuous (substLieEquiv (L := L) φ) :=
  continuous_of_exists_forall_map_mem_orderSubmodule _ ⟨0, fun _ _ hu ↦ by simpa using hu⟩

/-- The residue pairing on formal currents is invariant under coordinate changes, for every
bilinear form on the coefficient Lie algebra. -/
@[simp]
theorem residuePairing_substLieEquiv (φ : FormalCoordinate R) (Φ : LinearMap.BilinForm R L)
    (u v : currentAlgebra R L) :
    residuePairing R L Φ (substLieEquiv φ u) (substLieEquiv φ v) =
      residuePairing R L Φ u v := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    induction v using TensorProduct.inductionOn with
    | tmul g y =>
      rw [substLieEquiv_tmul, substLieEquiv_tmul, residuePairing_tmul, residuePairing_tmul,
        _root_.LaurentSeries.residuePairing_substAlgEquiv]
    | add v w hv hw => simp only [map_add, hv, hw]
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]

/-- Let `σ` be a linear map from the currents to a ring whose commutators are given by the bracket
and the residue pairing of `Φ` times an element `Z`. Then its twist by a change of coordinate has
the same property, with the same `Z`, since the residue pairing is invariant. The ring need not be
associative. -/
theorem comp_substLieEquiv_mul_sub_mul_eq_add_smul (φ : FormalCoordinate R) {A : Type*}
    [NonUnitalNonAssocRing A] [Module R A] {σ : currentAlgebra R L →ₗ[R] A}
    {Φ : LinearMap.BilinForm R L} {Z : A}
    (hσ : ∀ u v, σ u * σ v - σ v * σ u = σ ⁅u, v⁆ + residuePairing R L Φ u v • Z)
    (u v : currentAlgebra R L) :
    (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) u *
        (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) v -
      (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) v *
        (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) u =
      (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) ⁅u, v⁆ + residuePairing R L Φ u v • Z := by
  have h := hσ (substLieEquiv φ u) (substLieEquiv φ v)
  rw [residuePairing_substLieEquiv, ← LieEquiv.map_lie] at h
  simpa using h

/-- Let `σ` be a linear map from the currents to an associative algebra which satisfies the
commutator relations of the affine Lie algebra of `Φ` at the central value `a`. Then its twist by a
change of coordinate satisfies the same relations, since the residue pairing is invariant. -/
theorem comp_substLieEquiv_mul_sub_mul (φ : FormalCoordinate R) {A : Type*} [Ring A] [Algebra R A]
    {σ : currentAlgebra R L →ₗ[R] A} {Φ : LinearMap.BilinForm R L} {a : R}
    (hσ : ∀ u v, σ u * σ v - σ v * σ u =
      σ ⁅u, v⁆ + algebraMap R A (a * residuePairing R L Φ u v))
    (u v : currentAlgebra R L) :
    (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) u *
        (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) v -
      (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) v *
        (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) u =
      (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) ⁅u, v⁆ +
        algebraMap R A (a * residuePairing R L Φ u v) := by
  have hZ (r : R) : algebraMap R A (a * r) = r • algebraMap R A a := by
    rw [mul_comm, map_mul, ← Algebra.smul_def]
  simp only [hZ] at hσ ⊢
  exact comp_substLieEquiv_mul_sub_mul_eq_add_smul φ hσ u v

/-- The `R⸨X⸩`-bilinear extension of a form on `L` commutes with substitution. -/
@[simp]
theorem baseChange_substLieEquiv (φ : FormalCoordinate R) (Φ : LinearMap.BilinForm R L)
    (u v : currentAlgebra R L) :
    LinearMap.BilinForm.baseChange R⸨X⸩ Φ (substLieEquiv φ u) (substLieEquiv φ v) =
      LaurentSeries.substAlgEquiv φ (LinearMap.BilinForm.baseChange R⸨X⸩ Φ u v) := by
  rw [substLieEquiv_apply, substLieEquiv_apply, LinearMap.BilinForm.baseChange_rTensor_rTensor,
    AlgEquiv.coe_toAlgHom, LaurentSeries.substAlgEquivRestrictScalars_apply]

/-- The residue product pairing `Res(f g dt) Φ(x, y)` pairs functions with differentials: it is
invariant under coordinate changes when one argument is pulled back as a differential, that is
multiplied by the derivative of the coordinate. -/
theorem residueProductPairing_derivative_smul_substLieEquiv (φ : FormalCoordinate R)
    (Φ : LinearMap.BilinForm R L) (u v : currentAlgebra R L) :
    residueProductPairing R L Φ
        (_root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) • substLieEquiv φ u)
        (substLieEquiv φ v) = residueProductPairing R L Φ u v := by
  rw [residueProductPairing_apply_eq_coeff_baseChange, map_smul, LinearMap.smul_apply,
    baseChange_substLieEquiv, residueProductPairing_apply_eq_coeff_baseChange, smul_eq_mul,
    mul_comm, LaurentSeries.coeff_neg_one_substAlgEquiv_mul_derivative]

end TauCeti.CurrentAlgebra
