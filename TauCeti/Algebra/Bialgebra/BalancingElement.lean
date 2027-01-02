/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.RMatrix

import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Central.TensorProduct

/-!
# Balancing elements of quasitriangular bialgebras

Let `H` be a bialgebra with an R-matrix `R`, and let `R₂₁ R` be the monodromy of `R`. A balancing
element of `R` is a central unit `v` of `H` such that `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`.

The inverse of a balancing element satisfies `Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)`. The monodromy `R₂₁ R`
acts on a tensor product of two modules as the double braiding defined by `R`, so this is the
balancing axiom `θ_{M ⊗ N} = β_{N,M} ∘ β_{M,N} ∘ (θ_M ⊗ θ_N)` of a twist `θ` on a braided category,
for `θ` the action of `v⁻¹`. The element `v` is central so that this action commutes with the
action of `H`. Note that it is the action of `v⁻¹` which satisfies the balancing axiom; the action
of `v` does not in general.

The counit condition `ε(v) = 1`, which is often part of the definition, follows from the others.
A balancing element is group-like exactly when the monodromy is `1`, and then the balancing
elements are the central group-like units.

## Main definitions

* `TauCeti.RMatrix.BalancingElement`: the balancing elements of an R-matrix.
* `TauCeti.RMatrix.BalancingElement.ofIsGroupLikeElem`: a central group-like unit, as a balancing
  element of an R-matrix with monodromy `1`.
* `TauCeti.RMatrix.BalancingElement.map`: the image of a balancing element under a surjective
  bialgebra morphism.

## Main statements

* `TauCeti.RMatrix.BalancingElement.counit_v`: `ε(v) = 1`.
* `TauCeti.RMatrix.comul_inv_eq_monodromy_mul_tmul_iff`: for a unit `v`, the identity
  `Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)` is equivalent to `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`.
* `TauCeti.RMatrix.BalancingElement.comul_v_inv`: `Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)`.
* `TauCeti.RMatrix.BalancingElement.isGroupLikeElem_v_iff`: `v` is group-like if and only if
  `R₂₁ R = 1`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Section XIV.6.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 8.10 and 8.11.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.RMatrix

variable {k H H' : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring H']
  [Bialgebra k H']

/-- For a unit `v` of a bialgebra `H` with an R-matrix `R`, the identity
`Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)` is equivalent to `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`. -/
theorem comul_inv_eq_monodromy_mul_tmul_iff (r : RMatrix k H) (v : Hˣ) :
    Coalgebra.comul (R := k) (↑v⁻¹ : H) =
        (r.monodromy : H ⊗[k] H) * ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H)) ↔
      Coalgebra.comul (R := k) (v : H) = ((v : H) ⊗ₜ[k] (v : H)) * ↑r.monodromy⁻¹ := by
  -- In each direction, both sides are inverse to the comultiplication in the hypothesis.
  constructor <;> intro h
  · refine left_inv_eq_right_inv (a := Coalgebra.comul (R := k) (↑v⁻¹ : H)) ?_ ?_
    · rw [← Bialgebra.comul_mul, Units.mul_inv, Bialgebra.comul_one]
    · rw [h, mul_assoc, ← mul_assoc (_ ⊗ₜ[k] _), Algebra.TensorProduct.tmul_mul_tmul,
        Units.inv_mul, ← Algebra.TensorProduct.one_def, one_mul, Units.mul_inv]
  · refine left_inv_eq_right_inv (a := Coalgebra.comul (R := k) (v : H)) ?_ ?_
    · rw [← Bialgebra.comul_mul, Units.inv_mul, Bialgebra.comul_one]
    · rw [h, mul_assoc, Units.inv_mul_cancel_left, Algebra.TensorProduct.tmul_mul_tmul,
        Units.mul_inv, Algebra.TensorProduct.one_def]

/-- A balancing element of an R-matrix `R` of a bialgebra `H`: a central unit `v` of `H` with
`Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`, where `R₂₁ R` is the monodromy of `R`. -/
@[ext]
structure BalancingElement (r : RMatrix k H) where
  /-- The balancing element, a unit of `H`. -/
  v : Hˣ
  /-- The balancing element is central. -/
  v_mem_center : (v : H) ∈ Set.center H
  /-- `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`. -/
  comul_v : Coalgebra.comul (R := k) (v : H) = ((v : H) ⊗ₜ[k] (v : H)) * ↑r.monodromy⁻¹

namespace BalancingElement

variable {r : RMatrix k H} (b : r.BalancingElement)

/-- `Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`: the two factors in `comul_v` can be exchanged, since `v ⊗ v` is
central in `H ⊗ H`. -/
theorem comul_v_eq_monodromy_inv_mul :
    Coalgebra.comul (R := k) (b.v : H) = ↑r.monodromy⁻¹ * ((b.v : H) ⊗ₜ[k] (b.v : H)) := by
  have hv : (b.v : H) ∈ Subalgebra.center k H :=
    Subalgebra.mem_center_iff.2 (Semigroup.mem_center_iff.1 b.v_mem_center)
  rw [b.comul_v]
  exact (Subalgebra.mem_center_iff.1 (Algebra.TensorProduct.tmul_mem_center hv hv) _).symm

/-- The comultiplication of the inverse of a balancing element is
`Δ(v⁻¹) = (R₂₁ R) (v⁻¹ ⊗ v⁻¹)`. -/
theorem comul_v_inv :
    Coalgebra.comul (R := k) (↑b.v⁻¹ : H) =
      (r.monodromy : H ⊗[k] H) * ((↑b.v⁻¹ : H) ⊗ₜ[k] (↑b.v⁻¹ : H)) :=
  (r.comul_inv_eq_monodromy_mul_tmul_iff b.v).2 b.comul_v

/-- The counit sends a balancing element to `1`. -/
@[simp]
theorem counit_v : Coalgebra.counit (R := k) (b.v : H) = 1 := by
  -- Apply `ε ⊗ id` to `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`, which gives `v = ε(v) • v`. Then cancel the unit
  -- `v` and apply `ε`.
  have h := congrArg (fun z : H ⊗[k] H => Coalgebra.counit (R := k)
    (Bialgebra.TensorProduct.projectRight (R := k) z * ↑b.v⁻¹)) b.comul_v
  simpa [coe_monodromy_inv] using h.symm

/-- The counit sends the inverse of a balancing element to `1`. -/
@[simp]
theorem counit_v_inv : Coalgebra.counit (R := k) (↑b.v⁻¹ : H) = 1 := by
  simpa using (Bialgebra.counit_mul (R := k) (↑b.v⁻¹ : H) (b.v : H)).symm

/-- A balancing element is group-like if and only if the monodromy `R₂₁ R` is `1`. -/
@[simp]
theorem isGroupLikeElem_v_iff : IsGroupLikeElem k (b.v : H) ↔ r.monodromy = 1 := by
  refine ⟨fun h => ?_, fun h => ⟨b.counit_v, by simpa [h] using b.comul_v⟩⟩
  -- Cancel `Δ(v) = v ⊗ v`, a unit of `H ⊗ H`, in `Δ(v) = Δ(v) (R₂₁ R)⁻¹`.
  have hv : IsUnit (Coalgebra.comul (R := k) (b.v : H)) := by
    rw [← Bialgebra.comulAlgHom_apply]
    exact b.v.isUnit.map (Bialgebra.comulAlgHom k H)
  have h₁ := b.comul_v
  rw [← h.comul_eq_tmul_self] at h₁
  exact inv_eq_one.1 (Units.val_eq_one.1 (hv.mul_eq_left.1 h₁.symm))

/-- A central group-like unit is a balancing element of an R-matrix whose monodromy `R₂₁ R` is
`1`. In particular `1` is a balancing element of such an R-matrix. -/
def ofIsGroupLikeElem (hr : r.monodromy = 1) (v : Hˣ) (hc : (v : H) ∈ Set.center H)
    (hv : IsGroupLikeElem k (v : H)) : r.BalancingElement where
  v := v
  v_mem_center := hc
  comul_v := by rw [hr, inv_one, Units.val_one, mul_one, hv.comul_eq_tmul_self]

/-- The balancing element defined by a central group-like unit `v` is `v`. -/
@[simp]
theorem ofIsGroupLikeElem_v (hr : r.monodromy = 1) (v : Hˣ) (hc : (v : H) ∈ Set.center H)
    (hv : IsGroupLikeElem k (v : H)) : (ofIsGroupLikeElem hr v hc hv).v = v :=
  (rfl)

/-- The image of a balancing element under a surjective bialgebra morphism `f`, as a balancing
element of the R-matrix `(f ⊗ f) R`. -/
def map (f : H →ₐc[k] H') (hf : Function.Surjective f) : (r.map f hf).BalancingElement where
  v := Units.map (f : H →* H') b.v
  v_mem_center := by
    rw [Units.coe_map, MonoidHom.coe_ofClass]
    exact Set.image_center_subset hf (Set.mem_image_of_mem f b.v_mem_center)
  comul_v := by
    have h := congrArg (Algebra.TensorProduct.map (f : H →ₐ[k] H') (f : H →ₐ[k] H')) b.comul_v
    rw [← Bialgebra.comulAlgHom_apply, ← BialgHom.comulAlgHom_apply_map, map_mul,
      Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply] at h
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, coe_map_monodromy_inv,
      BialgHom.coe_toAlgHom] using h

/-- The image of a balancing element `v` under a surjective bialgebra morphism `f` is `f v`. -/
@[simp]
theorem map_v (f : H →ₐc[k] H') (hf : Function.Surjective f) :
    (b.map f hf).v = Units.map (f : H →* H') b.v :=
  (rfl)

end BalancingElement

end TauCeti.RMatrix
