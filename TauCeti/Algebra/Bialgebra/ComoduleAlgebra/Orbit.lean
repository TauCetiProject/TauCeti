/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation

/-!
# The orbit map of a point of a comodule algebra

Let `H` be a commutative bialgebra over `R`, and let `A` be a right `H`-comodule algebra. A point
`q : A → R` has an orbit map `A → H`, `a ↦ ∑ q (a₀) • a₁`. It is the translate of `q` by the
universal point of `H` for the action `AlgHom.pointAct`, and it is a matrix coefficient of the
comodule `A`.

## Main definitions

* `TauCeti.ComoduleAlgebra.orbitAlgHom`: the orbit map `A → H` of a point `A → R`.

## Main results

* `TauCeti.ComoduleAlgebra.comp_orbitAlgHom`: the value of the orbit map at a point of `G`.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_apply`: the orbit map is a matrix coefficient.
* `TauCeti.ComoduleAlgebra.counitAlgHom_comp_orbitAlgHom`: the value of the orbit map at the unit
  point is the given point.
* `TauCeti.ComoduleAlgebra.ker_orbitAlgHom_le_ker`: a function that vanishes on the orbit vanishes
  at the given point.
* `TauCeti.ComoduleAlgebra.coact_orbitAlgHom`: the orbit map is equivariant.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_apply_of_mem_coinvariants`: the orbit map is constant on
  coinvariants.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_comp_of_coact_eq`: naturality of the orbit map for
  equivariant maps.
* `TauCeti.ComoduleAlgebra.apply_eq_of_ker_orbitAlgHom_le`: a coinvariant takes the same value at a
  point `p` and at every point at which the kernel of the orbit map of `p` vanishes.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_pointAct_antipodeAlgHom`: translation by the inverse of the
  universal point takes the orbit map back to the given point.
* `AlgHom.toLinearMap_baseChange_comp_endOfPoint_eq_iff`: a point of `G` fixes the point `q` if and
  only if it fixes the linear form of `q`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

variable {R A : Type*} (H : Type*) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The **orbit map** of a point `q : A → R` of a comodule algebra: the algebra map `A → H` with
`a ↦ ∑ q (a₀) • a₁`. It is the translate of `q`, as a point with values in `H`, by the universal
point `id : H → H`. For commutative `A` and `H`, it is the morphism `g ↦ q · g` from `G = Spec H` to
`X = Spec A` on functions. -/
noncomputable def orbitAlgHom (q : A →ₐ[R] R) : A →ₐ[R] H :=
  ((Algebra.ofId R H).comp q).pointAct (toConv (.id R H))

variable {H}

theorem orbitAlgHom_def (q : A →ₐ[R] R) :
    orbitAlgHom H q = ((Algebra.ofId R H).comp q).pointAct (toConv (.id R H)) :=
  (rfl)

/-- **The value of the orbit map at a point** `φ` of `G` with values in `S` is the translate of `q`
by `φ`. -/
theorem comp_orbitAlgHom {S : Type*} [CommSemiring S] [Algebra R S] (φ : H →ₐ[R] S)
    (q : A →ₐ[R] R) :
    φ.comp (orbitAlgHom H q) = ((Algebra.ofId R S).comp q).pointAct (toConv φ) := by
  rw [orbitAlgHom_def, AlgHom.comp_pointAct, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    ← AlgHom.comp_assoc, Algebra.comp_ofId]

/-- The orbit map is the matrix coefficient of the linear form `q`. -/
theorem orbitAlgHom_apply (q : A →ₐ[R] R) (a : A) :
    orbitAlgHom H q a = Comodule.matrixCoefficient (R := R) (C := H) q.toLinearMap a := by
  rw [orbitAlgHom_def, AlgHom.pointAct_apply, Comodule.matrixCoefficient_def]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h => simp [Algebra.ofId_apply, Algebra.smul_def]

/-- The value of the orbit map of `q` at the unit point of `G` is `q`. -/
@[simp]
theorem counitAlgHom_comp_orbitAlgHom (q : A →ₐ[R] R) :
    (Bialgebra.counitAlgHom R H).comp (orbitAlgHom H q) = q := by
  ext a
  rw [AlgHom.comp_apply, orbitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    Comodule.counit_matrixCoefficient, AlgHom.toLinearMap_apply]

/-- A function on `Spec A` that vanishes on the orbit of `q` vanishes at `q`. -/
theorem ker_orbitAlgHom_le_ker (q : A →ₐ[R] R) :
    RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (q : A →+* R) := fun a ha ↦ by
  have ha' : orbitAlgHom H q a = 0 := RingHom.mem_ker.mp ha
  have h := DFunLike.congr_fun (counitAlgHom_comp_orbitAlgHom (H := H) q) a
  rw [AlgHom.comp_apply, ha', map_zero] at h
  exact RingHom.mem_ker.mpr h.symm

/-- **The orbit map is equivariant** for right translation on `H`. -/
theorem coact_orbitAlgHom (q : A →ₐ[R] R) (a : A) :
    coact (R := R) (C := H) (orbitAlgHom H q a) =
      Algebra.TensorProduct.map (orbitAlgHom H q) (.id R H) (coact (R := R) (C := H) a) :=
  AlgHom.coact_apply_of_toLinearMap_eq _ (f := Comodule.matrixCoefficientHom (C := H) q.toLinearMap)
    (LinearMap.ext fun b ↦
      (Comodule.matrixCoefficientHom_apply _ b).trans (orbitAlgHom_apply q b).symm) a

/-- The orbit map of `q` sends a coinvariant `a` to the constant `q a`. -/
theorem orbitAlgHom_apply_of_mem_coinvariants (q : A →ₐ[R] R) {a : A}
    (ha : a ∈ coinvariants R H A) : orbitAlgHom H q a = algebraMap R H (q a) := by
  rw [orbitAlgHom_apply, Comodule.matrixCoefficient_def, mem_coinvariants.1 ha]
  simp [Algebra.algebraMap_eq_smul_one]

/-- **The orbit map is natural in the scheme.** An equivariant map takes the orbit map of a point to
the orbit map of its image. -/
theorem orbitAlgHom_comp_of_coact_eq {B : Type*} [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
    {f : A →ₐ[R] B} (hf : ∀ a, coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (.id R H) (coact (R := R) (C := H) a)) (q : B →ₐ[R] R) :
    (orbitAlgHom H q).comp f = orbitAlgHom H (q.comp f) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, orbitAlgHom_def, orbitAlgHom_def, AlgHom.pointAct_apply,
    AlgHom.pointAct_apply, hf]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h => simp

/-- If every function in the kernel of the orbit map of `p` vanishes at `q`, then every coinvariant
takes the same value at `p` and at `q`. Over a field the hypothesis says that `q` lies in the
closure of the orbit of `p`. If `R` is not reduced, it is stronger. -/
theorem apply_eq_of_ker_orbitAlgHom_le {R A H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
    [Ring A] [Algebra R A] [ComoduleAlgebra R H A] {p q : A →ₐ[R] R}
    (h : RingHom.ker (orbitAlgHom H p : A →+* H) ≤ RingHom.ker (q : A →+* R)) {a : A}
    (ha : a ∈ coinvariants R H A) : p a = q a := by
  have hm : a - algebraMap R A (p a) ∈ RingHom.ker (orbitAlgHom H p : A →+* H) := by
    simp [RingHom.mem_ker, orbitAlgHom_apply_of_mem_coinvariants p ha]
  have hq := h hm
  rwa [RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
    sub_eq_zero, eq_comm] at hq

/-- A point `g` of `G` with values in `S` fixes the scalar extension of the linear form of `q` if
and only if it fixes the point of `Spec A` with values in `S` that `q` gives. -/
theorem _root_.AlgHom.toLinearMap_baseChange_comp_endOfPoint_eq_iff {S : Type*} [CommSemiring S]
    [Algebra R S] (q : A →ₐ[R] R) (g : H →ₐ[R] S) :
    q.toLinearMap.baseChange S ∘ₗ Comodule.endOfPoint A g = q.toLinearMap.baseChange S ↔
      ((Algebra.ofId R S).comp q).pointAct (toConv g) = (Algebra.ofId R S).comp q := by
  let e := TensorProduct.AlgebraTensorModule.rid R S S
  have h₁ (a : A) : e (q.toLinearMap.baseChange S (1 ⊗ₜ a)) = (Algebra.ofId R S).comp q a := by
    simp [e, Algebra.ofId_apply, Algebra.smul_def]
  have h₂ (a : A) : e (q.toLinearMap.baseChange S (Comodule.endOfPoint A g (1 ⊗ₜ a))) =
      ((Algebra.ofId R S).comp q).pointAct (toConv g) a := by
    rw [← comp_orbitAlgHom, AlgHom.comp_apply, orbitAlgHom_apply,
      ← Comodule.baseChange_endOfPoint_one_tmul]
    -- `Module.Dual.baseChange` is by definition the scalar extension followed by `S ⊗ R ≃ S`.
    rfl
  refine ⟨fun h ↦ AlgHom.ext fun a ↦ ?_, fun h ↦ LinearMap.ext_one_tmul fun a ↦ e.injective ?_⟩
  · rw [← h₁, ← h₂, ← LinearMap.comp_apply, h]
  · exact (h₂ a).trans ((AlgHom.congr_fun h a).trans (h₁ a).symm)

/-- **The antipode cancels the orbit map**: `∑ (orbit map of a₀) * S a₁ = q a`. On points it says
that `(q · g) · g⁻¹ = q`. -/
theorem orbitAlgHom_pointAct_antipodeAlgHom {H : Type*} [CommSemiring H] [HopfAlgebra R H]
    [ComoduleAlgebra R H A] (q : A →ₐ[R] R) :
    (orbitAlgHom H q).pointAct (toConv (HopfAlgebra.antipodeAlgHom R H)) =
      (Algebra.ofId R H).comp q := by
  rw [orbitAlgHom_def, ← AlgHom.pointAct_mul, AlgHom.id_antipode_cancel, AlgHom.pointAct_one]

end TauCeti.ComoduleAlgebra
