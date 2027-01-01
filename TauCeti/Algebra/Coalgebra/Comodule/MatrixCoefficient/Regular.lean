/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.RegularSubcomodule
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Matrix coefficients of the regular comodule

This file records that the regular right comodule has enough matrix coefficients to recover
the whole coalgebra, and likewise that the coefficients of its restriction to a subcoalgebra
recover that subcoalgebra. The key coefficient is the counit: for the regular comodule, the
matrix coefficient attached to `Coalgebra.counit` and a vector `c` is exactly `c`.
Over a commutative semiring, tensors of finite-comodule matrix coefficients determine linear
maps on the tensor product of two projective coalgebras.

This is a small prerequisite for the faithful-representation criterion, where faithfulness is
detected by whether the matrix coefficients, together with their antipode images, generate the
coordinate Hopf algebra. It proves that the regular representation satisfies that
generated-coefficient condition.

## Main declarations

* `TauCeti.Comodule.regular_matrixCoefficientSet_eq_univ`: every element of a coalgebra is a
  matrix coefficient of the regular comodule.
* `TauCeti.Comodule.regular_matrixCoefficientSubmodule_eq_top`: regular coefficients span the
  whole coalgebra.
* `TauCeti.Comodule.regular_matrixCoefficientSubalgebra_eq_top`: for a bialgebra or algebra
  coalgebra, regular coefficients generate the whole algebra.
* `TauCeti.Comodule.matrixCoefficient_mem_of_comul_mem_range_lTensor`: over a field, the matrix
  coefficients of an element of a left coideal, in a subcomodule of the regular comodule, are in the
  left coideal.
* `TauCeti.Subcomodule.toSubmodule_le_matrixCoefficientSubmodule`: a subcomodule of the
  regular comodule is contained in the coefficient space of the comodule it carries.
* `TauCeti.Subcoalgebra.le_matrixCoefficientSubalgebra_toRegularSubcomodule`: a subcoalgebra is
  contained in the coefficient algebra of its restricted regular comodule.
* `TauCeti.Subcoalgebra.matrixCoefficientSubmodule_toRegularSubcomodule`: over a field, a
  subcoalgebra is exactly the coefficient space of its restricted regular comodule.

## References

This is the standard observation that the regular comodule's coefficient space is the whole
coalgebra; see Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct
open TensorProduct

namespace TauCeti

namespace Comodule

universe u v w

variable {R : Type u} {C : Type v}
variable [CommSemiring R]

section Coalgebra

variable [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Pairing a vector in a regular subcomodule with the restricted counit recovers its
underlying element of the coalgebra. -/
@[simp]
theorem matrixCoefficient_counit_comp_subtype [Module.Flat R C]
    (N : Subcomodule R C C) (n : N) :
    matrixCoefficient (R := R) (C := C)
      ((Coalgebra.counit (R := R) (A := C)).comp (SMulMemClass.subtype N)) n = n := by
  rw [← Subcomodule.subtype_toLinearMap, matrixCoefficient_counit_comp, Subcomodule.subtype_apply]

/-- Every element of a coalgebra is a matrix coefficient of the regular comodule.

The element `c` is obtained by pairing `c` with the counit functional. -/
theorem mem_regular_matrixCoefficientSet (c : C) :
    c ∈ matrixCoefficientSet (R := R) (C := C) (M := C) := by
  rw [mem_matrixCoefficientSet_iff]
  exact ⟨Coalgebra.counit (R := R) (A := C), c, matrixCoefficient_counit_self (R := R) c⟩

/-- The matrix coefficient set of the regular comodule is the whole coalgebra. -/
@[simp]
theorem regular_matrixCoefficientSet_eq_univ :
    matrixCoefficientSet (R := R) (C := C) (M := C) = Set.univ := by
  ext c
  exact ⟨fun _ => Set.mem_univ c, fun _ => mem_regular_matrixCoefficientSet (R := R) (C := C) c⟩

/-- A submodule contains all regular-comodule matrix coefficients iff it is top. -/
theorem regular_matrixCoefficientSubmodule_le_iff_eq_top {P : Submodule R C} :
    matrixCoefficientSubmodule (R := R) (C := C) (M := C) ≤ P ↔ P = ⊤ := by
  constructor
  · intro hP
    rw [eq_top_iff]
    intro c _
    rw [← matrixCoefficient_counit_self (R := R) c]
    exact hP (matrixCoefficient_mem_submodule (R := R) (C := C)
      (Coalgebra.counit (R := R) (A := C)) c)
  · intro hP
    rw [hP]
    exact le_top

/-- The regular comodule's matrix coefficients span the whole coalgebra. -/
@[simp]
theorem regular_matrixCoefficientSubmodule_eq_top :
    matrixCoefficientSubmodule (R := R) (C := C) (M := C) = ⊤ := by
  rw [matrixCoefficientSubmodule, regular_matrixCoefficientSet_eq_univ]
  exact Submodule.span_univ

/-- Every element of the bundled regular comodule's coalgebra is a matrix coefficient. -/
theorem mem_regularObj_matrixCoefficientSet (c : ComoduleCat.regular R C) :
    c ∈ matrixCoefficientSet (R := R) (C := C) (M := ComoduleCat.regular R C) :=
  mem_regular_matrixCoefficientSet (R := R) (C := C) c

/-- The bundled regular comodule's matrix coefficient set is the whole coalgebra. -/
theorem regularObj_matrixCoefficientSet_eq_univ :
    matrixCoefficientSet (R := R) (C := C) (M := ComoduleCat.regular R C) = Set.univ :=
  regular_matrixCoefficientSet_eq_univ (R := R) (C := C)

/-- The bundled regular comodule's matrix coefficients span the whole coalgebra. -/
theorem regularObj_matrixCoefficientSubmodule_eq_top :
    matrixCoefficientSubmodule (R := R) (C := C) (M := ComoduleCat.regular R C) = ⊤ :=
  regular_matrixCoefficientSubmodule_eq_top (R := R) (C := C)

end Coalgebra

section TensorProduct

variable {k : Type u} [CommSemiring k]

-- Bundling the induced subcomodule preserves its coaction, so the regular counit formula applies.
private theorem matrixCoefficient_fgRegular_counit {A : Type*}
    [AddCommMonoid A] [Module k A] [Coalgebra k A] [Module.Flat k A]
    (S : Subcomodule k A A) [Module.Finite k S] (s : S) :
    matrixCoefficient (C := A) (M := FGComoduleCat.of (R := k) (C := A) S)
      ((Coalgebra.counit (R := k) (A := A)).comp (SMulMemClass.subtype S)) s = s := by
  simpa only [matrixCoefficient_def, FGComoduleCat.of_coact] using
    (matrixCoefficient_counit_comp_subtype S s)

/-- Linear maps on a tensor product of projective coalgebras over a commutative semiring are
determined by their values on tensors of matrix coefficients of finitely generated comodules. -/
theorem tensorProduct_linearMap_ext_matrixCoefficient
    {B : Type v} {C : Type w}
    [AddCommMonoid B] [Module k B] [Coalgebra k B] [Module.Projective k B]
    [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Projective k C]
    {P : Type*} [AddCommMonoid P] [Module k P]
    {F G : B ⊗[k] C →ₗ[k] P}
    (hFG : ∀ (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C)
      (φ : Module.Dual k M) (ψ : Module.Dual k N) (m : M) (n : N),
      F (matrixCoefficient (C := B) φ m ⊗ₜ[k] matrixCoefficient (C := C) ψ n) =
      G (matrixCoefficient (C := B) φ m ⊗ₜ[k] matrixCoefficient (C := C) ψ n)) : F = G := by
  ext b c
  obtain ⟨S, hS, hb⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := B) b
  obtain ⟨T, hT, hc⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) c
  let : Module.Finite k S := hS
  let : Module.Finite k T := hT
  have h := hFG (FGComoduleCat.of (R := k) (C := B) S)
    (FGComoduleCat.of (R := k) (C := C) T)
    ((Coalgebra.counit (R := k) (A := B)).comp (SMulMemClass.subtype S))
    ((Coalgebra.counit (R := k) (A := C)).comp (SMulMemClass.subtype T)) ⟨b, hb⟩ ⟨c, hc⟩
  simpa only [matrixCoefficient_fgRegular_counit, AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.restrictScalars_apply] using h

end TensorProduct

section Algebra

variable [Semiring C] [Algebra R C] [Coalgebra R C]

/-- A subalgebra contains all regular-comodule matrix coefficients iff it is top. -/
theorem regular_matrixCoefficientSubalgebra_le_iff_eq_top {S : Subalgebra R C} :
    matrixCoefficientSubalgebra (R := R) (C := C) (M := C) ≤ S ↔ S = ⊤ := by
  constructor
  · intro hS
    rw [eq_top_iff]
    intro c _
    rw [← matrixCoefficient_counit_self (R := R) c]
    exact hS (matrixCoefficient_mem_subalgebra
      (R := R) (C := C) (M := C) (Coalgebra.counit (R := R) (A := C)) c)
  · intro hS
    rw [hS]
    exact le_top

/-- The regular comodule's matrix coefficients generate the whole ambient algebra. -/
@[simp]
theorem regular_matrixCoefficientSubalgebra_eq_top :
    matrixCoefficientSubalgebra (R := R) (C := C) (M := C) = ⊤ :=
  matrixCoefficientSubalgebra_eq_top_of_submodule_eq_top
    (regular_matrixCoefficientSubmodule_eq_top (R := R) (C := C))

/-- The bundled regular comodule's matrix coefficients generate the whole ambient algebra. -/
theorem regularObj_matrixCoefficientSubalgebra_eq_top :
    matrixCoefficientSubalgebra (R := R) (C := C) (M := ComoduleCat.regular R C) = ⊤ :=
  regular_matrixCoefficientSubalgebra_eq_top (R := R) (C := C)

end Algebra

section Field

variable {K : Type u} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- If a subspace `P` of a coalgebra `C` is a left coideal, that is `Δ(P) ⊆ C ⊗ P`, then the matrix
coefficients of an element of `P`, in a subcomodule of the regular comodule, are in `P`. -/
theorem matrixCoefficient_mem_of_comul_mem_range_lTensor {P : Submodule K C}
    (hP : ∀ c ∈ P, Coalgebra.comul (R := K) c ∈ LinearMap.range (P.subtype.lTensor C))
    {M : Subcomodule K C C} (φ : Module.Dual K M) {m : M} (hm : (m : C) ∈ P) :
    matrixCoefficient (R := K) (C := C) φ m ∈ P := by
  -- Extend `φ` to a functional `ψ` on `C`, so that the coefficient is computed by `Δ` itself.
  obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (Subcomodule.subtype M).toLinearMap) (Subcomodule.subtype_injective M) φ
  obtain ⟨t, ht⟩ := hP _ hm
  rw [LinearMap.dualMap_apply', ← matrixCoefficient_map, matrixCoefficient_def, instSelf_coact,
    Subcomodule.subtype_apply, ← ht, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor,
    LinearMap.id_comp]
  -- The contraction of `t` in the left factor is an element of `P`.
  have h := LinearMap.congr_fun (CoassocSimps.lid_comp_map ψ P.subtype) t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  rw [h]
  exact Submodule.coe_mem _

end Field

end Comodule

namespace Subcomodule

variable {R : Type u} {C : Type v}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]

/-- A subcomodule of the regular comodule, that is a right coideal, is contained in the space of
matrix coefficients of the comodule it carries: each of its elements `c` is the coefficient of
`c` against the restricted counit. -/
theorem toSubmodule_le_matrixCoefficientSubmodule (S : Subcomodule R C C) :
    S.toSubmodule ≤ Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := S) := by
  intro c hc
  have h := Comodule.matrixCoefficient_mem_submodule (R := R) (C := C) (M := S)
    (Coalgebra.counit ∘ₗ SMulMemClass.subtype S) ⟨c, hc⟩
  rwa [Comodule.matrixCoefficient_counit_comp_subtype] at h

end Subcomodule

namespace Subcoalgebra

variable {R : Type u} {C : Type v}
variable [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C] [Module.Flat R C]

/-- A subcoalgebra lies in the algebra generated by the matrix coefficients of its restricted
regular comodule. -/
theorem le_matrixCoefficientSubalgebra_toRegularSubcomodule (D : Subcoalgebra R C) :
    D.toSubmodule ≤
      (Comodule.matrixCoefficientSubalgebra
        (R := R) (C := C) (M := D.toRegularSubcomodule)).toSubmodule :=
  -- The right-coideal case, followed by the inclusion of coefficient space in coefficient algebra.
  D.toRegularSubcomodule.toSubmodule_le_matrixCoefficientSubmodule.trans <|
    Comodule.matrixCoefficientSubmodule_le (R := R) (C := C)
      fun φ m ↦ Comodule.matrixCoefficient_mem_subalgebra (R := R) (C := C) φ m

end Subcoalgebra

namespace Subcoalgebra

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- **A subcoalgebra is the coefficient space of its regular comodule.** The matrix coefficients
of a subcoalgebra `D`, viewed as a subcomodule of the regular comodule, span exactly `D`: the
coefficient `(φ ⊗ id) Δ(d)` of `d ∈ D` lies in `D` because `Δ(d)` lies in `D ⊗ D`. -/
@[simp]
theorem matrixCoefficientSubmodule_toRegularSubcomodule (D : Subcoalgebra K C) :
    Comodule.matrixCoefficientSubmodule (R := K) (C := C) (M := D.toRegularSubcomodule) =
      D.toSubmodule := by
  refine le_antisymm (Comodule.matrixCoefficientSubmodule_le fun φ d ↦ ?_)
    D.toRegularSubcomodule.toSubmodule_le_matrixCoefficientSubmodule
  refine Comodule.matrixCoefficient_mem_of_comul_mem_range_lTensor (fun c hc ↦ ?_) φ d.property
  have h := D.comul_mem hc
  rw [← LinearMap.lTensor_comp_rTensor] at h
  exact LinearMap.range_comp_le_range _ _ h

end Subcoalgebra

end TauCeti
