/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.LeftRegular
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Form.Map
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors.ComplementProj
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LocallyHomogeneous
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Equations of the Clifford group and of the general spin group

Let `q` be a quadratic form on `R^n`, with Clifford algebra `C(q)`. For a commutative `R`-algebra
`A`, let `q_A = QuadraticForm.baseChangeForm q A`, so that `A ⊗[R] C(q) ≃ C(q_A)`
(`CliffordAlgebra.baseChangeFormEquiv`). This file writes the groups of units `GPin(q_A)`
(`CliffordAlgebra.cliffordGroup`) and `GSpin(q_A)` (`CliffordAlgebra.specialCliffordGroup`) as the
vanishing loci of equations in the coordinates of the unit and of its inverse, the same equations
for every `A`:

* `α(g) ι(eₖ) g⁻¹` and `α(g⁻¹) ι(eₖ) g` lie in `ι(A^n)`, for the coordinate vectors `eₖ`. As
  `ι(R^n)` is a direct summand of `C(q)`, the projection onto a complement
  (`CliffordAlgebra.vectorComplementProj`) turns this into the vanishing of coordinates;
* for `GSpin`, the odd part of `g` vanishes;
* for `GPin`, the products of the coordinates of the even part of `g` with those of its odd part
  vanish: by `CliffordAlgebra.isLocallyHomogeneous_units_iff` this is local homogeneity of the unit
  `g`.

No condition is imposed on `q`.

## Main declarations

* `TauCeti.CliffordGroup.unitsSubgroup`, `TauCeti.CliffordGroup.specialUnitsSubgroup`: the groups
  `GPin(q_A)` and `GSpin(q_A)` as subgroups of the units of `A ⊗[R] C(q)`, identified with
  `CliffordAlgebra.cliffordGroup` and `CliffordAlgebra.specialCliffordGroup` by
  `TauCeti.CliffordGroup.unitsSubgroupEquiv` and
  `TauCeti.CliffordGroup.specialUnitsSubgroupEquiv`.
* `TauCeti.CliffordGroup.equations`, `TauCeti.CliffordGroup.specialEquations`: their equations
  among the left multiplications by units, over the coordinate Hopf algebra of `GL(C(q))`, listed by
  `TauCeti.CliffordGroup.equations_def` and `TauCeti.CliffordGroup.specialEquations_def`. Both
  sets are finite (`TauCeti.CliffordGroup.finite_equations`,
  `TauCeti.CliffordGroup.finite_specialEquations`).
* `TauCeti.CliffordGroup.cutsOut_equations`, `TauCeti.CliffordGroup.cutsOut_specialEquations`: the
  equations cut out these subgroups over every commutative `R`-algebra.
-/

public section

open CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm)
open scoped TensorProduct

namespace TauCeti.CliffordGroup

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} (q : QuadraticForm R (Fin n → R))

/-! ### The groups as units of the scalar extension -/

section Subgroups

variable (A : Type w) [CommRing A] [Algebra R A]

/-- The identification of the units of `A ⊗[R] C(q)` with those of `C(q_A)`. -/
noncomputable def unitsEquiv :
    (A ⊗[R] CliffordAlgebra q)ˣ ≃* (CliffordAlgebra (baseChangeForm q A))ˣ :=
  Units.mapEquiv (baseChangeFormEquiv q A).toMulEquiv

variable {q A} in
/-- `unitsEquiv` applies `CliffordAlgebra.baseChangeFormEquiv`. -/
@[simp]
theorem coe_unitsEquiv (x : (A ⊗[R] CliffordAlgebra q)ˣ) :
    (unitsEquiv q A x : CliffordAlgebra (baseChangeForm q A)) =
      baseChangeFormEquiv q A (x : A ⊗[R] CliffordAlgebra q) := by
  simp [unitsEquiv]

variable {q A} in
/-- The inverse of `unitsEquiv` applies the inverse of `CliffordAlgebra.baseChangeFormEquiv`. -/
@[simp]
theorem coe_unitsEquiv_symm (y : (CliffordAlgebra (baseChangeForm q A))ˣ) :
    ((unitsEquiv q A).symm y : A ⊗[R] CliffordAlgebra q) =
      (baseChangeFormEquiv q A).symm (y : CliffordAlgebra (baseChangeForm q A)) := by
  simp [unitsEquiv]

variable {q A} in
/-- Under `CliffordGroup.unitsEquiv`, the map `φ ⊗ C(q)` on units is `baseChangeFormMap q φ`. -/
theorem unitsEquiv_map_unitsEquiv_symm {B : Type w'} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (x : (CliffordAlgebra (baseChangeForm q A))ˣ) :
    unitsEquiv q B
        (Units.map (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) :
            A ⊗[R] CliffordAlgebra q →* B ⊗[R] CliffordAlgebra q) ((unitsEquiv q A).symm x)) =
      Units.map (baseChangeFormMap q φ : CliffordAlgebra (baseChangeForm q A) →*
        CliffordAlgebra (baseChangeForm q B)) x := by
  ext
  simp only [coe_unitsEquiv, Units.coe_map, MonoidHom.coe_ofClass, coe_unitsEquiv_symm,
    baseChangeFormMap_apply]

/-- The Clifford group `GPin(q_A)`, as a group of units of `A ⊗[R] C(q)`. -/
noncomputable def unitsSubgroup : Subgroup (A ⊗[R] CliffordAlgebra q)ˣ :=
  (cliffordGroup (baseChangeForm q A)).comap (unitsEquiv q A).toMonoidHom

/-- The general spin group `GSpin(q_A)`, as a group of units of `A ⊗[R] C(q)`. -/
noncomputable def specialUnitsSubgroup : Subgroup (A ⊗[R] CliffordAlgebra q)ˣ :=
  (specialCliffordGroup (baseChangeForm q A)).comap (unitsEquiv q A).toMonoidHom

variable {q A}

/-- Membership in `GPin(q_A)` as a group of units of `A ⊗[R] C(q)`. -/
@[simp]
theorem mem_unitsSubgroup_iff {x : (A ⊗[R] CliffordAlgebra q)ˣ} :
    x ∈ unitsSubgroup q A ↔ unitsEquiv q A x ∈ cliffordGroup (baseChangeForm q A) :=
  Iff.rfl

/-- Membership in `GSpin(q_A)` as a group of units of `A ⊗[R] C(q)`. -/
@[simp]
theorem mem_specialUnitsSubgroup_iff {x : (A ⊗[R] CliffordAlgebra q)ˣ} :
    x ∈ specialUnitsSubgroup q A ↔
      unitsEquiv q A x ∈ specialCliffordGroup (baseChangeForm q A) :=
  Iff.rfl

variable (q A)

private theorem map_unitsSubgroup :
    (unitsSubgroup q A).map
        (unitsEquiv q A : (A ⊗[R] CliffordAlgebra q)ˣ →* (CliffordAlgebra (baseChangeForm q A))ˣ) =
      cliffordGroup (baseChangeForm q A) :=
  Subgroup.map_comap_eq_self_of_surjective (unitsEquiv q A).surjective _

/-- `unitsSubgroup q A` is `GPin(q_A)`, through `unitsEquiv`. -/
noncomputable def unitsSubgroupEquiv :
    unitsSubgroup q A ≃* cliffordGroup (baseChangeForm q A) :=
  Subgroup.congrOfMapEq (unitsEquiv q A) (map_unitsSubgroup q A)

variable {q A} in
/-- `unitsSubgroupEquiv` is the restriction of `unitsEquiv`. -/
@[simp]
theorem coe_unitsSubgroupEquiv (x : unitsSubgroup q A) :
    (unitsSubgroupEquiv q A x : (CliffordAlgebra (baseChangeForm q A))ˣ) = unitsEquiv q A x := by
  rw [unitsSubgroupEquiv, Subgroup.coe_congrOfMapEq_apply]

private theorem map_specialUnitsSubgroup :
    (specialUnitsSubgroup q A).map
        (unitsEquiv q A : (A ⊗[R] CliffordAlgebra q)ˣ →* (CliffordAlgebra (baseChangeForm q A))ˣ) =
      specialCliffordGroup (baseChangeForm q A) :=
  Subgroup.map_comap_eq_self_of_surjective (unitsEquiv q A).surjective _

/-- `specialUnitsSubgroup q A` is `GSpin(q_A)`, through `unitsEquiv`. -/
noncomputable def specialUnitsSubgroupEquiv :
    specialUnitsSubgroup q A ≃* specialCliffordGroup (baseChangeForm q A) :=
  Subgroup.congrOfMapEq (unitsEquiv q A) (map_specialUnitsSubgroup q A)

variable {q A} in
/-- `specialUnitsSubgroupEquiv` is the restriction of `unitsEquiv`. -/
@[simp]
theorem coe_specialUnitsSubgroupEquiv (x : specialUnitsSubgroup q A) :
    (specialUnitsSubgroupEquiv q A x : (CliffordAlgebra (baseChangeForm q A))ˣ) =
      unitsEquiv q A x := by
  rw [specialUnitsSubgroupEquiv, Subgroup.coe_congrOfMapEq_apply]

/-- `GSpin(q_A)` lies in `GPin(q_A)`. -/
theorem specialUnitsSubgroup_le_unitsSubgroup : specialUnitsSubgroup q A ≤ unitsSubgroup q A :=
  Subgroup.comap_mono (specialCliffordGroup_le_cliffordGroup _)

end Subgroups

/-! ### The conditions over a fixed algebra -/

section Conditions

variable {q} {A : Type w} [CommRing A] [Algebra R A]

/-- The element `α(x) ι(eₖ) y` of `A ⊗[R] C(q)`, projected to a complement of the vectors. -/
private noncomputable def normalizerEquation (x y : A ⊗[R] CliffordAlgebra q) (k : Fin n) :
    A ⊗[R] CliffordAlgebra q :=
  (vectorComplementProj q).baseChange A
    ((involute (Q := q)).toLinearMap.baseChange A x * (1 ⊗ₜ[R] ι q (Pi.single k 1)) * y)

private theorem forall_normalizerEquation_eq_zero_iff (x y : A ⊗[R] CliffordAlgebra q) :
    (∀ k, normalizerEquation x y k = 0) ↔
      ∀ m, involute (baseChangeFormEquiv q A x) * ι (baseChangeForm q A) m *
        baseChangeFormEquiv q A y ∈ LinearMap.range (ι (baseChangeForm q A)) := by
  have hk (k : Fin n) : normalizerEquation x y k = 0 ↔
      involute (baseChangeFormEquiv q A x) * baseChangeHom q A (ι q (Pi.single k 1)) *
        baseChangeFormEquiv q A y ∈ LinearMap.range (ι (baseChangeForm q A)) := by
    rw [normalizerEquation, baseChange_vectorComplementProj_eq_zero_iff,
      ← baseChangeFormEquiv_mem_range_ι_iff,
      map_mul, map_mul, baseChangeFormEquiv_baseChange_involute, baseChangeFormEquiv_tmul, one_smul]
  constructor
  · intro h m
    rw [ι_eq_sum_smul_baseChangeHom, Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun k _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ ((hk k).mp (h k))
  · intro h k
    rw [hk, baseChangeHom_ι]
    exact h _

private theorem mem_vectorNormalizer_unitsEquiv_iff (x : (A ⊗[R] CliffordAlgebra q)ˣ) :
    unitsEquiv q A x ∈ vectorNormalizer (baseChangeForm q A) ↔
      (∀ k, normalizerEquation (x : A ⊗[R] CliffordAlgebra q) ↑x⁻¹ k = 0) ∧
        ∀ k, normalizerEquation ((x⁻¹ : (A ⊗[R] CliffordAlgebra q)ˣ) : A ⊗[R] CliffordAlgebra q)
          x k = 0 := by
  rw [forall_normalizerEquation_eq_zero_iff, forall_normalizerEquation_eq_zero_iff,
    mem_vectorNormalizer_iff, ← map_inv, coe_unitsEquiv, coe_unitsEquiv]

private theorem mem_even_unitsEquiv_iff (x : (A ⊗[R] CliffordAlgebra q)ˣ) :
    (unitsEquiv q A x : CliffordAlgebra (baseChangeForm q A)) ∈ even (baseChangeForm q A) ↔
      (GradedAlgebra.proj (evenOdd q) 1).baseChange A (x : A ⊗[R] CliffordAlgebra q) = 0 := by
  rw [mem_even_iff_proj_evenOdd_one_eq_zero, coe_unitsEquiv, proj_evenOdd_baseChangeFormEquiv,
    map_eq_zero_iff _ (baseChangeFormEquiv q A).injective]

/-- The odd part of `x`, multiplied by the `i`-th coordinate of its even part. -/
private noncomputable def homogeneousEquation (b : Module.Basis (Fin N) R (CliffordAlgebra q))
    (x : A ⊗[R] CliffordAlgebra q) (i : Fin N) : A ⊗[R] CliffordAlgebra q :=
  (Algebra.TensorProduct.basis A b).repr
      ((GradedAlgebra.proj (evenOdd q) 0).baseChange A x) i •
    (GradedAlgebra.proj (evenOdd q) 1).baseChange A x

private theorem isLocallyHomogeneous_unitsEquiv_iff
    (b : Module.Basis (Fin N) R (CliffordAlgebra q)) (x : (A ⊗[R] CliffordAlgebra q)ˣ) :
    IsLocallyHomogeneous (unitsEquiv q A x : CliffordAlgebra (baseChangeForm q A)) ↔
      ∀ i, homogeneousEquation b (x : A ⊗[R] CliffordAlgebra q) i = 0 := by
  set e := (Algebra.TensorProduct.basis A b).map (baseChangeFormEquiv q A).toLinearEquiv
  have hrepr (z : A ⊗[R] CliffordAlgebra q) (i : Fin N) :
      e.repr (baseChangeFormEquiv q A z) i = (Algebra.TensorProduct.basis A b).repr z i := by
    simp [e]
  rw [isLocallyHomogeneous_units_iff, coe_unitsEquiv, proj_evenOdd_baseChangeFormEquiv,
    proj_evenOdd_baseChangeFormEquiv]
  constructor
  · intro h i
    refine (baseChangeFormEquiv q A).injective ?_
    rw [homogeneousEquation, map_smul, map_zero, ← hrepr]
    exact h (e.coord i)
  · intro h f
    set z := (GradedAlgebra.proj (evenOdd q) 0).baseChange A (x : A ⊗[R] CliffordAlgebra q)
    rw [← e.sum_repr (baseChangeFormEquiv q A z), map_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hrepr, smul_eq_mul, mul_comm, mul_smul, ← map_smul]
    have hi := h i
    rw [homogeneousEquation] at hi
    rw [hi, map_zero, smul_zero]

end Conditions

/-! ### Naturality of the equations -/

section Naturality

variable {q} {A : Type w} {B : Type w'} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (φ : A →ₐ[R] B)

private theorem map_normalizerEquation (x y : A ⊗[R] CliffordAlgebra q) (k : Fin n) :
    Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) (normalizerEquation x y k) =
      normalizerEquation (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) x)
        (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) y) k := by
  simp only [normalizerEquation, Algebra.TensorProduct.map_baseChange_apply,
    map_mul (Algebra.TensorProduct.map _ _),
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

private theorem map_homogeneousEquation (b : Module.Basis (Fin N) R (CliffordAlgebra q))
    (x : A ⊗[R] CliffordAlgebra q) (i : Fin N) :
    Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) (homogeneousEquation b x i) =
      homogeneousEquation b
        (Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) x) i := by
  have hsmul (a : A) (z : A ⊗[R] CliffordAlgebra q) :
      Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) (a • z) =
        φ a • Algebra.TensorProduct.map φ (AlgHom.id R (CliffordAlgebra q)) z := by
    rw [Algebra.TensorProduct.map_apply_eq_map, Algebra.TensorProduct.map_apply_eq_map,
      AlgHom.tensorProduct_map_smul]
  rw [homogeneousEquation, hsmul, Algebra.TensorProduct.map_baseChange_apply,
    ← Algebra.TensorProduct.basis_repr_map, Algebra.TensorProduct.map_baseChange_apply,
    homogeneousEquation]

end Naturality

/-! ### The equations over the coordinate Hopf algebra of `GL(C(q))` -/

section Equations

variable {q} (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The equations of the vector normalizer, in the generic element `UnitGroup.genericElement b` and
the generic inverse `UnitGroup.genericInverse b`. -/
private noncomputable def normalizerEquations :
    Set (GeneralLinear.coordinateHopfAlgebra R N ⊗[R] CliffordAlgebra q) :=
  Set.range (normalizerEquation (UnitGroup.genericElement b) (UnitGroup.genericInverse b)) ∪
    Set.range (normalizerEquation (UnitGroup.genericInverse b) (UnitGroup.genericElement b))

/-- **The equations of the Clifford group** `GPin(q)` among the left multiplications by units of
`C(q)`, over the coordinate Hopf algebra of `GL(C(q))`. Let `u` be the generic element
`UnitGroup.genericElement b` and `v` the generic inverse `UnitGroup.genericInverse b`, which
specialize to `x` and `x⁻¹` at a point which is left multiplication by a unit `x`. The equations say
that `α(u) ι(eₖ) v` and `α(v) ι(eₖ) u` are vectors, for the coordinate vectors `eₖ`, and that the
coordinates of the even part of `u` annihilate its odd part. The equations of the left
multiplications by units are not included: `UnitGroup.unitsIdeal` adds them. -/
noncomputable def equations :
    Set (GeneralLinear.coordinateHopfAlgebra R N ⊗[R] CliffordAlgebra q) :=
  normalizerEquations b ∪ Set.range (homogeneousEquation b (UnitGroup.genericElement b))

/-- **The equations of the general spin group** `GSpin(q)` among the left multiplications by
units of `C(q)`, over the coordinate Hopf algebra of `GL(C(q))`. Let `u` be the generic element
`UnitGroup.genericElement b` and `v` the generic inverse `UnitGroup.genericInverse b`, which
specialize to `x` and `x⁻¹` at a point which is left multiplication by a unit `x`. The equations say
that `α(u) ι(eₖ) v` and `α(v) ι(eₖ) u` are vectors, for the coordinate vectors `eₖ`, and that the
odd part of `u` vanishes. The equations of the left multiplications by units are not included:
`UnitGroup.unitsIdeal` adds them. -/
noncomputable def specialEquations :
    Set (GeneralLinear.coordinateHopfAlgebra R N ⊗[R] CliffordAlgebra q) :=
  normalizerEquations b ∪
    {(GradedAlgebra.proj (evenOdd q) 1).baseChange _ (UnitGroup.genericElement b)}

/-- **The set `equations b`, explicitly**: with `u` the generic element, `v` the generic
inverse (the value at `1` of the inverse of the generic matrix), `π` the projection of `C(q)` onto a
complement of the vectors, and `u₀`, `u₁` the even and odd parts of `u`, they are `π(α(u) ι(eₖ) v)`
and `π(α(v) ι(eₖ) u)` for the coordinate vectors `eₖ`, and `c u₁` for the coordinates `c` of `u₀` in
the basis `b`. -/
theorem equations_def :
    equations b =
      Set.range (fun k : Fin n ↦ (vectorComplementProj q).baseChange _
        ((involute (Q := q)).toLinearMap.baseChange _ (UnitGroup.genericElement b) *
          (1 ⊗ₜ[R] ι q (Pi.single k 1)) * UnitGroup.genericInverse b)) ∪
      Set.range (fun k : Fin n ↦ (vectorComplementProj q).baseChange _
        ((involute (Q := q)).toLinearMap.baseChange _ (UnitGroup.genericInverse b) *
          (1 ⊗ₜ[R] ι q (Pi.single k 1)) * UnitGroup.genericElement b)) ∪
      Set.range fun i : Fin N ↦
        (Algebra.TensorProduct.basis _ b).repr
            ((GradedAlgebra.proj (evenOdd q) 0).baseChange _ (UnitGroup.genericElement b)) i •
          (GradedAlgebra.proj (evenOdd q) 1).baseChange _ (UnitGroup.genericElement b) := by
  simp only [equations, normalizerEquations, Set.range, normalizerEquation, homogeneousEquation]

/-- **The set `specialEquations b`, explicitly**: with `u` the generic element, `v` the generic
inverse (the value at `1` of the inverse of the generic matrix) and `π` the projection of `C(q)`
onto a complement of the vectors, they are `π(α(u) ι(eₖ) v)` and `π(α(v) ι(eₖ) u)` for the
coordinate vectors `eₖ`, and the odd part of `u`. -/
theorem specialEquations_def :
    specialEquations b =
      Set.range (fun k : Fin n ↦ (vectorComplementProj q).baseChange _
        ((involute (Q := q)).toLinearMap.baseChange _ (UnitGroup.genericElement b) *
          (1 ⊗ₜ[R] ι q (Pi.single k 1)) * UnitGroup.genericInverse b)) ∪
      Set.range (fun k : Fin n ↦ (vectorComplementProj q).baseChange _
        ((involute (Q := q)).toLinearMap.baseChange _ (UnitGroup.genericInverse b) *
          (1 ⊗ₜ[R] ι q (Pi.single k 1)) * UnitGroup.genericElement b)) ∪
      {(GradedAlgebra.proj (evenOdd q) 1).baseChange _ (UnitGroup.genericElement b)} := by
  simp only [specialEquations, normalizerEquations, Set.range, normalizerEquation]

/-- The set `equations b` of equations of `GPin(q)` among the left multiplications by units of
`C(q)` is finite. -/
theorem finite_equations : (equations b).Finite := by
  rw [equations_def]
  exact ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

/-- The set `specialEquations b` of equations of `GSpin(q)` among the left multiplications by units
of `C(q)` is finite. -/
theorem finite_specialEquations : (specialEquations b).Finite := by
  rw [specialEquations_def]
  exact ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)

variable (A : Type w) [CommRing A] [Algebra R A]

variable {A} in
private theorem forall_normalizerEquations_iff
    {p : GeneralLinear.coordinateHopfAlgebra R N →ₐ[R] A} {x : (A ⊗[R] CliffordAlgebra q)ˣ}
    (hx : unitsLeftMulMatrix (Algebra.TensorProduct.basis A b) x =
      GeneralLinear.pointsMulEquiv N (toConv p)) :
    (∀ t ∈ normalizerEquations b,
        Algebra.TensorProduct.map p (AlgHom.id R (CliffordAlgebra q)) t = 0) ↔
      unitsEquiv q A x ∈ vectorNormalizer (baseChangeForm q A) := by
  simp only [normalizerEquations, Set.forall_mem_union,
    Set.forall_mem_range, map_normalizerEquation, UnitGroup.map_genericElement b hx,
    UnitGroup.map_genericInverse b hx, mem_vectorNormalizer_unitsEquiv_iff]

/-- **The equations of the Clifford group cut out `GPin(q_A)`** over every commutative
`R`-algebra `A`. -/
theorem cutsOut_equations : UnitGroup.CutsOut b (equations b) (unitsSubgroup q A) := by
  rw [UnitGroup.cutsOut_iff]
  intro p x hx
  rw [mem_unitsSubgroup_iff, mem_cliffordGroup_iff, ← forall_normalizerEquations_iff b hx,
    isLocallyHomogeneous_unitsEquiv_iff b]
  simp only [equations, Set.forall_mem_union,
    Set.forall_mem_range, map_homogeneousEquation, UnitGroup.map_genericElement b hx]

/-- **The equations of the general spin group cut out `GSpin(q_A)`** over every commutative
`R`-algebra `A`. -/
theorem cutsOut_specialEquations :
    UnitGroup.CutsOut b (specialEquations b) (specialUnitsSubgroup q A) := by
  rw [UnitGroup.cutsOut_iff]
  intro p x hx
  rw [mem_specialUnitsSubgroup_iff, mem_specialCliffordGroup_iff,
    ← forall_normalizerEquations_iff b hx, mem_even_unitsEquiv_iff]
  simp only [specialEquations, Set.union_singleton, Set.forall_mem_insert,
    Algebra.TensorProduct.map_baseChange_apply,
    UnitGroup.map_genericElement b hx, and_comm]

end Equations

end TauCeti.CliffordGroup
