/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability
public import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The support property of weak pre-stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map to an
additive commutative group `Λ`. Write `Λ_ℝ = ℝ ⊗[ℤ] Λ` and, for a weak pre-stability condition `σ`
with central charge `Z : Λ →+ ℂ`, write `Z_ℝ = Z.toIntLinearMap.liftBaseChange ℝ : Λ_ℝ →ₗ[ℝ] ℂ` for
the real-linear extension of `Z`. The weak pre-stability condition `σ` has the *support property*
with respect to a quadratic form `Q` on `Λ_ℝ` (BLMNPS, §14.1, after Lemma 14.8, as in
Definition 12.2) when `Q` is negative definite on the kernel of `Z_ℝ` and `Q (1 ⊗ v[E]) ≥ 0` for
every object `E` of every slice, those of central charge zero included. A *weak stability
condition* is a weak pre-stability condition with the support property for some quadratic form.

Since the objects of central charge zero count, the support property forces their classes to
vanish: for such an object `E` of a slice, `1 ⊗ v[E]` lies in the kernel of `Z_ℝ`, where `Q` is
negative on nonzero vectors, and `Q (1 ⊗ v[E]) ≥ 0`, so `1 ⊗ v[E] = 0`. For `Λ` torsion-free,
for instance free, `x ↦ 1 ⊗ x` is injective, so `v[E] = 0` for every object `E` of the zero-charge
part `A⁰(σ)` (BLMNPS, Remark 14.9; Bayer–Macrì–Stellari, Appendix B, footnote 4). For general `Λ`
the kernel of `x ↦ 1 ⊗ x` is the torsion of `Λ`, so `v[E]` has finite order and need not vanish.

For `Λ_ℝ` finite-dimensional, the support property for some quadratic form is equivalent to its
norm form, as for pre-stability conditions: for a norm on `Λ_ℝ`, given as `x ↦ ‖L x‖` for an
injective linear map `L` into a normed space, there is `K > 0` with `‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|`
for every object `E` of every slice. This is `LinearMap.exists_negDef_on_ker_and_nonneg_iff` for
`Z_ℝ` and the set of the classes of the objects of the slices.

If `σ` has the support property with respect to `Q` and `Λ` is finitely generated, the classes
`v[E]` of the objects `E` of the slices with `|Z(v[E])| ≤ m` form a finite set, for every real `m`
(BLMNPS, Remark 12.3): they have `Q (1 ⊗ v[E]) ≥ 0`, so this is
`TauCeti.finite_setOf_nonneg_and_norm_le`. The objects of central charge zero count, and contribute
only classes of finite order.

A pre-stability condition has the support property with respect to `Q` exactly when it has it as a
weak pre-stability condition. So the stability conditions are the weak stability conditions whose
zero-charge part contains only zero objects
(`TauCeti.StabilityCondition.equivWeakStabilityCondition`).

## Main definitions

* `TauCeti.WeakPreStabilityCondition.SupportProperty σ Q`: the support property of `σ` with respect
  to the quadratic form `Q`.
* `TauCeti.WeakStabilityCondition v`: the weak stability conditions with respect to `v`.
* `TauCeti.StabilityCondition.toWeakStabilityCondition`,
  `TauCeti.WeakStabilityCondition.toStabilityCondition`: a stability condition as a weak one, and
  a weak stability condition with `A⁰(σ) = 0` as a stability condition.

## Main results

* `TauCeti.WeakPreStabilityCondition.SupportProperty.one_tmul_eq_zero_of_mem_of_map_eq_zero`: an
  object `E` of a slice with central charge zero has `1 ⊗ v[E] = 0` in `Λ_ℝ`.
* `TauCeti.WeakStabilityCondition.one_tmul_eq_zero_of_zeroCharge`,
  `TauCeti.WeakStabilityCondition.isOfFinAddOrder_map_of_of_zeroCharge`,
  `TauCeti.WeakStabilityCondition.map_of_eq_zero_of_zeroCharge`: the classes of the objects of
  `A⁰(σ)` vanish in `Λ_ℝ`, have finite order in `Λ`, and vanish in `Λ` when `Λ` is flat over `ℤ`,
  that is torsion-free.
* `TauCeti.WeakStabilityCondition.finite_image_setOf_mem_norm_Z_le`: for `Λ` finitely generated and
  every real `m`, the classes of the objects of the slices with `|Z(v[E])| ≤ m` form a finite set.
* `TauCeti.WeakPreStabilityCondition.exists_supportProperty_iff_exists_norm_le`: the support
  property in its norm form.
* `TauCeti.PreStabilityCondition.supportProperty_toWeakPreStabilityCondition_iff`,
  `TauCeti.WeakPreStabilityCondition.supportProperty_toPreStabilityCondition_iff`: the support
  property does not depend on whether a pre-stability condition is read as a weak one.
* `TauCeti.StabilityCondition.equivWeakStabilityCondition`: the stability conditions are the weak
  stability conditions with `A⁰(σ) = 0`.

## Implementation notes

The support property is a structure with two fields, `σ.Z ∈ negDefKernelCharges Q` and the
nonnegativity of `Q` on the classes of the objects of the slices, exactly as
`TauCeti.PreStabilityCondition.SupportProperty`: the two have the same fields, there for a
pre-stability condition and here for a weak one. The vanishing in `Λ` assumes `Module.Flat ℤ Λ`,
which makes `x ↦ 1 ⊗ x` injective (`Module.Flat.tensorProduct_mk_injective`). Over `ℤ` flatness is
torsion-freeness, and instance search derives it from `Module.Free ℤ Λ` and from
`Module.IsTorsionFree ℤ Λ`.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Definition 12.2, Remark 12.3,
  §14.1 after Lemma 14.8, and Remark 14.9.
* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A, Definitions A.2 and A.3
  and Lemma A.4, and Appendix B, footnote 4.
* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), Definition 2.3 and Lemma 2.4, for
  a support property on the quotient of `Λ` by the saturation of the subgroup generated by the
  classes of the objects of central charge zero.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Basic.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Support/` (MIT licence). Its
  `class_eq_zero_of_zeroCharge`, stated there for a weak stability function on a heart and the norm
  form of the support property, is followed by
  `TauCeti.WeakPreStabilityCondition.SupportProperty.one_tmul_eq_zero_of_mem_of_map_eq_zero`. In
  `Predicate/Finite.lean` of that folder, `HasSupportProperty.finite_classes`, stated for the
  points of a discrete subgroup in a set with the norm form of the support property, corresponds to
  `TauCeti.WeakStabilityCondition.finite_image_setOf_mem_norm_Z_le`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ]

namespace WeakPreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakPreStabilityCondition v)

/-- The support property of a weak pre-stability condition `σ` with respect to a quadratic form
`Q` on `ℝ ⊗[ℤ] Λ` (BLMNPS, §14.1, after Lemma 14.8, as in Definition 12.2): `Q` is negative
definite on the kernel of the real-linear extension `Z_ℝ` of the central charge, and
`Q (1 ⊗ v[E]) ≥ 0` for every object `E` of every slice of `σ`, those of central charge zero
included. -/
structure SupportProperty (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Prop where
  /-- `Q` is negative definite on the kernel of the real-linear extension of the central charge. -/
  Z_mem_negDefKernelCharges : σ.Z ∈ negDefKernelCharges Q
  /-- `Q` is nonnegative at the class of every object of every slice. -/
  nonneg_of_mem {φ : ℝ} {E : C} (hE : σ.slicing.P φ E) :
    0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))

variable {σ}

/-- The support property of `σ` with respect to `Q` in terms of the real-linear extension `Z_ℝ` of
the central charge: `Q x < 0` for every nonzero `x` with `Z_ℝ x = 0`, and `Q (1 ⊗ v[E]) ≥ 0` for
every object `E` of every slice. -/
theorem supportProperty_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    σ.SupportProperty Q ↔ (∀ x, σ.Z.toIntLinearMap.liftBaseChange ℝ x = 0 → x ≠ 0 → Q x < 0) ∧
      ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E → 0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E)) := by
  rw [← mem_negDefKernelCharges]
  exact ⟨fun h ↦ ⟨h.Z_mem_negDefKernelCharges, h.nonneg_of_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Objects of central charge zero have class zero in `ℝ ⊗[ℤ] Λ`** (BLMNPS, Remark 14.9). Under
the support property, an object `E` of a slice with `Z(v[E]) = 0` has `1 ⊗ v[E] = 0`. -/
theorem SupportProperty.one_tmul_eq_zero_of_mem_of_map_eq_zero {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)}
    (hQ : σ.SupportProperty Q) {φ : ℝ} {E : C} (hE : σ.slicing.P φ E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) = 0) : (1 : ℝ) ⊗ₜ[ℤ] v (TriangulatedK0.of E) = 0 := by
  by_contra h
  exact (hQ.nonneg_of_mem hE).not_gt <|
    mem_negDefKernelCharges.1 hQ.Z_mem_negDefKernelCharges _ (by simp [hZ]) h

/-- **The support property in its norm form** (Bayer–Macrì–Stellari, Definition A.2 and Lemma A.4;
compare Piyaratne–Toda, Lemma 2.4). Let `ℝ ⊗[ℤ] Λ` be finite-dimensional and let `L` be an
injective linear map from `ℝ ⊗[ℤ] Λ` into a normed space, so that `x ↦ ‖L x‖` is a norm on
`ℝ ⊗[ℤ] Λ`. Then a weak pre-stability condition `σ` has the support property with respect to some
quadratic form exactly when there is `K > 0` with `‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|` for every object
`E` of every slice of `σ`. -/
theorem exists_supportProperty_iff_exists_norm_le [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V} (hL : Function.Injective L) :
    (∃ Q, σ.SupportProperty Q) ↔ ∃ K, 0 < K ∧ ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E →
      ‖L ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))‖ ≤ K * ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  simpa [supportProperty_iff] using
    (σ.Z.toIntLinearMap.liftBaseChange ℝ).exists_negDef_on_ker_and_nonneg_iff hL
      {x | ∃ φ E, σ.slicing.P φ E ∧ (1 : ℝ) ⊗ₜ[ℤ] v (TriangulatedK0.of E) = x}

end WeakPreStabilityCondition

/-- A pre-stability condition has the support property with respect to `Q` as a weak pre-stability
condition exactly when it has it as a pre-stability condition. -/
@[simp]
theorem PreStabilityCondition.supportProperty_toWeakPreStabilityCondition_iff
    {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
    {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    σ.toWeakPreStabilityCondition.SupportProperty Q ↔ σ.SupportProperty Q := by
  simp [WeakPreStabilityCondition.supportProperty_iff, supportProperty_iff, realCharge_def]

/-- A weak pre-stability condition whose zero-charge part `A⁰(σ)` contains only zero objects has
the support property with respect to `Q` exactly when the pre-stability condition
`σ.toPreStabilityCondition h` has it. -/
@[simp]
theorem WeakPreStabilityCondition.supportProperty_toPreStabilityCondition_iff
    {v : TriangulatedK0.{w} C →+ Λ} {σ : WeakPreStabilityCondition v}
    (h : ∀ E, σ.zeroCharge E → IsZero E) {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    (σ.toPreStabilityCondition h).SupportProperty Q ↔ σ.SupportProperty Q := by
  rw [← PreStabilityCondition.supportProperty_toWeakPreStabilityCondition_iff,
    σ.toPreStabilityCondition_toWeakPreStabilityCondition]

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A weak stability condition with respect to the class map `v : K₀(C) →+ Λ` (BLMNPS, §14.1, after
Lemma 14.8): a weak pre-stability condition with the support property with respect to some
quadratic form on `ℝ ⊗[ℤ] Λ`. -/
@[ext]
structure WeakStabilityCondition extends WeakPreStabilityCondition v where
  /-- The weak pre-stability condition has the support property with respect to some quadratic
  form. -/
  exists_supportProperty :
    ∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ), toWeakPreStabilityCondition.SupportProperty Q

namespace WeakStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakStabilityCondition v) {E : C}

/-- **The zero-charge part has class zero in `ℝ ⊗[ℤ] Λ`** (BLMNPS, Remark 14.9): every object `E`
of the zero-charge part `A⁰(σ)` of a weak stability condition has `1 ⊗ v[E] = 0`. -/
theorem one_tmul_eq_zero_of_zeroCharge (hE : σ.zeroCharge E) :
    (1 : ℝ) ⊗ₜ[ℤ] v (TriangulatedK0.of E) = 0 :=
  σ.exists_supportProperty.elim fun _ hQ ↦
    hQ.one_tmul_eq_zero_of_mem_of_map_eq_zero (σ.zeroCharge_def.1 hE).1 (σ.zeroCharge_def.1 hE).2

/-- Every object `E` of the zero-charge part `A⁰(σ)` of a weak stability condition has a class
`v[E]` of finite order in `Λ`. -/
theorem isOfFinAddOrder_map_of_of_zeroCharge (hE : σ.zeroCharge E) :
    IsOfFinAddOrder (v (TriangulatedK0.of E)) :=
  one_tmul_eq_zero_iff_isOfFinAddOrder.1 (σ.one_tmul_eq_zero_of_zeroCharge hE)

/-- **The zero-charge part has class zero** (BLMNPS, Remark 14.9): for `Λ` flat over `ℤ`, that is
torsion-free, for instance free, every object `E` of the zero-charge part `A⁰(σ)` of a weak
stability condition has `v[E] = 0`. -/
theorem map_of_eq_zero_of_zeroCharge [Module.Flat ℤ Λ] (hE : σ.zeroCharge E) :
    v (TriangulatedK0.of E) = 0 :=
  Module.Flat.tensorProduct_mk_injective ℤ Λ ℝ
    (by simpa using σ.one_tmul_eq_zero_of_zeroCharge hE)

/-- **Finiteness of the classes of semistable objects** (BLMNPS, Remark 12.3). For a weak stability
condition `σ` with `Λ` finitely generated and every real `m`, the classes `v[E]` of the objects `E`
of the slices with `|Z(v[E])| ≤ m`, those of central charge zero included, form a finite set. -/
theorem finite_image_setOf_mem_norm_Z_le [Module.Finite ℤ Λ] (m : ℝ) :
    ((fun E : C ↦ v (TriangulatedK0.of E)) ''
      {E | (∃ φ, σ.slicing.P φ E) ∧ ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ m}).Finite := by
  obtain ⟨Q, hQ⟩ := σ.exists_supportProperty
  refine (finite_setOf_nonneg_and_norm_le hQ.Z_mem_negDefKernelCharges m).subset ?_
  rintro _ ⟨E, ⟨⟨_, hE⟩, hm⟩, rfl⟩
  exact ⟨hQ.nonneg_of_mem hE, hm⟩

/-- A weak stability condition whose zero-charge part `A⁰(σ)` contains only zero objects is a
stability condition. -/
def toStabilityCondition (h : ∀ E, σ.zeroCharge E → IsZero E) : StabilityCondition v where
  toPreStabilityCondition := σ.toWeakPreStabilityCondition.toPreStabilityCondition h
  exists_supportProperty := σ.exists_supportProperty.imp fun _ hQ ↦
    (σ.supportProperty_toPreStabilityCondition_iff h).2 hQ

/-- The pre-stability condition of `σ.toStabilityCondition h` is
`σ.toWeakPreStabilityCondition.toPreStabilityCondition h`. -/
@[simp]
lemma toStabilityCondition_toPreStabilityCondition (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toStabilityCondition h).toPreStabilityCondition =
      σ.toWeakPreStabilityCondition.toPreStabilityCondition h :=
  (rfl)

end WeakStabilityCondition

namespace StabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : StabilityCondition v)

/-- A stability condition is a weak stability condition. -/
def toWeakStabilityCondition : WeakStabilityCondition v where
  toWeakPreStabilityCondition := σ.toPreStabilityCondition.toWeakPreStabilityCondition
  exists_supportProperty := σ.exists_supportProperty.imp fun _ hQ ↦
    (σ.supportProperty_toWeakPreStabilityCondition_iff).2 hQ

/-- The weak pre-stability condition of `σ.toWeakStabilityCondition` is
`σ.toPreStabilityCondition.toWeakPreStabilityCondition`. -/
@[simp]
lemma toWeakStabilityCondition_toWeakPreStabilityCondition :
    σ.toWeakStabilityCondition.toWeakPreStabilityCondition =
      σ.toPreStabilityCondition.toWeakPreStabilityCondition :=
  (rfl)

/-- Reading a stability condition as a weak one and back gives the same stability condition. -/
@[simp]
lemma toWeakStabilityCondition_toStabilityCondition
    (h : ∀ E, σ.toWeakStabilityCondition.zeroCharge E → IsZero E) :
    σ.toWeakStabilityCondition.toStabilityCondition h = σ := by
  ext <;> simp

end StabilityCondition

/-- Reading a weak stability condition with `A⁰(σ) = 0` as a stability condition and back gives the
same weak stability condition. -/
@[simp]
lemma WeakStabilityCondition.toStabilityCondition_toWeakStabilityCondition
    {v : TriangulatedK0.{w} C →+ Λ} (σ : WeakStabilityCondition v)
    (h : ∀ E, σ.zeroCharge E → IsZero E) :
    (σ.toStabilityCondition h).toWeakStabilityCondition = σ := by
  ext <;> simp

namespace StabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : StabilityCondition v)

variable (v) in
/-- **Stability conditions are the weak stability conditions with `A⁰ = 0`.** A stability
condition is a weak one whose zero-charge part contains only zero objects, and a weak stability
condition whose zero-charge part contains only zero objects is a stability condition. -/
def equivWeakStabilityCondition :
    StabilityCondition v ≃
      {τ : WeakStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E} where
  toFun σ := ⟨σ.toWeakStabilityCondition, fun _ hE ↦ σ.isZero_of_zeroCharge <| by
    rwa [toWeakStabilityCondition_toWeakPreStabilityCondition] at hE⟩
  invFun τ := τ.val.toStabilityCondition τ.property
  left_inv σ := σ.toWeakStabilityCondition_toStabilityCondition _
  right_inv τ := Subtype.ext (τ.val.toStabilityCondition_toWeakStabilityCondition _)

/-- `equivWeakStabilityCondition` sends `σ` to `σ.toWeakStabilityCondition`. -/
@[simp]
lemma equivWeakStabilityCondition_apply_coe :
    (equivWeakStabilityCondition v σ : WeakStabilityCondition v) = σ.toWeakStabilityCondition :=
  (rfl)

/-- The inverse of `equivWeakStabilityCondition` sends `τ` to `τ.toStabilityCondition`. -/
@[simp]
lemma equivWeakStabilityCondition_symm_apply
    (τ : {τ : WeakStabilityCondition v // ∀ E, τ.zeroCharge E → IsZero E}) :
    (equivWeakStabilityCondition v).symm τ = τ.val.toStabilityCondition τ.property :=
  (rfl)

end StabilityCondition

end TauCeti
