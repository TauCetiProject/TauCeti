/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Picard.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Generator

/-!
# The `𝔾_m`-equivariant Picard group of an affine scheme

Let `A` be a commutative comodule algebra over `R[ℤ] = R[T;T⁻¹]`, that is, an `R`-algebra with an
action of the multiplicative group `𝔾_m` on `Spec A`, or equivalently a `ℤ`-grading of `A` by its
weight submodules `Comodule.addWeightSpace R ℤ A`. This file computes the kernel of the forgetful
homomorphism `TauCeti.EquivariantPic.toPic` from the equivariant Picard group to `Pic A`: the
`𝔾_m`-linearisations of the trivial line bundle on `Spec A`, up to isomorphism.

The character `T ^ d` of `𝔾_m` twists `A` into the relative Hopf module in which the generator `1`
has weight `d`, the shift `A(-d)`. So `d ↦ [A(d)]`, the class of the twist by `T ^ (-d)`, is a
homomorphism `TauCeti.EquivariantPic.ofShiftClass` from the shift class group
`TauCeti.ShiftClassGroup (Comodule.addWeightSpace R ℤ A)`, and it is injective, because the twist
by `T ^ d` is trivial exactly when `d` is the degree of a homogeneous unit. Its image lies in the
kernel of `toPic`.

When `Spec A` is connected, the image is the whole kernel. If the underlying module of a relative
Hopf module `X` is free of rank one, its weight submodules carried to `A` form a grading of `A`
compatible with that of `A`; by `TauCeti.GradedAlgebra.exists_isUnit_mem_of_connected` it has a
homogeneous unit, which gives a generator of `X` of some weight `d`, so `X` is the twist by `T ^ d`.
In particular, when moreover `Pic A` is trivial, the equivariant Picard group is the shift class
group. For a graded algebra `(A, 𝒜)`, take the comodule algebra
`TauCeti.GradedAlgebra.comoduleAlgebra 𝒜`, whose weight submodules are the `𝒜 d`
(`TauCeti.GradedAlgebra.addWeightSpace_comoduleAlgebra`).

## Main results

* `TauCeti.RelativeHopfModuleCat.exists_bijective_smul_coact_eq_single`: on a connected spectrum,
  a relative Hopf module whose underlying module is free of rank one is free on a homogeneous
  generator.
* `TauCeti.EquivariantPic.ker_toPic_eq_range_ofGroupLike`: on a connected spectrum, the kernel of
  `toPic` is the image of the characters of `𝔾_m`.
* `TauCeti.EquivariantPic.ofShiftClass_injective`: distinct shift classes give distinct
  equivariant classes.
* `TauCeti.EquivariantPic.range_ofShiftClass`: on a connected spectrum, the shift classes give
  the whole kernel of `toPic`.
* `TauCeti.EquivariantPic.shiftClassGroupEquivKerToPic`: on a connected spectrum, the shift class
  group is isomorphic to the kernel of `toPic`.
* `TauCeti.EquivariantPic.shiftClassGroupEquiv`: on a connected spectrum with trivial Picard
  group, the shift class group is isomorphic to the equivariant Picard group.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994,
  Chapter 1, §3.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u

namespace TauCeti

open Comodule (coact addWeightSpace)
open MultiplicativeGroup (groupLikeT groupLikeT_zpow_val)

variable {R : Type u} [CommSemiring R] {A : Type w} [CommRing A] [Algebra R A]
  [ComoduleAlgebra R (AddMonoidAlgebra R ℤ) A]

namespace RelativeHopfModuleCat

/-- **Homogeneous generators on a connected spectrum.** Over a commutative ring with an action
of `𝔾_m` and connected prime spectrum, a relative Hopf module whose underlying module is free of
rank one has a generator of some weight `d`. -/
theorem exists_bijective_smul_coact_eq_single [PreconnectedSpace (PrimeSpectrum A)]
    {X : RelativeHopfModuleCat.{w} R (AddMonoidAlgebra R ℤ) A} (e : X ≃ₗ[A] A) :
    ∃ d : ℤ, ∃ x : X, Function.Bijective (fun a : A ↦ a • x) ∧
      coact (R := R) (C := AddMonoidAlgebra R ℤ) x = x ⊗ₜ[R] AddMonoidAlgebra.single d 1 := by
  let _ := (Comodule.isInternal_addWeightSpace R ℤ A).chooseDecomposition
  let _ := (Comodule.isInternal_addWeightSpace R ℤ X).chooseDecomposition
  -- The weight submodules of `X`, carried to `A` along `e`, form a compatible grading of `A`.
  let ℳ (n : ℤ) : Submodule R A :=
    (addWeightSpace R ℤ X n).comap (e.symm.toLinearMap.restrictScalars R)
  let _ : DirectSum.Decomposition ℳ :=
    (DirectSum.isInternal_comap (addWeightSpace R ℤ X) ℳ e.symm e.symm.injective
      (fun _ _ ↦ Iff.rfl) fun _ _ ↦ e.symm.surjective _).chooseDecomposition
  have : SetLike.GradedSMul (addWeightSpace R ℤ A) ℳ := ⟨fun {_ _ a m} ha hm ↦ by
    have h := SetLike.GradedSMul.smul_mem (B := addWeightSpace R ℤ X) ha (Submodule.mem_comap.1 hm)
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, ← map_smul] at h
    exact Submodule.mem_comap.2 h⟩
  obtain ⟨d, u, hu, hmem⟩ := GradedAlgebra.exists_isUnit_mem_of_connected (addWeightSpace R ℤ A) ℳ
  refine ⟨d, e.symm u, ?_, Comodule.mem_addWeightSpace.1 (Submodule.mem_comap.1 hmem)⟩
  have : (fun a : A ↦ a • e.symm u) = e.symm ∘ (· * u) :=
    funext fun a ↦ by rw [Function.comp_apply, ← smul_eq_mul, map_smul]
  rw [this]
  exact e.symm.bijective.comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)

end RelativeHopfModuleCat

namespace EquivariantPic

/-- The class of the twist of `A` by the character `T ^ d`, which is the shift `A(-d)`, is trivial
if and only if `d` is the degree of a homogeneous unit. -/
theorem ofGroupLike_groupLikeT_zpow_eq_one_iff (d : ℤ) :
    ofGroupLike (A := A) (H := AddMonoidAlgebra R ℤ) (groupLikeT R ^ d) = 1 ↔
      d ∈ homogeneousUnitDegrees (addWeightSpace R ℤ A) := by
  let _ := ComoduleAlgebra.gradedAlgebra (R := R) (ι := ℤ) (A := A)
  rw [ofGroupLike_eq_one_iff, mem_homogeneousUnitDegrees_iff, groupLikeT_zpow_val,
    LaurentPolynomial.T]
  simp only [Comodule.mem_addWeightSpace]

/-- On a connected spectrum, every class with a trivial underlying `A`-module is the class of the
twist of `A` by a character `T ^ d`. -/
theorem exists_ofGroupLike_groupLikeT_zpow_eq [PreconnectedSpace (PrimeSpectrum A)]
    {L : EquivariantPic R (AddMonoidAlgebra R ℤ) A} (hL : toPic L = 1) :
    ∃ d : ℤ, ofGroupLike (groupLikeT R ^ d) = L := by
  obtain ⟨X, Y, e, rfl⟩ := Skeleton.exists_unitOfTensorIso_eq L
  have := RelativeHopfModuleCat.invertible_of_tensorIso e
  rw [toPic_unitOfTensorIso, CommRing.Pic.mk_eq_one_iff] at hL
  obtain ⟨d, x, hx, hc⟩ := RelativeHopfModuleCat.exists_bijective_smul_coact_eq_single hL.some
  refine ⟨d, (ofGroupLike_eq_unitOfTensorIso_iff _ e).2 ⟨x, hx, ?_⟩⟩
  rw [hc, groupLikeT_zpow_val, LaurentPolynomial.T]

/-- **Middle exactness for `𝔾_m` on a connected spectrum.** When `Spec A` is connected, a
`𝔾_m`-equivariant invertible module on `Spec A` has a trivial underlying module if and only if it
is the twist of `A` by a character: the kernel of `toPic` is the image of `ofGroupLike`. -/
theorem ker_toPic_eq_range_ofGroupLike [PreconnectedSpace (PrimeSpectrum A)] :
    (toPic (R := R) (H := AddMonoidAlgebra R ℤ) (A := A)).ker = ofGroupLike.range :=
  le_antisymm
    (fun _ hL ↦ (exists_ofGroupLike_groupLikeT_zpow_eq (MonoidHom.mem_ker.1 hL)).elim
      fun _ hd ↦ ⟨_, hd⟩)
    (fun _ ⟨χ, hχ⟩ ↦ MonoidHom.mem_ker.2 (hχ ▸ toPic_ofGroupLike χ))

variable (R A) in
/-- **The classes of the shifts.** The class of `d` in the shift class group goes to the class of
the shift `A(d)`, the twist of `A` by the character `T ^ (-d)`, in which the generator `1` has
weight `-d`. It is injective (`ofShiftClass_injective`), and onto the kernel of `toPic` when
`Spec A` is connected (`range_ofShiftClass`). -/
noncomputable def ofShiftClass :
    ShiftClassGroup (addWeightSpace R ℤ A) →+
      Additive (EquivariantPic R (AddMonoidAlgebra R ℤ) A) :=
  QuotientAddGroup.lift _
    { toFun d := .ofMul (ofGroupLike (groupLikeT R ^ (-d)))
      map_zero' := by simp
      map_add' d e := by simp only [neg_add, zpow_add, map_mul, ofMul_mul] }
    fun d hd ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        (ofGroupLike_groupLikeT_zpow_eq_one_iff (-d)).2 (neg_mem hd), ofMul_one]

/-- The image of the class of `d` is the class of the twist of `A` by `T ^ (-d)`. -/
@[simp]
theorem ofShiftClass_mk (d : ℤ) :
    ofShiftClass R A (d : ShiftClassGroup (addWeightSpace R ℤ A)) =
      .ofMul (ofGroupLike (groupLikeT R ^ (-d))) :=
  (rfl)

/-- Distinct shift classes give distinct equivariant classes. -/
theorem ofShiftClass_injective : Function.Injective (ofShiftClass R A) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ d
  rw [ofShiftClass_mk, ← ofMul_one, EmbeddingLike.apply_eq_iff_eq,
    ofGroupLike_groupLikeT_zpow_eq_one_iff, neg_mem_iff] at hx
  exact (QuotientAddGroup.eq_zero_iff d).2 hx

/-- The class of a shift has a trivial underlying `A`-module. -/
@[simp]
theorem toPic_toMul_ofShiftClass (x : ShiftClassGroup (addWeightSpace R ℤ A)) :
    toPic (ofShiftClass R A x).toMul = 1 := by
  induction x using QuotientAddGroup.induction_on with | _ d
  rw [ofShiftClass_mk, toMul_ofMul, toPic_ofGroupLike]

/-- **The shift classes are the linearisations of the trivial bundle.** When `Spec A` is
connected, the classes of the shifts `A(d)` are exactly the classes with a trivial underlying
`A`-module. -/
theorem range_ofShiftClass [PreconnectedSpace (PrimeSpectrum A)] :
    (ofShiftClass R A).range =
      (toPic (R := R) (H := AddMonoidAlgebra R ℤ) (A := A)).ker.toAddSubgroup := by
  refine le_antisymm ?_ fun L hL ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact toPic_toMul_ofShiftClass x
  · obtain ⟨d, hd⟩ := exists_ofGroupLike_groupLikeT_zpow_eq (L := L.toMul) hL
    exact ⟨((-d : ℤ) : ShiftClassGroup (addWeightSpace R ℤ A)), by
      rw [ofShiftClass_mk, neg_neg, hd, ofMul_toMul]⟩

variable (R A) in
/-- **The `𝔾_m`-linearisations of the trivial bundle on a connected spectrum.** When `Spec A` is
connected, the shift class group is isomorphic to the kernel of `toPic`, the class of `d` going to
the class of the shift `A(d)`. -/
noncomputable def shiftClassGroupEquivKerToPic [PreconnectedSpace (PrimeSpectrum A)] :
    ShiftClassGroup (addWeightSpace R ℤ A) ≃+
      (toPic (R := R) (H := AddMonoidAlgebra R ℤ) (A := A)).ker.toAddSubgroup :=
  AddEquiv.ofBijective ((ofShiftClass R A).codRestrict _ toPic_toMul_ofShiftClass)
    ⟨fun _ _ h ↦ ofShiftClass_injective congr(($h : Additive _)), fun L ↦
      (AddMonoidHom.mem_range.1 ((range_ofShiftClass (R := R) (A := A)).ge L.property)).imp
        fun _ h ↦ Subtype.ext h⟩

/-- The isomorphism sends the class of `d` to the class of the shift `A(d)`. -/
@[simp]
theorem coe_shiftClassGroupEquivKerToPic_apply [PreconnectedSpace (PrimeSpectrum A)]
    (x : ShiftClassGroup (addWeightSpace R ℤ A)) :
    (shiftClassGroupEquivKerToPic R A x : Additive (EquivariantPic R (AddMonoidAlgebra R ℤ) A)) =
      ofShiftClass R A x :=
  (rfl)

variable (R A) in
/-- **The `𝔾_m`-equivariant Picard group of a connected affine scheme with trivial Picard group.**
When `Spec A` is connected and `Pic A` is trivial, the shift class group is isomorphic to the
equivariant Picard group, the class of `d` going to the class of the shift `A(d)`. -/
noncomputable def shiftClassGroupEquiv [PreconnectedSpace (PrimeSpectrum A)]
    [Subsingleton (CommRing.Pic A)] :
    ShiftClassGroup (addWeightSpace R ℤ A) ≃+
      Additive (EquivariantPic R (AddMonoidAlgebra R ℤ) A) :=
  AddEquiv.ofBijective (ofShiftClass R A)
    ⟨ofShiftClass_injective, fun L ↦ AddMonoidHom.mem_range.1 <| by
      rw [range_ofShiftClass]
      exact Subsingleton.elim _ _⟩

/-- The isomorphism is `ofShiftClass`. -/
@[simp]
theorem shiftClassGroupEquiv_apply [PreconnectedSpace (PrimeSpectrum A)]
    [Subsingleton (CommRing.Pic A)] (x : ShiftClassGroup (addWeightSpace R ℤ A)) :
    shiftClassGroupEquiv R A x = ofShiftClass R A x :=
  (rfl)

end EquivariantPic

end TauCeti
