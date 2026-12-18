/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Determinants on invariant direct sums

Compute the determinant on an invariant subspace as a product on
complementary subspaces of it. All subspaces use the same ambient space.
-/

public section

namespace LinearMap

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {A B D : Submodule K V}

/-- The equivalence from the nested submodule to the original submodule
takes the iterated restriction to the direct restriction. -/
private theorem conj_restrict_comapSubtypeEquivOfLe (hle : A ≤ D)
    (ha : ∀ x ∈ A, F x ∈ A) (hd : ∀ x ∈ D, F x ∈ D)
    (ha' : ∀ x ∈ A.comap D.subtype, F.restrict hd x ∈ A.comap D.subtype) :
    (Submodule.comapSubtypeEquivOfLe hle).conj ((F.restrict hd).restrict ha') =
      F.restrict ha := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearEquiv.conj_apply_apply, Submodule.comapSubtypeEquivOfLe_apply_coe,
    coe_restrict_apply, coe_restrict_apply, Submodule.comapSubtypeEquivOfLe_symm_apply,
    coe_restrict_apply]

/-- On the direct sum of two finite free invariant subspaces, the determinant is
the product of the two restricted determinants. The ambient module may be infinite. -/
theorem det_restrict_eq_mul [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B) (hd : ∀ x ∈ D, F x ∈ D)
    (hi : Disjoint A B) (hs : A ⊔ B = D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict ha) * LinearMap.det (F.restrict hb) := by
  have hA : A ≤ D := hs ▸ le_sup_left
  have hB : B ≤ D := hs ▸ le_sup_right
  have h : IsCompl (A.comap D.subtype) (B.comap D.subtype) := by
    rw [Submodule.isCompl_comap_subtype_iff, inf_eq_right.mpr hA, inf_eq_right.mpr hB, hs]
    exact ⟨hi, le_rfl⟩
  let e := Submodule.comapSubtypeEquivOfLe hA
  let f := Submodule.comapSubtypeEquivOfLe hB
  let := Module.Free.of_equiv e.symm
  let := Module.Free.of_equiv f.symm
  let := Module.Finite.equiv e.symm
  let := Module.Finite.equiv f.symm
  have hA' : A.comap D.subtype ∈ Module.End.invtSubmodule (F.restrict hd) :=
    fun x hx ↦ ha x.val hx
  have hB' : B.comap D.subtype ∈ Module.End.invtSubmodule (F.restrict hd) :=
    fun x hx ↦ hb x.val hx
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl h hA' hB',
    ← LinearMap.det_conj ((F.restrict hd).restrict hA') e,
    ← LinearMap.det_conj ((F.restrict hd).restrict hB') f]
  exact congrArg₂ (· * ·)
    (congrArg LinearMap.det (conj_restrict_comapSubtypeEquivOfLe hA ha hd hA'))
    (congrArg LinearMap.det (conj_restrict_comapSubtypeEquivOfLe hB hb hd hB'))

/-- Equal invariant subspaces give equal determinants. -/
theorem det_restrict_congr (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B)
    (h : A = B) : LinearMap.det (F.restrict ha) = LinearMap.det (F.restrict hb) := by
  subst B
  rfl

end LinearMap
