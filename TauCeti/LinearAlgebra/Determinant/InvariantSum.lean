/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.LinearAlgebra.End.Restrict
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

/-- On the direct sum of two finite free invariant subspaces, the determinant is
the product of the two restricted determinants. The ambient module may be infinite. -/
theorem det_restrict_eq_mul [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B)
    (hi : Disjoint A B) (hs : A ⊔ B = D) :
    LinearMap.det (F.restrict (p := D) (q := D) (by
      rw [← hs]
      exact Module.End.invtSubmodule.sup_mem (f := F) (p := A) (q := B) ha hb)) =
      LinearMap.det (F.restrict ha) * LinearMap.det (F.restrict hb) := by
  have hd : ∀ x ∈ D, F x ∈ D := by
    rw [← hs]
    exact Module.End.invtSubmodule.sup_mem (f := F) (p := A) (q := B) ha hb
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
    (congrArg LinearMap.det (conj_restrict_restrict_comapSubtypeEquivOfLe hA ha hd))
    (congrArg LinearMap.det (conj_restrict_restrict_comapSubtypeEquivOfLe hB hb hd))

/-- If the direct sum of two finite free invariant subspaces is a complement of an invariant
subspace `D`, the determinant on the quotient by `D` is the product of the two restricted
determinants. -/
theorem det_mapQ_eq_det_restrict_mul [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B) (hd : D ≤ D.comap F)
    (hi : Disjoint A B) (hs : IsCompl D (A ⊔ B)) :
    LinearMap.det (D.mapQ D F hd) =
      LinearMap.det (F.restrict ha) * LinearMap.det (F.restrict hb) := by
  rw [det_mapQ_of_isCompl hs, ← det_restrict_eq_mul ha hb hi rfl]
  exact congrArg _ (LinearMap.ext fun x ↦
    Submodule.projectionOnto_apply_left hs.symm (F.restrict _ x))

/-- Equal invariant subspaces give equal determinants. -/
theorem det_restrict_congr (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B)
    (h : A = B) : LinearMap.det (F.restrict ha) = LinearMap.det (F.restrict hb) := by
  subst B
  rfl

end LinearMap

namespace Module.End

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F : End K V} {D : Submodule K V} [FiniteDimensional K D]

/-- Adjoining an eigenvector outside a finite-dimensional invariant subspace multiplies
the determinant of the restriction by the corresponding eigenvalue. -/
theorem det_restrict_sup_span_singleton (hd : ∀ y ∈ D, F y ∈ D)
    {x : V} {r : K} (hx : x ∉ D) (he : x ∈ F.eigenspace r) :
    ∃ h : ∀ y ∈ D ⊔ K ∙ x, F y ∈ D ⊔ K ∙ x,
      LinearMap.det (F.restrict h) = LinearMap.det (F.restrict hd) * r := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx D.zero_mem
  have hm (y) (hy : y ∈ K ∙ x) : F y = r • y :=
    mem_eigenspace_iff.mp ((Submodule.span_singleton_le_iff_mem x _).mpr he hy)
  have h₁ (y) (hy : y ∈ K ∙ x) : F y ∈ K ∙ x := by
    rw [hm y hy]
    exact Submodule.smul_mem _ _ hy
  have h₂ : F.restrict h₁ = r • (1 : End K (K ∙ x)) :=
    LinearMap.ext fun y ↦ Subtype.ext (hm _ y.property)
  refine ⟨invtSubmodule.sup_mem (f := F) (p := D) (q := K ∙ x) hd h₁, ?_⟩
  rw [det_restrict_eq_mul hd h₁ ((Submodule.disjoint_span_singleton' h0).mpr hx) rfl,
    h₂, LinearMap.det_smul, map_one, finrank_span_singleton h0, pow_one, mul_one]

end Module.End
