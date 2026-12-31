/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Finite products and intersections of ideal sheaves

The support of a finite product of ideal sheaves is the union of their supports, and the open
complement of the support of a product of two is the intersection of theirs (`compl_support_mul`).
The support of an intersection `I ⊓ J` is also the union of the supports (`support_inf`).
When the supports of finitely many ideal sheaves are pairwise disjoint, their
product equals their intersection.
This identifies the sum of section divisors with their set-theoretic union, and of disjoint
section divisors with their scheme-theoretic union.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

section
variable {X : Scheme} {ι : Type*}

/-- A finite product lies in every factor indexed by the set. -/
theorem finset_prod_le_of_mem (J : ι → X.IdealSheafData) {s : Finset ι} {i : ι}
    (hi : i ∈ s) : ∏ j ∈ s, J j ≤ J i := by
  obtain ⟨K, hK⟩ := Finset.dvd_prod_of_mem J hi
  rw [hK]
  exact mul_le_of_le_one_right bot_le le_top

end

/-- The support of a finite product of ideal sheaves is the supremum of their supports. -/
@[simp]
theorem support_finset_prod {X : Scheme} {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    (∏ i ∈ s, I i).support = s.sup fun i ↦ (I i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- The support of a product of ideal sheaves indexed by a finite type, as a set, is the union of
their supports. -/
theorem coe_support_prod {X : Scheme} {ι : Type*} [Fintype ι] (I : ι → X.IdealSheafData) :
    ((∏ i, I i).support : Set X) = ⋃ i, (I i).support := by
  simp

section
variable {X : Scheme} {ι : Type*} [Fintype ι] (J : ι → X.IdealSheafData)

/-- The factors cover the scheme cut out by their product. -/
theorem exists_mem_range_inclusion_prod (x : (∏ j, J j).subscheme) :
    ∃ i, x ∈ Set.range (inclusion (finset_prod_le_of_mem J (Finset.mem_univ i))) := by
  refine exists_mem_range_inclusion_of_support_cover
    (fun i ↦ finset_prod_le_of_mem J (Finset.mem_univ i)) ?_ x
  intro y hy
  rw [← SetLike.mem_coe, coe_support_prod] at hy
  exact Set.mem_iUnion.mp hy

end

/-- The open complement of the support of a product of two ideal sheaves is the intersection of
the open complements of their supports. -/
theorem compl_support_mul {X : Scheme} (I J : X.IdealSheafData) :
    (I * J).support.compl = I.support.compl ⊓ J.support.compl := by
  ext1
  simp

/-- The support of the intersection of two ideal sheaves is the union of their supports. -/
@[simp]
theorem support_inf {X : Scheme} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  refine le_antisymm ?_ (sup_le (support_antitone inf_le_left) (support_antitone inf_le_right))
  rw [← support_mul]
  exact support_antitone fun _ ↦ Ideal.mul_le_inf

/-- Two ideal sheaves generate the unit ideal sheaf together if and only if their supports are
disjoint. -/
theorem sup_eq_top_iff_disjoint_support {X : Scheme} {I J : X.IdealSheafData} :
    I ⊔ J = ⊤ ↔ Disjoint I.support J.support := by
  rw [← support_eq_bot_iff, support_sup, disjoint_iff]

/-- A finite product of ideal sheaves with pairwise disjoint supports equals their intersection. -/
theorem prod_eq_iInf_of_pairwise_disjoint_support
    {X : Scheme} {ι : Type*} {s : Finset ι} {I : ι → X.IdealSheafData}
    (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (I i).support (I j).support) :
    ∏ i ∈ s, I i = ⨅ i ∈ s, I i := by
  ext U : 2
  -- Evaluating ideal sheaves on `U` is multiplicative, and turns disjoint supports into coprime
  -- ideals of `Γ(X, U)`.
  let e : X.IdealSheafData →* Ideal Γ(X, U) :=
    { toFun J := J.ideal U
      map_one' := by simp
      map_mul' _ _ := rfl }
  have he (J : X.IdealSheafData) : e J = J.ideal U := rfl
  have hcop (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      IsCoprime ((I i).ideal U) ((I j).ideal U) := by
    simpa [Ideal.isCoprime_iff_sup_eq] using
      congr(($(sup_eq_top_iff_disjoint_support.mpr (h hi hj hij))).ideal U)
  have hinf : (⨅ i ∈ s, I i).ideal = ⨅ i ∈ s, (I i).ideal := by
    simpa using ideal_biInf I s.finite_toSet
  simpa [he, hinf] using (map_prod e I s).trans (Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop)

/-- The product of two ideal sheaves with disjoint supports equals their intersection. -/
theorem mul_eq_inf_of_disjoint_support {X : Scheme} {I J : X.IdealSheafData}
    (h : Disjoint I.support J.support) : I * J = I ⊓ J := by
  simpa [iInf_bool_eq] using prod_eq_iInf_of_pairwise_disjoint_support (s := .univ)
    (I := fun b : Bool ↦ cond b I J) (by rintro (_ | _) - (_ | _) - hb <;> simp_all [disjoint_comm])

/-- The nonvanishing locus of a product lies in that of the left factor. -/
theorem compl_support_mul_le_left {X : Scheme} (I J : X.IdealSheafData) :
    (I * J).support.compl ≤ I.support.compl :=
  (compl_support_mul I J).le.trans inf_le_left

/-- The nonvanishing locus of a product lies in that of the right factor. -/
theorem compl_support_mul_le_right {X : Scheme} (I J : X.IdealSheafData) :
    (I * J).support.compl ≤ J.support.compl :=
  (compl_support_mul I J).le.trans inf_le_right

end AlgebraicGeometry.Scheme.IdealSheafData
