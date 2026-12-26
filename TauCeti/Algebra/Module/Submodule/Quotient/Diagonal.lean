/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Algebra.IsUnit
import Mathlib.RingTheory.Localization.Module

/-!
# Intersecting submodules in diagonal bases

When two bases differ by signed powers of a scalar, their intersection is obtained
by retaining the positive parts of the exponents in the first basis. The index set
may be infinite and the ambient field need not be the fraction field.
-/

public section

namespace Module.Basis

open Submodule

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable {t : R} (ht : t ≠ 0)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))

include ht h in
/-- For bases related by signed powers of a nonzero scalar `t`, the intersection in the
first module is spanned by its basis vectors `b i` scaled by `t ^ (a i).toNat`, the powers of
`t` given by the positive parts of the exponents. -/
private theorem comap_subtype_eq_span_pow_toNat_smul_aux [IsFractionRing R K] :
    M.comap L.subtype = span R (Set.range fun i ↦ t ^ (a i).toNat • b i) := by
  classical
  have ht₀ := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht
  have hi : LinearIndependent K (fun i ↦ (b i : V)) :=
    (LinearIndependent.iff_fractionRing R K).mp
      (b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective))
  ext x
  rw [mem_comap, subtype_apply, b.mem_span_range_smul_iff]
  have hπ : algebraMap R K t = (↑(Units.mk0 _ ht₀) : K) := rfl
  simp_rw [← (IsFractionRing.injective R K).inv_zpow_mul_algebraMap_mem_range_iff hπ,
    Units.val_mk0, RingHom.mem_range]
  have hx (s : Finset ι) (hs : (b.repr x).support ⊆ s) :
      ∑ i ∈ s, algebraMap R K (b.repr x i) • (b i : V) = (x : V) := by
    have eq := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply_of_mem_supported R (l := b.repr x) (s := s) hs] at eq
    simpa only [map_sum, map_smul, subtype_apply, IsScalarTower.algebraMap_smul] using
      congrArg L.subtype eq
  have hy (s : Finset ι) (u : ι → R) :
      ∑ i ∈ s, (algebraMap R K t ^ a i * algebraMap R K (u i)) • (b i : V) =
        ∑ i ∈ s, u i • (c i : V) := by
    simp only [h, mul_smul, IsScalarTower.algebraMap_smul]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  constructor
  · intro hm i
    let y : M := ⟨x, hm⟩
    let s := insert i ((b.repr x).support ∪ (c.repr y).support)
    have hs : (c.repr y).support ⊆ s :=
      Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
    have eq := c.linearCombination_repr y
    rw [Finsupp.linearCombination_apply_of_mem_supported R (l := c.repr y) (s := s) hs] at eq
    have he := linearIndependent_iff'ₛ.mp hi s _ _ ((hx s
      (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))).trans
      ((hy s (c.repr y)).trans (by
        simpa only [map_sum, map_smul, subtype_apply] using congrArg M.subtype eq)).symm)
      i (Finset.mem_insert_self _ _)
    exact ⟨c.repr y i, by rw [he, inv_mul_cancel_left₀ (zpow_ne_zero _ ht₀)]⟩
  · intro hm
    choose u hu using hm
    have he : ∀ i, algebraMap R K t ^ a i * algebraMap R K (u i) =
        algebraMap R K (b.repr x i) := fun i ↦ by
      rw [hu, mul_inv_cancel_left₀ (zpow_ne_zero _ ht₀)]
    have eq := hy (b.repr x).support u
    simp_rw [he] at eq
    rw [← hx _ (Finset.Subset.refl _), eq]
    exact M.sum_mem fun i _ ↦ M.smul_mem _ (c i).property

include h in
/-- The positive parts of the signed exponents describe the intersection in the first
basis. The scalar field may be any extension carrying the two submodules. -/
theorem comap_subtype_eq_span_pow_toNat_smul :
    M.comap L.subtype = span R (Set.range fun i ↦ t ^ (a i).toNat • b i) := by
  classical
  by_cases ha : ∀ i, a i = 0
  · simp only [ha, Int.toNat_zero, pow_zero, one_smul, b.span_eq]
    apply top_unique
    rw [← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_comap, subtype_apply]
    simpa only [h, ha, zpow_zero, one_smul] using (c i).property
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr (by
    intro x y he
    have eq : x • b i = y • b i := Subtype.ext (by
      simp only [Submodule.coe_smul]
      rw [← IsScalarTower.algebraMap_smul K x, he, IsScalarTower.algebraMap_smul])
    simpa using congrArg (fun z ↦ b.repr z i) eq)
  have ht : t ≠ 0 := by
    intro he
    exact c.ne_zero i (Subtype.ext (by simp [h, he, zero_zpow _ hi]))
  let := IsDomain.of_faithfulSMul R K
  let := FractionRing.liftAlgebra R K
  let := Module.compHom V (algebraMap (FractionRing R) K)
  have : IsScalarTower R (FractionRing R) V := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    rw [MulAction.compHom_smul_def, RingHom.coe_toMonoidHom]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]
  apply comap_subtype_eq_span_pow_toNat_smul_aux (K := FractionRing R) ht b c a
  intro j
  rw [MulAction.compHom_smul_def, RingHom.coe_toMonoidHom]
  rw [map_zpow₀, ← IsScalarTower.algebraMap_apply, h]

end Module.Basis
