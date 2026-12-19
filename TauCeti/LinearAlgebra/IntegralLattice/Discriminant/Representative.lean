/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
import Mathlib.Algebra.BigOperators.Field

/-!
# Discriminant classes from numerical relations

Suppose an integral symmetric pairing on a module gives a family of vectors Gram matrix
`G`. If a nonzero multiple of another vector belongs to their span modulo the radical,
its rational coordinates give a vector of the dual Gram lattice. This lets one apply
discriminant calculations directly to intersection numbers, even when the original pairing
on divisors has a radical.
-/

public section

namespace TauCeti.IntegralLattice

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℤ M]

/-- A vector outside the integral span modulo the radical, with a nonzero multiple inside,
gives a nonzero discriminant class. Its representative recovers both the self-pairing and
all pairings with integral combinations of the given family. -/
theorem exists_ne_zero_discriminantGroup_mk_of_smul_mem_span
    {G : Matrix ι ι ℤ} (hG : G.IsSymm) {B : LinearMap.BilinForm ℤ M} (hB : B.IsSymm)
    {b : ι → M} (hb : ∀ i j, B (b i) (b j) = G i j)
    {x : M} (hx : B x ∉ Submodule.span ℤ (Set.range (B ∘ b)))
    {n : ℤ} (hn : n ≠ 0) (hnx : n • B x ∈ Submodule.span ℤ (Set.range (B ∘ b))) :
    let L := ofGramMatrix (Pi.basisFun ℚ ι) G hG
    ∃ y : L.dualCarrier, (Submodule.Quotient.mk y : L.DiscriminantGroup) ≠ 0 ∧
      L.form y y = B x x ∧
      ∀ z : ι → ℤ, L.form y (fun i ↦ (z i : ℚ)) = B x (Fintype.linearCombination ℤ b z) := by
  classical
  let L := ofGramMatrix (Pi.basisFun ℚ ι) G hG
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hnx
  let v : ι → ℚ := fun i ↦ (c i : ℚ) / n
  have hv (t : M) : ∑ i, v i * (B (b i) t : ℚ) = B x t := by
    have ht := LinearMap.congr_fun hc t
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, smul_eq_mul] at ht
    simp only [v, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff (by exact_mod_cast hn), mul_comm (B x t : ℚ)]
    exact_mod_cast ht
  have hrow (i : ι) : ∑ j, (G i j : ℚ) * v j = B x (b i) := by
    simpa only [← hb, hB.eq (b i), mul_comm (v _)] using hv (b i)
  have hdual : v ∈ L.dualCarrier :=
    (mem_ofGramMatrix_basisFun_dualCarrier_iff G hG v).mpr fun i ↦ ⟨_, (hrow i).symm⟩
  refine ⟨⟨v, hdual⟩, ?_, ?_, ?_⟩
  · intro h
    choose d hd using (mem_ofGramMatrix_basisFun_carrier_iff G hG v).mp
      ((L.discriminantGroup_mk_eq_zero_iff _).mp h)
    apply hx
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨d, LinearMap.ext fun t ↦ ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, smul_eq_mul]
    have ht := hv t
    simp_rw [← hd] at ht
    exact_mod_cast ht
  · rw [form_ofGramMatrix_basisFun_apply]
    simp only [hrow, hB.eq x]
    exact hv x
  · intro z
    rw [L.isSymm.eq, form_ofGramMatrix_basisFun_apply]
    simp [hrow, Fintype.linearCombination_apply]

end TauCeti.IntegralLattice
