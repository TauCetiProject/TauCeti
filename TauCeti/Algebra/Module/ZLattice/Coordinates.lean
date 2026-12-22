/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Integral coordinates for discrete subgroups

A discrete subgroup of a finite-dimensional real vector space can have smaller rank
than the ambient dimension. Choose a lattice basis in its real span and extend
the inverse coordinate map to the ambient space. We use Mathlib's
`Module.Basis.ofZLatticeBasis`, its coordinate formula
`Module.Basis.ofZLatticeBasis_repr_apply` and
`LinearMap.exists_leftInverse_of_injective` for this construction.

Equivalently, a discrete subgroup is the integer span of a finite family that is linearly
independent over `ℝ` (`Submodule.exists_linearIndependent_span_int_eq`).
-/

public section

open Set Module Submodule

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- A discrete integer submodule is exactly the image of integer vectors under a
real linear map with a real linear left inverse. This includes the zero submodule. -/
theorem exists_integral_coordinates :
    ∃ (k : ℕ) (B : (Fin k → ℝ) →ₗ[ℝ] E) (D : E →ₗ[ℝ] (Fin k → ℝ)),
      D ∘ₗ B = LinearMap.id ∧ ∀ x, x ∈ L ↔ ∃ v : Fin k → ℤ, B (fun i ↦ v i) = x := by
  let W := span ℝ (L : Set E)
  let M := ZLattice.comap ℝ L W.subtype
  let b := Module.finBasis ℤ M
  let e := (b.ofZLatticeBasis ℝ M).equivFun
  let B := W.subtype ∘ₗ e.symm.toLinearMap
  have hinj : Function.Injective B := W.subtype_injective.comp e.symm.injective
  obtain ⟨D, he⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hb (y : M) : B (fun i ↦ (b.equivFun y i : ℝ)) = (y : W) := by
    have hc : (fun i ↦ (b.equivFun y i : ℝ)) = e y := by
      ext i
      simp only [e, Module.Basis.equivFun_apply, Module.Basis.ofZLatticeBasis_repr_apply]
    rw [hc]
    simp [B]
  refine ⟨_, B, D, he, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let y : M := ⟨⟨x, subset_span hx⟩, (ZLattice.mem_comap ℝ L W.subtype).mpr hx⟩
    exact ⟨b.equivFun y, hb y⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨y, rfl⟩ := b.equivFun.surjective v
    rw [hb]
    exact (ZLattice.mem_comap ℝ L W.subtype).mp y.property

/-- A discrete `ℤ`-submodule of a finite-dimensional real normed space is the `ℤ`-span of a finite
family that is linearly independent over `ℝ`. -/
theorem exists_linearIndependent_span_int_eq :
    ∃ (k : ℕ) (w : Fin k → E), LinearIndependent ℝ w ∧ span ℤ (Set.range w) = L := by
  obtain ⟨k, B, D, hDB, hL⟩ := L.exists_integral_coordinates
  refine ⟨k, B ∘ Pi.basisFun ℝ (Fin k), ?_, le_antisymm (span_le.2 ?_) fun x hx ↦ ?_⟩
  · exact (Pi.basisFun ℝ (Fin k)).linearIndependent.map' B
      (LinearMap.ker_eq_bot_of_inverse hDB)
  · rintro _ ⟨i, rfl⟩
    exact (hL _).2 ⟨Pi.single i 1, by congr 1; ext j; simp [Pi.single_apply]⟩
  · obtain ⟨n, rfl⟩ := (hL x).1 hx
    rw [B.pi_apply_eq_sum_univ]
    refine sum_mem fun i _ ↦ ?_
    have hi : B (Pi.basisFun ℝ (Fin k) i) ∈
        span ℤ (Set.range (B ∘ Pi.basisFun ℝ (Fin k))) := subset_span ⟨i, rfl⟩
    rw [Int.cast_smul_eq_zsmul]
    convert zsmul_mem hi (n i) using 3
    ext j
    simp [Pi.single_apply, eq_comm]

end Submodule
