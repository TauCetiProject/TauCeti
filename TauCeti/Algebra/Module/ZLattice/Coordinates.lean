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

For two full lattices with bases indexed by equivalent types, the real linear equivalence of the
ambient spaces matching the bases carries one lattice onto the other
(`Submodule.map_equiv_ofZLatticeBasis`).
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

/-- **Linear maps matching lattice bases.** Let `b` and `b'` be bases of full lattices `L` in `E`
and `L'` in `E'`. The real linear equivalence `E ≃ E'` which carries `b` to `b'` along a bijection
of the index types carries `L` onto `L'`. -/
theorem map_equiv_ofZLatticeBasis {E' ι ι' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [IsZLattice ℝ L] (L' : Submodule ℤ E') [DiscreteTopology L']
    [IsZLattice ℝ L']
    (b : Basis ι ℤ L) (b' : Basis ι' ℤ L') (e : ι ≃ ι') :
    L.map (((b.ofZLatticeBasis ℝ L).equiv (b'.ofZLatticeBasis ℝ L') e).restrictScalars ℤ :
      E →ₗ[ℤ] E') = L' := by
  refine (congrArg _ (b.ofZLatticeBasis_span ℝ L).symm).trans ?_
  rw [Submodule.map_span, ← range_comp]
  refine Eq.trans (congrArg _ ?_) (b'.ofZLatticeBasis_span ℝ L')
  rw [← e.surjective.range_comp]
  exact congrArg range (funext fun i ↦
    (b.ofZLatticeBasis ℝ L).equiv_apply i (b'.ofZLatticeBasis ℝ L') e)

end Submodule
