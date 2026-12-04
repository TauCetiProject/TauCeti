/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The radical of an orthogonal sum in arbitrary characteristic

The quadratic radical can grow under orthogonal sum in characteristic two. If one summand
vanishes on its polar kernel, the values on the two polar kernels cannot cancel nontrivially,
so the radical is the product of the radicals. In particular this applies when splitting off
a nonsingular summand in a Witt decomposition.

If one summand is zero and the other has trivial radical, the radical recovers the zero
summand and the quotient by the radical recovers the other summand.
-/

public section

namespace QuadraticMap

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

/-- If the first summand vanishes on its polar kernel, the radical of the orthogonal
sum is the product of the radicals, even in characteristic two. -/
theorem radical_prod_of_ker_polarBilin_le_radical (Q : QuadraticMap R M P)
    (S : QuadraticMap R N P) (hQ : Q.polarBilin.ker ≤ Q.radical) :
    (Q.prod S).radical = Q.radical.prod S.radical := by
  refine le_antisymm ?_ (Q.radical_prod_radical_le_radical_prod S)
  rintro ⟨x, y⟩ h
  obtain ⟨hval, hpol⟩ := mem_radical_iff.mp h
  have hpair (v : M × N) := DFunLike.congr_fun hpol v
  have hx : x ∈ Q.radical := hQ <| LinearMap.ext fun z ↦ by
    simpa [polarBilin_apply_apply] using hpair (z, 0)
  refine ⟨hx, mem_radical_iff.mpr ⟨?_, LinearMap.ext fun z ↦ ?_⟩⟩
  · simpa [hx.1] using hval
  · simpa [polarBilin_apply_apply] using hpair (0, z)

variable {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]

/-- Two orthogonal sums of a zero map and a quadratic map with trivial radical are isometric
exactly when their zero summands are linearly equivalent and their other summands are isometric. -/
theorem equivalent_zero_prod_iff {Q : QuadraticMap R M P} {S : QuadraticMap R N P}
    (hQ : Q.radical = ⊥) (hS : S.radical = ⊥) :
    ((0 : QuadraticMap R T P).prod Q).Equivalent ((0 : QuadraticMap R U P).prod S) ↔
      Nonempty (T ≃ₗ[R] U) ∧ Q.Equivalent S := by
  constructor
  · intro h
    have hrefl := Equivalent.refl ((0 : QuadraticMap R T P).prod Q)
    obtain ⟨e⟩ := nonempty_linearEquiv_radical_of_equivalent_zero_prod _ hrefl hQ
    obtain ⟨f⟩ := nonempty_linearEquiv_radical_of_equivalent_zero_prod _ h hS
    refine ⟨⟨e.trans f.symm⟩, ?_⟩
    exact (equivalent_lift_radical_of_equivalent_zero_prod _ hrefl hQ).symm.trans
      (equivalent_lift_radical_of_equivalent_zero_prod _ h hS)
  · rintro ⟨⟨e⟩, h⟩
    have e₀ : (0 : QuadraticMap R T P).IsometryEquiv (0 : QuadraticMap R U P) :=
      { toLinearEquiv := e, map_app' := fun _ ↦ rfl }
    exact Equivalent.prod ⟨e₀⟩ h

end QuadraticMap
