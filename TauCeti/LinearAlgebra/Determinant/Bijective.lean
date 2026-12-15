/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Exact
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The four-term isomorphism of a bijective linear map

A linear map `f : M → N` of finite-dimensional vector spaces sits in the exact sequence
`0 → ker f → M → N → coker f → 0`, whose four-term isomorphism (`TauCeti.detLineFourTermEquiv`)
identifies `det M ⊗ (det N)^*` with the determinant line
`f.detLine = det (ker f) ⊗ (det (coker f))^*` of `f`. When `f` is bijective, its determinant line
has the trivialization `LinearMap.detLineEquivOfBijective`, which sends the product of the empty
exterior products of kernel and cokernel to `1`. This file computes the composite: it sends
`β ⊗ φ` to `φ (f_* β)`, the value of `φ` on the image of `β` under the isomorphism
`det M ≃ det N` induced by `f` (`LinearMap.detLineEquivOfBijective_detLineFourTermEquiv_tmul`).

So, for a bijective `f`, the four-term isomorphism followed by the trivialization is the contraction
of `det M ⊗ (det N)^*` along `f`. For an endomorphism `T`, the canonical trivialization
`LinearMap.detLineEndEquiv` is instead the contraction `β ⊗ φ ↦ φ β`, with no transport along `T`,
and the two trivializations differ by `det T` (`LinearMap.detLineEndEquiv_eq_inv_det_mul`). For the
two-term complex `M → N` with differential `f`, the composite is the comparison of its determinant
line with the trivialization of the determinant line of its invertible differential.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [FiniteDimensional K M] [FiniteDimensional K N]

/-- **The four-term isomorphism of a bijective map, trivialized.** For a bijective linear map
`f : M → N` of finite-dimensional vector spaces, the four-term isomorphism
`det M ⊗ (det N)^* ≃ f.detLine` of `0 → ker f → M → N → coker f → 0`, followed by the
trivialization `LinearMap.detLineEquivOfBijective` of `f.detLine`, sends `β ⊗ φ` to the value of
`φ` on the image of `β` under the isomorphism `det M ≃ det N` induced by `f`. -/
@[simp]
theorem detLineEquivOfBijective_detLineFourTermEquiv_tmul (f : M →ₗ[K] N)
    (hf : Function.Bijective f) (β : TauCeti.detLine K M) (φ : Dual K (TauCeti.detLine K N)) :
    f.detLineEquivOfBijective hf (TauCeti.detLineFourTermEquiv (ker f).injective_subtype
        f.exact_subtype_ker_map f.exact_map_mkQ_range (range f).mkQ_surjective (β ⊗ₜ φ)) =
      φ ((LinearEquiv.ofBijective f hf).detLineCongr β) := by
  have hker := finrank_ker_eq_zero_of_injective hf.1
  have hcoker := finrank_quotient_range_eq_zero_of_surjective hf.2
  have hrange : finrank K (range f) = finrank K M := by
    rw [range_eq_top.mpr hf.2, finrank_top, (LinearEquiv.ofBijective f hf).finrank_eq]
  let b := Module.finBasis K M
  let u : Fin (finrank K (ker f)) → ker f := fun i ↦ (Fin.cast hker i).elim0
  let z : Fin (finrank K (N ⧸ range f)) → N := fun i ↦ (Fin.cast hcoker i).elim0
  let ξ : Dual K (TauCeti.detLine K (N ⧸ range f)) := TauCeti.detLineEquivOfFinrankEqZero hcoker
  -- The determinant line of `M` is spanned by the exterior product of the basis `b`.
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (exteriorPower.ιMulti K _ b)
    ((exteriorPower.ιMulti_ne_zero_iff b).2 b.linearIndependent)).mp (TauCeti.finrank_detLine K M) β
  -- The four-term isomorphism on the exterior products of `b` and of `f ∘ b`.
  have key := TauCeti.detLineFourTermEquiv_tmul_eq_smul_tmul (ker f).injective_subtype
    f.exact_subtype_ker_map f.exact_map_mkQ_range (range f).mkQ_surjective u (b ∘ Fin.cast hrange)
    z (β := exteriorPower.ιMulti K _ b)
    (γ := (LinearEquiv.ofBijective f hf).detLineCongr (exteriorPower.ιMulti K _ b))
    (by rw [exteriorPower.ιMulti_apply_coe, Fin.append_left_nil _ _ hker,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast, TauCeti.ExteriorAlgebra.ιMulti_comp_cast])
    (by
      rw [LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (by rw [exteriorPower.ιMulti_apply_coe]),
        Fin.append_right_nil _ _ hcoker, TauCeti.ExteriorAlgebra.ιMulti_comp_cast,
        ← Function.comp_assoc, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
      simp only [Function.comp_def, LinearEquiv.ofBijective_apply])
    φ (ξ := ξ) (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hcoker _)
  have hbij : f.detLineEquivOfBijective hf (exteriorPower.ιMulti K _ u ⊗ₜ ξ) = 1 :=
    (detLineEquivOfBijective_tmul_ιMulti hf u ξ ((range f).mkQ ∘ z)).trans
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hcoker _)
  rw [← smul_tmul']
  simp only [map_smul, key, hbij, smul_eq_mul, mul_one]

end LinearMap
