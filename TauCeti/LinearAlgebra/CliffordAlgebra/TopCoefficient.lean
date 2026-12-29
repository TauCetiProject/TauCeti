/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.IotaMulti
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The top-degree coefficient of a Clifford algebra

Let `Q` be a quadratic form on a free module `M` of rank `l` over a commutative ring `R`, and let
`b` be a basis of `M`. There is a linear form `τ : C(Q) → R` with
`τ(ι(v₁) ⋯ ι(v_l)) = det_b(v₁, …, v_l)` which vanishes on every contraction `d ⌋ x`
(`CliffordAlgebra.exists_topCoefficient`). Nothing is assumed of `Q` or of `2`.

It is the coefficient of the top exterior basis vector after the linear identification
`CliffordAlgebra.changeForm` of `C(Q)` with the exterior algebra. That identification commutes with
contractions, and changes a product of `l` vectors only by terms of filtration degree less than `l`,
which have no top coefficient.

## References

* C. Chevalley, *The algebraic theory of spinors*, Chapter II, for the linear identification of the
  Clifford algebra with the exterior algebra and its compatibility with contractions.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The top-degree coefficient of a Clifford algebra with respect to a basis**: a linear form
`τ : C(Q) → R` which is the determinant on products of `l = rank M` vectors and vanishes on every
contraction. -/
theorem exists_topCoefficient {l : ℕ} (b : Module.Basis (Fin l) R M)
    (Q : QuadraticForm R M) :
    ∃ τ : CliffordAlgebra Q →ₗ[R] R,
      (∀ v : Fin l → M, τ ((List.ofFn v).map (ι Q)).prod = b.det v) ∧
        ∀ (d : Module.Dual R M) (x : CliffordAlgebra Q), τ (contractLeft d x) = 0 := by
  have := Module.Free.of_basis b
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (-Q)
  have hB : B.toQuadraticMap = 0 - Q := hB.trans (zero_sub Q).symm
  let τ₀ : ExteriorAlgebra R M →ₗ[R] R := b.ExteriorAlgebra.coord Finset.univ
  -- `τ₀` kills products of fewer than `l` vectors
  have hlow {k : ℕ} (hk : k < l) {x : ExteriorAlgebra R M}
      (hx : x ∈ filtration (0 : QuadraticForm R M) k) : τ₀ x = 0 := by
    have h : filtration (0 : QuadraticForm R M) k ≤ LinearMap.ker τ₀ :=
      (filtration_le_iff _).mpr fun L hL ↦ by
        rw [LinearMap.mem_ker, ← List.ofFn_get L, ← ExteriorAlgebra.ιMulti_eq_prod_map_ι,
          ← exteriorPower.ιMulti_apply_coe]
        exact b.exteriorAlgebra_repr_coe_of_card_ne _ (by simpa using (hL.trans_lt hk).ne')
    exact LinearMap.mem_ker.mp (h hx)
  refine ⟨τ₀ ∘ₗ changeForm hB, fun v ↦ ?_, fun d x ↦ ?_⟩
  · have hb : ExteriorAlgebra.ιMulti R l b = b.ExteriorAlgebra Finset.univ := by
      rw [b.exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ, ← List.ofFn_eq_map,
        ExteriorAlgebra.ιMulti_eq_prod_map_ι]
    have hv : τ₀ ((List.ofFn v).map (ι (0 : QuadraticForm R M))).prod = b.det v := by
      rw [← ExteriorAlgebra.ιMulti_eq_prod_map_ι, ← exteriorPower.ιMulti_apply_coe,
        b.exteriorPower_ιMulti_eq_det_smul, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, hb]
      simp [τ₀]
    rw [LinearMap.comp_apply, ← hv, ← sub_eq_zero, ← map_sub]
    cases l with
    | zero => simp
    | succ l =>
      exact hlow (Nat.lt_succ_self l)
        (changeForm_prod_map_ι_sub_prod_map_ι_mem_filtration Q hB _ (by simp))
  · rw [LinearMap.comp_apply, changeForm_contractLeft]
    exact b.exteriorAlgebra_coord_univ_contractLeft d _

end CliffordAlgebra
