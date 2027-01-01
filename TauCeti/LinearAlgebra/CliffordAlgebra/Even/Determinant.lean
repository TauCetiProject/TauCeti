/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.TopCoefficient

/-!
# Conjugation by an even Clifford unit has determinant one on vectors

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`. If `g` is an
even unit of `C(Q)` and `f` is an endomorphism of `M` with `ι(f(m)) = g ι(m) g⁻¹`, then `det f = 1`
(`CliffordAlgebra.det_eq_one_of_mem_even_of_forall_ι_eq_conj`). Nothing is assumed of `Q` or
of `2`. The content is the case of a finite free module, of any rank; otherwise the determinant is
one by convention.

## Proof

Fix a basis `b` of `M` (finite free), with `l` elements. Reading off the top exterior degree gives a
linear form `τ : C(Q) → R` such that `τ(ι(v₁) ⋯ ι(v_l)) = det_b(v₁, …, v_l)` and `τ` vanishes on
every contraction `d ⌋ x` (`CliffordAlgebra.exists_topCoefficient`). Since `ι(v) x - α(x) ι(v)` is a
contraction (`CliffordAlgebra.contractLeft_polarBilin`), `τ(ι(v) x) = τ(α(x) ι(v))`, and hence
`τ(a x) = τ(x a)` for every even `a`
(`CliffordAlgebra.map_mul_comm_of_map_contractLeft_polarBilin_eq_zero_of_mem_even`). So
`τ(g x g⁻¹) = τ(x)`, and for `x = ι(b₁) ⋯ ι(b_l)` the two sides are
`det_b(f(b₁), …, f(b_l)) = det f` and `1`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the vector action of the special
  Clifford group, which lands in the special orthogonal group.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Conjugation by an even Clifford unit has determinant one on vectors**, for every quadratic
form on a module over a commutative ring. If the module has no finite basis, the determinant is
one by convention. -/
theorem det_eq_one_of_mem_even_of_forall_ι_eq_conj
    {Q : QuadraticForm R M} {g : (CliffordAlgebra Q)ˣ} (hg : (g : CliffordAlgebra Q) ∈ even Q)
    {f : M →ₗ[R] M} (hf : ∀ m, ι Q (f m) = g * ι Q m * ↑g⁻¹) : LinearMap.det f = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  by_contra hf1
  have := Module.Free.of_det_ne_one hf1
  have := LinearMap.finite_of_det_ne_one hf1
  let b := Module.finBasis R M
  obtain ⟨τ, hdet, hτ⟩ := exists_topCoefficient b Q
  have hconj (L : List M) : ((L.map f).map (ι Q)).prod = g * (L.map (ι Q)).prod * ↑g⁻¹ := by
    rw [← Units.conjRingEquiv_apply, map_list_prod]
    simp only [List.map_map, Function.comp_def, Units.conjRingEquiv_apply, hf]
  have h := hdet (f ∘ b)
  rw [← List.map_ofFn, hconj, mul_assoc,
    map_mul_comm_of_map_contractLeft_polarBilin_eq_zero_of_mem_even (fun _ ↦ hτ _) hg, mul_assoc,
    Units.inv_mul, mul_one, hdet, b.det_comp, b.det_self, mul_one] at h
  exact hf1 h.symm

end CliffordAlgebra
