/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.DirectSum.Internal

/-!
# `sl₂` triples in a graded Lie algebra

Let `L` be a Lie algebra graded by a group `G`, written multiplicatively, and let `(h, e, f)` be an
`sl₂` triple in `L` with `h` of degree `1` and `e` of degree `α`. If `L` is Noetherian and
torsion-free over a domain of characteristic zero, then `f` has degree `α⁻¹`, because `h` and `e`
determine `f` (`IsSl2Triple.f_eq_of_isSl2Triple`).

## Main results

* `IsSl2Triple.f_mem_inv_of_isInternal`: `f` has degree `α⁻¹`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VIII, §11.
-/

public section

open LieAlgebra

namespace IsSl2Triple

variable {K L G : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsNoetherian K L] [Module.IsTorsionFree K L] [Group G] [DecidableEq G] {W : G → Submodule K L}
  {h e f : L} {α : G}

/-- **The lowering element of a homogeneous `sl₂` triple.** In a Noetherian and torsion-free Lie
algebra over a domain of characteristic zero, graded by a group, if `h` has degree `1` and `e` has
degree `α`, then `f` has degree `α⁻¹`. -/
theorem f_mem_inv_of_isInternal (t : IsSl2Triple h e f) (hW : DirectSum.IsInternal W)
    (hlie : ∀ a b, ∀ x ∈ W a, ∀ y ∈ W b, ⁅x, y⁆ ∈ W (a * b)) (hh : h ∈ W 1) (he : e ∈ W α) :
    f ∈ W α⁻¹ := by
  let _ : DirectSum.Decomposition W := hW.chooseDecomposition
  -- The component `f₀` of `f` of degree `α⁻¹` also completes `h` and `e` to a triple, so it is `f`.
  set f₀ : L := (DirectSum.decompose W f α⁻¹).val
  have hef : ⁅e, f₀⁆ = h := by
    have h1 := DirectSum.map_decompose_shift W W (ad K L e).toAddMonoidHom (α * ·)
      (mul_right_injective α) (fun i x hx ↦ hlie α i e he x hx) α⁻¹ f
    simp only [LinearMap.toAddMonoidHom_coe, ad_apply] at h1
    have hh' : h ∈ W (α * α⁻¹) := by rwa [mul_inv_cancel]
    rwa [t.lie_e_f, DirectSum.decompose_of_mem_same W hh'] at h1
  have hhf : ⁅h, f₀⁆ = -(2 • f₀) := by
    have h1 := DirectSum.map_decompose_shift W W (ad K L h).toAddMonoidHom id
      Function.injective_id (fun i x hx ↦ by simpa using hlie 1 i h hh x hx) α⁻¹ f
    simp only [LinearMap.toAddMonoidHom_coe, ad_apply, id_eq] at h1
    rw [h1, t.lie_h_f_nsmul, ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, ← neg_smul,
      ← neg_smul, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
  rw [t.f_eq_of_isSl2Triple K ⟨t.h_ne_zero, hef, t.lie_h_e_nsmul, hhf⟩]
  exact (DirectSum.decompose W f α⁻¹).property

end IsSl2Triple
