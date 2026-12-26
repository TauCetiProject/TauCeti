/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

/-!
# Conjugation by an even Clifford unit has Dickson invariant zero

Let `q = TauCeti.splitEvenForm R n` be the split quadratic form of rank `2n ≥ 2` over a commutative
ring `R`. The Dickson invariant `TauCeti.splitEvenDickson g` of an orthogonal automorphism `g` of
`q` measures the action of `g` on the centre of the even Clifford algebra. If `g` is conjugation by
an even unit `u`, that is `ι(g(v)) = u ι(v) u⁻¹`, then it acts on the even Clifford algebra by
conjugation by `u`, so it fixes the centre and its Dickson invariant is `0`
(`TauCeti.splitEvenDickson_eq_zero_of_forall_ι_eq_conj`). Nothing is assumed of `2`.

This applies to an isometry `e` from another form `Q` to `q` and an even unit of `C(Q)`
(`TauCeti.splitEvenDickson_eq_zero_of_isometryEquiv`).

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the vector action of the special
  Clifford group, which lands in the special orthogonal group.
-/

public section

open CliffordAlgebra

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- **An orthogonal automorphism of the split form which is conjugation by an even Clifford unit has
Dickson invariant `0`.** -/
theorem splitEvenDickson_eq_zero_of_forall_ι_eq_conj
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)}
    {u : (CliffordAlgebra (splitEvenForm R n))ˣ}
    (hu : (u : CliffordAlgebra (splitEvenForm R n)) ∈ even (splitEvenForm R n))
    (h : ∀ v, ι (splitEvenForm R n) ((g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) v) =
      u * ι (splitEvenForm R n) v * ↑u⁻¹) :
    splitEvenDickson g = 0 := by
  -- the automorphism of the Clifford algebra induced by `g` is conjugation by `u`
  have hconj (x : CliffordAlgebra (splitEvenForm R n)) :
      equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) x = u * x * ↑u⁻¹ := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
    | ι v => rw [equivOfIsometry_ι, QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv, h]
    | mul x y hx hy => rw [map_mul, hx, hy]; simp only [mul_assoc, Units.inv_mul_cancel_left]
    | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  refine splitEvenDickson_eq_of_evenEquivOfIsometry (b := 1) (Subtype.ext ?_)
  have hz : (u : CliffordAlgebra (splitEvenForm R n)) * splitEvenCentralIdempotent R n =
      splitEvenCentralIdempotent R n * u :=
    congrArg Subtype.val
      (Subalgebra.mem_center_iff.mp splitEvenCentralIdempotent_mem_center ⟨_, hu⟩)
  rw [coe_evenEquivOfIsometry_apply, hconj, hz, mul_assoc, Units.mul_inv, mul_one, zero_smul,
    zero_add, one_smul]

/-- **Conjugation by an even Clifford unit has Dickson invariant `0`, in split coordinates**: if `e`
is an isometry from `Q` to the split form, and `g(e(v)) = e(f(v))` where `f` is conjugation by an
even unit of `C(Q)`, then `g` has Dickson invariant `0`. -/
theorem splitEvenDickson_eq_zero_of_isometryEquiv {M : Type*} [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (e : Q.IsometryEquiv (splitEvenForm R n))
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)} {f : M → M}
    (hg : ∀ v, (g : SplitEvenSpace R n ≃ₗ[R] SplitEvenSpace R n) (e v) = e (f v))
    {u : (CliffordAlgebra Q)ˣ} (hu : (u : CliffordAlgebra Q) ∈ even Q)
    (h : ∀ v, ι Q (f v) = u * ι Q v * ↑u⁻¹) : splitEvenDickson g = 0 := by
  refine splitEvenDickson_eq_zero_of_forall_ι_eq_conj
    (u := Units.map (equivOfIsometry e : CliffordAlgebra Q →* _) u) ?_ fun v ↦ ?_
  · rw [Units.coe_map, MonoidHom.coe_ofClass, ← Subalgebra.mem_toSubmodule, even_toSubmodule,
      equivOfIsometry_apply]
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hu
    exact map_mem_evenOdd _ hu
  · obtain ⟨w, rfl⟩ : ∃ w, e w = v := ⟨e.symm v, e.apply_symm_apply v⟩
    rw [hg, ← equivOfIsometry_ι, h, map_mul, map_mul, equivOfIsometry_ι, ← map_inv, Units.coe_map,
      Units.coe_map, MonoidHom.coe_ofClass]

end TauCeti
