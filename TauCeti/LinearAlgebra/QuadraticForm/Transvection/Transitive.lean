/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Elementary
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Stabilizer

/-!
# Transitivity of the elementary orthogonal group on vectors of equal norm

Let `Q` be a quadratic form on a vector space over a field `K`, with un-halved polar form
`B = polar Q`, and let `EO(Q)` (`QuadraticMap.elementaryOrthogonalGroup Q`) be the group generated
by the Eichler transvections. If `B` is nondegenerate and `Q` vanishes on a plane (Witt index at
least two), then `EO(Q)` is transitive on the nonzero vectors of each given norm: two nonzero
vectors `x` and `y` with `Q x = Q y` satisfy `g x = y` for some `g ∈ EO(Q)`
(`QuadraticMap.exists_mem_elementaryOrthogonalGroup_apply_eq_of_map_eq`). This is Witt's extension
theorem for a single vector, with the isometry found in `EO(Q)`. There is no hypothesis on the
characteristic or on the dimension.

For singular vectors this is `QuadraticMap.exists_mem_elementaryOrthogonalGroup_apply_eq`, and the
general case reduces to it. Each of `x` and `y` has a singular partner with polar pairing one
(`QuadraticMap.exists_isotropic_polar_eq_one_of_polarBilin_ne_zero`). An element of `EO(Q)` moves
the partner of `x` to the partner `v` of `y`, and then one Eichler transvection `E_{v,w}` joins the
two vectors, which now have the same norm and the same pairing with `v`
(`QuadraticMap.exists_transvection_apply_eq_of_isUnit_polar`).

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

public section

open TauCeti.QuadraticMap Module

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- **Transitivity of the elementary orthogonal group on vectors of equal norm.** Over a field,
let the polar form of `Q` be nondegenerate, and let `Q` vanish on a subspace of dimension at least
two. Then any nonzero `x` and `y` with `Q x = Q y` satisfy `g x = y` for some `g ∈ EO(Q)`. -/
theorem exists_mem_elementaryOrthogonalGroup_apply_eq_of_map_eq
    (hQ : (polarBilin Q).Nondegenerate) {W : Submodule K V} (hW : Q.IsTotallyIsotropic W)
    (hW₂ : 2 ≤ finrank K W) {x y : V} (hxy : Q x = Q y) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ elementaryOrthogonalGroup Q, g x = y := by
  have hrad : Q.radical = ⊥ := eq_bot_iff.mpr fun z hz => hQ.1 z fun t => by
    rw [LinearMap.mem_ker.mp (Q.radical_le_ker_polarBilin hz), LinearMap.zero_apply]
  have hiso : ¬Q.Anisotropic := by
    obtain ⟨e, he, he₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) <| by
      rintro rfl
      simp at hW₂
    exact (not_anisotropic_iff_exists Q).mpr ⟨e, he₀, hW.apply_eq_zero he⟩
  have hB : ∀ {z : V}, z ≠ 0 → Q.polarBilin z ≠ 0 := fun hz h =>
    hz (hQ.1 _ fun t => by rw [h, LinearMap.zero_apply])
  -- Singular partners `u` of `x` and `v` of `y`, and `g ∈ EO(Q)` with `g u = v`.
  obtain ⟨u, hu, hxu⟩ := exists_isotropic_polar_eq_one_of_polarBilin_ne_zero hrad hiso (hB hx)
  obtain ⟨v, hv, hyv⟩ := exists_isotropic_polar_eq_one_of_polarBilin_ne_zero hrad hiso (hB hy)
  have hu₀ : u ≠ 0 := fun h => by simp [h] at hxu
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hyv
  obtain ⟨g, hg, rfl⟩ := exists_mem_elementaryOrthogonalGroup_apply_eq hQ hW hW₂ hu hv hu₀ hv₀
  have hgO := elementaryOrthogonalGroup_le_orthogonalGroup hg
  -- Now `g x` and `y` have the same norm and the same pairing with the singular vector `g u`.
  have hgux : polar Q (g u) (g x) = 1 := by
    rw [polar_apply_of_mem_orthogonalGroup hgO, polar_comm, hxu]
  obtain ⟨w, huw, hgx, -⟩ := exists_transvection_apply_eq_of_isUnit_polar (x := g x) (y := y) hv
    (by rw [map_app_of_mem_orthogonalGroup hgO, hxy]) (hgux ▸ isUnit_one)
    (by rw [hgux, polar_comm, hyv])
  exact ⟨transvection Q hv huw * g,
    mul_mem (transvection_mem_elementaryOrthogonalGroup hv huw) hg, hgx⟩

end QuadraticMap
