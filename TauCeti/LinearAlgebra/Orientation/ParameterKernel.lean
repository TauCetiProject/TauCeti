/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Breaking
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The kernel line of a map out of `K × U`

Let `C : K × U → W` be a linear map, over a linearly ordered field `K`, whose restriction
`L : U → W`, `u ↦ C (0, u)`, to the second factor is an isomorphism. Then `C` is onto and its kernel
is a line, the graph of `t ↦ -t • L⁻¹ (C (1, 0))` over the first factor. Orient `K × U` as
`[K][U]`, the standard orientation of `K` followed by an orientation `oU` of `U`, and let `oW` be an
orientation of `W`. The subspace-first orientation of the kernel (`Orientation.shortExactLeft`),
the one for which `[ker C]` followed by lifts of `[W]` is `[K][U]`, is read by the first coordinate
and the sign `ε = Orientation.linearMapSign oU oW L`: a vector `v` spanning the kernel is positive
exactly when `ε v.1 > 0` (`Orientation.basis_orientation_eq_shortExactLeft_ker_prod_iff`). So the
kernel is oriented towards increasing first coordinate exactly when `L` carries `oU` to `oW`.

The isomorphism `(t, u) ↦ (t, C (t, u))` of `K × U` with `K × W` carries `[K][oU]` to `ε [K][oW]`,
so this is the case of `Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff` in which
the comparison isomorphism keeps the first coordinate.

This is the orientation of a one-parameter family of transverse intersections at a parameter
where the intersection is already transverse without the parameter direction: the tangent line of
the family there points towards increasing or decreasing parameter according to the sign of the
intersection at that parameter. In Morse theory this compares the orientation of a
one-dimensional parametrized intersection at the edges of its parameter interval with the signs of
the rigid intersections there.
-/

public section

open Module Function

namespace Orientation

variable {K U W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [FiniteDimensional K U] [FiniteDimensional K W]

/-- **The orientation of the kernel line of a map out of `K × U`.** Let `C : K × U → W` have
restriction `L = C ∘ inr : U → W` an isomorphism, so that `C` is onto and `ker C` is a line, and
let `b` be a basis of `ker C`. For orientations `oU` of `U` and `oW` of `W`, `b` is positive for
the orientation of `ker C` which, followed by lifts of `oW`, induces the orientation `[K][oU]` of
`K × U` exactly when the product of the sign `Orientation.linearMapSign oU oW L` with the first
coordinate of the vector of `b` is positive. The equation `e` between the dimensions of the two
sides recasts the index types. -/
theorem basis_orientation_eq_shortExactLeft_ker_prod_iff {n c : ℕ} {C : K × U →ₗ[K] W}
    (hL : Bijective (C ∘ₗ LinearMap.inr K K U)) (h1 : finrank K (LinearMap.ker C) = 1)
    (hn : finrank K U = n) (hc : finrank K W = c) (e : 1 + n = 1 + c)
    (oU : Orientation K U (Fin n)) (oW : Orientation K W (Fin c))
    (b : Basis (Fin 1) K (LinearMap.ker C)) :
    b.orientation = shortExactLeft (LinearMap.ker C).subtype_injective
        (LinearMap.exact_subtype_ker_map C) (Surjective.of_comp (f := C) hL.2) h1 hc
        (reindex K (K × U) (finCongr e)
          (prod (Basis.singleton (Fin 1) K).orientation oU (finrank_self K) hn)) oW ↔
      0 < (oU.linearMapSign (reindex K W (finCongr (Nat.add_left_cancel e).symm) oW)
        (C ∘ₗ LinearMap.inr K K U) : K) * (b 0 : K × U).1 := by
  obtain rfl : n = c := Nat.add_left_cancel e
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  set L := LinearEquiv.ofBijective (C ∘ₗ LinearMap.inr K K U) hL
  obtain ⟨u, hu, hmap⟩ := exists_linearMapSign_eq_and_map_eq (o := oU) (o' := oW)
    (by simp [hc]) hL
  -- The comparison isomorphism `(t, u) ↦ (t, C (t, u))` is the shear `(t, u) ↦ (t, u + g t)`,
  -- `g t = L⁻¹ (C (t, 0))`, followed by `id × L`.
  set g : K →ₗ[K] U := L.symm.toLinearMap ∘ₗ C ∘ₗ LinearMap.inl K K U
  set A : (K × U) ≃ₗ[K] K × W := ((LinearEquiv.refl K K).skewProd (LinearEquiv.refl K U) g).trans
    ((LinearEquiv.refl K K).prodCongr L)
  have hL0 (w : U) : L w = C (0, w) := by simp [L, LinearEquiv.ofBijective_apply]
  have hg (t : K) : L (g t) = C (t, 0) := by simp [g]
  have hA (v : K × U) : A v = (v.1, C v) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.skewProd_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.refl_apply, LinearEquiv.refl_apply, map_add, hL0, hg,
      ← map_add]
    simp
  have hAo : map (Fin (1 + n)) A
      (prod (Basis.singleton (Fin 1) K).orientation oU (finrank_self K) hn) =
      Units.map (Int.castRingHom K).toMonoidHom u •
        prod (Basis.singleton (Fin 1) K).orientation oW (finrank_self K) hc := by
    rw [map_trans, map_skewProd_refl _ _ (by simp [hn]), map_prod, map_refl, Equiv.refl_apply,
      hmap, prod_units_smul_right]
  rw [basis_orientation_eq_shortExactLeft_ker_snd_comp_iff A (fun v ↦ by simp [hA]) _ h1 hc _ oW
    hAo b, hu, hA]
  simp

end Orientation
