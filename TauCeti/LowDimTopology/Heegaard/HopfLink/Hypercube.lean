/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LowDimTopology.Heegaard.HopfLink.Tower

/-!
# A polynomial model of the surgery hypercube of the Hopf link on homology

The link surgery formula of Manolescu and Ozsváth computes the Heegaard Floer homology of a surgery
on a link from a hypercube built from the generalized Floer complexes `A⁻(H, s)` of the link, with
power series coefficients and direct products over `s`. This file sets up a polynomial model, for
the Hopf link diagram, of the homologies of the vertices of that hypercube and of its edge maps: the
complexes are the polynomial ones and the sums over `s` are direct sums.

**The vertices.** The vertices of the cube are the sets `S` of components already filled. At the
vertex `S` sits `⨁_s H_*(A⁻(H, p^S(s)))`, the sum over `s ∈ ℤ²` (`TauCeti.HopfLinkSurgeryVertex`).
Here `p^S(s)` replaces the coordinates in `S` by `+∞`; since `A⁻(H, s)` does not depend on `s_q` in
the range `s_q ≥ 1` (`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_eq_of_forall`),
it is represented by `max(s_q, 1)` for `q ∈ S` (`TauCeti.hopfLinkSurgeryIndex`).

**The edges.** Along the edge from `S` to `S ∪ {v}`, for `v ∉ S`, the map is `Φ^{+v} + Φ^{-v}`
(`TauCeti.hopfLinkSurgeryEdge`):

* `Φ^{+v}` is induced by the inclusion `A⁻(H, p^S(s)) → A⁻(H, p^{S ∪ v}(s))` and preserves `s`;
* `Φ^{-v}` is induced by the descending inclusion of `A⁻(H, p^S(s))` into the complex whose
  coordinate at `v` is `-∞`, represented by `min(s_v, 0)`, followed by the isomorphism with the
  homology of `A⁻(H, p^{S ∪ v}(s + Λ_v))`. The vector `Λ_v` is the row of `v` in the framing matrix
  `!![n₀, -1; -1, n₁]` (`TauCeti.hopfLinkFraming`): the basepoints orient the Hopf link with
  linking number `-1`
  (`TauCeti.HeegaardRegionSystem.hopfLinkTowerExponent_eq_add_of_nonpos`).

In the surgery formula the last isomorphism is induced by a homotopy equivalence coming from
Heegaard moves. Between the homologies of the polynomial complexes there is only one isomorphism of
`𝔽₂[U₀, U₁]`-modules
(`TauCeti.HeegaardRegionSystem.subsingleton_linearEquiv_hopfLinkSurgeryHomology`), and the model
uses it. This uniqueness is proved only for the polynomial towers: identifying the edge maps of the
completed surgery hypercube with those of this model needs further justification, which is not
formalized here.

## Main definitions

* `TauCeti.hopfLinkSurgeryIndex S s`: the index `p^S(s)` of the complex at the vertex `S`.
* `TauCeti.hopfLinkFraming n v`: the row `Λ_v` of the framing matrix.
* `TauCeti.HopfLinkSurgeryVertex S`: the homology at the vertex `S`.
* `TauCeti.hopfLinkSurgeryEdge`: the edge maps `Φ^{+v} + Φ^{-v}`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the complexes `A⁻(H, s)`, the projections
  `p^M`, the inclusion maps and the surgery hypercube).
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open HeegaardRegionSystem

/-! ### The surgery indices -/

/-- The index `p^S(s)` of the generalized Floer complex at the vertex `S` of the surgery hypercube:
the coordinates of `s` in `S` are replaced by `max(s_q, 1)`, which lies in the range `s_q ≥ 1` where
the complex is the one with `s_q = +∞`. -/
def hopfLinkSurgeryIndex (S : Finset (Fin 2)) (s : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun q => if q ∈ S then max (s q) 1 else s q

theorem hopfLinkSurgeryIndex_apply (S : Finset (Fin 2)) (s : Fin 2 → ℤ) (q : Fin 2) :
    hopfLinkSurgeryIndex S s q = if q ∈ S then max (s q) 1 else s q :=
  (rfl)

@[simp]
theorem hopfLinkSurgeryIndex_empty (s : Fin 2 → ℤ) : hopfLinkSurgeryIndex ∅ s = s :=
  funext fun q => by simp [hopfLinkSurgeryIndex_apply]

/-- The index `p^S(s)` increases with `S`. -/
theorem hopfLinkSurgeryIndex_mono {S T : Finset (Fin 2)} (h : S ⊆ T) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryIndex S s ≤ hopfLinkSurgeryIndex T s := fun q => by
  simp only [hopfLinkSurgeryIndex_apply]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h h1) h2
  · exact le_max_left _ _
  · rfl

/-- The index of the target of the descending inclusion in the direction `v`: the coordinate `s_v`
is replaced by `min(s_v, 0)`, which lies in the range `s_v ≤ 0` where the complex is the one with
`s_v = -∞`. -/
def hopfLinkSurgeryLowerIndex (v : Fin 2) (s : Fin 2 → ℤ) : Fin 2 → ℤ :=
  Function.update s v (min (s v) 0)

theorem hopfLinkSurgeryLowerIndex_def (v : Fin 2) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryLowerIndex v s = Function.update s v (min (s v) 0) :=
  (rfl)

theorem hopfLinkSurgeryLowerIndex_le (v : Fin 2) (s : Fin 2 → ℤ) :
    hopfLinkSurgeryLowerIndex v s ≤ s :=
  update_le_self_iff.2 (min_le_left _ _)

/-- The row `Λ_v` of the framing matrix `!![n₀, -1; -1, n₁]` of the Hopf link, whose components have
linking number `-1` for the orientation given by the basepoints. -/
def hopfLinkFraming (n : Fin 2 → ℤ) (v : Fin 2) : Fin 2 → ℤ :=
  Function.update (fun _ => -1) v (n v)

theorem hopfLinkFraming_def (n : Fin 2 → ℤ) (v : Fin 2) :
    hopfLinkFraming n v = Function.update (fun _ => -1) v (n v) :=
  (rfl)

/-! ### The edge maps -/

/-- The module `⨁_s H_*(A⁻(H, p^S(s)))` at the vertex `S` of the polynomial model of the surgery
hypercube of the Hopf link on homology. -/
abbrev HopfLinkSurgeryVertex (S : Finset (Fin 2)) : Type :=
  ⨁ s : Fin 2 → ℤ, HopfLinkSurgeryHomology (hopfLinkSurgeryIndex S s)

/-- **The edge map `Φ^{+v} + Φ^{-v}`** from the vertex `S` to the vertex `S ∪ {v}`, for `v ∉ S`. On
the summand of `s`, the first term is induced by the inclusion
`A⁻(H, p^S(s)) → A⁻(H, p^{S ∪ v}(s))`. The second is induced by the descending inclusion of
`A⁻(H, p^S(s))` in the direction `v`, followed by the unique isomorphism with the homology of
`A⁻(H, p^{S ∪ v}(s + Λ_v))`. -/
def hopfLinkSurgeryEdge (n : Fin 2 → ℤ) {S : Finset (Fin 2)} {v : Fin 2} (hv : v ∉ S) :
    HopfLinkSurgeryVertex S →ₗ[MvPolynomial (Fin 2) (ZMod 2)] HopfLinkSurgeryVertex (insert v S) :=
  DirectSum.toModule _ _ _ fun s =>
    DirectSum.lof _ _ (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex (insert v S) s)) s ∘ₗ
        hopfLinkSurgeryPlusMap (hopfLinkSurgeryIndex_mono (Finset.ssubset_insert hv).subset s) +
      DirectSum.lof _ _ (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex (insert v S) s))
          (s + hopfLinkFraming n v) ∘ₗ
        (hopfLinkSurgeryHomologyEquiv _ _).toLinearMap ∘ₗ
          hopfLinkSurgeryMinusMap (hopfLinkSurgeryLowerIndex_le v (hopfLinkSurgeryIndex S s))

/-- The edge map on the summand of `s`. -/
theorem hopfLinkSurgeryEdge_lof (n : Fin 2 → ℤ) {S : Finset (Fin 2)} {v : Fin 2} (hv : v ∉ S)
    (s : Fin 2 → ℤ) (c : HopfLinkSurgeryHomology (hopfLinkSurgeryIndex S s)) :
    hopfLinkSurgeryEdge n hv (DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _ _ s c) =
      DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _ _ s
          (hopfLinkSurgeryPlusMap (hopfLinkSurgeryIndex_mono (Finset.subset_insert v S) s) c) +
        DirectSum.lof (MvPolynomial (Fin 2) (ZMod 2)) _
          (fun s => HopfLinkSurgeryHomology (hopfLinkSurgeryIndex (insert v S) s))
          (s + hopfLinkFraming n v)
          (hopfLinkSurgeryHomologyEquiv _ _ (hopfLinkSurgeryMinusMap
            (hopfLinkSurgeryLowerIndex_le v (hopfLinkSurgeryIndex S s)) c)) := by
  rw [hopfLinkSurgeryEdge, DirectSum.toModule_lof]
  rfl

end TauCeti
