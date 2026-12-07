/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Quotient.WeightedProjectiveSpace
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# The Delzant quotient of the weighted simplex is a weighted projective space

Let `Δ_(w, a)` be the weighted simplex `{y | 0 ≤ y (e k) for every k, ∑ k, w k y (e k) ≤ a}` of
size `a > 0` and positive integer weights `w k`, presented by the normals `e k` and `-w` of
`ℤ^κ` with support constants `0` and `-a` (`TauCeti.Toric.weightedSimplexNormal`,
`TauCeti.Toric.simplexSupport`). Its facets are indexed by `Option κ`, so Delzant's construction
(`TauCeti.Toric.DelzantQuotient`) takes place in `ℂ^(Option κ)`, with real coordinates
`z_o = q_o + i p_o`. This file identifies the quotient with the weighted projective space
`ℙ(1, w₁, …, wₙ)`: the quotient of the nonzero vectors of `ℂ^(Option κ)` by the weighted scaling
`c • z = (c z_none, c ^ (w k) z_k)` of `ℂˣ`
(`TauCeti.WeightedProjectiveSpace ℂ (weightedSimplexWeight w)`).

The normals of the weighted simplex generate `ℤ^κ`
(`TauCeti.Toric.surjective_linearCombination_int_weightedSimplexNormal`), and the relations
between the real normals are the multiples of the single relation `-w + ∑ k, w k e k = 0`, with the
weights `W = (1, w)` (`TauCeti.Toric.ker_linearCombination_weightedSimplexNormal`). So the
weighted simplex is a simplex presentation in the sense of
`TauCeti.Geometry.Toric.Delzant.Quotient.WeightedProjectiveSpace`: its level is the weighted sphere
`|z_none|² + ∑ k, w k |z_k|² = 2a`, its kernel torus is the circle acting with the weights
`(1, w)`, and its Delzant quotient is homeomorphic to `ℙ(1, w)` by `[z] ↦ [z]`
(`TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`). For unit weights, followed by
`TauCeti.WeightedProjectiveSpace.homeomorphProjectivization`, it is again `[z] ↦ [z]`, the
identification of the Delzant quotient of the standard simplex with `ℂPⁿ` of
`TauCeti.Toric.DelzantQuotient.simplexHomeomorph`. Under this homeomorphism the reduced moment
map of the residual torus sends `[v]` to the covector with coordinates
`(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the scaling with
`∑ o, W o (t ^ W o)² |v_o|² = 2a`
(`TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`).

The homeomorphism records only the topology of the quotient. The points of `ℙ(1, w)` over the
vertex `(a / w p) e p*` of the weighted simplex have isotropy of order `w p` in the kernel torus
(`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`), and
these finite stabilizers are not erased.

## Main definitions

* `TauCeti.Toric.weightedSimplexWeight w`: the weights `(1, w)` of `ℙ(1, w)`, indexed by
  `Option κ`.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph`: the homeomorphism from the Delzant
  quotient of the weighted simplex onto `ℙ(1, w)`, by `[z] ↦ [z]`.

## Main results

* `TauCeti.Toric.ker_linearCombination_weightedSimplexNormal`: the relations between the real
  normals of the weighted simplex are the multiples of `(1, w)`.
* `TauCeti.Toric.DelzantQuotient.weightedSimplexHomeomorph_mk`: the homeomorphism sends the class of
  `z = q + i p` to the weighted line `[z]`.
* `TauCeti.Toric.DelzantQuotient.reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply`: the
  reduced moment map of `ℙ(1, w)`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 9
  (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Real

namespace TauCeti.Toric

variable {κ : Type*}

/-- The weights `(1, w)` of the weighted projective space `ℙ(1, w)`, indexed by `Option κ`: the
weight `1` of the homogeneous coordinate `none` and the weight `w k` of the coordinate `some k`.
-/
def weightedSimplexWeight (w : κ → ℕ) : Option κ → ℕ
  | none => 1
  | some k => w k

@[simp]
theorem weightedSimplexWeight_none (w : κ → ℕ) : weightedSimplexWeight w none = 1 :=
  (rfl)

@[simp]
theorem weightedSimplexWeight_some (w : κ → ℕ) (k : κ) : weightedSimplexWeight w (some k) = w k :=
  (rfl)

theorem weightedSimplexWeight_ne_zero {w : κ → ℕ} (hw : ∀ k, w k ≠ 0) (o : Option κ) :
    weightedSimplexWeight w o ≠ 0 := by
  cases o with
  | none => exact one_ne_zero
  | some k => exact hw k

variable [Fintype κ] [DecidableEq κ] {w : κ → ℕ} {a : ℝ}

/-- **The relation between the normals of the weighted simplex.** The relations between the real
normals `e k` and `-w` of the weighted simplex are the multiples of `-w + ∑ k, w k e k = 0`, with
the weights `(1, w)`. -/
theorem ker_linearCombination_weightedSimplexNormal :
    LinearMap.ker (Fintype.linearCombination ℝ
        fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) =
      ℝ ∙ fun o ↦ (weightedSimplexWeight w o : ℝ) := by
  refine ker_linearCombination_eq_span_singleton surjective_linearCombination_weightedSimplexNormal
    (by simp) ?_ fun h ↦ one_ne_zero (congrFun h none)
  ext k
  simp [Fintype.sum_option, Pi.single_apply]

namespace DelzantQuotient

/-- **The Delzant quotient of the weighted simplex is the weighted projective space `ℙ(1, w)`.**
For `a > 0` and positive weights, the map `[z] ↦ [z]` from the Delzant quotient of the weighted
simplex of size `a`, the quotient of the weighted sphere `|z_none|² + ∑ k, w k |z_k|² = 2a` of
`ℂ^(Option κ)` by the circle acting with the weights `(1, w)`, to the weighted projective space
`ℙ(1, w)` is a homeomorphism. Its inverse sends `[v]` to the class of the positive real scaling of
`v` lying on the weighted sphere. -/
def weightedSimplexHomeomorph (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    DelzantQuotient ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) ≃ₜ
      WeightedProjectiveSpace ℂ (weightedSimplexWeight w) :=
  weightedProjectiveSpaceHomeomorph (i := (Int.castAddHom ℝ).compLeft κ)
    (u := weightedSimplexNormal w) (c := simplexSupport a) (W := weightedSimplexWeight w)
    ker_linearCombination_weightedSimplexNormal
    surjective_linearCombination_int_weightedSimplexNormal
    (by simpa using ha) (weightedSimplexWeight_ne_zero hw)

/-- The homeomorphism `weightedSimplexHomeomorph` sends the class of `z = q + i p` to the weighted
line `[z]`. -/
@[simp]
theorem weightedSimplexHomeomorph_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    weightedSimplexHomeomorph hw ha (mk x) =
      WeightedProjectiveSpace.mk (weightedSimplexWeight w)
        ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
        (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel
          (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w)
          (W := weightedSimplexWeight w) ker_linearCombination_weightedSimplexNormal
          (by simpa using ha.ne') x.property) :=
  weightedProjectiveSpaceHomeomorph_mk _ _ _ _ x

/-- The inverse of `weightedSimplexHomeomorph` sends the weighted line `[z]` of `z = q + i p` to
the class of `(q, p)`. -/
@[simp]
theorem weightedSimplexHomeomorph_symm_mk (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)) :
    (weightedSimplexHomeomorph hw ha).symm
        (WeightedProjectiveSpace.mk (weightedSimplexWeight w)
          ⇑((complexEuclideanEquivRealProd (Option κ)).symm x)
          (complexEuclideanEquivRealProd_symm_ne_zero_of_mem_delzantLevel
            (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w)
            (W := weightedSimplexWeight w) ker_linearCombination_weightedSimplexNormal
            (by simpa using ha.ne') x.property)) =
      mk x :=
  weightedProjectiveSpaceHomeomorph_symm_mk _ _ _ _ x

/-- **The moment map of `ℙ(1, w)`.** Under `weightedSimplexHomeomorph`, the reduced moment map of
the residual torus sends the weighted line `[v]` to the covector with coordinates
`(t ^ w k)² |v_(some k)|² / 2`, where `t > 0` is the real scaling of `v` onto the weighted sphere:
`∑ o, W o (t ^ W o)² |v_o|² = 2a` for the weights `W = (1, w)`. Such a `t` exists and is unique
(`TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`). -/
theorem reducedMomentMap_weightedSimplexHomeomorph_symm_mk_apply (hw : ∀ k, w k ≠ 0)
    (ha : 0 < a) {v : Option κ → ℂ} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hvt : ∑ o, (weightedSimplexWeight w o : ℝ) * (t ^ weightedSimplexWeight w o) ^ 2 *
      ‖v o‖ ^ 2 = 2 * a) (k : κ) :
    reducedMomentMap (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w)
        (c := simplexSupport a) surjective_linearCombination_weightedSimplexNormal
        ((weightedSimplexHomeomorph hw ha).symm (WeightedProjectiveSpace.mk _ v hv))
        (Pi.single k 1 : κ → ℝ) =
      (t ^ w k) ^ 2 * ‖v (some k)‖ ^ 2 / 2 := by
  have h := reducedMomentMap_weightedProjectiveSpaceHomeomorph_symm_mk_apply
    (i := (Int.castAddHom ℝ).compLeft κ) (u := weightedSimplexNormal w) (c := simplexSupport a)
    (W := weightedSimplexWeight w) ker_linearCombination_weightedSimplexNormal
    surjective_linearCombination_int_weightedSimplexNormal
    (by simpa using ha)
    surjective_linearCombination_weightedSimplexNormal (weightedSimplexWeight_ne_zero hw) hv ht
    (by simpa [Fintype.sum_option] using hvt) (some k)
  simp only [weightedSimplexNormal_some, AddMonoidHom.compLeft_single, Int.coe_castAddHom,
    Int.cast_one, simplexSupport_some, add_zero] at h
  exact h

end DelzantQuotient

end TauCeti.Toric
