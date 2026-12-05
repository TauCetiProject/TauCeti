/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.CWComplex.Classical.RealProjective

/-!
# The inclusion `RPⁿ ⊆ RPⁿ⁺¹`

Appending a zero last coordinate is Mathlib's linear isometry
`LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb _) : ℝⁿ⁺¹ → ℝⁿ⁺²`, the zero extension along
`Fin.castLE`. It carries unit vectors to unit vectors
(`TauCeti.RealProjectiveSpace.sphereInclusion`) and commutes with the antipodal map, so it descends
to the sphere-quotient models of real projective space: the inclusion
`TauCeti.RealProjectiveSpace.inclusion n : RPⁿ → RPⁿ⁺¹`, a closed embedding
(`TauCeti.RealProjectiveSpace.isClosedEmbedding_inclusion`). Its image consists of the classes of
the unit vectors whose last coordinate vanishes
(`TauCeti.RealProjectiveSpace.mk_mem_range_inclusion_iff`).

In the CW structure `TauCeti.RealProjectiveSpace.cwComplex (n + 1)`, the cell of dimension `i` is
the set of classes of the unit vectors whose last nonzero coordinate is the `i`-th. So the cells of
dimension at most `n` make up the image of `RPⁿ`
(`TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`): `RPⁿ⁺¹` is `RPⁿ` with one cell of
dimension `n + 1` attached. The inclusion of the `n`-skeleton is `n`-connected, hence so is the
inclusion `RPⁿ → RPⁿ⁺¹` (`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and restricting
cohomology classes from `RPⁿ⁺¹` to `RPⁿ` is injective in every degree `m ≤ n`, with any coefficients
(`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`).

These inclusions model the finite stages of the CW complex `⋃ₙ RPⁿ`. The injectivity of
restriction carries nonzero cup products from `RPⁿ` up to `RPⁿ⁺¹`, and down again in degrees at
most `n`, in the computation of the mod `2` cohomology ring of `RPᴺ`.

## Main declarations

* `TauCeti.RealProjectiveSpace.inclusion`: the inclusion `RPⁿ → RPⁿ⁺¹`.
* `TauCeti.RealProjectiveSpace.mk_mem_range_inclusion_iff`: its image.
* `TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`: `RPⁿ` is the `n`-skeleton of
  `RPⁿ⁺¹`.
* `TauCeti.RealProjectiveSpace.isNConnected_inclusion`: the inclusion is `n`-connected.
* `TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`: restriction from `RPⁿ⁺¹` to
  `RPⁿ` is injective on cohomology in degrees `m ≤ n`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.4 (`RPⁿ⁺¹` as `RPⁿ` with an `(n + 1)`-cell attached), and Section 4.1,
  Corollary 4.12.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- Appending a zero last coordinate, `ℝⁿ⁺¹ → ℝⁿ⁺²`, on unit vectors. -/
def sphereInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  ⟨LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1))) x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map, norm_eq_of_mem_sphere]⟩

@[simp]
theorem coe_sphereInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereInclusion n x : EuclideanSpace ℝ (Fin (n + 2))) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1))) x :=
  (rfl)

theorem sphereInclusion_neg (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereInclusion n (-x) = -sphereInclusion n x :=
  Subtype.ext (LinearIsometry.map_neg _ _)

/-- The only index `j` of `Fin (n + 2)` with `n + 1 ≤ j` is the last one. -/
private theorem eq_last_of_le (j : Fin (n + 2)) (hj : n + 1 ≤ (j : ℕ)) : j = Fin.last (n + 1) :=
  Fin.ext (by have := j.is_lt; rw [Fin.val_last]; omega)

/-- **The inclusion `RPⁿ → RPⁿ⁺¹`**, sending the class of a unit vector `x` to the class of
`(x, 0)` (`TauCeti.RealProjectiveSpace.inclusion_mk`). -/
def inclusion : C(RealProjectiveSpace n, RealProjectiveSpace (n + 1)) where
  toFun := RealProjectiveSpace.lift n (fun x ↦ mk (n + 1) (sphereInclusion n x))
    fun x ↦ by rw [sphereInclusion_neg, mk_neg]
  continuous_toFun := (isQuotientMap_mk n).continuous_iff.2 <|
    ((continuous_mk (n + 1)).comp <|
      ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).continuous.comp
        continuous_subtypeVal).subtype_mk _).congr fun x ↦
        (RealProjectiveSpace.lift_mk n _ _ x).symm

/-- The inclusion `RPⁿ → RPⁿ⁺¹` sends the class of a unit vector `x` to the class of `(x, 0)`. -/
@[simp]
theorem inclusion_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    inclusion n (mk n x) = mk (n + 1) (sphereInclusion n x) :=
  RealProjectiveSpace.lift_mk n _ _ x

/-- The inclusion `RPⁿ → RPⁿ⁺¹` is injective: if `(x, 0) = ±(y, 0)` then `x = ±y`. -/
theorem inclusion_injective : Function.Injective (inclusion n) := by
  intro p q h
  induction p using RealProjectiveSpace.inductionOn with | h x => ?_
  induction q using RealProjectiveSpace.inductionOn with | h y => ?_
  rw [inclusion_mk, inclusion_mk, mk_eq_mk_iff, ← sphereInclusion_neg] at h
  have hinj : Function.Injective (sphereInclusion n) := fun x y hxy ↦ Subtype.ext
    ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).injective
      (congrArg Subtype.val hxy))
  exact (mk_eq_mk_iff n x y).2 (h.imp (fun h ↦ hinj h) fun h ↦ hinj h)

/-- The inclusion `RPⁿ → RPⁿ⁺¹` is a closed embedding. -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding (inclusion n) :=
  (inclusion n).continuous.isClosedEmbedding (inclusion_injective n)

/-- **The image of `RPⁿ` in `RPⁿ⁺¹`** consists of the classes of the unit vectors whose last
coordinate vanishes. -/
theorem mk_mem_range_inclusion_iff (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    mk (n + 1) y ∈ range (inclusion n) ↔
      (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    induction p using RealProjectiveSpace.inductionOn with | h x => ?_
    rw [inclusion_mk, eq_comm, mk_eq_mk_iff] at hp
    rcases hp with rfl | rfl
    · exact EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le _ _ (Fin.val_last _).ge
    · rw [coe_neg_sphere, PiLp.neg_apply, neg_eq_zero, coe_sphereInclusion]
      exact EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le _ _ (Fin.val_last _).ge
  · intro hy
    have hv := EuclideanSpace.piLpExtendByZero_castLEEmb_take (Nat.le_succ (n + 1)) fun j hj ↦ by
      rwa [eq_last_of_le n j hj]
    refine ⟨mk n ⟨EuclideanSpace.take (Nat.le_succ (n + 1)) y, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm,
        ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).norm_map,
        hv, norm_eq_of_mem_sphere]
    · rw [inclusion_mk]
      exact congrArg (mk (n + 1)) (Subtype.ext hv)

/-- **`RPⁿ` is the `n`-skeleton of `RPⁿ⁺¹`**: the cells of `RPⁿ⁺¹` of dimension at most `n` make up
the image of the inclusion `RPⁿ → RPⁿ⁺¹`. -/
theorem skeletonLT_eq_range_inclusion :
    letI := cwComplex (n + 1)
    (skeletonLT (univ : Set (RealProjectiveSpace (n + 1))) (n + 1) :
      Set (RealProjectiveSpace (n + 1))) = range (inclusion n) := by
  let := cwComplex (n + 1)
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  ext p
  obtain ⟨y, rfl⟩ := mk_surjective (n + 1) p
  rw [mk_mem_range_inclusion_iff]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain ⟨i, rfl, hji⟩ := exists_openCell_cwComplex_eq j
    rw [hji, mk_mem_openCell_iff] at hj
    have hi : (i : ℕ) < n + 1 := by exact_mod_cast hm
    exact hj.2 _ (Fin.lt_def.2 (by rw [Fin.val_last]; exact hi))
  · intro hy
    obtain ⟨i, hi, hyi⟩ := exists_lt_mk_mem_openCell y (k := n + 1) fun j hj ↦ by
      rwa [eq_last_of_le n j hj]
    obtain ⟨j, hj⟩ := exists_openCell_cwComplex_eq_openCell i
    exact ⟨i, by exact_mod_cast hi, j, hj ▸ hyi⟩

/-- **The inclusion `RPⁿ → RPⁿ⁺¹` is `n`-connected**: it is the inclusion of the `n`-skeleton of
the CW structure of `RPⁿ⁺¹`. -/
theorem isNConnected_inclusion : (inclusion n).IsNConnected n :=
  letI := cwComplex (n + 1)
  isNConnected_of_range_eq_skeletonLT (isClosedEmbedding_inclusion n).isEmbedding rfl
    (skeletonLT_eq_range_inclusion n).symm

/-- **Restriction from `RPⁿ⁺¹` to `RPⁿ` is injective on cohomology up to degree `n`**: for every
coefficient ring `R`, every `R`-module `M` and every `m ≤ n`, the inclusion `RPⁿ → RPⁿ⁺¹` induces a
monomorphism `Hᵐ(RPⁿ⁺¹; M) → Hᵐ(RPⁿ; M)`. -/
theorem mono_singularCohomologyMap_inclusion (R : Type) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ n) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (inclusion n)) m) :=
  (isNConnected_inclusion n).mono_singularCohomologyMap R k M hm

end TauCeti.RealProjectiveSpace
