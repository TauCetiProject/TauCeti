/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.SphereBundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Submersion
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.AlgebraicTopology.Singular.SpecialUnitary

/-!
# The height function of `S^(2n+1)` pulled back to `SU(1 + n)`

For `n ≥ 1` the evaluation map `π : SU(1 + n) → S^(2n+1)`, `A ↦ A e₀`, on the first coordinate
vector `e₀` of `ℂ^(1 + n)`, is a smooth fibre bundle with fibre `SU(n)`
(`TauCeti.contMDiffFiberBundle_specialUnitarySphereAtlas`). For a unit vector `v` of `ℂ^(1 + n)`
consider the height function `h_v(x) = ⟪x, v⟫_ℝ = Re ⟪v, x⟫` of the sphere and its pullback

`f_v(A) = h_v(A e₀) = Re ⟪v, A e₀⟫` (`TauCeti.specialUnitaryHeight v`)

to `SU(1 + n)`. The height `h_v` is a Morse function with the two poles `±v` as its critical points,
of Morse indices `2n + 1` at `v` and `0` at `-v`. Since `π` is a submersion
(`TauCeti.isRegularPoint_specialUnitarySphereMap`) whose fibres are connected, being translates of
`SU(n)`, the pullback `f_v` is a Morse–Bott function
(`TauCeti.isMorseBottFamily_specialUnitaryHeight`). Its critical set is `π⁻¹{v, -v}`, the two
fibres over the poles, each a copy of `SU(n)`
(`TauCeti.criticalPoints_specialUnitaryHeight`), and its Morse index is `2n + 1` along the fibre
over `v` and `0` along the fibre over `-v`
(`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_self`,
`TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_neg`).

For `n = 2` this is the Morse–Bott function on `SU(3)` pulled back from `S⁵` along
`SU(2) → SU(3) → S⁵`: its two critical manifolds are copies of `SU(2) ≅ S³`, of indices `0` and `5`.
Index plus dimension of the fibre over `v` is `5 + 3 = 8 = dim SU(3)`, so its coindex is `0`.
This Morse–Bott function is perfect: each copy of `S³` contributes `1 + t³`, shifted by its index,
so its Morse–Bott count is `(1 + t³) + t⁵ (1 + t³)`, which is the Poincaré polynomial of `SU(3)`
(`TauCeti.morseBottCount_specialUnitaryHeight`). Here the Betti numbers of `SU(3)` come from the
Serre filtration of the same bundle (`TauCeti.bettiNumber_specialUnitaryGroup_three`).

## Main definitions

* `TauCeti.specialUnitaryHeight v`: the function `A ↦ Re ⟪v, A e₀⟫` on `SU(1 + n)`.

## Main results

* `TauCeti.criticalPoints_specialUnitaryHeight`: its critical set is `π⁻¹{v, -v}`.
* `TauCeti.isMorseBottFamily_specialUnitaryHeight`: it is a Morse–Bott function, with the fibres of
  `π` over the poles `±v` as its critical submanifolds.
* `TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_self`,
  `TauCeti.manifoldMorseIndex_specialUnitaryHeight_of_eq_neg`: its Morse index is `2n + 1` along
  the fibre over `v` and `0` along the fibre over `-v`.
* `TauCeti.index_isMorseBottFamily_specialUnitaryHeight`: the same indices, as the indices of the
  pieces of the Morse–Bott family.
* `TauCeti.morseBottCount_specialUnitaryHeight`: for `n = 2` its Morse–Bott count is the sequence
  of Betti numbers of `SU(3)`, so it is a perfect Morse–Bott function.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.2 (the fibre bundles
  `SU(n) → SU(n + 1) → S^(2n+1)`).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {n : ℕ}

/-- The **height function pulled back to `SU(1 + n)`**: `A ↦ ⟪A e₀, v⟫_ℝ = Re ⟪v, A e₀⟫`, the
height function `TauCeti.sphereHeight v` of the unit sphere of `ℂ^(1 + n)` composed with the
evaluation map `A ↦ A e₀` (`TauCeti.specialUnitarySphereMap`). -/
def specialUnitaryHeight (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    specialUnitaryGroup (Fin (1 + n)) ℂ → ℝ :=
  sphereHeight v ∘ specialUnitarySphereMap n

theorem specialUnitaryHeight_def (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    specialUnitaryHeight v = sphereHeight v ∘ specialUnitarySphereMap n :=
  (rfl)

@[simp]
theorem specialUnitaryHeight_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1)
    (A : specialUnitaryGroup (Fin (1 + n)) ℂ) :
    specialUnitaryHeight v A = ⟪(specialUnitarySphereMap n A : EuclideanSpace ℂ (Fin (1 + n))),
      (v : EuclideanSpace ℂ (Fin (1 + n)))⟫_ℝ :=
  sphereHeight_apply v _

/-- The pullback height function is smooth. -/
theorem contMDiff_specialUnitaryHeight (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :
    ContMDiff (specialUnitaryGroup.model (Fin (1 + n)) ℂ) 𝓘(ℝ) ∞ (specialUnitaryHeight v) :=
  (isMorse_sphereHeight v).contMDiff.comp contMDiff_specialUnitarySphereMap

section Pullback

variable [NeZero n] (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1)

/-- **The critical set of the pullback height function** is `π⁻¹{v, -v}`, the union of the fibres
of `A ↦ A e₀` over the two poles. -/
theorem criticalPoints_specialUnitaryHeight :
    criticalPoints (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) =
      specialUnitarySphereMap n ⁻¹' {v, -v} := by
  ext A
  rw [specialUnitaryHeight_def,
    (isRegularPoint_specialUnitarySphereMap A).mem_criticalPoints_comp_iff
      (contMDiff_specialUnitarySphereMap.mdifferentiableAt (by simp))
      ((isMorse_sphereHeight v).contMDiff.mdifferentiableAt (by simp)), criticalPoints_sphereHeight]
  rfl

/-- **The pullback height function is Morse–Bott.** The fibres of `A ↦ A e₀` over the two critical
points `±v` of the height function, with their regular-fibre atlases, exhibit
`TauCeti.specialUnitaryHeight v` as a Morse–Bott function on `SU(1 + n)`. Each fibre is a copy of
`SU(n)`; for `n = 2` these are the two critical copies of `SU(2) ≅ S³` in `SU(3)`. -/
theorem isMorseBottFamily_specialUnitaryHeight :
    letI (p : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) := regularFiberChartedSpace
      (by simp) contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
      (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)
    IsMorseBottFamily (fun p : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v) ↦
      SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_coe_regularFiber (by simp)
        contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
        (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)))
      (specialUnitaryHeight v) :=
  (isMorse_sphereHeight v).isMorseBottFamily_comp contMDiff_specialUnitarySphereMap
    isRegularPoint_specialUnitarySphereMap fun p _ ↦ by
      obtain ⟨A, rfl⟩ := surjective_specialUnitarySphereMap (𝕜 := ℂ) p
      exact (isPathConnected_specialUnitarySphereMap_preimage_singleton A).isConnected

/-- The Morse index of the pullback height function at a critical point `A` is the Morse index of
the height function at the pole `A e₀`. -/
private theorem manifoldMorseIndex_specialUnitaryHeight
    {A : specialUnitaryGroup (Fin (1 + n)) ℂ}
    (hA : specialUnitarySphereMap n A ∈ criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      manifoldMorseIndex (𝓡 (2 * n + 1)) (sphereHeight v) (specialUnitarySphereMap n A) :=
  (isRegularPoint_specialUnitarySphereMap A).manifoldMorseIndex_comp
    ((isMorse_sphereHeight v).contMDiff.of_le (by simp) _)
    (contMDiff_specialUnitarySphereMap.of_le (by simp) _) hA

/-- **The fibre over `v` has index `2n + 1`.** At every `A ∈ SU(1 + n)` with `A e₀ = v`, the Morse
index of the pullback height function is `2n + 1`: the fibre over `v` is its maximum. -/
theorem manifoldMorseIndex_specialUnitaryHeight_of_eq_self
    {A : specialUnitaryGroup (Fin (1 + n)) ℂ} (hA : specialUnitarySphereMap n A = v) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      2 * n + 1 := by
  rw [manifoldMorseIndex_specialUnitaryHeight v (by simp [hA]), hA,
    manifoldMorseIndex_sphereHeight_self]

/-- **The fibre over `-v` has index `0`.** At every `A ∈ SU(1 + n)` with `A e₀ = -v`, the Morse
index of the pullback height function is `0`: the fibre over `-v` is its minimum. -/
theorem manifoldMorseIndex_specialUnitaryHeight_of_eq_neg
    {A : specialUnitaryGroup (Fin (1 + n)) ℂ} (hA : specialUnitarySphereMap n A = -v) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + n)) ℂ) (specialUnitaryHeight v) A =
      0 := by
  rw [manifoldMorseIndex_specialUnitaryHeight v (by simp [hA]), hA,
    manifoldMorseIndex_sphereHeight_neg]

/-- **The indices of the two critical fibres.** As a piece of the Morse–Bott family
`TauCeti.isMorseBottFamily_specialUnitaryHeight`, the fibre over the pole `v` has index `2n + 1`
and the fibre over `-v` has index `0`. -/
theorem index_isMorseBottFamily_specialUnitaryHeight
    (a : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) :
    letI (p : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) := regularFiberChartedSpace
      (by simp) contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
      (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)
    (isMorseBottFamily_specialUnitaryHeight v).index a = if a.val = v then 2 * n + 1 else 0 := by
  let _ (p : criticalPoints (𝓡 (2 * n + 1)) (sphereHeight v)) := regularFiberChartedSpace
    (by simp) contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
    (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)
  set h := isMorseBottFamily_specialUnitaryHeight v
  have ha : specialUnitarySphereMap n ((h.nonempty a).some : _) = a.val :=
    (h.nonempty a).some.property
  have hcrit : a.val ∈ ({v, -v} : Set _) := by
    rw [← criticalPoints_sphereHeight (n := 2 * n + 1) v]
    exact a.property
  rw [h.index_def, SmoothEmbedding.ofIsSmoothEmbedding_apply]
  split_ifs with hv
  · exact manifoldMorseIndex_specialUnitaryHeight_of_eq_self v (ha.trans hv)
  · exact manifoldMorseIndex_specialUnitaryHeight_of_eq_neg v (ha.trans (hcrit.resolve_left hv))

end Pullback

/-! ### `SU(3)`: a perfect Morse–Bott function -/

section SpecialUnitaryThree

variable (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) (k : Type) [Ring k]
  [StrongRankCondition k]

/-- **The Morse–Bott function on `SU(3)` is perfect.** Over a ring with the strong rank condition,
the Morse–Bott count `∑ₐ b_{j - λ_a}(S a; k)` of the height function of `S⁵` pulled back to
`SU(3)` is the `j`-th Betti number of `SU(3)`. Its two critical manifolds are copies of
`SU(2) ≅ S³`, of indices `0` and `5`, so the count is `1` in the degrees `0`, `3` (the fibre over
`-v`) and `5`, `8` (the fibre over `v`) and `0` otherwise: `(1 + t³) + t⁵ (1 + t³)`, the Poincaré
polynomial of `SU(3)`. -/
theorem morseBottCount_specialUnitaryHeight (j : ℕ) :
    letI (p : criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v)) := regularFiberChartedSpace
      (by simp) contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
      (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)
    (isMorseBottFamily_specialUnitaryHeight v).morseBottCount k j =
      bettiNumber k (specialUnitaryGroup (Fin 3) ℂ) j := by
  let _ (p : criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v)) := regularFiberChartedSpace
    (by simp) contMDiff_specialUnitarySphereMap BoundarylessManifold.isInteriorPoint
    (isRegularValue_iff.2 fun A _ ↦ isRegularPoint_specialUnitarySphereMap A) (c := p.val)
  have hv : v ∈ criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v) := by simp
  have hnv : -v ∈ criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v) := by simp
  -- The pieces are indexed by the two poles.
  let e : Bool → criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v) :=
    fun b ↦ if b then ⟨v, hv⟩ else ⟨-v, hnv⟩
  have he : Function.Bijective e := by
    refine ⟨fun b c hbc ↦ ?_, fun a ↦ ?_⟩
    · have hne := ne_neg_of_mem_unit_sphere ℝ v
      cases b <;> cases c <;> simp_all [e, Subtype.ext_iff]
    · have : a.val ∈ ({v, -v} : Set _) := by
        rw [← criticalPoints_sphereHeight (n := 2 * 2 + 1) v]
        exact a.property
      rcases this with h' | h'
      · exact ⟨true, Subtype.ext h'.symm⟩
      · exact ⟨false, Subtype.ext h'.symm⟩
  have : Fintype (criticalPoints (𝓡 (2 * 2 + 1)) (sphereHeight v)) :=
    Fintype.ofBijective e he
  rw [(isMorseBottFamily_specialUnitaryHeight v).morseBottCount_eq_sum, Finset.sum_filter,
    ← Fintype.sum_bijective e he _ _ fun _ ↦ rfl, Fintype.sum_bool]
  simp only [e, ite_true, ite_false, Bool.false_eq_true,
    index_isMorseBottFamily_specialUnitaryHeight, bettiNumber_specialUnitarySphereMap_fiber,
    bettiNumber_specialUnitaryGroup_two, (ne_neg_of_mem_unit_sphere ℝ v).symm,
    bettiNumber_specialUnitaryGroup_three]
  norm_cast
  split_ifs <;> omega

end SpecialUnitaryThree

end TauCeti
