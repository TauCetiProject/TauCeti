/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.BottSamelson.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Topology.Connected.TypeTags

/-!
# Fixed points, connectedness and convexity for the word `121` Bott–Samelson manifold

The Bott–Samelson variety of the word `121` is

`X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}`,

with `L₁, L` lines and `P` a plane of `ℂ³` and `P₀ = span(e₀, e₁)`, modelled by triples
`([v₁], [m], [v])` of points of `ℂP²` with `P = ker m` (`TauCeti.BottSamelson.variety`). The torus
`T = (ℝ / 2πℤ)³` acts on it through the diagonal unitary matrices
(`TauCeti.BottSamelson.instMulActionAngleTorusVariety`), and for positive weights `a, b, c` this
action is Hamiltonian for the symplectic form `ω = a σ₁ + b σ₂ + c σ₁` with moment map
`μ = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)`
(`TauCeti.BottSamelson.hamiltonianTorusData_varietyForm`). This file supplies the two remaining
inputs of the Atiyah–Guillemin–Sternberg convexity theorem for `(X, ω, μ)` and applies it.

**Fixed points.** A point of `ℂP²` fixed by every diagonal unitary matrix is a coordinate point
`[eᵢ]`: the matrix `diag(-1, 1, 1)`, up to the position of `-1`, changes the sign of one
coordinate of a representative and fixes the others. So the fixed points of `T` on `X` are the
triples `([eᵢ], [eₗ], [eⱼ])` of coordinate points satisfying the incidences, `i ≠ 2`, `l ≠ i` and
`l ≠ j`. There are exactly eight of them
(`TauCeti.BottSamelson.fixedPoints_variety`, `TauCeti.BottSamelson.ncard_fixedPoints_variety`),
the points `TauCeti.BottSamelson.fixedPoint k`, listed in the order of the rows of
`TauCeti.BottSamelson.fixedMoment`: in the notation `ij = span(eᵢ, eⱼ)` with coordinates counted
from `1`, they are the flags

`(e₁, 12, e₁)`, `(e₁, 12, e₂)`, `(e₁, 13, e₁)`, `(e₁, 13, e₃)`,
`(e₂, 12, e₁)`, `(e₂, 12, e₂)`, `(e₂, 23, e₂)`, `(e₂, 23, e₃)`,

and the moment value of `fixedPoint k` is the row `fixedMoment a b c k`
(`TauCeti.BottSamelson.varietyMoment_fixedPoint`).

**Connectedness.** The variety is connected (`TauCeti.BottSamelson.instConnectedSpaceVariety`).
Its three incidence conditions `v₁ 2 = 0`, `m ⬝ v₁ = 0` and `m ⬝ v = 0` are linear in each
representative separately, so moving one representative along a segment, or the two copies of
`v₁` together, stays in `X` as long as the segment avoids `0`, which it does between
representatives of distinct points. Three such moves join `([v₁], [m], [v])` to
`([v₁], [m], [v₁])`, then to `([v₁], [e₂], [v₁])`, and then to the fixed point `([e₀], [e₂], [e₀])`.

**Convexity.** With these inputs the convexity theorem
(`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`) identifies the image of
`μ` with the convex hull of the moment values of the fixed points
(`TauCeti.BottSamelson.range_varietyMoment_eq_convexHull_image_fixedPoints`), which are the eight
rows of `fixedMoment` (`TauCeti.BottSamelson.varietyMoment_image_fixedPoints`). This recovers the
hexagon `TauCeti.BottSamelson.range_varietyMoment` through the symplectic route. The theorem also
gives what the explicit computation of the image does not: every fibre of `μ` is connected
(`TauCeti.BottSamelson.isPreconnected_preimage_varietyMoment`).

## Main definitions

* `TauCeti.BottSamelson.fixedPoint`: the eight torus-fixed points of `X`.

## Main results

* `TauCeti.BottSamelson.fixedPoints_variety`, `TauCeti.BottSamelson.ncard_fixedPoints_variety`: the
  fixed points of the torus on `X` are exactly the eight points `fixedPoint k`.
* `TauCeti.BottSamelson.varietyMoment_fixedPoint`,
  `TauCeti.BottSamelson.varietyMoment_image_fixedPoints`: their moment values are the rows of
  `fixedMoment`.
* `TauCeti.BottSamelson.isPreconnected_variety`, `TauCeti.BottSamelson.instConnectedSpaceVariety`:
  the variety is connected.
* `TauCeti.BottSamelson.range_varietyMoment_eq_convexHull_image_fixedPoints`: for positive weights,
  the image of `μ` is the convex hull of the moment values of the fixed points.
* `TauCeti.BottSamelson.isPreconnected_preimage_varietyMoment`: for positive weights, the fibres of
  `μ` are connected.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 and §4.1.
-/

public section

noncomputable section

open Projectivization Set _root_.Matrix
open scoped Manifold ContDiff Real LinearAlgebra.Projectivization

namespace TauCeti.BottSamelson

variable {a b c : ℝ}

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The fixed points -/

/-- The coordinates `(i, l, j)` of the eight torus-fixed points `([eᵢ], [eₗ], [eⱼ])` of the word
`121` Bott–Samelson variety, the flags `(span eᵢ, ker eₗ^*, span eⱼ)`, in the order of the rows of
`TauCeti.BottSamelson.fixedMoment`. -/
def fixedPointCoords : Fin 8 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 2, 0), (0, 2, 1), (0, 1, 0), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 0, 1), (1, 0, 2)]

/-- The coordinates of the eight fixed points, listed in the order of `fixedMoment`. -/
theorem fixedPointCoords_def :
    fixedPointCoords =
      ![(0, 2, 0), (0, 2, 1), (0, 1, 0), (0, 1, 2), (1, 2, 0), (1, 2, 1), (1, 0, 1), (1, 0, 2)] :=
  (rfl)

/-- The triples of coordinates `(i, l, j)` satisfying the incidences `i ≠ 2`, `l ≠ i` and `l ≠ j`
are exactly the coordinates of the eight fixed points. -/
theorem exists_fixedPointCoords_eq_iff (i l j : Fin 3) :
    (∃ k, fixedPointCoords k = (i, l, j)) ↔ i ≠ 2 ∧ l ≠ i ∧ l ≠ j := by
  revert i l j
  decide

/-- The coordinates of the fixed points are pairwise distinct. -/
theorem fixedPointCoords_injective : Function.Injective fixedPointCoords := by
  decide

/-- The triple of coordinate points `([eᵢ], [eₗ], [eⱼ])` lies in the variety exactly when
`i ≠ 2`, `l ≠ i` and `l ≠ j`. -/
private theorem mk_single_mem_variety_iff (i l j : Fin 3) :
    (mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp), mk ℂ (Pi.single l 1 : Fin 3 → ℂ) (by simp),
      mk ℂ (Pi.single j 1 : Fin 3 → ℂ) (by simp)) ∈ variety ↔ i ≠ 2 ∧ l ≠ i ∧ l ≠ j := by
  simp [dotProduct_single, Pi.single_apply, eq_comm]

/-- The **eight torus-fixed points** of the word `121` Bott–Samelson variety: `fixedPoint k` is the
triple of coordinate points `([eᵢ], [eₗ], [eⱼ])` for `(i, l, j) = fixedPointCoords k`, the flag
`(span eᵢ, ker eₗ^*, span eⱼ)`. -/
def fixedPoint (k : Fin 8) : variety :=
  ⟨(mk ℂ (Pi.single (fixedPointCoords k).1 1 : Fin 3 → ℂ) (by simp),
    mk ℂ (Pi.single (fixedPointCoords k).2.1 1 : Fin 3 → ℂ) (by simp),
    mk ℂ (Pi.single (fixedPointCoords k).2.2 1 : Fin 3 → ℂ) (by simp)),
    (mk_single_mem_variety_iff _ _ _).2 ((exists_fixedPointCoords_eq_iff _ _ _).1 ⟨k, rfl⟩)⟩

/-- The fixed point `fixedPoint k` is the triple of coordinate points of `fixedPointCoords k`. -/
theorem coe_fixedPoint (k : Fin 8) :
    (fixedPoint k : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) =
      (mk ℂ (Pi.single (fixedPointCoords k).1 1 : Fin 3 → ℂ) (by simp),
        mk ℂ (Pi.single (fixedPointCoords k).2.1 1 : Fin 3 → ℂ) (by simp),
        mk ℂ (Pi.single (fixedPointCoords k).2.2 1 : Fin 3 → ℂ) (by simp)) :=
  (rfl)

/-- Distinct coordinates give distinct coordinate points of `ℂP²`. -/
private theorem mk_single_injective :
    Function.Injective fun i : Fin 3 ↦ mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp) := by
  intro i j h
  obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h
  by_contra hij
  simpa [Pi.single_apply, hij] using congrFun hr i

/-- The eight fixed points are pairwise distinct. -/
theorem fixedPoint_injective : Function.Injective fixedPoint := by
  intro k k' h
  have h' := congrArg Subtype.val h
  simp only [coe_fixedPoint, Prod.mk.injEq] at h'
  exact fixedPointCoords_injective (Prod.ext (mk_single_injective h'.1)
    (Prod.ext (mk_single_injective h'.2.1) (mk_single_injective h'.2.2)))

/-- A coordinate point `[eᵢ]` of `ℂP²` is fixed by every diagonal unitary matrix. -/
private theorem smul_mk_single (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) (i : Fin 3) :
    UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) •
        mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp) =
      mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp) := by
  rw [Projectivization.smul_mk, mk_eq_mk_iff']
  refine ⟨((θ.toAdd i).toCircle : ℂ), funext fun j ↦ ?_⟩
  rw [UnitaryGroup.toGL_smul, coe_unitaryAngleTorusHom, mulVec_diagonal]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- **The fixed points of the diagonal torus on `ℂP²` are the coordinate points.** A point of
`ℂP²` fixed by every diagonal unitary matrix `diag(e^{iθₖ})` is a coordinate point `[eᵢ]`. -/
private theorem exists_eq_mk_single_of_forall_smul_eq {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : ∀ θ : Multiplicative (Fin 3 → AddCircle (2 * π)),
      UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • p = p) :
    ∃ i, p = mk ℂ (Pi.single i 1 : Fin 3 → ℂ) (by simp) := by
  induction p with | h v hv => ?_
  -- The matrix `diag(-1 at k, 1 elsewhere)`, the class of `π eₖ`, rescales `v` only when `v` has
  -- no nonzero coordinate besides `vₖ`.
  have key (k j : Fin 3) (hjk : j ≠ k) (hk : v k ≠ 0) : v j = 0 := by
    have h := hp (Multiplicative.ofAdd fun l ↦ ((Pi.single k π : Fin 3 → ℝ) l : AddCircle (2 * π)))
    rw [Projectivization.smul_mk, eq_comm, mk_eq_mk_iff'] at h
    obtain ⟨r, hr⟩ := h
    rw [UnitaryGroup.toGL_smul, coe_unitaryAngleTorusHom_ofAdd_coe] at hr
    have hk' := congrFun hr k
    have hj' := congrFun hr j
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Pi.single_eq_same,
      Complex.exp_pi_mul_I, Pi.single_eq_of_ne hjk, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] at hk' hj'
    have hr' : r = -1 := by
      have h' := mul_right_cancel₀ hk (show -r * v k = 1 * v k by linear_combination hk')
      linear_combination -h'
    rw [hr'] at hj'
    linear_combination -hj' / 2
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨i, (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨v i, funext fun j ↦ ?_⟩⟩
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, key i j hj hi]

/-- **The torus-fixed points of the word `121` Bott–Samelson variety.** The points of `X` fixed by
the torus `T = (ℝ / 2πℤ)³` are exactly the eight points `fixedPoint k`, the triples of coordinate
points satisfying the incidences. -/
theorem fixedPoints_variety :
    MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety =
      range fixedPoint := by
  ext x
  rw [MulAction.mem_fixedPoints, mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨p₁, p₂, p₃⟩, hmem⟩ := x
    have h (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) :=
      congrArg Subtype.val (hx θ)
    simp only [coe_smul_variety, Prod.mk.injEq] at h
    obtain ⟨i, rfl⟩ := exists_eq_mk_single_of_forall_smul_eq fun θ ↦ (h θ).1
    obtain ⟨l, rfl⟩ := exists_eq_mk_single_of_forall_smul_eq fun θ ↦ by
      simpa using (h θ⁻¹).2.1
    obtain ⟨j, rfl⟩ := exists_eq_mk_single_of_forall_smul_eq fun θ ↦ (h θ).2.2
    obtain ⟨k, hk⟩ := (exists_fixedPointCoords_eq_iff i l j).2
      ((mk_single_mem_variety_iff i l j).1 hmem)
    refine ⟨k, Subtype.ext ?_⟩
    simp only [coe_fixedPoint, hk]
  · rintro ⟨k, rfl⟩ θ
    refine Subtype.ext ?_
    simp only [coe_smul_variety, coe_fixedPoint, smul_mk_single]

/-- **The torus has exactly eight fixed points** on the word `121` Bott–Samelson variety. -/
theorem ncard_fixedPoints_variety :
    (MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety).ncard = 8 := by
  rw [fixedPoints_variety, ncard_range_of_injective fixedPoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable (a b c) in
/-- **The moment values of the fixed points** are the rows of the table `fixedMoment`. -/
@[simp]
theorem varietyMoment_fixedPoint (k : Fin 8) :
    varietyMoment a b c (fixedPoint k) = fixedMoment a b c k := by
  funext i
  rw [fixedPoint, varietyMoment_mk]
  fin_cases k <;> fin_cases i <;>
    simp [fixedPointCoords_def, fixedMoment_def, Fin.sum_univ_three, Pi.single_apply]

variable (a b c) in
/-- The moment values of the torus-fixed points of the variety are the eight rows of
`fixedMoment`. -/
theorem varietyMoment_image_fixedPoints :
    varietyMoment a b c '' MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π)))
      variety = range (fixedMoment a b c) := by
  rw [fixedPoints_variety, ← range_comp]
  exact congrArg range (funext (varietyMoment_fixedPoint a b c))

/-! ### Connectedness -/

/-- **Segments between representatives.** Let `S ⊆ ℂP²` contain the class of every nonzero point
`(1 - t) u + t w` of the real line through two nonzero vectors `u` and `w`. Then `[u]` and `[w]` lie
in a preconnected subset of `S`: the point `[u]` if `[u] = [w]`, and otherwise the classes of the
whole line, which then avoids `0`. -/
private theorem exists_isPreconnected_of_forall_mk_mem {u w : Fin 3 → ℂ} (hu : u ≠ 0)
    (hw : w ≠ 0) {S : Set (ℙ ℂ (Fin 3 → ℂ))}
    (hS : ∀ (t : ℝ) (h : ((1 - t : ℝ) : ℂ) • u + (t : ℂ) • w ≠ 0), mk ℂ _ h ∈ S) :
    ∃ C ⊆ S, IsPreconnected C ∧ mk ℂ u hu ∈ C ∧ mk ℂ w hw ∈ C := by
  have h₀ : mk ℂ u hu ∈ S := by simpa using hS 0 (by simpa using hu)
  by_cases huw : mk ℂ u hu = mk ℂ w hw
  · exact ⟨{mk ℂ u hu}, singleton_subset_iff.2 h₀, isPreconnected_singleton, rfl, huw.symm⟩
  -- Between representatives of distinct points the line avoids `0`.
  have hne (t : ℝ) : ((1 - t : ℝ) : ℂ) • u + (t : ℂ) • w ≠ 0 := by
    intro h
    have ht : (1 - t : ℂ) ≠ 0 := by
      intro ht
      obtain rfl : t = 1 := by exact_mod_cast (sub_eq_zero.1 ht).symm
      simp [hw] at h
    push_cast at h
    refine huw ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨-(t / (1 - t)), smul_right_injective _ ht ?_⟩)
    beta_reduce
    rw [smul_smul, eq_neg_of_add_eq_zero_left h, ← neg_smul, mul_neg, mul_div_cancel₀ _ ht]
  refine ⟨range fun t : ℝ ↦ mk ℂ _ (hne t), ?_, isPreconnected_range ?_, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact hS t (hne t)
  · exact Projectivization.continuous_mk (by fun_prop) hne
  · simp
  · simp

/-- **The word `121` Bott–Samelson variety is connected**, as a subset of `ℂP² × ℂP² × ℂP²`. Three
moves along segments of representatives join every point `([v₁], [m], [v])` to the fixed point
`([e₀], [e₂], [e₀])`: first `v` to `v₁`, then `m` to `e₂`, then both copies of `v₁` to `e₀`. -/
theorem isPreconnected_variety : IsPreconnected variety := by
  set e₀ : Fin 3 → ℂ := Pi.single 0 1
  set e₂ : Fin 3 → ℂ := Pi.single 2 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  have he₂ : e₂ ≠ 0 := by simp [e₂]
  refine isPreconnected_of_forall (mk ℂ e₀ he₀, mk ℂ e₂ he₂, mk ℂ e₀ he₀) fun y hy ↦ ?_
  obtain ⟨y₁, y₂, y₃⟩ := y
  induction y₁ with | h v₁ hv₁ => ?_
  induction y₂ with | h m hm => ?_
  induction y₃ with | h v hv => ?_
  obtain ⟨h₁, h₂, h₃⟩ := (mk_mem_variety_iff hv₁ hm hv).1 hy
  -- Move `v` to `v₁` inside the plane `ker m`.
  obtain ⟨C₁, hC₁, hC₁c, hv, hv₁'⟩ := exists_isPreconnected_of_forall_mk_mem hv hv₁
    (S := {p | (mk ℂ v₁ hv₁, mk ℂ m hm, p) ∈ variety}) fun t h ↦ by
      simp [dotProduct_add, dotProduct_smul, h₁, h₂, h₃]
  -- Move `m` to `e₂`, through the planes containing `v₁`.
  obtain ⟨C₂, hC₂, hC₂c, hm', he₂'⟩ := exists_isPreconnected_of_forall_mk_mem hm he₂
    (S := {p | (mk ℂ v₁ hv₁, p, mk ℂ v₁ hv₁) ∈ variety}) fun t h ↦ by
      simp [add_dotProduct, smul_dotProduct, e₂, single_dotProduct, h₁, h₂]
  -- Move `v₁` to `e₀` inside `P₀ = ker e₂`, in the first and the third factor together.
  obtain ⟨C₃, hC₃, hC₃c, hv₁'', he₀'⟩ := exists_isPreconnected_of_forall_mk_mem hv₁ he₀
    (S := {p | (p, mk ℂ e₂ he₂, p) ∈ variety}) fun t h ↦ by
      simp [e₂, e₀, single_dotProduct, h₁]
  set f₁ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (mk ℂ v₁ hv₁, mk ℂ m hm, p)
  set f₂ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (mk ℂ v₁ hv₁, p, mk ℂ v₁ hv₁)
  set f₃ := fun p : ℙ ℂ (Fin 3 → ℂ) ↦ (p, mk ℂ e₂ he₂, p)
  have hc₁ : Continuous f₁ := by fun_prop
  have hc₂ : Continuous f₂ := by fun_prop
  have hc₃ : Continuous f₃ := by fun_prop
  refine ⟨f₁ '' C₁ ∪ f₂ '' C₂ ∪ f₃ '' C₃, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset ?_ ?_) ?_ <;> rintro _ ⟨p, hp, rfl⟩
    exacts [hC₁ hp, hC₂ hp, hC₃ hp]
  · exact Or.inr (mem_image_of_mem f₃ he₀')
  · exact Or.inl (Or.inl (mem_image_of_mem f₁ hv))
  · exact ((hC₁c.image f₁ hc₁.continuousOn).union _ (mem_image_of_mem f₁ hv₁')
      (mem_image_of_mem f₂ hm') (hC₂c.image f₂ hc₂.continuousOn)).union _
      (Or.inr (mem_image_of_mem f₂ he₂')) (mem_image_of_mem f₃ hv₁'')
      (hC₃c.image f₃ hc₃.continuousOn)

/-- **The word `121` Bott–Samelson manifold is connected.** -/
instance instConnectedSpaceVariety : ConnectedSpace variety :=
  Subtype.connectedSpace ⟨variety_nonempty, isPreconnected_variety⟩

/-! ### The convexity theorem -/

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The coordinates of a covector on the Lie algebra `ℝ³` of the torus: its values on the
standard basis vectors. It recovers the moment map `μ` from its covector `θ ↦ ∑ₖ θₖ μₖ`. -/
private def dualCoords :
    Module.Dual ℝ (GroupLieAlgebra (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (Multiplicative (Fin 3 → AddCircle (2 * π)))) →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.pi fun i ↦ LinearMap.applyₗ (Pi.single i 1 : Fin 3 → ℝ)

private theorem dualCoords_varietyMomentMap (x : variety) :
    dualCoords (varietyMomentMap a b c x) = varietyMoment a b c x := by
  funext i
  rw [dualCoords, LinearMap.pi_apply]
  exact (varietyMomentMap_apply a b c x _).trans (by simp [Pi.single_apply])

/-- **The convexity theorem for the word `121` Bott–Samelson manifold.** For positive weights, the
image of the torus moment map `μ` is the convex hull of the moment values of the torus-fixed
points. By `TauCeti.BottSamelson.varietyMoment_image_fixedPoints` these are the eight rows of
`fixedMoment`, so this recovers the hexagon `TauCeti.BottSamelson.range_varietyMoment` from the
Atiyah–Guillemin–Sternberg theorem. -/
theorem range_varietyMoment_eq_convexHull_image_fixedPoints (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    range (varietyMoment a b c) = convexHull ℝ (varietyMoment a b c ''
      MulAction.fixedPoints (Multiplicative (Fin 3 → AddCircle (2 * π))) variety) := by
  have h := hamiltonianTorusData_varietyForm a b c
  have hconv := h.toIsMomentMap.range_eq_convexHull_image_fixedPoints
    (isSymplectic_varietyForm ha hb hc) h.mpullback_smul
  have hcomp : varietyMoment a b c = dualCoords ∘ varietyMomentMap a b c :=
    funext fun x ↦ (dualCoords_varietyMomentMap x).symm
  rw [hcomp, range_comp, hconv, LinearMap.image_convexHull, image_comp]

/-- **The fibres of the moment map are connected.** For positive weights, every fibre
`μ⁻¹(y)` of the torus moment map of the word `121` Bott–Samelson manifold is preconnected, hence
connected when `y` lies in the hexagon `TauCeti.BottSamelson.momentPolygon`. -/
theorem isPreconnected_preimage_varietyMoment (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (y : Fin 3 → ℝ) : IsPreconnected (varietyMoment a b c ⁻¹' {y}) := by
  rcases eq_empty_or_nonempty (varietyMoment a b c ⁻¹' {y}) with hy | ⟨x₀, hx₀⟩
  · rw [hy]
    exact isPreconnected_empty
  have h := hamiltonianTorusData_varietyForm a b c
  -- The fibre of `μ` through `x₀` is the fibre of its covector through `x₀`.
  have hfib : varietyMoment a b c ⁻¹' {y} =
      varietyMomentMap a b c ⁻¹' {varietyMomentMap a b c x₀} := by
    rw [mem_preimage, mem_singleton_iff] at hx₀
    ext x
    rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff, ← hx₀]
    refine ⟨fun hx ↦ LinearMap.ext fun θ ↦ ?_, fun hx ↦ ?_⟩
    · have h₁ := varietyMomentMap_apply a b c x θ
      rw [hx] at h₁
      exact h₁.trans (varietyMomentMap_apply a b c x₀ θ).symm
    · rw [← dualCoords_varietyMomentMap, hx, dualCoords_varietyMomentMap]
  rw [hfib]
  exact h.toIsMomentMap.isPreconnected_preimage_singleton (isSymplectic_varietyForm ha hb hc)
    h.mpullback_smul _

end TauCeti.BottSamelson
