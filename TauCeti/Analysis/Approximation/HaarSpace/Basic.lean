/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Haar spaces

A subspace `V` of `C(K, ℝ)` is a **Haar space of dimension `N`** (`TauCeti.IsHaarSpace V N`) if
data at any `N` distinct points of `K` are interpolated by exactly one element of `V`: evaluation
at any `N` distinct points, the collocation map `TauCeti.collocationMap V x`, is a bijection
from `V` onto `ℝᴺ` (`TauCeti.isHaarSpace_iff_bijective`). When `K` has `N` distinct points, `V`
then is finite-dimensional of dimension `N` (`TauCeti.IsHaarSpace.finiteDimensional`,
`TauCeti.IsHaarSpace.finrank_eq`); when `K` has fewer than `N` points, every `V` is a Haar space
of dimension `N`, vacuously.

## Main results

* `TauCeti.isHaarSpace_iff_forall_eq_zero`, the **zero count**: if `V` has dimension at least `N`
  (for instance exactly `N`), it is a Haar space of dimension `N` iff no nonzero element of `V`
  vanishes at `N` distinct points.
* `TauCeti.isHaarSpace_iff_det_ne_zero`, the **collocation determinant**: for any basis
  `b₁, …, b_N` of `V`, `V` is a Haar space iff `det (b_j (x_i)) ≠ 0` at all `N` distinct points.
* `TauCeti.IsHaarSpace.eq_zero_of_card_le`, `TauCeti.IsHaarSpace.exists_mem_forall_eq`: an element
  of a Haar space of dimension `N` vanishing on at least `N` points is zero, and on a space with
  `N` distinct points data on at most `N` points are interpolated.
* `TauCeti.IsHaarSpace.lt_card_of_forall_sum_mul_eq_zero`: on a space with `N` distinct points, a
  nontrivial linear relation between the values at finitely many points of all elements of a Haar
  space of dimension `N` involves more than `N` points.
* `TauCeti.exists_sum_mul_eq_zero_of_forall_apply_eq_zero`: conversely, if `V` has dimension at most
  `N` and a nonzero element of `V` vanishes at `N` points, then the values at these points of all
  elements of `V` satisfy a nontrivial linear relation.
* `TauCeti.exists_injective_of_le_finrank`: if `C(K, ℝ)` has a subspace of dimension at least `N`,
  then `K` has `N` distinct points.
* `TauCeti.isHaarSpace_polyRestrict`: on a set `s ⊆ ℝ` with at least `N` points (or infinite),
  the restrictions to `s` of the polynomials of degree less than `N` (`TauCeti.polyRestrict s N`)
  form a Haar space of dimension `N`. They interpolate uniquely on every `s`
  (`TauCeti.isHaarSpace_polyRestrict_self`).

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005,
  Definition 2.1 and Theorem 2.2, p. 18.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  §§3–4, pp. 68–72.
* The definition and the zero count are adapted from the lean-NASC project
  (`https://github.com/bjbraams/lean-NASC`, file `NASC/Approximation/Polynomial.lean`,
  `IsHaarSpace`, `isHaarSpace_iff_forall_eq_zero`).
-/

public section

noncomputable section

open Module Polynomial

namespace TauCeti

section HaarSpace

variable {K : Type*} [TopologicalSpace K]

/-- A subspace `V` of `C(K, ℝ)` is a **Haar space of dimension `N`** if data at any `N` distinct
points of `K` are interpolated by exactly one element of `V`. On a `K` with fewer than `N` points
this holds vacuously. -/
def IsHaarSpace (V : Submodule ℝ C(K, ℝ)) (N : ℕ) : Prop :=
  ∀ (x : Fin N → K) (y : Fin N → ℝ), Function.Injective x →
    ∃! v : V, ∀ i, (v : C(K, ℝ)) (x i) = y i

/-- The defining property of a Haar space. -/
theorem isHaarSpace_iff (V : Submodule ℝ C(K, ℝ)) (N : ℕ) :
    IsHaarSpace V N ↔ ∀ (x : Fin N → K) (y : Fin N → ℝ), Function.Injective x →
      ∃! v : V, ∀ i, (v : C(K, ℝ)) (x i) = y i :=
  Iff.rfl

/-- Evaluation of the elements of a subspace `V` of `C(K, ℝ)` at the points `x i`, as a linear
map `V → (ι → ℝ)`. -/
def collocationMap (V : Submodule ℝ C(K, ℝ)) {ι : Type*} (x : ι → K) : V →ₗ[ℝ] ι → ℝ where
  toFun v i := (v : C(K, ℝ)) (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The collocation map evaluates at the points `x i`. -/
@[simp]
theorem collocationMap_apply (V : Submodule ℝ C(K, ℝ)) {ι : Type*} (x : ι → K) (v : V)
    (i : ι) : collocationMap V x v i = (v : C(K, ℝ)) (x i) :=
  (rfl)

/-- A subspace is a Haar space of dimension `N` iff evaluation at any `N` distinct points is a
bijection onto `ℝᴺ`. -/
theorem isHaarSpace_iff_bijective {V : Submodule ℝ C(K, ℝ)} {N : ℕ} :
    IsHaarSpace V N ↔
      ∀ x : Fin N → K, Function.Injective x → Function.Bijective (collocationMap V x) := by
  refine forall_congr' fun x ↦ ?_
  simp only [Function.bijective_iff_existsUnique, funext_iff, collocationMap_apply]
  exact ⟨fun h hx y ↦ h y hx, fun h y hx ↦ h hx y⟩

/-- A Haar space of dimension `N` on a space with `N` distinct points has dimension `N`. -/
theorem IsHaarSpace.finrank_eq {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (h : IsHaarSpace V N)
    {x : Fin N → K} (hx : Function.Injective x) : finrank ℝ V = N := by
  simpa using (LinearEquiv.ofBijective _ (isHaarSpace_iff_bijective.1 h x hx)).finrank_eq

/-- **The zero count.** A subspace `V` of `C(K, ℝ)` of dimension at least `N` (for instance
exactly `N`) is a Haar space of dimension `N` iff no nonzero element of `V` vanishes at `N`
distinct points. -/
theorem isHaarSpace_iff_forall_eq_zero (V : Submodule ℝ C(K, ℝ)) {N : ℕ}
    (hdim : N ≤ finrank ℝ V) :
    IsHaarSpace V N ↔
      ∀ (v : V) (x : Fin N → K), Function.Injective x →
        (∀ i, (v : C(K, ℝ)) (x i) = 0) → v = 0 := by
  /- An injective evaluation map forces `dim V ≤ N`, hence `dim V = N`, so it is bijective. -/
  have key (x : Fin N → K) :
      Function.Injective (collocationMap V x) ↔ Function.Bijective (collocationMap V x) := by
    refine ⟨fun hinj ↦ ⟨hinj, ?_⟩, fun h ↦ h.1⟩
    have := Module.Finite.of_injective _ hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_fin_fun] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_fin_fun]; omega)).1 hinj
  simp only [isHaarSpace_iff_bijective, ← key, injective_iff_map_eq_zero, funext_iff,
    collocationMap_apply, Pi.zero_apply]
  exact ⟨fun h v x hx hv ↦ h x hx v hv, fun h x hx v hv ↦ h v x hx hv⟩

/-- In a basis `b` of `V`, evaluation at the points `x i` is the matrix `(b j (x i))`. -/
private theorem collocationMap_comp_symm_equivFun {V : Submodule ℝ C(K, ℝ)} {N : ℕ}
    (b : Basis (Fin N) ℝ V) (x : Fin N → K) :
    collocationMap V x ∘ₗ b.equivFun.symm.toLinearMap =
      (Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (x i)).mulVecLin := by
  ext c i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The collocation determinant.** For any basis `b₁, …, b_N` of a subspace `V` of `C(K, ℝ)`,
`V` is a Haar space of dimension `N` iff `det (b_j (x_i)) ≠ 0` at all `N` distinct points. -/
theorem isHaarSpace_iff_det_ne_zero (V : Submodule ℝ C(K, ℝ)) {N : ℕ}
    (b : Basis (Fin N) ℝ V) :
    IsHaarSpace V N ↔
      ∀ x : Fin N → K, Function.Injective x →
        (Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (x i)).det ≠ 0 := by
  rw [isHaarSpace_iff_bijective]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have hM {M : Matrix (Fin N) (Fin N) ℝ} : Function.Bijective M.mulVec ↔ IsUnit M :=
    ⟨fun h ↦ Matrix.mulVec_injective_iff_isUnit.1 h.1,
      fun h ↦ ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩⟩
  have e : Function.Bijective (collocationMap V x) ↔
      Function.Bijective (Matrix.of fun i j ↦ ((b j : V) : C(K, ℝ)) (x i)).mulVec := by
    rw [← Function.Bijective.of_comp_iff _ b.equivFun.symm.bijective]
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Matrix.coe_mulVecLin] using
      (congrArg (fun f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) ↦ Function.Bijective f)
        (collocationMap_comp_symm_equivFun b x)).to_iff
  rw [e, hM, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- An element of a Haar space of dimension `N` that vanishes on a finite set of at least `N`
points is zero. -/
theorem IsHaarSpace.eq_zero_of_card_le {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (h : IsHaarSpace V N)
    {s : Finset K} (hs : N ≤ s.card) {v : C(K, ℝ)} (hv : v ∈ V) (h0 : ∀ x ∈ s, v x = 0) :
    v = 0 := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs
  let x : Fin N → K := fun i ↦ (Finset.equivFinOfCardEq ht).symm i
  have hx : Function.Injective x :=
    Subtype.val_injective.comp (Finset.equivFinOfCardEq ht).symm.injective
  have hpt (i : Fin N) : x i ∈ s := hts ((Finset.equivFinOfCardEq ht).symm i).property
  exact congrArg Subtype.val ((h x 0 hx).unique (y₁ := ⟨v, hv⟩) (y₂ := 0)
    (fun i ↦ h0 _ (hpt i)) fun _ ↦ rfl)

/-- On a space with `N` distinct points, a Haar space of dimension `N` interpolates arbitrary data
on any finite set of at most `N` points. -/
theorem IsHaarSpace.exists_mem_forall_eq {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (h : IsHaarSpace V N)
    {x : Fin N → K} (hx : Function.Injective x) {s : Finset K} (hs : s.card ≤ N) (y : K → ℝ) :
    ∃ v ∈ V, ∀ z ∈ s, v z = y z := by
  classical
  obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₂ := Finset.univ.image x)) hs
    (by simpa [Finset.card_image_of_injective _ hx] using
      Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := Finset.univ.image x)))
  let e := Finset.equivFinOfCardEq ht
  obtain ⟨⟨v, hv⟩, hvy, -⟩ := h (fun i ↦ e.symm i) (fun i ↦ y (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
  refine ⟨v, hv, fun z hz ↦ ?_⟩
  simpa using hvy (e ⟨z, hst hz⟩)

/-- On a space with `N` distinct points, let `V` be a Haar space of dimension `N`. A linear relation
`∑ x ∈ s, a x * v x = 0`, valid for all `v ∈ V`, whose coefficients on `s` are not all zero involves
more than `N` points. -/
theorem IsHaarSpace.lt_card_of_forall_sum_mul_eq_zero {V : Submodule ℝ C(K, ℝ)} {N : ℕ}
    (h : IsHaarSpace V N) {x : Fin N → K} (hx : Function.Injective x) {s : Finset K} {a : K → ℝ}
    {z : K} (hz : z ∈ s) (haz : a z ≠ 0) (hsum : ∀ v ∈ V, ∑ x ∈ s, a x * v x = 0) :
    N < s.card := by
  classical
  by_contra! hs
  -- Test the relation on an element of `V` that is `1` at `z` and vanishes on the rest of `s`.
  obtain ⟨v, hv, hvs⟩ := h.exists_mem_forall_eq hx hs fun x ↦ if x = z then 1 else 0
  have h0 := hsum v hv
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hvs x hx]] at h0
  exact haz (by simpa [hz] using h0)

/-- Let `V` be a subspace of `C(K, ℝ)` whose dimension is at most the number of the points `x i`. If
a nonzero element of `V` vanishes at all of them, then a nontrivial linear relation
`∑ i, c i * w (x i) = 0` holds for all `w ∈ V`.

By `TauCeti.isHaarSpace_iff_forall_eq_zero`, such an element exists for some `N` distinct points
whenever `V` has dimension `N` and is not a Haar space of dimension `N`. -/
theorem exists_sum_mul_eq_zero_of_forall_apply_eq_zero {V : Submodule ℝ C(K, ℝ)}
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (hdim : finrank ℝ V ≤ Fintype.card ι)
    {x : ι → K} {v : C(K, ℝ)} (hv : v ∈ V) (hne : v ≠ 0) (h0 : ∀ i, v (x i) = 0) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ ∀ w ∈ V, ∑ i, c i * w (x i) = 0 := by
  classical
  -- The attained values `(w (x i))ᵢ` form a proper subspace of `ι → ℝ`.
  have hsurj : ¬Function.Surjective (collocationMap V x) := fun h ↦ by
    have hle := LinearMap.finrank_le_finrank_of_surjective h
    rw [finrank_fintype_fun_eq_card] at hle
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_fintype_fun_eq_card]; exact hdim.antisymm hle)).2 h
    have hv0 : (⟨v, hv⟩ : V) = 0 := (injective_iff_map_eq_zero _).1 hinj _ (by ext i; simp [h0 i])
    exact hne (congrArg Subtype.val hv0)
  -- A nonzero functional vanishing on that subspace is the dot product with some `c`.
  obtain ⟨φ, hφ, hle⟩ := (LinearMap.range (collocationMap V x)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.2 fun h ↦ hsurj (LinearMap.range_eq_top.1 h))
  obtain ⟨c, rfl⟩ := (dotProductEquiv ℝ ι).surjective φ
  refine ⟨c, by rintro rfl; simp at hφ, fun w hw ↦ ?_⟩
  simpa [dotProduct] using hle (LinearMap.mem_range_self (collocationMap V x) ⟨w, hw⟩)

/-- A Haar space of dimension `N` on a space with `N` distinct points is finite-dimensional. -/
theorem IsHaarSpace.finiteDimensional {V : Submodule ℝ C(K, ℝ)} {N : ℕ} (h : IsHaarSpace V N)
    {x : Fin N → K} (hx : Function.Injective x) : FiniteDimensional ℝ V :=
  Module.Finite.equiv (LinearEquiv.ofBijective _ (isHaarSpace_iff_bijective.1 h x hx)).symm

/-- If `C(K, ℝ)` has a subspace of dimension at least `N`, then `K` has `N` distinct points. -/
theorem exists_injective_of_le_finrank {V : Submodule ℝ C(K, ℝ)} {N : ℕ}
    (hdim : N ≤ finrank ℝ V) : ∃ x : Fin N → K, Function.Injective x := by
  rcases finite_or_infinite K with hK | hK
  · have := Fintype.ofFinite K
    have hinj : Function.Injective (collocationMap V (id : K → K)) := fun v w hvw ↦
      Subtype.ext (ContinuousMap.ext fun x ↦ by simpa using congrFun hvw x)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_fintype_fun_eq_card] at hle
    obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := K)
      (by rw [Fintype.card_fin]; exact hdim.trans hle)
    exact ⟨x, x.injective⟩
  · exact ⟨_, (Fin.valEmbedding.trans (Infinite.natEmbedding K)).injective⟩

end HaarSpace

/-! ### Polynomial Haar spaces -/

/-- The polynomials of degree less than `N`, restricted to a set `s ⊆ ℝ`, as a subspace of
`C(s, ℝ)`. -/
def polyRestrict (s : Set ℝ) (N : ℕ) : Submodule ℝ C(s, ℝ) :=
  (degreeLT ℝ N).map (toContinuousMapOnAlgHom s).toLinearMap

/-- The defining formula of `TauCeti.polyRestrict`. -/
theorem polyRestrict_def (s : Set ℝ) (N : ℕ) :
    polyRestrict s N = (degreeLT ℝ N).map (toContinuousMapOnAlgHom s).toLinearMap :=
  (rfl)

/-- The elements of `TauCeti.polyRestrict s N` are the restrictions to `s` of the polynomials of
degree less than `N`. -/
@[simp]
theorem mem_polyRestrict {s : Set ℝ} {N : ℕ} {f : C(s, ℝ)} :
    f ∈ polyRestrict s N ↔ ∃ p ∈ degreeLT ℝ N, p.toContinuousMapOn s = f :=
  Submodule.mem_map

/-- On every set `s ⊆ ℝ`, data at any `N` distinct points of `s` are interpolated by exactly one
restriction of a polynomial of degree less than `N`. -/
theorem isHaarSpace_polyRestrict_self (s : Set ℝ) (N : ℕ) :
    IsHaarSpace (polyRestrict s N) N := by
  intro x y hx
  have hinj : Set.InjOn (fun i ↦ (x i : ℝ)) (Finset.univ : Finset (Fin N)) :=
    (Subtype.val_injective.comp hx).injOn
  set P := Lagrange.interpolate Finset.univ (fun i ↦ (x i : ℝ)) y
  obtain ⟨hdeg, heval⟩ := (Lagrange.eq_interpolate_iff y (f := P) hinj).2 rfl
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  refine ⟨⟨_, mem_polyRestrict.2 ⟨P, mem_degreeLT.2 hdeg, rfl⟩⟩, fun i ↦ ?_, ?_⟩
  · simpa using heval i (Finset.mem_univ i)
  · rintro ⟨_, hw⟩ hwy
    obtain ⟨q, hq, rfl⟩ := mem_polyRestrict.1 hw
    exact Subtype.ext (congrArg (·.toContinuousMapOn s)
      ((Lagrange.eq_interpolate_iff y hinj).1
        ⟨by simpa using mem_degreeLT.1 hq, fun i _ ↦ by simpa using hwy i⟩))

/-- On a set `s ⊆ ℝ` with at least `N` points (or infinite), the restrictions to `s` of the
polynomials of degree less than `N` form a Haar space of dimension `N`. -/
theorem isHaarSpace_polyRestrict {s : Set ℝ} {N : ℕ} (hs : N ≤ s.ncard ∨ s.Infinite) :
    finrank ℝ (polyRestrict s N) = N ∧ IsHaarSpace (polyRestrict s N) N := by
  obtain ⟨x⟩ : Nonempty (Fin N ↪ s) := by
    rcases s.finite_or_infinite with hfin | hinf
    · have := hfin.fintype
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hs.resolve_right (not_not.2 hfin)
    · have := hinf.to_subtype
      exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding s)⟩
  exact ⟨(isHaarSpace_polyRestrict_self s N).finrank_eq x.injective,
    isHaarSpace_polyRestrict_self s N⟩

end TauCeti
