/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Restricting a positive definite map `V* → V` along an injective map

Let `V` and `W` be vector spaces over a partially ordered field `𝕜`, such as `ℝ`, and let
`K : V* → V` be a linear map which is symmetric, `ν (K ν') = ν' (K ν)`, and positive definite,
`0 < ν (K ν)` for `ν ≠ 0`. Over `ℝ` and in finite dimension it is the inverse of an inner product
on `V`, and `ν ↦ ν (K ν)` is the dual norm square on `V*`; this is how norm squares of moment maps
are written. Let `Φ : W → V` be an injective linear map, such as the inclusion of a subspace or the
differential of the inclusion of a Lie subgroup.

* A positive definite `K` is injective (`LinearMap.injective_of_posDef`). A right inverse `K` of a
  symmetric positive definite form `B` on `V`, `B (K ν) = ν`, is a two-sided inverse and is itself
  symmetric and positive definite
  (`LinearMap.BilinForm.leftInverse_and_symm_and_posDef_of_rightInverse`). Conversely, in finite
  dimension a left inverse `B` of a symmetric positive definite `K`, `B (K ν) = ν`, is a two-sided
  inverse and is a symmetric positive definite form
  (`LinearMap.rightInverse_and_symm_and_posDef_of_leftInverse`).
* A covector `ν` with `K ν` in the image of `Φ` is determined by its restriction `ν ∘ Φ`
  (`LinearMap.injOn_comp_setOf_apply_mem_range`): for two such covectors, `d = ν - ν'` has
  `K d = Φ w`, so `d (K d) = (d ∘ Φ) w`, which vanishes when the restrictions agree.
* Restricting the symmetric positive definite form `⟨K⁻¹ ·, ·⟩` of `V` to `W` along `Φ` and
  inverting gives a symmetric positive definite `L : W* → W` with `L (ν ∘ Φ) = w` whenever
  `K ν = Φ w` (`LinearMap.exists_symm_posDef_apply_comp_eq`). So the norm square defined by `L`
  on `W*` agrees with that of `K` on the covectors `ν` with `K ν ∈ Φ(W)`:
  `(ν ∘ Φ) (L (ν ∘ Φ)) = ν (K ν)`.
* When `K` inverts a form `B` on `V`, `K (B a) = a`, the map `Φ ∘ L` identifies `W*` with the
  image `t` of `Φ`, inverting `q ↦ B q ∘ Φ`, and carries `l ↦ l (L l)` to `q ↦ B q q`. So a
  closest point to the origin of a convex hull in `W*` for `L` is the restriction of a closest
  point to the origin of the corresponding convex hull in `t` for `B`
  (`LinearMap.mem_convexHull_and_isMinOn_setOf_comp_mem`).

These are used to pass from the norm square of the moment map of a compact Lie group to that of
its maximal torus.

A finite family `ω` that generates an abelian group `X` gives the positive definite form
`(μ, y) ↦ ∑ j, μ (ω j) * y (ω j)` on the additive maps `X →+ K` to an ordered field, and every
linear form on `X →+ K` is the pairing with some `μ`
(`AddMonoidHom.exists_forall_sum_mul_apply_eq`).
-/

public section

open Module

namespace LinearMap

section CommRing

variable {𝕜 V W : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- **A covector is determined by its restriction.** Let `K : V* → V` be positive definite and
`Φ : W → V` linear. A covector `ν` with `K ν` in the image of `Φ` is determined by its restriction
`ν ∘ Φ` to `W`. -/
theorem injOn_comp_setOf_apply_mem_range (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) :
    Set.InjOn (fun ν : Dual 𝕜 V ↦ ν ∘ₗ Φ) {ν | K ν ∈ LinearMap.range Φ} := by
  rintro ν ⟨w, hw⟩ ν' ⟨w', hw'⟩ hνν'
  by_contra hne
  have hd := hKpos (ν - ν') (sub_ne_zero.2 hne)
  have h0 : ν (Φ (w - w')) = ν' (Φ (w - w')) := LinearMap.congr_fun hνν' (w - w')
  rw [map_sub K, ← hw, ← hw', ← map_sub, LinearMap.sub_apply] at hd
  exact (sub_self (ν' (Φ (w - w')))).not_gt (h0 ▸ hd)

/-- **A positive definite map `V* → V` is injective.** If `0 < ν (K ν)` for every covector
`ν ≠ 0`, then `K` is injective. -/
theorem injective_of_posDef (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) :
    Function.Injective K := by
  refine (injective_iff_map_eq_zero K).2 fun ν hν ↦ ?_
  by_contra hne
  simpa [hν] using hKpos ν hne

/-- **The inverse of a symmetric positive definite form.** Let `B` be a symmetric positive definite
form on `V` and `K : V* → V` a right inverse of `B`, `B (K ν) = ν`. Then `K` is also a left
inverse, `K (B a) = a`, and `K` is symmetric and positive definite. -/
theorem BilinForm.leftInverse_and_symm_and_posDef_of_rightInverse (B : LinearMap.BilinForm 𝕜 V)
    {K : Dual 𝕜 V →ₗ[𝕜] V} (hBs : BilinForm.IsSymm B) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (hBK : ∀ ν, B (K ν) = ν) :
    (∀ a, K (B a) = a) ∧ (∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν)) ∧
      ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν) := by
  have hKB (a) : K (B a) = a := by
    by_contra hne
    have h0 := hpos _ (sub_ne_zero.2 hne)
    simp [hBK] at h0
  refine ⟨hKB, fun ν ν' ↦ ?_, fun ν hν ↦ ?_⟩
  · calc ν (K ν') = B (K ν) (K ν') := by rw [hBK]
      _ = B (K ν') (K ν) := hBs.eq _ _
      _ = ν' (K ν) := by rw [hBK]
  · rw [← hBK ν, hKB]
    exact hpos _ fun h0 ↦ hν (by rw [← hBK ν, h0, map_zero])

end CommRing

section Field

variable {𝕜 V W : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- **The inverse of a symmetric positive definite map `V* → V`.** Let `K : V* → V` be symmetric
and positive definite, in finite dimension, and let `B` be a form on `V` with `B (K ν) = ν`. Then
`B` is also a right inverse, `K (B a) = a`, and `B` is symmetric and positive definite. -/
theorem rightInverse_and_symm_and_posDef_of_leftInverse [FiniteDimensional 𝕜 V]
    {B : LinearMap.BilinForm 𝕜 V} (hK : ∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) (hKB : ∀ ν, B (K ν) = ν) :
    (∀ a, K (B a) = a) ∧ LinearMap.BilinForm.IsSymm B ∧ ∀ a, a ≠ 0 → 0 < B a a := by
  have hBK (a : V) : K (B a) = a := by
    obtain ⟨ν, rfl⟩ := (injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq).1 (K.injective_of_posDef hKpos) a
    rw [hKB]
  refine ⟨hBK, LinearMap.BilinForm.isSymm_def.2 fun a b ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← hBK a, ← hBK b, hKB, hKB, hK]
  · simpa only [hBK] using hKpos (B a) fun h ↦ ha (by rw [← hBK a, h, map_zero])

/-- **Restricting a positive definite map `V* → V` along an injective map.** Let `K : V* → V` be
symmetric and positive definite and `Φ : W → V` injective, in finite dimension. Then some
symmetric positive definite `L : W* → W` sends the restriction `ν ∘ Φ` of a covector `ν` with
`K ν = Φ w` to `w`. -/
theorem exists_symm_posDef_apply_comp_eq [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hK : ∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν)) (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν))
    (hΦ : Function.Injective Φ) :
    ∃ L : Dual 𝕜 W →ₗ[𝕜] W, (∀ l l' : Dual 𝕜 W, l (L l') = l' (L l)) ∧
      (∀ l : Dual 𝕜 W, l ≠ 0 → 0 < l (L l)) ∧
      ∀ (ν : Dual 𝕜 V) (w : W), K ν = Φ w → L (ν ∘ₗ Φ) = w := by
  have hKinj : Function.Injective K := K.injective_of_posDef hKpos
  let eK := K.linearEquivOfInjective hKinj Subspace.dual_finrank_eq
  have heK (ν : Dual 𝕜 V) : eK ν = K ν := K.linearEquivOfInjective_apply hKinj _ ν
  -- `P w = (K⁻¹ (Φ w)) ∘ Φ` is the restriction to `W` of the inner product `⟨K⁻¹ ·, ·⟩`.
  let P : W →ₗ[𝕜] Dual 𝕜 W := Φ.dualMap ∘ₗ eK.symm.toLinearMap ∘ₗ Φ
  have hP (w u : W) : P w u = eK.symm (Φ w) (Φ u) := by simp [P, LinearMap.dualMap_apply]
  have hKΦ (w : W) : K (eK.symm (Φ w)) = Φ w := by rw [← heK, eK.apply_symm_apply]
  have hsymm (w u : W) : eK.symm (Φ w) (Φ u) = eK.symm (Φ u) (Φ w) := by
    simpa only [hKΦ] using hK (eK.symm (Φ w)) (eK.symm (Φ u))
  have hPinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun w hw ↦ ?_
    have h0 : eK.symm (Φ w) = 0 := by
      by_contra hne
      have := hKpos _ hne
      rw [hKΦ, ← hP, hw, LinearMap.zero_apply] at this
      exact lt_irrefl _ this
    exact hΦ (by rw [map_zero, ← hKΦ w, h0, map_zero])
  let eP := P.linearEquivOfInjective hPinj Subspace.dual_finrank_eq.symm
  have heP (l : Dual 𝕜 W) (u : W) : l u = eK.symm (Φ (eP.symm l)) (Φ u) := by
    rw [← hP]
    exact congrArg (· u) (eP.apply_symm_apply l).symm
  refine ⟨eP.symm.toLinearMap, fun l l' ↦ ?_, fun l hl ↦ ?_, fun ν w hν ↦ ?_⟩
  · simp only [LinearEquiv.coe_toLinearMap]
    rw [heP l, heP l', hsymm]
  · simp only [LinearEquiv.coe_toLinearMap]
    have hne : eK.symm (Φ (eP.symm l)) ≠ 0 := by
      intro h0
      refine hl (eP.symm.injective ?_)
      rw [map_zero]
      exact hΦ (by rw [map_zero, ← hKΦ, h0, map_zero])
    simpa only [heP l, hKΦ] using hKpos _ hne
  · -- `ν = K⁻¹ (Φ w)`, so `ν ∘ Φ = P w`.
    have hν' : ν = eK.symm (Φ w) := by rw [← hν, ← heK, eK.symm_apply_apply]
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hν',
      P.linearEquivOfInjective_apply hPinj]
    ext u
    exact (hP w u).symm

end Field

end LinearMap

namespace LinearMap

section Convex

variable {𝕜 V W : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] {B : LinearMap.BilinForm 𝕜 V} {K : Dual 𝕜 V →ₗ[𝕜] V}
  {Φ : W →ₗ[𝕜] V} {t : Submodule 𝕜 V} {L : Dual 𝕜 W →ₗ[𝕜] W}

/-- **Closest points along a restriction.** Let `K : V* → V` invert a form `B` on `V`,
`K (B a) = a`, let `Φ : W → V` be a linear map with image `t`, and let `L : W* → W` be injective
with `L (ν ∘ Φ) = w` whenever `K ν = Φ w`, as for the positive definite `L` that
`LinearMap.exists_symm_posDef_apply_comp_eq` provides. If the restriction `B p ∘ Φ` of the
covector of a point `p ∈ t` lies in the convex hull of a set `S ⊆ W*` and minimizes `l ↦ l (L l)`
there, then `p` lies in the convex hull of the points `q ∈ t` with `B q ∘ Φ ∈ S` and minimizes
`q ↦ B q q` there. -/
theorem mem_convexHull_and_isMinOn_setOf_comp_mem (hKB : ∀ a, K (B a) = a)
    (hΦ : LinearMap.range Φ = t) (hLinj : Function.Injective L)
    (hL : ∀ (ν : Dual 𝕜 V) (w : W), K ν = Φ w → L (ν ∘ₗ Φ) = w) {S : Set (Dual 𝕜 W)} {p : t}
    (hp : B p ∘ₗ Φ ∈ convexHull 𝕜 S)
    (hmin : IsMinOn (fun l ↦ l (L l)) (convexHull 𝕜 S) (B p ∘ₗ Φ)) :
    p ∈ convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S} ∧
      IsMinOn (fun q : t ↦ B q q) (convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S}) p := by
  -- `Λ = Φ ∘ L : W* → t` and `A : q ↦ B q ∘ Φ` are inverse to each other.
  let Λ : Dual 𝕜 W →ₗ[𝕜] t :=
    (Φ ∘ₗ L).codRestrict t fun l ↦ hΦ ▸ LinearMap.mem_range_self Φ (L l)
  let A : t →ₗ[𝕜] Dual 𝕜 W := Φ.dualMap ∘ₗ B ∘ₗ t.subtype
  have hA (q : t) : A q = B q ∘ₗ Φ := LinearMap.dualMap_apply' _ _
  have hΛ (l : Dual 𝕜 W) : (Λ l : V) = Φ (L l) := LinearMap.codRestrict_apply _ _ l
  have hAΛ (l : Dual 𝕜 W) : A (Λ l) = l := by
    rw [hA]
    exact hLinj (hL _ _ (by rw [hKB, hΛ]))
  have hΛA (q : t) : Λ (A q) = q := by
    obtain ⟨w, hw⟩ : (q : V) ∈ LinearMap.range Φ := hΦ ▸ q.property
    refine Subtype.ext ?_
    simp only [Λ, LinearMap.codRestrict_apply, LinearMap.comp_apply, hA, hL _ w (by rw [hKB, hw])]
    exact hw
  -- The closest-point problem in `t` is that in `W*`, transported by `Λ`.
  have hconv : convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S} = Λ '' convexHull 𝕜 S := by
    rw [LinearMap.image_convexHull]
    congr 1
    ext q
    refine ⟨fun hq ↦ ⟨A q, (hA q).symm ▸ hq, hΛA q⟩, ?_⟩
    rintro ⟨l, hl, rfl⟩
    rwa [Set.mem_ofPred_eq, ← hA, hAΛ]
  rw [hconv, ← hΛA p]
  refine ⟨Set.mem_image_of_mem _ ((hA p).symm ▸ hp), ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  have hsq (l : Dual 𝕜 W) : B (Λ l) (Λ l) = l (L l) := by
    rw [← LinearMap.congr_fun (hAΛ l) (L l), hA, LinearMap.comp_apply, hΛ]
  simpa only [Set.mem_ofPred_eq, hsq, hA] using hmin hl

end Convex

end LinearMap

/-- **The form `∑ j, μ (ω j) * y (ω j)` of a generating family is nondegenerate.** Let `ω` be a
finite family that generates the abelian group `X`. Every linear form `f` on the space of additive
maps `X →+ K` is the pairing `y ↦ ∑ j, μ (ω j) * y (ω j)` with some `μ : X →+ K`. -/
theorem AddMonoidHom.exists_forall_sum_mul_apply_eq {K X J : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup X] [Fintype J] {ω : J → X}
    (hω : AddSubgroup.closure (Set.range ω) = ⊤) (f : Dual K (X →+ K)) :
    ∃ μ : X →+ K, ∀ y : X →+ K, ∑ j, μ (ω j) * y (ω j) = f y := by
  -- Evaluation at the family embeds `X →+ K` in a coordinate space, whose dot product induces the
  -- form.
  let ev : (X →+ K) →ₗ[K] J → K :=
    { toFun := fun μ j ↦ μ (ω j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_apply (μ : X →+ K) (j : J) : ev μ j = μ (ω j) := by simp [ev]
  have hev : Function.Injective ev := fun μ μ' hμ ↦ AddMonoidHom.eq_of_eqOn_dense hω <| by
    rintro _ ⟨j, rfl⟩
    rw [← hev_apply, hμ, hev_apply]
  have : FiniteDimensional K (X →+ K) := FiniteDimensional.of_injective ev hev
  let B : (X →+ K) →ₗ[K] Dual K (X →+ K) := (dotProductBilin K K).compl₁₂ ev ev
  have hB_apply (μ y : X →+ K) : B μ y = ev μ ⬝ᵥ ev y := by
    rw [LinearMap.compl₁₂_apply, dotProductBilin_apply_apply]
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun μ hμ ↦
    (map_eq_zero_iff ev hev).mp <| dotProduct_self_eq_zero.mp <| by
      rw [← hB_apply, hμ, LinearMap.zero_apply]
  obtain ⟨μ, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := X →+ K)).symm).mp hB f
  exact ⟨μ, fun y ↦ by simp only [hB_apply, dotProduct, hev_apply]⟩
