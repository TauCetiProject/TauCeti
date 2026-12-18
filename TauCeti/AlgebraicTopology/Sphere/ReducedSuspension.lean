/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Sphere.Zero
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
public import TauCeti.Topology.Constructions.ReducedSuspension

/-!
# The reduced suspension of a sphere is a sphere

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, pointed at its north pole
`e_last` (`TauCeti.sphereNorthPole`), and let `n ≥ 1`. The reduced suspension of `Sⁿ` is the
pointed quotient

`ΣSⁿ = (Sⁿ × I) / (Sⁿ × ∂I ∪ {e_last} × I)`

of the cylinder on `Sⁿ` (`TauCeti.ReducedSuspension`), the pointed quotient
`TopPair.ordinaryPairQuotient` of the pair `(Sⁿ × I, Sⁿ × ∂I ∪ {e_last} × I)`. This file
identifies it with the sphere `Sⁿ⁺¹`
(`TauCeti.cubeSphereReducedSuspensionHomeomorph`), the interval coordinate becoming the last
coordinate of the cube.

The identification is read off the cube maps `q : Iⁿ → Sⁿ` (`TauCeti.cubeToSphere`), which
collapse exactly the boundary of the cube to the north pole. Appending the interval coordinate
last identifies `Iⁿ × I` with `Iⁿ⁺¹`, and the cube map of `Iⁿ⁺¹` is constant on `∂Iⁿ × I`, so it
descends along `q × id` to the **suspension map**

`σ : Sⁿ × I → Sⁿ⁺¹`, `σ (q y, t) = q (y, t)`

(`TauCeti.sphereSuspensionMap`, `TauCeti.sphereSuspensionMap_cubeToSphere`). A point
`(y, t)` lies on the boundary of `Iⁿ⁺¹` exactly when `y ∈ ∂Iⁿ` or `t ∈ ∂I`
(`Cube.snoc_mem_boundary_iff`), so `σ` collapses exactly the locus
`Sⁿ × ∂I ∪ {e_last} × I` to the north pole of `Sⁿ⁺¹`
(`TauCeti.sphereSuspensionMap_eq_sphereNorthPole_iff`), it identifies no other points
(`TauCeti.sphereSuspensionMap_eq_sphereSuspensionMap_iff`), and it is surjective. The cylinder
is compact and the sphere is Hausdorff, so the map induced by `σ` on the reduced suspension is a
homeomorphism (`TopPair.ordinaryPairQuotientHomeomorph`). It is the only map from the reduced
suspension that reads the cube maps this way (`TauCeti.eq_sphereReducedSuspensionHomeomorph`):
the composite

`Iⁿ × I → Sⁿ × I → ΣSⁿ → Sⁿ⁺¹`

is the cube map of `Iⁿ⁺¹`, with the interval coordinate last
(`TauCeti.sphereReducedSuspensionHomeomorph_mk` and `TauCeti.sphereSuspensionMap_cubeToSphere`).

For `n = 0` the cube `I⁰` is a point and does not cover `S⁰`, so the same identification is
made directly (`TauCeti.zeroSphereReducedSuspensionHomeomorph`): the suspension map of the
zero-sphere (`TauCeti.zeroSphereSuspensionMap`) collapses the segment over the north pole and
runs the segment over the other point of `S⁰` once around `S¹` along the cube map of `I¹`.
Together the two cases give the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` for every `n ≥ 0`
(`TauCeti.sphereReducedSuspensionHomeomorph`).

Through this homeomorphism, maps out of `Sⁿ⁺¹` are maps out of the reduced suspension of `Sⁿ`,
as needed to compare the loop space of `Sⁿ⁺¹` with the James construction on `Sⁿ`, whose
homology is the tensor algebra on the reduced homology of `Sⁿ` (Bott–Samelson).

## Main declarations

* `TauCeti.sphereSuspensionMap`: the suspension map `Sⁿ × I → Sⁿ⁺¹`, characterized on the cube by
  `TauCeti.sphereSuspensionMap_cubeToSphere`, with its fibres
  `TauCeti.sphereSuspensionMap_eq_sphereNorthPole_iff` and
  `TauCeti.sphereSuspensionMap_eq_sphereSuspensionMap_iff`.
* `TauCeti.cubeSphereReducedSuspensionHomeomorph`: the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` for `n ≥ 1`,
  with `TauCeti.cubeSphereReducedSuspensionHomeomorph_mk` and
  `TauCeti.cubeSphereReducedSuspensionHomeomorph_basepoint`.
* `TauCeti.eq_sphereReducedSuspensionHomeomorph`: it is the only map from `ΣSⁿ` reading the cube
  maps with the interval coordinate last.
* `TauCeti.zeroSphereSuspensionMap` and `TauCeti.zeroSphereReducedSuspensionHomeomorph`: the
  suspension map `S⁰ × I → S¹` and the homeomorphism `ΣS⁰ ≃ₜ S¹`, with
  `TauCeti.zeroSphereReducedSuspensionHomeomorph_mk` and
  `TauCeti.zeroSphereReducedSuspensionHomeomorph_basepoint`.
* `TauCeti.sphereReducedSuspensionHomeomorph`: the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` for every `n ≥ 0`,
  with `TauCeti.sphereReducedSuspensionHomeomorph_zero_mk` (`n = 0`),
  `TauCeti.sphereReducedSuspensionHomeomorph_mk` (`n ≥ 1`) and
  `TauCeti.sphereReducedSuspensionHomeomorph_basepoint`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 (the reduced suspension and `ΣSⁿ = Sⁿ⁺¹`) and Section 4.1 (`Iⁿ / ∂Iⁿ = Sⁿ`).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology
open scoped unitInterval

namespace TauCeti

variable {n : ℕ}

/-! ### Appending the interval coordinate -/

variable (n) in
/-- The cube map of `Iⁿ⁺¹` read on `I × Iⁿ`, the interval coordinate appended last. -/
private def cubeSuspensionAux :
    C(I × I^(Fin n), sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
  (cubeToSphere (n + 1)).comp
    ⟨fun p ↦ Fin.snoc (α := fun _ ↦ I) p.2 p.1,
      Continuous.finSnoc (A := fun _ ↦ I) continuous_snd continuous_fst⟩

private lemma cubeSuspensionAux_apply (t : I) (y : I^(Fin n)) :
    cubeSuspensionAux n (t, y) = cubeToSphere (n + 1) (Fin.snoc y t) :=
  (rfl)

/-- At each time, the cube map of `Iⁿ⁺¹` is constant on `∂Iⁿ × I`, the north pole. -/
private lemma cubeSuspensionAux_boundary (t : I) (y : I^(Fin n))
    (hy : y ∈ Cube.boundary (Fin n)) (z : I^(Fin n)) (hz : z ∈ Cube.boundary (Fin n)) :
    cubeSuspensionAux n (t, y) = cubeSuspensionAux n (t, z) := by
  rw [cubeSuspensionAux_apply, cubeSuspensionAux_apply, cubeToSphere_eq_cubeToSphere_iff]
  exact Or.inr
    ⟨Cube.snoc_mem_boundary_iff.2 (Or.inl hy), Cube.snoc_mem_boundary_iff.2 (Or.inl hz)⟩

/-! ### The suspension map -/

variable (n) in
/-- The **suspension map** `σ : Sⁿ × I → Sⁿ⁺¹`, the map through which the cube map of `Iⁿ⁺¹`
factors along `q × id : Iⁿ × I → Sⁿ × I`: it sends `(q y, t)` to the image of the cube point
`(y, t)`, the interval coordinate last (`TauCeti.sphereSuspensionMap_cubeToSphere`). -/
def sphereSuspensionMap [NeZero n] :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × I,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
  (liftProdCubeToSphere (cubeSuspensionAux n) cubeSuspensionAux_boundary).comp
    ContinuousMap.prodSwap

/-- The suspension map sends `(q y, t)` to the cube map of `Iⁿ⁺¹` at `(y, t)`. -/
@[simp]
theorem sphereSuspensionMap_cubeToSphere [NeZero n] (y : I^(Fin n)) (t : I) :
    sphereSuspensionMap n (cubeToSphere n y, t) = cubeToSphere (n + 1) (Fin.snoc y t) := by
  rw [sphereSuspensionMap, ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply]
  exact (liftProdCubeToSphere_apply _ _ t y).trans (cubeSuspensionAux_apply t y)

/-- The suspension map collapses exactly the locus `Sⁿ × ∂I ∪ {e_last} × I`, to the north
pole. -/
theorem sphereSuspensionMap_eq_sphereNorthPole_iff [NeZero n]
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × I} :
    sphereSuspensionMap n p = sphereNorthPole (n + 1) ↔
      p.1 = sphereNorthPole n ∨ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨y, rfl⟩ := cubeToSphere_surjective n x
  simp only [sphereSuspensionMap_cubeToSphere, cubeToSphere_eq_sphereNorthPole_iff,
    Cube.snoc_mem_boundary_iff]

/-- The suspension map identifies two points exactly when they are equal or both lie on the
locus `Sⁿ × ∂I ∪ {e_last} × I`. -/
theorem sphereSuspensionMap_eq_sphereSuspensionMap_iff [NeZero n]
    {p p' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × I} :
    sphereSuspensionMap n p = sphereSuspensionMap n p' ↔
      p = p' ∨ (p.1 = sphereNorthPole n ∨ p.2 = 0 ∨ p.2 = 1) ∧
        (p'.1 = sphereNorthPole n ∨ p'.2 = 0 ∨ p'.2 = 1) := by
  rw [← sphereSuspensionMap_eq_sphereNorthPole_iff, ← sphereSuspensionMap_eq_sphereNorthPole_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := p'
    obtain ⟨y, rfl⟩ := cubeToSphere_surjective n x
    obtain ⟨y', rfl⟩ := cubeToSphere_surjective n x'
    have h' := h
    rw [sphereSuspensionMap_cubeToSphere, sphereSuspensionMap_cubeToSphere,
      cubeToSphere_eq_cubeToSphere_iff] at h'
    rcases h' with h' | ⟨hb, -⟩
    · obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 h'
      exact Or.inl rfl
    · have hn : sphereSuspensionMap n (cubeToSphere n y, t) = sphereNorthPole (n + 1) := by
        rwa [sphereSuspensionMap_cubeToSphere, cubeToSphere_eq_sphereNorthPole_iff]
      exact Or.inr ⟨hn, h ▸ hn⟩
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · rw [h, h']

/-- The suspension map collapses the segment over the north pole. -/
@[simp]
theorem sphereSuspensionMap_sphereNorthPole [NeZero n] (t : I) :
    sphereSuspensionMap n (sphereNorthPole n, t) = sphereNorthPole (n + 1) :=
  sphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inl rfl)

/-- The suspension map collapses the bottom of the cylinder. -/
@[simp]
theorem sphereSuspensionMap_zero [NeZero n] (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereSuspensionMap n (x, 0) = sphereNorthPole (n + 1) :=
  sphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inr (Or.inl rfl))

/-- The suspension map collapses the top of the cylinder. -/
@[simp]
theorem sphereSuspensionMap_one [NeZero n] (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereSuspensionMap n (x, 1) = sphereNorthPole (n + 1) :=
  sphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inr (Or.inr rfl))

/-- The suspension map is surjective. -/
theorem sphereSuspensionMap_surjective [NeZero n] :
    Function.Surjective (sphereSuspensionMap n) := by
  intro z
  obtain ⟨w, rfl⟩ := cubeToSphere_surjective (n + 1) z
  refine ⟨(cubeToSphere n (Fin.init w), w (Fin.last n)), ?_⟩
  rw [sphereSuspensionMap_cubeToSphere, Fin.snoc_init_self]

/-! ### The reduced suspension -/

variable (n) in
/-- **The reduced suspension of `Sⁿ` is `Sⁿ⁺¹`, for `n ≥ 1`, through the cube maps.** The reduced
suspension `ΣSⁿ = (Sⁿ × I) / (Sⁿ × ∂I ∪ {e_last} × I)` is homeomorphic to `Sⁿ⁺¹` by the map
induced by the suspension map `TauCeti.sphereSuspensionMap`, which sends `[q y, t]` to the cube map
of `Iⁿ⁺¹` at `(y, t)`, the interval coordinate last, and the basepoint to the north pole. This is
the case `n ≥ 1` of `TauCeti.sphereReducedSuspensionHomeomorph`. -/
def cubeSphereReducedSuspensionHomeomorph [NeZero n] :
    ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 :=
  (ReducedSuspension.homeomorphOrdinaryPairQuotient _ _).trans <|
    TopPair.ordinaryPairQuotientHomeomorph (reducedSuspensionPair _ (sphereNorthPole n))
      (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1))
      (TopCat.ofHom (sphereSuspensionMap n)) (sphereNorthPole (n + 1))
      (fun _ ↦ by
        rw [TopPair.range_ofSubset_map]
        exact sphereSuspensionMap_eq_sphereNorthPole_iff.trans mem_reducedSuspensionLocus.symm)
      (fun _ _ hp h ↦ by
        rw [TopPair.range_ofSubset_map] at hp
        exact (sphereSuspensionMap_eq_sphereSuspensionMap_iff.1 h).resolve_right
          fun h' ↦ hp (mem_reducedSuspensionLocus.2 h'.1))
      (fun z _ ↦ sphereSuspensionMap_surjective z)

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` sends `[x, t]` to the image of `(x, t)` under the suspension
map. -/
@[simp]
theorem cubeSphereReducedSuspensionHomeomorph_mk [NeZero n]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × I) :
    cubeSphereReducedSuspensionHomeomorph n (ReducedSuspension.mk p) = sphereSuspensionMap n p := by
  rw [cubeSphereReducedSuspensionHomeomorph, Homeomorph.trans_apply,
    ReducedSuspension.homeomorphOrdinaryPairQuotient_mk]
  exact TopPair.ordinaryPairQuotientHomeomorph_π (reducedSuspensionPair _ (sphereNorthPole n))
    (f := TopCat.ofHom (sphereSuspensionMap n)) _ _ _ p

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` sends the basepoint to the north pole. -/
@[simp]
theorem cubeSphereReducedSuspensionHomeomorph_basepoint [NeZero n] :
    cubeSphereReducedSuspensionHomeomorph n ReducedSuspension.basepoint =
      sphereNorthPole (n + 1) := by
  rw [cubeSphereReducedSuspensionHomeomorph, Homeomorph.trans_apply,
    ReducedSuspension.homeomorphOrdinaryPairQuotient_basepoint]
  exact TopPair.ordinaryPairQuotientHomeomorph_basepoint _ _ _ _

/-! ### The zero-sphere -/

/-- A point of the zero-sphere other than the north pole is its antipode, so any two such points
are equal. -/
private lemma eq_of_ne_sphereNorthPole_zero {x x' : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1}
    (hx : x ≠ sphereNorthPole 0) (hx' : x' ≠ sphereNorthPole 0) : x = x' := by
  have key (y : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) (hy : y ≠ sphereNorthPole 0) :
      (y : EuclideanSpace ℝ (Fin (0 + 1))) = -(sphereNorthPole 0 : EuclideanSpace ℝ (Fin 1)) := by
    have hy' := (sphere_eq_pair_of_finrank_eq_one finrank_euclideanSpace_fin
      (sphereNorthPole 0).property).subset y.property
    exact hy'.resolve_left fun h ↦ hy (Subtype.ext h)
  exact Subtype.ext ((key x hx).trans (key x' hx').symm)

/-- The **suspension map of the zero-sphere** `S⁰ × I → S¹`: the segment over the north pole of
`S⁰` goes to the north pole of `S¹`, and the segment over the other point runs once around the
circle along the cube map of `I¹`. -/
def zeroSphereSuspensionMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × I,
      sphere (0 : EuclideanSpace ℝ (Fin (0 + 1 + 1))) 1) where
  toFun p := if p.1 = sphereNorthPole 0 then sphereNorthPole 1 else cubeToSphere 1 fun _ ↦ p.2
  continuous_toFun := by
    have := discreteTopology_sphere_of_finrank_eq_one
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1)) 0 1
    refine continuous_prod_of_discrete_left.2 fun x ↦ ?_
    by_cases h : x = sphereNorthPole 0
    · simpa only [h, ↓reduceIte] using continuous_const
    · simp only [h, ↓reduceIte]
      fun_prop

/-- The suspension map of the zero-sphere collapses the segment over the north pole. -/
@[simp]
theorem zeroSphereSuspensionMap_sphereNorthPole (t : I) :
    zeroSphereSuspensionMap (sphereNorthPole 0, t) = sphereNorthPole 1 := by
  simp [zeroSphereSuspensionMap]

/-- The suspension map of the zero-sphere runs the segment over the other point of `S⁰` along the
cube map of `I¹`. -/
@[simp]
theorem zeroSphereSuspensionMap_neg_sphereNorthPole (t : I) :
    zeroSphereSuspensionMap (-sphereNorthPole 0, t) = cubeToSphere 1 fun _ ↦ t := by
  have hs : -sphereNorthPole 0 ≠ sphereNorthPole 0 :=
    (ne_neg_of_mem_unit_sphere ℝ (sphereNorthPole 0)).symm
  simp [zeroSphereSuspensionMap, hs]

/-- The suspension map of the zero-sphere collapses exactly the locus `S⁰ × ∂I ∪ {e_last} × I`, to
the north pole. -/
theorem zeroSphereSuspensionMap_eq_sphereNorthPole_iff
    {p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × I} :
    zeroSphereSuspensionMap p = sphereNorthPole 1 ↔
      p.1 = sphereNorthPole 0 ∨ p.2 = 0 ∨ p.2 = 1 := by
  by_cases h : p.1 = sphereNorthPole 0
  · simp [zeroSphereSuspensionMap, h]
  · simp [zeroSphereSuspensionMap, h, cubeToSphere_eq_sphereNorthPole_iff,
      Cube.boundary]

/-- The suspension map of the zero-sphere identifies two points exactly when they are equal or
both lie on the locus `S⁰ × ∂I ∪ {e_last} × I`. -/
theorem zeroSphereSuspensionMap_eq_zeroSphereSuspensionMap_iff
    {p p' : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × I} :
    zeroSphereSuspensionMap p = zeroSphereSuspensionMap p' ↔
      p = p' ∨ (p.1 = sphereNorthPole 0 ∨ p.2 = 0 ∨ p.2 = 1) ∧
        (p'.1 = sphereNorthPole 0 ∨ p'.2 = 0 ∨ p'.2 = 1) := by
  rw [← zeroSphereSuspensionMap_eq_sphereNorthPole_iff,
    ← zeroSphereSuspensionMap_eq_sphereNorthPole_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hn : zeroSphereSuspensionMap p = sphereNorthPole 1
    · exact Or.inr ⟨hn, h ▸ hn⟩
    · -- Off the collapsed locus both points lie over the south pole, and the cube map of `I¹` is
      -- injective off the boundary.
      have hn' : ¬zeroSphereSuspensionMap p' = sphereNorthPole 1 := h ▸ hn
      rw [zeroSphereSuspensionMap_eq_sphereNorthPole_iff, not_or] at hn hn'
      obtain ⟨x, t⟩ := p
      obtain ⟨x', t'⟩ := p'
      obtain rfl := eq_of_ne_sphereNorthPole_zero hn.1 hn'.1
      simp only [zeroSphereSuspensionMap, ContinuousMap.coe_mk, hn.1, ↓reduceIte,
        cubeToSphere_eq_cubeToSphere_iff, Cube.boundary, Set.mem_ofPred_eq, exists_const] at h
      rcases h with h | ⟨h, -⟩
      · exact Or.inl (Prod.ext rfl (congrFun h 0))
      · exact absurd h hn.2
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · rw [h, h']

/-- The suspension map of the zero-sphere collapses the bottom of the cylinder. -/
@[simp]
theorem zeroSphereSuspensionMap_zero (x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    zeroSphereSuspensionMap (x, 0) = sphereNorthPole 1 :=
  zeroSphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inr (Or.inl rfl))

/-- The suspension map of the zero-sphere collapses the top of the cylinder. -/
@[simp]
theorem zeroSphereSuspensionMap_one (x : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    zeroSphereSuspensionMap (x, 1) = sphereNorthPole 1 :=
  zeroSphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inr (Or.inr rfl))

/-- The suspension map of the zero-sphere is surjective. -/
theorem zeroSphereSuspensionMap_surjective : Function.Surjective zeroSphereSuspensionMap := by
  intro z
  by_cases hz : z = sphereNorthPole 1
  · exact ⟨(sphereNorthPole 0, 0), zeroSphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inl rfl)
      |>.trans hz.symm⟩
  · obtain ⟨y, rfl⟩ := exists_cubeToSphere_eq_of_ne hz
    refine ⟨(-sphereNorthPole 0, y 0), ?_⟩
    rw [zeroSphereSuspensionMap_neg_sphereNorthPole]
    exact congrArg (cubeToSphere 1) (funext fun i ↦ by rw [Subsingleton.elim i 0])

/-- **The reduced suspension of `S⁰` is `S¹`.** The reduced suspension
`ΣS⁰ = (S⁰ × I) / (S⁰ × ∂I ∪ {e_last} × I)` is homeomorphic to `S¹` by the map induced by
`TauCeti.zeroSphereSuspensionMap`, sending the basepoint to the north pole. This is the case
`n = 0` of `TauCeti.sphereReducedSuspensionHomeomorph`, where `S⁰` is not a quotient of a cube. -/
def zeroSphereReducedSuspensionHomeomorph :
    ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) (sphereNorthPole 0) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (0 + 1 + 1))) 1 :=
  (ReducedSuspension.homeomorphOrdinaryPairQuotient _ _).trans <|
    TopPair.ordinaryPairQuotientHomeomorph (reducedSuspensionPair _ (sphereNorthPole 0))
      (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1 + 1))) 1))
      (TopCat.ofHom zeroSphereSuspensionMap) (sphereNorthPole 1)
      (fun _ ↦ by
        rw [TopPair.range_ofSubset_map]
        exact zeroSphereSuspensionMap_eq_sphereNorthPole_iff.trans
          mem_reducedSuspensionLocus.symm)
      (fun _ _ hp h ↦ by
        rw [TopPair.range_ofSubset_map] at hp
        exact (zeroSphereSuspensionMap_eq_zeroSphereSuspensionMap_iff.1 h).resolve_right
          fun h' ↦ hp (mem_reducedSuspensionLocus.2 h'.1))
      (fun z _ ↦ zeroSphereSuspensionMap_surjective z)

/-- The homeomorphism `ΣS⁰ ≃ₜ S¹` sends `[x, t]` to the image of `(x, t)` under the suspension
map of the zero-sphere. -/
@[simp]
theorem zeroSphereReducedSuspensionHomeomorph_mk
    (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × I) :
    zeroSphereReducedSuspensionHomeomorph (ReducedSuspension.mk p) = zeroSphereSuspensionMap p := by
  rw [zeroSphereReducedSuspensionHomeomorph, Homeomorph.trans_apply,
    ReducedSuspension.homeomorphOrdinaryPairQuotient_mk]
  exact TopPair.ordinaryPairQuotientHomeomorph_π (reducedSuspensionPair _ (sphereNorthPole 0))
    (f := TopCat.ofHom zeroSphereSuspensionMap) _ _ _ p

/-- The homeomorphism `ΣS⁰ ≃ₜ S¹` sends the basepoint to the north pole. -/
@[simp]
theorem zeroSphereReducedSuspensionHomeomorph_basepoint :
    zeroSphereReducedSuspensionHomeomorph ReducedSuspension.basepoint = sphereNorthPole 1 := by
  rw [zeroSphereReducedSuspensionHomeomorph, Homeomorph.trans_apply,
    ReducedSuspension.homeomorphOrdinaryPairQuotient_basepoint]
  exact TopPair.ordinaryPairQuotientHomeomorph_basepoint _ _ _ _

/-! ### All dimensions -/

/-- **The reduced suspension of `Sⁿ` is `Sⁿ⁺¹`, for every `n ≥ 0`**: the homeomorphism
`ΣSⁿ ≃ₜ Sⁿ⁺¹` given by `TauCeti.zeroSphereReducedSuspensionHomeomorph` for `n = 0` and by
`TauCeti.cubeSphereReducedSuspensionHomeomorph` for `n ≥ 1`. -/
def sphereReducedSuspensionHomeomorph : (n : ℕ) →
    ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1
  | 0 => zeroSphereReducedSuspensionHomeomorph
  | n + 1 => cubeSphereReducedSuspensionHomeomorph (n + 1)

/-- For `n = 0`, the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` is
`TauCeti.zeroSphereReducedSuspensionHomeomorph`. -/
@[simp]
theorem sphereReducedSuspensionHomeomorph_zero :
    sphereReducedSuspensionHomeomorph 0 = zeroSphereReducedSuspensionHomeomorph :=
  (rfl)

/-- For `n ≥ 1`, the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` is
`TauCeti.cubeSphereReducedSuspensionHomeomorph`. -/
theorem sphereReducedSuspensionHomeomorph_eq [NeZero n] :
    sphereReducedSuspensionHomeomorph n = cubeSphereReducedSuspensionHomeomorph n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rfl

/-- For `n = 0`, the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` sends `[x, t]` to the image of `(x, t)` under
the suspension map of the zero-sphere. -/
theorem sphereReducedSuspensionHomeomorph_zero_mk
    (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × I) :
    sphereReducedSuspensionHomeomorph 0 (ReducedSuspension.mk p) = zeroSphereSuspensionMap p :=
  zeroSphereReducedSuspensionHomeomorph_mk p

/-- For `n ≥ 1`, the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` sends `[x, t]` to the image of `(x, t)` under
the suspension map. -/
@[simp]
theorem sphereReducedSuspensionHomeomorph_mk [NeZero n]
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × I) :
    sphereReducedSuspensionHomeomorph n (ReducedSuspension.mk p) = sphereSuspensionMap n p := by
  rw [sphereReducedSuspensionHomeomorph_eq, cubeSphereReducedSuspensionHomeomorph_mk]

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` sends the basepoint to the north pole. -/
@[simp]
theorem sphereReducedSuspensionHomeomorph_basepoint : (n : ℕ) →
    sphereReducedSuspensionHomeomorph n ReducedSuspension.basepoint = sphereNorthPole (n + 1)
  | 0 => zeroSphereReducedSuspensionHomeomorph_basepoint
  | _ + 1 => cubeSphereReducedSuspensionHomeomorph_basepoint

/-- **Uniqueness.** A function on `ΣSⁿ` that reads the cube maps with the interval coordinate last,
sending `[q y, t]` to the cube map of `Iⁿ⁺¹` at `(y, t)`, is
`TauCeti.sphereReducedSuspensionHomeomorph`. -/
theorem eq_sphereReducedSuspensionHomeomorph [NeZero n]
    (g : ReducedSuspension (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) →
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
    (hg : ∀ (y : I^(Fin n)) (t : I),
      g (ReducedSuspension.mk (cubeToSphere n y, t)) = cubeToSphere (n + 1) (Fin.snoc y t)) :
    g = sphereReducedSuspensionHomeomorph n := by
  funext z
  obtain ⟨⟨x, t⟩, rfl⟩ := ReducedSuspension.mk_surjective z
  obtain ⟨y, rfl⟩ := cubeToSphere_surjective n x
  rw [hg, sphereReducedSuspensionHomeomorph_mk, sphereSuspensionMap_cubeToSphere]

end TauCeti
