/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.DoubleCoset
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Transitivity of the unitary group on spheres

Let `U(n)` be the group of unitary `n × n` matrices over `𝕜 = ℝ` or `ℂ`, acting on `𝕜ⁿ`; for
`𝕜 = ℝ` it is the orthogonal group `O(n)`. Two families of vectors of `𝕜ⁿ` with the same Gram
matrix are related by a unitary matrix. For families of one vector this says that `U(n)` acts
transitively on every sphere `‖x‖ = r`. For families of two vectors it says that the stabilizer
`K_η` of a vector `η` acts transitively on the vectors with a given norm and a given inner product
with `η`, so that the double coset `K_η g K_η` is determined by `⟪η, g η⟫`. There is no restriction
on `n` or `η`. The results are stated for matrices indexed by any finite type.

## Main results

* `TauCeti.exists_unitaryGroup_smul_eq_of_inner_eq`: families with the same Gram matrix are related
  by a unitary matrix.
* `TauCeti.exists_smul_eq_unitary`: vectors of the same norm are related by a unitary matrix.
* `EuclideanSpace.orbit_unitaryGroup_eq_sphere`: the orbit of `η` under `U(n)` is the sphere of
  radius `‖η‖`.
* `TauCeti.exists_mem_stabilizer_unitaryGroup_smul_eq`: vectors with the same norm and the same
  inner product with `η` are related by a unitary matrix fixing `η`.
* `EuclideanSpace.exists_mul_mul_eq_iff_inner_unitaryGroup`: `h ∈ K_η g K_η` exactly when
  `⟪η, g η⟫ = ⟪η, h η⟫`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.2.2, p. 295.
* B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>, `SFVK/Spheres/Unitary.lean`,
  from which the proofs of transitivity by equality of Gram matrices are adapted.
-/

public section

open scoped InnerProductSpace Matrix.UnitaryGroup

open TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Families with the same Gram matrix are unitarily equivalent.** If `⟪v i, v j⟫ = ⟪w i, w j⟫`
for all `i` and `j`, then one unitary matrix `g` satisfies `g (v i) = w i` for all `i`. The index
type of the families is arbitrary. -/
theorem TauCeti.exists_unitaryGroup_smul_eq_of_inner_eq {κ : Type*} {v w : κ → EuclideanSpace 𝕜 ι}
    (h : ∀ i j, ⟪v i, v j⟫_𝕜 = ⟪w i, w j⟫_𝕜) :
    ∃ g : Matrix.unitaryGroup ι 𝕜, ∀ i, g • v i = w i := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_inner_eq h
  refine ⟨Matrix.UnitaryGroup.ofLinearIsometryEquiv e, fun i ↦ ?_⟩
  rw [← he i, ← Matrix.UnitaryGroup.toLp_ofLinearIsometryEquiv_mulVec, Submonoid.smul_def,
    ← Matrix.smul_eq_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp]

/-- **The unitary group is transitive on spheres.** Two vectors of `𝕜ⁿ` with the same norm are
related by a unitary matrix. -/
theorem TauCeti.exists_smul_eq_unitary {η ξ : EuclideanSpace 𝕜 ι} (h : ‖η‖ = ‖ξ‖) :
    ∃ g : Matrix.unitaryGroup ι 𝕜, g • η = ξ := by
  obtain ⟨g, hg⟩ := exists_unitaryGroup_smul_eq_of_inner_eq (κ := Unit) (v := fun _ ↦ η)
    (w := fun _ ↦ ξ) fun _ _ ↦ by rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h]
  exact ⟨g, hg ()⟩

/-- Every vector of `𝕜ⁿ` is moved by a unitary matrix to a vector with real coordinates. -/
theorem EuclideanSpace.exists_star_ofLp_unitaryGroup_smul_eq (η : EuclideanSpace 𝕜 ι) :
    ∃ u : Matrix.unitaryGroup ι 𝕜, star (u • η).ofLp = (u • η).ofLp := by
  obtain ⟨u, hu⟩ := exists_smul_eq_unitary (η := η)
    (ξ := WithLp.toLp 2 fun i ↦ ((‖η i‖ : ℝ) : 𝕜)) (by simp [EuclideanSpace.norm_eq])
  exact ⟨u, by ext i; simp [hu]⟩

/-- The orbit of a vector `η` of `𝕜ⁿ` under the unitary group is the sphere of radius `‖η‖`
about `0`. -/
theorem EuclideanSpace.orbit_unitaryGroup_eq_sphere (η : EuclideanSpace 𝕜 ι) :
    MulAction.orbit (Matrix.unitaryGroup ι 𝕜) η = Metric.sphere 0 ‖η‖ := by
  ext ξ
  rw [mem_sphere_zero_iff_norm, MulAction.mem_orbit_iff]
  refine ⟨?_, fun h ↦ exists_smul_eq_unitary h.symm⟩
  rintro ⟨g, rfl⟩
  exact IsIsometricSMul.norm_smul g η

/-- **The stabilizer of `η` is transitive on the parallel spheres.** Two vectors `x` and `y` of
`𝕜ⁿ` with the same inner product with `η` and the same norm are related by a unitary matrix
fixing `η`. -/
theorem TauCeti.exists_mem_stabilizer_unitaryGroup_smul_eq {η x y : EuclideanSpace 𝕜 ι}
    (hinner : ⟪η, x⟫_𝕜 = ⟪η, y⟫_𝕜) (hnorm : ‖x‖ = ‖y‖) :
    ∃ k ∈ MulAction.stabilizer (Matrix.unitaryGroup ι 𝕜) η, k • x = y := by
  have hinner' : ⟪x, η⟫_𝕜 = ⟪y, η⟫_𝕜 := by rw [← inner_conj_symm, hinner, inner_conj_symm]
  obtain ⟨k, hk⟩ := exists_unitaryGroup_smul_eq_of_inner_eq (v := ![η, x]) (w := ![η, y]) <| by
    simp [Fin.forall_fin_two, hinner, hinner', inner_self_eq_norm_sq_to_K, hnorm]
  exact ⟨k, by simpa using hk 0, by simpa using hk 1⟩

/-- **Double cosets of the stabilizer.** For every vector `η` of `𝕜ⁿ`, `h` lies in the double
coset `K_η g K_η` of the stabilizer `K_η` of `η` in the unitary group exactly when
`⟪η, g η⟫ = ⟪η, h η⟫`. -/
theorem EuclideanSpace.exists_mul_mul_eq_iff_inner_unitaryGroup (η : EuclideanSpace 𝕜 ι)
    (g h : Matrix.unitaryGroup ι 𝕜) :
    (∃ k₁ ∈ MulAction.stabilizer (Matrix.unitaryGroup ι 𝕜) η,
      ∃ k₂ ∈ MulAction.stabilizer (Matrix.unitaryGroup ι 𝕜) η, h = k₁ * g * k₂) ↔
      ⟪η, g • η⟫_𝕜 = ⟪η, h • η⟫_𝕜 :=
  exists_mul_mul_eq_iff_inner_of_forall_exists_smul_eq
    (fun _ _ he ↦ exists_mem_stabilizer_unitaryGroup_smul_eq he (by
      simp only [IsIsometricSMul.norm_smul])) g h
