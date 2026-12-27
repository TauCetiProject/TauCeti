/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.LinearAlgebra.Projection

/-!
# Orthogonal projections and linear maps

A linear map agrees with its composition with the orthogonal projection onto the orthogonal
complement of its kernel whenever the kernel admits an orthogonal projection.

The normal part `Θ.normalPart Δ = P_{(range Θ)ᗮ} Δ P_{ker Θ}` of a linear map `Δ` with respect to
`Θ` defines an idempotent operation `Δ ↦ Θ.normalPart Δ`, and for finite-dimensional source and
target the tangent part `Δ - Θ.normalPart Δ` has rank at most `2 * rank Θ`.

## Main results

* `LinearMap.map_starProjection_eq_of_le_comap`: a semilinear map preserving the subspace and
  its orthogonal complement commutes with the projections, by
  `Submodule.projection_map_apply_of_mem`.
* `LinearMap.apply_sub_starProjection_ker`,
  `LinearMap.comp_starProjection_ker_eq_zero`,
  `LinearMap.adjoint_comp_starProjection_orthogonal_range_eq_zero`,
  `LinearMap.sub_starProjection_comp_eq_add`,
  `LinearMap.normalPart`, `LinearMap.normalPart_def`,
  `LinearMap.normalPart_normalPart`, `LinearMap.normalPart_self`,
  `LinearMap.adjoint_comp_normalPart_eq_zero`, `LinearMap.comp_adjoint_normalPart_eq_zero`,
  `LinearMap.finrank_range_sub_starProjection_comp_le`,
  `LinearMap.finrank_range_sub_normalPart_le`,
  `ContinuousLinearMap.comp_starProjection_orthogonal_ker`,
  `ContinuousLinearMap.comp_starProjection_orthogonal_ker_of_ker_le`: kernel, range, and
  tangent–normal projection identities and rank bounds.
* `LinearMap.exists_infDist_inf_ker_le`: distance to `P ⊓ ker D` is controlled by distance to `P`
  plus a multiple of `‖D (P.starProjection w)‖`.
* `LinearMap.adjoint_projection_sub_mem_orthogonal`,
  `LinearMap.adjoint_sub_comp_projection_mem_orthogonal`: for any projection `Q` onto `L` along a
  complement `q` in finite dimension, `Q† a - a ∈ Lᗮ`, and if `B` agrees with `A` on `L`, then
  `(B - A ∘ₗ Q)† g ∈ Lᗮ`.
-/

public section

noncomputable section

namespace LinearMap

open scoped InnerProductSpace

/-- A semilinear map taking `V` into `W` and `Vᗮ` into `Wᗮ` commutes with their orthogonal
projections. -/
theorem map_starProjection_eq_of_le_comap {𝕜 𝕝 E F : Type*} [RCLike 𝕜] [RCLike 𝕝]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕝 F]
    {σ : 𝕜 →+* 𝕝} (f : E →ₛₗ[σ] F) {V : Submodule 𝕜 E} {W : Submodule 𝕝 F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hV : V ≤ W.comap f) (hV' : Vᗮ ≤ Wᗮ.comap f) (x : E) :
    f (V.starProjection x) = W.starProjection (f x) := by
  rw [V.starProjection_apply_eq_isComplProjection, W.starProjection_apply_eq_isComplProjection]
  exact (Submodule.projection_map_apply_of_mem V.isCompl_orthogonal W.isCompl_orthogonal
    f.toAddMonoidHom (fun _ hx ↦ hV hx) (fun _ hx ↦ hV' hx) x).symm

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A linear map does not see the component of a vector in its kernel. -/
@[simp]
theorem apply_sub_starProjection_ker (u : E →ₗ[𝕜] F) [u.ker.HasOrthogonalProjection]
    (x : E) : u (x - u.ker.starProjection x) = u x := by
  have hx := Submodule.starProjection_apply_mem u.ker x
  rw [mem_ker] at hx
  simpa only [map_add, hx, add_zero] using
    congrArg u (sub_add_cancel x (u.ker.starProjection x))

/-- Composing `Θ` on the right with the orthogonal projection onto `ker Θ` vanishes. -/
@[simp]
theorem comp_starProjection_ker_eq_zero (Θ : E →ₗ[𝕜] F) [Θ.ker.HasOrthogonalProjection] :
    Θ ∘ₗ (ker Θ).starProjection.toLinearMap = 0 := by
  ext x
  exact mem_ker.mp ((ker Θ).starProjection_apply_mem x)

section NormalPart

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- The tangent part `Δ - P_W Δ P_K` decomposes as `P_{Wᗮ} Δ + P_W Δ P_{Kᗮ}`. -/
theorem sub_starProjection_comp_eq_add (Δ : E →ₗ[𝕜] F') (W : Submodule 𝕜 F')
    (K : Submodule 𝕜 E) [W.HasOrthogonalProjection] [K.HasOrthogonalProjection] :
    Δ - W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap =
      Wᗮ.starProjection.toLinearMap ∘ₗ Δ +
        W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap := by
  have hΔ : Δ = W.starProjection.toLinearMap ∘ₗ Δ + Wᗮ.starProjection.toLinearMap ∘ₗ Δ := by
    conv_lhs =>
      rw [← id_comp Δ, W.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement, add_comp]
  have hWΔ : W.starProjection.toLinearMap ∘ₗ Δ =
      W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap +
        W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap := by
    conv_lhs =>
      rw [← comp_id (W.starProjection.toLinearMap ∘ₗ Δ),
        K.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement, comp_add]
      simp only [comp_assoc]
  conv_lhs =>
    arg 1
    rw [hΔ, hWΔ]
  rw [add_assoc, add_sub_cancel_left]
  exact add_comm _ _

/-- For finite-dimensional `E` and `F'`, the tangent part `Δ - P_W Δ P_K` of a linear map with
respect to orthogonal projections onto `W ≤ F'` and `K ≤ E` has rank at most `dim Wᗮ + dim Kᗮ`. -/
theorem finrank_range_sub_starProjection_comp_le [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F'] (Δ : E →ₗ[𝕜] F') (W : Submodule 𝕜 F') (K : Submodule 𝕜 E) :
    Module.finrank 𝕜
        (range (Δ - W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap)) ≤
      Module.finrank 𝕜 Wᗮ + Module.finrank 𝕜 Kᗮ := by
  rw [Δ.sub_starProjection_comp_eq_add W K]
  set T₁ : E →ₗ[𝕜] F' := Wᗮ.starProjection.toLinearMap ∘ₗ Δ
  set T₂ : E →ₗ[𝕜] F' := W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ Kᗮ.starProjection.toLinearMap
  have h1 : Module.finrank 𝕜 (range T₁) ≤ Module.finrank 𝕜 Wᗮ := by
    calc Module.finrank 𝕜 (range T₁)
        ≤ Module.finrank 𝕜 (range Wᗮ.starProjection.toLinearMap) :=
          Submodule.finrank_mono (range_comp_le_range _ _)
      _ = Module.finrank 𝕜 Wᗮ := by rw [Wᗮ.range_starProjection]
  have h2 : Module.finrank 𝕜 (range T₂) ≤ Module.finrank 𝕜 Kᗮ :=
    Kᗮ.finrank_range_comp_starProjection_le (W.starProjection.toLinearMap ∘ₗ Δ)
  exact ((Submodule.finrank_mono (range_add_le T₁ T₂)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add h1 h2)

/-- The canonical normal-part operator `Δ ↦ P_{(range Θ)ᗮ} Δ P_{ker Θ}` with respect to `Θ`. -/
def normalPart (Θ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : (E →ₗ[𝕜] F') →ₗ[𝕜] (E →ₗ[𝕜] F') :=
  compRight 𝕜 (range Θ)ᗮ.starProjection.toLinearMap ∘ₗ
    lcomp 𝕜 F' (ker Θ).starProjection.toLinearMap

/-- Unfolding theorem for `LinearMap.normalPart`:
`Θ.normalPart Δ = P_{(range Θ)ᗮ} ∘ₗ Δ ∘ₗ P_{ker Θ}`. -/
theorem normalPart_def (Θ Δ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] :
    Θ.normalPart Δ =
      (range Θ)ᗮ.starProjection.toLinearMap ∘ₗ Δ ∘ₗ (ker Θ).starProjection.toLinearMap :=
  (rfl)

/-- The canonical normal part operation `Δ ↦ Θ.normalPart Δ` is idempotent. -/
@[simp]
theorem normalPart_normalPart (Θ Δ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : Θ.normalPart (Θ.normalPart Δ) = Θ.normalPart Δ := by
  simp only [normalPart_def]
  exact (range Θ)ᗮ.starProjection_comp_comp_starProjection_idem (ker Θ) Δ

/-- The canonical normal part of `Θ` with respect to itself is `0`. -/
@[simp]
theorem normalPart_self (Θ : E →ₗ[𝕜] F') [(range Θ)ᗮ.HasOrthogonalProjection]
    [(ker Θ).HasOrthogonalProjection] : Θ.normalPart Θ = 0 := by
  simp only [normalPart_def, comp_starProjection_ker_eq_zero, comp_zero]

/-- For finite-dimensional `E` and `F'` and a target map `Θ`, the canonical tangent part
`Δ - Θ.normalPart Δ` has rank at most `2 * rank Θ`. -/
theorem finrank_range_sub_normalPart_le [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F']
    (Θ Δ : E →ₗ[𝕜] F') :
    Module.finrank 𝕜 (range (Δ - Θ.normalPart Δ)) ≤ 2 * Module.finrank 𝕜 (range Θ) := by
  rw [normalPart_def]
  have h := Δ.finrank_range_sub_starProjection_comp_le (range Θ)ᗮ (ker Θ)
  rwa [Submodule.orthogonal_orthogonal, orthogonal_ker, finrank_range_adjoint, ← two_mul] at h

section Adjoint

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F']

/-- Composing `Θ†` on the right with the orthogonal projection onto `(range Θ)ᗮ` vanishes. -/
@[simp]
theorem adjoint_comp_starProjection_orthogonal_range_eq_zero (Θ : E →ₗ[𝕜] F') :
    adjoint Θ ∘ₗ (range Θ)ᗮ.starProjection.toLinearMap = 0 := by
  convert (adjoint Θ).comp_starProjection_ker_eq_zero
  exact orthogonal_range Θ

/-- The canonical normal part `Θ.normalPart Δ` satisfies `Θ† (Θ.normalPart Δ) = 0`. -/
@[simp]
theorem adjoint_comp_normalPart_eq_zero (Θ Δ : E →ₗ[𝕜] F') : adjoint Θ ∘ₗ Θ.normalPart Δ = 0 := by
  rw [normalPart_def, ← comp_assoc, adjoint_comp_starProjection_orthogonal_range_eq_zero, zero_comp]

/-- The canonical normal part `Θ.normalPart Δ` satisfies `Θ (Θ.normalPart Δ)† = 0`. -/
@[simp]
theorem comp_adjoint_normalPart_eq_zero (Θ Δ : E →ₗ[𝕜] F') : Θ ∘ₗ adjoint (Θ.normalPart Δ) = 0 := by
  rw [normalPart_def]
  simp only [adjoint_comp, (ker Θ).starProjection_isSymmetric.adjoint_eq,
    ← comp_assoc, comp_starProjection_ker_eq_zero, zero_comp]

/-- If `B` agrees with `A` on `L`, then `(B - A ∘ₗ Q)† g ∈ Lᗮ` for any projection `Q` onto `L`
along a complement `q`. -/
theorem adjoint_sub_comp_projection_mem_orthogonal {L q : Submodule 𝕜 E} (h : IsCompl L q)
    {A B : E →ₗ[𝕜] F'} (hAB : Set.EqOn B A L) (g : F') :
    (B - A ∘ₗ L.projection q h).adjoint g ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal]
  intro m hm
  rw [adjoint_inner_right, LinearMap.sub_apply, comp_apply,
    Submodule.projection_apply_of_mem_left h hm, hAB hm, sub_self, inner_zero_left]

end Adjoint

end NormalPart

/-- For any projection `Q` onto `L` along a complement `q`, `Q† a - a ∈ Lᗮ`. -/
theorem adjoint_projection_sub_mem_orthogonal [FiniteDimensional 𝕜 E] {L q : Submodule 𝕜 E}
    (h : IsCompl L q) (a : E) : (L.projection q h).adjoint a - a ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal]
  intro m hm
  rw [inner_sub_right, adjoint_inner_right, Submodule.projection_apply_of_mem_left h hm, sub_self]

/-- **Subspace-kernel distance bound.** For `D : E →ₗ[𝕜] F` on a finite-dimensional inner product
space and `P ≤ E`, `infDist w (P ⊓ ker D)` is bounded by
`infDist w P + c * ‖D (P.starProjection w)‖`. -/
theorem exists_infDist_inf_ker_le {F : Type*} [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (D : E →ₗ[𝕜] F) (P : Submodule 𝕜 E) :
    ∃ c : NNReal, 0 < c ∧ ∀ w : E,
      Metric.infDist w ((P ⊓ LinearMap.ker D : Submodule 𝕜 E) : Set E) ≤
        Metric.infDist w (P : Set E) + c * ‖D (P.starProjection w)‖ := by
  set K₀ : Submodule 𝕜 E := P ⊓ LinearMap.ker D; set M : Submodule 𝕜 E := P ⊓ K₀ᗮ
  have hM_inj : LinearMap.ker (D.comp M.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; rintro ⟨m, hmP, hmK⟩ ⟨n, hnP, hnK⟩ hmn; ext
    have hsub : m - n ∈ K₀ ⊓ K₀ᗮ := ⟨⟨P.sub_mem hmP hnP, LinearMap.mem_ker.mpr (by
      simpa [map_sub, sub_eq_zero] using hmn)⟩, K₀ᗮ.sub_mem hmK hnK⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp (Submodule.inf_orthogonal_eq_bot K₀ ▸ hsub))
  obtain ⟨c, hc0, hc_anti⟩ := (D.comp M.subtype).exists_antilipschitzWith hM_inj
  refine ⟨c, hc0, fun w => ?_⟩
  let p := P.starProjection w; let q := K₀.starProjection p
  have hqK : q ∈ K₀ := K₀.starProjection_apply_mem p
  have hnorm_m : ‖p - q‖ ≤ c * ‖D p‖ := by
    simpa [Subtype.dist_eq, map_sub, LinearMap.mem_ker.mp hqK.2] using hc_anti.le_mul_dist
      ⟨p - q, P.sub_mem (P.starProjection_apply_mem w) hqK.1,
        K₀.sub_starProjection_mem_orthogonal p⟩ 0
  exact ((Metric.infDist_le_dist_of_mem hqK).trans (dist_triangle w p q)).trans <| by
    rw [P.dist_starProjection_eq_infDist w, dist_eq_norm]; gcongr

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `ker y ≤ ker u`, then composing `u` with the orthogonal projection onto `(ker y)ᗮ` does
not change it. -/
theorem comp_starProjection_orthogonal_ker_of_ker_le {G : Type*} [AddCommMonoid G] [Module 𝕜 G]
    [TopologicalSpace G] (u : E →L[𝕜] F) (y : E →L[𝕜] G) [y.ker.HasOrthogonalProjection]
    (h : y.ker ≤ u.ker) : u ∘L y.kerᗮ.starProjection = u := by
  ext x
  have h0 : u (y.ker.starProjection x) = 0 := h (y.ker.starProjection_apply_mem x)
  rw [comp_apply]
  conv_rhs => rw [← y.ker.starProjection_add_starProjection_orthogonal x, map_add, h0, zero_add]

/-- Composing a continuous linear map with the orthogonal projection onto the orthogonal
complement of its kernel does not change it. -/
@[simp]
theorem comp_starProjection_orthogonal_ker (u : E →L[𝕜] F) [u.ker.HasOrthogonalProjection] :
    u ∘L u.kerᗮ.starProjection = u := u.comp_starProjection_orthogonal_ker_of_ker_le u le_rfl

/-- A continuous linear map takes the same value at `x` and at its projection onto `(ker u)ᗮ`. -/
theorem apply_starProjection_orthogonal_ker (u : E →L[𝕜] F) [u.ker.HasOrthogonalProjection]
    (x : E) : u (u.kerᗮ.starProjection x) = u x := congr($(u.comp_starProjection_orthogonal_ker) x)

end ContinuousLinearMap
