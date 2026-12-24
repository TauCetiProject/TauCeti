/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.CochainProjection
import TauCeti.Analysis.Normed.Group.Prod

/-!
# Discrete stability of the mixed Hodge Laplacian

Consider consecutive differentials `d₀ : E → F` and `d₁ : F → G` of a real Hilbert complex.
Use the domain spaces with the graph inner products. In particular, the underlying inner product
of two elements of `E` is their graph inner product minus the inner product of their images
under `d₀`. On cycles the two inner products agree. This lets us write the mixed form entirely
in graph spaces. In particular, the discrete fields need not belong to the domains of
the adjoint differentials.

The third variable enforces orthogonality to discrete harmonic fields. These are the discrete
cycles orthogonal to the image of the preceding discrete differential.
`TauCeti.infSup_restrict_mixedHodgeForm_of_cochainProjection` gives a mesh-independent inf-sup bound
when the continuous Poincaré constants and cochain projection norms are uniformly bounded.

## References

* D. N. Arnold, *Finite Element Exterior Calculus*, CBMS-NSF Regional Conference Series in
  Applied Mathematics 93, SIAM, 2018, Theorems 5.3 and 5.4, p. 59.
-/

public section

noncomputable section

open scoped InnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {d₀ : E →L[ℝ] F} {d₁ : F →L[ℝ] G} {X : Submodule ℝ E} {Y : Submodule ℝ F}

namespace ContinuousLinearMap

/-- The mixed Hodge Laplacian form in graph inner products, with the constraint tested
against the negative of the harmonic test variable. -/
def mixedHodgeForm (d₀ : E →L[ℝ] F) (d₁ : F →L[ℝ] G) :
    E × F × F →L[ℝ] StrongDual ℝ (E × F × F) :=
  let s := fst ℝ E (F × F)
  let u := fst ℝ F F ∘L snd ℝ E (F × F)
  let p := snd ℝ F F ∘L snd ℝ E (F × F)
  let ds := d₀ ∘L s
  let du := d₁ ∘L u
  (innerSL ℝ).bilinearComp s s - (innerSL ℝ).bilinearComp ds ds -
    (innerSL ℝ).bilinearComp u ds + (innerSL ℝ).bilinearComp ds u +
    (innerSL ℝ).bilinearComp du du + (innerSL ℝ).bilinearComp p u -
    (innerSL ℝ).bilinearComp u p

/-- The three test equations pair with the flux, field and harmonic multiplier, respectively. -/
@[simp] theorem mixedHodgeForm_apply (x y : E × F × F) :
    d₀.mixedHodgeForm d₁ x y =
      ⟪x.1, y.1⟫_ℝ - ⟪d₀ x.1, d₀ y.1⟫_ℝ - ⟪x.2.1, d₀ y.1⟫_ℝ +
      ⟪d₀ x.1, y.2.1⟫_ℝ + ⟪d₁ x.2.1, d₁ y.2.1⟫_ℝ +
      ⟪x.2.2, y.2.1⟫_ℝ - ⟪x.2.1, y.2.2⟫_ℝ := by
  simp only [mixedHodgeForm, sub_apply, add_apply, bilinearComp_apply, innerSL_apply_apply,
    comp_apply, coe_fst', coe_snd']

/-- Trial and test triples for the mixed Hodge Laplacian on the subcomplex `X → Y`.
The multiplier belongs to the discrete harmonic space. -/
def mixedHodgeSpace (d₀ : E →L[ℝ] F) (d₁ : F →L[ℝ] G) (X : Submodule ℝ E)
    (Y : Submodule ℝ F) : Submodule ℝ (E × F × F) :=
  X.prod (Y.prod ((LinearMap.ker d₁.toLinearMap ⊓ Y) ⊓ (X.map d₀.toLinearMap)ᗮ))

/-- The mixed space is the product of the two discrete spaces and the harmonic subspace. -/
theorem mixedHodgeSpace_def :
    d₀.mixedHodgeSpace d₁ X Y =
      X.prod (Y.prod ((LinearMap.ker d₁.toLinearMap ⊓ Y) ⊓ (X.map d₀.toLinearMap)ᗮ)) := (rfl)

/-- Membership in the discrete mixed space, including both harmonicity conditions. -/
@[simp] theorem mem_mixedHodgeSpace_iff {x : E × F × F} :
    x ∈ d₀.mixedHodgeSpace d₁ X Y ↔ x.1 ∈ X ∧ x.2.1 ∈ Y ∧
      (d₁ x.2.2 = 0 ∧ x.2.2 ∈ Y) ∧ x.2.2 ∈ (X.map d₀.toLinearMap)ᗮ := by
  simp only [mixedHodgeSpace_def, Submodule.mem_prod, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap (mixedHodgeForm_apply mem_mixedHodgeSpace_iff)

variable {C : ℝ}

-- Split the discrete cycle component into a boundary b and a harmonic field h.
-- The extra copy of the boundary energy will absorb the cost of lifting b.
private theorem exists_boundary_harmonic
    [(LinearMap.ker d₁.toLinearMap ⊓ Y).HasOrthogonalProjection]
    [(X.map d₀.toLinearMap).HasOrthogonalProjection]
    (hd : X.map d₀.toLinearMap ≤ LinearMap.ker d₁.toLinearMap ⊓ Y)
    (hP : ∀ v ∈ Y, v ∈ (LinearMap.ker d₁.toLinearMap ⊓ Y)ᗮ → ‖v‖ ≤ C * ‖d₁ v‖)
    {u : F} (hu : u ∈ Y) :
    ∃ b ∈ X.map d₀.toLinearMap, ∃ h ∈ (LinearMap.ker d₁.toLinearMap ⊓ Y) ⊓
      (X.map d₀.toLinearMap)ᗮ, ‖b‖ ≤ ‖u‖ ∧ ‖h‖ ≤ ‖u‖ ∧
      ‖u‖ ^ 2 + ‖b‖ ^ 2 ≤ 2 * ⟪u, b⟫_ℝ + ⟪u, h⟫_ℝ + C ^ 2 * ‖d₁ u‖ ^ 2 := by
  let S := LinearMap.ker d₁.toLinearMap ⊓ Y
  let T := X.map d₀.toLinearMap
  let z := S.starProjection u
  let b := T.starProjection z
  have hz : z ∈ S := S.starProjection_apply_mem u
  have hb : b ∈ T := T.starProjection_apply_mem z
  have hzle : ‖z‖ ≤ ‖u‖ := S.norm_starProjection_apply_le u
  refine ⟨b, hb, z - b, ⟨S.sub_mem hz (hd hb), T.sub_starProjection_mem_orthogonal z⟩,
    (T.norm_starProjection_apply_le z).trans hzle, ?_, ?_⟩
  · exact (T.starProjection_orthogonal_val z ▸ Tᗮ.norm_starProjection_apply_le z).trans hzle
  have hperp : ‖u - z‖ ≤ C * ‖d₁ u‖ := by
    have hdz : d₁ z = 0 := LinearMap.mem_ker.mp hz.1
    simpa only [map_sub, hdz, sub_zero] using
      hP (u - z) (Y.sub_mem hu hz.2) (S.sub_starProjection_mem_orthogonal u)
  have hpyth : ‖u‖ ^ 2 = ‖z‖ ^ 2 + ‖u - z‖ ^ 2 := by
    rw [S.norm_sq_eq_add_norm_sq_starProjection u, S.starProjection_orthogonal_val]
  have huz : ⟪u - z, z⟫_ℝ = 0 := S.starProjection_inner_eq_zero u z hz
  have hub : ⟪u - z, b⟫_ℝ = 0 := S.starProjection_inner_eq_zero u b (hd hb)
  have hzb : ⟪z - b, b⟫_ℝ = 0 := T.starProjection_inner_eq_zero z b hb
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hperp 2
  rw [mul_pow] at hsq
  simp only [inner_sub_left, real_inner_self_eq_norm_sq] at huz hub hzb
  rw [inner_sub_right]
  linarith

-- The d₀τ correction in the middle slot cancels the graph correction in the first.
-- The field d₀w is the boundary component of u.
private theorem mixedHodgeForm_test {σ w τ : E} {u p h : F}
    (hτ : ∀ τ ∈ X, d₁ (d₀ τ) = 0 ∧ ⟪p, d₀ τ⟫_ℝ = 0)
    (hσ : σ ∈ X) (hw : w ∈ X) (hp : d₁ p = 0) (K : ℝ)
    (hτdef : τ = K • σ - (2 : ℝ) • w) :
    d₀.mixedHodgeForm d₁ (σ, u, p) (τ, K • u + d₀ τ + p, K • p - h) =
      K * ‖σ‖ ^ 2 - 2 * ⟪σ, w⟫_ℝ + 2 * ⟪u, d₀ w⟫_ℝ + K * ‖d₁ u‖ ^ 2 +
      ‖p‖ ^ 2 + ⟪u, h⟫_ℝ := by
  subst τ
  obtain ⟨hdσ, hpσ⟩ := hτ σ hσ
  obtain ⟨hdw, hpw⟩ := hτ w hw
  simp only [mixedHodgeForm_apply, map_add, map_sub, map_smul, hdσ, hdw, hp, smul_zero,
    sub_zero, add_zero, inner_add_right, inner_sub_right, real_inner_smul_right, hpσ, hpw,
    real_inner_self_eq_norm_sq, real_inner_comm u p, real_inner_comm u (d₀ σ),
    real_inner_comm p (d₀ σ)]
  ring

private theorem norm_mixedHodge_test_le {σ τ : E} {u p h : F} {K : ℝ}
    (hK : 0 ≤ K) (hτ : ‖τ‖ ≤ 2 * K * ‖(σ, u, p)‖) (hdτ : ‖d₀ τ‖ ≤ ‖τ‖)
    (hh : ‖h‖ ≤ ‖u‖) :
    ‖(τ, K • u + d₀ τ + p, K • p - h)‖ ≤ (3 * K + 1) * ‖(σ, u, p)‖ := by
  set N := ‖(σ, u, p)‖
  have hu : ‖u‖ ≤ N := (norm_fst_le (u, p)).trans (norm_snd_le (σ, u, p))
  have hp : ‖p‖ ≤ N := Prod.norm_snd_snd_le (σ, u, p)
  have hN : 0 ≤ N := norm_nonneg _
  have hKN := mul_nonneg hK hN
  rw [norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨by linarith, (norm_add_le _ _).trans ?_, (norm_sub_le _ _).trans ?_⟩
  · refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hK]
    linarith [mul_le_mul_of_nonneg_left hu hK]
  · rw [norm_smul, Real.norm_of_nonneg hK]
    linarith [mul_le_mul_of_nonneg_left hp hK]

variable [(LinearMap.ker d₁.toLinearMap ⊓ Y).HasOrthogonalProjection]
  [(X.map d₀.toLinearMap).HasOrthogonalProjection]

private theorem exists_mixedHodge_test
    (hd : X.map d₀.toLinearMap ≤ LinearMap.ker d₁.toLinearMap ⊓ Y)
    (hd₀ : ∀ τ ∈ X, ‖d₀ τ‖ ≤ ‖τ‖)
    (hlift : ∀ b ∈ X.map d₀.toLinearMap, ∃ w ∈ X, d₀ w = b ∧ ‖w‖ ≤ C * ‖b‖)
    (hP : ∀ v ∈ Y, v ∈ (LinearMap.ker d₁.toLinearMap ⊓ Y)ᗮ → ‖v‖ ≤ C * ‖d₁ v‖)
    {x : E × F × F} (hx : x ∈ d₀.mixedHodgeSpace d₁ X Y) :
    ∃ y ∈ d₀.mixedHodgeSpace d₁ X Y, ‖y‖ ≤ (3 * (1 + C ^ 2) + 1) * ‖x‖ ∧
      ‖x‖ ^ 2 ≤ d₀.mixedHodgeForm d₁ x y := by
  obtain ⟨σ, u, p⟩ := x
  obtain ⟨hσ, hu, ⟨hdp, hp⟩, hpB⟩ := mem_mixedHodgeSpace_iff.mp hx
  obtain ⟨b, hb, h, hh, hbu, hhu, henergy⟩ := exists_boundary_harmonic hd hP hu
  obtain ⟨w, hw, rfl, hwle⟩ := hlift b hb
  let K := 1 + C ^ 2
  have hK : 0 ≤ K := by positivity
  set τ := K • σ - (2 : ℝ) • w with hτdef
  have hτ : τ ∈ X := X.sub_mem (X.smul_mem _ hσ) (X.smul_mem _ hw)
  have hcycle := hd (Submodule.mem_map_of_mem hτ)
  have hdh : d₁ h = 0 := LinearMap.mem_ker.mp hh.1.1
  refine ⟨(τ, K • u + d₀ τ + p, K • p - h), mem_mixedHodgeSpace_iff.mpr
    ⟨hτ, Y.add_mem (Y.add_mem (Y.smul_mem _ hu) hcycle.2) hp,
      ⟨by simp [hdp, hdh], Y.sub_mem (Y.smul_mem _ hp) hh.1.2⟩,
      (X.map d₀.toLinearMap)ᗮ.sub_mem ((X.map d₀.toLinearMap)ᗮ.smul_mem _ hpB) hh.2⟩, ?_, ?_⟩
  · apply norm_mixedHodge_test_le hK _ (hd₀ τ hτ) hhu
    have hw' : 2 * ‖w‖ ≤ K * ‖u‖ := by
      have hC : 2 * C ≤ K := by
        unfold K
        linarith [sq_nonneg (C - 1)]
      linarith only [hwle, mul_le_mul_of_nonneg_right hC (norm_nonneg (d₀ w)),
        mul_le_mul_of_nonneg_left hbu hK]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hK,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hu' : ‖u‖ ≤ ‖(σ, u, p)‖ := (norm_fst_le (u, p)).trans (norm_snd_le (σ, u, p))
    linarith only [hw', mul_le_mul_of_nonneg_left hu' hK,
      mul_le_mul_of_nonneg_left (norm_fst_le (σ, u, p)) hK]
  · have htest (t : E) (ht : t ∈ X) : d₁ (d₀ t) = 0 ∧ ⟪p, d₀ t⟫_ℝ = 0 :=
      ⟨LinearMap.mem_ker.mp (hd (Submodule.mem_map_of_mem ht)).1,
        Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem ht) hpB⟩
    rw [mixedHodgeForm_test htest hσ hw hdp K hτdef]
    have hcross := (real_inner_le_norm σ w).trans
      (mul_le_mul_of_nonneg_left hwle (norm_nonneg σ))
    refine le_trans (b := ‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖p‖ ^ 2) ?_ ?_
    · have h₁ := Prod.min_mul_norm_pow_le_add (σ, u, p) 2 (a := 1) (b := 1) (by simp)
      have h₂ := Prod.min_mul_norm_pow_le_add (u, p) 2 (a := 1) (b := 1) (by simp)
      simp only [min_self, one_mul] at h₁ h₂
      linarith only [h₁, h₂]
    · unfold K
      linarith only [henergy, hcross, two_mul_le_add_sq (C * ‖σ‖) ‖d₀ w‖, sq_nonneg ‖d₁ u‖]

/-- **Discrete mixed Hodge inf-sup bound.** Suppose discrete boundaries have lifts bounded
by `C` and the discrete Poincaré inequality in the middle degree holds with the same bound.
If `d₀` is contractive on `X` (automatic for the graph norm in a complex), the inf-sup
constant for the product max norm is at least `1 / (3 (1 + C²) + 1)`. -/
theorem infSup_restrict_mixedHodgeForm
    (hd : X.map d₀.toLinearMap ≤ LinearMap.ker d₁.toLinearMap ⊓ Y)
    (hd₀ : ∀ τ ∈ X, ‖d₀ τ‖ ≤ ‖τ‖)
    (hlift : ∀ b ∈ X.map d₀.toLinearMap, ∃ w ∈ X, d₀ w = b ∧ ‖w‖ ≤ C * ‖b‖)
    (hP : ∀ v ∈ Y, v ∈ (LinearMap.ker d₁.toLinearMap ⊓ Y)ᗮ → ‖v‖ ≤ C * ‖d₁ v‖)
    (x : d₀.mixedHodgeSpace d₁ X Y) :
    (3 * (1 + C ^ 2) + 1)⁻¹ * ‖x‖ ≤
      ‖(d₀.mixedHodgeForm d₁ x).comp (d₀.mixedHodgeSpace d₁ X Y).subtypeL‖ := by
  obtain ⟨y, hy, hnorm, htest⟩ := exists_mixedHodge_test hd hd₀ hlift hP x.property
  rw [Submodule.norm_coe] at htest hnorm
  let L := (d₀.mixedHodgeForm d₁ x).comp (d₀.mixedHodgeSpace d₁ X Y).subtypeL
  let D := 3 * (1 + C ^ 2) + 1
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases (norm_nonneg x).eq_or_lt' with hx | hx
  · rw [hx]
    positivity
  refine le_of_mul_le_mul_right ?_ hx
  calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
    _ ≤ L ⟨y, hy⟩ := by
      simpa only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Subtype.coe_mk]
        using htest
    _ ≤ ‖L ⟨y, hy⟩‖ := Real.le_norm_self _
    _ ≤ ‖L‖ * ‖y‖ := by
      simpa only [← Submodule.norm_coe, Subtype.coe_mk] using L.le_opNorm ⟨y, hy⟩
    _ ≤ ‖L‖ * (D * ‖x‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)
    _ = D * ‖L‖ * ‖x‖ := by ring

/-- **Stability of the discrete mixed Hodge Laplacian from a bounded cochain projection**
(Arnold, Theorem 5.4). A common upper bound `C` on the two products of a continuous Poincaré
constant and the corresponding projection norm gives the same positive inf-sup constant
for every subcomplex `X → Y` with `d₀` contractive on `X` (automatic in graph norms).
The commuting maps need only fix discrete boundaries in their target degree. Orthogonal
projections onto discrete cycles and boundaries exist for finite-dimensional subcomplexes.
The kernels of `d₀` and `d₁` must also admit orthogonal projections, as they do when `E` and
`F` are complete. -/
theorem infSup_restrict_mixedHodgeForm_of_cochainProjection
    [(LinearMap.ker d₀.toLinearMap).HasOrthogonalProjection]
    [(LinearMap.ker d₁.toLinearMap).HasOrthogonalProjection]
    {π₀ : E →L[ℝ] E} {π₁ : F →L[ℝ] F} {π₂ : G → G} {c₀ c₁ : ℝ}
    (hd : X.map d₀.toLinearMap ≤ LinearMap.ker d₁.toLinearMap ⊓ Y)
    (hd₀ : ∀ τ ∈ X, ‖d₀ τ‖ ≤ ‖τ‖)
    (hP₀ : ∀ z ∈ (LinearMap.ker d₀.toLinearMap)ᗮ, ‖z‖ ≤ c₀ * ‖d₀ z‖)
    (hP₁ : ∀ z ∈ (LinearMap.ker d₁.toLinearMap)ᗮ, ‖z‖ ≤ c₁ * ‖d₁ z‖)
    (hπ₀ : ∀ v, π₀ v ∈ X) (hπ₁ : ∀ v, π₁ v ∈ Y)
    (hfix₁ : ∀ b ∈ X.map d₀.toLinearMap, π₁ b = b)
    (hfix₂ : ∀ b ∈ Y.map d₁.toLinearMap, π₂ b = b)
    (hcomm₀ : ∀ v, d₀ (π₀ v) = π₁ (d₀ v)) (hcomm₁ : ∀ v, d₁ (π₁ v) = π₂ (d₁ v))
    (hC₀ : c₀ * ‖π₀‖ ≤ C) (hC₁ : c₁ * ‖π₁‖ ≤ C) (x : d₀.mixedHodgeSpace d₁ X Y) :
    (3 * (1 + C ^ 2) + 1)⁻¹ * ‖x‖ ≤
      ‖(d₀.mixedHodgeForm d₁ x).comp (d₀.mixedHodgeSpace d₁ X Y).subtypeL‖ := by
  refine infSup_restrict_mixedHodgeForm hd hd₀ ?_ ?_ x
  · intro b hb
    obtain ⟨w, hw, hdw, hle⟩ := exists_mem_apply_eq_and_norm_le_of_cochainProjection
      hP₀ hπ₀ hfix₁ hcomm₀ hb (LinearMap.map_le_range hb)
    exact ⟨w, hw, hdw, hle.trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg _))⟩
  · intro v hv hvK
    exact (norm_le_of_cochainProjection hP₁ le_rfl hπ₁ hfix₂ hcomm₁ hv hvK).trans
      (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))

end TauCeti
