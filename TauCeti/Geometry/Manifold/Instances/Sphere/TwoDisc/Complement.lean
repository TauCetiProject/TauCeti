/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.Stereographic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.DiscComplement
public import TauCeti.Topology.Sets.Opens.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.Diffeomorph.Germ
import TauCeti.Geometry.Manifold.Diffeomorph.Interval
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.Order.IntermediateValue

/-!
# Disc complements in spheres and standard cylinder coordinates

Two smooth embeddings of the open unit ball specify two actual closed discs, by restricting each
embedding to the closed ball of radius `1/2`. Their complement is an open submanifold of the native
unit `n`-sphere. The radial collar keeps the supplied coordinate `((1 + s) / 2) • z`.

For the two small complementary stereographic discs, polar coordinates identify the complement
with a unit sphere of dimension one less, times `(0,1)`. A smooth increasing change of time makes
both original
radial collars linear near the removed discs, for collar times below some `η ≤ 1/8`, with one
common positive speed. This supplies the standard coordinates
used by `exists_diffeomorph_twoDiscComplementOpens_prodIooOpens` for arbitrary supplied
embeddings.

The standard two-disc complement, stereographic cylinder coordinates and radial collar
comparison are adapted from
[frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture), with
[frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) as a
supporting formalization reference.
-/

public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace EuclideanGeometry
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section StandardDiscs

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private theorem sphereStandardDisc_isLocalDiffeomorph
    (v : sphere (0 : E) 1) (i : Fin 2) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (if i = 0 then TauCeti.sphereBall (n := n) v else
        fun w ↦ -TauCeti.sphereBall (n := n) v (-w)) := by
  split_ifs
  · exact TauCeti.isLocalDiffeomorph_sphereBall v ∞
  · exact TauCeti.isLocalDiffeomorph_neg_sphereBall_neg v ∞

private theorem sphereStandardDisc_isEmbedding
    (v : sphere (0 : E) 1) (i : Fin 2) :
    IsEmbedding (if i = 0 then TauCeti.sphereBall (n := n) v else
      fun w ↦ -TauCeti.sphereBall (n := n) v (-w)) := by
  split_ifs
  · exact (TauCeti.isOpenEmbedding_sphereBall v).isEmbedding
  · exact (TauCeti.isOpenEmbedding_neg_sphereBall_neg v).isEmbedding

/-- Two antipodal stereographic embeddings of the open unit ball, scaled by `1/2`. -/
def sphereStandardDisc (v : (sphere (0 : E) 1)) (i : Fin 2) :
  (TauCeti.SmoothEmbedding (𝓡 n) (𝓡 n) ∞ (TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n)))
  (sphere (0 : E) 1)) :=
  let δ := Diffeomorph.smulAdd ∞ (1 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)
  let a := (TauCeti.SmoothEmbedding.ofOpens (I := 𝓡 n) (n := ∞)
    (TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n)))).transDiffeomorph δ
  let g : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1 :=
    if i = 0 then TauCeti.sphereBall (n := n) v else
      fun w ↦ -TauCeti.sphereBall (n := n) v (-w)
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (g ∘ a)
    ⟨TauCeti.isImmersion_isLocalDiffeomorphAt_comp
    (fun p ↦ sphereStandardDisc_isLocalDiffeomorph v i (a p)) a.isImmersion,
      (sphereStandardDisc_isEmbedding v i).comp a.isEmbedding⟩

/-- The first standard disc is the scaled stereographic chart. -/
@[simp]
theorem sphereStandardDisc_zero (v : (sphere (0 : E) 1)) (p :
  TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n))) :
    sphereStandardDisc (n := n) v 0 p =
      TauCeti.sphereBall (n := n) v ((1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin n))) := by
  simp only [sphereStandardDisc, ↓reduceIte, SmoothEmbedding.ofIsSmoothEmbedding_apply,
    Function.comp_apply, SmoothEmbedding.transDiffeomorph_apply,
    SmoothEmbedding.ofOpens_apply, Diffeomorph.smulAdd_apply, add_zero]

/-- The second standard disc uses the antipodal complementary chart. -/
@[simp]
theorem sphereStandardDisc_one (v : (sphere (0 : E) 1)) (p :
  TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n))) :
    sphereStandardDisc (n := n) v 1 p = -TauCeti.sphereBall (n := n) v (-((1 / 2 : ℝ) • (p :
      (EuclideanSpace ℝ (Fin n))))) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [sphereStandardDisc, ite_eq_right h, SmoothEmbedding.ofIsSmoothEmbedding_apply,
    Function.comp_apply, SmoothEmbedding.transDiffeomorph_apply,
    SmoothEmbedding.ofOpens_apply, Diffeomorph.smulAdd_apply, add_zero]

private theorem norm_half_smul_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : unitBallOpens E) : ‖(1 / 2 : ℝ) • (p : E)‖ < 1 := by
  have hp := mem_unitBallOpens.1 p.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private theorem sphereBall_ne_complementary_center
    (v : sphere (0 : E) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    sphereBall v w ≠ -sphereBall (n := n) v (-0) := by
  have hmem := mem_range_self (f := sphereBall (n := n) v) w
  simpa only [range_sphereBall, mem_compl_singleton_iff, neg_zero, sphereBall_zero, neg_neg]
    using hmem

private theorem inv_radius_le_norm_of_complementary_eq
    (v : sphere (0 : E) 1)
    {w z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hz : ‖z‖ ≤ r)
    (he : -sphereBall v (-z) = sphereBall v w) : r⁻¹ ≤ ‖w‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    exact sphereBall_ne_complementary_center v w (by simpa only [h] using he.symm)
  rw [← sphereBall_inversion v hz0] at he
  have hzw := (isOpenEmbedding_sphereBall (n := n) v).injective he
  rw [← hzw, EuclideanGeometry.norm_inversion_zero_one]
  exact (inv_le_inv₀ ((norm_pos_iff.2 hz0).trans_le hz) (norm_pos_iff.2 hz0)).2 hz

/-- The two standard open disc images are disjoint. -/
theorem pairwise_disjoint_range_sphereStandardDisc
    (v : sphere (0 : E) 1) :
    Pairwise (Disjoint on fun i ↦ range (sphereStandardDisc (n := n) v i)) := by
  have hd : Disjoint (range (sphereStandardDisc (n := n) v 0))
      (range (sphereStandardDisc (n := n) v 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    rw [sphereStandardDisc_zero, sphereStandardDisc_one] at hq
    have hpn := norm_half_smul_lt_one p
    have hlarge := inv_radius_le_norm_of_complementary_eq v
      (norm_half_smul_lt_one q).le hq
    exact (not_le_of_gt hpn) (by simpa only [inv_one] using hlarge)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hij rfl).elim

private def smallCollarToUnit (s : Ioo (0 : ℝ) (1 / 8)) : Ioo (0 : ℝ) 1 :=
  ⟨s, s.property.1, s.property.2.trans (by norm_num)⟩

private theorem coe_smallCollarToUnit (s : Ioo (0 : ℝ) (1 / 8)) :
    (smallCollarToUnit s : ℝ) = (s : ℝ) := rfl

private theorem range_half_smul_closedBall {X : Type*}
    (F : EuclideanSpace ℝ (Fin n) → X) :
    range (fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ↦
      F ((1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin n)))) = F '' closedBall 0 (1 / 4) := by
  calc
    _ = F '' range (fun p : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ↦
        (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin n))) := range_comp F _
    _ = F '' (((1 / 2 : ℝ) • ·) '' closedBall 0 (1 / 2)) := by
      apply congrArg (F '' ·)
      exact (range_comp ((1 / 2 : ℝ) • ·)
        (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) →
          EuclideanSpace ℝ (Fin n))).trans
        (congrArg (((1 / 2 : ℝ) • ·) '' ·) Subtype.range_coe)
    _ = _ := by
      rw [Metric.smul_image_closedBall (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num

/-- The standard supplied discs remove the two stereographic closed radius-`1/4` balls. -/
theorem coe_twoDiscComplementOpens_sphereStandardDisc
    (v : sphere (0 : E) 1) :
    (twoDiscComplementOpens (sphereStandardDisc (n := n) v) :
      Set (sphere (0 : E) 1)) =
      (TauCeti.sphereBall (n := n) v '' closedBall 0 (1 / 4) ∪
        (fun w : EuclideanSpace ℝ (Fin n) ↦ -TauCeti.sphereBall (n := n) v (-w)) ''
          closedBall 0 (1 / 4))ᶜ := by
  simp only [coe_twoDiscComplementOpens, Function.comp_def,
    sphereStandardDisc_zero, sphereStandardDisc_one, coe_halfDiscInclusion]
  rw [range_half_smul_closedBall (sphereBall (n := n) v),
    range_half_smul_closedBall (fun w : EuclideanSpace ℝ (Fin n) ↦ -sphereBall v (-w))]

end StandardDiscs

variable {m : ℕ} [Fact (Module.finrank ℝ E = m + 2)]

private abbrev timeStrip (m : ℕ) : Opens ((sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) :=
  prodIooOpens _ (-Real.log 4) (Real.log 4)

private theorem mem_timeStrip (p : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) :
    p ∈ (timeStrip m) ↔ -Real.log 4 < p.2 ∧ p.2 < Real.log 4 := by
  simp [timeStrip]

private def cylinderMap (v : (sphere (0 : E) 1)) (p : (sphere (0 :
  EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) : (sphere (0 : E) 1) :=
  TauCeti.sphereBall (n := m + 1) v (Real.exp p.2 • (p.1 : (EuclideanSpace ℝ (Fin (m + 1)))))

private theorem cylinderMap_apply (v : sphere (0 : E) 1)
    (p : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) :
    cylinderMap (m := m) v p =
      sphereBall (n := m + 1) v (Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin (m + 1)))) := rfl

private theorem cylinderMap_injective
    (v : sphere (0 : E) 1) :
    Injective (cylinderMap (m := m) v) := by
  intro p q h
  apply (sphereProdRealDiffeomorph (V := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).injective
  apply Subtype.ext
  simp only [Diffeomorph.coe_toEquiv]
  rw [coe_sphereProdRealDiffeomorph_apply, coe_sphereProdRealDiffeomorph_apply]
  exact (TauCeti.isOpenEmbedding_sphereBall (n := m + 1) v).injective h

private theorem cylinderMap_local
    (v : (sphere (0 : E) 1)) :
  IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ (cylinderMap (m := m) v) := by
  have he : cylinderMap (m := m) v = sphereBall (n := m + 1) v ∘ Subtype.val ∘
      sphereProdRealDiffeomorph (V := EuclideanSpace ℝ (Fin (m + 1))) (n := m) := by
    funext p
    simp [cylinderMap, Function.comp_def]
  rw [he]
  intro p
  exact (((TauCeti.sphereProdRealDiffeomorph (V := EuclideanSpace ℝ (Fin (m + 1)))
    (n := m)).isLocalDiffeomorph p).comp
    (hg := TauCeti.isLocalDiffeomorph_subtype_val
      (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin (m + 1))))) (n := ∞) _)).comp
    (hg := TauCeti.isLocalDiffeomorph_sphereBall (n := m + 1) v ∞ _)

private theorem mem_complement_sphereBall (v : (sphere (0 : E) 1)) (w :
  (EuclideanSpace ℝ (Fin (m + 1)))) :
    TauCeti.sphereBall (n := m + 1) v w ∈
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) ↔
      (1 / 4 : ℝ) < ‖w‖ ∧ ‖w‖ < 4 := by
  rw [← SetLike.mem_coe, coe_twoDiscComplementOpens_sphereStandardDisc]
  have hi := (TauCeti.isOpenEmbedding_sphereBall (n := m + 1) v).injective
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have hinv_quarter : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  constructor
  · intro h
    have h₀ : w ∉ closedBall 0 (1 / 4) := by
      intro hw
      exact h (Or.inl (mem_image_of_mem _ hw))
    have hw : w ≠ 0 := by
      intro hw
      exact h₀ (by simp [hw])
    have h₁ : inversion 0 1 w ∉ closedBall 0 (1 / 4) := by
      intro hw'
      apply h
      right
      refine ⟨inversion 0 1 w, hw', ?_⟩
      exact (sphereBall_inversion v ((inversion_eq_center one_ne_zero).not.2 hw)).symm.trans
        (congrArg (TauCeti.sphereBall (n := m + 1) v) (inversion_inversion _ one_ne_zero w))
    have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    simp only [mem_closedBall_zero_iff, not_le] at h₀ h₁
    rw [EuclideanGeometry.norm_inversion_zero_one] at h₁
    refine ⟨h₀, ?_⟩
    simpa only [hinv_quarter] using (lt_inv_comm₀ hquarter hnorm).1 h₁
  · rintro ⟨hl, hu⟩ (h₀ | h₁)
    · obtain ⟨z, hz, he⟩ := h₀
      have hzw := hi he
      exact (not_le_of_gt hl) (hzw ▸ mem_closedBall_zero_iff.1 hz)
    · obtain ⟨z, hz, he⟩ := h₁
      have hlarge := inv_radius_le_norm_of_complementary_eq v
        (mem_closedBall_zero_iff.1 hz) he
      exact (not_le_of_gt hu) (by simpa only [hinv_quarter] using hlarge)

private theorem cylinderMap_mem_complement
    (v : sphere (0 : E) 1) (p :
  (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) :
    cylinderMap (m := m) v p ∈ twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) ↔
      p ∈ timeStrip m := by
  rw [cylinderMap, mem_complement_sphereBall]
  have hn : ‖Real.exp p.2 • (p.1 : (EuclideanSpace ℝ (Fin (m + 1))))‖ = Real.exp p.2 := by
    simp [norm_smul, norm_eq_of_mem_sphere p.1]
  rw [hn]
  rw [mem_timeStrip]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), Real.exp_lt_exp,
    ← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
  simp [one_div, Real.log_inv]

private theorem image_cylinderMap_strip
    (v : (sphere (0 : E) 1)) :
  cylinderMap (m := m) v '' (timeStrip m) =
    twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact (cylinderMap_mem_complement v p).2 hp
  · intro x hx
    have hxv : x ≠ v := by
      intro h
      rw [coe_twoDiscComplementOpens_sphereStandardDisc] at hx
      apply hx
      right
      refine ⟨0, by simp, ?_⟩
      simp [h]
    obtain ⟨w, rfl⟩ : x ∈ range (TauCeti.sphereBall (n := m + 1) v) := by
      rw [TauCeti.range_sphereBall]
      exact mem_compl_singleton_iff.2 hxv
    have hw : w ≠ 0 := by
      have hnorm := (mem_complement_sphereBall v w).1 hx
      exact norm_ne_zero_iff.1 (ne_of_gt (lt_trans (by norm_num) hnorm.1))
    let p := (sphereProdRealDiffeomorph (V := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).symm
      ⟨w, mem_puncturedSpace.2 hw⟩
    have hp : cylinderMap (m := m) v p = TauCeti.sphereBall (n := m + 1) v w := by
      have h := congrArg Subtype.val
        ((TauCeti.sphereProdRealDiffeomorph (V := EuclideanSpace ℝ (Fin (m + 1)))
          (n := m)).apply_symm_apply
          ⟨w, mem_puncturedSpace.2 hw⟩)
      simpa only [cylinderMap, coe_sphereProdRealDiffeomorph_apply] using
        congrArg (TauCeti.sphereBall (n := m + 1) v) h
    exact ⟨p, (cylinderMap_mem_complement v p).1 (hp ▸ hx), hp⟩

private theorem cylinderMap_subtype_local
    (v : sphere (0 : E) 1) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞
      (cylinderMap (m := m) v ∘ (Subtype.val : timeStrip m → _)) := fun p ↦
  (TauCeti.isLocalDiffeomorph_subtype_val (I := ((𝓡 m).prod 𝓘(ℝ))) (n := ∞) p).comp
    (hg := cylinderMap_local (m := m) v p)

private theorem range_cylinderMap_subtype
    (v : sphere (0 : E) 1) :
    range (cylinderMap (m := m) v ∘ (Subtype.val : timeStrip m → _)) =
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) := by
  rw [range_comp, Subtype.range_coe, image_cylinderMap_strip]

private def canonicalCylinder
    (v : sphere (0 : E) 1) :
    (timeStrip m) ≃ₘ^∞⟮((𝓡 m).prod 𝓘(ℝ)), 𝓡 (m + 1)⟯
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) :=
  (cylinderMap_subtype_local (m := m) v).diffeomorphOfInjectiveOfRangeEq
    ((cylinderMap_injective (m := m) v).comp Subtype.val_injective)
    (range_cylinderMap_subtype (m := m) v)

/-- The radial collar point in either standard stereographic disc chart. -/
def sphereStandardDiscCollar (v : sphere (0 : E) 1) (i : Fin 2)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : ℝ) :
    sphere (0 : E) 1 :=
  if i = 0 then sphereBall (n := m + 1) v (((1 + s) / 4) • (z : EuclideanSpace ℝ (Fin (m + 1))))
  else -sphereBall (n := m + 1) v (-(((1 + s) / 4) • (z : EuclideanSpace ℝ (Fin (m + 1)))))

/-- The first standard collar is expressed in the original stereographic chart. -/
@[simp]
theorem sphereStandardDiscCollar_zero (v : sphere (0 : E) 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : ℝ) :
    sphereStandardDiscCollar v 0 z s =
      sphereBall (n := m + 1) v (((1 + s) / 4) • (z : EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [sphereStandardDiscCollar, ite_eq_left rfl]

/-- The second standard collar is expressed in the antipodal stereographic chart. -/
@[simp]
theorem sphereStandardDiscCollar_one (v : sphere (0 : E) 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : ℝ) :
    sphereStandardDiscCollar v 1 z s =
      -sphereBall (n := m + 1) v (-(((1 + s) / 4) • (z : EuclideanSpace ℝ (Fin (m + 1))))) := by
  rw [sphereStandardDiscCollar, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- The explicit standard collar equals the original supplied-disc collar. -/
theorem sphereStandardDisc_discCollarPoint
    (v : sphere (0 : E) 1) (i : Fin 2)
  (z : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (s : Ioo (0 : ℝ) 1) :
    sphereStandardDisc (n := m + 1) v i (discCollarPoint z s) =
      sphereStandardDiscCollar v i z s := by
  have he : (1 / 2 : ℝ) • (discCollarPoint z s : (EuclideanSpace ℝ (Fin (m + 1)))) = ((1 + (s :
    ℝ)) / 4) • (z : (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [coe_discCollarPoint, smul_smul]
    congr 1
    ring
  fin_cases i
  · simp only [Fin.mk_zero, sphereStandardDisc_zero, he, sphereStandardDiscCollar_zero]
  · simp only [Fin.mk_one, sphereStandardDisc_one, he, sphereStandardDiscCollar_one]


/-- The logarithmic half-width of the standard cylinder strip is positive. -/
private theorem log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

private def rescaleTime : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Diffeomorph.smulAdd ∞ (2 * Real.log 4)⁻¹ (1 / 2 : ℝ)
    (inv_ne_zero (mul_pos (by norm_num) log_four_pos).ne')

private theorem rescaleTime_strictMono : StrictMono rescaleTime := by
  intro x y hxy
  simp only [rescaleTime, Diffeomorph.smulAdd_apply, smul_eq_mul]
  have ha : 0 < (2 * Real.log 4)⁻¹ :=
    inv_pos.2 (mul_pos (by norm_num) log_four_pos)
  linarith [mul_lt_mul_of_pos_left hxy ha]

private theorem rescaleTime_lower : rescaleTime (-Real.log 4) = 0 := by
  simp only [rescaleTime, Diffeomorph.smulAdd_apply, smul_eq_mul]
  field_simp [log_four_pos.ne']
  ring

private theorem rescaleTime_upper : rescaleTime (Real.log 4) = 1 := by
  simp only [rescaleTime, Diffeomorph.smulAdd_apply, smul_eq_mul]
  field_simp [log_four_pos.ne']
  ring

private def rescaleStrip :
    (timeStrip m) ≃ₘ^∞⟮((𝓡 m).prod 𝓘(ℝ)), ((𝓡 m).prod 𝓘(ℝ))⟯
      prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1 :=
  rescaleTime.prodIoo rescaleTime_strictMono rescaleTime_lower rescaleTime_upper

private theorem rescaleStrip_apply
    (p : (timeStrip m)) :
    (rescaleStrip p : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (p.val.1, (2 * Real.log 4)⁻¹ * p.val.2 + 1 / 2) := by
  simp only [rescaleStrip, Diffeomorph.prodIoo_apply_coe, rescaleTime,
    Diffeomorph.smulAdd_apply, smul_eq_mul]

private def straightenStrip
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1) :
    prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1
      ≃ₘ^∞⟮((𝓡 m).prod 𝓘(ℝ)), ((𝓡 m).prod 𝓘(ℝ))⟯
        prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1 :=
  Ψ.prodIoo (Ψ.continuous.strictMono_of_inj_of_lt Ψ.injective zero_lt_one
    (by simpa only [h0, h1] using (zero_lt_one : (0 : ℝ) < 1))) h0 h1

private theorem straightenStrip_apply
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1)
    (p : prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1) :
    (straightenStrip Ψ h0 h1 p : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (p.val.1, Ψ p.val.2) := by
  simp only [straightenStrip, Diffeomorph.prodIoo_apply_coe]

private theorem canonicalCylinder_apply
    (v : (sphere (0 : E) 1)) (p :
  (timeStrip m)) :
    (canonicalCylinder (m := m) v p : sphere (0 : E) 1) =
      cylinderMap (m := m) v p := by
  simp only [canonicalCylinder,
    IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq_apply_coe, Function.comp_apply]

private def alignedCanonical
    (v : (sphere (0 : E) 1)) (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ),
  𝓘(ℝ)⟯ ℝ)
    (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1) :
    twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) ≃ₘ^∞⟮𝓡 (m + 1), ((𝓡 m).prod 𝓘(ℝ))⟯
      prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1 :=
  (canonicalCylinder (m := m) v).symm.trans (rescaleStrip.trans (straightenStrip Ψ h0 h1))

private theorem alignedCanonical_cylinderMap
    (v : (sphere (0 : E) 1))
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1)
    (p : (timeStrip m)) :
    (alignedCanonical (m := m) v Ψ h0 h1 (canonicalCylinder (m := m) v p) :
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (p.val.1, Ψ ((2 * Real.log 4)⁻¹ * p.val.2 + 1 / 2)) := by
  simp only [alignedCanonical, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply, straightenStrip_apply, rescaleStrip_apply]

private theorem log_collar_bounds (s : Ioo (0 : ℝ) (1 / 8)) :
    0 < Real.log (1 + (s : ℝ)) ∧ Real.log (1 + (s : ℝ)) < Real.log 4 := by
  constructor
  · exact Real.log_pos (by linarith [s.property.1])
  · exact Real.log_lt_log (by linarith [s.property.1]) (by linarith [s.property.2])

private def lowerStripPoint (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (s : Ioo (0 : ℝ) (1 / 8)) : timeStrip m :=
  ⟨(z, Real.log (1 + (s : ℝ)) - Real.log 4), by
    have hlog := log_collar_bounds s
    exact (mem_timeStrip _).2 ⟨by linarith, by linarith⟩⟩

private def upperStripPoint (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (s : Ioo (0 : ℝ) (1 / 8)) : timeStrip m :=
  ⟨(z, Real.log 4 - Real.log (1 + (s : ℝ))), by
    have hlog := log_collar_bounds s
    exact (mem_timeStrip _).2 ⟨by linarith, by linarith⟩⟩

private theorem canonicalCylinder_lower
    (v : (sphere (0 : E) 1)) (z :
  (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (s : Ioo (0 : ℝ) (1 / 8)) :
    (canonicalCylinder (m := m) v (lowerStripPoint z s) : (sphere (0 : E) 1)) =
      sphereStandardDisc (n := m + 1) v 0 (discCollarPoint z (smallCollarToUnit s)) := by
  rw [canonicalCylinder_apply, sphereStandardDisc_discCollarPoint,
    sphereStandardDiscCollar_zero, coe_smallCollarToUnit, cylinderMap_apply]
  simp only [lowerStripPoint]
  rw [Real.exp_sub, Real.exp_log (by linarith [s.property.1]),
    Real.exp_log (by norm_num : (0 : ℝ) < 4)]

private theorem canonicalCylinder_upper
    (v : (sphere (0 : E) 1)) (z :
  (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (s : Ioo (0 : ℝ) (1 / 8)) :
    (canonicalCylinder (m := m) v (upperStripPoint z s) : (sphere (0 : E) 1)) =
      sphereStandardDisc (n := m + 1) v 1 (discCollarPoint z (smallCollarToUnit s)) := by
  rw [canonicalCylinder_apply, sphereStandardDisc_discCollarPoint,
    sphereStandardDiscCollar_one, coe_smallCollarToUnit, cylinderMap_apply]
  let a : ℝ := (1 + (s : ℝ)) / 4
  have ha : 0 < a := by dsimp [a]; linarith [s.property.1]
  have hne : a • (z : (EuclideanSpace ℝ (Fin (m + 1)))) ≠ 0 := smul_ne_zero ha.ne'
    (ne_zero_of_mem_unit_sphere z)
  rw [← sphereBall_inversion v hne]
  simp only [upperStripPoint]
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4),
    Real.exp_log (by linarith [s.property.1])]
  have hinv : inversion 0 1 (a • (z : EuclideanSpace ℝ (Fin (m + 1)))) =
      a⁻¹ • (z : EuclideanSpace ℝ (Fin (m + 1))) := by
    simp only [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, norm_eq_of_mem_sphere z, mul_one, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, smul_smul]
    congr 1
    field_simp
  rw [hinv]
  congr 2
  dsimp [a]
  field_simp

private theorem alignedCanonical_time
    (v : sphere (0 : E) 1)
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1)
    (p : timeStrip m) :
    (alignedCanonical (m := m) v Ψ h0 h1 (canonicalCylinder (m := m) v p) :
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (p.val.1, Ψ ((p.val.2 + Real.log 4) / (2 * Real.log 4))) := by
  rw [alignedCanonical_cylinderMap]
  congr 2
  field_simp [log_four_pos.ne']

private theorem alignedCanonical_lower
    (v : (sphere (0 : E) 1))
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1)
    (z : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (s : Ioo (0 : ℝ) (1 /
      8)) :
    (alignedCanonical (m := m) v Ψ h0 h1 (canonicalCylinder (m := m) v (lowerStripPoint z s)) :
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (z, Ψ (Real.log (1 + (s : ℝ)) / (2 * Real.log 4))) := by
  simpa only [lowerStripPoint, sub_add_cancel] using
    alignedCanonical_time v Ψ h0 h1 (lowerStripPoint z s)

private theorem alignedCanonical_upper
    (v : (sphere (0 : E) 1))
    (Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1)
    (z : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (s : Ioo (0 : ℝ) (1 /
      8)) :
    (alignedCanonical (m := m) v Ψ h0 h1 (canonicalCylinder (m := m) v (upperStripPoint z s)) :
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) =
      (z, Ψ (1 - Real.log (1 + (s : ℝ)) / (2 * Real.log 4))) := by
  rw [alignedCanonical_time]
  congr 2
  simp only [upperStripPoint]
  field_simp [log_four_pos.ne']
  ring

private theorem collarSpeed_le_half : (2 * Real.log 4)⁻¹ ≤ (1 / 2 : ℝ) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1
    norm_num
  have hl : 1 ≤ Real.log 4 := by
    rw [h4]
    linarith only [h2, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  rw [one_div, inv_le_inv₀ (mul_pos (by norm_num) log_four_pos) (by norm_num)]
  linarith [hl]


/-- Both original standard radial collars lie outside the two removed closed discs. -/
theorem sphereStandardDiscCollar_mem_twoDiscComplementOpens
    (v : sphere (0 : E) 1) (i : Fin 2)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    sphereStandardDiscCollar v i z s ∈
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v) := by
  let t : Ioo (0 : ℝ) 1 := ⟨s, hs, hs1⟩
  rw [← sphereStandardDisc_discCollarPoint v i z t]
  exact discCollarPoint_mem_twoDiscComplementOpens
    (sphereStandardDisc (n := m + 1) v)
    (pairwise_disjoint_range_sphereStandardDisc (n := m + 1) v) i z t

private theorem standardCollar_zero_eq_canonicalCylinder
    (v : sphere (0 : E) 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : Ioo (0 : ℝ) (1 / 8))
    (hx : sphereStandardDiscCollar v 0 z s ∈
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v)) :
    (⟨sphereStandardDiscCollar v 0 z s, hx⟩ :
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v)) =
      canonicalCylinder (m := m) v (lowerStripPoint z s) := by
  apply Subtype.ext
  rw [canonicalCylinder_lower, sphereStandardDisc_discCollarPoint, coe_smallCollarToUnit]

private theorem standardCollar_one_eq_canonicalCylinder
    (v : sphere (0 : E) 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : Ioo (0 : ℝ) (1 / 8))
    (hx : sphereStandardDiscCollar v 1 z s ∈
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v)) :
    (⟨sphereStandardDiscCollar v 1 z s, hx⟩ :
      twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v)) =
      canonicalCylinder (m := m) v (upperStripPoint z s) := by
  apply Subtype.ext
  rw [canonicalCylinder_upper, sphereStandardDisc_discCollarPoint, coe_smallCollarToUnit]

/-- Separate compactly supported corrections realize the exponential germs at `0` and `1`. -/
private theorem exists_diffeomorphs_eventuallyEq_exp_at_zero_one {c : ℝ} (hc : c ≠ 0) :
    ∃ Ψ₀ Ψ₁ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
      (Ψ₀ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (Real.exp (c * t) - 1) / c) ∧
      EqOn Ψ₀ id (Ioo (-1 / 4 : ℝ) (1 / 4))ᶜ ∧
      (Ψ₁ =ᶠ[𝓝 (1 : ℝ)] fun t ↦ 1 - (Real.exp (c * (1 - t)) - 1) / c) ∧
      EqOn Ψ₁ id (Ioo (3 / 4 : ℝ) (5 / 4))ᶜ := by
  let f₀ : ℝ → ℝ := fun t ↦ (Real.exp (c * t) - 1) / c
  let f₁ : ℝ → ℝ := fun t ↦ 1 - f₀ (1 - t)
  have hd₀ : HasDerivAt f₀ 1 0 := by
    convert (((Real.hasDerivAt_exp (c * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul c)).sub_const 1).div_const c using 1 <;>
      simp [f₀, hc]
  have hd₁ : HasDerivAt f₁ 1 1 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 1 :=
      (hasDerivAt_id 1).const_sub 1
    have hd₀' : HasDerivAt f₀ 1 ((fun t : ℝ ↦ 1 - t) 1) := by
      simpa only [sub_self] using hd₀
    have h := (hd₀'.comp 1 hsub).const_sub 1
    simpa only [f₁, Function.comp_def, one_mul, neg_neg] using h
  have hspan : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by ext; simp
  have hdet {f : ℝ → ℝ} {x : ℝ} (hd : HasDerivAt f 1 x) :
      0 < (fderiv ℝ f x).det := by
    rw [hd.hasFDerivAt.fderiv, hspan]
    simp
  obtain ⟨Ψ₀, K₀, -, hK₀, hfix₀, hΨ₀⟩ :=
    TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos (n := ⊤) (by simp)
      (g := f₀) (by filter_upwards with x; fun_prop) (by norm_num [f₀]) (hdet hd₀)
      (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 4) (1 / 4)))
  obtain ⟨Ψ₁, K₁, -, hK₁, hfix₁, hΨ₁⟩ :=
    TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos (n := ⊤) (by simp)
      (g := f₁) (by filter_upwards with x; fun_prop) (by norm_num [f₁, f₀]) (hdet hd₁)
      (isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioo (3 / 4) (5 / 4)))
  exact ⟨Ψ₀, Ψ₁, hΨ₀, fun x hx ↦ hfix₀ (fun hxK ↦ hx (hK₀ hxK)),
    hΨ₁, fun x hx ↦ hfix₁ (fun hxK ↦ hx (hK₁ hxK))⟩

/-- A real diffeomorphism fixing `0` and `1` realizes both endpoint exponential germs. -/
private theorem exists_diffeomorph_eventuallyEq_exp_at_zero_one {c : ℝ} (hc : c ≠ 0) :
    ∃ Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
      Ψ 0 = 0 ∧ Ψ 1 = 1 ∧
      (Ψ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (Real.exp (c * t) - 1) / c) ∧
      (Ψ =ᶠ[𝓝 (1 : ℝ)] fun t ↦ 1 - (Real.exp (c * (1 - t)) - 1) / c) := by
  obtain ⟨Ψ₀, Ψ₁, hΨ₀, hfix₀, hΨ₁, hfix₁⟩ := exists_diffeomorphs_eventuallyEq_exp_at_zero_one hc
  have h₀ : Ψ₀ 0 = 0 := by simpa using hΨ₀.self_of_nhds
  have h₁ : Ψ₁ 1 = 1 := by simpa using hΨ₁.self_of_nhds
  have hfix₀' : Ψ₀ =ᶠ[𝓝 (1 : ℝ)] id := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)] with x hx
    exact hfix₀ (by rintro ⟨_, hx'⟩; exact lt_asymm hx hx')
  have hfix₁' : Ψ₁ =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)] with x hx
    exact hfix₁ (by rintro ⟨hx', _⟩; exact lt_asymm hx hx')
  let Ψ := Ψ₀.trans Ψ₁
  have hΨ0 : Ψ 0 = 0 := by
    simp only [Ψ, Diffeomorph.coe_trans, Function.comp_apply]
    rw [h₀, hfix₁'.self_of_nhds]
    rfl
  have hΨ1 : Ψ 1 = 1 := by
    simp only [Ψ, Diffeomorph.coe_trans, Function.comp_apply]
    rw [hfix₀'.self_of_nhds]
    exact h₁
  have ht : Tendsto Ψ₀ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [h₀] using Ψ₀.continuous.tendsto (0 : ℝ)
  refine ⟨Ψ, hΨ0, hΨ1, ?_, ?_⟩
  · filter_upwards [hΨ₀, hfix₁'.comp_tendsto ht] with t ht ht'
    simp only [Ψ, Diffeomorph.coe_trans, Function.comp_apply]
    exact ht'.trans ht
  · filter_upwards [hΨ₁, hfix₀'] with t ht ht'
    simp only [Ψ, Diffeomorph.coe_trans, Function.comp_apply]
    rw [ht']
    exact ht

/-- One real diffeomorphism simultaneously linearizes both logarithmic endpoint coordinates. -/
private theorem exists_diffeomorph_log_collars (c : ℝ) (hc : c ≠ 0) :
    ∃ Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ∃ η : ℝ,
      Ψ 0 = 0 ∧ Ψ 1 = 1 ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      ∀ s : ℝ, 0 < s → s < η →
        Ψ (Real.log (1 + s) / c) = s / c ∧
        Ψ (1 - Real.log (1 + s) / c) = 1 - s / c := by
  obtain ⟨Ψ, h0, h1, hlo, hup⟩ := exists_diffeomorph_eventuallyEq_exp_at_zero_one hc
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + s) / c) (𝓝 0) (𝓝 0) := by
    have hlin : ContinuousAt (fun s : ℝ ↦ 1 + s) 0 := continuousAt_const.add continuousAt_id
    have h : ContinuousAt (fun s : ℝ ↦ Real.log (1 + s) / c) 0 :=
      hlin.log (by norm_num) |>.div_const c
    simpa using h.tendsto
  have hlog' : Tendsto (fun s : ℝ ↦ 1 - Real.log (1 + s) / c) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlog
  have hboth := (hlo.comp_tendsto hlog).and (hup.comp_tendsto hlog')
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.1 hboth
  refine ⟨Ψ, min ε (1 / 8), h0, h1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro s hs hsη
  have hsε : dist s 0 < ε := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs]
    exact hsη.trans_le (min_le_left _ _)
  obtain ⟨hlo', hup'⟩ := heq hsε
  simp only [Function.comp_apply] at hlo' hup'
  have hexp : Real.exp (c * (Real.log (1 + s) / c)) = 1 + s := by
    rw [mul_div_cancel₀ _ hc, Real.exp_log (by linarith)]
  constructor
  · rw [hlo', hexp]
    ring
  · rw [hup']
    have harg : c * (1 - (1 - Real.log (1 + s) / c)) =
        c * (Real.log (1 + s) / c) := by ring
    rw [harg, hexp]
    ring

/-- The standard two-disc complement is a cylinder with linear coordinates on both collars near
the removed discs, for collar times below some `η ≤ 1/8`. -/
theorem exists_diffeomorph_twoDiscComplementOpens_sphereStandardDisc_prodIooOpens
    (v : (sphere (0 : E) 1)) :
    ∃ k η : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      ∃ C : twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v)
          ≃ₘ^∞⟮𝓡 (m + 1), ((𝓡 m).prod 𝓘(ℝ))⟯
        prodIooOpens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) 0 1,
        (∀ z s, 0 < s → s < η → ∀ hx : sphereStandardDiscCollar v 0 z s ∈
          twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v),
          (C ⟨sphereStandardDiscCollar v 0 z s, hx⟩ :
            (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) = (z, k * s)) ∧
        (∀ z s, 0 < s → s < η → ∀ hx : sphereStandardDiscCollar v 1 z s ∈
          twoDiscComplementOpens (sphereStandardDisc (n := m + 1) v),
          (C ⟨sphereStandardDiscCollar v 1 z s, hx⟩ :
            (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × ℝ) = (z, 1 - k * s)) := by
  have hc : 0 < 2 * Real.log 4 := mul_pos (by norm_num) log_four_pos
  obtain ⟨Ψ, η, h0, h1, hη, hη8, hΨ⟩ :=
    exists_diffeomorph_log_collars (2 * Real.log 4) hc.ne'
  refine ⟨(2 * Real.log 4)⁻¹, η, inv_pos.2 hc, collarSpeed_le_half, hη, hη8,
    alignedCanonical (m := m) v Ψ h0 h1, ?_, ?_⟩
  · intro z s hs hsη hx
    let t : Ioo (0 : ℝ) (1 / 8) := ⟨s, hs, hsη.trans_le hη8⟩
    rw [standardCollar_zero_eq_canonicalCylinder v z t hx, alignedCanonical_lower, (hΨ s hs hsη).1]
    exact Prod.ext rfl (by ring)
  · intro z s hs hsη hx
    let t : Ioo (0 : ℝ) (1 / 8) := ⟨s, hs, hsη.trans_le hη8⟩
    rw [standardCollar_one_eq_canonicalCylinder v z t hx, alignedCanonical_upper, (hΨ s hs hsη).2]
    exact Prod.ext rfl (by ring)

end TauCeti
