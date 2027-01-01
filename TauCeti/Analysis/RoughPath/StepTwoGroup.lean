/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear

/-!
# Level-2 rough paths as paths in a normed group

The pairs `(a, A)` of a vector and a second-level tensor over `ℝ^d` form a group
`RoughPath.StepTwoGroup d` under the truncated tensor product
`(a, A) (b, B) = (a + b, A + B + a ⊗ b)`; `(a, A)` stands for the element `1 + a + A` of the tensor
algebra truncated at degree two. This is the Heisenberg group of the bilinear map `(a, b) ↦ a ⊗ b`
from `TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`, with the vector written first, and
the group structure comes from there. It carries the homogeneous norm
`‖(a, A)‖ = max ‖a‖ (max √‖A‖ √‖-A + a ⊗ a‖)`, in which the second level counts with the
exponent `1 / 2`; the last term is `√` of the norm of the second level of `(a, A)⁻¹`, which makes
the norm symmetric. The distance `dist g h = ‖g⁻¹ * h‖` is invariant under left translations,
induces the product topology, makes the group a topological group, and is proper, hence complete.

Chen's relation says exactly that the increments `(X t - X s, XX s t)` of a level-2 rough path are
the increments `(𝐗 s)⁻¹ * 𝐗 t` of a path `𝐗` in this group, and the two Hölder bounds together say
that `𝐗` is `α`-Hölder for this distance. Results on Hölder paths in metric spaces therefore apply
to level-2 rough paths.

## Main definitions

* `TauCeti.RoughPath.StepTwoGroup d`: the group of pairs `(a, A)`, with its homogeneous norm.
* `TauCeti.RoughPath.StepTwoGroup.extensionEquiv`: the isomorphism of topological groups with the
  Heisenberg group of `(a, b) ↦ a ⊗ b`, which carries the product topology.
* `TauCeti.RoughPath.StepTwoGroup.homeomorphProd`: the group is homeomorphic to
  `ℝ^d × (ℝ^d ⊗ ℝ^d)`.
* `TauCeti.RoughPath.stepTwoPath X XX`: the path `t ↦ (X t, XX 0 t + X 0 ⊗ (X t - X 0))`.

## Main results

* `TauCeti.RoughPath.StepTwoGroup.norm_level₁_le`,
  `TauCeti.RoughPath.StepTwoGroup.norm_level₂_le`,
  `TauCeti.RoughPath.StepTwoGroup.norm_le_add_sqrt`: the comparison `‖a‖ ≤ ‖(a, A)‖`,
  `‖A‖ ≤ ‖(a, A)‖ ^ 2` and `‖(a, A)‖ ≤ ‖a‖ + √‖A‖`.
* `TauCeti.RoughPath.StepTwoGroup.enorm_rpow_le`:
  `‖(a, A)‖ ^ q ≤ 2 ^ q (‖a‖ ^ q + ‖A‖ ^ (q / 2))`, the form used for moments.
* `TauCeti.RoughPath.inv_stepTwoPath_mul_stepTwoPath`: under Chen's relation the increment of
  `stepTwoPath X XX` over `[s, t]` is `(X t - X s, XX s t)`.
* `TauCeti.isHolderRoughPath_of_dist_le`: an `α`-Hölder path in the group gives an `α`-Hölder
  rough path.
* `TauCeti.isHolderRoughPath_iff_stepTwoPath`: `(X, XX)` is an `α`-Hölder rough path if and only
  if Chen's relation holds and `stepTwoPath X XX` is `α`-Hölder.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, §2.3 (rough paths
  as paths in the truncated tensor group).
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, §7.5 (homogeneous norms).
-/

public section

noncomputable section

open Filter Multiplicative Set Topology

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

namespace RoughPath

variable {d : ℕ}

/-- The pairs `(a, A)` of a vector and a second-level tensor over `ℝ^d`, standing for the elements
`1 + a + A` of the tensor algebra truncated at degree two, with the truncated tensor product. This
is the Heisenberg group of the bilinear map `outer`, which stores the tensor first; use
`StepTwoGroup.of a A`, `StepTwoGroup.level₁` and `StepTwoGroup.level₂` for the order `(a, A)`.

It is not reducible, because its topology comes from the homogeneous norm and not from the product
topology of the Heisenberg group; see `StepTwoGroup.extensionEquiv` for the comparison. -/
def StepTwoGroup (d : ℕ) : Type :=
  (LinearMap.BilinMap.bilinearFactorSet (outerCLM (d := d)).toLinearMap₁₂).Extension

namespace StepTwoGroup

instance : Group (StepTwoGroup d) :=
  inferInstanceAs (Group
    (LinearMap.BilinMap.bilinearFactorSet (outerCLM (d := d)).toLinearMap₁₂).Extension)

/-- The element `(a, A)` with first level `a` and second level `A`. -/
def of (a : Vec d) (A : Ten2 d) : StepTwoGroup d := ⟨ofAdd A, ofAdd a⟩

/-- The first level, a vector. -/
def level₁ (g : StepTwoGroup d) : Vec d := (FactorSet.Extension.right g).toAdd

/-- The second level, a tensor. -/
def level₂ (g : StepTwoGroup d) : Ten2 d := (FactorSet.Extension.left g).toAdd

@[simp] theorem level₁_of (a : Vec d) (A : Ten2 d) : (of a A).level₁ = a := (rfl)

@[simp] theorem level₂_of (a : Vec d) (A : Ten2 d) : (of a A).level₂ = A := (rfl)

@[simp] theorem of_level₁_level₂ (g : StepTwoGroup d) : of g.level₁ g.level₂ = g := (rfl)

@[ext]
theorem ext {g h : StepTwoGroup d} (h₁ : g.level₁ = h.level₁) (h₂ : g.level₂ = h.level₂) :
    g = h := by
  rw [← of_level₁_level₂ g, h₁, h₂, of_level₁_level₂]

@[simp] theorem of_inj {a b : Vec d} {A B : Ten2 d} : of a A = of b B ↔ a = b ∧ A = B := by
  simp [StepTwoGroup.ext_iff]

@[simp] theorem level₁_mul (g h : StepTwoGroup d) : (g * h).level₁ = g.level₁ + h.level₁ := (rfl)

@[simp] theorem level₂_mul (g h : StepTwoGroup d) :
    (g * h).level₂ = g.level₂ + h.level₂ + outer g.level₁ h.level₁ :=
  HeisenbergGroup.Bilinear.bilinearExtension_toAdd_mul_left.trans
    (congrArg (g.level₂ + h.level₂ + ·) (outerCLM_apply g.level₁ h.level₁))

@[simp] theorem level₁_one : (1 : StepTwoGroup d).level₁ = 0 := (rfl)

@[simp] theorem level₂_one : (1 : StepTwoGroup d).level₂ = 0 := (rfl)

@[simp] theorem level₁_inv (g : StepTwoGroup d) : g⁻¹.level₁ = -g.level₁ := (rfl)

@[simp] theorem level₂_inv (g : StepTwoGroup d) :
    g⁻¹.level₂ = -g.level₂ + outer g.level₁ g.level₁ :=
  (congrArg level₂ (HeisenbergGroup.Bilinear.bilinearExtension_inv (p := g))).trans
    (congrArg (-g.level₂ + ·) (outerCLM_apply g.level₁ g.level₁))

/-- The second level of the increment `g⁻¹ * h`. -/
theorem level₂_inv_mul (g h : StepTwoGroup d) :
    (g⁻¹ * h).level₂ = h.level₂ - g.level₂ - outer g.level₁ (h.level₁ - g.level₁) := by
  simp only [level₂_mul, level₁_inv, level₂_inv, outer_neg_left, outer_sub_right]
  abel

/-- The part `max ‖a‖ √‖A‖` of the homogeneous norm is subadditive. -/
private theorem max_norm_sqrt_mul_le (g h : StepTwoGroup d) :
    max ‖(g * h).level₁‖ √‖(g * h).level₂‖ ≤
      max ‖g.level₁‖ √‖g.level₂‖ + max ‖h.level₁‖ √‖h.level₂‖ := by
  set x := max ‖g.level₁‖ √‖g.level₂‖
  set y := max ‖h.level₁‖ √‖h.level₂‖
  have hx₁ : ‖g.level₁‖ ≤ x := le_max_left _ _
  have hy₁ : ‖h.level₁‖ ≤ y := le_max_left _ _
  have hx₀ : 0 ≤ x := (norm_nonneg _).trans hx₁
  have hy₀ : 0 ≤ y := (norm_nonneg _).trans hy₁
  have hx₂ : ‖g.level₂‖ ≤ x ^ 2 := (Real.sqrt_le_left hx₀).1 (le_max_right _ _)
  have hy₂ : ‖h.level₂‖ ≤ y ^ 2 := (Real.sqrt_le_left hy₀).1 (le_max_right _ _)
  refine max_le ((norm_add_le _ _).trans (add_le_add hx₁ hy₁)) ?_
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ‖(g * h).level₂‖ ≤ ‖g.level₂‖ + ‖h.level₂‖ + ‖g.level₁‖ * ‖h.level₁‖ := by
        rw [level₂_mul, ← norm_outer]
        exact norm_add₃_le
    _ ≤ x ^ 2 + y ^ 2 + x * y := by gcongr
    _ ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx₀ hy₀]

/-- The homogeneous norm `max ‖a‖ (max √‖A‖ √‖-A + a ⊗ a‖)` of `(a, A)`, as a group norm. -/
def homogeneousNorm (d : ℕ) : GroupNorm (StepTwoGroup d) where
  toFun g := max ‖g.level₁‖ (max √‖g.level₂‖ √‖g⁻¹.level₂‖)
  map_one' := by simp
  mul_le' g h := by
    have h₁ := max_norm_sqrt_mul_le g h
    have h₂ := max_norm_sqrt_mul_le h⁻¹ g⁻¹
    rw [← mul_inv_rev] at h₂
    simp only [level₁_inv, norm_neg] at h₂
    refine max_le ((le_max_left _ _).trans (h₁.trans ?_)) (max_le
      ((le_max_right _ _).trans (h₁.trans ?_)) ((le_max_right _ _).trans (h₂.trans ?_)))
    · gcongr <;> exact le_max_left _ _
    · gcongr <;> exact le_max_left _ _
    · rw [add_comm]
      gcongr <;> exact le_max_right _ _
  inv' g := by
    rw [inv_inv, level₁_inv, norm_neg, max_comm √‖g⁻¹.level₂‖]
  eq_one_of_map_eq_zero' g hg := by
    have h₁ : ‖g.level₁‖ ≤ 0 := (le_max_left _ _).trans hg.le
    have h₂ : √‖g.level₂‖ ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hg.le
    ext1
    · exact norm_le_zero_iff.1 h₁
    · exact norm_le_zero_iff.1 (Real.sqrt_eq_zero'.1 (h₂.antisymm (Real.sqrt_nonneg _)))

/-- The group with its homogeneous norm; the distance `‖g⁻¹ * h‖` is left-invariant. -/
instance : NormedGroup (StepTwoGroup d) := (homogeneousNorm d).toNormedGroup

@[simp]
theorem homogeneousNorm_apply (g : StepTwoGroup d) : homogeneousNorm d g = ‖g‖ := (rfl)

/-- The homogeneous norm of `(a, A)` is `max ‖a‖ (max √‖A‖ √‖-A + a ⊗ a‖)`. -/
theorem norm_def (g : StepTwoGroup d) :
    ‖g‖ = max ‖g.level₁‖ (max √‖g.level₂‖ √‖-g.level₂ + outer g.level₁ g.level₁‖) := by
  rw [← level₂_inv]
  rfl

/-- The first level is bounded by the homogeneous norm. -/
theorem norm_level₁_le (g : StepTwoGroup d) : ‖g.level₁‖ ≤ ‖g‖ := le_max_left _ _

/-- The second level is bounded by the square of the homogeneous norm. -/
theorem norm_level₂_le (g : StepTwoGroup d) : ‖g.level₂‖ ≤ ‖g‖ ^ 2 := by
  refine (Real.sqrt_le_left (norm_nonneg' g)).1 ?_
  rw [norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The homogeneous norm of `(a, A)` is at most `‖a‖ + √‖A‖`. -/
theorem norm_le_add_sqrt (g : StepTwoGroup d) : ‖g‖ ≤ ‖g.level₁‖ + √‖g.level₂‖ := by
  have h₁ := norm_nonneg g.level₁
  have h₂ := Real.sqrt_nonneg ‖g.level₂‖
  rw [norm_def]
  refine max_le (by linarith) (max_le (by linarith) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
  calc ‖-g.level₂ + outer g.level₁ g.level₁‖ ≤ ‖g.level₂‖ + ‖g.level₁‖ * ‖g.level₁‖ := by
        rw [← norm_outer, ← norm_neg g.level₂]
        exact norm_add_le _ _
    _ ≤ (‖g.level₁‖ + √‖g.level₂‖) ^ 2 := by
        nlinarith [Real.sq_sqrt (norm_nonneg g.level₂), mul_nonneg h₁ h₂]

/-- The `q`-th power of the homogeneous norm of `(a, A)` is at most
`2 ^ q (‖a‖ ^ q + ‖A‖ ^ (q / 2))`. -/
theorem enorm_rpow_le {q : ℝ} (hq : 0 ≤ q) (g : StepTwoGroup d) :
    ‖g‖ₑ ^ q ≤ 2 ^ q * (‖g.level₁‖ₑ ^ q + ‖g.level₂‖ₑ ^ (q / 2)) := by
  have hle : ‖g‖ₑ ≤ ‖g.level₁‖ₑ + ‖g.level₂‖ₑ ^ (1 / 2 : ℝ) := by
    rw [← ofReal_norm', ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_add (norm_nonneg _) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal g.norm_le_add_sqrt
  have hsq : ‖g.level₂‖ₑ ^ (q / 2) = (‖g.level₂‖ₑ ^ (1 / 2 : ℝ)) ^ q := by
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hsq]
  exact (ENNReal.rpow_le_rpow hle hq).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)

/-- The first level is a continuous function on the group. -/
@[fun_prop]
theorem continuous_level₁ : Continuous (level₁ : StepTwoGroup d → Vec d) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g h ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_comm, dist_eq_norm, dist_eq_norm_inv_mul]
  convert norm_level₁_le (g⁻¹ * h) using 2
  rw [level₁_mul, level₁_inv, sub_eq_neg_add]

/-- The second level is a continuous function on the group. -/
@[fun_prop]
theorem continuous_level₂ : Continuous (level₂ : StepTwoGroup d → Ten2 d) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h₀ : Tendsto (fun h ↦ (g⁻¹ * h).level₂) (𝓝 g) (𝓝 0) := by
    refine squeeze_zero_norm (fun h ↦ (norm_level₂_le _).trans_eq
      (by rw [← dist_eq_norm_inv_mul])) ?_
    have : Tendsto (fun h ↦ dist g h ^ 2) (𝓝 g) (𝓝 (dist g g ^ 2)) :=
      ((continuous_const.dist continuous_id).pow 2).tendsto g
    simpa using this
  have h₁ : Tendsto (fun h : StepTwoGroup d ↦ outer g.level₁ (h.level₁ - g.level₁)) (𝓝 g)
      (𝓝 (outer g.level₁ (g.level₁ - g.level₁))) :=
    (continuous_outer.comp (continuous_const.prodMk
      (continuous_level₁.sub continuous_const))).tendsto g
  have h₂ := (h₀.add h₁).add_const g.level₂
  simp only [sub_self, outer_zero_right, add_zero, zero_add] at h₂
  refine h₂.congr fun h ↦ ?_
  rw [level₂_inv_mul]
  abel

/-- The pair `(a, A)` depends continuously on `a` and `A`. -/
theorem continuous_of : Continuous fun p : Vec d × Ten2 d ↦ of p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun q : Vec d × Ten2 d ↦
      ‖q.1 - p.1‖ + √‖q.2 - p.2 - outer p.1 (q.1 - p.1)‖ :=
    (continuous_fst.sub continuous_const).norm.add ((((continuous_snd.sub continuous_const).sub
      (continuous_outer.comp (continuous_const.prodMk
        (continuous_fst.sub continuous_const)))).norm).sqrt)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_) (by simpa using h.tendsto p)
  rw [dist_comm, dist_eq_norm_inv_mul]
  refine (norm_le_add_sqrt _).trans_eq ?_
  simp only [level₂_inv_mul, level₁_mul, level₁_inv, level₁_of, level₂_of, neg_add_eq_sub]

/-- The step-2 group is isomorphic, as a topological group, to the Heisenberg group of the bilinear
map `outer`: the homogeneous distance induces the product topology. -/
def extensionEquiv (d : ℕ) : StepTwoGroup d ≃ₜ*
    (LinearMap.BilinMap.bilinearFactorSet (outerCLM (d := d)).toLinearMap₁₂).Extension where
  toMulEquiv := MulEquiv.refl _
  continuous_toFun := FactorSet.Extension.isInducing_leftRight.continuous_iff.2
    ((continuous_ofAdd.comp continuous_level₂).prodMk (continuous_ofAdd.comp continuous_level₁))
  continuous_invFun := continuous_of.comp
    ((continuous_toAdd.comp FactorSet.Extension.continuous_right).prodMk
      (continuous_toAdd.comp FactorSet.Extension.continuous_left))

@[simp]
theorem extensionEquiv_apply (g : StepTwoGroup d) :
    extensionEquiv d g = ⟨ofAdd g.level₂, ofAdd g.level₁⟩ := (rfl)

@[simp]
theorem extensionEquiv_symm_apply
    (p : (LinearMap.BilinMap.bilinearFactorSet (outerCLM (d := d)).toLinearMap₁₂).Extension) :
    (extensionEquiv d).symm p = of p.right.toAdd p.left.toAdd := (rfl)

/-- Multiplication and inversion are continuous for the homogeneous distance. This is not automatic,
since the distance is invariant under left translations only. -/
instance : IsTopologicalGroup (StepTwoGroup d) :=
  have := LinearMap.BilinMap.isTopologicalGroup_extension_bilinearFactorSet
    (B := (outerCLM (d := d)).toLinearMap₁₂) (by simpa using continuous_outer)
  (extensionEquiv d).toHomeomorph.isInducing.isTopologicalGroup (extensionEquiv d)

/-- The group is homeomorphic to the product of its two levels. -/
def homeomorphProd (d : ℕ) : StepTwoGroup d ≃ₜ Vec d × Ten2 d where
  toFun g := (g.level₁, g.level₂)
  invFun p := of p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_of

@[simp]
theorem homeomorphProd_apply (g : StepTwoGroup d) :
    homeomorphProd d g = (g.level₁, g.level₂) := (rfl)

@[simp]
theorem homeomorphProd_symm_apply (p : Vec d × Ten2 d) :
    (homeomorphProd d).symm p = of p.1 p.2 := (rfl)

/-- Closed balls of the homogeneous distance are compact; in particular it is complete. -/
instance : ProperSpace (StepTwoGroup d) := by
  refine .of_isCompact_closedBall_of_le 0 fun g r _ ↦ ?_
  rw [← (homeomorphProd d).isCompact_image]
  refine Metric.isCompact_of_isClosed_isBounded
    ((homeomorphProd d).isClosed_image.2 Metric.isClosed_closedBall) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨max (‖g‖ + r) ((‖g‖ + r) ^ 2), ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hn : ‖h‖ ≤ ‖g‖ + r := norm_le_of_mem_closedBall' hh
  have h₂ : ‖h.level₂‖ ≤ (‖g‖ + r) ^ 2 :=
    (norm_level₂_le h).trans (pow_le_pow_left₀ (norm_nonneg' h) hn 2)
  exact max_le_max ((norm_level₁_le h).trans hn) h₂

end StepTwoGroup

/-- The path `t ↦ (X t, XX 0 t + X 0 ⊗ (X t - X 0))` in the step-2 group associated with a path
`X` and a second level `XX`: the increment `(X t - X 0, XX 0 t)` started from `(X 0, 0)`. -/
def stepTwoPath (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (t : ℝ) : StepTwoGroup d :=
  .of (X t) (XX 0 t + outer (X 0) (X t - X 0))

/-- `stepTwoPath X XX t` unfolded. -/
theorem stepTwoPath_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (t : ℝ) :
    stepTwoPath X XX t = .of (X t) (XX 0 t + outer (X 0) (X t - X 0)) := (rfl)

@[simp]
theorem level₁_stepTwoPath (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (t : ℝ) :
    (stepTwoPath X XX t).level₁ = X t := (rfl)

@[simp]
theorem level₂_stepTwoPath (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (t : ℝ) :
    (stepTwoPath X XX t).level₂ = XX 0 t + outer (X 0) (X t - X 0) := (rfl)

/-- If Chen's relation holds for the times `0, s, t`, then the increment of `stepTwoPath X XX`
between `s` and `t` is `(X t - X s, XX s t)`. -/
theorem inv_stepTwoPath_mul_stepTwoPath {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {s t : ℝ}
    (h : XX 0 t = XX 0 s + XX s t + outer (X s - X 0) (X t - X s)) :
    (stepTwoPath X XX s)⁻¹ * stepTwoPath X XX t = .of (X t - X s) (XX s t) := by
  ext1
  · simp [sub_eq_neg_add]
  · rw [StepTwoGroup.level₂_inv_mul]
    simp only [level₁_stepTwoPath, level₂_stepTwoPath, h, outer_sub_left, outer_sub_right]
    abel

end RoughPath

open RoughPath

variable {d : ℕ} {α T : ℝ}

/-- An `α`-Hölder path `Z` in the step-2 group on `[0, T]` gives an `α`-Hölder rough path: its
first level is the first level of `Z`, and its second level over `[s, t]` is the second level of
the increment `(Z s)⁻¹ * Z t`. -/
theorem isHolderRoughPath_of_dist_le {Z : ℝ → StepTwoGroup d} {C : ℝ}
    (hZ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (Z s) (Z t) ≤ C * |t - s| ^ α) :
    IsHolderRoughPath α T (fun t ↦ (Z t).level₁) (fun s t ↦ ((Z s)⁻¹ * Z t).level₂) where
  chen s _ u _ t _ := by
    simp only [StepTwoGroup.level₂_inv_mul, outer_sub_left, outer_sub_right]
    abel
  holder := ⟨C, fun s hs t ht ↦ by
    refine le_trans ?_ (hZ s hs t ht)
    simpa [dist_eq_norm_inv_mul, sub_eq_neg_add] using
      StepTwoGroup.norm_level₁_le ((Z s)⁻¹ * Z t)⟩
  holder₂ := ⟨C ^ 2, fun s hs t ht ↦ by
    calc ‖((Z s)⁻¹ * Z t).level₂‖ ≤ dist (Z s) (Z t) ^ 2 := by
          rw [dist_eq_norm_inv_mul]
          exact StepTwoGroup.norm_level₂_le _
      _ ≤ (C * |t - s| ^ α) ^ 2 := pow_le_pow_left₀ dist_nonneg (hZ s hs t ht) 2
      _ = C ^ 2 * |t - s| ^ (2 * α) := by
          rw [mul_pow, mul_comm 2 α, Real.rpow_mul (abs_nonneg _), Real.rpow_two]⟩

/-- A pair `(X, XX)` is an `α`-Hölder rough path on `[0, T]` if and only if it satisfies Chen's
relation there and `stepTwoPath X XX` is an `α`-Hölder path in the step-2 group. -/
theorem isHolderRoughPath_iff_stepTwoPath {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} :
    IsHolderRoughPath α T X XX ↔
      (∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) ∧
      ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        dist (stepTwoPath X XX s) (stepTwoPath X XX t) ≤ C * |t - s| ^ α := by
  have hinc (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) {s t : ℝ} (hs : s ∈ Icc 0 T)
      (ht : t ∈ Icc 0 T) :
      (stepTwoPath X XX s)⁻¹ * stepTwoPath X XX t = .of (X t - X s) (XX s t) :=
    inv_stepTwoPath_mul_stepTwoPath (hchen 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs t ht)
  constructor
  · intro h
    obtain ⟨C₁, h₁⟩ := h.holder
    obtain ⟨C₂, h₂⟩ := h.holder₂
    refine ⟨h.chen, C₁ + √C₂, fun s hs t ht ↦ ?_⟩
    rw [dist_eq_norm_inv_mul, hinc h.chen hs ht, add_mul]
    refine (StepTwoGroup.norm_le_add_sqrt _).trans (add_le_add (h₁ s hs t ht) ?_)
    refine (Real.sqrt_le_sqrt (h₂ s hs t ht)).trans_eq ?_
    rw [Real.sqrt_mul' _ (by positivity), mul_comm 2 α, Real.rpow_mul (abs_nonneg _),
      Real.rpow_two, Real.sqrt_sq (by positivity)]
  · rintro ⟨hchen, C, hC⟩
    have h := isHolderRoughPath_of_dist_le hC
    refine ⟨hchen, h.holder, ?_⟩
    obtain ⟨C', hC'⟩ := h.holder₂
    exact ⟨C', fun s hs t ht ↦ by
      simpa only [hinc hchen hs ht, StepTwoGroup.level₂_of] using hC' s hs t ht⟩

end TauCeti
