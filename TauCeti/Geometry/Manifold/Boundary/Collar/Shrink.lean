/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Geometry.Manifold.Boundary.Collar.DepthMotion
import TauCeti.Geometry.Manifold.Boundary.Collar.Scale
import TauCeti.Geometry.Manifold.ContMDiffMap.Radius
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Shrinking a smooth collar

A smooth collar `c : ∂M × [0, 1) → M` can be made thinner: for `0 < ε ≤ 1`, restricting `c` to
`∂M × [0, ε)` and precomposing with `(x, t) ↦ (x, ε t)` gives again a smooth collar, whose image
is the part of the image of `c` of depth less than `ε`. When the boundary is compact, gluing
constructions shrink collars this way to fit them inside a prescribed neighbourhood of the
boundary.

When the boundary is not compact, no constant factor is small enough in general, and `ε` has to be a
positive smooth function on the boundary: `(x, t) ↦ c (x, ε x t)` is again a smooth collar
(`TauCeti.SmoothCollar.shrinkBy`), and for a suitable `ε` it lies in a prescribed neighbourhood of
the boundary (`TauCeti.EuclideanHalfSpace.exists_contMDiffMap_forall_depth_le_mem`). If the closure
of that neighbourhood is contained in the image of `c`, the parts of the shrunk collar of depth at
most `a < 1` are closed in `M` (`TauCeti.SmoothCollar.isClosed_image_shrinkBy_depth_le`). For a
compact boundary this is true of every collar, but the closed part `∂M × [0, a]` of a collar of a
noncompact boundary can accumulate at points outside its image.

The depth rescaling is the restriction of the scaling diffeomorphism
`TauCeti.EuclideanHalfSpace.smulDiffeomorph` of the half-space model, and the shrunk collar is
the reparametrization `TauCeti.SmoothCollar.reparam` along it.

Shrinking does not change a collar up to diffeotopy relative to the boundary: when the part of the
collar of depth at most `3 / 4` is closed in `M`, for instance when the boundary is compact, there
is a diffeotopy of `M` fixing the boundary, supported in that part, whose final diffeomorphism
carries `c` to its shrinking on the part of depth less than `1 / 2`. In the collar coordinates
`∂M × [0, 1)` the motion only changes the depth: at time `τ` it replaces the depth `t` by
`(1 - w) t + w ψ(t)`, where `w = (1 - ε) σ(τ)` for the smooth transition `σ`, and `ψ` is a smooth
monotone ramp vanishing up to depth `1 / 2` and equal to the identity from depth `3 / 4` on. Each
slice is an increasing bijection of `ℝ` with derivative at least `ε`, so its inverse is jointly
smooth in time and depth by the parametric inverse function theorem. This is the step of the
uniqueness of collars that allows replacing a collar by a thinner one.

## Main definitions

* `TauCeti.EuclideanHalfSpace.normalIioOpensScale`: multiplication by `ε ∈ (0, 1]`, as a self-map
  of the depth parameter `[0, 1)`.
* `TauCeti.SmoothCollar.shrink`: the collar `(x, t) ↦ c (x, ε t)`.
* `TauCeti.SmoothCollar.shrinkBy`: the collar `(x, t) ↦ c (x, ε x t)`, for a smooth function `ε` on
  the boundary with values in `(0, 1]`.

## Main results

* `TauCeti.EuclideanHalfSpace.isLocalDiffeomorph_normalIioOpensScale`: the depth rescaling is a
  local diffeomorphism.
* `TauCeti.EuclideanHalfSpace.range_normalIioOpensScale`: its image is `[0, ε)`.
* `TauCeti.SmoothCollar.range_shrink`: the image of the shrunk collar is the image of `∂M × [0, ε)`.
* `TauCeti.SmoothCollar.shrink_one`: shrinking by `1` does nothing.
* `TauCeti.SmoothCollar.shrink_shrink`: shrinking by `ε` and then by `δ` is shrinking by `ε δ`.
* `TauCeti.SmoothCollar.shrinkBy_shrinkBy`: the same for shrinking by functions on the boundary.
* `TauCeti.EuclideanHalfSpace.exists_diffeotopy_final_apply_eq_normalIioOpensScale`: a diffeotopy
  of `B × [0, 1)` along the depth segments whose final map multiplies the depth by `ε` up to
  depth `1 / 2`, fixing the zero slice and the depths from `3 / 4` on.
* `TauCeti.EuclideanHalfSpace.exists_contMDiffMap_forall_depth_le_mem`: over a σ-compact base, a
  neighbourhood of the zero slice contains the points of depth at most a positive smooth function.
* `TauCeti.SmoothCollar.exists_range_shrinkBy_subset`: a collar of a σ-compact boundary can be
  shrunk into a prescribed neighbourhood of the boundary.
* `TauCeti.SmoothCollar.isClosed_image_shrinkBy_depth_le`: the parts of depth at most `a < 1` of a
  collar shrunk into a closed subset of the image of the original collar are closed.
* `TauCeti.SmoothCollar.exists_shrinkBy_isClosed_image_depth_le`: on a Hausdorff σ-compact
  manifold, a collar can be shrunk into a prescribed neighbourhood of the boundary so that the parts
  of the shrunk collar of depth at most `a < 1` are closed.
* `TauCeti.SmoothCollar.exists_diffeotopy_extend`: a diffeotopy of `∂M × [0, 1)` fixing the zero
  slice and the points of depth at least `a` extends along a collar, whose part of depth at most `a`
  is closed in `M`, to a diffeotopy of `M` fixing the boundary.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_shrink`: a collar and its shrinking are
  diffeotopic relative to the boundary.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

variable {m : ℕ} [NeZero m] {k : WithTop ℕ∞} {ε : ℝ}

private theorem smul_mem_normalIio (hε : 0 < ε) (hε1 : ε ≤ 1) (t : normalIioOpens 1) :
    smulDiffeomorph 1 ⊤ hε (t : EuclideanHalfSpace 1) ∈ normalIioOpens 1 := by
  rw [mem_normalIioOpens, coe_smulDiffeomorph_apply, PiLp.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left t.val.property hε1).trans_lt (mem_normalIioOpens.1 t.property)

/-- **Rescaling the depth of a collar.** For `0 < ε ≤ 1`, multiplication by `ε` maps the depth
parameter `[0, 1)` into itself. -/
def normalIioOpensScale (hε : 0 < ε) (hε1 : ε ≤ 1) : normalIioOpens 1 → normalIioOpens 1 :=
  fun t ↦
    ⟨smulDiffeomorph 1 ⊤ hε (t : EuclideanHalfSpace 1), smul_mem_normalIio hε hε1 t⟩

variable (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- The depth rescaling multiplies the depth by `ε`. -/
@[simp]
theorem coe_normalIioOpensScale_apply (t : normalIioOpens 1) :
    ((normalIioOpensScale hε hε1 t : EuclideanHalfSpace 1).val : EuclideanSpace ℝ (Fin 1)) =
      ε • (t : EuclideanHalfSpace 1).val :=
  coe_smulDiffeomorph_apply (k := ⊤) hε _

/-- The depth rescaling multiplies the normal coordinate by `ε`. -/
theorem normalCoord_normalIioOpensScale (t : normalIioOpens 1) :
    (normalIioOpensScale hε hε1 t : EuclideanHalfSpace 1).val 0 =
      ε * (t : EuclideanHalfSpace 1).val 0 := by
  rw [coe_normalIioOpensScale_apply, PiLp.smul_apply, smul_eq_mul]

/-- The rescaled depth is less than `ε`. -/
theorem normalCoord_normalIioOpensScale_lt (t : normalIioOpens 1) :
    (normalIioOpensScale hε hε1 t : EuclideanHalfSpace 1).val 0 < ε := by
  rw [normalCoord_normalIioOpensScale]
  exact mul_lt_of_lt_one_right hε (mem_normalIioOpens.1 t.property)

variable (k) in
/-- Read in the ambient half-space, the depth rescaling is the `C^k` scaling diffeomorphism, for
every `k`. -/
theorem val_comp_normalIioOpensScale :
    Subtype.val ∘ normalIioOpensScale hε hε1 = smulDiffeomorph 1 k hε ∘ Subtype.val :=
  funext fun t ↦ Subtype.ext
    ((coe_normalIioOpensScale_apply hε hε1 t).trans (coe_smulDiffeomorph_apply hε _).symm)

/-- The depth rescaling is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_normalIioOpensScale :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) k (normalIioOpensScale hε hε1) := fun t ↦ by
  have hval : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) k
      (Subtype.val ∘ normalIioOpensScale hε hε1) t := by
    rw [val_comp_normalIioOpensScale k]
    exact (isLocalDiffeomorph_subtype_val t).comp _ _
      ((smulDiffeomorph 1 k hε).isLocalDiffeomorph _)
  exact hval.of_comp_left (isLocalDiffeomorph_subtype_val _)
    (((smulDiffeomorph 1 ⊤ hε).continuous.comp continuous_subtypeVal).subtype_mk
      (smul_mem_normalIio hε hε1)).continuousAt

/-- The depth rescaling is injective. -/
theorem normalIioOpensScale_injective : Injective (normalIioOpensScale hε hε1) := fun _ _ h ↦
  Subtype.ext ((smulDiffeomorph 1 ⊤ hε).injective (congrArg Subtype.val h))

/-- The depth rescaling fixes depth zero. -/
@[simp]
theorem normalIioOpensScale_zero :
    normalIioOpensScale hε hε1 (normalIioOpensZero one_pos) = normalIioOpensZero one_pos := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_normalIioOpensScale_apply, coe_normalIioOpensZero]
  ext i
  fin_cases i
  simp [val_zero_apply]

/-- The image of the depth rescaling is the segment `[0, ε)`. -/
theorem range_normalIioOpensScale :
    range (normalIioOpensScale hε hε1) =
      {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 < ε} := by
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    exact normalCoord_normalIioOpensScale_lt hε hε1 s
  · let s := (smulDiffeomorph 1 ⊤ hε).symm t
    have hs : s ∈ normalIioOpens 1 := by
      rw [mem_normalIioOpens, coe_smulDiffeomorph_symm_apply, PiLp.smul_apply, smul_eq_mul,
        inv_mul_lt_one₀ hε]
      exact ht
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    exact (smulDiffeomorph 1 ⊤ hε).apply_symm_apply t

/-- A point of `[0, 1)` of depth less than `ε` is the image under the rescaling by `ε` of a point
whose depth is `ε⁻¹` times as large. -/
theorem exists_normalIioOpensScale_eq (t : normalIioOpens 1)
    (ht : (t : EuclideanHalfSpace 1).val 0 < ε) :
    ∃ s : normalIioOpens 1, normalIioOpensScale hε hε1 s = t ∧
      (t : EuclideanHalfSpace 1).val 0 = ε * (s : EuclideanHalfSpace 1).val 0 := by
  obtain ⟨s, hs⟩ : t ∈ range (normalIioOpensScale hε hε1) := by
    rw [range_normalIioOpensScale]; exact ht
  exact ⟨s, hs, by rw [← hs, normalCoord_normalIioOpensScale]⟩

/-- Rescaling the depth by `1` is the identity. -/
@[simp]
theorem normalIioOpensScale_one : normalIioOpensScale one_pos le_rfl = id :=
  funext fun t ↦
    Subtype.ext (Subtype.ext ((coe_normalIioOpensScale_apply _ _ t).trans (one_smul ℝ _)))

variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)

/-- Rescaling the depth by `δ` and then by `ε` is rescaling it by `ε δ`. -/
theorem normalIioOpensScale_comp :
    normalIioOpensScale hε hε1 ∘ normalIioOpensScale hδ hδ1 =
      normalIioOpensScale (mul_pos hε hδ) ((mul_le_of_le_one_left hδ.le hε1).trans hδ1) :=
  funext fun t ↦ Subtype.ext (Subtype.ext (by simp only [comp_apply, coe_normalIioOpensScale_apply,
    smul_smul]))

section ScaleBy

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {ε : B → ℝ}

/-- For a `C^k` function `ε` with values in `(0, 1]`, the map `(x, t) ↦ (x, ε x t)` of the cylinder
`B × [0, 1)` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMk_normalIioOpensScale (hεs : ContMDiff I 𝓘(ℝ) k ε)
    (hε : ∀ x, 0 < ε x) (hε1 : ∀ x, ε x ≤ 1) :
    IsLocalDiffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      fun p : B × normalIioOpens 1 ↦ (p.1, normalIioOpensScale (hε p.1) (hε1 p.1) p.2) := by
  let ι : B × normalIioOpens 1 → B × EuclideanHalfSpace 1 := Prod.map id Subtype.val
  have hι : IsLocalDiffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k ι :=
    (Diffeomorph.refl I B k).isLocalDiffeomorph.prodMap isLocalDiffeomorph_subtype_val
  -- Read in the ambient half-line, the map is the variable-depth scaling diffeomorphism.
  have hcomp : (ι ∘ fun p : B × normalIioOpens 1 ↦
      (p.1, normalIioOpensScale (hε p.1) (hε1 p.1) p.2)) = prodScaleDiffeomorph ε hεs hε ∘ ι := by
    funext p
    rw [comp_apply, comp_apply, prodScaleDiffeomorph_apply]
    refine Prod.ext rfl ((normalRay_normalCoord _).symm.trans (congrArg normalRay ?_))
    exact normalCoord_normalIioOpensScale (hε p.1) (hε1 p.1) p.2
  have hval : IsLocalDiffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      (ι ∘ fun p : B × normalIioOpens 1 ↦
        (p.1, normalIioOpensScale (hε p.1) (hε1 p.1) p.2)) := by
    rw [hcomp]
    exact fun p ↦ (hι p).comp _ _ ((prodScaleDiffeomorph ε hεs hε).isLocalDiffeomorph _)
  have hind : IsInducing ι := IsInducing.id.prodMap .subtypeVal
  exact fun p ↦ (hval p).of_comp_left (hι _)
    (hind.continuous_iff.2 hval.contMDiff.continuous).continuousAt

/-- **A smooth depth inside a neighbourhood of the zero slice.** Over a Hausdorff σ-compact base
`B`, a neighbourhood of the zero slice of `B × [0, 1)` contains all points `(x, t)` with `t ≤ ε x`,
for some smooth function `ε` with values in `(0, 1)`. -/
theorem exists_contMDiffMap_forall_depth_le_mem [FiniteDimensional ℝ E] [IsManifold I ∞ B]
    [T2Space B] [SigmaCompactSpace B] {O : Set (B × normalIioOpens 1)}
    (hO : ∀ x, O ∈ 𝓝 (x, normalIioOpensZero one_pos)) :
    ∃ ε : C^∞⟮I, B; 𝓘(ℝ), ℝ⟯, (∀ x, 0 < ε x) ∧ (∀ x, ε x < 1) ∧
      ∀ p : B × normalIioOpens 1, (p.2 : EuclideanHalfSpace 1).val 0 ≤ ε p.1 → p ∈ O := by
  let U : Set (B × ℝ) :=
    {z | ∀ t : normalIioOpens 1, (t : EuclideanHalfSpace 1).val 0 ≤ z.2 → (z.1, t) ∈ O}
  have hU (x : B) : U ∈ 𝓝 (x, 0) := by
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 (hO x)
    obtain ⟨δ, hδ, -, hδV⟩ := exists_forall_mem_of_normalIioOpensZero_mem one_pos
      isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    filter_upwards [prod_mem_nhds hA (Iio_mem_nhds hδ)] with z hz t ht
    exact hAV ⟨hz.1, interior_subset (hδV t (ht.trans_lt hz.2))⟩
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_contMDiffMap_closedBall_subset (I := I) hU
    (ε := fun _ ↦ 1) lowerSemicontinuous_const fun _ ↦ one_pos
  exact ⟨ε, hε, hε1, fun p hp ↦ hεU p.1 (ε p.1)
    (by simp [Real.norm_eq_abs, abs_of_pos (hε p.1)]) p.2 hp⟩

end ScaleBy

end EuclideanHalfSpace

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (c : SmoothCollar n k M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **Shrinking a smooth collar.** For `0 < ε ≤ 1`, the restriction of a smooth collar `c` to
`∂M × [0, ε)`, precomposed with `(x, t) ↦ (x, ε t)`, is a smooth collar. -/
def shrink : SmoothCollar n k M :=
  c.reparam (normalIioOpensScale hε hε1) (isLocalDiffeomorph_normalIioOpensScale hε hε1)
    (normalIioOpensScale_injective hε hε1) (normalIioOpensScale_zero hε hε1)

/-- The shrunk collar evaluates the collar at `ε` times the depth. -/
@[simp]
theorem shrink_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.shrink hε hε1 p = c (p.1, normalIioOpensScale hε hε1 p.2) :=
  c.reparam_apply _ _ _ p

/-- The image of the shrunk collar is the image of `∂M × [0, ε)` under the collar. -/
theorem range_shrink :
    range (c.shrink hε hε1) = c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < ε} := by
  rw [shrink, range_reparam, range_normalIioOpensScale, univ_prod, preimage_ofPred_eq]

/-- The image of the shrunk collar is contained in the image of the collar. -/
theorem opensRange_shrink_le : (c.shrink hε hε1).opensRange ≤ c.opensRange :=
  c.opensRange_reparam_le _ _ _

/-- Shrinking a collar by `1` gives the same collar. -/
@[simp]
theorem shrink_one : c.shrink one_pos le_rfl = c :=
  ext fun p ↦ by simp

/-- Shrinking a collar by `ε` and then by `δ` is shrinking it by `ε δ`. -/
@[simp]
theorem shrink_shrink {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (c.shrink hε hε1).shrink hδ hδ1 =
      c.shrink (mul_pos hε hδ) ((mul_le_of_le_one_left hδ.le hε1).trans hδ1) :=
  ext fun p ↦ by
    simp only [shrink_apply]
    rw [← normalIioOpensScale_comp hε hε1 hδ hδ1, comp_apply]

section ShrinkBy

variable {ε : ↥((𝓡∂ (n + 1)).boundary M) → ℝ} (hεs : ContMDiff (𝓡 n) 𝓘(ℝ) k ε)
  (hε : ∀ x, 0 < ε x) (hε1 : ∀ x, ε x ≤ 1)

/-- **Shrinking a smooth collar by a function.** For a `C^k` function `ε` on the boundary with
values in `(0, 1]`, the collar `(x, t) ↦ c (x, ε x t)`. -/
def shrinkBy : SmoothCollar n k M :=
  c.precomp (fun p ↦ (p.1, normalIioOpensScale (hε p.1) (hε1 p.1) p.2))
    (isLocalDiffeomorph_prodMk_normalIioOpensScale hεs hε hε1)
    (fun p q h ↦ by
      obtain ⟨x, s⟩ := p
      obtain ⟨y, t⟩ := q
      obtain rfl : x = y := congrArg Prod.fst h
      exact Prod.ext rfl (normalIioOpensScale_injective (hε x) (hε1 x) (congrArg Prod.snd h)))
    fun x ↦ by simp

/-- The collar shrunk by a function `ε` evaluates the collar at `ε x` times the depth. -/
@[simp]
theorem shrinkBy_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.shrinkBy hεs hε hε1 p = c (p.1, normalIioOpensScale (hε p.1) (hε1 p.1) p.2) :=
  c.precomp_apply _ _ _ p

/-- Shrinking by a constant function is shrinking by the constant. -/
@[simp]
theorem shrinkBy_const {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    c.shrinkBy contMDiff_const (fun _ ↦ hε) (fun _ ↦ hε1) = c.shrink hε hε1 :=
  ext fun p ↦ by rw [shrinkBy_apply, shrink_apply]

section Comp

variable {δ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ} (hδs : ContMDiff (𝓡 n) 𝓘(ℝ) k δ)
  (hδ : ∀ x, 0 < δ x) (hδ1 : ∀ x, δ x ≤ 1)

/-- Shrinking a collar by a function `ε` and then by a function `δ` is shrinking it by `ε δ`. -/
@[simp]
theorem shrinkBy_shrinkBy :
    (c.shrinkBy hεs hε hε1).shrinkBy hδs hδ hδ1 =
      c.shrinkBy (hεs.mul hδs) (fun x ↦ mul_pos (hε x) (hδ x))
        fun x ↦ (mul_le_of_le_one_left (hδ x).le (hε1 x)).trans (hδ1 x) :=
  ext fun p ↦ by
    simp only [shrinkBy_apply]
    rw [← normalIioOpensScale_comp (hε p.1) (hε1 p.1) (hδ p.1) (hδ1 p.1), comp_apply]

/-- Shrinking a collar by a constant `ε` and then by a function `δ` is shrinking it by `ε δ`. -/
@[simp]
theorem shrinkBy_shrink {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (c.shrink hε hε1).shrinkBy hδs hδ hδ1 =
      c.shrinkBy ((contMDiff_const (c := ε)).mul hδs) (fun x ↦ mul_pos hε (hδ x))
        fun x ↦ (mul_le_of_le_one_left (hδ x).le hε1).trans (hδ1 x) := by
  rw [← shrinkBy_const, shrinkBy_shrinkBy]

end Comp

/-- Shrinking a collar by a function `ε` and then by a constant `δ` is shrinking it by `ε δ`. -/
@[simp]
theorem shrink_shrinkBy {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (c.shrinkBy hεs hε hε1).shrink hδ hδ1 =
      c.shrinkBy (hεs.mul (contMDiff_const (c := δ))) (fun x ↦ mul_pos (hε x) hδ)
        fun x ↦ (mul_le_of_le_one_left hδ.le (hε1 x)).trans hδ1 := by
  rw [← shrinkBy_const, shrinkBy_shrinkBy]

/-- A point of `∂M × [0, 1)` at depth less than `ε` over its base point comes from the shrunk
collar, at a depth `ε⁻¹` times as large. -/
theorem exists_shrinkBy_eq (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)
    (hp : (p.2 : EuclideanHalfSpace 1).val 0 < ε p.1) :
    ∃ s : normalIioOpens 1, c.shrinkBy hεs hε hε1 (p.1, s) = c p ∧
      (p.2 : EuclideanHalfSpace 1).val 0 = ε p.1 * (s : EuclideanHalfSpace 1).val 0 := by
  obtain ⟨s, hs, hd⟩ := exists_normalIioOpensScale_eq (hε p.1) (hε1 p.1) p.2 hp
  exact ⟨s, by rw [shrinkBy_apply, hs], hd⟩

/-- The image of the shrunk collar is the image of the points `(x, t)` with `t < ε x`. -/
theorem range_shrinkBy : range (c.shrinkBy hεs hε hε1) =
    c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < ε p.1} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, normalCoord_normalIioOpensScale_lt (hε p.1) (hε1 p.1) p.2,
      (c.shrinkBy_apply hεs hε hε1 p).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs, -⟩ := c.exists_shrinkBy_eq hεs hε hε1 p hp
    exact ⟨_, hs⟩

/-- The image of the shrunk collar is contained in the image of the collar. -/
theorem opensRange_shrinkBy_le : (c.shrinkBy hεs hε hε1).opensRange ≤ c.opensRange :=
  c.opensRange_precomp_le _ _ _

/-- If a collar is shrunk into a subset of its image which is closed in `M`, the parts of the shrunk
collar of depth at most `a < 1` are closed in `M`. -/
theorem isClosed_image_shrinkBy_depth_le {V : Set M} (hV : IsClosed V) (hVc : V ⊆ range c)
    (hεV : range (c.shrinkBy hεs hε hε1) ⊆ V) {a : ℝ} (ha : a < 1) :
    IsClosed (c.shrinkBy hεs hε hε1 '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ a}) := by
  -- In the coordinates of `c`, this is the closed set of points `(x, t)` with `t ≤ ε x a`.
  obtain ⟨C, hC, hCc⟩ := c.isOpenEmbedding.isInducing.isClosed_iff.1
    (isClosed_le continuous_normalCoord_snd ((hεs.continuous.comp continuous_fst).mul
      (continuous_const (y := a))))
  have hmem (p) : c p ∈ C ↔ (p.2 : EuclideanHalfSpace 1).val 0 ≤ ε p.1 * a :=
    Set.ext_iff.1 hCc p
  convert hC.inter hV using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, hεV ⟨p, rfl⟩⟩
    rw [shrinkBy_apply, hmem, normalCoord_normalIioOpensScale]
    exact mul_le_mul_of_nonneg_left hp (hε p.1).le
  · rintro y ⟨hyC, hyV⟩
    obtain ⟨p, rfl⟩ := hVc hyV
    have hp := (hmem p).1 hyC
    obtain ⟨s, hs, hsp⟩ := c.exists_shrinkBy_eq hεs hε hε1 p
      (hp.trans_lt (mul_lt_of_lt_one_right (hε p.1) ha))
    rw [hsp] at hp
    exact ⟨_, le_of_mul_le_mul_left hp (hε p.1), hs⟩

end ShrinkBy

/-- **Shrinking a collar into a neighbourhood of the boundary.** If the boundary is Hausdorff and
σ-compact, every `C^k` collar, `k ≤ ∞`, can be shrunk by a function on the boundary into a
prescribed neighbourhood of the boundary. -/
theorem exists_range_shrinkBy_subset [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space ↥((𝓡∂ (n + 1)).boundary M)] [SigmaCompactSpace ↥((𝓡∂ (n + 1)).boundary M)]
    (hk : k ≤ ∞) {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ↥((𝓡∂ (n + 1)).boundary M) → ℝ) (hεs : ContMDiff (𝓡 n) 𝓘(ℝ) k ε)
      (hε : ∀ x, 0 < ε x) (hε1 : ∀ x, ε x ≤ 1), range (c.shrinkBy hεs hε hε1) ⊆ U := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_contMDiffMap_forall_depth_le_mem (I := 𝓡 n) (O := c ⁻¹' U)
    fun x ↦ c.continuous.continuousAt.preimage_mem_nhds
      (by rw [c.apply_zero]; exact mem_nhdsSet_iff_forall.1 hU x x.property)
  refine ⟨ε, ε.contMDiff.of_le hk, hε, fun x ↦ (hε1 x).le, ?_⟩
  rw [range_shrinkBy]
  exact image_subset_iff.2 fun p hp ↦ hεU p (le_of_lt hp)

/-- **Shrinking a collar to one with closed depth parts.** On a Hausdorff σ-compact manifold,
whose boundary need not be compact, every `C^k` collar, `k ≤ ∞`, can be shrunk by a function on
the boundary into a prescribed neighbourhood of the boundary so that the parts of the shrunk collar
of depth at most `a`, for every `a < 1`, are closed in `M`. -/
theorem exists_shrinkBy_isClosed_image_depth_le [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (hk : k ≤ ∞) {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ↥((𝓡∂ (n + 1)).boundary M) → ℝ) (hεs : ContMDiff (𝓡 n) 𝓘(ℝ) k ε)
      (hε : ∀ x, 0 < ε x) (hε1 : ∀ x, ε x ≤ 1), range (c.shrinkBy hεs hε hε1) ⊆ U ∧
        ∀ a < 1,
          IsClosed (c.shrinkBy hεs hε hε1 '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ a}) := by
  have hcl : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have : SigmaCompactSpace ↥((𝓡∂ (n + 1)).boundary M) := hcl.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1))
  -- An open neighbourhood `V` of the boundary whose closure lies in `U` and in the image of `c`.
  obtain ⟨V, hVo, hVb, hVW⟩ := normal_exists_closure_subset hcl
    (isOpen_interior.inter c.isOpen_range)
    (subset_inter (subset_interior_iff_mem_nhdsSet.2 hU) c.boundary_subset_range)
  obtain ⟨ε, hεs, hε, hε1, hεV⟩ := c.exists_range_shrinkBy_subset hk (hVo.mem_nhdsSet.2 hVb)
  exact ⟨ε, hεs, hε, hε1, hεV.trans (subset_closure.trans (hVW.trans
    (inter_subset_left.trans interior_subset))), fun a ha ↦ c.isClosed_image_shrinkBy_depth_le _ _ _
      isClosed_closure (hVW.trans inter_subset_right) (hεV.trans subset_closure) ha⟩

end SmoothCollar

/-! ### Shrinking is realized by a diffeotopy -/

namespace EuclideanHalfSpace

section ShrinkFamily

variable {ε : ℝ}

/-- The ramp `t ↦ t σ(4 t - 2)`, for the smooth transition `σ`: zero up to `1 / 2`, the identity
from `3 / 4` on, and monotone. -/
private def shrinkRamp (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t - 2)

private theorem contDiff_shrinkRamp : ContDiff ℝ ∞ shrinkRamp := by
  unfold shrinkRamp
  fun_prop (disch := exact Real.smoothTransition.contDiff)

private theorem shrinkRamp_of_le {t : ℝ} (ht : t ≤ 1 / 2) : shrinkRamp t = 0 := by
  rw [shrinkRamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem shrinkRamp_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : shrinkRamp t = t := by
  rw [shrinkRamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem monotone_shrinkRamp : Monotone shrinkRamp := by
  intro a b hab
  rcases le_or_gt a (1 / 2) with ha | ha
  · rw [shrinkRamp_of_le ha]
    rcases le_or_gt b (1 / 2) with hb | hb
    · rw [shrinkRamp_of_le hb]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

/-- The depth profile of the shrinking motion at time `s`: with the weight
`w = (1 - ε) σ(s) ∈ [0, 1 - ε]`, it is `t ↦ (1 - w) t + w · shrinkRamp t`. It is the identity for
`s ≤ 0` and from depth `3 / 4` on, and multiplication by `ε` up to depth `1 / 2` for `s ≥ 1`. -/
private def shrinkFamily (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - (1 - ε) * Real.smoothTransition q.1) * q.2 +
    (1 - ε) * Real.smoothTransition q.1 * shrinkRamp q.2

private theorem contDiff_shrinkFamily : ContDiff ℝ ∞ (shrinkFamily ε) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub (contDiff_const.mul hσ)).mul contDiff_snd).add
    ((contDiff_const.mul hσ).mul (contDiff_shrinkRamp.comp contDiff_snd))

private theorem shrinkFamily_of_ge (s : ℝ) {t : ℝ} (ht : 3 / 4 ≤ t) :
    shrinkFamily ε (s, t) = t := by
  rw [shrinkFamily, shrinkRamp_of_ge ht]
  ring

private theorem shrinkFamily_of_le (s : ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkFamily ε (s, t) = (1 - (1 - ε) * Real.smoothTransition s) * t := by
  rw [shrinkFamily, shrinkRamp_of_le ht, mul_zero, add_zero]

private theorem shrinkFamily_zero_right (s : ℝ) : shrinkFamily ε (s, 0) = 0 := by
  rw [shrinkFamily_of_le s (by norm_num), mul_zero]

private theorem shrinkFamily_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    shrinkFamily ε (s, t) = t := by
  rw [shrinkFamily, Real.smoothTransition.zero_of_nonpos hs]
  ring

private theorem shrinkFamily_of_one_le {s : ℝ} (hs : 1 ≤ s) {t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkFamily ε (s, t) = ε * t := by
  rw [shrinkFamily_of_le s ht, Real.smoothTransition.one_of_one_le hs]
  ring

variable (hε : 0 < ε) (hε1 : ε ≤ 1)
include hε hε1

/-- Each slice of the shrinking profile has positive derivative. -/
private theorem deriv_shrinkFamily_pos (s t : ℝ) :
    0 < deriv (fun t ↦ shrinkFamily ε (s, t)) t := by
  set w := (1 - ε) * Real.smoothTransition s
  have hw0 : 0 ≤ w := mul_nonneg (by linarith) (Real.smoothTransition.nonneg s)
  have hw1 : w ≤ 1 - ε :=
    mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one s)
  have hd : HasDerivAt (fun t ↦ shrinkFamily ε (s, t)) ((1 - w) * 1 + w * deriv shrinkRamp t) t :=
    ((hasDerivAt_id t).const_mul (1 - w)).add
      ((contDiff_shrinkRamp.differentiable (by simp) t).hasDerivAt.const_mul w)
  rw [hd.deriv]
  nlinarith [monotone_shrinkRamp.deriv_nonneg (x := t)]

private theorem strictMono_shrinkFamily (s : ℝ) : StrictMono fun t ↦ shrinkFamily ε (s, t) :=
  strictMono_of_deriv_pos (deriv_shrinkFamily_pos hε hε1 s)

private theorem surjective_shrinkFamily (s : ℝ) : Surjective fun t ↦ shrinkFamily ε (s, t) := by
  have hpos : 0 < 1 - (1 - ε) * Real.smoothTransition s := by
    nlinarith [Real.smoothTransition.le_one s, Real.smoothTransition.nonneg s]
  refine Continuous.surjective
    (contDiff_shrinkFamily.continuous.comp (continuous_const.prodMk continuous_id)) ?_ ?_
  · exact Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop (3 / 4)).mono
      fun t ht ↦ (shrinkFamily_of_ge s ht).symm)
  · exact (Filter.tendsto_id.const_mul_atBot hpos).congr'
      ((Filter.eventually_le_atBot (1 / 2)).mono fun t ht ↦ (shrinkFamily_of_le s ht).symm)

/-- Each slice of the shrinking profile maps `[0, 1)` into itself. -/
private theorem shrinkFamily_mem {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ shrinkFamily ε (s, t) ∧ shrinkFamily ε (s, t) < 1 := by
  have hm := strictMono_shrinkFamily hε hε1 s
  refine ⟨(shrinkFamily_zero_right (ε := ε) s).symm.trans_le (hm.monotone ht0), ?_⟩
  rcases le_or_gt (3 / 4) t with h | h
  · rw [shrinkFamily_of_ge s h]
    exact ht1
  · refine (hm h).trans_le ?_
    simp only [shrinkFamily_of_ge s le_rfl]
    norm_num

omit hε hε1 in
/-- The inverses of the slices of the shrinking profile. -/
private def shrinkFamilyInv (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  invFun (fun t ↦ shrinkFamily ε (q.1, t)) q.2

private theorem shrinkFamily_shrinkFamilyInv (s y : ℝ) :
    shrinkFamily ε (s, shrinkFamilyInv ε (s, y)) = y :=
  rightInverse_invFun (surjective_shrinkFamily hε hε1 s) y

private theorem shrinkFamilyInv_shrinkFamily (s t : ℝ) :
    shrinkFamilyInv ε (s, shrinkFamily ε (s, t)) = t :=
  leftInverse_invFun (strictMono_shrinkFamily hε hε1 s).injective t

/-- The inverses of the slices are jointly smooth. -/
private theorem contDiff_shrinkFamilyInv : ContDiff ℝ ∞ (shrinkFamilyInv ε) := by
  have h := (contDiff_shrinkFamily (ε := ε)).contDiffOn
    (s := univ ×ˢ univ) |>.parametric_invFun_of_injective_fderiv isOpen_univ
      (by simp) (fun s _ ↦ ⟨(strictMono_shrinkFamily hε hε1 s).injective,
        surjective_shrinkFamily hε hε1 s⟩)
      (fun s _ t u v huv ↦ by
        have hpos := deriv_shrinkFamily_pos hε hε1 s t
        have hd := (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
        rw [hd.hasFDerivAt.fderiv] at huv
        simpa [hpos.ne'] using huv) rfl
  rwa [univ_prod_univ, contDiffOn_univ] at h

/-- The inverse slices map `[0, 1)` into itself. -/
private theorem shrinkFamilyInv_mem {s y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ shrinkFamilyInv ε (s, y) ∧ shrinkFamilyInv ε (s, y) < 1 := by
  have hm := strictMono_shrinkFamily hε hε1 s
  have hy := shrinkFamily_shrinkFamilyInv hε hε1 s y
  constructor
  · by_contra h
    have := hm (not_le.1 h)
    simp only [hy, shrinkFamily_zero_right] at this
    linarith
  · by_contra h
    have := hm.monotone (not_lt.1 h)
    simp only [hy, shrinkFamily_of_ge s (show (3 / 4 : ℝ) ≤ 1 by norm_num)] at this
    linarith

end ShrinkFamily

section ShrinkDiffeotopy

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {k : WithTop ℕ∞}

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **Shrinking the depth by a diffeotopy.** For `0 < ε ≤ 1` there is a diffeotopy of
`B × [0, 1)` which moves each point along its depth segment, fixes the zero slice and every point
of depth at least `3 / 4`, and whose final map multiplies the depth by `ε` up to depth `1 / 2`. -/
theorem exists_diffeotopy_final_apply_eq_normalIioOpensScale (hk : k ≤ ∞) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1),
      (∀ t p, (Λ (t, p)).1 = p.1) ∧
      (∀ t x, Λ (t, (x, normalIioOpensZero one_pos)) = (x, normalIioOpensZero one_pos)) ∧
      (∀ t p, 3 / 4 ≤ (p.2 : EuclideanHalfSpace 1).val 0 → Λ (t, p) = p) ∧
      ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 →
        Λ.final p = (p.1, normalIioOpensScale hε hε1 p.2) := by
  obtain ⟨Λ, hΛ⟩ := exists_diffeotopy_depth (B := B) (I := I) (k := k)
    (f := fun q ↦ shrinkFamily ε (q.1.1, q.2)) (g := fun q ↦ shrinkFamilyInv ε (q.1.1, q.2))
    ((contDiff_shrinkFamily.of_le hk).contMDiff.comp
      (contMDiff_fst.fst.prodMk_space contMDiff_snd))
    (((contDiff_shrinkFamilyInv hε hε1).of_le hk).contMDiff.comp
      (contMDiff_fst.fst.prodMk_space contMDiff_snd))
    (fun _ _ _ ht ↦ shrinkFamily_mem hε hε1 ht.1 ht.2)
    (fun _ _ _ ht ↦ shrinkFamilyInv_mem hε hε1 ht.1 ht.2)
    (fun s _ ↦ ⟨fun t _ ↦ shrinkFamilyInv_shrinkFamily hε hε1 s t,
      fun t _ ↦ shrinkFamily_shrinkFamilyInv hε hε1 s t⟩)
    (fun _ t _ ↦ shrinkFamily_of_nonpos le_rfl t)
  refine ⟨Λ, fun t p ↦ (hΛ t p).1, fun t x ↦ Prod.ext (hΛ t _).1 (normalIioOpens_ext ?_),
    fun t p hp ↦ Prod.ext (hΛ t p).1 (normalIioOpens_ext ?_),
    fun p hp ↦ Prod.ext ((congrArg Prod.fst (Λ.final_apply p)).trans (hΛ 1 p).1)
      (normalIioOpens_ext ?_)⟩
  · rw [(hΛ t _).2]
    simp [shrinkFamily_zero_right]
  · rw [(hΛ t p).2, shrinkFamily_of_ge _ hp]
  · rw [Diffeotopy.final_apply, (hΛ 1 p).2, Set.Icc.coe_one, shrinkFamily_of_one_le le_rfl hp.le,
      normalCoord_normalIioOpensScale]

end ShrinkDiffeotopy

end EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (c : SmoothCollar n k M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **Extending a motion of the cylinder along a collar.** Let `c` be a collar whose part of depth
at most `a` is closed in `M`; for `a < 1` this holds if `M` is Hausdorff with compact boundary
(`TauCeti.SmoothCollar.isClosed_image_depth_le`). A diffeotopy of `∂M × [0, 1)` which fixes the zero
slice and the points of depth at least `a` extends along `c` to a diffeotopy of `M` fixing the
boundary and every point outside the part of the collar of depth at most `a`. -/
theorem exists_diffeotopy_extend
    (Λ : Diffeotopy ((𝓡 n).prod (𝓡∂ 1)) k (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1))
    (hΛ₀ : ∀ t x, Λ (t, (x, normalIioOpensZero one_pos)) = (x, normalIioOpensZero one_pos))
    {a : ℝ} (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ a}))
    (hΛ : ∀ t p, a ≤ (p.2 : EuclideanHalfSpace 1).val 0 → Λ (t, p) = p) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M, (∀ t p, Φ (t, c p) = c (Λ (t, p))) ∧
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      ∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ a}, Φ (t, y) = y := by
  obtain ⟨Φ, hΦc, hΦK⟩ := Diffeotopy.exists_extend_of_isClosed c.isLocalDiffeomorph
    c.isOpenEmbedding Λ hc fun t p hp ↦ hΛ t p (not_le.1 hp).le
  refine ⟨Φ, hΦc, fun t x hx ↦ ?_, hΦK⟩
  simpa only [hΛ₀, c.apply_zero] using hΦc t (⟨x, hx⟩, normalIioOpensZero one_pos)

/-- **A collar and its shrinking are diffeotopic relative to the boundary.** Let `c` be a `C^k`
collar, `k ≤ ∞`, whose part of depth at most `3 / 4` is closed in `M`, and `0 < ε ≤ 1`. If `M` is
Hausdorff with compact boundary, every collar has this property. There is a `C^k`
diffeotopy of `M` which moves each point of the collar along its collar segment, fixes the
boundary pointwise and every point outside the part `c (∂M × [0, 3 / 4])` of the collar at all
times, and whose final diffeomorphism carries `c` to the shrunk collar `c.shrink hε hε1` on
`∂M × [0, 1 / 2)`. -/
theorem exists_diffeotopy_final_apply_eq_shrink
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) (hk : k ≤ ∞) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t p, ∃ s, Φ (t, c p) = c (p.1, s)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 → Φ.final (c p) = c.shrink hε hε1 p := by
  obtain ⟨Λ, hΛ₁, hΛ₀, hΛfix, hΛfinal⟩ :=
    exists_diffeotopy_final_apply_eq_normalIioOpensScale (B := ↥((𝓡∂ (n + 1)).boundary M))
      (I := 𝓡 n) hε hε1 hk
  obtain ⟨Φ, hΦc, hΦb, hΦK⟩ := c.exists_diffeotopy_extend Λ hΛ₀ hc hΛfix
  refine ⟨Φ, fun t p ↦ ⟨(Λ (t, p)).2, ?_⟩, hΦb, hΦK, fun p hp ↦ ?_⟩
  · rw [hΦc, ← hΛ₁ t p]
  · rw [Diffeotopy.final_apply, hΦc, ← Diffeotopy.final_apply, hΛfinal p hp, shrink_apply]

end SmoothCollar

end TauCeti
