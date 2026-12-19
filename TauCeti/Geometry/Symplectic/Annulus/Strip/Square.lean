/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Group
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Manifold.Instances.Icc.Boundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Algebra.Order.Round
import TauCeti.Analysis.Calculus.ContDiff.Prod
public import TauCeti.Geometry.Symplectic.Annulus.Segment.Normalization

/-!
# Diffeomorphisms of the unit square and deck-equivariant maps of the strip

The closed strip `ℝ × [0, 1]` covers the closed annulus `(ℝ / ℤ) × [0, 1]` under the deck
translation `(x, y) ↦ (x + 1, y)`, and the unit square `[0, 1] × [0, 1]`, a manifold with
corners, is a fundamental domain. This file passes between the `C^n` diffeomorphisms of the
square equal to the identity near its boundary, the group
`Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval))`
of Smale's theorem, and the deck-equivariant maps of the plane.

* **Periodic extension.** A self-map `f` of the square extends to the plane by
  `TauCeti.stripExtension f z = z + (f w - w)`, where `w` is the point of the square nearest to
  `(fract z₁, z₂)`. When `f` fixes the boundary of the square pointwise, this map commutes with
  the deck translations (`TauCeti.stripExtension_add_int`), agrees with `f` on the square
  (`TauCeti.stripExtension_apply_coe`), is the identity off the open strip `ℝ × (0, 1)`
  (`TauCeti.stripExtension_apply_of_snd_notMem`), and turns composition into composition
  (`TauCeti.stripExtension_comp`). When `f` is moreover `C^n` and equal to the identity near the
  boundary, the extension is `C^n` (`TauCeti.contDiff_stripExtension`), also jointly in a parameter
  for a family equal to the identity near the boundary uniformly in the parameter
  (`TauCeti.contMDiff_stripExtension`). So the periodic extension is a group homomorphism from
  the diffeomorphisms of the square equal to the identity near the boundary to the
  diffeomorphisms of the plane (`TauCeti.stripExtensionHom`).
* **Restriction.** Conversely, a `C^n` map `h` of the plane (`1 ≤ n`) mapping the square
  bijectively onto itself, equal to the identity on the square near its boundary and with
  invertible differential in the open square, restricts to a `C^n` diffeomorphism of the square
  equal to the identity near its boundary
  (`TauCeti.exists_mem_nhdsFixingSubgroup_coe_apply_eq`). The inverse is smooth at the points
  of the square near its boundary because it is the identity there, and at the other points by
  the inverse function theorem. If `h` also commutes with the deck translations, it is the
  periodic extension of this diffeomorphism on the whole strip
  (`TauCeti.exists_mem_nhdsFixingSubgroup_eqOn_stripExtension`).

The normalizations of a diffeomorphism of the strip fixing both boundary lines and the segment
`{0} × [0, 1]` (`TauCeti.exists_isotopy_eq_self_near_strip_collars_and_segments`) end at a map
of this last kind. So such a diffeomorphism is isotopic, through deck-equivariant diffeomorphisms
of the strip fixing both boundary lines, to the periodic extension of a diffeomorphism of the
square equal to the identity near its boundary
(`TauCeti.exists_isotopy_eqOn_stripExtension`). This is the form to which Smale's theorem, that
these diffeomorphisms of the square form a contractible space, applies, and the periodic extension
carries the resulting isotopy of the square back to deck-equivariant maps of the strip.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  Theorem B.
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
-/

public section

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace TauCeti

/-! ### The square in the plane -/

/-- The inclusion of the unit square into the plane. -/
private def sqToPlane (p : unitInterval × unitInterval) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- The nearest point projection of the plane onto the unit square. -/
private def sqProj (z : ℝ × ℝ) : unitInterval × unitInterval :=
  (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)

private theorem sqToPlane_apply (p : unitInterval × unitInterval) :
    sqToPlane p = ((p.1 : ℝ), (p.2 : ℝ)) :=
  rfl

private theorem sqToPlane_mem (p : unitInterval × unitInterval) :
    sqToPlane p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨p.1.property, p.2.property⟩

private theorem sqProj_sqToPlane (p : unitInterval × unitInterval) : sqProj (sqToPlane p) = p :=
  Prod.ext (projIcc_val zero_le_one _) (projIcc_val zero_le_one _)

private theorem sqToPlane_sqProj {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    sqToPlane (sqProj z) = z :=
  Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.1))
    (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.2))

private theorem continuous_sqProj : Continuous sqProj :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

private theorem contMDiff_sqToPlane {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) n sqToPlane :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

private theorem contMDiffOn_sqProj {n : WithTop ℕ∞} :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) n sqProj (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hz.1).prodMk
    (contMDiffOn_projIcc.comp (contDiff_snd.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hz.2)

/-- A point of the plane off the open square projects to the boundary of the square. -/
private theorem sqProj_mem_boundary {z : ℝ × ℝ} (hz : z ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    sqProj z ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval) := by
  rw [mem_boundary_Icc_prod_iff]
  simp only [mem_prod, mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with (h | h) | h | h <;>
    simp [sqProj, projIcc_of_le_left, projIcc_of_right_le, h]

/-! ### The displacement of a self-map of the square -/

/-- The displacement `w ↦ f w - w` of a self-map `f` of the unit square, read on the plane through
the nearest point projection. -/
private def sqDisp (f : unitInterval × unitInterval → unitInterval × unitInterval) (w : ℝ × ℝ) :
    ℝ × ℝ :=
  sqToPlane (f (sqProj w)) - sqToPlane (sqProj w)

variable {f g : unitInterval × unitInterval → unitInterval × unitInterval}

/-- The displacement of a map fixing the boundary of the square vanishes off the open square. -/
private theorem sqDisp_eq_zero
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    {w : ℝ × ℝ} (hw : w ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : sqDisp f w = 0 := by
  rw [sqDisp, hf _ (sqProj_mem_boundary hw), sub_self]

/-- Near a point with first coordinate in `(k - 1, k + 1)`, the displacement read through the
fractional part of the first coordinate is the sum of two translates of the displacement. -/
private theorem sqDisp_fract_eq
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    {z : ℝ × ℝ} {k : ℤ} (hz : z.1 ∈ Ioo ((k : ℝ) - 1) (k + 1)) :
    sqDisp f (Int.fract z.1, z.2) =
      sqDisp f (z - ((k : ℝ), 0)) + sqDisp f (z - ((k : ℝ) - 1, 0)) := by
  rcases le_or_gt (k : ℝ) z.1 with hk | hk
  · have hfl : ⌊z.1⌋ = k := Int.floor_eq_iff.2 ⟨hk, hz.2⟩
    have h₂ : sqDisp f (z - ((k : ℝ) - 1, 0)) = 0 :=
      sqDisp_eq_zero hf fun h ↦ by
        have h' := h.1.2
        rw [Prod.fst_sub] at h'
        linarith
    rw [h₂, add_zero, ← Int.self_sub_floor, hfl]
    congr 1
    ext <;> simp
  · have hfl : ⌊z.1⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hz.1], by push_cast; linarith⟩
    have h₁ : sqDisp f (z - ((k : ℝ), 0)) = 0 :=
      sqDisp_eq_zero hf fun h ↦ by
        have h' := h.1.1
        rw [Prod.fst_sub] at h'
        linarith
    rw [h₁, zero_add, ← Int.self_sub_floor, hfl]
    congr 1
    ext <;> simp

/-! ### The periodic extension -/

/-- **The periodic extension of a self-map of the unit square to the plane.** For a self-map `f`
of `[0, 1] × [0, 1]`, the map `z ↦ z + (f w - w)`, where `w` is the point of the square nearest to
`(fract z₁, z₂)`. When `f` fixes the boundary of the square pointwise it agrees with `f` on the
square (`TauCeti.stripExtension_apply_coe`), commutes with the deck translations
`(x, y) ↦ (x + k, y)` (`TauCeti.stripExtension_add_int`) and is the identity off the open strip
(`TauCeti.stripExtension_apply_of_snd_notMem`). -/
def stripExtension (f : unitInterval × unitInterval → unitInterval × unitInterval) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  z + sqDisp f (Int.fract z.1, z.2)

/-- The periodic extension commutes with the deck translations. -/
theorem stripExtension_add_int (f : unitInterval × unitInterval → unitInterval × unitInterval)
    (z : ℝ × ℝ) (k : ℤ) :
    stripExtension f (z + ((k : ℝ), 0)) = stripExtension f z + ((k : ℝ), 0) := by
  simp only [stripExtension, Prod.fst_add, Int.fract_add_intCast, Prod.snd_add, add_zero]
  abel

/-- The periodic extension of a map fixing the boundary of the square agrees with it on the
square. -/
theorem stripExtension_apply_coe
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    (p : unitInterval × unitInterval) :
    stripExtension f ((p.1 : ℝ), (p.2 : ℝ)) = (((f p).1 : ℝ), ((f p).2 : ℝ)) := by
  rcases p.1.property.2.lt_or_eq with h1 | h1
  · have hfr : Int.fract (p.1 : ℝ) = p.1 := Int.fract_eq_self.2 ⟨p.1.property.1, h1⟩
    rw [stripExtension, hfr, ← sqToPlane_apply, ← sqToPlane_apply, sqDisp, sqProj_sqToPlane]
    abel
  · -- On the right side of the square `fract` jumps to `0`, where the displacement vanishes.
    have hp : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval) :=
      (mem_boundary_Icc_prod_iff p).2 (Or.inr (Or.inl h1))
    have h0 : sqDisp f (Int.fract (p.1 : ℝ), (p.2 : ℝ)) = 0 :=
      sqDisp_eq_zero hf fun h ↦ by simp [h1] at h
    rw [stripExtension, h0, add_zero, hf p hp]

/-- The periodic extension of a map fixing the boundary of the square is the identity off the
open strip `ℝ × (0, 1)`. -/
theorem stripExtension_apply_of_snd_notMem
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    {z : ℝ × ℝ} (hz : z.2 ∉ Ioo (0 : ℝ) 1) : stripExtension f z = z := by
  rw [stripExtension, sqDisp_eq_zero (w := (Int.fract z.1, z.2)) hf fun h ↦ hz h.2, add_zero]

/-- The periodic extension of the identity is the identity. -/
@[simp]
theorem stripExtension_id : stripExtension id = id := by
  ext1 z
  simp [stripExtension, sqDisp]

/-- A point of the plane is the translate of a point of `[0, 1) × ℝ` by an integer. -/
private theorem eq_fract_add_floor (z : ℝ × ℝ) : z = (Int.fract z.1, z.2) + ((⌊z.1⌋ : ℝ), 0) :=
  Prod.ext (Int.fract_add_floor z.1).symm (add_zero z.2).symm

/-- On the strip, the periodic extension of a map fixing the boundary of the square is
determined by its values on the square: a deck-equivariant map agreeing with it on the square
agrees with it on the strip. -/
private theorem eqOn_stripExtension
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    {h : ℝ × ℝ → ℝ × ℝ} (hper : ∀ (z : ℝ × ℝ) (k : ℤ), h (z + ((k : ℝ), 0)) = h z + ((k : ℝ), 0))
    (hsq : ∀ p : unitInterval × unitInterval,
      h ((p.1 : ℝ), (p.2 : ℝ)) = (((f p).1 : ℝ), ((f p).2 : ℝ))) :
    EqOn h (stripExtension f) (univ ×ˢ Icc 0 1) := by
  intro z hz
  have hw : (Int.fract z.1, z.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz.2⟩
  rw [eq_fract_add_floor z, hper, stripExtension_add_int, ← sqToPlane_sqProj hw]
  exact congrArg (· + _) ((hsq _).trans (stripExtension_apply_coe hf _).symm)

/-- **The periodic extension turns composition into composition**, for maps fixing the boundary
of the square. -/
theorem stripExtension_comp
    (hf : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f p = p)
    (hg : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), g p = p) :
    stripExtension (f ∘ g) = stripExtension f ∘ stripExtension g := by
  ext1 z
  rw [eq_fract_add_floor z, comp_apply, stripExtension_add_int, stripExtension_add_int,
    stripExtension_add_int]
  congr 1
  by_cases hz : z.2 ∈ Icc (0 : ℝ) 1
  · have hw : (Int.fract z.1, z.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz⟩
    rw [← sqToPlane_sqProj hw, sqToPlane_apply, stripExtension_apply_coe hg,
      stripExtension_apply_coe hf, stripExtension_apply_coe fun p hp ↦ by
        rw [comp_apply, hg p hp, hf p hp], comp_apply]
  · have hz' : (Int.fract z.1, z.2).2 ∉ Ioo (0 : ℝ) 1 := fun h ↦ hz (Ioo_subset_Icc_self h)
    rw [stripExtension_apply_of_snd_notMem hg hz', stripExtension_apply_of_snd_notMem hf hz',
      stripExtension_apply_of_snd_notMem (fun p hp ↦ by rw [comp_apply, hg p hp, hf p hp]) hz']

/-! ### Smoothness of the periodic extension -/

section Smooth

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {n : WithTop ℕ∞} {F : P → unitInterval × unitInterval → unitInterval × unitInterval}

/-- The displacement of a smooth family of self-maps of the square, equal to the identity near the
boundary uniformly in the parameter, is smooth on the plane. -/
private theorem contMDiff_sqDisp
    (hF : ContMDiff (J.prod ((𝓡∂ 1).prod (𝓡∂ 1))) ((𝓡∂ 1).prod (𝓡∂ 1)) n (uncurry F))
    (hFb : ∀ᶠ q in 𝓝ˢ (univ ×ˢ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)),
      F q.1 q.2 = q.2) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) n fun q : P × (ℝ × ℝ) ↦ sqDisp (F q.1) q.2 := by
  rintro ⟨q, w⟩
  by_cases hw : w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · -- Inside the open square the displacement is a smooth map read through the projection.
    have hproj : ContMDiffOn (J.prod 𝓘(ℝ, ℝ × ℝ)) (J.prod ((𝓡∂ 1).prod (𝓡∂ 1))) n
        (fun q : P × (ℝ × ℝ) ↦ (q.1, sqProj q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      contMDiffOn_fst.prodMk (contMDiffOn_sqProj.comp contMDiffOn_snd fun _ hq ↦ hq.2)
    have hon : ContMDiffOn (J.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) n
        (fun q : P × (ℝ × ℝ) ↦ sqDisp (F q.1) q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      ((contMDiff_sqToPlane.comp hF).comp_contMDiffOn hproj).sub
        (contMDiff_sqToPlane.comp_contMDiffOn
          (contMDiffOn_sqProj.comp contMDiffOn_snd fun _ hq ↦ hq.2))
    exact hon.contMDiffAt (prod_mem_nhds univ_mem (prod_mem_nhds
      (Icc_mem_nhds hw.1.1 hw.1.2) (Icc_mem_nhds hw.2.1 hw.2.2)))
  · -- Off the open square the family is the identity nearby, so the displacement vanishes.
    refine contMDiffAt_const (c := (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
    have hc : Continuous fun q : P × (ℝ × ℝ) ↦ (q.1, sqProj q.2) :=
      continuous_fst.prodMk (continuous_sqProj.comp continuous_snd)
    filter_upwards [(hc.tendsto (q, w)).eventually
      (hFb.filter_mono (nhds_le_nhdsSet (show (q, sqProj w) ∈ univ ×ˢ
        ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval) from
          ⟨mem_univ q, sqProj_mem_boundary hw⟩)))] with q' hq'
    simp only [sqDisp, hq', sub_self]

/-- **The periodic extension of a smooth family is smooth.** For a family `F` of self-maps of the
unit square, jointly `C^n` in the parameter and the point and equal to the identity on a
neighbourhood of `P × ∂([0, 1]²)`, the periodic extensions `(q, z) ↦ stripExtension (F q) z` are
jointly `C^n`. -/
theorem contMDiff_stripExtension
    (hF : ContMDiff (J.prod ((𝓡∂ 1).prod (𝓡∂ 1))) ((𝓡∂ 1).prod (𝓡∂ 1)) n (uncurry F))
    (hFb : ∀ᶠ q in 𝓝ˢ (univ ×ˢ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)),
      F q.1 q.2 = q.2) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) n
      fun q : P × (ℝ × ℝ) ↦ stripExtension (F q.1) q.2 := by
  have hfix (q : P) (p) (hp : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) :
      F q p = p :=
    hFb.self_of_nhdsSet (q, p) ⟨mem_univ q, hp⟩
  have hD := contMDiff_sqDisp hF hFb
  rintro ⟨q₀, z₀⟩
  -- Near `z₀`, the fractional part is `z₁ - ⌊z₀₁⌋` or `z₁ - ⌊z₀₁⌋ + 1`, and off the open square
  -- the displacement vanishes, so the extension is a sum of two translates of the displacement.
  set k : ℤ := ⌊z₀.1⌋
  have hz₀ : z₀.1 ∈ Ioo ((k : ℝ) - 1) (k + 1) :=
    ⟨by linarith [Int.floor_le z₀.1], Int.lt_floor_add_one z₀.1⟩
  have hev : (fun q : P × (ℝ × ℝ) ↦ stripExtension (F q.1) q.2) =ᶠ[𝓝 (q₀, z₀)]
      fun q ↦ q.2 + (sqDisp (F q.1) (q.2 - ((k : ℝ), 0)) +
        sqDisp (F q.1) (q.2 - ((k : ℝ) - 1, 0))) := by
    filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds hz₀]
      with q hq
    rw [stripExtension, sqDisp_fract_eq (hfix q.1) hq]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hshift (c : ℝ × ℝ) : ContMDiff (J.prod 𝓘(ℝ, ℝ × ℝ)) (J.prod 𝓘(ℝ, ℝ × ℝ)) n
      fun q : P × (ℝ × ℝ) ↦ (q.1, q.2 - c) :=
    contMDiff_fst.prodMk ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
  exact (contMDiff_snd.add ((hD.comp (hshift _)).add (hD.comp (hshift _)))).contMDiffAt

/-- **The periodic extension of a diffeomorphism equal to the identity near the boundary is
smooth.** For a `C^n` self-map `f` of the unit square equal to the identity near its boundary,
the periodic extension `TauCeti.stripExtension f` is a `C^n` map of the plane. -/
theorem contDiff_stripExtension {f : unitInterval × unitInterval → unitInterval × unitInterval}
    (hf : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n f)
    (hfb : ∀ᶠ p in 𝓝ˢ (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)), f p = p) :
    ContDiff ℝ n (stripExtension f) := by
  have hF := contMDiff_stripExtension (J := 𝓘(ℝ, ℝ)) (F := fun _ : ℝ ↦ f)
    (hf.comp contMDiff_snd)
    ((continuous_snd.tendsto_nhdsSet (s := univ ×ˢ
      ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) fun _ hq ↦ hq.2).eventually hfb)
  exact contMDiff_iff_contDiff.1
    (hF.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id))

end Smooth

/-! ### Diffeomorphisms -/

section Diffeomorph

variable (n : WithTop ℕ∞)

/-- **The periodic extension as a homomorphism of diffeomorphism groups.** It sends a `C^n`
diffeomorphism `f` of the unit square equal to the identity near the boundary to the `C^n`
diffeomorphism `TauCeti.stripExtension f` of the plane, whose inverse is the periodic extension of
`f⁻¹`. -/
def stripExtensionHom :
    Diffeomorph.nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n)
        (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) →*
      ((ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) where
  toFun f :=
    have hfix (f : Diffeomorph.nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n)
        (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval))) :
        ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval), f.val p = p :=
      Diffeomorph.mem_fixingSubgroup_iff.1
        (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ f.property)
    { toFun := stripExtension f.val
      invFun := stripExtension (f⁻¹).val
      left_inv z := by
        have hid : ⇑(f⁻¹).val ∘ ⇑f.val = id := funext fun p ↦ by
          simp
        rw [← comp_apply (f := stripExtension (f⁻¹).val), ← stripExtension_comp (hfix _) (hfix _),
          hid, stripExtension_id, id]
      right_inv z := by
        have hid : ⇑f.val ∘ ⇑(f⁻¹).val = id := funext fun p ↦ by
          simp
        rw [← comp_apply (f := stripExtension f.val), ← stripExtension_comp (hfix _) (hfix _),
          hid, stripExtension_id, id]
      contMDiff_toFun := (contDiff_stripExtension f.val.contMDiff
        (Diffeomorph.mem_nhdsFixingSubgroup_iff.1 f.property)).contMDiff
      contMDiff_invFun := (contDiff_stripExtension (f⁻¹).val.contMDiff
        (Diffeomorph.mem_nhdsFixingSubgroup_iff.1 (f⁻¹).property)).contMDiff }
  map_one' := Diffeomorph.ext fun z ↦ congrFun stripExtension_id z
  map_mul' f g := Diffeomorph.ext fun z ↦ congrFun (stripExtension_comp
    (Diffeomorph.mem_fixingSubgroup_iff.1
      (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ f.property))
    (Diffeomorph.mem_fixingSubgroup_iff.1
      (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ g.property))) z

/-- The diffeomorphism `TauCeti.stripExtensionHom n f` of the plane is the periodic extension of
`f`. -/
@[simp]
theorem coe_stripExtensionHom
    (f : Diffeomorph.nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n)
      (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval))) :
    ⇑(stripExtensionHom n f) = stripExtension f.val :=
  (rfl)

end Diffeomorph

/-! ### Restriction to the square -/

section Restriction

variable {n : WithTop ℕ∞}

/-- The inverse on the unit square of a `C^n` map `h` of the plane mapping the square bijectively
onto itself, with invertible differential in the open square and equal to the identity on the
square within `δ` of its boundary, is `C^n` on the square. -/
private theorem contDiffOn_invFunOn_unitSquare (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ n h)
    (hbij : BijOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinv : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {δ : ℝ}
    (hδ : 0 < δ) (hfix : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      p.1 < δ ∨ 1 - δ < p.1 ∨ p.2 < δ ∨ 1 - δ < p.2 → h p = p) :
    ContDiffOn ℝ n (invFunOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set U : Set (ℝ × ℝ) := {w | w.1 < δ ∨ 1 - δ < w.1 ∨ w.2 < δ ∨ 1 - δ < w.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union
        ((isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)))
  set g := invFunOn h S
  have hgS : MapsTo g S S := hbij.surjOn.mapsTo_invFunOn
  have hhg (q : ℝ × ℝ) (hq : q ∈ S) : h (g q) = q := hbij.surjOn.rightInvOn_invFunOn hq
  have hg_eq (q p : ℝ × ℝ) (hp : p ∈ S) (hpq : h p = q) : g q = p :=
    hpq ▸ hbij.injOn.leftInvOn_invFunOn hp
  intro q hq
  by_cases hpU : g q ∈ U
  · -- Near the boundary of the square, `h` and hence its inverse are the identity.
    have hqp : g q = q := by rw [← hfix _ (hgS hq) hpU, hhg q hq]
    have hev : g =ᶠ[𝓝[S] q] id := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds (hqp ▸ hpU))]
        with w hwS hwU
      exact hg_eq w w hwS (hfix w hwS hwU)
    exact contDiffWithinAt_id.congr_of_eventuallyEq hev hqp
  · -- Elsewhere the preimage lies in the open square, and the inverse function theorem applies.
    simp only [U, mem_ofPred_eq, not_or, not_lt] at hpU
    have hpI : g q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨e, he⟩ := hinv _ hpI
    have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    have hd : HasFDerivAt h (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (g q) :=
      he ▸ ((hh.differentiable hn0).differentiableAt).hasFDerivAt
    have hs := hh.contDiffAt.hasStrictFDerivAt hd hn0
    set φ := hs.toOpenPartialHomeomorph h
    have hφ : ⇑φ = h := hs.toOpenPartialHomeomorph_coe
    have htgt : q ∈ φ.target := hhg q hq ▸ hs.image_mem_toOpenPartialHomeomorph_target
    have hφq : φ.symm q = g q := by
      conv_lhs => rw [← hhg q hq, ← hφ]
      exact φ.left_inv hs.mem_toOpenPartialHomeomorph_source
    have hcd : ContDiffAt ℝ n φ.symm q :=
      φ.contDiffAt_symm htgt (by rw [hφ, hφq]; exact hd) (by rw [hφ, hφq]; exact hh.contDiffAt)
    have hev : g =ᶠ[𝓝 q] φ.symm := by
      filter_upwards [φ.open_target.mem_nhds htgt, (φ.continuousAt_symm htgt).preimage_mem_nhds
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hφq ▸ hpI))] with w hw hwI
      refine hg_eq w _ ⟨Ioo_subset_Icc_self hwI.1, Ioo_subset_Icc_self hwI.2⟩ ?_
      rw [← hφ]
      exact φ.right_inv hw
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Restriction of a map of the plane to a diffeomorphism of the unit square.** Let `h` be a
`C^n` map of the plane, `1 ≤ n`, mapping the unit square `[0, 1] × [0, 1]` bijectively onto
itself, with invertible differential at the points of the open square, and equal to the identity
at the points of the square within `δ > 0` of its boundary. Then `h` restricts to a `C^n`
diffeomorphism of the square, a manifold with corners, equal to the identity near its
boundary. -/
theorem exists_mem_nhdsFixingSubgroup_coe_apply_eq (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ n h)
    (hbij : BijOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinv : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {δ : ℝ}
    (hδ : 0 < δ) (hfix : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      p.1 < δ ∨ 1 - δ < p.1 ∨ p.2 < δ ∨ 1 - δ < p.2 → h p = p) :
    ∃ f : (unitInterval × unitInterval) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (unitInterval × unitInterval),
      f ∈ Diffeomorph.nhdsFixingSubgroup
          (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) ∧
        ∀ p, (((f p).1 : ℝ), ((f p).2 : ℝ)) = h ((p.1 : ℝ), (p.2 : ℝ)) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set U : Set (ℝ × ℝ) := {w | w.1 < δ ∨ 1 - δ < w.1 ∨ w.2 < δ ∨ 1 - δ < w.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union
        ((isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)))
  set g := invFunOn h S
  have hgS : MapsTo g S S := hbij.surjOn.mapsTo_invFunOn
  have hhg (q : ℝ × ℝ) (hq : q ∈ S) : h (g q) = q := hbij.surjOn.rightInvOn_invFunOn hq
  have hg_eq (q p : ℝ × ℝ) (hp : p ∈ S) (hpq : h p = q) : g q = p :=
    hpq ▸ hbij.injOn.leftInvOn_invFunOn hp
  have hg : ContDiffOn ℝ n g S := contDiffOn_invFunOn_unitSquare hn hh hbij hinv hδ hfix
  refine ⟨{ toFun := fun p ↦ sqProj (h (sqToPlane p))
            invFun := fun q ↦ sqProj (g (sqToPlane q))
            left_inv := fun p ↦ by
              simp only
              rw [sqToPlane_sqProj (hbij.mapsTo (sqToPlane_mem p)),
                hg_eq _ _ (sqToPlane_mem p) rfl, sqProj_sqToPlane]
            right_inv := fun q ↦ by
              simp only
              rw [sqToPlane_sqProj (hgS (sqToPlane_mem q)), hhg _ (sqToPlane_mem q),
                sqProj_sqToPlane]
            contMDiff_toFun := contMDiffOn_sqProj.comp_contMDiff
              (hh.contMDiff.comp contMDiff_sqToPlane) fun p ↦ hbij.mapsTo (sqToPlane_mem p)
            contMDiff_invFun := contMDiffOn_sqProj.comp_contMDiff
              (hg.contMDiffOn.comp_contMDiff contMDiff_sqToPlane sqToPlane_mem)
              fun q ↦ hgS (sqToPlane_mem q) }, ?_,
    fun p ↦ sqToPlane_sqProj (hbij.mapsTo (sqToPlane_mem p))⟩
  -- The points of the square near its boundary form an open set on which the restriction is the
  -- identity.
  rw [Diffeomorph.mem_nhdsFixingSubgroup_iff]
  have hV : IsOpen (sqToPlane ⁻¹' U) := hU.preimage (contMDiff_sqToPlane (n := 0)).continuous
  refine mem_of_superset (hV.mem_nhdsSet.2 fun p hp ↦ ?_) fun p hp ↦ ?_
  · rcases (mem_boundary_Icc_prod_iff p).1 hp with h' | h' | h' | h' <;>
      simp [sqToPlane, U, h', hδ]
  · -- By construction the restriction is `p ↦ sqProj (h (sqToPlane p))`.
    change sqProj (h (sqToPlane p)) = p
    rw [hfix _ (sqToPlane_mem p) hp, sqProj_sqToPlane]

/-- **A deck-equivariant map of the strip equal to the identity near the boundary of the square is
a periodic extension.** Let `h` be a `C^n` map of the plane, `1 ≤ n`, commuting with the deck
translations `(x, y) ↦ (x + k, y)`, mapping the unit square bijectively onto itself, with
invertible differential at the points of the open square, and equal to the identity at the points
`(x, y)` of the strip with `y ≤ δ`, `1 - δ ≤ y` or `|x - round x| ≤ δ`, for some `δ > 0`. Then `h`
is, on the strip, the periodic extension of a `C^n` diffeomorphism of the square equal to the
identity near its boundary. -/
theorem exists_mem_nhdsFixingSubgroup_eqOn_stripExtension (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ n h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hbij : BijOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinv : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {δ : ℝ}
    (hδ : 0 < δ) (hfix : ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)),
      p.2 ≤ δ ∨ 1 - δ ≤ p.2 ∨ |p.1 - round p.1| ≤ δ → h p = p) :
    ∃ f : (unitInterval × unitInterval) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (unitInterval × unitInterval),
      f ∈ Diffeomorph.nhdsFixingSubgroup
          (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) ∧
        EqOn h (stripExtension f) (univ ×ˢ Icc 0 1) := by
  obtain ⟨f, hf, hfh⟩ := exists_mem_nhdsFixingSubgroup_coe_apply_eq hn hh hbij hinv hδ
    fun p hp hb ↦ hfix p ⟨mem_univ _, hp.2⟩ <| by
      -- Near the vertical sides, `|x - round x|` is at most the distance to `0` or to `1`.
      rcases hb with hb | hb | hb | hb
      · refine Or.inr (Or.inr ((round_le p.1 0).trans ?_))
        rw [Int.cast_zero, sub_zero, abs_of_nonneg hp.1.1]
        exact hb.le
      · refine Or.inr (Or.inr ((round_le p.1 1).trans ?_))
        rw [Int.cast_one, abs_of_nonpos (by linarith [hp.1.2])]
        linarith
      · exact Or.inl hb.le
      · exact Or.inr (Or.inl hb.le)
  exact ⟨f, hf, eqOn_stripExtension (Diffeomorph.mem_fixingSubgroup_iff.1
    (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf)) hper fun p ↦ (hfh p).symm⟩

end Restriction

/-- **A diffeomorphism of the strip fixing both boundary lines and a segment is isotopic to a
periodic extension.** Let `h` be a `C^(n+2)` map of the plane, `1 ≤ n`, commuting with the deck
translations, fixing both boundary lines of the strip `ℝ × [0, 1]` and the segment `{0} × [0, 1]`
pointwise, mapping the strip injectively into itself with invertible differential there: the lift
of a diffeomorphism of the closed annulus fixing both boundary circles and an arc joining them.
Then `h` is joined, through `C^n` deck-equivariant diffeomorphisms `H t` of the strip fixing both
boundary lines, jointly `C^n` in the time and the point, to a map which on the strip is the
periodic extension of a `C^n` diffeomorphism of the unit square equal to the identity near its
boundary. -/
theorem exists_isotopy_eqOn_stripExtension {n : ℕ∞} (hn : 1 ≤ n) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (n + 2) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, h (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, h (x, 1) = (x, 1))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (f : (unitInterval × unitInterval) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
        (𝓡∂ 1).prod (𝓡∂ 1)⟯ (unitInterval × unitInterval)),
      f ∈ Diffeomorph.nhdsFixingSubgroup
          (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (unitInterval × unitInterval)) ∧
        (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧ H 0 = h ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
          (∀ x : ℝ, H t (x, 0) = (x, 0)) ∧ (∀ x : ℝ, H t (x, 1) = (x, 1)) ∧
          BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
          ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        EqOn (H 1) (stripExtension f) (univ ×ˢ Icc 0 1) := by
  obtain ⟨H, δ, hδ, hHc, hH0, hH, hH1⟩ :=
    exists_isotopy_eq_self_near_strip_collars_and_segments hn hh hper h₀ h₁ hseg hmaps hinj hinv
      one_pos
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hper₁, -, -, -, -, hsq₁, hinv₁, -⟩ := hH 1 h1
  obtain ⟨f, hf, hfH⟩ := exists_mem_nhdsFixingSubgroup_eqOn_stripExtension
    (n := (n : WithTop ℕ∞)) (by exact_mod_cast hn) (hHc.uncurry_left (f := H) 1) hper₁ hsq₁
    (fun p hp ↦ hinv₁ p ⟨mem_univ _, Ioo_subset_Icc_self hp.2⟩) hδ fun p hp hb ↦ hH1 p hp hb
  exact ⟨H, f, hf, hHc, hH0, fun t ht ↦ by
    obtain ⟨hper', h₀', h₁', -, hbij', -, hinv', -⟩ := hH t ht
    exact ⟨hper', h₀', h₁', hbij', hinv'⟩, hfH⟩

end TauCeti
