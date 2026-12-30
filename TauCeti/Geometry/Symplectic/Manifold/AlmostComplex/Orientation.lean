/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Complex frames and orientation on almost complex surfaces

A smooth almost complex structure is compatible with a surface orientation when every tangent
basis of the form `(v, J v)` is positive. The predicate and subtype are
`TauCeti.SmoothAlmostComplexStructure.IsOrientationCompatible` and
`TauCeti.SmoothAlmostComplexStructure.OrientationCompatible`. The defining condition is
`TauCeti.SmoothAlmostComplexStructure.isOrientationCompatible_iff`.

Let `j` be an almost complex structure on a surface `C`, oriented at a point `c` so that every
frame `(e, j e)` of the tangent plane is positive. Every nonzero `e` gives such a frame
(`TauCeti.SmoothAlmostComplexStructure.complexFrame`), so a top form `η` on the tangent plane is
determined by its values `η (e, j e)`: on any basis `b`,

`η b = η (b₀, j b₀) · det_{(b₀, j b₀)} b`,  `b₀ = b 0`.

In particular two top forms agreeing on one such frame are equal
(`TauCeti.SmoothAlmostComplexStructure.eq_of_apply_frame_eq`). If `e` has coordinates `(a, b)` in
the frame `(e₀, j e₀)` (`TauCeti.SmoothAlmostComplexStructure.complexFrame_repr_smul_add_smul`),
then `j e` has coordinates `(-b, a)`
(`TauCeti.SmoothAlmostComplexStructure.apply_eq_complexFrame_repr_smul_sub_smul`), so
`det_{(e₀, j e₀)} (e, j e) = a² + b²`
(`TauCeti.SmoothAlmostComplexStructure.complexFrame_det_apply_frame`).

The determinant is positive when `b` is positively oriented. Hence a top form that is nonnegative
on every frame `(e, j e)` is nonnegative on every positively oriented basis
(`TauCeti.SmoothAlmostComplexStructure.apply_basis_nonneg_of_forall_nonneg`). This is the
pointwise input to the positivity of energy integrals `∫_C u^* ω` of pseudoholomorphic curves,
whose densities `(u^* ω)(e, j e)` are nonnegative when `ω` tames the target structure. Combined
with the positivity of integration, a continuous compactly supported top form that is nonnegative on
every frame `(e, j e)` and positive on one has positive integral
(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_pos_of_forall_nonneg`). Hence two
continuous, compactly supported top forms ordered on every frame `(e, j e)` have ordered integrals
(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_le_of_forall_le`), with equality exactly
when they agree on every frame
(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_eq_iff_of_forall_le`). On a compact surface
the support hypotheses are automatic
(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_le_of_forall_le_of_compactSpace`,
`TauCeti.SmoothAlmostComplexStructure.integralTopForm_eq_iff_of_forall_le_of_compactSpace`).

The same frames make pseudoholomorphic maps orientation preserving. Let `u : C → N` be
pseudoholomorphic between surfaces oriented so that their complex frames are positive. Its
differential is complex linear, so wherever it is nonzero it carries a frame `(e, j e)` with
`du e ≠ 0` to the frame `(du e, J du e)`, and `u` preserves orientation there
(`TauCeti.IsPseudoholomorphicAt.isOrientationPreservingAt`). At a regular value `y` every preimage
is such a point, so the signed count `degreeAtRegularValue` of the fibre over `y` is its
cardinality (`TauCeti.degreeAtRegularValue_eq_ncard_of_isPseudoholomorphicAt`): a pseudoholomorphic
map covers its regular values with no cancellation of signs.

Taming forms see the same positivity. If `σ` tames `j` on the surface `C` and `Ω` tames `J`, a
pseudoholomorphic map `u` with injective differential at `c` pulls `Ω` back to a positive multiple
of `σ` at `c`: `u^* Ω` is positive on every pair of tangent vectors on which `σ` is positive
(`TauCeti.SmoothTwoForm.Tames.eval₂_mfderiv_pos`). Without the injectivity, and on a source of any
dimension, `u^* Ω` is still nonnegative on every pair `(ξ, j ξ)`
(`TauCeti.SmoothTwoForm.Tames.eval₂_mfderiv_apply_nonneg`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (energy of holomorphic curves).
-/

public section

noncomputable section

open Module
open scoped ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Compatibility

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every `J`-adapted tangent basis has the given surface orientation. -/
def IsOrientationCompatible (J : SmoothAlmostComplexStructure I M)
    (o : Manifold.Orientation I M (Fin 2)) : Prop :=
  ∀ x (b : Module.Basis (Fin 2) ℝ (TangentSpace I x)),
    b 1 = J x (b 0) → b.orientation = o.orientationAt x

/-- Compatibility with the orientation is equivalent to positivity of every `J`-adapted basis. -/
theorem isOrientationCompatible_iff {J : SmoothAlmostComplexStructure I M}
    {o : Manifold.Orientation I M (Fin 2)} :
    J.IsOrientationCompatible o ↔
      ∀ x (b : Module.Basis (Fin 2) ℝ (TangentSpace I x)),
        b 1 = J x (b 0) → b.orientation = o.orientationAt x :=
  Iff.rfl

/-- The smooth almost complex structures compatible with the surface orientation `o`. -/
abbrev OrientationCompatible (o : Manifold.Orientation I M (Fin 2)) :=
  {J : SmoothAlmostComplexStructure I M // J.IsOrientationCompatible o}

end Compatibility

variable {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  (j : SmoothAlmostComplexStructure I C) {o : Manifold.Orientation I C (Fin 2)}

omit [FiniteDimensional ℝ E] in
/-- The complex frame `(e, j e)` of a nonzero tangent vector `e` of an almost complex surface `C`,
as a basis of the two-dimensional tangent plane. -/
def complexFrame {c : C} {e : TangentSpace I c} (he : e ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) : Basis (Fin 2) ℝ (TangentSpace I c) :=
  basisOfLinearIndependentOfCardEqFinrank ((j.almostComplexStructureAt c).linearIndependent_pair he)
    (by simp [hc])

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_complexFrame {c : C} {e : TangentSpace I c} (he : e ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) : ⇑(j.complexFrame he hc) = ![e, j c e] := by
  rw [complexFrame, coe_basisOfLinearIndependentOfCardEqFinrank, almostComplexStructureAt_apply]

omit [FiniteDimensional ℝ E] in
/-- In the frame `(e₀, j e₀)`, a vector `e` with coordinates `(a, b)` is `a e₀ + b j e₀`. -/
theorem complexFrame_repr_smul_add_smul {c : C} {e₀ : TangentSpace I c} (he₀ : e₀ ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) (e : TangentSpace I c) :
    (j.complexFrame he₀ hc).repr e 0 • e₀ + (j.complexFrame he₀ hc).repr e 1 • j c e₀ = e := by
  simpa [Fin.sum_univ_two] using (j.complexFrame he₀ hc).sum_repr e

omit [FiniteDimensional ℝ E] in
/-- In the frame `(e₀, j e₀)`, if `e` has coordinates `(a, b)` then `j e = a j e₀ - b e₀`, so `j e`
has coordinates `(-b, a)`. -/
theorem apply_eq_complexFrame_repr_smul_sub_smul {c : C} {e₀ : TangentSpace I c} (he₀ : e₀ ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) (e : TangentSpace I c) :
    j c e = (j.complexFrame he₀ hc).repr e 0 • j c e₀ - (j.complexFrame he₀ hc).repr e 1 • e₀ := by
  conv_lhs => rw [← j.complexFrame_repr_smul_add_smul he₀ hc e]
  simp only [map_add, map_smul, j.apply_apply, smul_neg]
  abel

omit [FiniteDimensional ℝ E] in
/-- **The determinant of a complex frame in another.** If `e` has coordinates `(a, b)` in the frame
`(e₀, j e₀)`, then `det_{(e₀, j e₀)} (e, j e) = a² + b²`. -/
theorem complexFrame_det_apply_frame {c : C} {e₀ : TangentSpace I c} (he₀ : e₀ ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) (e : TangentSpace I c) :
    (j.complexFrame he₀ hc).det ![e, j c e] =
      (j.complexFrame he₀ hc).repr e 0 ^ 2 + (j.complexFrame he₀ hc).repr e 1 ^ 2 := by
  set b₀ := j.complexFrame he₀ hc
  have hb₀ : ⇑b₀ = ![e₀, j c e₀] := j.coe_complexFrame he₀ hc
  have h₀ : b₀.repr e₀ = Finsupp.single 0 1 := by simpa [hb₀] using b₀.repr_self 0
  have h₁ : b₀.repr (j c e₀) = Finsupp.single 1 1 := by simpa [hb₀] using b₀.repr_self 1
  rw [Basis.det_apply, Matrix.det_fin_two, j.apply_eq_complexFrame_repr_smul_sub_smul he₀ hc e]
  simp [Basis.toMatrix_apply, h₀, h₁]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Top forms are determined by one complex frame.** Two top forms on a two-dimensional tangent
plane that agree on one frame `(e₀, j e₀)` with `e₀ ≠ 0` are equal. -/
theorem eq_of_apply_frame_eq {c : C} {e₀ : TangentSpace I c} (he₀ : e₀ ≠ 0)
    (hc : finrank ℝ (TangentSpace I c) = 2) {η η' : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ}
    (h : η ![e₀, j c e₀] = η' ![e₀, j c e₀]) : η = η' := by
  -- A top form on the plane is its value on the frame `(e₀, j e₀)` times `det_{(e₀, j e₀)}`.
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [η.toAlternatingMap.eq_smul_basis_det (j.complexFrame he₀ hc),
    η'.toAlternatingMap.eq_smul_basis_det (j.complexFrame he₀ hc)]
  simp [h]

/-- **Top forms nonnegative on complex frames.** Let `j` be an almost complex structure on a
surface `C`, oriented at `c` so that every frame `(e, j e)` is positive. A top form `η` on the
tangent plane at `c` with `η (e, j e) ≥ 0` for every `e` is nonnegative on every positively
oriented basis. Indeed `η b = η (b₀, j b₀) det_{(b₀, j b₀)} b` for `b₀ = b 0`, and the
determinant is positive because both frames are positive. -/
theorem apply_basis_nonneg_of_forall_nonneg {c : C}
    (ho : ∀ b : Basis (Fin 2) ℝ (TangentSpace I c), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {η : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ} (hη : ∀ e, 0 ≤ η ![e, j c e])
    (b : Basis (Fin 2) ℝ (TangentSpace I c)) (hb : b.orientation = o.orientationAt c) :
    0 ≤ η b := by
  -- The frame `b₀ = (b 0, j (b 0))`.
  set b₀ := j.complexFrame (b.ne_zero 0) (by simpa using o.finrank_tangentSpace_eq c)
  have hb₀ : ⇑b₀ = ![b 0, j c (b 0)] := j.coe_complexFrame _ _
  -- A top form on the plane is its value on the frame `b₀` times `det_{b₀}`.
  have hη' : η b = η b₀ * b₀.det b := by
    simpa using congrArg (fun f ↦ f b) (η.toAlternatingMap.eq_smul_basis_det b₀)
  rw [hη']
  refine mul_nonneg ?_ ((b₀.orientation_eq_iff_det_pos b).1 ?_).le
  · rw [hb₀]
    exact hη (b 0)
  · rw [hb, ho b₀ (by rw [hb₀]; simp)]

/-- **Top forms positive on a complex frame have positive integral.** Let `j` be an almost complex
structure on a surface `C`, oriented so that every frame `(e, j e)` is positive. A continuous,
compactly supported top form `η` with `η (e, j e) ≥ 0` for every frame, and `η (e₀, j e₀) > 0` for
one frame, has positive integral. -/
theorem integralTopForm_pos_of_forall_nonneg
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {η : RoughForm I C ℝ 2} (hη : IsSmoothForm I 0 η)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) η))
    (hnn : ∀ c e, 0 ≤ η c ![e, j c e]) {c₀ : C} {e₀ : TangentSpace I c₀}
    (hpos : 0 < η c₀ ![e₀, j c₀ e₀]) : 0 < integralTopForm o η := by
  have he₀ : e₀ ≠ 0 := by
    rintro rfl
    exact hpos.ne ((η c₀).map_coord_zero 0 rfl).symm
  -- The positive frame `(e₀, j e₀)` at `c₀`.
  set b₀ := j.complexFrame he₀ (by simpa using o.finrank_tangentSpace_eq c₀)
  have hb₀ : ⇑b₀ = ![e₀, j c₀ e₀] := j.coe_complexFrame _ _
  exact integralTopForm_pos o hη hc
    (fun c b hb ↦ j.apply_basis_nonneg_of_forall_nonneg (ho c) (hnn c) b hb)
    ⟨c₀, b₀, ho c₀ b₀ (by rw [hb₀]; simp), hb₀ ▸ hpos⟩

omit [FiniteDimensional ℝ E] in
/-- If `φ (e, j e) ≤ ψ (e, j e)` on every frame, then `ψ - φ` is nonnegative on every frame. -/
private theorem sub_apply_frame_nonneg {φ ψ : RoughForm I C ℝ 2}
    (h : ∀ c e, φ c ![e, j c e] ≤ ψ c ![e, j c e]) (c : C) (e : TangentSpace I c) :
    0 ≤ (ψ - φ) c ![e, j c e] := by
  simpa [sub_nonneg] using h c e

/-- **Comparing integrals on complex frames.** Let `j` be an almost complex structure on a
surface `C`, oriented so that every frame `(e, j e)` is positive. If two continuous, compactly
supported top forms satisfy `φ (e, j e) ≤ ψ (e, j e)` on every frame, then `∫_C φ ≤ ∫_C ψ`. -/
theorem integralTopForm_le_of_forall_le
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {φ ψ : RoughForm I C ℝ 2} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) φ))
    (hcψ : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) ψ))
    (h : ∀ c e, φ c ![e, j c e] ≤ ψ c ![e, j c e]) :
    integralTopForm o φ ≤ integralTopForm o ψ := by
  rw [← sub_nonneg, ← integralTopForm_sub o hψ hφ hcψ hcφ]
  exact integralTopForm_nonneg o fun c b hb ↦
    j.apply_basis_nonneg_of_forall_nonneg (ho c) (sub_apply_frame_nonneg j h c) b hb

/-- **The equality case of comparing integrals on complex frames.** Under the hypotheses of
`TauCeti.SmoothAlmostComplexStructure.integralTopForm_le_of_forall_le`, the two integrals are equal
exactly when the two top forms agree on every frame `(e, j e)`. -/
theorem integralTopForm_eq_iff_of_forall_le
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {φ ψ : RoughForm I C ℝ 2} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (hcφ : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) φ))
    (hcψ : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) ψ))
    (h : ∀ c e, φ c ![e, j c e] ≤ ψ c ![e, j c e]) :
    integralTopForm o φ = integralTopForm o ψ ↔ ∀ c e, φ c ![e, j c e] = ψ c ![e, j c e] := by
  refine ⟨fun heq c e ↦ ?_, fun heq ↦
    (j.integralTopForm_le_of_forall_le ho hφ hψ hcφ hcψ h).antisymm
      (j.integralTopForm_le_of_forall_le ho hψ hφ hcψ hcφ fun c e ↦ (heq c e).ge)⟩
  -- A frame where `ψ` exceeds `φ` makes the integral of `ψ - φ` positive.
  by_contra hne
  have hpos : 0 < (ψ - φ) c ![e, j c e] :=
    (sub_apply_frame_nonneg j h c e).lt_of_ne fun h0 ↦ hne (sub_eq_zero.1 h0.symm).symm
  have := j.integralTopForm_pos_of_forall_nonneg (η := ψ - φ) ho
    (by rw [sub_eq_add_neg]; exact hψ.add hφ.neg) (HasCompactSupport.sub hcψ hcφ)
    (sub_apply_frame_nonneg j h) hpos
  rw [integralTopForm_sub o hψ hφ hcψ hcφ, heq, sub_self] at this
  exact this.false

/-- **Comparing integrals on complex frames of a compact surface.** On a compact surface `C`,
oriented so that every frame `(e, j e)` is positive, two continuous top forms with
`φ (e, j e) ≤ ψ (e, j e)` on every frame satisfy `∫_C φ ≤ ∫_C ψ`. -/
theorem integralTopForm_le_of_forall_le_of_compactSpace [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {φ ψ : RoughForm I C ℝ 2} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (h : ∀ c e, φ c ![e, j c e] ≤ ψ c ![e, j c e]) :
    integralTopForm o φ ≤ integralTopForm o ψ :=
  j.integralTopForm_le_of_forall_le ho hφ hψ (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact h

/-- **The equality case of comparing integrals on complex frames of a compact surface.** Under the
hypotheses of
`TauCeti.SmoothAlmostComplexStructure.integralTopForm_le_of_forall_le_of_compactSpace`, the two
integrals are equal exactly when the two top forms agree on every frame `(e, j e)`. -/
theorem integralTopForm_eq_iff_of_forall_le_of_compactSpace [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {φ ψ : RoughForm I C ℝ 2} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ)
    (h : ∀ c e, φ c ![e, j c e] ≤ ψ c ![e, j c e]) :
    integralTopForm o φ = integralTopForm o ψ ↔ ∀ c e, φ c ![e, j c e] = ψ c ![e, j c e] :=
  j.integralTopForm_eq_iff_of_forall_le ho hφ hψ (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact h

end SmoothAlmostComplexStructure

/-! ### Orientation signs of pseudoholomorphic maps -/

section Pseudoholomorphic

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : SmoothAlmostComplexStructure I C} {J : SmoothAlmostComplexStructure I' N}
  {o : Manifold.Orientation I C (Fin 2)} {o' : Manifold.Orientation I' N (Fin 2)} {u : C → N}

open Manifold.Orientation

/-- **Pseudoholomorphic maps preserve orientation where their differential is nonzero.** Let
`(C, j)` and `(N, J)` be almost complex surfaces, oriented at `c` and at `u c` so that their
complex frames `(e, j e)` and `(e', J e')` are positive. If `u` is pseudoholomorphic at `c` with
nonzero differential there, then `u` preserves orientation at `c`: its differential is complex
linear, so it carries a frame `(e, j e)` with `du e ≠ 0` to the frame `(du e, J du e)`. -/
theorem IsPseudoholomorphicAt.isOrientationPreservingAt {c : C}
    (ho : ∀ b : Basis (Fin 2) ℝ (TangentSpace I c), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (ho' : ∀ b : Basis (Fin 2) ℝ (TangentSpace I' (u c)), b 1 = J (u c) (b 0) →
      b.orientation = o'.orientationAt (u c))
    (hu : IsPseudoholomorphicAt j J u c) (hne : mfderiv I I' u c ≠ 0) :
    IsOrientationPreservingAt o o' u c := by
  obtain ⟨e, he⟩ : ∃ e, mfderiv I I' u c e ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  have he₀ : e ≠ 0 := by
    rintro rfl
    exact he (map_zero _)
  -- The complex frames `(e, j e)` at `c` and `(du e, J du e)` at `u c`.
  set b := j.complexFrame he₀ (by simpa using o.finrank_tangentSpace_eq c)
  set b' := J.complexFrame he (by simpa using o'.finrank_tangentSpace_eq (u c))
  have hb : ⇑b = ![e, j c e] := j.coe_complexFrame _ _
  have hb' : ⇑b' = ![mfderiv I I' u c e, J (u c) (mfderiv I I' u c e)] := J.coe_complexFrame _ _
  refine (isOrientationPreservingAt_iff_of_basis b b' fun i ↦ ?_).2
    (iff_of_true (ho b (by rw [hb]; simp)) (ho' b' (by rw [hb']; simp)))
  fin_cases i
  · simp [hb, hb']
  · simp [hb, hb', hu.mfderiv_apply_commute]

/-- **A pseudoholomorphic map counts its preimages positively.** Let `u` be a pseudoholomorphic
map between almost complex surfaces oriented so that their complex frames `(e, j e)` are
positive. At every regular value `y`, the signed count of the fibre over `y` is its cardinality:
the differential at each preimage is onto, hence nonzero, so every orientation sign is `1`. For
an infinite fibre both sides are `0` by the `finsum` and `ncard` conventions. -/
theorem degreeAtRegularValue_eq_ncard_of_isPseudoholomorphicAt
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (ho' : ∀ y (b : Basis (Fin 2) ℝ (TangentSpace I' y)), b 1 = J y (b 0) →
      b.orientation = o'.orientationAt y)
    (hu : ∀ c, IsPseudoholomorphicAt j J u c) {y : N} (hy : IsRegularValue I I' u y) :
    degreeAtRegularValue o o' u y = (u ⁻¹' {y}).ncard := by
  refine degreeAtRegularValue_eq_ncard fun c hc ↦
    (hu c).isOrientationPreservingAt (ho c) (ho' (u c)) ?_
  -- The tangent plane at `u c` is nonzero, so the onto differential at `c` is nonzero.
  have : Nontrivial (TangentSpace I' (u c)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [o'.finrank_tangentSpace_eq (u c)])
  intro h0
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I' (u c))
  obtain ⟨e, he⟩ := isRegularPoint_iff.1 (hy.isRegularPoint hc) w
  exact hw (by simpa [h0] using he.symm)

end Pseudoholomorphic

/-! ### Taming forms on pseudoholomorphic maps -/

section Tames

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {KS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold KS ∞ S]

/-- **Pseudoholomorphic maps have nonnegative energy density.** If `Ω` tames `J` and `u : S → X` is
pseudoholomorphic at `z`, then `u^* Ω` is nonnegative on every pair `(ξ, j ξ)` of tangent vectors
at `z`. -/
theorem SmoothTwoForm.Tames.eval₂_mfderiv_apply_nonneg {j : SmoothAlmostComplexStructure KS S}
    {Ω : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} (hΩ : Ω.Tames J) {u : S → X}
    {z : S} (hu : IsPseudoholomorphicAt j J u z) (ξ : TangentSpace KS z) :
    0 ≤ Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z (j z ξ)) := by
  rw [hu.mfderiv_apply_commute]
  exact hΩ.eval₂_nonneg (u z) _

/-- **Pseudoholomorphic immersions of surfaces are positive.** Let `σ` tame `j` on a surface `S`
and `Ω` tame `J` on `X`, and let `u : S → X` be pseudoholomorphic with injective differential at
`z`. Then `u^* Ω` is positive on every pair of tangent vectors at `z` on which `σ` is positive. -/
theorem SmoothTwoForm.Tames.eval₂_mfderiv_pos {σ : SmoothTwoForm KS S}
    {j : SmoothAlmostComplexStructure KS S} {Ω : SmoothTwoForm I X}
    {J : SmoothAlmostComplexStructure I X} (hΩ : Ω.Tames J) (hσ : σ.Tames j)
    (hS : finrank ℝ ES = 2) {u : S → X} {z : S} (hu : IsPseudoholomorphicAt j J u z)
    (hinj : Function.Injective (mfderiv KS I u z)) {ξ ξ' : TangentSpace KS z}
    (hξ : 0 < σ.eval₂ z ξ ξ') :
    0 < Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z ξ') := by
  have hσ' := tames_iff.1 hσ z
  have hΩ' := tames_iff.1 hΩ (u z)
  have hΩ₀ := hΩ.eval₂_nonneg (u z)
  simp only [SmoothBundleForm.eval₂_apply] at hσ' hΩ' hΩ₀ hξ ⊢
  -- `u^* Ω` is a nonnegative multiple of `σ` at `z`, and it is not zero.
  obtain ⟨c, hc, hcσ⟩ := (σ.val z).exists_nonneg_apply_map_eq_mul hS (Ω.val (u z)) hσ' hΩ₀
    (mfderiv KS I u z) hu.mfderiv_apply_commute
  refine (mul_pos (hc.lt_of_ne' fun h0 ↦ ?_) hξ).trans_eq (hcσ ξ ξ').symm
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hξ.ne' ((σ.val z).map_coord_zero 0 rfl)
  have h := hΩ' (mfderiv KS I u z ξ) ((map_ne_zero_iff _ hinj).2 hξ0)
  exact h.ne' <| (congrArg (fun ζ ↦ Ω.val (u z) ![mfderiv KS I u z ξ, ζ])
    (hu.mfderiv_apply_commute ξ).symm).trans ((hcσ ξ _).trans (by rw [h0, zero_mul]))

end Tames

end TauCeti
