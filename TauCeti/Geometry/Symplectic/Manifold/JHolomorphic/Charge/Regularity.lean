/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.RegularValue.LocalEquations
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.ZeroCharge
import TauCeti.Geometry.Symplectic.JHolomorphic.InvariantTangentPlane
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Multiplicity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Regularity of the support of a positive cohomology assignment at its smooth points

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a set `Z`
in an almost complex manifold `(Y, J)`: it gives an integer to every disc `σ : 𝔻 → Y` with
`σ⁻¹(Z)` compact, homotopy invariant and additive, and positive on the nonconstant
`J`-holomorphic discs meeting `Z`. In Taubes's reconstruction of a pseudoholomorphic curve from the
large-parameter limits of Seiberg–Witten solutions, `Z` is only known to be a closed set of
finite area, and the positivity of the integers is what makes it a pseudoholomorphic curve. This
file carries out the local argument at the points where `Z` is a regular zero set: there the
tangent space `ker df` of `Z` is `J`-invariant, and `A` counts intersections with `Z` with a
constant nonzero multiplicity. If moreover `Y` has dimension four and `f` is `C²`, then `Z` is near
such a point an embedded `J`-holomorphic disc.

Let `y` be a point near which `Z` is the zero set of a function `f : Y → ℂ`, of class `C¹` at `y`
with surjective derivative `df` there, and write `a(v) = Im (conj (df v) df (J v))` for the oriented
area of the images of `v` and `J v`.

**The multiplicity.** By the implicit function theorem `f` is the normal coordinate of a product
chart about `y` (`ContMDiffOn.exists_openPartialHomeomorph_symm_snd_eq_of_isRegularPoint`). So
there is an integer `m`, the integer of a small disc transverse to `Z`, such that every disc `σ`
near `y` has integer `m` times the zero charge of `f ∘ σ`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_zeroCharge_mul_of_source_eq_prod`).

**Positivity.** If `a(v) ≠ 0`, a small `J`-holomorphic disc through `y` in the direction `v` meets
`Z` only at its centre, with zero charge the sign of `a(v)`. Its integer is positive, so `m` has the
sign of `a(v)`. If `J` did not map `ker df` into itself, `a` would take both signs
(`TauCeti.exists_im_conj_mul_apply_neg`). So `ker df`, the tangent space of `Z` at `y`, is a complex
subspace (`TauCeti.PositiveCohomologyAssignment.mvfderiv_toEndomorphism_apply_eq_zero`), and then
`a(v) ≠ 0` as soon as `df v ≠ 0`. Hence `m a(v) > 0` for all `v` with `df v ≠ 0`
(`TauCeti.PositiveCohomologyAssignment.exists_forall_mul_pos_and_charge_eq`); in particular
`m ≠ 0`. The sign of `m` compares the orientation of the normal planes of `Z` given by `f` with the
one given by `J`; replacing `f` by `conj ∘ f` changes it. Given the multiplicity `m`, this argument
uses only that `f` is differentiable at `y` and continuous nearby
(`TauCeti.PositiveCohomologyAssignment.mul_im_conj_mul_apply_pos`,
`TauCeti.PositiveCohomologyAssignment.fderiv_inChart_apply_eq_zero_of_charge_eq`).

**Regularity.** If `Y` has dimension four and `f` is `C²` at `y`, this applies at all points of `Z`
near `y`, so `Z` is near `y` a surface with `J`-invariant tangent planes. Such a surface is an
embedded `J`-holomorphic disc
(`TauCeti.exists_isEmbedding_image_ball_eq_inter_preimage_zero`), which is smooth by elliptic
regularity (`TauCeti.isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp`,
`TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn`).

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_forall_mul_pos_and_charge_eq`: near a regular point
  of its support, a positive cohomology assignment is a nonzero integer `m` times the zero charge
  for `f`, and `m Im (conj (df v) df (J v)) > 0` whenever `df v ≠ 0`.
* `TauCeti.PositiveCohomologyAssignment.mvfderiv_toEndomorphism_apply_eq_zero`: the tangent space
  `ker df` of the support at a regular point is a complex subspace.
* `TauCeti.PositiveCohomologyAssignment.fderiv_inChart_apply_eq_zero_of_charge_eq`: the same, read
  in a chart, where `f` is only differentiable at the point, given the multiplicity near it.
* `TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn`: in dimension
  four, the support is, near a regular point, a smoothly embedded `J`-holomorphic disc.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section
open Complex ComplexConjugate Filter Function Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold
namespace TauCeti
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {y : Y} {f : Y → ℂ}

variable {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

namespace PositiveCohomologyAssignment

variable (A : PositiveCohomologyAssignment J Z)

include A

/-- Near a regular point `y` of `Z = f⁻¹(0)`, the integers of a positive cohomology assignment are a
fixed integer times the zero charges for `f`. -/
private theorem exists_forall_charge_eq_zeroCharge_mul (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 1 f y)
    (hsurj : Surjective (mvfderiv I f y)) (hfy : f y = 0) (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) :
    ∃ m : ℤ, ∃ U ∈ 𝓝 y, ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (b : C(𝔻, ℂ)),
      (∀ z, σ z ∈ U) → (∀ z, b z = f (σ z)) →
        A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * m := by
  -- A chart, on a product of balls, whose second coordinate is `f`.
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  obtain ⟨W, hW, hfW⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  have hfV : ContMDiffOn I 𝓘(ℝ, ℂ) 1 f (interior (W ∩ {x | x ∈ Z ↔ f x = 0})) :=
    hfW.mono (interior_subset.trans inter_subset_left)
  obtain ⟨e, p₀, r, hr, hsrc, hy, hU, -, -, hef⟩ :=
    hfV.exists_openPartialHomeomorph_symm_snd_eq_of_isRegularPoint isOpen_interior
      (mem_interior_iff_mem_nhds.2 (inter_mem hW hZ)) le_rfl
      (isRegularPoint_iff_surjective_mvfderiv.2 hsurj)
  rw [hfy] at hsrc
  have hZe (x : Y) (hx : x ∈ e.target) : x ∈ Z ↔ (e.symm x).snd = 0 := by
    rw [hef x hx]
    exact (interior_subset (hU hx)).2
  have hmem (w : 𝔻) : (p₀, (r * w : ℂ)) ∈ e.source :=
    hsrc ▸ Complex.UnitDisc.mk_mul_coe_mem_ball_prod_ball p₀ hr hr w
  let ℓ : C(𝔻, Y) := ⟨fun w ↦ e (p₀, r * w),
    e.continuousOn.comp_continuous (by fun_prop) hmem⟩
  have hℓZ : ℓ ⁻¹' Z = {0} := by
    ext w
    simp only [mem_preimage, ℓ, ContinuousMap.coe_mk]
    rw [hZe _ (e.map_source (hmem w)), e.left_inv (hmem w)]
    simp [hr.ne']
  have hℓc : IsCompact (ℓ ⁻¹' Z) := hℓZ ▸ isCompact_singleton
  exact ⟨A.charge ℓ hℓc, e.target, e.open_target.mem_nhds hy, fun σ h b hσ hb ↦
    A.charge_eq_zeroCharge_mul_of_source_eq_prod hr hr hsrc hZe (fun _ ↦ rfl) hℓc hσ h
      fun z ↦ by rw [hb, hef _ (hσ z)]⟩

/-- For every tangent vector `v` at `y` with nonzero oriented area `a = Im (conj (df v) df (J v))`,
some small pseudoholomorphic disc through `y` has positive integer and zero charge `sign a`. -/
private theorem exists_charge_pos_and_zeroCharge_eq_sign (hfc : ∀ᶠ x in 𝓝 y, ContinuousAt f x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f y) (hfy : f y = 0)
    (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) {U : Set Y} (hU : U ∈ 𝓝 y)
    {v : TangentSpace I y} (hv : (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im ≠ 0) :
    ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (b : C(𝔻, ℂ)), (∀ z, σ z ∈ U) ∧
      (∀ z, b z = f (σ z)) ∧ 0 < A.charge σ h ∧ (ContinuousMap.id ℂ).zeroCharge b =
        SignType.sign (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im := by
  set φ := extChartAt I y
  have hφy : φ y ∈ φ.target := mem_extChartAt_target y
  set L : E →L[ℝ] ℂ := fderiv ℝ (f ∘ φ.symm) (φ y)
  have hL (w : TangentSpace I y) : mvfderiv I f y w = L w := by
    rw [mvfderiv_apply_eq_fderiv_comp_extChartAt_symm]
    -- The cast `tangentSpaceCastModel I y` is the identity of `E` by definition.
    rfl
  have hLJ : mvfderiv I f y (J y v) = L (J.inChart y (φ y) v) := by
    rw [hL, J.inChart_extChartAt_self]
    -- Both sides are `L (J y v)`: the tangent space `TangentSpace I y` is `E` by definition.
    rfl
  rw [hLJ, hL] at hv ⊢
  obtain ⟨u, -, hud, hmaps, hCR, hcharge⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign
      ((J.contDiffAt_inChart y hφy).of_le (by simp))
      (J.inChart_inChart y hφy)
      (inter_mem (extChartAt_target_mem_nhds (I := I) y)
        (extChartAt_preimage_mem_nhds (inter_mem hU (hZ.and hfc))))
      hf.differentiableAt_comp_extChartAt_symm.hasFDerivAt
      (by simp [φ, hfy]) hv
  -- The disc `σ = φ⁻¹ ∘ u` of `Y`, and `b = f ∘ σ`.
  have hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (φ.symm ∘ u) (ball 0 1) := isPseudoholomorphicOn_iff.2 fun z hz ↦
    (isPseudoholomorphicAt_extChartAt_symm_comp J y
      (hud.differentiableAt (isOpen_ball.mem_nhds hz)) (hmaps hz).1
      (hCR z hz)).isPseudoholomorphicWithinAt
  have hball (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  let σ : C(𝔻, Y) := ⟨fun z ↦ φ.symm (u z),
    hhol.continuousOn.comp_continuous Complex.UnitDisc.continuous_coe hball⟩
  have hσ (z : 𝔻) : σ z ∈ U ∧ (σ z ∈ Z ↔ f (σ z) = 0) ∧ ContinuousAt f (σ z) := (hmaps (hball z)).2
  let b : C(𝔻, ℂ) := ⟨fun z ↦ f (σ z),
    continuous_iff_continuousAt.2 fun z ↦ (hσ z).2.2.comp σ.continuous.continuousAt⟩
  obtain ⟨hfib, hsign⟩ := hcharge b fun _ ↦ rfl
  have hσZ : σ ⁻¹' Z = {0} := by
    rw [← hfib]
    ext z
    exact (hσ z).2.1
  have hσc : IsCompact (σ ⁻¹' Z) := hσZ ▸ isCompact_singleton
  have h0 : σ 0 ∈ Z := by simpa using hσZ.ge (mem_singleton (0 : 𝔻))
  refine ⟨σ, hσc, b, fun z ↦ (hσ z).1, fun _ ↦ rfl,
    A.charge_pos σ hσc _ (fun _ ↦ rfl) hhol ?_ ⟨0, h0⟩, hsign⟩
  -- A constant disc through `y ∈ Z` would lie in `Z`.
  refine ⟨.mk (1 / 2) (by norm_num), 0, fun h ↦ ?_⟩
  have := hσZ.le (show _ ∈ σ ⁻¹' Z from h ▸ h0)
  simp [← Complex.UnitDisc.coe_inj] at this

/-- **Positivity of the multiplicity at a point of differentiability.** Let `Z` be, near `y`, the
zero set of a function `f : Y → ℂ` which is continuous near `y` and differentiable at `y`, with
surjective derivative `df` there and `f y = 0`. Suppose that a positive cohomology assignment to `Z`
gives every disc `σ` near `y` the integer `m` times the zero charge of `f ∘ σ`. Then
`m Im (conj (df v) df (J v)) > 0` for every tangent vector `v` at `y` with `df v ≠ 0`. -/
theorem mul_im_conj_mul_apply_pos (hfc : ∀ᶠ x in 𝓝 y, ContinuousAt f x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f y) (hsurj : Surjective (mvfderiv I f y)) (hfy : f y = 0)
    (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) {m : ℤ} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hm : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (b : C(𝔻, ℂ)), (∀ z, σ z ∈ U) →
      (∀ z, b z = f (σ z)) → A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * m)
    {v : TangentSpace I y} (hv : mvfderiv I f y v ≠ 0) :
    0 < m * (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im := by
  -- The oriented areas `Im (conj (df v) df (J v))` all have the sign of `m`.
  have hpos (v : TangentSpace I y)
      (hv : (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im ≠ 0) :
      0 < m * (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im := by
    obtain ⟨σ, h, b, hσ, hb, hpos, hsign⟩ :=
      A.exists_charge_pos_and_zeroCharge_eq_sign hfc hf hfy hZ hU hv
    rw [hm σ h b hσ hb, hsign] at hpos
    -- The integer `sign a * m` is positive, so `m a = (sign a * m) |a|` is positive.
    set a := (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im
    have h' : (0 : ℝ) < SignType.sign a * m := by exact_mod_cast hpos
    calc (0 : ℝ) < SignType.sign a * m * |a| := mul_pos h' (abs_pos.2 hv)
      _ = m * (SignType.sign a * |a|) := by ring
      _ = m * a := by rw [sign_mul_abs]
  -- The linear algebra of `TauCeti.LinearAlgebra.Complex.Determinant` is stated for linear maps.
  set L : TangentSpace I y →ₗ[ℝ] ℂ := (mvfderiv I f y : TangentSpace I y →ₗ[ℝ] ℂ)
  set Jy : TangentSpace I y →ₗ[ℝ] TangentSpace I y := (J.toEndomorphism y).toLinearMap
  have hL (v : TangentSpace I y) : L v = mvfderiv I f y v := by
    simp only [L, ContinuousLinearMap.coe_coe]
  have hJy (v : TangentSpace I y) : Jy v = J y v := by
    simp only [Jy, ContinuousLinearMap.coe_coe]
  have hLs : Surjective L := by simpa only [L, ContinuousLinearMap.coe_coe] using hsurj
  -- If the kernel were not `J`-invariant, both signs would occur.
  refine hpos v ?_
  have hker (k : TangentSpace I y) (hk : L k = 0) : L (Jy k) = 0 := by
    by_contra hJk
    obtain ⟨ξ, hξ⟩ := exists_im_conj_mul_apply_neg hLs hk hJk
    obtain ⟨ζ, hζ⟩ := exists_im_conj_mul_apply_neg (A := -Jy) hLs hk (by simpa using hJk)
    simp only [LinearMap.neg_apply, map_neg, mul_neg, Complex.neg_im, neg_lt_zero] at hζ
    simp only [hL, hJy] at hξ hζ
    exact lt_asymm (neg_of_mul_pos_left (hpos ξ hξ.ne) hξ.le) (pos_of_mul_pos_left (hpos ζ hζ.ne')
      hζ.le)
  simpa only [hL, hJy] using
    im_conj_mul_apply_ne_zero (fun w ↦ by simpa only [hJy] using J.apply_apply y w) hker
      (by rwa [hL])

/-- **The multiplicity of a positive cohomology assignment at a regular point of its support.** Let
`(Y, J)` be an almost complex manifold without boundary, let `Z` be, near `y`, the zero set of a
function `f : Y → ℂ` which is `C¹` at `y` with surjective derivative `df` there, and let `f y = 0`.
For every positive cohomology assignment to `Z` there are an integer `m` and a neighbourhood `U` of
`y` such that every disc `σ` in `U` with `σ⁻¹(Z)` compact has integer the zero charge of `f ∘ σ`
times `m`. Moreover `m Im (conj (df v) df (J v)) > 0` for every tangent vector `v` at `y` with
`df v ≠ 0`; in particular `m ≠ 0`. -/
theorem exists_forall_mul_pos_and_charge_eq (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 1 f y)
    (hsurj : Surjective (mvfderiv I f y)) (hfy : f y = 0) (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) :
    ∃ m : ℤ,
      (∀ v, mvfderiv I f y v ≠ 0 →
        0 < m * (conj (mvfderiv I f y v) * mvfderiv I f y (J y v)).im) ∧
      ∃ U ∈ 𝓝 y, ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (b : C(𝔻, ℂ)),
        (∀ z, σ z ∈ U) → (∀ z, b z = f (σ z)) →
          A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * m := by
  obtain ⟨m, U, hU, hm⟩ := A.exists_forall_charge_eq_zeroCharge_mul hf hsurj hfy hZ
  have hfc : ∀ᶠ x in 𝓝 y, ContinuousAt f x :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun x hx ↦ hx.continuousAt
  exact ⟨m, fun v hv ↦ A.mul_im_conj_mul_apply_pos hfc (hf.mdifferentiableAt one_ne_zero) hsurj hfy
    hZ hU hm hv, U, hU, hm⟩

/-- **The tangent space of the support at a regular point is a complex subspace.** Let `Z` be, near
`y`, the zero set of a function `f : Y → ℂ` which is `C¹` at `y` with surjective derivative there,
and let `f y = 0`. If `Z` carries a positive cohomology assignment, the kernel of the derivative of
`f` at `y` is stable under `J`. -/
theorem mvfderiv_toEndomorphism_apply_eq_zero (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 1 f y)
    (hsurj : Surjective (mvfderiv I f y)) (hfy : f y = 0) (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0)
    {v : TangentSpace I y} (hv : mvfderiv I f y v = 0) : mvfderiv I f y (J y v) = 0 := by
  obtain ⟨m, hm, -⟩ := A.exists_forall_mul_pos_and_charge_eq hf hsurj hfy hZ
  by_contra h
  simpa [J.apply_apply, hv] using hm _ h

omit A [FiniteDimensional ℝ E] in
/-- The `J`-invariance of the kernel of the derivative of `f` at a point near `y`, read in the chart
at `y`. -/
private theorem fderiv_inChart_apply_eq_zero {x : E} (hx : x ∈ (extChartAt I y).target)
    (hd : DifferentiableAt ℝ (f ∘ (extChartAt I y).symm) x)
    (h : ∀ w, mvfderiv I f ((extChartAt I y).symm x) w = 0 →
      mvfderiv I f ((extChartAt I y).symm x) (J ((extChartAt I y).symm x) w) = 0)
    {v : E} (hv : fderiv ℝ (f ∘ (extChartAt I y).symm) x v = 0) :
    fderiv ℝ (f ∘ (extChartAt I y).symm) x (J.inChart y x v) = 0 := by
  rw [J.fderiv_comp_extChartAt_symm_inChart_apply y hx hd]
  refine h _ ?_
  -- The same formula at `J v` gives `d(f ∘ φ⁻¹) (J (J v)) = df (J (J (dφ⁻¹ v)))`, and `J² = -1`.
  have h := J.fderiv_comp_extChartAt_symm_inChart_apply y hx hd (J.inChart y x v)
  simp only [J.inChart_inChart y hx, J.mfderiv_extChartAt_symm_inChart_apply y hx, J.apply_apply,
    I.range_eq_univ, mfderivWithin_univ, map_neg] at h ⊢
  exact (neg_inj.1 h).symm.trans hv

omit A [FiniteDimensional ℝ E] in
/-- The derivative of `f` at a point near `y` is onto if its derivative in the chart at `y` is. -/
private theorem surjective_mvfderiv_extChartAt_symm {x : E} (hx : x ∈ (extChartAt I y).target)
    (hs : Surjective (fderiv ℝ (f ∘ (extChartAt I y).symm) x)) :
    Surjective (mvfderiv I f ((extChartAt I y).symm x)) := by
  refine LinearMap.range_eq_top.1 ?_
  rw [range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source
    ((extChartAt I y).map_target hx), (extChartAt I y).right_inv hx]
  exact LinearMap.range_eq_top.2 hs

/-- **The tangent planes of the support at its points of differentiability are complex.** Let `x`
be a point of the target of the chart `φ` at `y`, let `Z` be, near `φ⁻¹ x`, the zero set of a
function `f : Y → ℂ` which is continuous there, and let `f ∘ φ⁻¹` vanish at `x` and be
differentiable there with surjective derivative. Suppose that a positive cohomology assignment to
`Z` gives every disc `σ` near `φ⁻¹ x` a fixed integer times the zero charge of `f ∘ σ`. Then the
kernel of the derivative of `f ∘ φ⁻¹` at `x` is stable under `J`, read in the chart. -/
theorem fderiv_inChart_apply_eq_zero_of_charge_eq {x : E} (hx : x ∈ (extChartAt I y).target)
    (hfc : ∀ᶠ x' in 𝓝 ((extChartAt I y).symm x), ContinuousAt f x')
    (hd : DifferentiableAt ℝ (f ∘ (extChartAt I y).symm) x)
    (hs : Surjective (fderiv ℝ (f ∘ (extChartAt I y).symm) x))
    (hx0 : f ((extChartAt I y).symm x) = 0)
    (hZ : ∀ᶠ x' in 𝓝 ((extChartAt I y).symm x), x' ∈ Z ↔ f x' = 0) {m : ℤ} {U : Set Y}
    (hU : U ∈ 𝓝 ((extChartAt I y).symm x))
    (hm : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (b : C(𝔻, ℂ)), (∀ z, σ z ∈ U) →
      (∀ z, b z = f (σ z)) → A.charge σ h = (ContinuousMap.id ℂ).zeroCharge b * m)
    {v : E} (hv : fderiv ℝ (f ∘ (extChartAt I y).symm) x v = 0) :
    fderiv ℝ (f ∘ (extChartAt I y).symm) x (J.inChart y x v) = 0 := by
  set φ := extChartAt I y
  have hxs : φ.symm x ∈ φ.source := φ.map_target hx
  -- `f` is differentiable at `φ⁻¹ x`, as `(f ∘ φ⁻¹) ∘ φ`.
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℂ) f (φ.symm x) := by
    have hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (φ.symm x) :=
      mdifferentiableAt_extChartAt ((extChartAt_source I y) ▸ hxs)
    have hd' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f ∘ φ.symm) (φ (φ.symm x)) := by
      rw [φ.right_inv hx]
      exact hd.mdifferentiableAt
    refine (hd'.comp _ hφ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := I) y).mem_nhds hxs] with x' hx'
    simp only [comp_apply]
    rw [φ.left_inv hx']
  refine fderiv_inChart_apply_eq_zero hx hd (fun w hw ↦ ?_) hv
  by_contra h
  have hpos := A.mul_im_conj_mul_apply_pos hfc hfd
    (surjective_mvfderiv_extChartAt_symm hx hs) hx0 hZ hU hm h
  rw [J.apply_apply, map_neg, hw, neg_zero, mul_zero, zero_im, mul_zero] at hpos
  exact hpos.false

/-- `TauCeti.PositiveCohomologyAssignment.mvfderiv_toEndomorphism_apply_eq_zero` at all points of
`Z` near `y`, read in the chart at `y`. -/
private theorem eventually_fderiv_inChart_apply_eq_zero (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 2 f y)
    (hsurj : Surjective (mvfderiv I f y)) (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) :
    ∀ᶠ x in 𝓝 (extChartAt I y y), (f ∘ (extChartAt I y).symm) x = 0 →
      ∀ v, fderiv ℝ (f ∘ (extChartAt I y).symm) x v = 0 →
        fderiv ℝ (f ∘ (extChartAt I y).symm) x (J.inChart y x v) = 0 := by
  set φ := extChartAt I y
  have hg : ContDiffAt ℝ 1 (f ∘ φ.symm) (φ y) :=
    hf.contDiffAt_comp_extChartAt_symm.of_le one_le_two
  have hgs :=
    (isRegularPoint_iff_surjective_mvfderiv.2 hsurj).surjective_fderiv_comp_extChartAt_symm
  filter_upwards [extChartAt_target_mem_nhds (I := I) y,
    extChartAt_preimage_mem_nhds ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf),
    extChartAt_preimage_mem_nhds hZ.eventually_nhds, hg.eventually (by simp),
    (hg.continuousAt_fderiv one_ne_zero).eventually (isOpen_setOf_surjective.mem_nhds hgs)]
    with x hx hfx hZx hgx hsx hx0 v hv
  exact fderiv_inChart_apply_eq_zero hx (hgx.differentiableAt one_ne_zero)
    (fun w hw ↦ A.mvfderiv_toEndomorphism_apply_eq_zero (hfx.of_le one_le_two)
      (surjective_mvfderiv_extChartAt_symm hx hsx) hx0 hZx hw) hv

/-- **Local regularity of the support of a positive cohomology assignment.** Let `(Y, J)` be an
almost complex four-manifold without boundary, and let `Z` be, near `y`, the zero set of a function
`f : Y → ℂ` which is `C²` at `y` with surjective derivative there, with `f y = 0`. If `Z` carries a
positive cohomology assignment, then for some neighbourhood `U` of `y` the set `Z ∩ U` is the image
of the unit disc under a smooth embedding `u` with `u 0 = y` which is immersive and
pseudoholomorphic. -/
theorem exists_isEmbedding_isPseudoholomorphicOn (hE : finrank ℝ E = 4)
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 2 f y) (hsurj : Surjective (mvfderiv I f y)) (hfy : f y = 0)
    (hZ : ∀ᶠ x in 𝓝 y, x ∈ Z ↔ f x = 0) :
    ∃ (u : ℂ → Y) (U : Set Y), IsOpen U ∧ u 0 = y ∧ u '' ball 0 1 = Z ∩ U ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  set φ := extChartAt I y
  have hφy : φ y ∈ φ.target := mem_extChartAt_target y
  have hg : ContDiffAt ℝ (0 + 2 : ℕ) (f ∘ φ.symm) (φ y) := by
    exact_mod_cast hf.contDiffAt_comp_extChartAt_symm
  have hgs :=
    (isRegularPoint_iff_surjective_mvfderiv.2 hsurj).surjective_fderiv_comp_extChartAt_symm
  have ht := extChartAt_target_mem_nhds (I := I) y
  -- The set found in the chart, and its image in `Y`.
  obtain ⟨u, V, hVo, hVs, hu0, hu, huemb, huV, huJ⟩ :=
    exists_isEmbedding_image_ball_eq_inter_preimage_zero hE 0 hg (by simp [φ, hfy]) hgs
      ((J.contDiffAt_inChart y hφy).of_le (by simp))
      (by filter_upwards [ht] with x hx using J.inChart_inChart y hx)
      (A.eventually_fderiv_inChart_apply_eq_zero hf hsurj hZ)
      (inter_mem ht (extChartAt_preimage_mem_nhds hZ))
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : u z ∈ V ∧ f (φ.symm (u z)) = 0 :=
    huV.le (mem_image_of_mem u hz)
  have hut : MapsTo u (ball 0 1) φ.target := fun z hz ↦ (hVs (hmem z hz).1).1
  obtain ⟨hhol, hsm, hemb, hinj⟩ :=
    isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp hut hu huemb huJ
  refine ⟨φ.symm ∘ u, φ.source ∩ φ ⁻¹' V, (continuousOn_extChartAt y).isOpen_inter_preimage
    (isOpen_extChartAt_source y) hVo, by simp [hu0, φ], ?_, hhol, hsm, hemb, hinj⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(hVs (hmem z hz).1).2.2 (hmem z hz).2, φ.map_target (hut hz),
      by rw [mem_preimage, comp_apply, φ.right_inv (hut hz)]; exact (hmem z hz).1⟩
  · rintro ⟨hxZ, hxs, hxV⟩
    have hx : φ.symm (φ x) = x := φ.left_inv hxs
    have hfx : (f ∘ φ.symm) (φ x) = 0 := (hVs hxV).2.1 (by rwa [hx])
    obtain ⟨z, hz, hzx⟩ := huV.ge ⟨hxV, hfx⟩
    exact ⟨z, hz, by rw [comp_apply, hzx, hx]⟩

end PositiveCohomologyAssignment

end TauCeti
