/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Difference
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# The linearized Cauchy–Riemann operator through a torsion-free connection

Let `u : M → M'` be a map between manifolds with smooth almost complex structures `j` and `J`; in
the main case `M` is a Riemann surface. The Cauchy–Riemann section `∂bar_J u = ½ (du + J ∘ du ∘ j)`
(`TauCeti.cauchyRiemannSection`) takes values in the one-forms along `u`, so its derivative in the
direction of a field `ξ` along `u` needs a connection `∇` on `TM'`. This file defines

`D ξ = ½ (∇ξ + J(u) ∘ ∇ξ ∘ j + (∇_ξ J)(u) ∘ du ∘ j)`

(`TauCeti.covariantCauchyRiemannLinearization`), where `∇ξ` is the covariant derivative along `u`
and `∇J` is taken for the induced connection on endomorphisms, and proves the following.

* **It is the derivative of the Cauchy–Riemann section.** For a torsion-free `∇` and a `C²` family
  of maps `Φ t` with variation field `ξ` at `t₀`, the covariant derivative of `t ↦ ∂bar_J (Φ t)` at
  `t₀` is `D ξ` (`TauCeti.alongCurve_cauchyRiemannSection`). Torsion-freeness enters through
  `∇_t (dΦ_t v) = ∇_v ξ`.
* **Dependence on the connection.** For two torsion-free connections with difference tensor `Δ`,
  the operators differ by the zeroth-order term `Δ(ξ, ∂bar_J u)`
  (`TauCeti.covariantCauchyRiemannLinearization_sub`). So where `u` is pseudoholomorphic `D` does
  not depend on `∇` (`TauCeti.IsPseudoholomorphicAt.covariantCauchyRiemannLinearization_eq`).
* **Comparison with the chart formula.** Where a smooth curve `f` from a Riemann surface is
  pseudoholomorphic, `D` is the linearization
  `TauCeti.normalizedManifoldCauchyRiemannLinearization` defined by the preferred charts
  (`TauCeti.covariantCauchyRiemannLinearization_apply_eq_normalized`), hence the linearized operator
  `D_f` on the complex bundle `f^*(TM', J)`
  (`TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_eq_covariant`). At the centre of the chart,
  `(∇_v J) w = dJ(v) w + Γ(J w, v) - J Γ(w, v)`
  (`TauCeti.SmoothAlmostComplexStructure.hom_toEndomorphism_apply_sub_christoffelForm`), and the
  Christoffel terms of `D` add up to `Γ(ξ, ∂bar_J f)`, which vanishes.

At a constant map `D` is `ξ ↦ ½ (dξ + J ∘ dξ ∘ j)`, the operator `∂bar` on maps into `T_c M'`
(`TauCeti.covariantCauchyRiemannLinearization_const_apply`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Proposition 3.1.1.
-/

public section

open Bundle ContinuousLinearMap Filter Function Set
open TauCeti.Manifold
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

section Definition

variable (cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
  (u : M → M') (ξ η : ∀ y, TangentSpace I' (u y)) (x : M)

/-- The **linearized Cauchy–Riemann operator through a connection** `∇` on the target: for a map
`u : M → M'` between almost complex manifolds and a tangent field `ξ` along `u`, the one-form
`½ (∇ξ + J(u) ∘ ∇ξ ∘ j + (∇_ξ J)(u) ∘ du ∘ j)` along `u`. For a torsion-free `∇` it is the
covariant derivative of the Cauchy–Riemann section `∂bar_J u` in the direction `ξ`
(`TauCeti.alongCurve_cauchyRiemannSection`). -/
def covariantCauchyRiemannLinearization : TangentSpace I x →L[ℝ] TangentSpace I' (u x) :=
  (2⁻¹ : ℝ) • (cov.alongMap I u ξ x +
    (J.toEndomorphism (u x)).comp ((cov.alongMap I u ξ x).comp (j.toEndomorphism x)) +
    (cov.hom cov J.toEndomorphism (u x) (ξ x)).comp ((mfderiv I I' u x).comp (j.toEndomorphism x)))

/-- The linearization through a connection, evaluated on a tangent vector:
`D ξ v = ½ (∇_v ξ + J (∇_{j v} ξ) + (∇_ξ J) (du (j v)))`. -/
theorem covariantCauchyRiemannLinearization_apply (v : TangentSpace I x) :
    covariantCauchyRiemannLinearization cov j J u ξ x v =
      (2⁻¹ : ℝ) • (cov.alongMap I u ξ x v + J (u x) (cov.alongMap I u ξ x (j x v)) +
        cov.hom cov J.toEndomorphism (u x) (ξ x) (mfderiv I I' u x (j x v))) :=
  (rfl)

/-- The linearization of the zero field vanishes. -/
@[simp]
theorem covariantCauchyRiemannLinearization_zero :
    covariantCauchyRiemannLinearization cov j J u 0 x = 0 := by
  ext v
  simp [covariantCauchyRiemannLinearization_apply]

/-- The linearization commutes with constant real scaling. -/
@[simp]
theorem covariantCauchyRiemannLinearization_const_smul (c : ℝ) :
    covariantCauchyRiemannLinearization cov j J u (c • ξ) x =
      c • covariantCauchyRiemannLinearization cov j J u ξ x := by
  ext v
  simp only [covariantCauchyRiemannLinearization_apply, CovariantDerivative.alongMap_const_smul,
    Pi.smul_apply, map_smul, _root_.smul_apply]
  module

variable {ξ η x}

/-- The linearization at `x` depends only on the germ of the field at `x`. -/
theorem covariantCauchyRiemannLinearization_congr (h : ∀ᶠ y in 𝓝 x, ξ y = η y) :
    covariantCauchyRiemannLinearization cov j J u ξ x =
      covariantCauchyRiemannLinearization cov j J u η x := by
  ext v
  rw [covariantCauchyRiemannLinearization_apply, covariantCauchyRiemannLinearization_apply,
    cov.alongMap_congr u ξ h, h.self_of_nhds]

/-- The linearization is additive on fields whose coordinate readings are differentiable. -/
theorem covariantCauchyRiemannLinearization_add
    (hξ : MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') u ξ (u x)) x)
    (hη : MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') u η (u x)) x) :
    covariantCauchyRiemannLinearization cov j J u (ξ + η) x =
      covariantCauchyRiemannLinearization cov j J u ξ x +
        covariantCauchyRiemannLinearization cov j J u η x := by
  ext v
  simp only [covariantCauchyRiemannLinearization_apply, cov.alongMap_add u ξ η hξ hη,
    Pi.add_apply, map_add, _root_.add_apply]
  module

/-- **Leibniz rule.** For a real function `g` and a field `ξ` along `u`,
`D (g ξ) = g D ξ + (∂bar g) ξ`, where `(∂bar g) ξ` is `v ↦ ½ (dg v • ξ + dg (j v) • J ξ)`. -/
theorem covariantCauchyRiemannLinearization_smul_apply {g : M → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hξ : MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') u ξ (u x)) x)
    (v : TangentSpace I x) :
    covariantCauchyRiemannLinearization cov j J u (g • ξ) x v =
      g x • covariantCauchyRiemannLinearization cov j J u ξ x v +
        (2⁻¹ : ℝ) • (mvfderiv I g x v • ξ x + mvfderiv I g x (j x v) • J (u x) (ξ x)) := by
  simp only [covariantCauchyRiemannLinearization_apply, cov.alongMap_smul u ξ g hg hξ,
    Pi.smul_apply', map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  module

/-- At a constant map with value `c`, where the fields are the maps into `T_c M'`, the
linearization is `ξ ↦ ½ (dξ + J ∘ dξ ∘ j)`, for every connection. -/
theorem covariantCauchyRiemannLinearization_const_apply (c : M') (ξ : M → TangentSpace I' c)
    (x : M) (v : TangentSpace I x) :
    letI ζ : M → E' := ξ
    letI T : E' →L[ℝ] E' := J.toEndomorphism c
    covariantCauchyRiemannLinearization cov j J (fun _ ↦ c) ξ x v =
      (2⁻¹ : ℝ) • (mvfderiv I ζ x v + T (mvfderiv I ζ x (j x v))) := by
  let ζ : M → E' := ξ
  have hcoord : sectionCoord ℝ (F := E') (V := (TangentSpace I' : M' → Type _)) (fun _ : M ↦ c)
      ξ c = ζ :=
    funext fun y ↦ (sectionCoord_apply (𝕜 := ℝ) (F := E') _ _ _ _).trans
      (continuousLinearMapAt_trivializationAt_self c (ξ y))
  have hmap (w : TangentSpace I x) :
      cov.alongMap I (fun _ ↦ c) ξ x w = mvfderiv I ζ x w := by
    rw [CovariantDerivative.alongMap_apply, mfderiv_const, _root_.zero_apply, map_zero, add_zero,
      hcoord]
    exact symmL_trivializationAt_self (I := I') c _
  rw [covariantCauchyRiemannLinearization_apply, hmap, hmap, mfderiv_const, _root_.zero_apply,
    map_zero, add_zero]
  rfl

end Definition

/-! ### Changing the connection -/

section Difference

variable {cov cov' : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' M'}
  {u : M → M'} {x : M}

/-- **Changing the connection.** For two torsion-free connections `∇` and `∇'` on the target, with
difference tensor `Δ`, the linearizations at any map `u` differ by the zeroth-order term
`Δ(ξ, ∂bar_J u)`. -/
theorem covariantCauchyRiemannLinearization_sub (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree)
    (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
    (u : M → M') (ξ : ∀ y, TangentSpace I' (u y)) (x : M) :
    covariantCauchyRiemannLinearization cov j J u ξ x -
        covariantCauchyRiemannLinearization cov' j J u ξ x =
      (cov.difference cov' (u x) (ξ x)).comp (cauchyRiemannSection j J u x) := by
  ext v
  have hc := ht.difference_apply_comm ht' (u x)
  have hmap (w : TangentSpace I x) : cov.alongMap I u ξ x w =
      cov'.alongMap I u ξ x w + cov.difference cov' (u x) (ξ x) (mfderiv I I' u x w) :=
    sub_eq_iff_eq_add'.1 (DFunLike.congr_fun (cov.alongMap_sub_alongMap cov' (J := I) u ξ x) w)
  have hhom := sub_eq_iff_eq_add'.1 (cov.hom_apply_sub_hom_apply cov cov' cov'
    (J.mdifferentiableAt_toEndomorphism (u x)) (ξ x) (mfderiv I I' u x (j x v)))
  rw [_root_.sub_apply, covariantCauchyRiemannLinearization_apply,
    covariantCauchyRiemannLinearization_apply, hmap, hmap, hhom, hc _ (ξ x), hc _ (ξ x),
    ContinuousLinearMap.comp_apply, cauchyRiemannSection_apply]
  simp only [map_add, map_smul]
  module

/-- **At a zero of the Cauchy–Riemann section the linearization does not depend on the
connection.** -/
theorem IsPseudoholomorphicAt.covariantCauchyRiemannLinearization_eq
    (hu : IsPseudoholomorphicAt j J u x) (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree)
    (ξ : ∀ y, TangentSpace I' (u y)) :
    covariantCauchyRiemannLinearization cov j J u ξ x =
      covariantCauchyRiemannLinearization cov' j J u ξ x := by
  rw [← sub_eq_zero, covariantCauchyRiemannLinearization_sub ht ht',
    hu.cauchyRiemannSection_eq_zero, ContinuousLinearMap.comp_zero]

/-- At a point where `u` is pseudoholomorphic, the linearization is complex antilinear, for every
connection on the target. -/
theorem IsPseudoholomorphicAt.covariantCauchyRiemannLinearization_apply_almostComplexStructure
    (hu : IsPseudoholomorphicAt j J u x)
    (cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _))
    (ξ : ∀ y, TangentSpace I' (u y)) (v : TangentSpace I x) :
    covariantCauchyRiemannLinearization cov j J u ξ x (j x v) =
      -J (u x) (covariantCauchyRiemannLinearization cov j J u ξ x v) := by
  have hanti := CovariantDerivative.hom_apply_apply_anticomm (cov := cov)
    (J.mdifferentiableAt_toEndomorphism (u x))
    (fun y ↦ ContinuousLinearMap.ext (J.apply_apply y)) (ξ x)
  simp only [covariantCauchyRiemannLinearization_apply, j.apply_apply, J.apply_apply, map_neg,
    map_add, map_smul, hu.mfderiv_apply_commute, hanti]
  module

end Difference

/-! ### The covariant derivative of the Cauchy–Riemann section -/

section Variation

variable {cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}
  (j : SmoothAlmostComplexStructure I M) (J : SmoothAlmostComplexStructure I' M')
  {Φ : ℝ → M → M'} {t₀ : ℝ} {x : M}

/-- **The linearization is the covariant derivative of the Cauchy–Riemann section.** Let `Φ t` be a
family of maps that is `C²` at `(t₀, x)`, with `x` an interior point, and let `ξ = ∂_t Φ(t₀, ·)` be
its variation field. For a torsion-free connection on the target, the covariant derivative at `t₀`
of `t ↦ ∂bar_J (Φ t) v` along `t ↦ Φ t x` is the linearization at `Φ t₀` in the direction `ξ`. -/
theorem alongCurve_cauchyRiemannSection (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    CovariantDerivative.alongCurve cov (fun t ↦ Φ t x)
        (fun t ↦ cauchyRiemannSection j J (Φ t) x v) t₀ =
      covariantCauchyRiemannLinearization cov j J (Φ t₀) (familyVariationField I' Φ t₀) x v := by
  let γ : ℝ → M' := fun t ↦ Φ t x
  have hbase := FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (Φ t₀ x)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ t₀ :=
    (hΦ.comp t₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt two_ne_zero
  have hs (w : TangentSpace I x) :=
    differentiableAt_sectionCoord_mfderiv_family hΦ hx w (Φ t₀ x) hbase
  have hV (w : TangentSpace I x) :=
    (mdifferentiableAt_sectionCoord_iff (F := E') γ (fun t ↦ mfderiv I I' (Φ t) x w) hγ hbase).1
      (hs w).mdifferentiableAt
  have hJ := J.mdifferentiableAt_toEndomorphism (Φ t₀ x)
  have hJV := (hJ.comp t₀ hγ).clm_bundle_apply (hV (j x v))
  simp only [cauchyRiemannSection_apply]
  rw [CovariantDerivative.alongCurve_const_smul, CovariantDerivative.alongCurve_add cov γ _ _ (hs v)
    (differentiableAt_sectionCoord _ _ hJV hbase),
    CovariantDerivative.alongCurve_clm_apply cov γ _ J.toEndomorphism hJ (hV _),
    alongCurve_mfderiv_family ht hΦ hx, alongCurve_mfderiv_family ht hΦ hx,
    covariantCauchyRiemannLinearization_apply, familyVariationField_apply]
  congr 1
  abel

/-- **At a zero the linearization is the derivative in coordinates.** For a `C²` family of maps
whose member at `t₀` is pseudoholomorphic at `x`, the linearization in the direction of the
variation field is the ordinary derivative at `t₀` of the Cauchy–Riemann section at `x`, read in the
tangent trivialization at `Φ t₀ x`. No connection appears on the right. -/
theorem covariantCauchyRiemannLinearization_eq_deriv_sectionCoord (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (hu : IsPseudoholomorphicAt j J (Φ t₀) x) (v : TangentSpace I x) :
    covariantCauchyRiemannLinearization cov j J (Φ t₀) (familyVariationField I' Φ t₀) x v =
      deriv (sectionCoord ℝ (F := E') (fun t ↦ Φ t x)
        (fun t ↦ cauchyRiemannSection j J (Φ t) x v) (Φ t₀ x)) t₀ := by
  have h0 : cauchyRiemannSection j J (Φ t₀) x v = 0 := by
    rw [hu.cauchyRiemannSection_eq_zero, _root_.zero_apply]
  rw [← alongCurve_cauchyRiemannSection j J ht hΦ hx,
    ← CovariantDerivative.alongCurveWithin_univ,
    cov.alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero _ _ h0, derivWithin_univ]

end Variation

/-! ### Comparison with the chart formula -/

section Chart

variable [I'.Boundaryless]

omit [IsManifold I ∞ M] [I'.Boundaryless] in
/-- In the preferred trivialization at `u x`, the covariant derivative at `x` of a field `ξ` along
`u` is the derivative of the coordinate reading of `ξ` plus the Christoffel form. -/
private theorem alongMap_apply_sub_christoffelForm [I.Boundaryless]
    (cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (u : M → M')
    (ξ : ∀ y, TangentSpace I' (u y)) (x : M) (v : TangentSpace I x) :
    cov.alongMap I u ξ x v - christoffelForm (Module.finBasis ℝ E') (cov.isCovariantDerivativeOn
          (s := (trivializationAt E' (TangentSpace I') (u x)).baseSet)) (u x) (ξ x)
            (mfderiv I I' u x v) =
      fderiv ℝ (sectionCoord ℝ (F := E') u ξ (u x) ∘ (extChartAt I x).symm)
        (extChartAt I x x) v := by
  rw [CovariantDerivative.alongMap_apply, mvfderiv_eq_fderiv_comp_extChartAt_symm]
  refine (add_sub_cancel_right _ _).trans ?_
  exact symmL_trivializationAt_self (I := I') (u x) _

/-- The covariant derivative of an almost complex structure `J` at `y`, read in the chart at `y`:
`(∇_v J) w - (Γ(J w, v) - J Γ(w, v)) = dJ(v) w`, with `Γ` the Christoffel form of the
connection. -/
theorem SmoothAlmostComplexStructure.hom_toEndomorphism_apply_sub_christoffelForm
    (J : SmoothAlmostComplexStructure I' M')
    (cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)) (y : M')
    (v w : TangentSpace I' y) :
    cov.hom cov J.toEndomorphism y v w -
        (christoffelForm (Module.finBasis ℝ E') (cov.isCovariantDerivativeOn
          (s := (trivializationAt E' (TangentSpace I') y).baseSet)) y (J y w) v -
        J y (christoffelForm (Module.finBasis ℝ E') (cov.isCovariantDerivativeOn
          (s := (trivializationAt E' (TangentSpace I') y).baseSet)) y w v)) =
      fderiv ℝ (J.inChart y) (extChartAt I' y y) v w := by
  let e := trivializationAt E' (TangentSpace I') y
  have hX : MDiffAt (T% (FiberBundle.extend E' w)) y := FiberBundle.mdifferentiableAt_extend I' E' w
  have hJX := J.mdifferentiableAt_apply hX
  have hd : DifferentiableAt ℝ (J.inChart y) (extChartAt I' y y) :=
    (J.contDiffAt_inChart y (mem_extChartAt_target y)).differentiableAt (by simp)
  -- Near `y`, the two sections read in the chart are `w` and `J' w`.
  have hnear : ∀ᶠ z in 𝓝 (extChartAt I' y y), (extChartAt I' y).symm z ∈ e.baseSet :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds y) fun z hz ↦
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E', w₀ = w := ⟨w, rfl⟩
  have hext {z : M'} (hz : z ∈ e.baseSet) : FiberBundle.extend E' w z = e.symmL ℝ z w₀ := by
    rw [extend_eq_trivializationAt_symm (I := I'), e.symmL_apply hz, hw₀]
  have hcX : sectionCoord ℝ (F := E') id (FiberBundle.extend E' w) y ∘ (extChartAt I' y).symm
      =ᶠ[𝓝 (extChartAt I' y y)] fun _ ↦ w₀ := by
    filter_upwards [hnear] with z hz
    rw [comp_apply, sectionCoord_apply, hext hz]
    exact e.continuousLinearMapAt_symmL hz w₀
  have hcJ : sectionCoord ℝ (F := E') id (fun z ↦ J z (FiberBundle.extend E' w z)) y ∘
      (extChartAt I' y).symm =ᶠ[𝓝 (extChartAt I' y y)] fun z ↦ J.inChart y z w₀ := by
    filter_upwards [hnear] with z hz
    rw [comp_apply, sectionCoord_apply, hext hz, J.inChart_def]
    rfl
  have hhom := CovariantDerivative.hom_apply cov cov (J.mdifferentiableAt_toEndomorphism y) hX v
  let X : ∀ z : M', TangentSpace I' z := FiberBundle.extend E' w
  have h1 := alongMap_apply_sub_christoffelForm cov id X y v
  have h2 := alongMap_apply_sub_christoffelForm cov id (fun z ↦ J z (X z)) y v
  rw [cov.alongMap_id hX, mfderiv_id] at h1
  rw [cov.alongMap_id hJX, mfderiv_id] at h2
  erw [hcX.fderiv_eq, fderiv_fun_const] at h1
  erw [hcJ.fderiv_eq, fderiv_clm_apply hd (by fun_prop), fderiv_fun_const] at h2
  have hXy : X y = w := FiberBundle.extend_apply_self E' w
  let Γ : E' →L[ℝ] E' →L[ℝ] E' := christoffelForm (Module.finBasis ℝ E')
    (cov.isCovariantDerivativeOn (s := e.baseSet)) y
  have h1' : cov (FiberBundle.extend E' w) y v = Γ w v :=
    (sub_eq_zero.1 h1).trans (congrArg (fun a : E' ↦ Γ a v) hXy)
  rw [FiberBundle.extend_apply_self] at hhom
  rw [hhom]
  let T : E' →L[ℝ] E' := J.toEndomorphism y
  let P : E' := cov (fun z ↦ J z (FiberBundle.extend E' w z)) y v
  replace h2 := (congrArg (fun a : E' ↦ P - Γ (T a) v) hXy).symm.trans h2
  subst hw₀
  have key (B : E' →L[ℝ] E') (C : E' →L[ℝ] E' →L[ℝ] E') (a b : E') :
      (B ∘L (0 : E' →L[ℝ] E') + C.flip b) a = C a b := by simp
  have hsub (p a b : E') : p - b - (a - b) = p - a := sub_sub_sub_cancel_right p a b
  exact (congrArg (fun a : E' ↦ P - T a - (Γ (T w₀) v - T (Γ w₀ v))) h1').trans
    ((hsub P (Γ (T w₀) v) (T (Γ w₀ v))).trans (h2.trans (key _ _ v w₀)))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I', M'⟯) (J : SmoothAlmostComplexStructure I' M')
  {cov : CovariantDerivative I' E' (TangentSpace I' : M' → Type _)}

/-- The pointwise algebra comparing the two formulas for the linearization: the Christoffel terms
cancel by symmetry and `T² = -1`, and the others agree since `A e` and `T` anticommute. -/
private theorem covariant_eq_chart_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F →L[ℝ] F} {Γ A : F →L[ℝ] F →L[ℝ] F} (hT : ∀ a, T (T a) = -a) (hΓ : ∀ a b, Γ a b = Γ b a)
    (hA : ∀ d a, A d (T a) = -T (A d a)) (e a b d : F) :
    (2⁻¹ : ℝ) • (a + Γ e d + T (b + Γ e (T d)) +
      (A e (T d) + (Γ (T (T d)) e - T (Γ (T d) e)))) = (2⁻¹ : ℝ) • T (b - T a - A e d) := by
  rw [hΓ (T (T d)) e, hΓ (T d) e, hT, hA, map_sub, map_sub, hT, map_neg, map_add]
  module

/-- **The linearization through a torsion-free connection is the chart linearization** at a point
where the curve is pseudoholomorphic, for every field `ξ` along the curve. -/
theorem covariantCauchyRiemannLinearization_apply_eq_normalized (ht : cov.IsTorsionFree) {x : S}
    (hf : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (ξ : ∀ y, TangentSpace I' (f y)) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    covariantCauchyRiemannLinearization cov (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
        J f ξ x v = normalizedManifoldCauchyRiemannLinearization f J ξ x v := by
  have hwx : writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt I' (f x) (f x) := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hξx : sectionCoord ℝ (F := E') f ξ (f x) x = ξ x :=
    (sectionCoord_apply (𝕜 := ℝ) (F := E') (f : S → M') ξ (f x) x).trans
      (continuousLinearMapAt_trivializationAt_self (f x) (ξ x))
  have hcomm (w : TangentSpace 𝓘(ℝ, ℂ) x) := hf.mfderiv_apply_commute w
  -- The Christoffel form, the chart derivative of `ξ` and that of `J`, on the model space `E'`.
  let Γ : E' →L[ℝ] E' →L[ℝ] E' := christoffelForm (Module.finBasis ℝ E')
    (cov.isCovariantDerivativeOn (s := (trivializationAt E' (TangentSpace I') (f x)).baseSet)) (f x)
  let T : E' →L[ℝ] E' := J.toEndomorphism (f x)
  let A : E' →L[ℝ] E' →L[ℝ] E' := fderiv ℝ (J.inChart (f x)) (extChartAt I' (f x) (f x))
  let L : ℂ →L[ℝ] E' := fderiv ℝ (sectionCoord ℝ (F := E') f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
    (extChartAt 𝓘(ℝ, ℂ) x x)
  have hT (a : E') : T (T a) = -a := J.apply_apply (f x) a
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hΓ (a b : E') : Γ a b = Γ b a :=
    christoffelForm_comm ht (Module.finBasis ℝ E') (f x) (mem_extChartAt_source (f x)) a b
  have hA (d a : E') : A d (T a) = -T (A d a) := by
    have h := J.fderivWithin_inChart_apply_apply (f x) d a
    rw [I'.range_eq_univ, fderivWithin_univ, J.inChart_extChartAt_self] at h
    exact h
  have hmap (w : TangentSpace 𝓘(ℝ, ℂ) x) : cov.alongMap 𝓘(ℝ, ℂ) f ξ x w =
      L w + Γ (ξ x) (mfderiv 𝓘(ℝ, ℂ) I' f x w) :=
    sub_eq_iff_eq_add.1 (alongMap_apply_sub_christoffelForm cov f ξ x w)
  have hhom (a : E') : cov.hom cov J.toEndomorphism (f x) (ξ x) a =
      A (ξ x) a + (Γ (T a) (ξ x) - T (Γ a (ξ x))) :=
    sub_eq_iff_eq_add.1 (J.hom_toEndomorphism_apply_sub_christoffelForm cov (f x) (ξ x) a)
  let d : E' := mfderiv 𝓘(ℝ, ℂ) I' f x v
  let z : ℂ := v
  have hl : covariantCauchyRiemannLinearization cov
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f ξ x v =
      ((2⁻¹ : ℝ) • (L z + Γ (ξ x) d + T (L (Complex.I * z) + Γ (ξ x) (T d)) +
        (A (ξ x) (T d) + (Γ (T (T d)) (ξ x) - T (Γ (T d) (ξ x))))) : E') := by
    rw [covariantCauchyRiemannLinearization_apply, hmap, hmap, hcomm,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
    exact congrArg (fun a : E' ↦ (2⁻¹ : ℝ) • (L z + Γ (ξ x) d + T (L (Complex.I * z) +
      Γ (ξ x) (T d)) + a)) (hhom (T d))
  have hr : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f)
      (sectionCoord ℝ (F := E') f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
      (extChartAt 𝓘(ℝ, ℂ) x x) z = (2⁻¹ : ℝ) • T (L (Complex.I * z) - T (L z) - A (ξ x) d) := by
    rw [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply, hwx,
      J.inChart_extChartAt_self, hf.mdifferentiableAt.fderiv_writtenInExtChartAt]
    exact congrArg (fun a : E' ↦ (2⁻¹ : ℝ) • T (L (Complex.I * z) - T (L z) - A a d))
      ((congrArg (sectionCoord ℝ (F := E') f ξ (f x)) (extChartAt_to_inv x)).trans hξx)
  exact hl.trans ((covariant_eq_chart_aux hT hΓ hA (ξ x) (L z) (L (Complex.I * z)) d).trans
    (hr.symm.trans (normalizedManifoldCauchyRiemannLinearization_apply f J ξ x v).symm))

/-- **The linearized Cauchy–Riemann operator through a torsion-free connection.** At a point where
the curve `f` is pseudoholomorphic, the linearized operator `D_f` on the sections of `f^*(TM', J)`,
read in the real bundle `f *ᵖ TM'`, is
`D_f ξ = ½ (∇ξ + J(f) ∘ ∇ξ ∘ i + (∇_ξ J)(f) ∘ df ∘ i)` for every torsion-free connection `∇` on the
target (McDuff–Salamon, Proposition 3.1.1). -/
theorem fiberEquiv_linearizedCauchyRiemannOperator_eq_covariant (ht : cov.IsTorsionFree) {x : S}
    (hf : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (J.pullbackComplexStructure f).fiberEquiv x (linearizedCauchyRiemannOperator f J ξ x v) =
      covariantCauchyRiemannLinearization cov (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
        J f (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ y)) x v := by
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply]
  exact (covariantCauchyRiemannLinearization_apply_eq_normalized f J ht hf _ v).symm

end Chart

end TauCeti
