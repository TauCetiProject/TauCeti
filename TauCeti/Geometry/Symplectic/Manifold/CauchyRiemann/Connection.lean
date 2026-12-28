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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Difference
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Hom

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
* **It is the coordinate derivative at a zero.** Where `Φ t₀` is pseudoholomorphic, `D ξ` is also
  the ordinary derivative at `t₀` of `∂bar_J (Φ t)` read in the tangent trivialization
  (`TauCeti.hasDerivAt_sectionCoord_cauchyRiemannSection`).
* **Dependence on the connection.** For two torsion-free connections with difference tensor `Δ`,
  the operators differ by the zeroth-order term `Δ(ξ, ∂bar_J u)`
  (`TauCeti.covariantCauchyRiemannLinearization_sub_covariantCauchyRiemannLinearization`). So
  where `u` is pseudoholomorphic `D` is the same for all torsion-free `∇`
  (`TauCeti.IsPseudoholomorphicAt.covariantCauchyRiemannLinearization_eq`).
* **Comparison with the chart formula.** For a torsion-free `∇`, where a smooth curve `f` from a
  Riemann surface is pseudoholomorphic, `D` is the linearization
  `TauCeti.normalizedManifoldCauchyRiemannLinearization` defined by the preferred charts
  (`covariantCauchyRiemannLinearization_apply_eq_normalizedManifoldCauchyRiemannLinearization`),
  hence the linearized operator `D_f` on the complex bundle `f^*(TM', J)`
  (`TauCeti.fiberEquiv_linearizedCauchyRiemannOperator_eq_covariantCauchyRiemannLinearization`).
  At the centre of the chart, `∇ξ` is `dξ + Γ(ξ, df)`
  (`CovariantDerivative.alongMap_apply_sub_christoffelForm`) and
  `(∇_v J) w = dJ(v) w + Γ(J w, v) - J Γ(w, v)`
  (`CovariantDerivative.hom_apply_apply_sub_christoffelForm`), and the Christoffel terms of `D`
  add up to `Γ(ξ, ∂bar_J f)`, which vanishes.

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

/-- The linearization commutes with negation. -/
@[simp]
theorem covariantCauchyRiemannLinearization_neg :
    covariantCauchyRiemannLinearization cov j J u (-ξ) x =
      -covariantCauchyRiemannLinearization cov j J u ξ x := by
  rw [← neg_one_smul ℝ ξ, covariantCauchyRiemannLinearization_const_smul, neg_one_smul]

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

/-- The linearization commutes with subtraction of fields whose coordinate readings are
differentiable. -/
theorem covariantCauchyRiemannLinearization_sub
    (hξ : MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') u ξ (u x)) x)
    (hη : MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') u η (u x)) x) :
    covariantCauchyRiemannLinearization cov j J u (ξ - η) x =
      covariantCauchyRiemannLinearization cov j J u ξ x -
        covariantCauchyRiemannLinearization cov j J u η x := by
  ext v
  simp only [covariantCauchyRiemannLinearization_apply, cov.alongMap_sub u ξ η hξ hη,
    Pi.sub_apply, map_sub, _root_.sub_apply]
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
  -- The sides agree once the `letI`s `ζ`, `T` and the coercion `J c = J.toEndomorphism c` unfold.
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
theorem covariantCauchyRiemannLinearization_sub_covariantCauchyRiemannLinearization
    (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree)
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

/-- **At a zero of the Cauchy–Riemann section the linearization is the same for all torsion-free
connections.** -/
theorem IsPseudoholomorphicAt.covariantCauchyRiemannLinearization_eq
    (hu : IsPseudoholomorphicAt j J u x) (ht : cov.IsTorsionFree) (ht' : cov'.IsTorsionFree)
    (ξ : ∀ y, TangentSpace I' (u y)) :
    covariantCauchyRiemannLinearization cov j J u ξ x =
      covariantCauchyRiemannLinearization cov' j J u ξ x := by
  rw [← sub_eq_zero,
    covariantCauchyRiemannLinearization_sub_covariantCauchyRiemannLinearization ht ht',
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

omit [FiniteDimensional ℝ E'] in
/-- For a family of maps that is `C²` at `(t₀, x)`, with `x` an interior point, the field
`t ↦ dΦ_t w` along `t ↦ Φ t x` is differentiable at `t₀`, as a curve in `TM'`. -/
private theorem mdifferentiableAt_mfderiv_family
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (w : TangentSpace I x) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I'.tangent
      (fun t ↦ (⟨Φ t x, mfderiv I I' (Φ t) x w⟩ : TangentBundle I' M')) t₀ := by
  have hbase := FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (Φ t₀ x)
  exact (mdifferentiableAt_sectionCoord_iff (F := E') (fun t ↦ Φ t x)
    (fun t ↦ mfderiv I I' (Φ t) x w)
    ((hΦ.comp t₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt two_ne_zero)
    hbase).1 (differentiableAt_sectionCoord_mfderiv_family hΦ hx w (Φ t₀ x) hbase).mdifferentiableAt

omit [FiniteDimensional ℝ E'] in
/-- For a family of maps that is `C²` at `(t₀, x)`, with `x` an interior point, the field
`t ↦ J (dΦ_t w)` along `t ↦ Φ t x`, read in the tangent trivialization at `Φ t₀ x`, is
differentiable at `t₀`. -/
private theorem differentiableAt_sectionCoord_toEndomorphism_mfderiv_family
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (w : TangentSpace I x) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E') (fun t ↦ Φ t x)
      (fun t ↦ J.toEndomorphism (Φ t x) (mfderiv I I' (Φ t) x w)) (Φ t₀ x)) t₀ := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun t ↦ Φ t x) t₀ :=
    (hΦ.comp t₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt two_ne_zero
  exact differentiableAt_sectionCoord _ _
    (((J.mdifferentiableAt_toEndomorphism (Φ t₀ x)).comp t₀ hγ).clm_bundle_apply
      (mdifferentiableAt_mfderiv_family hΦ hx w))
    (FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (Φ t₀ x))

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
  simp only [cauchyRiemannSection_apply]
  rw [CovariantDerivative.alongCurve_const_smul, CovariantDerivative.alongCurve_add cov γ _ _
    (differentiableAt_sectionCoord_mfderiv_family hΦ hx v (Φ t₀ x) hbase)
    (differentiableAt_sectionCoord_toEndomorphism_mfderiv_family J hΦ hx (j x v)),
    CovariantDerivative.alongCurve_clm_apply cov γ _ J.toEndomorphism
      (J.mdifferentiableAt_toEndomorphism (Φ t₀ x)) (mdifferentiableAt_mfderiv_family hΦ hx _),
    alongCurve_mfderiv_family ht hΦ hx, alongCurve_mfderiv_family ht hΦ hx,
    covariantCauchyRiemannLinearization_apply, familyVariationField_apply]
  congr 1
  abel

/-- **At a zero the linearization is the derivative in coordinates.** For a torsion-free connection
and a family of maps that is `C²` at `(t₀, x)`, with `x` an interior point, whose member at `t₀` is
pseudoholomorphic at `x`, the linearization in the direction of the variation field is the ordinary
derivative at `t₀` of the Cauchy–Riemann section at `x`, read in the tangent trivialization at
`Φ t₀ x`. So all torsion-free connections give the same value there. -/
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

/-- **The derivative of the Cauchy–Riemann section at a zero.** For a torsion-free connection and a
family of maps that is `C²` at `(t₀, x)`, with `x` an interior point, whose member at `t₀` is
pseudoholomorphic at `x`, the Cauchy–Riemann section at `x`, read in the tangent trivialization at
`Φ t₀ x`, is differentiable at `t₀`, with derivative the linearization in the direction of the
variation field. -/
theorem hasDerivAt_sectionCoord_cauchyRiemannSection (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I' 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (hu : IsPseudoholomorphicAt j J (Φ t₀) x) (v : TangentSpace I x) :
    HasDerivAt (sectionCoord ℝ (F := E') (fun t ↦ Φ t x)
        (fun t ↦ cauchyRiemannSection j J (Φ t) x v) (Φ t₀ x))
      (covariantCauchyRiemannLinearization cov j J (Φ t₀) (familyVariationField I' Φ t₀) x v)
      t₀ := by
  rw [covariantCauchyRiemannLinearization_eq_deriv_sectionCoord j J ht hΦ hx hu v]
  refine DifferentiableAt.hasDerivAt ?_
  have hbase := FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace I') (Φ t₀ x)
  refine (((differentiableAt_sectionCoord_mfderiv_family hΦ hx v (Φ t₀ x) hbase).add
    (differentiableAt_sectionCoord_toEndomorphism_mfderiv_family J hΦ hx (j x v))).const_smul
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  simp only [sectionCoord_apply, cauchyRiemannSection_apply, Pi.add_apply, Pi.smul_apply,
    map_add, map_smul]

end Variation

/-! ### Comparison with the chart formula -/

section Chart

variable [I'.Boundaryless]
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
theorem covariantCauchyRiemannLinearization_apply_eq_normalizedManifoldCauchyRiemannLinearization
    (ht : cov.IsTorsionFree) {x : S}
    (hf : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (ξ : ∀ y, TangentSpace I' (f y)) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    covariantCauchyRiemannLinearization cov (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
        J f ξ x v = normalizedManifoldCauchyRiemannLinearization f J ξ x v := by
  have hξx : sectionCoord ℝ (F := E') f ξ (f x) x = ξ x :=
    (sectionCoord_apply (𝕜 := ℝ) (F := E') (f : S → M') ξ (f x) x).trans
      (continuousLinearMapAt_trivializationAt_self (f x) (ξ x))
  -- The Christoffel form, the chart derivative of `ξ` and that of `J`, on the model space `E'`.
  let Γ : E' →L[ℝ] E' →L[ℝ] E' := christoffelForm (Module.finBasis ℝ E')
    (cov.isCovariantDerivativeOn (s := (trivializationAt E' (TangentSpace I') (f x)).baseSet)) (f x)
  let T : E' →L[ℝ] E' := J.toEndomorphism (f x)
  let A : E' →L[ℝ] E' →L[ℝ] E' := fderiv ℝ (J.inChart (f x)) (extChartAt I' (f x) (f x))
  let L : ℂ →L[ℝ] E' := fderiv ℝ (sectionCoord ℝ (F := E') f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
    (extChartAt 𝓘(ℝ, ℂ) x x)
  have hT (a : E') : T (T a) = -a := J.apply_apply (f x) a
  have : IsManifold I' (minSmoothness ℝ 2) M' :=
    (minSmoothness_of_isRCLikeNormedField (𝕜 := ℝ)).symm ▸ inferInstance
  have hΓ (a b : E') : Γ a b = Γ b a :=
    christoffelForm_comm ht (Module.finBasis ℝ E') (f x) (mem_extChartAt_source (f x)) a b
  have hA (d a : E') : A d (T a) = -T (A d a) := by
    simpa only [I'.range_eq_univ, fderivWithin_univ, J.inChart_extChartAt_self] using
      J.fderivWithin_inChart_apply_apply (f x) d a
  have hmap (w : TangentSpace 𝓘(ℝ, ℂ) x) : cov.alongMap 𝓘(ℝ, ℂ) f ξ x w =
      L w + Γ (ξ x) (mfderiv 𝓘(ℝ, ℂ) I' f x w) :=
    sub_eq_iff_eq_add.1 (cov.alongMap_apply_sub_christoffelForm f ξ x w)
  have hhom (a : E') : cov.hom cov J.toEndomorphism (f x) (ξ x) a =
      A (ξ x) a + (Γ (T a) (ξ x) - T (Γ a (ξ x))) := by
    have h := cov.hom_apply_apply_sub_christoffelForm (J.mdifferentiableAt_toEndomorphism (f x))
      (ξ x) a
    -- The coordinate reading of `J` in the chart at `f x` is `J.inChart (f x)`.
    rw [← funext (J.inChart_def (f x))] at h
    exact sub_eq_iff_eq_add.1 h
  let d : E' := mfderiv 𝓘(ℝ, ℂ) I' f x v
  let z : ℂ := v
  have hl : covariantCauchyRiemannLinearization cov
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f ξ x v =
      ((2⁻¹ : ℝ) • (L z + Γ (ξ x) d + T (L (Complex.I * z) + Γ (ξ x) (T d)) +
        (A (ξ x) (T d) + (Γ (T (T d)) (ξ x) - T (Γ (T d) (ξ x))))) : E') := by
    rw [covariantCauchyRiemannLinearization_apply, hmap, hmap, hf.mfderiv_apply_commute,
      SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]
    -- `rw [hhom (T d)]` finds no match: the goal applies `J (f x)` with the instances of
    -- `TangentSpace I' (f x)`, `T d` with those of `E'`. The two terms agree by unfolding.
    exact congrArg (fun a : E' ↦ (2⁻¹ : ℝ) • (L z + Γ (ξ x) d + T (L (Complex.I * z) +
      Γ (ξ x) (T d)) + a)) (hhom (T d))
  have hr : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f)
      (sectionCoord ℝ (F := E') f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
      (extChartAt 𝓘(ℝ, ℂ) x x) z = (2⁻¹ : ℝ) • T (L (Complex.I * z) - T (L z) - A (ξ x) d) := by
    rw [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), J.inChart_extChartAt_self,
      hf.mdifferentiableAt.fderiv_writtenInExtChartAt]
    -- `rw [extChartAt_to_inv x, hξx]` fails: its motive is not type correct, since it retypes
    -- `J (f x)` from `TangentSpace I' (f x)` to `E'`. The sides agree up to the `let`s.
    exact congrArg (fun a : E' ↦ (2⁻¹ : ℝ) • T (L (Complex.I * z) - T (L z) - A a d))
      ((congrArg (sectionCoord ℝ (F := E') f ξ (f x)) (extChartAt_to_inv x)).trans hξx)
  exact hl.trans ((covariant_eq_chart_aux hT hΓ hA (ξ x) (L z) (L (Complex.I * z)) d).trans
    (hr.symm.trans (normalizedManifoldCauchyRiemannLinearization_apply f J ξ x v).symm))

/-- **The linearized Cauchy–Riemann operator through a torsion-free connection.** At a point where
the curve `f` is pseudoholomorphic, the linearized operator `D_f` on the sections of `f^*(TM', J)`,
read in the real bundle `f *ᵖ TM'`, is
`D_f ξ = ½ (∇ξ + J(f) ∘ ∇ξ ∘ i + (∇_ξ J)(f) ∘ df ∘ i)` for every torsion-free connection `∇` on the
target (McDuff–Salamon, Proposition 3.1.1). -/
theorem fiberEquiv_linearizedCauchyRiemannOperator_eq_covariantCauchyRiemannLinearization
    (ht : cov.IsTorsionFree) {x : S}
    (hf : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f x)
    (ξ : ∀ y, (J.pullbackComplexStructure f).Fiber y) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (J.pullbackComplexStructure f).fiberEquiv x (linearizedCauchyRiemannOperator f J ξ x v) =
      covariantCauchyRiemannLinearization cov (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
        J f (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ y)) x v := by
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply]
  exact (covariantCauchyRiemannLinearization_apply_eq_normalizedManifoldCauchyRiemannLinearization
    f J ht hf _ v).symm

end Chart

end TauCeti
