/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Variation
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The linearized Floer operator in a symplectic chart

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, and let `φ : M → V` be
a map into a vector space with a constant symplectic form `ω₀` whose differential at the points
`y` near a point of `M` is surjective and pulls `ω₀` back to `ω`,

`ω_y(v, w) = ω₀(dφ_y v, dφ_y w)`,

as a Darboux chart of a symplectic manifold
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`) does on its source.
Read the Floer data in the chart: Hamiltonians `K'(z, ·)` on `V` with `K(z, ·) = K'(z, ·) ∘ φ`
near the point, and endomorphisms `J'(z, ·)` of `V` with `dφ_y ∘ J(z, y) = J'(z, φ y) ∘ dφ_y`.
This file shows that the intrinsic Floer operator on `M`
(`TauCeti.SmoothTwoForm.floerOperator`) and, at a solution, its covariant linearization
(`TauCeti.SmoothTwoForm.floerLinearization`) are carried by `dφ` to the Floer operator
`TauCeti.SymplecticForm.floerOperator` and the linearization
`TauCeti.SymplecticForm.floerLinearization` of the coordinate equation on `(V, ω₀)`.

* **The Floer operator.** At a point `z` with `u z` where the chart has these properties, the
  coordinate map `φ ∘ u` has Floer operator `dφ_(u z)` applied to the Floer operator of `u`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerOperator_comp`). This adds the `J`-term to
  `TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`, which compares
  `d(φ ∘ u) - X_K'` with `dφ (du - X_K)` and involves no `J`: the chart hypothesis
  `dφ ∘ J = J' ∘ dφ` carries `J (∂_t u - X_Kt)` across.
* **The linearization at a solution.** Let `u_a` be a jointly `C²` family of maps whose member
  `u_q` solves the Floer equation at `z`, let `ξ = ∂_a u_a` at `a = q` be its variation field and
  let `∇` be any torsion-free connection on `M`. Then

  `dφ (D_(u_q) ξ) = D'_(φ ∘ u_q) (dφ ξ)`,

  where `D` is the covariant linearization on `M` and `D'` the linearization of the coordinate
  Floer operator, applied to the variation field `∂_a (φ ∘ u_a)` of the coordinate family
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerLinearization_comp`). The connection does not
  appear on the right: at a solution the covariant linearization is the derivative of the Floer
  operator of the family read in a trivialization
  (`TauCeti.SmoothTwoForm.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero`),
  and since the operator vanishes at `a = q`, applying the differentials `dφ_(u_a z)` to it and
  differentiating gives `dφ` applied to that derivative
  (`TauCeti.Manifold.hasDerivAt_clm_apply_of_eq_zero`). Away from a solution the identity fails
  in general: two torsion-free connections give linearizations differing by a term in the value
  of the operator (`TauCeti.SmoothTwoForm.floerLinearization_sub_floerLinearization`).

* **Every vector field.** For a smooth partial diffeomorphism `φ` onto an open subset of `V`, as a
  Darboux chart is, the identity holds for every vector field `ξ` along a solution `u` whose
  reading `Ξ = dφ ξ` in the chart is `C²`: `dφ (D_u ξ) = D'_(φ ∘ u) Ξ` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq`).
  Indeed `ξ` is the variation field of the family `φ⁻¹ (φ ∘ u + a Ξ)`, which is `u` at `a = 0`
  (`PartialDiffeomorph.exists_family_curveVelocity_eq`),
  and the covariant linearization at `z` only depends on the germ of the field at `z`
  (`TauCeti.SmoothTwoForm.floerLinearization_congr_of_eventuallyEq`).
  For a cylindrical datum `K = H_t dt`, read in the chart as `K' = H'_t dt`, the regularity of the
  Hamiltonian vector fields is discharged from that of `H'_t` at the single time `t = z.2`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_floerLinearization_eq_of_cylindrical`), and
  `φ ∘ u` then solves the coordinate equation at `z`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerOperator_comp_eq_zero_of_cylindrical`).
* **Frames.** For a frame `Φ w : F → T_(u w) M` along `u` read in the chart as `Ψ = dφ ∘ Φ`, the
  linearization of the field `Φ e` is read as `(C Ψ + ∂_s Ψ + J' ∂_t Ψ) e`, where `C` is the
  zeroth-order part `TauCeti.SymplecticForm.floerLinearizationCoeff` of the linearization of the
  coordinate equation
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerLinearization_frame_comp_of_partialDiffeomorph`).
  This is the zeroth-order term of the operator `∂_s + J' ∂_t + C` read in the frame `Ψ`, the
  coefficient field through which the Fredholm theory of the linearized operator on a
  vector-space target reads it in unitary frames
  (`TauCeti.Geometry.Symplectic.Floer.Sobolev.FrameFredholm`).

So the linearized operator at a solution with values in a symplectic chart is, in the chart, the
linearized operator `TauCeti.SymplecticForm.floerLinearization` of a Floer equation on a
symplectic vector space, the operator whose Fredholm and transversality theory is developed for
a vector-space target, as in `TauCeti.SymplecticForm.fderiv_floerOperator_apply`. This holds on
every vector field, and in every frame, along the part of a solution lying in the chart, such as
an end of a Floer cylinder or pair of pants converging to an orbit in a Darboux chart.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.1 and Section 8.1 (the linearized operator and
  its independence of the connection at a solution).
-/

public section

open Bundle Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {φ : M → V}
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {J' : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → M → ℝ} {Ks' Kt' : ℝ × ℝ → V → ℝ}

/-- **The Floer operator in a symplectic chart.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`, let `J'` be the endomorphisms `J`
read in the chart at `u z`, `dφ ∘ J(z, u z) = J'(z, φ (u z)) ∘ dφ`. Then the Floer operator of the
coordinate map `φ ∘ u` for `ω₀` is the differential of `φ` applied to the Floer operator of `u`
for `ω`. -/
theorem floerOperator_comp (hω : ω.IsNondegenerate) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z)) (hsurj : Surjective (mvfderiv I φ (u z)))
    (hform : ∀ v w : TangentSpace I (u z),
      ω.eval₂ (u z) v w = ω₀ (mvfderiv I φ (u z) v) (mvfderiv I φ (u z) w))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hKs' : DifferentiableAt ℝ (Ks' z) (φ (u z))) (hKt' : DifferentiableAt ℝ (Kt' z) (φ (u z)))
    (hJ : ∀ v, mvfderiv I φ (u z) (J z (u z) v) = J' z (φ (u z)) (mvfderiv I φ (u z) v)) :
    ω₀.floerOperator J' Ks' Kt' (φ ∘ u) z = mvfderiv I φ (u z) (ω.floerOperator J Ks Kt u z) := by
  rw [ω.floerOperator_eq J Ks Kt hu, SymplecticForm.floerOperator_eq_perturbedFDeriv,
    hω.perturbedFDeriv_comp hu hφ hsurj hform hKs hKt hKs' hKt', map_add, hJ]
  simp only [ContinuousLinearMap.comp_apply, comp_apply]

/-- Near a parameter `q`, the Floer operator of the coordinate family `φ ∘ u_a` is `dφ` applied
to the Floer operator of `u_a`, under the hypotheses of `floerLinearization_comp`. -/
private theorem eventually_floerOperator_comp (hω : ω.IsNondegenerate) {u : ℝ → ℝ × ℝ → M}
    {q : ℝ} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, z))
    (hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u q z))
    (hchart : ∀ᶠ y in 𝓝 (u q z), Surjective (mvfderiv I φ y) ∧
      (∀ v w : TangentSpace I y, ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w)) ∧
      ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : Ks z =ᶠ[𝓝 (u q z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u q z)] Kt' z ∘ φ)
    (hKs' : ContDiffAt ℝ 2 (Ks' z) (φ (u q z))) (hKt' : ContDiffAt ℝ 2 (Kt' z) (φ (u q z))) :
    ∀ᶠ a in 𝓝 q, ω₀.floerOperator J' Ks' Kt' (φ ∘ u a) z =
      mvfderiv I φ (u a z) (ω.floerOperator J Ks Kt (u a) z) := by
  have hz : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun a : ℝ ↦ (a, z)) q :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun a ↦ u a z) q := hu.comp q hz
  have hγc : ContinuousAt (fun a ↦ u a z) q := hγ.continuousAt
  have hun : ∀ᶠ a in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (a, z) :=
    hz.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)
  have hφn := hγc.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ)
  have hφc : ContinuousAt (fun a ↦ φ (u a z)) q := hφ.continuousAt.comp (f := fun a ↦ u a z) hγc
  have hKsn := hφc.eventually (hKs'.eventually (by simp))
  have hKtn := hφc.eventually (hKt'.eventually (by simp))
  filter_upwards [hun, hφn, hKsn, hKtn, hγc.eventually hchart,
    hγc.eventually hKs.eventuallyEq_nhds, hγc.eventually hKt.eventuallyEq_nhds]
    with a hua hφa hKsa hKta ⟨hsurj, hform, hJa⟩ hKsa' hKta'
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun w : ℝ × ℝ ↦ (a, w)) z :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact hω.floerOperator_comp ((hua.comp z hs).mdifferentiableAt (by simp))
    (hφa.mdifferentiableAt (by simp)) hsurj hform hKsa' hKta' (hKsa.differentiableAt (by simp))
    (hKta.differentiableAt (by simp)) hJa

/-- **The linearized Floer operator in a symplectic chart.** Let `u_a` be a jointly `C²` family
of maps whose member `u_q` solves the Floer equation for `ω` at `z`, and let `φ` be `C²` at
`u_q z` with surjective differential pulling `ω₀` back to `ω` at every point near `u_q z`, where
it also carries the endomorphisms `J z` to `J' z`. Let the Hamiltonians `Ks z`, `Kt z` agree near
`u_q z` with `Ks' z ∘ φ`, `Kt' z ∘ φ`. Then for every torsion-free connection the differential of
`φ` carries the covariant linearization at `u_q` of the variation field of the family to the
linearization of the coordinate Floer operator at `φ ∘ u_q` of the variation field of the
coordinate family `φ ∘ u_a`. -/
theorem floerLinearization_comp (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, z))
    (hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u q z))
    (hchart : ∀ᶠ y in 𝓝 (u q z), Surjective (mvfderiv I φ y) ∧
      (∀ v w : TangentSpace I y, ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w)) ∧
      ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : Ks z =ᶠ[𝓝 (u q z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u q z)] Kt' z ∘ φ)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u q z))
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u q z))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u q z))
    (hJ' : DifferentiableAt ℝ (J' z) (φ (u q z)))
    (hKs' : ContDiffAt ℝ 2 (Ks' z) (φ (u q z))) (hKt' : ContDiffAt ℝ 2 (Kt' z) (φ (u q z)))
    (hF : ω.floerOperator J Ks Kt (u q) z = 0) :
    mvfderiv I φ (u q z)
        (ω.floerLinearization cov J Ks Kt (u q) (fun w ↦ curveVelocity I (fun a ↦ u a w) q) z) =
      ω₀.floerLinearization J' Ks' Kt' (φ ∘ u q) (fun w ↦ deriv (fun a ↦ φ (u a w)) q) z := by
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun a ↦ u a z) q :=
    hu.comp q (contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const))
  have hγc : ContinuousAt (fun a ↦ u a z) q := hγ.continuousAt
  have hnear := eventually_floerOperator_comp hω hu hφ hchart hKs hKt hKs' hKt'
  -- The intrinsic side: `dφ` of the operator differentiates to `dφ` of the linearization.
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u q z)
  have hW := (differentiableAt_sectionCoord _ _
    (ω.mdifferentiableAt_floerOperator J Ks Kt hu hJ hXs hXt) hbase).hasDerivAt
  have hA : ContinuousAt (fun a ↦ TotalSpace.mk' (E →L[ℝ] V)
      (E := fun x ↦ TangentSpace I x →L[ℝ] V) (u a z) (mvfderiv I φ (u a z))) q :=
    (hφ.contMDiffAt_totalSpaceMk_mvfderiv (n := 1)).continuousAt.comp (f := fun a ↦ u a z) hγc
  have hint := hasDerivAt_clm_apply_of_eq_zero (fun a ↦ u a z)
    (fun a ↦ ω.floerOperator J Ks Kt (u a) z) (fun a ↦ mvfderiv I φ (u a z)) hA hW hF
  rw [symmL_trivializationAt_self,
    ← ω.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero cov htor J Ks Kt hu hJ
      hXs hXt hF] at hint
  -- The coordinate side: the linearization of the vector-space Floer operator.
  have huφ : ContDiffAt ℝ 2 (uncurry fun a ↦ φ ∘ u a) (q, z) :=
    contMDiffAt_iff_contDiffAt.1 (hφ.comp (q, z) hu)
  have hJ'u : DifferentiableAt ℝ (uncurry fun (_ : ℝ) y ↦ J' z y) (q, φ (u q z)) :=
    hJ'.comp (q, φ (u q z)) differentiableAt_snd
  have hKs'u : ContDiffAt ℝ 2 (uncurry fun (_ : ℝ) y ↦ Ks' z y) (q, φ (u q z)) :=
    hKs'.comp (q, φ (u q z)) contDiffAt_snd
  have hKt'u : ContDiffAt ℝ 2 (uncurry fun (_ : ℝ) y ↦ Kt' z y) (q, φ (u q z)) :=
    hKt'.comp (q, φ (u q z)) contDiffAt_snd
  have hvec := (ω₀.differentiableAt_floerOperator (fun _ ↦ J') (fun _ ↦ Ks') (fun _ ↦ Kt')
    (fun a ↦ φ ∘ u a) q z huφ hJ'u hKs'u hKt'u).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, ω₀.fderiv_floerOperator_apply (fun _ ↦ J') (fun _ ↦ Ks')
    (fun _ ↦ Kt') (fun a ↦ φ ∘ u a) q z huφ hJ'u hKs'u hKt'u] at hvec
  simp only [fderiv_apply_one_eq_deriv, deriv_const, SymplecticForm.hamiltonianVectorField_const,
    Pi.zero_apply, map_zero, sub_zero, zero_apply, add_zero, comp_apply] at hvec
  exact (hint.congr_of_eventuallyEq hnear).unique hvec

/-- **The linearized Floer operator in a Darboux chart.** The case of
`TauCeti.SmoothTwoForm.IsNondegenerate.floerLinearization_comp` for a smooth partial
diffeomorphism `φ` from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its source, as a
Darboux chart (`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`) does:
at a solution `u_q` with `u_q z` in the source of `φ`, the differential of `φ` carries the covariant
linearization of the variation field of a jointly `C²` family to the linearization of the
coordinate Floer operator, for data `J'`, `Ks'`, `Kt'` read in the chart near `u_q z`. -/
theorem floerLinearization_comp_of_partialDiffeomorph (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, z)) (hsrc : u q z ∈ φ.source)
    (hJchart : ∀ᶠ y in 𝓝 (u q z), ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : Ks z =ᶠ[𝓝 (u q z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u q z)] Kt' z ∘ φ)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u q z))
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u q z))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u q z))
    (hJ' : DifferentiableAt ℝ (J' z) (φ (u q z)))
    (hKs' : ContDiffAt ℝ 2 (Ks' z) (φ (u q z))) (hKt' : ContDiffAt ℝ 2 (Kt' z) (φ (u q z)))
    (hF : ω.floerOperator J Ks Kt (u q) z = 0) :
    mvfderiv I φ (u q z)
        (ω.floerLinearization cov J Ks Kt (u q) (fun w ↦ curveVelocity I (fun a ↦ u a w) q) z) =
      ω₀.floerLinearization J' Ks' Kt' (φ ∘ u q) (fun w ↦ deriv (fun a ↦ φ (u a w)) q) z := by
  have hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u q z) :=
    ((φ.contMDiffOn (u q z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).of_le (by simp)
  have hchart : ∀ᶠ y in 𝓝 (u q z), Surjective (mvfderiv I φ y) ∧
      (∀ v w : TangentSpace I y, ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w)) ∧
      ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v) := by
    filter_upwards [φ.open_source.mem_nhds hsrc, hJchart] with y hy hJy
    exact ⟨(φ.bijective_mvfderiv (by simp) hy).surjective, hform y hy, hJy⟩
  exact hω.floerLinearization_comp cov htor hu hφ hchart hKs hKt hJ hXs hXt hJ' hKs' hKt' hF

/-- **The linearized Floer operator in a Darboux chart, for every vector field.** Let `φ` be a
smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its
source, let `u` be `C²` at `z` and solve the Floer equation for `ω` at `z`, with `u z` in the source
of `φ`, and read the Floer data in the chart near `u z` as `J'`, `Ks'`, `Kt'`. Let `ξ` be a vector
field along `u` whose reading `Ξ = dφ ξ` in the chart near `z` is `C²` at `z`. Then for every
torsion-free connection the differential of `φ` carries the covariant linearization of `ξ` at `u`
to the linearization of the coordinate Floer operator at `φ ∘ u` of `Ξ`,

`dφ (D_u ξ) = D'_(φ ∘ u) Ξ`.

This extends `floerLinearization_comp_of_partialDiffeomorph` from variation fields of families of
maps to every vector field: `ξ` is the variation field of the family `φ⁻¹ (φ ∘ u + a Ξ)`
(`PartialDiffeomorph.exists_family_curveVelocity_eq`). -/
theorem floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (hsrc : u z ∈ φ.source)
    {ξ : ∀ w, TangentSpace I (u w)} {Ξ : ℝ × ℝ → V} (hΞ : ContDiffAt ℝ 2 Ξ z)
    (hξ : ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w)
    (hJchart : ∀ᶠ y in 𝓝 (u z), ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u z))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u z))
    (hJ' : DifferentiableAt ℝ (J' z) (φ (u z)))
    (hKs' : ContDiffAt ℝ 2 (Ks' z) (φ (u z))) (hKt' : ContDiffAt ℝ 2 (Kt' z) (φ (u z)))
    (hF : ω.floerOperator J Ks Kt u z = 0) :
    mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z) =
      ω₀.floerLinearization J' Ks' Kt' (φ ∘ u) Ξ z := by
  obtain ⟨v, rfl, hv, hcv, hder⟩ :=
    φ.exists_family_curveVelocity_eq (by simp) (by simp) hu hsrc hΞ hξ
  rw [← ω.floerLinearization_congr_of_eventuallyEq cov J Ks Kt (v 0) hcv,
    ← ω₀.floerLinearization_congr_of_eventuallyEq J' Ks' Kt' (φ ∘ v 0) hder]
  exact hω.floerLinearization_comp_of_partialDiffeomorph cov htor φ hform hv hsrc hJchart hKs hKt
    hJ hXs hXt hJ' hKs' hKt' hF

/-- **The linearized Floer operator in a frame, read in a Darboux chart.** Under the hypotheses of
`floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq`, let `Φ w : F → T_(u w) M` be a
frame along `u` whose reading `Ψ w = dφ ∘ Φ w` in the chart near `z` is `C²` at `z`. Then the
differential of `φ` carries the covariant linearization of the field `w ↦ Φ w e` to

`dφ (D_u (Φ e)) = (C Ψ + ∂_s Ψ + J' ∂_t Ψ) e`,

where `C` is the zeroth-order part `TauCeti.SymplecticForm.floerLinearizationCoeff` of the
linearization of the coordinate Floer operator at `φ ∘ u`. This is the zeroth-order term of the
linearized operator read in the frame `Φ`, through the frame `Ψ` of the coordinate equation: the
coefficient field of the vector-space reading in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.FrameFredholm`. -/
theorem floerLinearization_frame_comp_of_partialDiffeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (hsrc : u z ∈ φ.source)
    {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {Ψ : ℝ × ℝ → F →L[ℝ] V} (hΨ : ContDiffAt ℝ 2 Ψ z)
    (hΦ : ∀ᶠ w in 𝓝 z, (mvfderiv I φ (u w)).comp (Φ w) = Ψ w)
    (hJchart : ∀ᶠ y in 𝓝 (u z), ∀ v, mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u z))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u z))
    (hJ' : DifferentiableAt ℝ (J' z) (φ (u z)))
    (hKs' : ContDiffAt ℝ 2 (Ks' z) (φ (u z))) (hKt' : ContDiffAt ℝ 2 (Kt' z) (φ (u z)))
    (hF : ω.floerOperator J Ks Kt u z = 0) (e : F) :
    mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w e) z) =
      (ω₀.floerLinearizationCoeff J' Ks' Kt' (φ ∘ u) z) (Ψ z e) + fderiv ℝ Ψ z (1, 0) e +
        J' z (φ (u z)) (fderiv ℝ Ψ z (0, 1) e) := by
  have hΨe : HasFDerivAt (fun w ↦ Ψ w e) ((fderiv ℝ Ψ z).flip e) z := by
    simpa using ((hΨ.differentiableAt (by norm_num)).hasFDerivAt).clm_apply (hasFDerivAt_const e z)
  rw [hω.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq cov htor φ hform hu hsrc
    (ξ := fun w ↦ Φ w e) (Ξ := fun w ↦ Ψ w e) (hΨ.clm_apply contDiffAt_const)
    (hΦ.mono fun w hw ↦ DFunLike.congr_fun hw e) hJchart hKs hKt hJ hXs
    hXt hJ' hKs' hKt' hF, SymplecticForm.floerLinearization_eq_add, hΨe.fderiv,
    stdComplexLineReal_eq, stdComplexLineImag_eq]
  simp only [ContinuousLinearMap.flip_apply, Function.comp_apply]
  abel


section Cylindrical

variable {Jt : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {Ht : ℝ → M → ℝ}
  {Jt' : ℝ → V → V →L[ℝ] V} {Ht' : ℝ → V → ℝ}

/-- **The Floer equation for a cylindrical datum, read in a chart.** Let `φ` be a smooth partial
diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its source, and let
`u` solve the Floer equation at `z` for the cylindrical datum `K = H_t dt`, with `u z ∈ φ.source`.
If near `u z` the Hamiltonian `H_t` is read in the chart as `H'_t`, differentiable at `φ (u z)`,
and at `u z` the endomorphism `J_t` is read as `J'_t`, then the coordinate map `φ ∘ u` solves the
coordinate Floer equation at `z` for `K' = H'_t dt` and `J'`. -/
theorem floerOperator_comp_eq_zero_of_cylindrical (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hsrc : u z ∈ φ.source)
    (hJchart : ∀ v, mvfderiv I φ (u z) (Jt z.2 (u z) v) = Jt' z.2 (φ (u z)) (mvfderiv I φ (u z) v))
    (hH : Ht z.2 =ᶠ[𝓝 (u z)] Ht' z.2 ∘ φ) (hH' : DifferentiableAt ℝ (Ht' z.2) (φ (u z)))
    (hF : ω.floerOperator (fun w ↦ Jt w.2) (fun _ _ ↦ 0) (fun w ↦ Ht w.2) u z = 0) :
    ω₀.floerOperator (fun w ↦ Jt' w.2) (fun _ _ ↦ 0) (fun w ↦ Ht' w.2) (φ ∘ u) z = 0 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z) :=
    ((φ.contMDiffOn (u z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).mdifferentiableAt
      (by simp)
  rw [hω.floerOperator_comp (J := fun w ↦ Jt w.2) (J' := fun w ↦ Jt' w.2) (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ Ht w.2) (Ks' := fun _ _ ↦ 0) (Kt' := fun w ↦ Ht' w.2) hu hφ
    (φ.bijective_mvfderiv (by simp) hsrc).surjective (hform _ hsrc)
    (Eventually.of_forall fun _ ↦ rfl) hH (differentiableAt_const _) hH' hJchart, hF, map_zero]

/-- **The linearized operator for a cylindrical datum, read in a chart.** Let `φ` be a smooth
partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its source,
and let `u` be `C²` at `z`, with `u z ∈ φ.source`, and solve the Floer equation at `z` for the
cylindrical datum `K = H_t dt`. Suppose that near `u z`, at the time `t = z.2`, the Hamiltonian
`H_t` is read in the chart as `H'_t`, `C²` at `φ (u z)`, and the endomorphisms `J_t` as `J'_t`,
differentiable at `φ (u z)`. Then for every torsion-free connection and every vector field `ξ`
along `u` whose reading `Ξ = dφ ξ` near `z` is `C²` at `z`, the differential of `φ` carries the
covariant linearization `D_u ξ` to the linearization of the coordinate Floer operator for
`K' = H'_t dt` and `J'` at `φ ∘ u`:

`dφ (D_u ξ) = D'_(φ ∘ u) Ξ`.

This is `floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq` with the regularity of the
Hamiltonian vector fields of the cylindrical datum discharged. -/
theorem mvfderiv_floerLinearization_eq_of_cylindrical (hω : ω.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (hsrc : u z ∈ φ.source)
    {ξ : ∀ w, TangentSpace I (u w)} {Ξ : ℝ × ℝ → V} (hΞ : ContDiffAt ℝ 2 Ξ z)
    (hξ : ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w)
    (hJchart : ∀ᶠ y in 𝓝 (u z), ∀ v,
      mvfderiv I φ y (Jt z.2 y v) = Jt' z.2 (φ y) (mvfderiv I φ y v))
    (hH : Ht z.2 =ᶠ[𝓝 (u z)] Ht' z.2 ∘ φ)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (Jt z.2 x)) (u z))
    (hJ' : DifferentiableAt ℝ (Jt' z.2) (φ (u z))) (hH' : ContDiffAt ℝ 2 (Ht' z.2) (φ (u z)))
    (hF : ω.floerOperator (fun w ↦ Jt w.2) (fun _ _ ↦ 0) (fun w ↦ Ht w.2) u z = 0) :
    mvfderiv I φ (u z)
        (ω.floerLinearization cov (fun w ↦ Jt w.2) (fun _ _ ↦ 0) (fun w ↦ Ht w.2) u ξ z) =
      ω₀.floerLinearization (fun w ↦ Jt' w.2) (fun _ _ ↦ 0) (fun w ↦ Ht' w.2) (φ ∘ u) Ξ z := by
  -- Near `u z`, `H_t` is the `C²` function `H'_t ∘ φ`, so its Hamiltonian vector field is
  -- differentiable there.
  have hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ (u z) :=
    ((φ.contMDiffOn (u z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).of_le (by simp)
  have hHz : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (1 + 1) (uncurry fun (_ : ℝ) ↦ Ht z.2) (0, u z) := by
    rw [one_add_one_eq_two]
    exact ((hH'.contMDiffAt.comp _ hφ).congr_of_eventuallyEq hH).comp (0, u z) contMDiffAt_snd
  exact hω.floerLinearization_comp_of_partialDiffeomorph_of_eventuallyEq cov htor φ hform hu hsrc
    hΞ hξ hJchart (Eventually.of_forall fun _ ↦ rfl) hH hJ
    ((hω.contMDiff_hamiltonianVectorField (n := 1) (by simp) contMDiff_const).mdifferentiableAt
      one_ne_zero)
    (((hω.contMDiffAt_hamiltonianVectorField_uncurry (n := 1) (by simp) hHz).comp (u z)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero)
    hJ' contDiffAt_const hH' hF

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
