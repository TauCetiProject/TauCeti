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

So the linearized operator at a solution with values in a symplectic chart is, in the chart, the
linearized operator `TauCeti.SymplecticForm.floerLinearization` of a Floer equation on a
symplectic vector space, the operator whose Fredholm and transversality theory is developed for
a vector-space target, as in `TauCeti.SymplecticForm.fderiv_floerOperator_apply`.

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

end TauCeti.SmoothTwoForm.IsNondegenerate
