/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The ends of a Floer pair of pants in a manifold as Floer half-cylinders

Let `ω` be a two-form on a manifold `M` and let `K` be a Hamiltonian perturbation on the pair of
pants `S = ℂ ∖ {0, 1}` with values in functions on `M`, equal to `H_q(t) dt` beyond some height
`T₀` on each end `q`. On the end `q`, the positive end chart `φ'_q(s, t) = φ_q(±s, ±t)`
(`TauCeti.Floer.positiveEndChart`) is holomorphic, and beyond `T₀` it pulls `K` back to
`H'_q(t) dt` for the positive end Hamiltonian `H'_q(t, x) = ±H_q(±t, x)`
(`TauCeti.Floer.positiveEndHamiltonian`). This file transfers the Floer equation and the energy of
a map `u : S → M` to `u ∘ φ'_q`:

* since the perturbed derivative is natural under changes of domain coordinates
  (`TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback`), `u ∘ φ'_q` solves the Floer
  equation of a half-cylinder for `H'_q` exactly when `u` solves `(du - X_K)^{0,1} = 0`, since
  the derivative of `φ'_q` is complex linear and invertible
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff`);
  so for a `Cⁿ` solution `u` on `S`, with `n ≥ 1`, and structures `J_q(t)` beyond `T₀`, the reading
  `u ∘ φ'_q` is `Cⁿ` on the half-cylinder `s > 0`, of period one in `t`, and solves the Floer
  equation of `H'_q(t) dt` and `J_q(t)` beyond the height `max T₀ 2`
  (`SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart`, and
  for the Floer equation alone
  `SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le`);
* its energy over a part `s` of a band of angular width one beyond `max T₀ 0` is the energy of `u`
  over `φ'_q(s)`
  (`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset`,
  and for Bochner integrals over a part `s` of a band `[T₀, ∞) × [t₀, t₀ + 1)`, for data which are
  cylindrical on the end translated by a vector `v`,
  `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_image_positiveEndChart_add`),
  and more generally, when `u` is only defined on an open set `U`, on a part `s` of a band beyond
  some `a ≥ T₀` whose image lies in `U`
  (`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen`);
* so its energy over a half-cylinder `(a, ∞) × [0, 1]` with `a ≥ max T₀ 0` is at most the
  energy of `u` over `S`
  (`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le`),
  and more generally, when `u` is only defined near the end, at most its energy over any open set
  containing the part `±s > a` of the end
  (`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen`, and for a
  measurable subset of a band of angular width one whose image lies in the open set
  `SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen`);
* both the equation and this energy bound pass to a map that agrees with `u` near every point of
  the part `±s > a` of the end, such as `u` precomposed with a map that is the identity there
  (`SmoothTwoForm.isComplexLinearMap_and_setLIntegral_le_comp_positiveEndChart_of_eventuallyEq`);
* pointwise, its energy density is the Jacobian of `φ'_q` times the energy density of `u`
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart`);
* at the time `±t` of the end, `X_{H'_q(±t)} = ±X_{H_q(t)}`
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_positiveEndHamiltonian_endSign_mul`), so the
  Hamiltonian flow of `H'_q` from the time `0` to the time `t` is that of `H_q` from `0` to `±t`
  (`TauCeti.Floer.timeDependentFlowOf_positiveEndHamiltonian`).

The datum `H'_q(t) dt` does not depend on `s`, so the same holds for the translated ends
`v(z) = u(φ'_q(z + (R, 0)))` at every height `R`: they solve one cylindrical Floer equation,
whatever `R`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add`), and
their energy over a part of a window of angular width one is the energy of `u` over its image
(`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq`), hence at
most the energy of `u` over `S`
(`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le`). Both hold
as well when `u` is only defined on an open set containing the part `±s > a` of the end, for
`a ≥ T₀` (`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen`,
`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen`). These are
the two inputs of compactness along the ends, where the heights `R` tend to infinity.

These are used in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold` to obtain the
orbits at the ends of a pair of pants in a manifold, and, for a constant form, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit` for a symplectic vector space.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the asymptotics of the pair-of-pants product.
-/

public section

open Set Filter MeasureTheory Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold ENNReal Topology

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-! ### Hamiltonian vector fields in positive end charts -/

/-- At the time `±t` of the end, the Hamiltonian vector field of the positive end Hamiltonian
`H'_q` is `±` that of `H_q` at the time `t`: `X_{H'_q(±t)} = ±X_{H_q(t)}`. -/
theorem hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (q : Puncture) (t : ℝ)
    (x : M) :
    ω.hamiltonianVectorField (positiveEndHamiltonian H q (q.endSign * t)) x =
      q.endSign • ω.hamiltonianVectorField (H q t) x := by
  rw [← hamiltonianVectorField_const_smul]
  congr 1
  funext y
  rw [positiveEndHamiltonian_apply, endSign_mul_endSign_mul, Pi.smul_apply, smul_eq_mul]


/-! ### The ends of a Floer pair of pants as Floer half-cylinders -/

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Beyond `T₀` on the end `q`, the components of `K` in the end coordinates are differentiable
in the target point when the end Hamiltonian is. -/
private theorem mdifferentiableAt_perturbation_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (v : ℂ) (y : M) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) y := by
  have hre : T₀ ≤ q.endSign *
      (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).re := by
    rw [positiveEndChart_apply, re_endCoord_endChart]
    simpa [← mul_assoc] using hζ
  have h : (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) = fun x ↦
      H q (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).im x *
        q.endAngularForm (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) v := by
    funext x
    rw [hKH _ x hre, smul_apply, smul_eq_mul]
  rw [h]
  exact ((hHd _) y).mul mdifferentiableAt_const

/-- On the positive end beyond `T₀`, the pulled-back perturbation is `H'_q(t) dt`. -/
private theorem perturbedMFDeriv_comp_positiveEndChart_eq {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {u : ℝ × ℝ → M} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ =
      ω.perturbedMFDeriv
        (perturbationPullback (positiveEndChart q)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal)
        (perturbationPullback (positiveEndChart q)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag)
        (u ∘ positiveEndChart q) ζ := by
  have hs := funext fun x ↦
    perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ x
  have ht := funext fun x ↦
    perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, hs, ht]

/-- **The ends of a Floer pair of pants are exactly Floer half-cylinders.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable at
the image `φ'_q(ζ)` of a point `ζ` with `s ≥ T₀` of the positive end chart. Then `u ∘ φ'_q` solves
the Floer equation `∂_s v + J (∂_t v - X_{H'_q}(v)) = 0` of a half-cylinder at `ζ`, for the end
Hamiltonian `H'_q` of the positive end, exactly when `u` solves the Floer equation
`(du - X_K)^{0,1} = 0` for the almost complex structure `J` at `φ'_q(ζ)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q ζ)))} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) ζ).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).toLinearMap := by
  have hφ := isComplexLinearMap_fderiv_positiveEndChart q ζ
  -- The perturbed derivative of `u ∘ φ'_q` is that of `u` composed with the derivative of `φ'_q`.
  rw [perturbedMFDeriv_comp_positiveEndChart_eq hKH hH hζ,
    ω.perturbedMFDeriv_perturbationPullback
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hu
      (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ 1 _)
      (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ Complex.I _),
    ContinuousLinearMap.toLinearMap_comp]
  exact isComplexLinearMap_comp_iff_of_surjective hφ (surjective_fderiv_positiveEndChart q ζ)

/-- **The ends of a Floer pair of pants solve the Floer equation of a half-cylinder.** Let `K` be
equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` solve the
Floer equation `(du - X_K)^{0,1} = 0` for the almost complex structure `J` at the image `φ'_q(ζ)`
of a point `ζ` with `s ≥ T₀` of the positive end chart. Then `u ∘ φ'_q` solves the Floer equation
`∂_s v + J (∂_t v - X_{H'_q}(v)) = 0` of a half-cylinder at `ζ`, for the end Hamiltonian `H'_q` of
the positive end. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q ζ)))} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ).toLinearMap :=
  (isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff hKH hH hHd hζ hu).2 hfloer

/-- **The end of a Floer solution with a cylindrical end solves the Floer equation of a
half-cylinder.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on the end `q` of `S = ℂ ∖ {0, 1}`,
and let `u` be a `C¹` solution on `S` of the Floer equation of `K` for structures `J` which on the
end `q` beyond `T₀` are structures `J_q(t)` in the positive end chart `φ'_q`. Then its reading
`u ∘ φ'_q` solves the Floer equation of the cylindrical datum `H'_q(t) dt`, for the end Hamiltonian
`H'_q` in the positive end chart, and the structures `J_q(t)` beyond the height `max T₀ 2`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (z : ℝ × ℝ) (hz : max T₀ 2 ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (u (positiveEndChart q z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hS : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right T₀ 2])
  have hJz : J (positiveEndChart q z) = Jq z.2 := funext fun x ↦
    hJe z.1 z.2 x ((le_max_left T₀ 2).trans hz)
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left T₀ 2).trans hz)
    ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).mdifferentiableAt
      one_ne_zero) (hfl _ hS)
  rwa [hJz] at h

/-- **The reading of a Floer solution with a cylindrical end.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q` of `S = ℂ ∖ {0, 1}`, and let `u` be a `Cⁿ` solution on `S`, with
`n ≥ 1`, of the Floer equation of `K` for structures `J` which on the end `q` beyond `T₀` are
structures `J_q(t)` in the positive end chart `φ'_q`. Then its reading `u ∘ φ'_q` is `Cⁿ` on the
half-cylinder `s > 0`, of period one in `t`, and solves the Floer equation of the cylindrical datum
`H'_q(t) dt` and the structures `J_q(t)` beyond the height `max T₀ 2`. -/
theorem contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) ∧
      (∀ s, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z : ℝ × ℝ, max T₀ 2 ≤ z.1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jq z.2 ((u ∘ positiveEndChart q) z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
            (u ∘ positiveEndChart q) z).toLinearMap :=
  -- The points of positive height lie in `S`.
  ⟨hu.comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn fun _ hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal hz.1,
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le hKH hH hHs hJe
      (hu.of_le hn) hfl⟩

/-- **The energy density of an end of a Floer pair of pants.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable at the image
`φ'_q(ζ)` of a point `ζ` with `s ≥ T₀` of the positive end chart. Then the energy density of
`u ∘ φ'_q` for the end Hamiltonian `H'_q` at `ζ` is the Jacobian of `φ'_q` at `ζ` times the energy
density of `u` at `φ'_q(ζ)`. -/
theorem floerEnergyDensity_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ)) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ).det * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) := by
  rw [floerEnergyDensity_def, perturbedMFDeriv_comp_positiveEndChart_eq hKH hH hζ,
    ← floerEnergyDensity_def]
  exact ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hu
    (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ 1 _)
    (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ Complex.I _)

/-- **The energy of a part of an end of a Floer solution on an open set is the energy of its
image.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and
let `u` be differentiable on an open set `U`. Let `s` be a measurable subset of a band
`(a, ∞) × [t₀, t₀ + 1)` of angular width one, for some `a ≥ T₀`, whose image `φ'_q(s)` lies in
`U`. The energy of `u ∘ φ'_q` for the end Hamiltonian `H'_q` over `s` is the energy of `u` over
`φ'_q(s)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    {s : Set (ℝ × ℝ)} (haU : ∀ ζ ∈ s, positiveEndChart q ζ ∈ U)
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi a ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) =
      ∫⁻ z in positiveEndChart q '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
  -- On `s` the energy density is the Jacobian times the energy density of `u`.
  have hdens : ∀ ζ ∈ s, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) ζ =
        |(fderiv ℝ (positiveEndChart q) ζ).det| * e (positiveEndChart q ζ) := by
    intro ζ hζ
    have hζU := haU ζ hζ
    rw [abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]
    exact floerEnergyDensity_comp_positiveEndChart hKH hH hHd (haT.trans (hst hζ).1.le)
      ((hu _ hζU).mdifferentiableAt (hU.mem_nhds hζU))
  exact (lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul hs
    ((injOn_positiveEndChart q t₀).mono (hst.trans (prod_mono (subset_univ _) subset_rfl)))
    (fun ζ _ ↦ (contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hdens).symm

/-- **The energy of a part of an end of a Floer solution on an open set.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable on
an open set `U`. Let `s` be a measurable subset of a band `(a, ∞) × [t₀, t₀ + 1)` of angular width
one, for some `a ≥ T₀`, whose image `φ'_q(s)` lies in `U`. The energy of `u ∘ φ'_q` for the end
Hamiltonian `H'_q` over `s` is at most the energy of `u` over `U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    {s : Set (ℝ × ℝ)} (haU : ∀ ζ ∈ s, positiveEndChart q ζ ∈ U)
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi a ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  rw [setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    hU hu haT haU hs hst]
  refine lintegral_mono_set ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  exact haU ζ hζ

/-- **The energy of a part of an end of a Floer pair of pants is the energy of its image.** Let
`K` be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be
differentiable on `S`. The energy of `u ∘ φ'_q` for the end Hamiltonian `H'_q` over a measurable
subset `s` of a band `(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one is the energy of `u` over
the image `φ'_q(s)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) =
      ∫⁻ z in positiveEndChart q '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal
      ((le_max_right T₀ 0).trans_lt (hst hζ).1)) hs hst

/-- **The energy of a pair of pants over a piece of a translated end is that of the end.** Let `K`,
read at `w + v` for a translation `v`, be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for `H_q`
of period one and differentiable in `M`. For a measurable subset `s` of a band
`[T₀, ∞) × [t₀, t₀ + 1)` of angular width one and a map `u` differentiable at the points
`φ'_q(ζ) + v`, `ζ ∈ s`, the energy of `u` over the set of these points is the energy over `s`
of `ζ ↦ u(φ'_q(ζ) + v)`, for the end Hamiltonian `H'_q(t) dt`. -/
theorem setIntegral_floerEnergyDensity_image_positiveEndChart_add {q : Puncture} {v : ℝ × ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K (w + Complex.equivRealProdCLM.symm v) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {u : ℝ × ℝ → M}
    {s : Set (ℝ × ℝ)}
    (hu : ∀ ζ ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ + v))
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ici T₀ ×ˢ Ico t₀ (t₀ + 1)) :
    ∫ z in (fun ζ ↦ positiveEndChart q ζ + v) '' s, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ z in s, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun ζ ↦ u (positiveEndChart q ζ + v)) z := by
  have hφ (ζ : ℝ × ℝ) : DifferentiableAt ℝ (positiveEndChart q) ζ :=
    (contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ
  refine integral_image_eq_integral_of_eq_abs_det_smul hs
    ((add_left_injective _).comp_injOn
      ((injOn_positiveEndChart q t₀).mono (hst.trans (prod_mono (subset_univ _) subset_rfl))))
    (fun ζ _ ↦ (hφ ζ).add_const _) fun ζ hζ ↦ ?_
  -- Read at `w + v`, the datum and the map are cylindrical on the end in its usual position.
  have hub : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (z + v)) (positiveEndChart q ζ) :=
    (hu ζ hζ).comp (positiveEndChart q ζ) (differentiableAt_id.add_const v).mdifferentiableAt
  have h := ω.floerEnergyDensity_comp_positiveEndChart
    (K := fun w ↦ K (w + Complex.equivRealProdCLM.symm v)) hKH hH hHd (hst hζ).1 hub
  have htr := ω.floerEnergyDensity_comp_add_right
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u v (positiveEndChart q ζ)
  simp only [map_add] at htr
  rw [fderiv_add_const, abs_of_pos (det_fderiv_positiveEndChart_pos q ζ), smul_eq_mul, ← htr]
  exact h

/-- **The energy of a part of an end of a Floer pair of pants.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable on `S`. The
energy of `u ∘ φ'_q` for the end Hamiltonian `H'_q` over a measurable subset `s` of a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one is at most the energy of `u` over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal
      ((le_max_right T₀ 0).trans_lt (hst hζ).1)) hs hst

/-- **The energy of an end of a Floer solution on an open set.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable on an open set
`U` which contains the part `±s > a` of the end `q`, for some `a ≥ T₀`. The energy of `u ∘ φ'_q`
for the end Hamiltonian `H'_q` over the half-cylinder `(a, ∞) × [0, 1]` is at most the energy of
`u` over `U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- The closed band differs from the half-open one by a null set.
  have hae : (Ioi a ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Ioi a ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae]
  exact setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q hKH hH hHd
    hU hu haT (fun ζ hζ ↦ haU ζ hζ.1) (measurableSet_Ioi.prod measurableSet_Ico)
    (by rw [zero_add])

/-- **A map that agrees with a Floer solution near an end.** Let the perturbation `K` be
`H_q(t) dt` on the end `q` beyond the height `T₀`, and let `w` solve the Floer equation of `K` and
`J` on an open set `U` that contains the end beyond a height `a ≥ T₀`, where `J` is `J_q(t)`. If `v`
agrees with `w` near every point of the end beyond `a`, then its reading in the positive end chart
solves the Floer equation of the end data beyond `a`, with energy at most that of `w` over `U`. -/
theorem isComplexLinearMap_and_setLIntegral_le_comp_positiveEndChart_of_eventuallyEq
    {q : Puncture} {a : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {v w : ℝ × ℝ → M} (hw : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I w U) (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hJe : ∀ ζ : ℝ × ℝ, a < ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w z))
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w z).toLinearMap)
    (hvw : ∀ ζ : ℝ × ℝ, a < ζ.1 → v =ᶠ[𝓝 (positiveEndChart q ζ)] w) :
    (∀ ζ : ℝ × ℝ, a < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq ζ.2 ((v ∘ positiveEndChart q) ζ))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (v ∘ positiveEndChart q) ζ).toLinearMap) ∧
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (v ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w z) := by
  have hgerm (ζ : ℝ × ℝ) (hζ : a < ζ.1) :
      v ∘ positiveEndChart q =ᶠ[𝓝 ζ] w ∘ positiveEndChart q :=
    (contDiff_positiveEndChart q 1).continuous.continuousAt.eventually (hvw ζ hζ)
  refine ⟨fun ζ hζ ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hgerm ζ hζ) ?_, ?_⟩
  · have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
      (haT.trans hζ.le) (hw.mdifferentiableAt (hU.mem_nhds (haU ζ hζ))) (hfl _ (haU ζ hζ))
    rwa [hJe ζ hζ] at h
  · refine (setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Icc)
      fun ζ hζ ↦ ?_).trans_le (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q
        hKH hH hHd hU hw haT haU)
    simp only [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm ζ hζ.1)]

/-- **The energy of an end of a Floer pair of pants.** Let `K` be equal to `H_q(t) dt` beyond `T₀`
on the end `q`, for differentiable `H_q`, and let `u` be differentiable on `S`. The energy of
`u ∘ φ'_q` for the end Hamiltonian `H'_q` over the half-cylinder `(a, ∞) × [0, 1]`, for
`a ≥ max T₀ 0`, is at most the energy of `u` over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {a : ℝ} (ha₀ : 0 ≤ a) (haT : T₀ ≤ a) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu haT fun _ hζ ↦
      positiveEndChart_mem_thricePuncturedSphereReal (ha₀.trans_lt hζ)


/-! ### Translated ends -/

/-- **The translated ends of a Floer pair of pants solve one cylindrical Floer equation.** Let `K`
be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, let `R` be a height,
and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for the structure `J` at the image
`φ'_q(z + (R, 0))` of a point `z` with `T₀ ≤ z.1 + R`. Then the translated end
`v(w) = u(φ'_q(w + (R, 0)))` solves `∂_s v + J (∂_t v - X_{H'_q(t)}(v)) = 0` at `z`, for the end
Hamiltonian `H'_q` of the positive end, which does not depend on `R`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (R : ℝ) {z : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q (z + (R, 0)))))}
    (hz : T₀ ≤ z.1 + R)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (R, 0))))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q (z + (R, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun w ↦ u (positiveEndChart q (w + (R, 0)))) z).toLinearMap := by
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    (ζ := z + (R, 0)) (by simpa using hz) hu hfloer
  -- The datum `H'_q(t) dt` is invariant under the translation `(s, t) ↦ (s + R, t)`.
  have heq := ω.perturbedMFDeriv_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) (R, 0) z
  simp only [Prod.snd_add, add_zero, comp_apply] at heq
  rwa [heq]

/-- **The energy of a translated end of a Floer solution on an open set is the energy of its
image.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and
let `u` be differentiable on an open set `U` which contains the part `±s > a` of the end `q`, for
some `a ≥ T₀`. Let `R` be a height and `s` a measurable set whose translate `s + (R, 0)` lies in a
band `(a, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the translated end
`z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is the energy of `u` over the
image of `s` under `z ↦ φ'_q(z + (R, 0))`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi a ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) =
      ∫⁻ z in (fun z ↦ positiveEndChart q (z + (R, 0))) '' s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- The energy of the translated end over `s` is that of `u ∘ φ'_q` over `s + (R, 0)`.
  have h := ω.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) (R, 0)
    ((· + ((R, 0) : ℝ × ℝ)) '' s)
  rw [preimage_image_eq _ (add_left_injective _)] at h
  simp only [Prod.snd_add, add_zero, comp_apply] at h
  rw [h, setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    hU hu haT (by rintro _ ⟨z, hz, rfl⟩; exact haU _ (hst z hz).1)
    ((measurableEmbedding_addRight _).measurableSet_image' hs)
    (by rintro _ ⟨z, hz, rfl⟩; exact hst z hz), image_image]

/-- **The energy of a translated end of a Floer pair of pants is the energy of its image.** Let `K`
be equal to `H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be
differentiable on `S`. Let `R` be a height and `s` a measurable set whose translate `s + (R, 0)`
lies in a band `(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the
translated end `z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is the energy of
`u` over the image of `s` under `z ↦ φ'_q(z + (R, 0))`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) =
      ∫⁻ z in (fun z ↦ positiveEndChart q (z + (R, 0))) '' s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    R hs hst

/-- **The energy of a translated end of a Floer solution on an open set.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable on
an open set `U` which contains the part `±s > a` of the end `q`, for some `a ≥ T₀`. Let `R` be a
height and `s` a measurable set whose translate `s + (R, 0)` lies in a band
`(a, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the translated end
`z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is at most the energy of `u`
over `U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi a ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  rw [setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen q hKH hH hHd hU hu haT
    haU R hs hst]
  refine lintegral_mono_set ?_
  rintro _ ⟨z, hz, rfl⟩
  exact haU _ (hst z hz).1

/-- **The energy of a translated end of a Floer pair of pants.** Let `K` be equal to `H_q(t) dt`
beyond `T₀` on the end `q`, for differentiable `H_q`, and let `u` be differentiable on `S`. Let `R`
be a height and `s` a measurable set whose translate `s + (R, 0)` lies in a band
`(max T₀ 0, ∞) × [t₀, t₀ + 1)` of angular width one. Then the energy of the translated end
`z ↦ u(φ'_q(z + (R, 0)))` for the end Hamiltonian `H'_q` over `s` is at most the energy of `u`
over `S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ico t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    R hs hst

end SmoothTwoForm

namespace Floer

open SmoothTwoForm

/-! ### The flow of the end Hamiltonian of a positive end -/

section Flow

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  {σ : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **The flow of the end Hamiltonian of a positive end.** The Hamiltonian flow of
`H'_q(t) = ±H_q(±t)` from the time `0` to the time `t` is the flow of `H_q` from `0` to `±t`, for
the sign `±` of the end. -/
theorem timeDependentFlowOf_positiveEndHamiltonian
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H q t))) (t : ℝ) :
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t =
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 (q.endSign * t) := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [h, one_mul, positiveEndHamiltonian_of_endSign_eq_one H h]
  · have hrev (r : ℝ) (y : M) : σ.hamiltonianVectorField (positiveEndHamiltonian H q r) y =
        -σ.hamiltonianVectorField (H q (0 - r)) y := by
      have h' := hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (ω := σ) (H := H) q
        (-r) y
      rwa [h, neg_mul_neg, one_mul, neg_one_smul, neg_eq_zero_sub r] at h'
    rw [timeDependentFlowOf_eq_timeDependentFlowOf_sub hc hX hX' hrev, h, neg_one_mul, sub_zero,
      zero_sub]

variable [CompleteSpace E] [BoundarylessManifold I M] [CompactSpace M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H q p.1) p.2⟩ : TangentBundle I M)))
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
    (⟨p.2, σ.hamiltonianVectorField (positiveEndHamiltonian H q p.1) p.2⟩ : TangentBundle I M)))

include hX' in
/-- On a compact manifold the flow of the end Hamiltonian of a positive end is defined at all
times. -/
theorem mem_timeDependentFlowDomain_positiveEndHamiltonian (p : (ℝ × ℝ) × M) :
    p ∈ timeDependentFlowDomain
      fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t) :=
  mem_timeDependentFlowDomain.2 <| IsCompleteVectorField.mem_flowDomain
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX') _ _

variable {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

include hX hX'

/-- **The orbits of the end Hamiltonian of a positive end.** On a compact manifold, the trajectory
of the end Hamiltonian `H'_q(t) = ±H_q(±t)` through the starting point of a one-periodic orbit `x`
of `H_q` is `t ↦ x(±t)`. -/
theorem timeDependentFlowOf_positiveEndHamiltonian_apply (t : ℝ) :
    timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 t
      (x.val 0) = x.val (q.endSign * t) := by
  rw [timeDependentFlowOf_positiveEndHamiltonian hX hX'
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX)]
  exact timeDependentFlowOf_contractiblePeriodicSolutions_apply hX x 0 _

/-- On a compact manifold, the starting point of a one-periodic orbit of `H_q` is fixed by the
time-one map of the end Hamiltonian of the positive end. -/
theorem isFixedPt_timeDependentFlowOf_positiveEndHamiltonian :
    IsFixedPt (timeDependentFlowOf
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 (0 + 1)) (x.val 0) := by
  have h := periodic_comp_endSign_mul (q := q)
    (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0
  dsimp only at h
  rw [IsFixedPt, timeDependentFlowOf_positiveEndHamiltonian_apply hX hX', h, mul_zero]

end Flow

end Floer

end TauCeti
