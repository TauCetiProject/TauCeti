/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.CapClass
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Finitely many classes of the capping families below every area level

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ≠ ∞` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of length `L > 4`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`. The coefficients of the unit
homotopy count pairs `(L, u)` of a neck length and a solution `u` of the Floer equation of `K_L` by
the class of `u` relative to cap classes `κ'` and `κ` of its asymptotic loops at the other input and
the output, an element of the spherical period group. The solutions extend across the capped
puncture `c_q`, so there the loops converge to the constant loop at `u(c_q)`, which has the constant
cap: for `q = 0` the class is `A = (κ_c ⊔_u κ') -ᵥ κ`, with `κ_c` the constant cap class at `u(0)`.

This file proves the support property of these coefficients, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* Solutions `u_i` with neck lengths `L_i > 4` and bounded energy represent only finitely many glued
  cap classes (`finite_range_pantsGlue_plumbedPerturbation_single_inf_of_floer`).
* When the symplectic form is closed, only finitely many classes of area less than `Λ` are
  represented, for every `Λ`
  (`finite_setOf_pantsGlue_plumbedPerturbation_single_inf_zero_vsub_area_lt_of_floer` for the
  input `0`, and `finite_setOf_pantsGlue_plumbedPerturbation_single_inf_one_vsub_area_lt_of_floer`
  for the input `1`).

The finiteness is over all neck lengths together, although the parameter space `(4, ∞)` is not
compact and the capped surface breaks as `L → ∞`. The period group is not assumed to be discrete.

The energy cutoff of the family bounds the energy of a solution of area less than `Λ` uniformly in
`L`. The energy of `u` bounds the integrals of every closed two-form over the truncations of `S`,
also uniformly in `L`
(`exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer`), and maps with bounded
integrals of all closed two-forms, whose input caps have bounded areas, represent finitely many cap
classes
(`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_mk_of_forall_norm_setIntegral_le`). The
constant loops at the points `u_i(c_q)` vary with `i`, but their constant caps have area `0` for
every two-form.

The solutions are assumed to converge along the two other ends in `C¹`, in charts which may depend
on the solution; for nondegenerate asymptotic orbits this is a consequence of finite energy.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

/-- Along an end `q` whose puncture `u` extends across in `C¹`, the loops of `u` converge in `C¹`,
through a chart, to a constant loop. -/
private theorem exists_partialDiffeomorph_periodic_of_contMDiffAt {E HM M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {q : Puncture} {u : ℝ × ℝ → M}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM q.endCenter)) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → E),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  obtain ⟨Φ, hΦ, hs, hv⟩ := exists_partialDiffeomorph_eventually_forall_mem_and_norm_le hu
  exact ⟨Φ, _, contDiff_const, fun _ ↦ rfl, fun _ ↦ Φ.map_source hΦ, hs, hv⟩

/-- The area of the constant cap at a point is `0` for every closed two-form. -/
private theorem abs_area_homotopyClass_refl {E HM : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
    (φ : closedForms I M 2) (x : M) :
    |RawCap.area (φ.val : RoughForm I M ℝ 2) ⟨_, isSmoothBasedCap_refl x⟩
      (isSmoothBasedCap_refl (I := I) x).homotopyClass| = 0 := by
  rw [RawCap.area_homotopyClass (φ.val.isSmoothForm.of_le (by simp))
    ((mem_closedForms I _).mp φ.property), rectangleIntegral_const, abs_zero]

/-- Structures `J_L` which are the tame `J^b` on the part `s ≤ L/2` of the end `q` and off that end,
and the tame `J^a` in the plumbing chart on the part `s ≥ L/2`, are tame on `S`. -/
private theorem cappingStructure_tames {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {hω : ω.IsNondegenerate}
    {q : Puncture} (hq : q ≠ inf)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w, realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (q.plumbingMap L) w) = Ja w)
    {L : ℝ} (hL : 4 < L) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) :
    (hω.symplecticFormAt x).Tames (J L z x) := by
  rcases le_total (positiveEndCoord q z).1 (L / 2) with h | h
  · exact hJJb L hL z hz h ▸ hJbt z hz x
  · have e : z = realChart (q.plumbingMap L)
        (positiveEndChart inf (L - (positiveEndCoord q z).1, -(positiveEndCoord q z).2)) := by
      rw [positiveEndChart_inf, ← endChart_add_eq_realChart_plumbingMap,
        ← positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      simpa using (positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        (q := q) (z := z) (by linarith)).symm
    rw [e] at hz ⊢
    rw [hJJa L hL _ hz (by rw [fst_positiveEndCoord_positiveEndChart]; simp only; linarith)]
    exact hJat _ x

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V₀ V₁ V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {q : Puncture} {L : ι → ℝ} {u : ι → ℝ × ℝ → M}

/-- **Solutions of a capping family of bounded energy represent finitely many cap classes.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, let `H_r` be `C³` Hamiltonians of period one
with isolated one-periodic orbits, and `K_L`, `L > 4`, the data of the capping family at the input
`q`. Let `J_L` be tamed structures which on the part `s ≤ L/2` of the end `q` and off that end are
structures `J^b` on the pair of pants, cylindrical beyond the height `T₀` of its ends, and on the
part `s ≥ L/2`, read in the plumbing chart, are structures `J^a` on the plane, as in
`exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer`. Let `u_i` be smooth
solutions of the Floer equation `(du - X_{K_{L_i}})^{0,1} = 0` for `J_{L_i}` on `S`, with neck
lengths `L_i > 4` and energy at most `E₀`, whose input ends converge to contractible loops `γ₀ i`
and `γ₁ i` and whose output ends converge to one contractible loop `γ`, in `C¹` through charts of
`M`. Let `D₀ i` and `D₁ i` be caps of the input loops whose areas are bounded uniformly in `i` for
every closed two-form. Then only finitely many cap classes of `γ` are of the form
`D₀ i ⊔_{u_i} D₁ i`.

The input loops and their caps may depend on `i` because the loop at the capped end `q` does: for
solutions that extend across the capped puncture it is the constant loop at `u_i(c_q)`. The
homomorphisms `a` and `ch` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in particular
the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_pantsGlue_plumbedPerturbation_single_inf_of_floer (hω : ω.IsNondegenerate)
    (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJb : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w, realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (q.plumbingMap L) w) = Ja w)
    (hJe : ∀ r s t x, T₀ ≤ s → Jb (positiveEndChart r (s, t)) x = Jq r t x)
    (hiso : ∀ r, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        x' 0 = p → x' = x)
    (hL : ∀ i, 4 < L i)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
        (Complex.equivRealProdCLM.symm z) x Complex.I)
      (u i) z) ≤ ENNReal.ofReal E₀)
    {y₀ y₁ : ι → M} {y : M} {γ₀ : ∀ i, Path (y₀ i) (y₀ i)} {γ₁ : ∀ i, Path (y₁ i) (y₁ i)}
    {γ : Path y y}
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ i t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ i t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend₀ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₀),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .zero (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .zero (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .zero) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend₁ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₁),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .one (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .one (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .one) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hc₀ : ∀ i, ∃ v, IsSmoothBasedCap I (γ₀ i) v) (hc₁ : ∀ i, ∃ v, IsSmoothBasedCap I (γ₁ i) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (C₀ C₁ : closedForms I M 2 → ℝ)
    (D₀ : ∀ i, RawCap (γ₀ i)) (D₁ : ∀ i, RawCap (γ₁ i))
    (hD₀ : ∀ (φ : closedForms I M 2) i,
      |RawCap.area (φ.val : RoughForm I M ℝ 2) (hc₀ i) (D₀ i)| ≤ C₀ φ)
    (hD₁ : ∀ (φ : closedForms I M 2) i,
      |RawCap.area (φ.val : RoughForm I M ℝ 2) (hc₁ i) (D₁ i)| ≤ C₁ φ) :
    (range fun i ↦ SphericalCapClass.pantsGlue
      (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
      (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i))
        (SphericalCapClass.mk a ch (D₀ i)))
      (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i))
        (SphericalCapClass.mk a ch (D₁ i)))).Finite := by
  -- Every closed two-form has bounded integrals over the solutions, uniformly in the neck length.
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_plumbedPerturbation_single_inf_le_of_floer
      (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hq hH hHs hJa hJat
      hJb hJbt hJJb hJJa hJe hiso E₀
  exact SphericalCapClass.finite_range_pantsGlue_mk_of_forall_norm_setIntegral_le hu hγ₀ hγ₁ hγ
    hend₀ hend₁ hend hc₀ hc₁ h C C₀ C₁
    (fun φ i ↦ hC φ (L i) (hL i) ((hu i).of_le (by simp)) (hfloer i) (hE i)) D₀ D₁ hD₀ hD₁

/-- Auxiliary form of
`finite_setOf_pantsGlue_plumbedPerturbation_single_inf_zero_vsub_area_lt_of_floer` for both inputs:
the solutions of area less than `Λ` represent finitely many classes when the input loops `γ₀ i` and
`γ₁ i` and their caps `D₀ i` and `D₁ i` vary with the solution, if the areas of the caps for every
closed two-form are bounded and their capped actions, for the end Hamiltonians `update H q 0` of the
capping family, are bounded above. -/
private theorem finite_setOf_pantsGlue_mk_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJb : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w, realChart (q.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (q.plumbingMap L) w) = Ja w)
    (hJe : ∀ r s t x, T₀ ≤ s → Jb (positiveEndChart r (s, t)) x = Jq r t x)
    (hiso : ∀ r, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        x' 0 = p → x' = x)
    (hL : ∀ i, 4 < L i)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ : ι → M} {y : M} {γ₀ : ∀ i, Path (y₀ i) (y₀ i)} {γ₁ : ∀ i, Path (y₁ i) (y₁ i)}
    {γ : Path y y}
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ i t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ i t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend₀ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₀),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .zero (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .zero (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .zero) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend₁ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₁),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .one (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .one (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .one) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ i b, a (hurewiczIntHom M (y₀ i) 1 b) = sphereIntegralHom (y₀ i) hσ hdσ b)
    (ha₁ : ∀ i b, a (hurewiczIntHom M (y₁ i) 1 b) = sphereIntegralHom (y₁ i) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∀ i, ∃ v, IsSmoothBasedCap I (γ₀ i) v) (hc₁ : ∀ i, ∃ v, IsSmoothBasedCap I (γ₁ i) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (C₀ C₁ : closedForms I M 2 → ℝ)
    (D₀ : ∀ i, RawCap (γ₀ i)) (D₁ : ∀ i, RawCap (γ₁ i))
    (hD₀ : ∀ (φ : closedForms I M 2) i,
      |RawCap.area (φ.val : RoughForm I M ℝ 2) (hc₀ i) (D₀ i)| ≤ C₀ φ)
    (hD₁ : ∀ (φ : closedForms I M 2) i,
      |RawCap.area (φ.val : RoughForm I M ℝ 2) (hc₁ i) (D₁ i)| ≤ C₁ φ)
    {S₀ S₁ : ℝ} (hS₀ : ∀ i, SphericalCapClass.action hσ hdσ (ha₀ i) (update H q 0 .zero) (hc₀ i)
      (SphericalCapClass.mk a ch (D₀ i)) ≤ S₀)
    (hS₁ : ∀ i, SphericalCapClass.action hσ hdσ (ha₁ i) (update H q 0 .one) (hc₁ i)
      (SphericalCapClass.mk a ch (D₁ i)) ≤ S₁) (κ : SphericalCapClass a ch γ) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i))
          (SphericalCapClass.mk a ch (D₀ i)))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i))
          (SphericalCapClass.mk a ch (D₁ i))) -ᵥ κ = A) ∧ PeriodGroup.area _ _ A < Λ}.Finite := by
  have hHs₁ (r : Puncture) := (hHs r).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- The Hamiltonians are bounded, being periodic in time on a compact manifold.
  choose B hB using fun r ↦ (hH r).exists_bound_of_continuous_uncurry one_ne_zero (hHs r).continuous
  -- It suffices that every set of solutions of area less than `Λ` glues to finitely many classes.
  -- This holds as their energy is at most a constant, whatever their neck lengths.
  refine SphericalCapClass.finite_setOf_vsub_area_lt fun N hN ↦ ?_
  refine hω.finite_range_pantsGlue_plumbedPerturbation_single_inf_of_floer (V₀ := V₀) (V₁ := V₁)
    (V := V) (L := fun i : N ↦ L i) (u := fun i : N ↦ u i) hq hH hHs hJa hJat hJb hJbt hJJb hJJa hJe
    hiso (fun i ↦ hL i) (fun i ↦ hu i) (fun i ↦ hfloer i)
    (E₀ := S₀ + S₁ - SphericalCapClass.action hσ hdσ ha (H .inf) h κ + Λ + (B q + ∑ r, B r))
    (fun i ↦ ?_) (fun i ↦ hγ₀ i) (fun i ↦ hγ₁ i) (fun i ↦ hγ i) (fun i ↦ hend₀ i)
    (fun i ↦ hend₁ i) (fun i ↦ hend i) (fun i ↦ hc₀ i) (fun i ↦ hc₁ i) h C₀ C₁ (fun i ↦ D₀ i)
    (fun i ↦ D₁ i) (fun φ i ↦ hD₀ φ i) fun φ i ↦ hD₁ φ i
  obtain ⟨i, hiN⟩ := i
  have hJi {z : ℝ × ℝ} := cappingStructure_tames (z := z) hq hJat hJbt hJJb hJJa (hL i)
  obtain ⟨Φ₀, ξ₀, hξ₀, hp₀, ht₀, hs₀, hv₀⟩ := hend₀ i
  obtain ⟨Φ₁, ξ₁, hξ₁, hp₁, ht₁, hs₁, hv₁⟩ := hend₁ i
  obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .zero) (by decide) (hγ₀ i)
    (exists_isSmoothBasedCap_iff.1 (hc₀ i)).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .one) (by decide) (hγ₁ i)
    (exists_isSmoothBasedCap_iff.1 (hc₁ i)).1
  have hint := hω.integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto hq hH
    hHs₁ (hL i) ((hu i).of_le (by simp)) (hA i) (fun z hz ↦ hJi hz _) (hfloer i) (hγ₀ i) (hγ₁ i)
    (hγ i)
  have hle :=
  setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_action_add_action_sub_action_add
      hω hq hH hHs₁ hB (hL i) (hu i) (hA i) (hγ₀ i) (hγ₁ i) (hγ i) hξ₀ hp₀ ht₀ hs₀ hv₀ hξ₁ hp₁ ht₁
      hs₁ hv₁ hξ hp ht hs hv (ha₀ i) (ha₁ i) ha (hc₀ i) (hc₁ i)
      (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h (SphericalCapClass.mk a ch (D₀ i))
      (SphericalCapClass.mk a ch (D₁ i)) κ (fun z hz ↦ hJi hz _) (hfloer i) subset_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
    isOpen_thricePuncturedSphereReal.measurableSet).2 (.of_forall fun z hz ↦
      floerEnergyDensity_nonneg hω (hJi hz _) (hfloer i z hz)))]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  gcongr
  exacts [hS₀ i, hS₁ i, (hN i hiN).le]

/-- **Finitely many classes of the capping family at `0` below every area level.** Let `ω` be a
closed nondegenerate two-form on a closed manifold `M`, and let the Hamiltonians `H_r` and the
structures `J_L`, `J^a` and `J^b` be as in
`finite_range_pantsGlue_plumbedPerturbation_single_inf_of_floer`, for the capped input `q = 0`. Let
`u_i` be solutions of the Floer equation `(du - X_{K_{L_i}})^{0,1} = 0` for `J_{L_i}`, with neck
lengths `L_i > 4`, which are smooth on `S`, `C¹` at the capped puncture `0` and have integrable area
densities, and whose loops along the ends `1` and `∞` converge to the contractible loops `γ₁` and
`γ` in `C¹` through charts of `M`. Let `a` be a homomorphism on `H₂(M; ℤ)` which is the integral of
`ω` on spherical classes at the base points of `γ₁` and `γ` and at the points `u_i(0)`, and let `κ₁`
and `κ` be cap classes of `γ₁` and `γ`. Then for every `Λ` only finitely many classes `A` of area
less than `Λ` in the spherical period group are represented by a solution, that is, of the form
`A = (κ_c ⊔_{u_i} κ₁) -ᵥ κ`, with `κ_c` the constant cap class at `u_i(0)`.

The set is finite over all neck lengths together. No bound on the energy is assumed, and the areas
of the spherical classes may be dense in `ℝ`. For coefficients `n(A)` that count the pairs `(L, u)`
in the class `A` this says that only finitely many `A` of area less than `Λ` have `n(A) ≠ 0`. -/
theorem finite_setOf_pantsGlue_plumbedPerturbation_single_inf_zero_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hH : ∀ r, Periodic (H r) 1) (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJb : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord .zero z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w,
      realChart (Puncture.zero.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (Puncture.zero.plumbingMap L) w) = Ja w)
    (hJe : ∀ r s t x, T₀ ≤ s → Jb (positiveEndChart r (s, t)) x = Jq r t x)
    (hiso : ∀ r, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        x' 0 = p → x' = x)
    (hL : ∀ i, 4 < L i)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hu₀ : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (u i)
      (Complex.equivRealProdCLM Puncture.zero.endCenter))
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    {y₁ y : M} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend₁ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₁),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .one (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .one (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .one) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ i b,
      a (hurewiczIntHom M (u i (Complex.equivRealProdCLM Puncture.zero.endCenter)) 1 b) =
      sphereIntegralHom (u i (Complex.equivRealProdCLM Puncture.zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn
          (tendsto_comp_endChart_of_continuousAt (hu₀ i).continuousAt) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt (hu₀ i).continuousAt) (hγ i))
          (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
            (u i (Complex.equivRealProdCLM Puncture.zero.endCenter))).homotopyClass))
        (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i)
          (hγ i)) κ₁) -ᵥ κ = A) ∧ PeriodGroup.area _ _ A < Λ}.Finite := by
  induction κ₁ using SphericalCapClass.induction_on with | _ D =>
  exact hω.finite_setOf_pantsGlue_mk_vsub_area_lt_of_floer (by decide) hH hHs hJa hJat hJb hJbt hJJb
    hJJa hJe hiso hL hu hfloer hA
    (fun i ↦ tendsto_comp_endChart_of_continuousAt (hu₀ i).continuousAt) hγ₁ hγ
    (fun i ↦ exists_partialDiffeomorph_periodic_of_contMDiffAt (hu₀ i)) hend₁ hend
    ha₀ (fun _ ↦ ha₁) ha (fun _ ↦ ⟨_, isSmoothBasedCap_refl _⟩) (fun _ ↦ hc₁) h
    0 (fun φ ↦ |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₁ D|)
    (fun _ ↦ (isSmoothBasedCap_refl _).homotopyClass) (fun _ ↦ D)
    (fun φ _ ↦ (abs_area_homotopyClass_refl φ _).le) (fun _ _ ↦ le_rfl) (S₀ := 0)
    (fun i ↦ by rw [update_self, SphericalCapClass.action_zero_mk_refl]) (fun _ ↦ le_rfl) κ Λ

/-- **Finitely many classes of the capping family at `1` below every area level.** The analogue
of `finite_setOf_pantsGlue_plumbedPerturbation_single_inf_zero_vsub_area_lt_of_floer` for the
capped input `q = 1`: let `u_i` be solutions of the Floer equations of the capping family at `1`,
with neck lengths `L_i > 4`, which are smooth on `S`, `C¹` at the capped puncture `1` and have
integrable area densities, and whose loops along the ends `0` and `∞` converge to the
contractible loops `γ₀` and `γ` in `C¹` through charts of `M`. Then for all cap classes `κ₀` of
`γ₀` and `κ` of `γ` and every `Λ` only finitely many classes `A` of area less than `Λ` in the
spherical period group are of the form `A = (κ₀ ⊔_{u_i} κ_c) -ᵥ κ`, with `κ_c` the constant cap
class at `u_i(1)`. The set is finite over all neck lengths together. -/
theorem finite_setOf_pantsGlue_plumbedPerturbation_single_inf_one_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hH : ∀ r, Periodic (H r) 1) (hHs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H r)))
    (hJa : ∀ α, ContinuousOn (almostComplexInChartAt I α Ja) (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ w x, (hω.symplecticFormAt x).Tames (Ja w x))
    (hJb : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jb)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (Jb z x))
    (hJJb : ∀ L, 4 < L → ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord .one z).1 ≤ L / 2 →
      J L z = Jb z)
    (hJJa : ∀ L, 4 < L → ∀ w,
      realChart (Puncture.one.plumbingMap L) w ∈ thricePuncturedSphereReal →
      (positiveEndCoord inf w).1 ≤ L / 2 → J L (realChart (Puncture.one.plumbingMap L) w) = Ja w)
    (hJe : ∀ r s t x, T₀ ≤ s → Jb (positiveEndChart r (s, t)) x = Jq r t x)
    (hiso : ∀ r, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
        x' 0 = p → x' = x)
    (hL : ∀ i, 4 < L i)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hu₁ : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (u i)
      (Complex.equivRealProdCLM Puncture.one.endCenter))
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L i) z (u i z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one (L i)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one (L i)
            (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y : M} {γ₀ : Path y₀ y₀} {γ : Path y y}
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend₀ : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V₀),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .zero (s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .zero (s, t))) - ξ t‖ +
          ‖fderiv ℝ (Φ ∘ u i ∘ endChart .zero) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hend : ∀ i, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart .inf (-s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart .inf (-s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart .inf (-z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ i b,
      a (hurewiczIntHom M (u i (Complex.equivRealProdCLM Puncture.one.endCenter)) 1 b) =
      sphereIntegralHom (u i (Complex.equivRealProdCLM Puncture.one.endCenter)) hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (κ₀ : SphericalCapClass a ch γ₀) (κ : SphericalCapClass a ch γ) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn
          (hγ₀ i) (tendsto_comp_endChart_of_continuousAt (hu₁ i).continuousAt) (hγ i))
        (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i)
          (hγ i)) κ₀)
        (SphericalCapClass.transport (pairOfPantsSeam (hu i).continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt (hu₁ i).continuousAt) (hγ i))
          (SphericalCapClass.mk a ch (isSmoothBasedCap_refl (I := I)
            (u i (Complex.equivRealProdCLM Puncture.one.endCenter))).homotopyClass)) -ᵥ κ = A) ∧
      PeriodGroup.area _ _ A < Λ}.Finite := by
  induction κ₀ using SphericalCapClass.induction_on with | _ D =>
  exact hω.finite_setOf_pantsGlue_mk_vsub_area_lt_of_floer (by decide) hH hHs hJa hJat hJb hJbt hJJb
    hJJa hJe hiso hL hu hfloer hA
    hγ₀ (fun i ↦ tendsto_comp_endChart_of_continuousAt (hu₁ i).continuousAt) hγ
    hend₀ (fun i ↦ exists_partialDiffeomorph_periodic_of_contMDiffAt (hu₁ i)) hend
    (fun _ ↦ ha₀) ha₁ ha (fun _ ↦ hc₀) (fun _ ↦ ⟨_, isSmoothBasedCap_refl _⟩) h
    (fun φ ↦ |RawCap.area (φ.val : RoughForm I M ℝ 2) hc₀ D|) 0
    (fun _ ↦ D) (fun _ ↦ (isSmoothBasedCap_refl _).homotopyClass)
    (fun _ _ ↦ le_rfl) (fun φ _ ↦ (abs_area_homotopyClass_refl φ _).le) (S₁ := 0)
    (fun _ ↦ le_rfl) (fun i ↦ by rw [update_self, SphericalCapClass.action_zero_mk_refl]) κ Λ

end TauCeti.SmoothTwoForm.IsNondegenerate
