/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Manifold.ContMDiff.Family
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The classes of Floer pairs of pants in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on
the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with
`J` tamed by `σ`. The Floer pairs of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) with fixed
contractible orbits `x_q` are sorted by their class in the period group, relative to cap classes
`κ_q` of the orbits (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`). Two properties of
the set of these classes make a count of solutions, class by class, a series in the completed
coefficient ring of Floer homology.

* The areas of the classes are bounded below, since the energy is nonnegative and the integrated
  curvature of `K` is bounded
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.hamiltonianAction_le_add_add_area_productClass_add`).
* If the one-periodic orbits of the `H_q` are isolated, for instance nondegenerate, only finitely
  many classes have area less than a given `L`. This file proves this second property.

The second property does not follow from the first: the area may take infinitely many values in a
bounded interval on the spherical classes, even on those of a given first Chern number. It is a
compactness property of the solutions. Solutions of bounded energy have bounded integrals of every
closed two-form, not only of `σ`, so their classes lie in a bounded part of a finitely generated
group. No monotonicity is assumed, and nothing is assumed of the bubbling of spheres or of the
regularity of the data.

Both finiteness statements hold uniformly for a family of data `K_p`, `J_p` which is smooth in a
parameter `p`, with `J_p` tamed by `σ`, and has fixed ends `H_q(t) dt` and `J_q(t)` with isolated
one-periodic orbits, over any compact set `C` of parameters: the solutions for the
data at all `p ∈ C` together represent finitely many classes below every area level. This is what a
homotopy between two choices of data needs. The statements for one choice of data are the case of a
constant family over a point.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_setOf_exists_productClass_eq_and_setIntegral_floerEnergyDensity_le_of_isCompact`:
  solutions of bounded energy over a compact family of data represent finitely many classes.
* `finite_setOf_exists_productClass_eq_and_area_lt_of_isCompact`: finitely many classes of solutions
  over a compact family of data below every area level.
* `finite_setOf_productClass_eq_and_setIntegral_floerEnergyDensity_le`: solutions of bounded energy
  represent finitely many classes.
* `finite_setOf_productClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product over the Novikov ring.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

section Family

/-! ### Families of data -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {C : Set P} (hC : IsCompact C)
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
  (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      y' 0 = z → y' = y)

include hC hKH hH hHs hJ hJe hiso

/-- **Floer pairs of pants of bounded energy represent finitely many classes, uniformly over a
compact family of data.** Let `σ` be a nondegenerate two-form on a closed manifold, not necessarily
closed. Let `K_p` and `J_p` be Floer data which over a compact set `C` of parameters are smooth
jointly in the parameter, with `J_p` tamed by `σ`, and have the same ends `H_q(t) dt` and `J_q(t)`,
with isolated one-periodic orbits of the `H_q`: no other one-periodic orbit starts near the starting
point of one. Nondegenerate orbits are isolated. For contractible orbits `x_q` with cap classes
`κ_q` and every `E₀`, only finitely many classes in the period group are the class of a Floer pair
of pants for the data at some `p ∈ C`, with the orbits `x_q` and energy at most `E₀`. The
homomorphisms `a` and `c` that define the cap classes are arbitrary. -/
theorem finite_setOf_exists_productClass_eq_and_setIntegral_floerEnergyDensity_le_of_isCompact
    (hω : σ.IsNondegenerate)
    (hK : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (κ : ∀ q, OrbitCapClass a c (x q)) (E₀ : ℝ) :
    {B : SphericalPeriodGroup a c | ∃ p ∈ C, ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K p) (J p) (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B ∧ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · simp
  have hK' {p} (hp : p ∈ C) (z) (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :=
    (hK p hp z hz x v).contMDiffAt_prod_prod_slice_right
  have hJ' {p} (hp : p ∈ C) (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
    (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩
  obtain ⟨hJq, -, -⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart (hJ' hp₀)
    (hJt p₀ hp₀) (hJe p₀ hp₀)
  have hX (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_of_family (n := 0)
      (fun p hp z hz x v ↦ (hK p hp z hz x v).of_le (by simp)) w α).continuousOn
  -- The classes are determined by the glued cap classes, of which there are finitely many.
  let ι := {r : P × (ℝ × ℝ → M) // r.1 ∈ C ∧
    ∃ _ : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) r.2,
      ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K r.1 (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K r.1 (equivRealProdCLM.symm z) x Complex.I) r.2 z ≤ E₀}
  have hp (i : ι) : i.val.1 ∈ C := i.property.1
  have hu (i : ι) := i.property.2.choose
  have hs (i : ι) := (hu i).contMDiffOn (K := K i.val.1) hω (hK' (hp i)) (hJ' (hp i))
  have hL (i : ι) (q : Puncture) := (hu i).hasLoopLimit (K := K i.val.1) hω (hK' (hp i))
    (hKH _ (hp i)) hH hHs (hJ' (hp i)) (hJt _ (hp i)) (hJe _ (hp i)) q
  have hcap (q : Puncture) := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) (x q)
  have hfin := hω.finite_range_pantsGlue_of_floer_of_hasLoopLimit (T₀ := T₀)
    (p := fun i : ι ↦ i.val.1) (u := fun i : ι ↦ i.val.2) hC (hX 1) (hX Complex.I)
    (fun α ↦ (hJ α).continuousOn)
    (fun q α ↦ contDiffOn_almostComplexInChartAt_comp ((hJq q α).of_le (by norm_num))
      contDiff_snd fun w hw ↦ ⟨mem_univ _, hw.2⟩)
    hJt hKH hH (fun q ↦ (hHs q).of_le (by simp)) hJe
    hiso hp hs
    (fun i ↦ (hu i).isComplexLinearMap)
    (fun i ↦ (hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
      isOpen_thricePuncturedSphereReal.measurableSet (K := fun _ ↦ K i.val.1)
      (J := fun _ ↦ J i.val.1) (u := fun _ ↦ i.val.2) (fun _ ↦ hJt _ (hp i))
      (fun _ ↦ (hu i).isComplexLinearMap) (fun _ ↦ (hu i).integrableOn)
      (fun _ ↦ i.property.2.choose_spec)).2.2 0)
    (fun i ↦ (hu i).tendsto_input (by decide)) (fun i ↦ (hu i).tendsto_input (by decide))
    (fun i ↦ (hu i).tendsto_output)
    (fun i q hq ↦ ⟨_, by simpa [comp_def, Puncture.endSign_eq_one hq] using hL i q⟩)
    (fun i ↦ ⟨_, by simpa using hL i .inf⟩) (hcap .zero) (hcap .one) (hcap .inf)
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
  refine (hfin.image (· -ᵥ OrbitCapClass.toSphericalCapClass (κ .inf))).subset ?_
  rintro _ ⟨p, hp, u, hu', rfl, hE⟩
  refine ⟨_, ⟨⟨(p, u), hp, hu', hE⟩, rfl⟩, ?_⟩
  rw [IsFloerPairOfPants.productClass_def, SphericalCapClass.pairOfPantsGlue_def]

/-- **Finitely many classes of Floer pairs of pants below every area level, uniformly over a compact
family of data.** Let `a` be the integral of `σ` on spherical classes. Let `K_p` be smooth in the
parameter `p` of an open set `O`. Over a compact set `C ⊆ O` let the `J_p` be smooth jointly in the
parameter and tamed by `σ`, and let the data `K_p`, `J_p` have the same ends `H_q(t) dt` and
`J_q(t)`, with isolated one-periodic orbits of the `H_q`.
For contractible orbits `x_q` with cap classes `κ_q` and every `L`, only finitely many classes of
area less than `L` in the period group are the class of a Floer pair of pants with the orbits `x_q`
for the data at some `p ∈ C`. The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_exists_productClass_eq_and_area_lt_of_isCompact {O : Set P}
    (hσ : σ.IsSymplectic) (hO : IsOpen O) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ) :
    {B : SphericalPeriodGroup a c | (∃ p ∈ C, ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K p) (J p) (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B) ∧ PeriodGroup.area _ _ B < L}.Finite := by
  obtain ⟨R, -, hR⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
      (H := fun _ ↦ H) hO hC hCO (fun p hp z hz x v ↦ (hK p hp z hz x v).of_le (by simp)) hKH
      (fun _ _ ↦ hH) (fun _ _ q ↦ (hHs q).of_le (by simp)) isCompact_univ
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_exists_productClass_eq_and_setIntegral_floerEnergyDensity_le_of_isCompact
    hC hKH hH hHs hJ hJe hiso hσ.isNondegenerate (fun p hp ↦ hK p (hCO hp)) hJt κ
    (CappedOrbit.hamiltonianAction hσ ha (hHs .zero) ⟨x .zero, κ .zero⟩ +
      CappedOrbit.hamiltonianAction hσ ha (hHs .one) ⟨x .one, κ .one⟩ -
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) ⟨x .inf, κ .inf⟩ + L + R)).subset ?_
  rintro _ ⟨⟨p, hp, u, hu, rfl⟩, hL⟩
  refine ⟨p, hp, u, hu, rfl, ?_⟩
  have h := hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action (K := K p)
    hσ.isNondegenerate ha
    (fun z hz x v ↦ (hK p (hCO hp) z hz x v).contMDiffAt_prod_prod_slice_right) (hKH p hp) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
      (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩)
    (hJt p hp) (hJe p hp) κ
  dsimp only at h
  rw [h]
  linarith [(abs_le.1 (hR p hp u (mapsTo_univ _ _))).1]

end Family

section Datum

/-! ### One datum -/

variable {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hω : σ.IsNondegenerate)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      y' 0 = z → y' = y)

include hω hK hKH hH hHs hJ hJt hJe hiso

/-- **Floer pairs of pants of bounded energy represent finitely many classes.** Let `σ` be a
nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic orbits
of the `H_q` be isolated, which holds if they are nondegenerate. For contractible orbits `x_q` with
cap classes `κ_q` and every `E₀`, only finitely many classes in the period group are the class of a
Floer pair of pants with the orbits `x_q` and energy at most `E₀`. The homomorphisms `a` and `c`
that define the cap classes are arbitrary. -/
theorem finite_setOf_productClass_eq_and_setIntegral_floerEnergyDensity_le
    (κ : ∀ q, OrbitCapClass a c (x q)) (E₀ : ℝ) :
    {B : SphericalPeriodGroup a c | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B ∧ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  simpa using finite_setOf_exists_productClass_eq_and_setIntegral_floerEnergyDensity_le_of_isCompact
    (P := Unit) (K := fun _ ↦ K) (J := fun _ ↦ J) (isCompact_singleton (x := 0))
    (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJe) hiso hω
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hJt) κ E₀

omit hω hJt in
/-- **Finitely many classes of Floer pairs of pants below every area level.** Let `a` be the
integral of `σ` on spherical classes, and let the one-periodic orbits of the `H_q` be isolated.
For contractible orbits `x_q` with cap classes `κ_q` and every `L`, only finitely many classes of
area less than `L` in the period group are the class of a Floer pair of pants with the orbits `x_q`.
The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_productClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ) :
    {B : SphericalPeriodGroup a c | (∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = B) ∧ PeriodGroup.area _ _ B < L}.Finite := by
  simpa using finite_setOf_exists_productClass_eq_and_area_lt_of_isCompact
    (P := Unit) (K := fun _ ↦ K) (J := fun _ ↦ J) (isCompact_singleton (x := 0))
    (fun _ _ ↦ hKH) hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩)
    (fun _ _ ↦ hJe) hiso hσ isOpen_univ (subset_univ _)
    (fun _ _ z hz x v ↦ (hK z hz x v).contMDiffAt_prod_prod_const) (fun _ _ ↦ hJt) ha κ L

end Datum

end Finite

end TauCeti.SmoothTwoForm
