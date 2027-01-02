/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Regular
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Chart
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Isolation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Decay

/-!
# Regular moduli spaces of Floer pairs of pants in a closed manifold are manifolds

Let `(M, σ)` be a closed symplectic manifold, and let `K` and `J` be smooth Floer data on the pair
of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J`
tamed by `σ` and nondegenerate one-periodic orbits of the `H_q`. Fix contractible one-periodic
orbits `x_q` of the `H_q`, cap classes `κ_q` of the orbits, and a class `A` in the period group. The
Floer pairs of pants with the orbits `x_q` and the class `A` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`) form a subspace of `C(S, M)` with the
compact-open topology, the moduli space `TauCeti.SmoothTwoForm.floerPairOfPantsClassSpace`. The pair
of pants has no automorphisms preserving its ends, so nothing is divided out. All solutions in this
space have the same index, `2 c₁(A) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`, where `2n` is
the dimension of `M`.

A Floer pair of pants is regular if its linearized Floer operator is onto and Fredholm
(`TauCeti.SmoothTwoForm.HasSurjectiveFloerLinearization`). This file shows that the moduli space is
homeomorphic to an open subset of `ℝᵐ` near a regular solution of index `m`. So if all solutions of
class `A` are regular, the moduli space, which is Hausdorff and second countable as a subspace of
`C(S, M)`, is a topological manifold whose dimension is the index. The zero-dimensional moduli
spaces are counted by the pair-of-pants product, and the one-dimensional ones are used to show that
the product is a chain map. Nothing is assumed on the values of `[σ]` and `c₁` on spheres, so `M`
need not be monotone. Compactness is not claimed.

If `J` is compatible with `σ`, then every Floer pair of pants has a chart in which, for every smooth
torsion-free connection, its linearized operator is Fredholm with the index of the solution as its
index, so there regularity is surjectivity of the operator alone.

## The proof

By `TauCeti.SmoothTwoForm.IsFloerChart.exists_openPartialHomeomorph` there are two points to check
for a solution `u` of class `A`.

* **No energy is lost.** Solutions of class `A` which are near `u` locally uniformly are near `u`
  uniformly on `S`, since the class determines the energy
  (`TauCeti.SmoothTwoForm.IsFloerPairOfPants.eventually_nhds_forall_mem`).
* **Solutions in a chart lie in the moduli space.** Let `Φ` be a chart along `u`, and let `ξ` tend
  to zero along the ends of `S`, as the elements of `W^{1,p}_0(S, F)` do for `2 < p < ∞`. If
  `Φ(·, ξ)` solves the Floer equation, then it has the same orbits as `u`, so its energy is finite,
  and it has the same class as `u` because of the homotopy `Φ(·, μ ξ)`, `0 ≤ μ ≤ 1`.

## Main definitions

* `TauCeti.SmoothTwoForm.floerPairOfPantsClassSpace`: the moduli space of Floer pairs of pants with
  fixed orbits and class.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `iUnion_floerPairOfPantsClassSpace` and `pairwise_disjoint_floerPairOfPantsClassSpace`: the moduli
  space of all classes is the disjoint union of those of the single classes.
* `IsFloerPairOfPants.exists_isFloerPairOfPants_apply_productClass_eq`: a solution in a chart along
  a Floer pair of pants is a Floer pair of pants of the same class.
* `IsFloerPairOfPants.exists_isFloerChart_hasSurjectiveFloerLinearization_of_surjective`: for `J`
  compatible with `σ`, a solution is regular as soon as its linearized operator is onto.
* `exists_openPartialHomeomorph_floerPairOfPantsClassSpace`: the chart at a regular solution.
* `nonempty_chartedSpace_floerPairOfPantsClassSpace`: a regular moduli space is a manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of pairs of pants in the different classes.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces near regular curves.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Set
  AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

/-! ### The moduli space of a class -/

section ClassSpace

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {X : Puncture → ℝ → (x : M) → TangentSpace I x} {x : ∀ q, contractiblePeriodicSolutions (X q) 1}

/-- The **moduli space of Floer pairs of pants of class `A`**: the continuous maps `S → M` which are
Floer pairs of pants with contractible orbits `x_q`, and of class `A` relative to the cap classes
`κ_q` of the orbits, with the topology of `C(S, M)`. -/
def floerPairOfPantsClassSpace (σ : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c) :
    Set C(thricePuncturedSphereReal, M) :=
  {f | ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
    hu.productClass κ = A ∧ ∀ z, f z = u z}

variable {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {κ : ∀ q, OrbitCapClass a c (x q)} {A : SphericalPeriodGroup a c}
  {f : C(thricePuncturedSphereReal, M)}

@[simp]
theorem mem_floerPairOfPantsClassSpace : f ∈ floerPairOfPantsClassSpace σ K J κ A ↔
    ∃ (u : ℝ × ℝ → M) (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = A ∧ ∀ z, f z = u z :=
  Iff.rfl

/-- The restriction to `S` of a Floer pair of pants `u` lies in the moduli space of class `A`
exactly when `u` has the class `A`. -/
theorem mem_floerPairOfPantsClassSpace_iff_of_forall_apply_eq (h : ∀ z, f z = u z)
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) :
    f ∈ floerPairOfPantsClassSpace σ K J κ A ↔ hu.productClass κ = A :=
  ⟨fun ⟨_, hv, hvA, hfv⟩ ↦ (hu.productClass_congr hv (fun z hz ↦
    (h ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)) κ).trans hvA, fun hA ↦ ⟨u, hu, hA, h⟩⟩

variable (σ K J κ) in
/-- The moduli spaces of different classes are disjoint. -/
theorem pairwise_disjoint_floerPairOfPantsClassSpace :
    Pairwise (Disjoint on floerPairOfPantsClassSpace σ K J κ) := fun _ _ hA ↦
  disjoint_left.2 fun _ ⟨_, hu, huA, h⟩ hf ↦
    hA (huA.symm.trans ((mem_floerPairOfPantsClassSpace_iff_of_forall_apply_eq h hu).1 hf))

variable (σ K J κ) in
/-- The moduli spaces of the different classes make up the moduli space of all Floer pairs of pants
with the given orbits. -/
theorem iUnion_floerPairOfPantsClassSpace : ⋃ A, floerPairOfPantsClassSpace σ K J κ A =
    floerPairOfPantsSpace σ K J fun q t ↦ (x q).val (q.endSign * t) := by
  ext f
  simp only [mem_iUnion, mem_floerPairOfPantsClassSpace, mem_floerPairOfPantsSpace]
  exact ⟨fun ⟨_, u, hu, _, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨_, u, hu, rfl, h⟩⟩

end ClassSpace

/-! ### Solutions in a chart -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}

/-- **Maps in a chart have the same class.** Let `u` and `v` be Floer pairs of pants with the same
contractible orbits, and let `v = Φ(·, ξ)` on `S` for a chart `Φ` along `u` and a continuous `ξ`
with values in the ball of the chart, which tends to zero along the ends. Then `u` and `v` have the
same class, by the homotopy `Φ(·, μ ξ)`. -/
private theorem productClass_eq_of_eqOn_apply {X : Puncture → ℝ → (x : M) → TangentSpace I x}
    {x : ∀ q, contractiblePeriodicSolutions (X q) 1} {v : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v)
    {Φ : ℝ × ℝ → F → M} {r : ℝ}
    (hΦ : IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r) {ξ : ℝ × ℝ → F}
    (hξc : ContinuousOn ξ thricePuncturedSphereReal)
    (hξr : ∀ z ∈ thricePuncturedSphereReal, ‖ξ z‖ < r)
    (hξ : ∀ q t, Tendsto (ξ ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 0))
    (hvξ : EqOn v (fun z ↦ Φ z (ξ z)) thricePuncturedSphereReal)
    (κ : ∀ q, OrbitCapClass a c (x q)) : hv.productClass κ = hu.productClass κ := by
  obtain ⟨hξin, hξout⟩ := tendsto_endChart_of_tendsto_positiveEndChart (y := fun _ _ ↦ (0 : F)) hξ
  have hsmul {l : Filter (ℝ × ℝ)} {e : ℝ × ℝ → ℝ × ℝ} (h : Tendsto (ξ ∘ e) l (𝓝 0))
      (μ : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ (z.1 : ℝ) • ξ (e z.2)) (𝓝 μ ×ˢ l) (𝓝 0) := by
    simpa using ((continuous_subtypeVal.tendsto μ).comp tendsto_fst).smul (h.comp tendsto_snd)
  rw [hu.productClass_eq_pairOfPantsClass, hv.productClass_eq_pairOfPantsClass]
  refine (pairOfPantsClass_eq_of_continuous _ _ _ κ _ _ _
    (U := fun μ z ↦ Φ z ((μ : ℝ) • ξ z)) ?_ (fun q hq μ t ↦ ?_) (fun μ t ↦ ?_)
    (fun z hz ↦ by simp [hΦ.apply_zero z hz]) fun z hz ↦ by simp [hvξ hz]).symm
  · refine hΦ.contMDiffOn.continuousOn.comp (f := fun z : unitInterval × ℝ × ℝ ↦
      (z.2, (z.1 : ℝ) • ξ z.2)) (continuousOn_snd.prodMk
        (continuous_subtypeVal.fst'.continuousOn.smul
          (hξc.comp continuousOn_snd fun z hz ↦ hz.2))) fun z hz ↦ ⟨hz.2, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt (hξr _ hz.2)
  · refine hΦ.tendsto_apply ?_ ((hu.tendsto_input hq t).comp tendsto_snd) (hsmul (hξin q hq t) μ)
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with z hz
    exact endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz _
  · refine hΦ.tendsto_apply ?_ ((hu.tendsto_output t).comp tendsto_snd) (hsmul (hξout t) μ)
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with z hz
    exact endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz _

variable [I.Boundaryless]
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **Solutions in a chart along a Floer pair of pants are Floer pairs of pants of the same class.**
Let `σ` be a closed nondegenerate two-form on a closed manifold `M`, whose integral over spheres is
`a` of their Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal
beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ`. Let `u`
be a Floer pair of pants with contractible orbits `x_q`, and `Φ` a chart along `u`
(`TauCeti.SmoothTwoForm.IsFloerChart`). Let `ξ` have values in the ball of the chart and tend to
zero along the ends of `S`. If `Φ(·, ξ)` is a `C¹` solution of the Floer equation on `S`, then it is
a Floer pair of pants with the orbits `x_q`, in particular of finite energy, and it has the class of
`u`. -/
theorem IsFloerPairOfPants.exists_isFloerPairOfPants_apply_productClass_eq
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    {Φ : ℝ × ℝ → F → M} {r : ℝ}
    (hΦ : IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r) {ξ : ℝ × ℝ → F}
    (hξc : ContinuousOn ξ thricePuncturedSphereReal)
    (hξr : ∀ z ∈ thricePuncturedSphereReal, ‖ξ z‖ < r)
    (hξ : ∀ q t, Tendsto (ξ ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 0))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z ↦ Φ z (ξ z)) thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (Φ z (ξ z)))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ Φ z (ξ z)) z).toLinearMap) (κ : ∀ q, OrbitCapClass a c (x q)) :
    ∃ hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) fun z ↦ Φ z (ξ z),
      hv.productClass κ = hu.productClass κ := by
  have h := isFloerPairOfPants_of_forall_tendsto hσ ha hK hKH hH hHs hJ hJt hJe hv hfl fun q t ↦ by
    refine hΦ.tendsto_apply ?_ (hu.tendsto q t) (hξ q t)
    filter_upwards [prod_mem_prod (Ioi_mem_atTop 0) univ_mem] with w hw
    exact positiveEndChart_mem_thricePuncturedSphereReal hw.1
  exact ⟨h, productClass_eq_of_eqOn_apply hu h hΦ hξc hξr hξ (fun _ _ ↦ rfl) κ⟩

/-! ### Regular solutions -/

variable [FiniteDimensional ℂ F]

/-- **Floer pairs of pants with surjective linearization are regular.** Let `(M, σ)` be a closed
symplectic manifold and `F` a complex inner product space of the real dimension of `M`. Let `K` and
`J` be smooth Floer data, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`,
with `J` compatible with `σ`. Then every Floer pair of pants `u` of index `n` with nondegenerate
contractible orbits has a chart with uniform coefficients such that `u` is regular of index `n` as
soon as the linearized operator in this chart, for some smooth torsion-free connection and some
`2 < p < ∞`, is onto. -/
theorem IsFloerPairOfPants.exists_isFloerChart_hasSurjectiveFloerLinearization_of_surjective
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) {n : ℕ} (hind : hu.index hσ hc hHs κ = n) :
    ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ),
      IsFloerChart σ thricePuncturedSphereReal cylindricalWeight K J u Φ r ∧
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)], cov.IsTorsionFree →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 < p → p ≠ ∞ →
        Surjective ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
              (σ.floerFrameConformalJetCoeff cov cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
                (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
                fun z ↦ fiberChartFrame I Φ z 0)).comp
            (ConformalSobolev.W1p F thricePuncturedSphereReal cylindricalWeight p).subtypeL) →
        HasSurjectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u
          n := by
  obtain ⟨Φ, r, hΦ, h⟩ :=
    hu.exists_isFloerChart hσ hc hF hK hKH hH hHs hJ hJc hJe hx κ
  refine ⟨Φ, r, hΦ, fun cov _ htor p hp hp₂ hpt hs ↦ ?_⟩
  obtain ⟨hDf, hDi⟩ := h cov htor hp₂.le hpt
  exact hasSurjectiveFloerLinearization_iff.2
    ⟨Φ, r, hΦ, cov, htor, p, hp, hp₂, hpt, hs, hDf, hDi.trans hind⟩

variable (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  {κ : ∀ q, OrbitCapClass a c (x q)} {A : SphericalPeriodGroup a c} {n : ℕ}

include ha hK hKH hH hHs hJ hJt hJe hnd

/-- **The moduli space of Floer pairs of pants is locally Euclidean at a regular solution.** Let `σ`
be a closed nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of
their Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the
height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of the `H_q`. Let `u` be a Floer pair of pants with contractible orbits `x_q`
and class `A`, which is regular of index `n`: in a chart along `u` its linearized Floer operator
`W^{1,p}_0(S, F) → Lᵖ(S, F)`, `2 < p < ∞`, is onto and Fredholm of index `n`. Then a neighbourhood
of `u` in the moduli space `TauCeti.SmoothTwoForm.floerPairOfPantsClassSpace` of class `A` is
homeomorphic to an open subset of `ℝⁿ`. -/
theorem exists_openPartialHomeomorph_floerPairOfPantsClassSpace
    (f : floerPairOfPantsClassSpace σ K J κ A) (hfu : ∀ z, f.val z = u z)
    (hreg : HasSurjectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u
      n) :
    ∃ φ : OpenPartialHomeomorph (floerPairOfPantsClassSpace σ K J κ A) (EuclideanSpace ℝ (Fin n)),
      f ∈ φ.source := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨v, hv, rfl, hfv⟩ := mem_floerPairOfPantsClassSpace.1 hf
  have hvu : EqOn u v thricePuncturedSphereReal := fun z hz ↦
    (hfu ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)
  obtain ⟨Φ, r, hΦ, cov, htor, p, _, hp, hpt, hD⟩ :=
    hasSurjectiveFloerLinearization_iff.1 (hreg.congr hvu)
  refine hΦ.exists_openPartialHomeomorph hasBoundedGeometry_cylindricalWeight
    isHeight_cylindricalHeight hv.isComplexLinearMap hσ
    (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) (fun α ↦ (hJ α).of_le (by simp)) htor hp hpt hD
    hf hfv (fun D hDo hdiag ↦ ?_) fun x hx hsol hfl g hg ↦ ?_
  · filter_upwards [hv.eventually_nhds_forall_mem hσ ha hK hKH hH hHs hJ hJt hJe hnd κ hDo hdiag
      hfv] with g hg ⟨w, hw, hwA, hgw⟩
    exact ⟨w, hw.contMDiffOn_one, hw.isComplexLinearMap, hgw, hg w hw hwA hgw⟩
  · have hξ (q : Puncture) (t : ℝ) : Tendsto (continuousValue p
        hasBoundedGeometry_cylindricalWeight x ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 0) :=
      (tendsto_prod_top_iff.2 (tendstoUniformly_continuousValue_comp_positiveEndChart hp hpt x
        q)).mono_left (prod_mono le_rfl le_top)
    obtain ⟨h, hκ⟩ := hv.exists_isFloerPairOfPants_apply_productClass_eq hσ ha hK hKH hH hHs hJ hJt
      hJe hΦ (continuousValue p hasBoundedGeometry_cylindricalWeight x).continuous.continuousOn
      (fun z _ ↦ hx z) hξ hsol hfl κ
    exact ⟨_, h, hκ, hg⟩

/-- **A regular moduli space of Floer pairs of pants is a manifold.** Let `σ` be a closed
nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of the `H_q`. If all Floer pairs of pants with the contractible orbits `x_q` and
the class `A` are regular of index `n`, then their moduli space
`TauCeti.SmoothTwoForm.floerPairOfPantsClassSpace` has an atlas with values in `ℝⁿ`. It is Hausdorff
and second countable as a subspace of `C(S, M)`, so it is a topological manifold of dimension
`n`. -/
theorem nonempty_chartedSpace_floerPairOfPantsClassSpace
    (hreg : ∀ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.productClass κ = A →
        HasSurjectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K J u n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (floerPairOfPantsClassSpace σ K J κ A)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun f ↦ ?_
  obtain ⟨u, hu, hA, hfu⟩ := mem_floerPairOfPantsClassSpace.1 f.property
  exact exists_openPartialHomeomorph_floerPairOfPantsClassSpace hσ ha hK hKH hH hHs hJ hJt hJe hnd f
    hfu (hreg u hu hA)

end TauCeti.SmoothTwoForm
