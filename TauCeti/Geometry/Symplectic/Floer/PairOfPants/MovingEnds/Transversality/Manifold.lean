/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Linearization.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Evaluation
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Hamiltonian variations make the operator of a sphere with moving input ends in a manifold onto

Let `M` be a manifold with a nondegenerate two-form `σ`, for example a symplectic manifold, and let
`U = ℂ ∖ {c i}`, `i ∈ ι`, be a sphere with moving input ends: an input end at every center `c i` and
an output end at `∞`. With three inputs these are the domains of the family which proves the
associativity of the pair-of-pants product. Let `u : U → M` solve the Floer equation
`(du - X_K)^{0,1} = 0` and converge along the ends to nondegenerate one-periodic orbits. The
linearized Floer operator along `u`, read in a complex frame which far out on every end is a unitary
frame near the orbit, is a Fredholm operator `D_u` for the cylindrical metric of the sphere, from
`W^{1,2}_0(U, F)` to `L²(U, F)` and from `W^{1,p}_0(U, F)` to `Lᵖ(U, F)` for `2 ≤ p < ∞`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Linearization.Fredholm`).
It need not be onto. Only far out on the ends is the Hamiltonian perturbation prescribed, and
transversality for the moduli spaces of these spheres is achieved by varying it elsewhere.

This file proves that finitely many such variations suffice for a given `u`. Let `O ⊆ U` be open and
nonempty and let `W` be a neighbourhood of the graph of `u` over `O`. The map `u` may be constant on
`O`.

* **On `W^{1,2}`.** There are Hamiltonian variations `y₁, …, y_N` supported in `W`
  (`TauCeti.SmoothTwoForm.frameHamiltonianVariationsOn`) such that `(ξ, b) ↦ D_u ξ + ∑ bᵢ yᵢ` maps
  `W^{1,2}_0(U, F) × ℝᴺ` onto `L²(U, F)`
  (`exists_surjective_coprod_frameHamiltonianVariationsOn_of_movingEnds`).
* **On `W^{1,p}`, with marked points.** For `2 < p < ∞`, where sections are continuous, there are
  variations `d₁, …, d_N` supported in `W`
  (`TauCeti.SmoothTwoForm.conformalFrameHamiltonianVariationsOn`) such that `D_u ξ + ∑ bᵢ dᵢ` can be
  prescribed in `Lᵖ(U, F)` together with the tangent vectors at `u (z j)` which `ξ` represents, for
  finitely many points `z j` of `U`
  (`exists_hamiltonianVariations_forall_exists_continuousValue_eq_of_movingEnds`). Without marked
  points this says that `(ξ, b) ↦ D_u ξ + ∑ bᵢ dᵢ` is onto.

These are in the namespace `TauCeti.Floer`. The operators are the linearizations at `(u, 0)` of the
Floer operator of the family of perturbations `K_s + ∑ bᵢ δKᵢ`. If `O` lies in the region where the
perturbation is free and `W` lies over `O`, the variations leave the data on the ends unchanged. For
a symplectic vector space in place of `M` the statement on `W^{1,2}` is
`TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_of_movingEnds`, and
for pairs of pants in a closed manifold it is
`TauCeti.Floer.IsPairOfPantsFrame.exists_surjective_coprod_frameHamiltonianVariationsOn`.

The proofs apply the detection of the cokernel by Hamiltonian variations
(`exists_surjective_coprod_frameHamiltonianVariationsOn` and
`exists_hamiltonianVariations_forall_exists_continuousValue_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) to the plane minus the centers, which is connected.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1, Section 3.4 and Section 8.1.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of the pair-of-pants product and
  the associativity of the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open scoped Topology Manifold ENNReal Real

namespace TauCeti.Floer

open SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {G : Option ι → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Jₑ : Option ι → ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {u : ℝ × ℝ → M}
  {x : Option ι → ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
  {Θ : Option ι → ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : Option ι → ℝ → F →L[ℝ] E}
  (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hσ : σ.IsNondegenerate)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
  (hGs : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry (G e)))
  (hKG : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v, perturbationPullback (movingEndChart c a e)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) v ζ = fun y ↦ v.2 * G e ζ.2 y)
  (hJe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ y, J (movingEndChart c a e ζ) y = Jₑ e ζ.2 y)
  (hJₑ : ∀ e, ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (Jₑ e q.1 q.2).toLinearMap.toContinuousLinearMap))
  (hJ : ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
    (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
  (hK : ∀ v : ℂ, ∀ z ∈ movingEndsDomain c, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
  (hfl : ∀ z ∈ movingEndsDomain c,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
  (hx : ∀ e, x e ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (G e t)) 1)
  (hus : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u (movingEndChart c a e z), curveVelocity I
        (fun s ↦ u (movingEndChart c a e (s, z.2))) z.1⟩ : TangentBundle I M))
    (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x e t, 0⟩))
  (hχs : ∀ v, ∀ z ∈ movingEndsDomain c,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) z)
  (hχJ : ∀ z ∈ movingEndsDomain c, ∀ v, J z (u z) (χ z v) = χ z (Complex.I • v))
  (hΘ : ∀ e, σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ e t y).toLinearMap.toContinuousLinearMap) (G e)
    (x e 0) (Θ e) (Ψ e))
  (hχe : ∀ e, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
    χ (movingEndChart c a e ζ) v = Θ e ζ.2 (u (movingEndChart c a e ζ)) v)
  (hG : ∀ e, Periodic (G e) 1) (hnd : ∀ e, ¬ Module.End.HasEigenvalue
    ((dysonSeriesLeft (trivializedCoeff (Ψ e) fun _ ↦ 0) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ movingEndsDomain c)
  {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

include ha hsep hout hσ htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd hO hOne hOU hW

/-- **Finitely many Hamiltonian variations make the linearized operator of a sphere with moving
input ends in a manifold onto.** Let `M` be a manifold with a nondegenerate two-form `σ`, and let
the input ends of the sphere `U = ℂ ∖ {c i}`, `i ∈ ι`, have nonzero scales `a i`, with pairwise
disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc `‖w‖ ≤ 2 exp (2π)`. For every end `e`, an
input end or the output end, let `x_e` be a one-periodic orbit of a `C³` one-periodic Hamiltonian
`G_e`.

Let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on `U`, where beyond the height `T₀` in the
positive end chart `φ_e` of every end the perturbation `K` is `G_e(t) dt` and the almost complex
structure is `J_e(t)`, and suppose that near the graph of `u` the `J` are `C¹` and `K` is `C²`.
Suppose that `∂_s (u ∘ φ_e)` tends to `0` over `x_e(t)` as `s → ∞`, in the tangent bundle and
locally uniformly in `t`. Let `χ` be a `C¹` complex frame along `u` over `U` which beyond `T₀` on
the end `e` is `Θ_e(t)(u)`, for a unitary frame `Θ_e` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`), and suppose that the return map of the coefficient of
`x_e` in this frame has no eigenvalue `1`, which holds when `x_e` is nondegenerate
(`IsUnitaryOrbitFrame.not_hasEigenvalue_dysonSeriesLeft_trivializedCoeff`, in the namespace
`TauCeti.SmoothTwoForm`).

Let `D_u : W^{1,2}_0(U, F) → L²(U, F)` be the linearized Floer operator along `u` for a torsion-free
connection, read in the frame `χ` on conformal jets for the cylindrical weight of the sphere. Then
for every nonempty open set `O ⊆ U` and every neighbourhood `W` of the graph of `u` over `O` there
are finitely many Hamiltonian variations `y₁, …, y_N` supported in `W`, the classes of the fields
`-X_{δKᵢ}(u)` read in the frame for smooth `δKᵢ` with compact support in `W`, such that
`(ξ, b) ↦ D_u ξ + ∑ bᵢ yᵢ` maps `W^{1,2}_0(U, F) × ℝᴺ` onto `L²(U, F)`. -/
theorem exists_surjective_coprod_frameHamiltonianVariationsOn_of_movingEnds :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict (movingEndsDomain c))),
      (∀ i, y i ∈ σ.frameHamiltonianVariationsOn (movingEndsDomain c) 2
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      Surjective (((jetOperator 2 (volume.restrict (movingEndsDomain c))
        (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
            (H1 F (movingEndsDomain c) (movingEndsWeight c)).subtypeL).coprod
              (Fintype.linearCombination ℝ y).toContinuousLinearMap) :=
  hσ.exists_surjective_coprod_frameHamiltonianVariationsOn (isWeight_movingEndsWeight c)
    (isConnected_setOf_forall_equivRealProdCLM_symm_ne c).isPreconnected
    (memLp_top_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs hKG hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe)
    hO hOne hOU (fun v z hz ↦ (hχs v z (hOU hz)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv) hW
    (isFredholm_jetOperator_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs
      hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd)

/-- **The linearized equation on a sphere with moving input ends in a manifold and the values at
marked points can be prescribed together, after finitely many Hamiltonian variations.** Let the
ends, the data, the solution `u` of the Floer equation, its asymptotic orbits, the frame `χ`, the
set `O` and the neighbourhood `W` of the graph of `u` over `O` be as in
`exists_surjective_coprod_frameHamiltonianVariationsOn_of_movingEnds`. Let `2 < p < ∞`, let
`D_u : W^{1,p}_0(U, F) → Lᵖ(U, F)` be the linearized Floer operator along `u` read in the frame, for
the norms of the cylindrical metric of the sphere, and let `z j` be finitely many points of `U`,
possibly with repetitions.

Then there are finitely many Hamiltonian variations `d₁, …, d_N` supported in `W` such that for
every `g ∈ Lᵖ(U, F)` and every vector field `v` along `u` there are `ξ ∈ W^{1,p}_0(U, F)` and
weights `b` with `D_u ξ + ∑ bᵢ dᵢ = g` and `χ (z j) (ξ (z j)) = v (z j)` in `T_{u (z j)} M` for all
`j`. Without marked points this says that `(ξ, b) ↦ D_u ξ + ∑ bᵢ dᵢ` maps `W^{1,p}_0(U, F) × ℝᴺ`
onto `Lᵖ(U, F)`. -/
theorem exists_hamiltonianVariations_forall_exists_continuousValue_eq_of_movingEnds
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {κ : Type*} [Finite κ] {z : κ → ℝ × ℝ}
    (hz : ∀ j, z j ∈ movingEndsDomain c) :
    ∃ (N : ℕ) (d : Fin N → Lp F p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))),
      (∀ i, d i ∈ σ.conformalFrameHamiltonianVariationsOn (movingEndsDomain c) (movingEndsWeight c)
        p (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      ∀ (g : Lp F p (areaMeasure (movingEndsDomain c) (movingEndsWeight c)))
        (v : ∀ w, TangentSpace I (u w)),
        ∃ (ξ : W1p F (movingEndsDomain c) (movingEndsWeight c) p) (b : Fin N → ℝ),
          jetOperator p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))
            (σ.floerFrameConformalJetCoeff cov (movingEndsWeight c)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
              fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) ξ + ∑ i, b i • d i = g ∧
          ∀ j, χ (z j) (continuousValue p (hasBoundedGeometry_movingEndsWeight c) ξ (z j)) =
            v (z j) := by
  have hM := MeasureTheory.MemLp.mono_ac_top (E := F × F × F →L[ℝ] F)
    (memLp_top_floerFrameConformalJetCoeff_of_movingEnds ha hsep hout hσ cov htor hGs hKG hJe hJₑ
      hJ hK hfl hx hus hχs hχJ hΘ hχe)
    (areaMeasure_absolutelyContinuous (ρ := movingEndsWeight c))
  have hD := (isFredholm_jetOperator_W1p_floerFrameConformalJetCoeff_and_index_eq_H1_of_movingEnds
    ha hsep hout hσ cov htor hGs hKG hJe hJₑ hJ hK hfl hx hus hχs hχJ hΘ hχe hG hnd hp.le
    hpt).1.finite_coker
  have hc : ∀ v, ContinuousOn (fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M)) O :=
    fun v z hz ↦ (hχs v z (hOU hz)).continuousAt.continuousWithinAt
  have hU := (isConnected_setOf_forall_equivRealProdCLM_symm_ne c).isPreconnected
  exact hσ.exists_hamiltonianVariations_forall_exists_continuousValue_eq hM hO hOne hOU hc
    (fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv) hW (hasBoundedGeometry_movingEndsWeight c)
    hp hpt hU hz hD fun _ ↦ ContinuousLinearMap.isInvertible_equiv

end TauCeti.Floer
