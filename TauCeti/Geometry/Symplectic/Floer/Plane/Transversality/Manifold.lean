/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.Linearization.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold

/-!
# Hamiltonian variations make the operator of a PSS plane in a manifold onto

Let `M` be a manifold with a nondegenerate two-form `σ`, for example a symplectic manifold, and let
`u` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` on a PSS plane which converges along
the end to a nondegenerate one-periodic orbit. The linearized Floer operator along `u`, read in a
complex frame which far out on the end is a unitary frame near the orbit, is a Fredholm operator
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` for the cylindrical metric of the plane
(`TauCeti.Floer.PSSPlane.isFredholm_jetOperator_floerFrameConformalJetCoeff`). It need not be onto.
Only far out on the end is the Hamiltonian perturbation prescribed, and transversality for the
moduli spaces of planes, whose counts define the PSS maps and the unit of the pair-of-pants product,
is achieved by varying it elsewhere.

This file proves that finitely many such variations suffice for a given `u`: for any nonempty open
set `O` of the plane and any neighbourhood `W` of the graph of `u` over `O`, there are Hamiltonian
variations `y₁, …, y_N` supported in `W` (`TauCeti.SmoothTwoForm.frameHamiltonianVariationsOn`) for
which

`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ`

maps `W^{1,2}(ℂ, F) × ℝᴺ` onto `L²(ℂ, F)`
(`TauCeti.Floer.PSSPlane.exists_surjective_coprod_frameHamiltonianVariationsOn`). This is the
linearization at `(u, 0)` of the Floer operator of the family of perturbations `K_s + ∑ cᵢ δKᵢ`.
If `O` lies in the region where the perturbation is free and `W` lies over `O`, the variations leave
the data on the end unchanged. The map `u` may be constant on `O`. For a symplectic vector space in
place of `M` this is
`exists_finset_subset_hamiltonianVariationsOn_range_sup_span_eq_top_of_finite_energy_positive`, in
the namespace `TauCeti.SymplecticForm`, and for pairs of pants in a closed manifold it is
`TauCeti.Floer.IsPairOfPantsFrame.exists_surjective_coprod_frameHamiltonianVariationsOn`.

The proof applies the detection of the cokernel by Hamiltonian variations,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_surjective_coprod_frameHamiltonianVariationsOn`, to
the whole plane.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  transversality of the moduli spaces of perturbed planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory
  TauCeti.ConformalSobolev TauCeti.SymplecticForm TauCeti.Manifold
open TauCeti.Complex (realChart)
open scoped Topology Manifold ENNReal

namespace TauCeti.Floer.PSSPlane

open SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {x : ℝ → M}

/-- **Finitely many Hamiltonian variations make the linearized operator of a PSS plane in a manifold
onto.** Let `M` be a manifold with a nondegenerate two-form `σ`, let `p` be the PSS plane with end
sign `ε = ±1` and end lift `φ`, and let `x` be a one-periodic orbit of a `C³` one-periodic
Hamiltonian `H`, nondegenerate as a fixed point of the time-one map. Let `u : ℂ → M` solve the Floer
equation `(du - X_K)^{0,1} = 0`, where beyond the height `T₀` on the end `K = H(t) dt` and the
almost complex structure is `J = J_e(t)`, and suppose that near the graph of `u` the `J` are `C¹`
and `K` is `C²`. Suppose that `∂_s (u ∘ φ)` at `(ε s, t)` tends to `0` over `x(t)` as `s → ∞`, in
the tangent bundle and locally uniformly in `t`. Let `χ` be a `C¹` complex frame along `u` over the
whole plane which beyond `T₀` is `Θ_t(u)`, for a unitary frame `Θ` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`).

Let `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` be the linearized Floer operator along `u` for a torsion-free
connection, read in the frame `χ` on conformal jets for the cylindrical weight of the plane. Then
for every nonempty open set `O` of the plane and every neighbourhood `W` of the graph of `u` over
`O` there are finitely many Hamiltonian variations `y₁, …, y_N` supported in `W`, the classes of the
fields `-X_{δKᵢ}(u)` read in the frame for smooth `δKᵢ` with compact support in `W`, such that
`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps `W^{1,2}(ℂ, F) × ℝᴺ` onto `L²(ℂ, F)`. -/
theorem exists_surjective_coprod_frameHamiltonianVariationsOn (p : PSSPlane)
    (hσ : σ.IsNondegenerate) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hKH : ∀ w y, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w y = H (p.endCoord w).im y • p.endAngularForm w)
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
    (hJₑ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (Jₑ q.1 q.2).toLinearMap.toContinuousLinearMap))
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun q : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm q.1) q.2 v) (z, u z))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z).toLinearMap)
    (hx : x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hus : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
        (⟨u (realChart p.cylindricalEndLift (p.endSign * z.1, z.2)), curveVelocity I
          (fun s ↦ u (realChart p.cylindricalEndLift (s, z.2))) (p.endSign * z.1)⟩ :
            TangentBundle I M)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, 0⟩))
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχs : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun z ↦ (⟨u z, χ z v⟩ : TangentBundle I M))
    (hχJ : ∀ z v, J z (u z) (χ z v) = χ z (Complex.I • v))
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    (hΘ : σ.IsUnitaryOrbitFrame (fun t y ↦ (Jₑ t y).toLinearMap.toContinuousLinearMap) H (x 0) Θ Ψ)
    (hχe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ v,
      χ (realChart p.cylindricalEndLift ζ) v = Θ ζ.2 (u (realChart p.cylindricalEndLift ζ)) v)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict (univ : Set (ℝ × ℝ)))),
      (∀ i, y i ∈ σ.frameHamiltonianVariationsOn univ 2
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      Surjective (((jetOperator 2 (volume.restrict univ)
        (σ.floerFrameConformalJetCoeff cov cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
          fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
            (H1 F univ cylindricalWeight).subtypeL).coprod
              (Fintype.linearCombination ℝ y).toContinuousLinearMap) :=
  hσ.exists_surjective_coprod_frameHamiltonianVariationsOn isWeight_cylindricalWeight
    isPreconnected_univ
    (p.memLp_top_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl hx hus hχs
      hχJ hΘ hχe)
    hO hOne (subset_univ O) (fun v ↦ (hχs v).continuous.continuousOn)
    (fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv) hW
    (p.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ cov htor hH hHs hKH hJe hJₑ hJ hK hfl
      hx hus hχs hχJ hΘ hχe hnd)

end TauCeti.Floer.PSSPlane
