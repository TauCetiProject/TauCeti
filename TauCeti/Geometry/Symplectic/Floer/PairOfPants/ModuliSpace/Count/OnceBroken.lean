/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.PuncturedNeighborhoods
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.SetTheory.Cardinal.NatCard

/-!
# Once-broken solutions on the pair of pants

Let `(M, σ)` be a closed symplectic manifold and let `H_q`, `J_q` be Floer data on the cylinders at
the three ends `q ∈ {0, 1, ∞}` of the pair of pants. An operation with two inputs and one output is
given by sets `N(p_0, p_1, p_∞)` of solutions for capped one-periodic orbits `p_q` of the `H_q`:
the rigid Floer pairs of pants for the pair-of-pants product, or the rigid solutions of a family of
data for a homotopy. The boundary points of the spaces of solutions of one dimension more contain
the **once-broken solutions** (`TauCeti.SmoothTwoForm.OnceBrokenSolution`): a solution in one of
the sets `N` together with a Floer trajectory of index one, up to translation, at one of the three
ends, with a common capped orbit.

This file treats the sets `N` abstractly, through the relations they impose on the degrees and the
actions of the capped orbits.

* If a solution in `N(p_0, p_1, p_∞)` has `μ(p_∞) = μ(p_0) + μ(p_1) + e`, then a once-broken
  solution has `μ(p_∞) = μ(p_0) + μ(p_1) + e - 1`
  (`TauCeti.SmoothTwoForm.hamiltonianGrading_eq_of_nonempty_onceBrokenSolution`).
* The number of once-broken solutions modulo two is the sum of the three composites of the kernel of
  the operation with the Floer differentials at the ends
  (`TauCeti.SmoothTwoForm.natCast_card_onceBrokenSolution`).
* There are finitely many once-broken solutions if the sets of solutions are finite and satisfy the
  energy bound and the finiteness condition of an operation on completed chains, and the sets of
  Floer trajectories of index one, up to translation, at the ends are finite, although the breaking
  orbit runs over infinitely many capped orbits
  (`TauCeti.SmoothTwoForm.finite_onceBrokenSolution`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the ends of the one-dimensional moduli spaces of an operation.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology
  HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer NovikovModule TauCeti.ThricePuncturedSphere.Puncture

section Defs

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (N : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) →
    CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)) →
      CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .inf t)) → Type*)
  (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
  (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
  (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))

/-- The **once-broken solutions** with the capped orbits `p_0`, `p_1` at the inputs and `p_∞` at the
output, for sets of solutions `N(p_0, p_1, p_∞)` on the pair of pants and Floer data `H_q`, `J_q` on
the cylinders at the three ends. An element is of one of three kinds:

* a capped orbit `p` of `H_∞`, a solution in `N(p_0, p_1, p)` and a Floer trajectory of
  `(H_∞, J_∞)` of index one, up to translation, from `p_∞` to `p`;
* a capped orbit `p` of `H_0`, a Floer trajectory of `(H_0, J_0)` of index one, up to translation,
  from `p` to `p_0`, and a solution in `N(p, p_1, p_∞)`;
* a capped orbit `p` of `H_1`, a Floer trajectory of `(H_1, J_1)` of index one, up to translation,
  from `p` to `p_1`, and a solution in `N(p_0, p, p_∞)`. -/
abbrev OnceBrokenSolution : Type _ :=
  (Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t),
      N p₀ p₁ p × rigidFloerTrajectorySpace hσ hc (hHs .inf) (Jq .inf) p₂.2 p.2 0) ⊕
    (Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t),
      rigidFloerTrajectorySpace hσ hc (hHs .zero) (Jq .zero) p.2 p₀.2 0 × N p p₁ p₂) ⊕
      Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t),
        rigidFloerTrajectorySpace hσ hc (hHs .one) (Jq .one) p.2 p₁.2 0 × N p₀ p p₂

variable {hσ hc hHs Jq N p₀ p₁ p₂}

/-- **The degree of a once-broken solution.** If the solutions in `N(p_0, p_1, p_∞)` have
`μ(p_∞) = μ(p_0) + μ(p_1) + e`, then a once-broken solution with the capped orbits `p_0`, `p_1` and
`p_∞` has `μ(p_∞) = μ(p_0) + μ(p_1) + e - 1`. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenSolution {e : ℤ}
    (hN : ∀ p₀ p₁ p₂, Nonempty (N p₀ p₁ p₂) → CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ + e)
    (h : Nonempty (OnceBrokenSolution hσ hc hHs Jq N p₀ p₁ p₂)) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ + e - 1 := by
  obtain ⟨⟨p, u, v⟩ | ⟨p, v, u⟩ | ⟨p, v, u⟩⟩ := h <;>
  · have hu := hN _ _ _ ⟨u⟩
    have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
    rw [map_zero, mul_zero, zero_add] at hv
    linarith

/-- **The number of once-broken solutions modulo two** is the sum of three composite kernels, if it
is finite. Here `n(p_0, p_1, p_∞)` is the number of elements of `N(p_0, p_1, p_∞)` modulo two, and
it is composed with the kernels of the Floer differentials at the output and at the two inputs. The
number is finite under the hypotheses of `TauCeti.SmoothTwoForm.finite_onceBrokenSolution`. -/
theorem natCast_card_onceBrokenSolution
    {n : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) →
      CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)) →
        CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .inf t)) → ZMod 2}
    (hn : ∀ p₀ p₁ p₂, n p₀ p₁ p₂ = Nat.card (N p₀ p₁ p₂))
    [Finite (OnceBrokenSolution hσ hc hHs Jq N p₀ p₁ p₂)] :
    (Nat.card (OnceBrokenSolution hσ hc hHs Jq N p₀ p₁ p₂) : ZMod 2) =
      kernelComp (n p₀) (floerDifferentialKernel hσ hc (hHs .inf) (Jq .inf)) p₁ p₂ +
        (kernelComp (floerDifferentialKernel hσ hc (hHs .zero) (Jq .zero)) (fun p ↦ n p p₁) p₀ p₂ +
          kernelComp (floerDifferentialKernel hσ hc (hHs .one) (Jq .one)) (n p₀) p₁ p₂) := by
  have h : Finite (OnceBrokenSolution hσ hc hHs Jq N p₀ p₁ p₂) := inferInstance
  obtain ⟨_, _, _⟩ := (finite_sum_iff.1 h).imp_right finite_sum_iff.1
  simp only [Nat.card_sum, Nat.cast_add, Nat.cast_card_sigma_eq_finsum, Nat.card_prod, Nat.cast_mul,
    Nat.card_coe_set_eq, kernelComp_apply, hn, floerDifferentialKernel_def,
    floerTrajectoryCount_def]

end Defs

section Closed

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {N : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) →
    CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)) →
      CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .inf t)) → Type*}

/-- **Finitely many once-broken solutions.** Suppose that the sets of solutions `N(p_0, p_1, p_∞)`
and the sets of Floer trajectories of index one, up to translation, are finite, that
`A(p_∞) ≤ A(p_0) + A(p_1) + D` if `N(p_0, p_1, p_∞)` is nonempty, and that for given `p_0`, `p_1`
only finitely many `p_∞` of action at least a given level have a solution. Then there are finitely
many once-broken solutions with the capped orbits `p_0`, `p_1` and `p_∞`: only finitely many capped
orbits occur at the breaking, also if the periods of the action are dense in `ℝ`. -/
theorem finite_onceBrokenSolution (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqper : ∀ q, Periodic (Jq q) 1)
    (hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    [∀ p₀ p₁ p₂, Finite (N p₀ p₁ p₂)]
    (htraj : ∀ q (p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)),
      (rigidFloerTrajectorySpace hσ hc (hHs q) (Jq q) p.2 p'.2 0).Finite)
    {D : ℝ} (hD : ∀ p₀ p₁ p₂, Nonempty (N p₀ p₁ p₂) →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D)
    (hN : ∀ p₀ p₁ T, {p₂ | Nonempty (N p₀ p₁ p₂) ∧
      T ≤ CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂}.Finite)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Finite (OnceBrokenSolution hσ hc hHs Jq N p₀ p₁ p₂) := by
  -- A sigma type with finite fibres, of which finitely many are nonempty, is finite.
  have key {ι : Type} {β : ι → Type _} [∀ i, Finite (β i)] {s : Set ι} (hs : s.Finite)
      (h : ∀ i, β i → i ∈ s) : Finite (Σ i, β i) :=
    have := hs.to_subtype
    .of_surjective (fun x : Σ i : s, β i ↦ ⟨x.1, x.2⟩) fun x ↦ ⟨⟨⟨x.1, h x.1 x.2⟩, x.2⟩, rfl⟩
  have htraj' (q p p') := (htraj q p p').to_subtype
  have hfin (q) := finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc
    (hHs q) (hH q) (hJq q) (hJqper q) (hJqt q) (hnd q)
  let A₀ := CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀
  let A₁ := CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁
  let A₂ := CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂
  have hinf : Finite (Σ p, N p₀ p₁ p ×
      rigidFloerTrajectorySpace hσ hc (hHs .inf) (Jq .inf) p₂.2 p.2 0) :=
    key (hN p₀ p₁ A₂) fun p ⟨u, v⟩ ↦ ⟨⟨u⟩, by
      simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha
        (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf) ⟨_, v.property⟩).le⟩
  have hzero : Finite (Σ p, rigidFloerTrajectorySpace hσ hc (hHs .zero) (Jq .zero) p.2 p₀.2 0 ×
      N p p₁ p₂) :=
    key (hfin .zero p₀ (A₂ - A₁ - D)) fun p ⟨v, u⟩ ↦
      ⟨⟨_, v.property⟩, by linarith [hD _ _ _ ⟨u⟩]⟩
  have hone : Finite (Σ p, rigidFloerTrajectorySpace hσ hc (hHs .one) (Jq .one) p.2 p₁.2 0 ×
      N p₀ p p₂) :=
    key (hfin .one p₁ (A₂ - A₀ - D)) fun p ⟨v, u⟩ ↦
      ⟨⟨_, v.property⟩, by linarith [hD _ _ _ ⟨u⟩]⟩
  infer_instance

end Closed

end TauCeti.SmoothTwoForm
