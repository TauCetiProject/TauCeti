/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.RingTheory.NovikovModule.Leibniz
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Leibniz rule for the pair-of-pants product and once-broken pairs of pants

Let `(M, σ)` be a closed connected symplectic manifold, let `K` and `J` be smooth Floer data on the
pair of pants `S = ℂ ∖ {0, 1}`, cylindrical on the ends with nondegenerate Hamiltonians `H_q`, and
let `⋆` be the pair-of-pants product `TauCeti.SmoothTwoForm.pairOfPantsProduct` of completed Floer
chains modulo two. This file relates the Leibniz rule

`d_∞ (f ⋆ g) = d_0 f ⋆ g + f ⋆ d_1 g`

for the Floer differentials `TauCeti.SmoothTwoForm.floerDifferential` of the three ends to a count.

A once-broken pair of pants (`TauCeti.SmoothTwoForm.OnceBrokenPairOfPants`) consists of a rigid
Floer pair of pants and a Floer trajectory of index one, up to translation, at one of the three
ends, with a common capped orbit. They are the expected ends of the one-dimensional moduli spaces of
Floer pairs of pants. For capped orbits `p_0`, `p_1`, `p_∞`:

* There are none unless `μ(p_∞) = μ(p_0) + μ(p_1) - n - 1`, where `2n` is the dimension of `M`.
* There are finitely many if the rigid spaces are finite, although the breaking orbit runs over
  infinitely many capped orbits. The action bounds its action from below, and only finitely many
  capped orbits of action at least a given level occur. This holds also if the periods of the action
  are dense in `ℝ`.
* Their number modulo two is the coefficient at `p_∞` of `d_∞ (p_0 ⋆ p_1) + d_0 p_0 ⋆ p_1 +
  p_0 ⋆ d_1 p_1`.

So the Leibniz rule holds for all completed chains if and only if the number of once-broken pairs of
pants is even for all capped orbits
(`TauCeti.SmoothTwoForm.forall_floerDifferential_pairOfPantsProduct_eq_add_iff`). Hence the infinite
sums of the completed complex play no further role in the proof of the Leibniz rule.

That the numbers are even is not proved here. For regular data it is expected from the
compactification of the one-dimensional moduli spaces to compact one-manifolds, whose boundary
points are the once-broken pairs of pants. This uses that the differential at the end `q` is that of
the restriction of `J` to this end. In the positive end chart `(s, t)` the orbits of `H_∞` run
backwards, so if `J` is `J_q(± t)` there, with the minus sign for `q = ∞`, then the differential of
`H_q` is that of the family `J_q(t)`.

## Main definitions

* `TauCeti.SmoothTwoForm.OnceBrokenPairOfPants`: the once-broken pairs of pants with given capped
  orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_onceBrokenPairOfPants`: the degree of a once-broken pair of
  pants.
* `finite_onceBrokenPairOfPants`: there are finitely many if the rigid spaces are finite.
* `natCast_card_onceBrokenPairOfPants`: their number modulo two in terms of the coefficients of the
  product and the differentials.
* `forall_floerDifferential_pairOfPantsProduct_eq_add_iff`: the Leibniz rule holds if and only if
  the numbers of once-broken pairs of pants are even.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product and its chain-map property.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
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
  (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
  (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
  (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))

/-- The **once-broken pairs of pants** with the capped orbits `p_0`, `p_1` at the inputs and `p_∞`
at the output, for Floer data `K`, `J` on the pair of pants and `H_q`, `J_q` on the cylinders at the
three ends. An element is of one of three kinds, with all caps glued along the pieces:

* a capped orbit `p` of `H_∞`, a rigid Floer pair of pants with inputs `p_0`, `p_1` and output `p`,
  and a Floer trajectory of `(H_∞, J_∞)` of index one, up to translation, from `p_∞` to `p`;
* a capped orbit `p` of `H_0`, a Floer trajectory of `(H_0, J_0)` of index one, up to translation,
  from `p` to `p_0`, and a rigid Floer pair of pants with inputs `p`, `p_1` and output `p_∞`;
* a capped orbit `p` of `H_1`, a Floer trajectory of `(H_1, J_1)` of index one, up to translation,
  from `p` to `p_1`, and a rigid Floer pair of pants with inputs `p_0`, `p` and output `p_∞`. -/
abbrev OnceBrokenPairOfPants : Type _ :=
  (Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t),
      rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p ×
        rigidFloerTrajectorySpace hσ hc (hHs .inf) (Jq .inf) p₂.2 p.2 0) ⊕
    (Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t),
      rigidFloerTrajectorySpace hσ hc (hHs .zero) (Jq .zero) p.2 p₀.2 0 ×
        rigidCappedPairOfPantsSpace hσ hc hHs K J p p₁ p₂) ⊕
      Σ p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t),
        rigidFloerTrajectorySpace hσ hc (hHs .one) (Jq .one) p.2 p₁.2 0 ×
          rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p p₂

variable {hσ hc hHs K J Jq p₀ p₁ p₂}

/-- **The degree of a once-broken pair of pants.** If there is a once-broken pair of pants with the
capped orbits `p_0`, `p_1` and `p_∞`, then `μ(p_∞) = μ(p_0) + μ(p_1) - n - 1`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenPairOfPants
    (h : Nonempty (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂)) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) - 1 := by
  obtain ⟨⟨p, u, v⟩ | ⟨p, v, u⟩ | ⟨p, v, u⟩⟩ := h <;>
  · have hu := hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsSpace ⟨_, u.property⟩
    have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
    rw [map_zero, mul_zero, zero_add] at hv
    linarith

/-- **The number of once-broken pairs of pants modulo two** is the sum of the three coefficients at
`p_∞` of `d_∞ (p_0 ⋆ p_1)`, `d_0 p_0 ⋆ p_1` and `p_0 ⋆ d_1 p_1`, if it is finite. By
`TauCeti.SmoothTwoForm.finite_onceBrokenPairOfPants` it is finite if the rigid spaces are. -/
theorem natCast_card_onceBrokenPairOfPants
    [Finite (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂)] :
    (Nat.card (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂) : ZMod 2) =
      kernelComp (pairOfPantsKernel hσ hc hHs K J p₀)
          (floerDifferentialKernel hσ hc (hHs .inf) (Jq .inf)) p₁ p₂ +
        (kernelComp (floerDifferentialKernel hσ hc (hHs .zero) (Jq .zero))
            (fun p ↦ pairOfPantsKernel hσ hc hHs K J p p₁) p₀ p₂ +
          kernelComp (floerDifferentialKernel hσ hc (hHs .one) (Jq .one))
            (pairOfPantsKernel hσ hc hHs K J p₀) p₁ p₂) := by
  have h : Finite (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂) := inferInstance
  have := @Finite.sum_left _ _ h
  have h' := @Finite.sum_right _ _ h
  have := @Finite.sum_left _ _ h'
  have := @Finite.sum_right _ _ h'
  simp only [Nat.card_sum, Nat.cast_add, Nat.cast_card_sigma_eq_finsum, Nat.card_prod, Nat.cast_mul,
    Nat.card_coe_set_eq, kernelComp_apply, pairOfPantsKernel_eq_ncard, floerDifferentialKernel_def,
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
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x)
  (hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
    (univ ×ˢ (extChartAt I α).target))
  (hJqper : ∀ q, Periodic (Jq q) 1)
  (hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x))
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (hpants : ∀ p₀ p₁ p₂, (rigidCappedPairOfPantsSpace (a := a) hσ hc hHs K J p₀ p₁ p₂).Finite)
  (htraj : ∀ q (p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)),
    (rigidFloerTrajectorySpace hσ hc (hHs q) (Jq q) p.2 p'.2 0).Finite)

include ha hK hKH hH hJ hJt hJe hJq hJqper hJqt hnd hpants htraj

/-- **Finitely many once-broken pairs of pants.** Suppose that there are finitely many rigid Floer
pairs of pants for any three capped orbits, and finitely many Floer trajectories of index one, up to
translation, for any two. Then there are finitely many once-broken pairs of pants with the capped
orbits `p_0`, `p_1` and `p_∞`: only finitely many capped orbits occur at the breaking. -/
theorem finite_onceBrokenPairOfPants
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Finite (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂) := by
  -- A sigma type with finite fibres, of which finitely many are nonempty, is finite.
  have key {ι : Type} {β : ι → Type} [∀ i, Finite (β i)] {s : Set ι} (hs : s.Finite)
      (h : ∀ i, β i → i ∈ s) : Finite (Σ i, β i) :=
    have := hs.to_subtype
    .of_surjective (fun x : Σ i : s, β i ↦ ⟨x.1, x.2⟩) fun x ↦ ⟨⟨⟨x.1, h x.1 x.2⟩, x.2⟩, rfl⟩
  have hpants' (p₀ p₁ p₂) := (hpants p₀ p₁ p₂).to_subtype
  have htraj' (q p p') := (htraj q p p').to_subtype
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsSpace hσ hc hHs ha
    hK hKH hH hJ hJt hJe
  -- Nondegenerate orbits are isolated.
  have hiso (q y) (hy : y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs q).of_le (by simp)) hy (hnd q y hy)
  have hfin (q) := finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc
    (hHs q) (hH q) (hJq q) (hJqper q) (hJqt q) (hnd q)
  let A₀ := CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀
  let A₁ := CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁
  let A₂ := CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂
  have hinf : Finite (Σ p, rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p₁ p ×
      rigidFloerTrajectorySpace hσ hc (hHs .inf) (Jq .inf) p₂.2 p.2 0) :=
    key (finite_setOf_nonempty_rigidCappedPairOfPantsSpace_and_le_hamiltonianAction hσ ha hc hK hKH
      hH hHs hJ hJt hJe hiso p₀ p₁ A₂) fun p ⟨u, v⟩ ↦ ⟨⟨_, u.property⟩, by
        simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha
          (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf) ⟨_, v.property⟩).le⟩
  have hzero : Finite (Σ p, rigidFloerTrajectorySpace hσ hc (hHs .zero) (Jq .zero) p.2 p₀.2 0 ×
      rigidCappedPairOfPantsSpace hσ hc hHs K J p p₁ p₂) :=
    key (hfin .zero p₀ (A₂ - A₁ - C)) fun p ⟨v, u⟩ ↦
      ⟨⟨_, v.property⟩, by linarith [hC _ _ _ ⟨_, u.property⟩]⟩
  have hone : Finite (Σ p, rigidFloerTrajectorySpace hσ hc (hHs .one) (Jq .one) p.2 p₁.2 0 ×
      rigidCappedPairOfPantsSpace hσ hc hHs K J p₀ p p₂) :=
    key (hfin .one p₁ (A₂ - A₀ - C)) fun p ⟨v, u⟩ ↦
      ⟨⟨_, v.property⟩, by linarith [hC _ _ _ ⟨_, u.property⟩]⟩
  infer_instance

variable [∀ q, Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]

/-- **The Leibniz rule for the pair-of-pants product is a parity statement.** Suppose that there are
finitely many rigid Floer pairs of pants for any three capped orbits, and finitely many Floer
trajectories of index one, up to translation, for any two, as in monotone manifolds for regular data
(`TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsSpace`,
`TauCeti.SmoothTwoForm.finite_rigidFloerTrajectorySpace`). Then the Leibniz rule
`d_∞ (f ⋆ g) = d_0 f ⋆ g + f ⋆ d_1 g` holds for all completed chains `f` and `g` modulo two if and
only if the number of once-broken pairs of pants is even for any capped orbits `p_0`, `p_1`, `p_∞`
with `μ(p_∞) = μ(p_0) + μ(p_1) - n - 1`, where `2n` is the dimension of the manifold.

The smoothness, periodicity and tameness of the end structures `J_q` follow from those of `J`:
`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_and_tames_and_periodic_of_positiveEndChart`,
applied to the families `t ↦ J_q(q.endSign * t)`, gives them for these families, and they pass to
`J_q` under the reflection `t ↦ -t` at the end `∞`. They are hypotheses since the differentials take
them as arguments. -/
theorem forall_floerDifferential_pairOfPantsProduct_eq_add_iff :
    -- The product takes the isolation of the orbits, which follows from their nondegeneracy.
    haveI hiso (q y) (hy : y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
      hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        ((hHs q).of_le (by simp)) hy (hnd q y hy)
    (∀ (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
        (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))),
      floerDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
          (hnd .inf) (pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f g) =
        pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso
            (floerDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
              (hJqt .zero) (hnd .zero) f) g +
          pairOfPantsProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso f
            (floerDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
              (hJqt .one) (hnd .one) g)) ↔
      ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
        (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
        (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
          CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
            CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ -
              (Module.finrank ℝ E / 2 : ℕ) - 1 →
        Even (Nat.card (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂)) := by
  have hiso (q y) (hy : y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    hσ.isNondegenerate.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs q).of_le (by simp)) hy (hnd q y hy)
  obtain ⟨C, hn⟩ :=
    exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero hσ hc hHs ha hK hKH hH hJ hJt hJe
  have hδ (q p p') (h : floerDifferentialKernel hσ hc (hHs q) (Jq q) p p' ≠ 0) :
      CappedOrbit.hamiltonianAction hσ ha (hHs q) p' ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs q) p + 0 := by
    rw [add_zero]
    exact (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha (hH q) (hJq q) (hJqper q)
      (hJqt q) h).le
  have hfin := finite_onceBrokenPairOfPants hσ ha hc hK hKH hH hHs hJ hJt hJe hJq hJqper hJqt hnd
    hpants htraj
  -- All chains have degree `0` for the zero grading, so there are no signs in the Leibniz rule.
  have key := forall_kernelMap_kernelProduct_eq_add_iff (d₁ := fun _ ↦ 0) hn
    (pairOfPantsKernel_mem_novikovModule hσ ha hc hK hKH hH hHs hJ hJt hJe hiso)
    (hδ .zero) (floerDifferentialKernel_mem_novikovModule hσ ha hc (hHs .zero) (hH .zero)
      (hJq .zero) (hJqper .zero) (hJqt .zero) (hnd .zero))
    (hδ .one) (floerDifferentialKernel_mem_novikovModule hσ ha hc (hHs .one) (hH .one)
      (hJq .one) (hJqper .one) (hJqt .one) (hnd .one))
    (hδ .inf) (floerDifferentialKernel_mem_novikovModule hσ ha hc (hHs .inf) (hH .inf)
      (hJq .inf) (hJqper .inf) (hJqt .inf) (hnd .inf))
  simp only [pairOfPantsProduct_eq_kernelProduct hσ ha hc hK hKH hH hHs hJ hJt hJe hiso hn,
    floerDifferential_eq_kernelMap hσ ha hc (hHs _) (hH _) (hJq _) (hJqper _) (hJqt _) (hnd _)
      (hδ _)]
  simp only [negOnePowCast_smul_eq_self_of_charTwo
    (A := NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))),
    negOnePowCast_zero, one_mul] at key
  refine Iff.trans ⟨fun h _ f _ g ↦ h f g, fun h f g ↦ h 0 f (mem_gradeBy_iff.2 fun _ _ ↦ rfl) g⟩
    (key.trans (forall₃_congr fun p₀ p₁ p₂ ↦ ?_))
  rw [← CharTwo.add_eq_zero, ← natCast_card_onceBrokenPairOfPants, ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hne : Nonempty (OnceBrokenPairOfPants hσ hc hHs K J Jq p₀ p₁ p₂)
  · exact h (hamiltonianGrading_eq_of_nonempty_onceBrokenPairOfPants hne)
  · have := not_nonempty_iff.1 hne
    simp

end Closed

end TauCeti.SmoothTwoForm
