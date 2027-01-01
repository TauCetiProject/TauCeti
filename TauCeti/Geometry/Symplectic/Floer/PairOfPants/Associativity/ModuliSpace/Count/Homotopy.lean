/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace.Count.Operator
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Count.Differential
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.Data.Finite.Sigma
import TauCeti.RingTheory.NovikovModule.Tensor.Homotopy
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The homotopy of the associativity family and its boundary points

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`. Fix a neck length `L > 4`,
and let `K_τ`, `J_τ` be Floer data on the spheres `S_τ` with three moving input ends of the members
`(L, τ)` of the associativity family, smooth jointly in `τ`, with fixed nondegenerate Hamiltonians
and fixed almost complex structures on the ends. For a single parameter `τ` the solutions of index
`0` on `S_τ` give an operation `T_τ` with three inputs on completed Floer chains modulo two, and for
`τ₀ ≤ τ₁` the pairs `(τ, u)` of a parameter `τ ∈ [τ₀, τ₁]` and a solution `u` of index `-1` on `S_τ`
give an operation `h`. Both are `TauCeti.SmoothTwoForm.associativityOperator`, for the sets of
parameters `{τ}`, with the dimension label `0`, and `[τ₀, τ₁]`, with the dimension label `1`. The
label fixes the index of the solutions counted. It is the dimension of the interval if `τ₀ < τ₁`.
The statements also hold for `τ₀ = τ₁`, where the label `1` is only formal. This file relates the
homotopy equation

`T_{τ₀} (a ⊗ b ⊗ c) - T_{τ₁} (a ⊗ b ⊗ c)
  = d h (a ⊗ b ⊗ c) + h (d a ⊗ b ⊗ c) + h (a ⊗ d b ⊗ c) + h (a ⊗ b ⊗ d c)`

for the Floer differentials `TauCeti.SmoothTwoForm.floerDifferential` of the four ends to a count.

The **boundary points** (`TauCeti.SmoothTwoForm.AssociativityHomotopyBoundary`) are the solutions of
index `0` on `S_{τ₀}` and on `S_{τ₁}`, and the once-broken pairs over `[τ₀, τ₁]`
(`TauCeti.SmoothTwoForm.OnceBrokenAssociativityPair`): a pair `(τ, u)` in which `u` has index `-1`,
and a Floer trajectory of index one, up to translation, at one of the four ends, with a common
capped orbit. If `τ₀ < τ₁` and the data are regular, they are the expected boundary points of the
one-dimensional space of pairs `(τ, u)` in which `u` has index `0`. If `τ₀ = τ₁` they have no such
interpretation: the solutions on `S_{τ₀} = S_{τ₁}` are then counted twice, as two labelled copies of
the same space. For capped orbits `p i` at the inputs and `p'` at the output:

* There are none unless `μ(p') = ∑ i, μ(p i) - 2n`.
* There are finitely many if the rigid spaces are finite, although the breaking orbit runs over
  infinitely many capped orbits. The action bounds its action from below, and only finitely many
  capped orbits of action at least a given level occur. This holds also if the periods of the action
  are dense in `ℝ`.
* If the rigid spaces are finite, the homotopy equation holds for all completed chains if and only
  if the number of boundary points is even for all capped orbits
  (`TauCeti.SmoothTwoForm.forall_associativityOperator_sub_associativityOperator_eq_add_iff`).

Here and below the rigid spaces are those of the solutions and pairs counted by the operators, and
those of the Floer trajectories of index one, up to translation, at the four ends, for all capped
orbits. In the same way, if the rigid spaces are finite, `T_τ` commutes with the differentials if
and only if the numbers of once-broken solutions on `S_τ` are even
(`TauCeti.SmoothTwoForm.forall_floerDifferential_associativityOperator_eq_add_iff`).

For `[τ₀, τ₁] = [-1, 2]` and data which for `τ ≤ -1` and `τ ≥ 2` are the plumbed data of
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)`, as `TauCeti.Floer.associativityPerturbation` is, `T_{-1}` and `T_2`
are the operations counted on the plumbed spheres of neck length `L`, and the equation compares the
two bracketings. Two things are not proved here. That the numbers are even is expected for regular
data from the compactification of the one-dimensional spaces of pairs to compact one-manifolds. That
`T_{-1}` and `T_2` are the composed products `(a ⋆ b) ⋆ c` and `a ⋆ (b ⋆ c)` needs the limit of long
necks `L → ∞`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `OnceBrokenAssociativityPair`: the once-broken pairs with given capped orbits.
* `AssociativityHomotopyBoundary`: the boundary points with given capped orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_onceBrokenAssociativityPair`,
  `hamiltonianGrading_eq_of_nonempty_associativityHomotopyBoundary`: the degree of a once-broken
  pair and of a boundary point.
* `finite_onceBrokenAssociativityPair`: there are finitely many once-broken pairs if the rigid
  spaces are finite.
* `natCast_card_onceBrokenAssociativityPair`: their number modulo two in terms of the coefficients
  of the operators and the differentials.
* `finite_associativityHomotopyBoundary`: there are finitely many boundary points if the rigid
  spaces are finite.
* `forall_floerDifferential_associativityOperator_eq_add_iff`: if the rigid spaces are finite, an
  operator of the family commutes with the differentials if and only if the numbers of once-broken
  pairs are even.
* `forall_associativityOperator_sub_associativityOperator_eq_add_iff`: if the rigid spaces are
  finite, the homotopy equation holds if and only if the numbers of boundary points are even.
* `associativityOperator_sub_associativityOperator_eq_floerDifferential_of_even`: if the rigid
  spaces are finite and these numbers are even, the two operations on three cycles differ by a
  boundary.

## Implementation notes

The definitions and proofs are adapted from those for the Leibniz rule of the pair-of-pants product
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Leibniz`:
`OnceBrokenAssociativityPair` from `TauCeti.SmoothTwoForm.OnceBrokenPairOfPants`, its finiteness
from `TauCeti.SmoothTwoForm.finite_onceBrokenPairOfPants`, and the two parity equivalences from
`TauCeti.SmoothTwoForm.forall_floerDifferential_pairOfPantsProduct_eq_add_iff`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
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
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ℝ} {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
  (hL : 4 < L) (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (d : ℕ) (Q : Set ℝ) (K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
  (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t))

/-- The **once-broken pairs of the associativity family** over a set `Q` of parameters of dimension
`d`, with the capped orbits `p i` at the inputs and `p'` at the output, for Floer data `K_τ`, `J_τ`
on the spheres `S_τ`, `(H i, Jin i)` on the cylinders at the inputs and `(Hout, Jout)` on the
cylinder at the output. An element is of one of two kinds, with all caps glued along the pieces:

* a capped orbit `r` of `Hout`, a rigid pair `(τ, u)` over `Q` with inputs `p i` and output `r`, and
  a Floer trajectory of `(Hout, Jout)` of index one, up to translation, from `p'` to `r`;
* an input `i`, a capped orbit `r` of `H i`, a Floer trajectory of `(H i, Jin i)` of index one, up
  to translation, from `r` to `p i`, and a rigid pair `(τ, u)` over `Q` with output `p'` whose
  inputs are `r` at `i` and `p j` at the other inputs `j`. -/
abbrev OnceBrokenAssociativityPair : Type _ :=
  (Σ r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t),
      rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p r ×
        rigidFloerTrajectorySpace hσ hc hHouts Jout p'.2 r.2 0) ⊕
    Σ i, Σ r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t),
      rigidFloerTrajectorySpace hσ hc (hHs i) (Jin i) r.2 (p i).2 0 ×
        rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (update p i r) p'

/-- The **boundary points of the associativity family** over the interval `[τ₀, τ₁]`, with the
capped orbits `p i` at the inputs and `p'` at the output: the Floer solutions of index `0` on the
spheres `S_{τ₀}` and `S_{τ₁}`, and the once-broken pairs over `[τ₀, τ₁]`. For `τ₀ < τ₁` and regular
data they are the expected boundary points of the one-dimensional space of pairs `(τ, u)` in which
`u` has index `0`. For `τ₀ = τ₁` the two spaces of solutions are two labelled copies of the same
space, and the dimension `1` in the once-broken pairs is a formal label. -/
abbrev AssociativityHomotopyBoundary (τ₀ τ₁ : ℝ) : Type _ :=
  (rigidCappedAssociativitySpace hL hσ hc hHs hHouts 0 {τ₀} K J p p' ⊕
    rigidCappedAssociativitySpace hL hσ hc hHs hHouts 0 {τ₁} K J p p') ⊕
      OnceBrokenAssociativityPair hL hσ hc hHs hHouts 1 (Icc τ₀ τ₁) K J Jin Jout p p'

variable {hL hσ hc hHs hHouts d Q K J Jin Jout p p'}

/-- **The degree of a once-broken pair.** If there is a once-broken pair over a set of parameters of
dimension `d` with the capped orbits `p i` and `p'`, then `μ(p') = ∑ i, μ(p i) - 2n + d - 1`, where
`2n` is the dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenAssociativityPair
    (h : Nonempty (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout p p')) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
      ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E + d - 1 := by
  obtain ⟨⟨r, u, v⟩ | ⟨i, r, v, u⟩⟩ := h
  · have hu := hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace ⟨_, u.property⟩
    have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
    rw [map_zero, mul_zero, zero_add] at hv
    linarith
  · have hu := hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace ⟨_, u.property⟩
    have hv := hamiltonianGrading_eq_of_nonempty_rigidFloerTrajectorySpace ⟨_, v.property⟩
    rw [map_zero, mul_zero, zero_add] at hv
    simp only [apply_update (fun j ↦ CappedOrbit.hamiltonianGrading hσ hc (hHs j)),
      Finset.sum_update_of_mem (Finset.mem_univ i)] at hu
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)]
    linarith

/-- **The degree of a boundary point.** If the associativity family over `[τ₀, τ₁]` has a boundary
point with the capped orbits `p i` and `p'`, then `μ(p') = ∑ i, μ(p i) - 2n`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_associativityHomotopyBoundary {τ₀ τ₁ : ℝ}
    (h : Nonempty (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁)) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
      ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E := by
  obtain ⟨(u | u) | b⟩ := h
  · simpa using hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace ⟨_, u.property⟩
  · simpa using hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace ⟨_, u.property⟩
  · simpa using hamiltonianGrading_eq_of_nonempty_onceBrokenAssociativityPair ⟨b⟩

variable {q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
  CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
  CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))}

/-- **The number of once-broken pairs modulo two**, if it is finite, is the sum of the coefficients
at `p'` of `d_out (h (p₀ ⊗ p₁ ⊗ p₂))`, `h (d₀ p₀ ⊗ p₁ ⊗ p₂)`, `h (p₀ ⊗ d₁ p₁ ⊗ p₂)` and
`h (p₀ ⊗ p₁ ⊗ d₂ p₂)`, where `h` is the operator
`TauCeti.SmoothTwoForm.associativityOperator` over `Q`. By
`TauCeti.SmoothTwoForm.finite_onceBrokenAssociativityPair` the number is finite if the rigid spaces
are. -/
theorem natCast_card_onceBrokenAssociativityPair
    [Finite (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout
      (associativityInputs q) p')] :
    (Nat.card (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout
      (associativityInputs q) p') : ZMod 2) =
      kernelComp (associativityKernel hL hσ hc hHs hHouts d Q K J)
          (floerDifferentialKernel hσ hc hHouts Jout) q p' +
        (kernelComp (floerDifferentialKernel hσ hc (hHs 0) (Jin 0))
            (fun r ↦ associativityKernel hL hσ hc hHs hHouts d Q K J ((r, q.1.2), q.2)) q.1.1 p' +
          kernelComp (floerDifferentialKernel hσ hc (hHs 1) (Jin 1))
            (fun r ↦ associativityKernel hL hσ hc hHs hHouts d Q K J ((q.1.1, r), q.2)) q.1.2 p' +
          kernelComp (floerDifferentialKernel hσ hc (hHs 2) (Jin 2))
            (fun r ↦ associativityKernel hL hσ hc hHs hHouts d Q K J (q.1, r)) q.2 p') := by
  have h : Finite (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout
    (associativityInputs q) p') := inferInstance
  have := @Finite.sum_left _ _ h
  have h' := @Finite.sum_right _ _ h
  have (i : Fin 3) := Finite.of_injective _ (sigma_mk_injective (i := i) (β := fun i ↦
    Σ r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t),
      rigidFloerTrajectorySpace hσ hc (hHs i) (Jin i) r.2 (associativityInputs q i).2 0 ×
        rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J
          (update (associativityInputs q) i r) p'))
  -- The numbers of trajectories are written as coefficients of the differentials before the members
  -- of the family `associativityInputs q` are replaced by the components of `q`.
  simp only [Nat.card_sum, Nat.card_sigma (α := Fin 3), Nat.cast_add, Nat.cast_sum,
    Nat.cast_card_sigma_eq_finsum, Nat.card_prod, Nat.cast_mul, Nat.card_coe_set_eq,
    ← floerTrajectoryCount_def, ← floerDifferentialKernel_def]
  simp only [Fin.sum_univ_three, update_associativityInputs_zero, update_associativityInputs_one,
    update_associativityInputs_two, associativityInputs_zero, associativityInputs_one,
    associativityInputs_two, kernelComp_apply, associativityKernel_eq_ncard]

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
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L T₀ : ℝ} {d : ℕ} {P Q : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ} {H : Fin 3 → ℝ → M → ℝ}
  {Hout : ℝ → M → ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hL : 4 < L) (hσ : σ.IsSymplectic)
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (hP : IsCompact P)
  (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
    ∀ (x : M) (v : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
  (hKin : ∀ τ ∈ P, ∀ i z x v, T₀ ≤ z.re →
    K τ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
  (hKout : ∀ τ ∈ P, ∀ z x v, z.re ≤ -T₀ →
    K τ (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
  (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ({q : ℝ × (ℝ × ℝ) | q.2 ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) q.1)} ×ˢ (extChartAt I α).target))
  (hJt : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
    (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J τ z x))
  (hJin : ∀ τ ∈ P, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
        (s, t)) x = Jin i t x)
  (hJout : ∀ τ ∈ P, ∀ s t x, T₀ ≤ s → J τ (endChart inf (-s, t)) x = Jout t x)
  (hJins : ∀ i α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jin i))
    (univ ×ˢ (extChartAt I α).target))
  (hJinper : ∀ i, Periodic (Jin i) 1)
  (hJint : ∀ i t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jin i t x))
  (hJouts : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α Jout)
    (univ ×ˢ (extChartAt I α).target))
  (hJoutper : Periodic Jout 1)
  (hJoutt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jout t x))
  (hnd : ∀ i, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) (p 0))
  (hndout : ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (p 0))
  (htraj : ∀ i (r r' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)),
    (rigidFloerTrajectorySpace hσ hc (hHs i) (Jin i) r.2 r'.2 0).Finite)
  (htrajout : ∀ r r' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t),
    (rigidFloerTrajectorySpace hσ hc hHouts Jout r.2 r'.2 0).Finite)

include ha hP hK hKin hKout hH hHout hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper hJoutt
  hnd hndout htraj htrajout

/-- **Finitely many once-broken pairs.** Suppose that there are finitely many rigid pairs of the
associativity family over `Q` for any four capped orbits, and finitely many Floer trajectories of
index one, up to translation, for any two. Then there are finitely many once-broken pairs over `Q`
with the capped orbits `p i` and `p'`: only finitely many capped orbits occur at the breaking. -/
theorem finite_onceBrokenAssociativityPair (hQ : Q ⊆ P)
    (hrig : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts d Q K J p p').Finite)
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    Finite (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout p p') := by
  have hrig' (p p') := (hrig p p').to_subtype
  have htraj' (i r r') := (htraj i r r').to_subtype
  have htrajout' (r r') := (htrajout r r').to_subtype
  have hout : Finite (Σ r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t),
      rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p r ×
        rigidFloerTrajectorySpace hσ hc hHouts Jout p'.2 r.2 0) := by
    refine (finite_setOf_nonempty_rigidCappedAssociativitySpace_and_le_hamiltonianAction hL hσ
      ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout hnd hndout p
      (CappedOrbit.hamiltonianAction hσ ha hHouts p')).finite_sigma (fun _ _ ↦ inferInstance)
      fun r ⟨u, v⟩ ↦ ⟨⟨_, u.property⟩, ?_⟩
    simpa using (hamiltonianAction_lt_add_area_of_nonempty_rigidFloerTrajectorySpace ha hHout hJouts
      hJoutper hJoutt ⟨_, v.property⟩).le
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace (d := d)
    hL hσ hc hHs hHouts hQ ha hKin hKout hH hHout hJt hJin hJout hP hK fun _ _ α ↦
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩
  have hin (i : Fin 3) : Finite (Σ r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t),
      rigidFloerTrajectorySpace hσ hc (hHs i) (Jin i) r.2 (p i).2 0 ×
        rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (update p i r) p') := by
    refine (finite_setOf_nonempty_rigidFloerTrajectorySpace_and_le_hamiltonianAction hσ ha hc
      (hHs i) (hH i) (hJins i) (hJinper i) (hJint i) (hnd i) (p i)
      (CappedOrbit.hamiltonianAction hσ ha hHouts p' -
        ∑ j ∈ Finset.univ \ {i}, CappedOrbit.hamiltonianAction hσ ha (hHs j) (p j) -
        C)).finite_sigma (fun _ _ ↦ inferInstance) fun r ⟨v, u⟩ ↦ ⟨⟨_, v.property⟩, ?_⟩
    have := hC _ _ ⟨_, u.property⟩
    simp only [apply_update (fun j ↦ CappedOrbit.hamiltonianAction hσ ha (hHs j)),
      Finset.sum_update_of_mem (Finset.mem_univ i)] at this
    linarith
  infer_instance

/-- **Finitely many boundary points.** Suppose that the solutions of index `0` on `S_{τ₀}` and
`S_{τ₁}` and the pairs over `[τ₀, τ₁]` of index `-1` are finite in number for any four capped
orbits, and that there are finitely many Floer trajectories of index one, up to translation, for any
two. Then the associativity family over `[τ₀, τ₁]` has finitely many boundary points with the capped
orbits `p i` and `p'`, so that `Nat.card` is their number. -/
theorem finite_associativityHomotopyBoundary {τ₀ τ₁ : ℝ} (hI : Icc τ₀ τ₁ ⊆ P)
    (hrig₀ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₀} K J p p').Finite)
    (hrig₁ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₁} K J p p').Finite)
    (hrig : ∀ p p', (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 1 (Icc τ₀ τ₁) K J
      p p').Finite)
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    Finite (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁) := by
  have := (hrig₀ p p').to_subtype
  have := (hrig₁ p p').to_subtype
  have := finite_onceBrokenAssociativityPair hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ
    hJt hJin hJout hJins hJinper hJint hJouts hJoutper hJoutt hnd hndout htraj htrajout hI hrig p p'
  infer_instance

variable [∀ i, Finite (contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (H i t)) 1)]
  [Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1)]

/-- The homotopy equation for the operators over `Q` and over two other sets `Q₀` and `Q₁` of
parameters, in terms of the coefficients: the number of once-broken pairs over `Q` is the difference
of the coefficients of the other two operators. -/
private theorem forall_associativityOperator_sub_eq_add_iff_natCast_card {d₀ d₁ : ℕ} {Q₀ Q₁ : Set ℝ}
    (hQ₀ : Q₀ ⊆ P) (hQ₁ : Q₁ ⊆ P) (hQ : Q ⊆ P)
    (hrig : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts d Q K J p p').Finite) :
    (∀ (f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0)))
        (f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1)))
        (f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))),
      associativityOperator hL hσ ha hc hHs hHouts d₀ hP hQ₀ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂) -
        associativityOperator hL hσ ha hc hHs hHouts d₁ hP hQ₁ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂) =
      floerDifferential hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout
          (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂)) +
        (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor (floerDifferential hσ ha hc (hHs 0) (hH 0)
            (hJins 0) (hJinper 0) (hJint 0) (hnd 0) f₀) f₁) f₂) +
          associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ (floerDifferential hσ ha hc (hHs 1) (hH 1)
            (hJins 1) (hJinper 1) (hJint 1) (hnd 1) f₁)) f₂) +
          associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) (floerDifferential hσ ha hc (hHs 2) (hH 2)
            (hJins 2) (hJinper 2) (hJint 2) (hnd 2) f₂)))) ↔
      ∀ (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
        (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
        ((rigidCappedAssociativitySpace hL hσ hc hHs hHouts d₀ Q₀ K J p p').ncard : ZMod 2) -
            (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d₁ Q₁ K J p p').ncard =
          Nat.card (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout p p') := by
  have hbound {d : ℕ} {Q : Set ℝ} (hQ : Q ⊆ P) :=
    exists_hamiltonianAction_le_of_associativityKernel_ne_zero (d := d) hL hσ hc hHs hHouts hQ ha
      hKin hKout hH hHout hJt hJin hJout hP hK fun _ _ α ↦
        contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩
  obtain ⟨C₀, hC₀⟩ := hbound (d := d₀) hQ₀
  obtain ⟨C₁, hC₁⟩ := hbound (d := d₁) hQ₁
  obtain ⟨C, hC⟩ := hbound (d := d) hQ
  have hmem {d : ℕ} {Q : Set ℝ} (hQ : Q ⊆ P) := associativityKernel_mem_novikovModule hL hσ ha hc
    hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout hnd hndout
  have hδ (i r r') (h : floerDifferentialKernel hσ hc (hHs i) (Jin i) r r' ≠ 0) :
      CappedOrbit.hamiltonianAction hσ ha (hHs i) r' ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs i) r + 0 :=
    (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha (hH i) (hJins i) (hJinper i)
      (hJint i) h).le.trans_eq (add_zero _).symm
  have hδfin (i) := floerDifferentialKernel_mem_novikovModule hσ ha hc (hHs i) (hH i) (hJins i)
    (hJinper i) (hJint i) (hnd i)
  have hδout (r r') (h : floerDifferentialKernel hσ hc hHouts Jout r r' ≠ 0) :
      CappedOrbit.hamiltonianAction hσ ha hHouts r' ≤
        CappedOrbit.hamiltonianAction hσ ha hHouts r + 0 :=
    (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha hHout hJouts hJoutper hJoutt
      h).le.trans_eq (add_zero _).symm
  have hfin := finite_onceBrokenAssociativityPair hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout
    hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper hJoutt hnd hndout htraj htrajout hQ hrig
  -- All chains have degree `0` for the zero gradings, so there are no signs in the equation.
  have key := forall_kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add_iff
    (d₁ := fun _ ↦ 0) (d₂ := fun _ ↦ 0) hC₀ (hmem hQ₀) hC₁ (hmem hQ₁) hC (hmem hQ)
    (hδ 0) (hδfin 0) (hδ 1) (hδfin 1) (hδ 2) (hδfin 2) hδout
    (floerDifferentialKernel_mem_novikovModule hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout)
  simp only [associativityOperator_eq_kernelMap hL hσ ha hc hHs hHouts d₀ hP hQ₀ hK hKin hKout hH
      hHout hJ hJt hJin hJout hnd hndout hC₀,
    associativityOperator_eq_kernelMap hL hσ ha hc hHs hHouts d₁ hP hQ₁ hK hKin hKout hH hHout hJ
      hJt hJin hJout hnd hndout hC₁,
    associativityOperator_eq_kernelMap hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ
      hJt hJin hJout hnd hndout hC,
    floerDifferential_eq_kernelMap hσ ha hc (hHs _) (hH _) (hJins _) (hJinper _) (hJint _) (hnd _)
      (hδ _),
    floerDifferential_eq_kernelMap hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout hδout]
  simp only [negOnePowCast_smul_eq_self_of_charTwo
    (A := NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)),
    add_zero, negOnePowCast_zero, one_mul] at key
  refine Iff.trans ⟨fun h _ _ f₀ _ f₁ _ f₂ ↦ h f₀ f₁ f₂, fun h f₀ f₁ f₂ ↦
    h 0 0 f₀ (mem_gradeBy_iff.2 fun _ _ ↦ rfl) f₁ (mem_gradeBy_iff.2 fun _ _ ↦ rfl) f₂⟩
    (key.trans ⟨fun h p p' ↦ ?_, fun h p₀ p₁ p₂ p' ↦ ?_⟩)
  · have := h (p 0) (p 1) (p 2) p'
    rwa [← natCast_card_onceBrokenAssociativityPair (q := ((p 0, p 1), p 2)),
      associativityKernel_eq_ncard, associativityKernel_eq_ncard, associativityInputs_eta] at this
  · rw [← natCast_card_onceBrokenAssociativityPair (q := ((p₀, p₁), p₂)),
      associativityKernel_eq_ncard, associativityKernel_eq_ncard]
    exact h _ _

/-- **The operators of the associativity family commute with the differentials up to a parity.**
Suppose that there are finitely many rigid pairs over `Q` for any four capped orbits, and finitely
many Floer trajectories of index one, up to translation, for any two. Then the operator `h` over `Q`
satisfies `d h (a ⊗ b ⊗ c) = h (d a ⊗ b ⊗ c) + h (a ⊗ d b ⊗ c) + h (a ⊗ b ⊗ d c)` for all completed
chains modulo two if and only if the number of once-broken pairs over `Q` is even for any capped
orbits `p i` and `p'` with `μ(p') = ∑ i, μ(p i) - 2n + d - 1`, where `2n` is the dimension of the
manifold.

The case of interest is `d = 0` and `Q = {τ}`, in which `h` is the operation counted on the single
sphere `S_τ`. Over an interval the equation has further terms, from the ends of the interval:
`TauCeti.SmoothTwoForm.forall_associativityOperator_sub_associativityOperator_eq_add_iff`.

The smoothness, periodicity and tameness of the end structures are hypotheses since the
differentials take them as arguments. -/
theorem forall_floerDifferential_associativityOperator_eq_add_iff (hQ : Q ⊆ P)
    (hrig : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts d Q K J p p').Finite) :
    (∀ (f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0)))
        (f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1)))
        (f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))),
      floerDifferential hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout
          (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor f₀ f₁) f₂)) =
        associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor (floerDifferential hσ ha hc (hHs 0) (hH 0) (hJins 0)
              (hJinper 0) (hJint 0) (hnd 0) f₀) f₁) f₂) +
          associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor f₀ (floerDifferential hσ ha hc (hHs 1) (hH 1) (hJins 1)
              (hJinper 1) (hJint 1) (hnd 1) f₁)) f₂) +
          associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor f₀ f₁) (floerDifferential hσ ha hc (hHs 2) (hH 2)
              (hJins 2) (hJinper 2) (hJint 2) (hnd 2) f₂))) ↔
      ∀ (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
        (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
        CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
          ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E + d - 1 →
        Even (Nat.card
          (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout p p')) := by
  refine Iff.trans (forall₃_congr fun f₀ f₁ f₂ ↦ ?_)
    ((forall_associativityOperator_sub_eq_add_iff_natCast_card (d₀ := d) (d₁ := d) hL hσ ha
    hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper
    hJoutt hnd hndout htraj htrajout hQ hQ hQ hrig).trans
      (forall₂_congr fun p p' ↦ ?_))
  · rw [sub_self, eq_comm (a := (0 : NovikovModule _ _)), add_eq_zero_iff_eq_neg,
      ZModModule.neg_eq_self (G := NovikovModule (ZMod 2)
        (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts))]
  · rw [sub_self, eq_comm, ZMod.natCast_eq_zero_iff_even]
    refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
    by_cases hne : Nonempty (OnceBrokenAssociativityPair hL hσ hc hHs hHouts d Q K J Jin Jout p p')
    · exact h (hamiltonianGrading_eq_of_nonempty_onceBrokenAssociativityPair hne)
    · have := not_nonempty_iff.1 hne
      simp

/-- **The homotopy equation of the associativity family is a parity statement.** Let `T_{τ₀}` and
`T_{τ₁}` be the operations which count the solutions of index `0` on the spheres `S_{τ₀}` and
`S_{τ₁}`, and let `h` be the operator which counts the pairs `(τ, u)` with `τ ∈ [τ₀, τ₁]` in which
`u` has index `-1`. Suppose that these solutions and pairs are finite in number for any four capped
orbits, and that there are finitely many Floer trajectories of index one, up to translation, for any
two. Then the homotopy equation
`T_{τ₀} (a ⊗ b ⊗ c) - T_{τ₁} (a ⊗ b ⊗ c) =
d h (a ⊗ b ⊗ c) + (h (d a ⊗ b ⊗ c) + h (a ⊗ d b ⊗ c) + h (a ⊗ b ⊗ d c))`
holds for all completed chains modulo two if and only if the number of boundary points
(`TauCeti.SmoothTwoForm.AssociativityHomotopyBoundary`) is even for any capped orbits `p i` and `p'`
with `μ(p') = ∑ i, μ(p i) - 2n`, where `2n` is the dimension of the manifold.

The data are given over a compact set `P` of parameters which contains `[τ₀, τ₁]`. -/
theorem forall_associativityOperator_sub_associativityOperator_eq_add_iff {τ₀ τ₁ : ℝ}
    (h : τ₀ ≤ τ₁) (hI : Icc τ₀ τ₁ ⊆ P)
    (hrig₀ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₀} K J p p').Finite)
    (hrig₁ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₁} K J p p').Finite)
    (hrig : ∀ p p', (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 1 (Icc τ₀ τ₁) K J
      p p').Finite) :
    (∀ (f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0)))
        (f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1)))
        (f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))),
      associativityOperator hL hσ ha hc hHs hHouts 0 hP
            (singleton_subset_iff.2 (hI (left_mem_Icc.2 h))) hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor f₀ f₁) f₂) -
          associativityOperator hL hσ ha hc hHs hHouts 0 hP
            (singleton_subset_iff.2 (hI (right_mem_Icc.2 h))) hK hKin hKout hH hHout hJ hJt hJin
            hJout hnd hndout (tensor (tensor f₀ f₁) f₂) =
        floerDifferential hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout
            (associativityOperator hL hσ ha hc hHs hHouts 1 hP hI hK hKin hKout hH hHout hJ hJt hJin
              hJout hnd hndout (tensor (tensor f₀ f₁) f₂)) +
          (associativityOperator hL hσ ha hc hHs hHouts 1 hP hI hK hKin hKout hH hHout hJ hJt hJin
              hJout hnd hndout (tensor (tensor (floerDifferential hσ ha hc (hHs 0) (hH 0) (hJins 0)
                (hJinper 0) (hJint 0) (hnd 0) f₀) f₁) f₂) +
            associativityOperator hL hσ ha hc hHs hHouts 1 hP hI hK hKin hKout hH hHout hJ hJt hJin
              hJout hnd hndout (tensor (tensor f₀ (floerDifferential hσ ha hc (hHs 1) (hH 1)
                (hJins 1) (hJinper 1) (hJint 1) (hnd 1) f₁)) f₂) +
            associativityOperator hL hσ ha hc hHs hHouts 1 hP hI hK hKin hKout hH hHout hJ hJt hJin
              hJout hnd hndout (tensor (tensor f₀ f₁) (floerDifferential hσ ha hc (hHs 2) (hH 2)
                (hJins 2) (hJinper 2) (hJint 2) (hnd 2) f₂)))) ↔
      ∀ (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
        (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
        CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
          ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E →
        Even (Nat.card
          (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁)) := by
  have h₀ := singleton_subset_iff.2 (hI (left_mem_Icc.2 h))
  have h₁ := singleton_subset_iff.2 (hI (right_mem_Icc.2 h))
  have hfin := finite_onceBrokenAssociativityPair hL hσ ha
    hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper
    hJoutt hnd hndout htraj htrajout hI hrig
  refine (forall_associativityOperator_sub_eq_add_iff_natCast_card hL hσ ha
    hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper
    hJoutt hnd hndout htraj htrajout h₀ h₁ hI hrig).trans
      (forall₂_congr fun p p' ↦ ?_)
  have := (hrig₀ p p').to_subtype
  have := (hrig₁ p p').to_subtype
  have hparity :
      ((rigidCappedAssociativitySpace hL hσ hc hHs hHouts 0 {τ₀} K J p p').ncard : ZMod 2) -
          (rigidCappedAssociativitySpace hL hσ hc hHs hHouts 0 {τ₁} K J p p').ncard =
        Nat.card (OnceBrokenAssociativityPair hL hσ hc hHs hHouts 1 (Icc τ₀ τ₁) K J Jin Jout p p') ↔
      Even (Nat.card
        (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, CharTwo.sub_eq_add, ← CharTwo.add_eq_zero]
    simp only [AssociativityHomotopyBoundary, Nat.card_sum, Nat.cast_add, Nat.card_coe_set_eq]
  rw [hparity]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hne : Nonempty
      (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁)
  · exact h (hamiltonianGrading_eq_of_nonempty_associativityHomotopyBoundary hne)
  · have := not_nonempty_iff.1 hne
    simp

/-- **The operations of two members of the associativity family agree on cycles up to a boundary.**
Suppose that the solutions of index `0` on `S_{τ₀}` and `S_{τ₁}` and the pairs over `[τ₀, τ₁]` of
index `-1` are finite in number for any four capped orbits, and that there are finitely many Floer
trajectories of index one, up to translation, for any two. If the numbers of boundary points over
`[τ₀, τ₁]` are even, then for cycles `a`, `b` and `c` the chains `T_{τ₀} (a ⊗ b ⊗ c)` and
`T_{τ₁} (a ⊗ b ⊗ c)` differ by the boundary of `h (a ⊗ b ⊗ c)`, in the notation of
`TauCeti.SmoothTwoForm.forall_associativityOperator_sub_associativityOperator_eq_add_iff`. -/
theorem associativityOperator_sub_associativityOperator_eq_floerDifferential_of_even {τ₀ τ₁ : ℝ}
    (h : τ₀ ≤ τ₁) (hI : Icc τ₀ τ₁ ⊆ P)
    (hrig₀ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₀} K J p p').Finite)
    (hrig₁ : ∀ p p',
      (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 0 {τ₁} K J p p').Finite)
    (hrig : ∀ p p', (rigidCappedAssociativitySpace (a := a) hL hσ hc hHs hHouts 1 (Icc τ₀ τ₁) K J
      p p').Finite)
    (heven : ∀ (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
      (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
      CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
        ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E →
      Even (Nat.card
        (AssociativityHomotopyBoundary hL hσ hc hHs hHouts K J Jin Jout p p' τ₀ τ₁)))
    {f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0))}
    {f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1))}
    {f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))}
    (h₀ : floerDifferential hσ ha hc (hHs 0) (hH 0) (hJins 0) (hJinper 0) (hJint 0) (hnd 0) f₀ = 0)
    (h₁ : floerDifferential hσ ha hc (hHs 1) (hH 1) (hJins 1) (hJinper 1) (hJint 1) (hnd 1) f₁ = 0)
    (h₂ : floerDifferential hσ ha hc (hHs 2) (hH 2) (hJins 2) (hJinper 2) (hJint 2) (hnd 2) f₂ =
      0) :
    associativityOperator hL hσ ha hc hHs hHouts 0 hP
          (singleton_subset_iff.2 (hI (left_mem_Icc.2 h))) hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂) -
        associativityOperator hL hσ ha hc hHs hHouts 0 hP
          (singleton_subset_iff.2 (hI (right_mem_Icc.2 h))) hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂) =
      floerDifferential hσ ha hc hHouts hHout hJouts hJoutper hJoutt hndout
        (associativityOperator hL hσ ha hc hHs hHouts 1 hP hI hK hKin hKout hH hHout hJ hJt hJin
          hJout hnd hndout (tensor (tensor f₀ f₁) f₂)) := by
  rw [(forall_associativityOperator_sub_associativityOperator_eq_add_iff hL hσ ha hc hHs hHouts hP
    hK hKin hKout hH hHout hJ hJt hJin hJout hJins hJinper hJint hJouts hJoutper hJoutt hnd hndout
    htraj htrajout h hI hrig₀ hrig₁ hrig).2 heven, h₀, h₁, h₂]
  simp

end Closed

end TauCeti.SmoothTwoForm
