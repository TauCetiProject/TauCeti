/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.OnceBroken
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.RingTheory.NovikovModule.Homotopy

/-!
# The homotopy between pair-of-pants products and boundary points of a path of data

Let `(M, σ)` be a closed connected symplectic manifold, and let `(K_p, J_p)`, `0 ≤ p ≤ 1`, be a
smooth path of Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, cylindrical on the ends with fixed
nondegenerate Hamiltonians `H_q` and fixed almost complex structures `J_q`. Let `⋆_0` and `⋆_1` be
the products `TauCeti.SmoothTwoForm.pairOfPantsProduct` of completed Floer chains modulo two for the
data at `p = 0` and `p = 1`, and let `h` be the operation
`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct` of the path, which counts the solutions `(p, u)` of
index `-1`. This file relates the homotopy equation

`f ⋆_1 g - f ⋆_0 g = d_∞ h(f, g) + h(d_0 f, g) + h(f, d_1 g)`

for the Floer differentials `TauCeti.SmoothTwoForm.floerDifferential` of the three ends to a count.

The **boundary points** of the path (`TauCeti.SmoothTwoForm.PairOfPantsHomotopyBoundary`) are the
rigid Floer pairs of pants for the data at `p = 0` and at `p = 1`, and the once-broken solutions of
the path (`TauCeti.SmoothTwoForm.OnceBrokenPairOfPantsFamily`): a solution `(p, u)` of index `-1`
and a Floer trajectory of index one, up to translation, at one of the three ends, with a common
capped orbit. They are the expected boundary points of the one-dimensional space of the pairs
`(p, u)` with `u` of index `0`. For capped orbits `p_0`, `p_1`, `p_∞`:

* There are none unless `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the dimension of `M`.
* There are finitely many if the rigid spaces are finite, although the breaking orbit runs over
  infinitely many capped orbits, also if the periods of the action are dense in `ℝ`.
* Their number modulo two is the sum of the coefficients at `p_∞` of the five terms of the homotopy
  equation for `f = p_0` and `g = p_1`.

So the homotopy equation holds for all completed chains if and only if the number of boundary points
is even for all capped orbits
(`TauCeti.SmoothTwoForm.forall_pairOfPantsProduct_sub_pairOfPantsProduct_eq_add_iff`). In this case
the two products of two cycles differ by a boundary, so the two choices of data give the same
product on homology whenever both products satisfy the Leibniz rule.

That the numbers are even is not proved here. For a regular path it is expected from the
compactification of the one-dimensional space of solutions to a compact one-manifold with boundary.
For monotone manifolds the finiteness of the rigid spaces is
`TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsFamilySpace`, under hypotheses on the indices of
the solutions. For chains in a symplectic vector space, without caps, the corresponding statement is
`TauCeti.SymplecticForm.forall_pairOfPantsProduct_add_eq_iff`.

The once-broken solutions are defined and counted for families over any compact set of parameters.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `OnceBrokenPairOfPantsFamily`: the once-broken solutions of a family with given capped orbits.
* `PairOfPantsHomotopyBoundary`: the boundary points of a path of data with given capped orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_onceBrokenPairOfPantsFamily`, `finite_pairOfPantsHomotopyBoundary`: finiteness, if the
  rigid spaces are finite.
* `natCast_card_onceBrokenPairOfPantsFamily`, `natCast_card_pairOfPantsHomotopyBoundary`: the
  numbers modulo two in terms of the coefficients of the operations and the differentials.
* `forall_pairOfPantsProduct_sub_pairOfPantsProduct_eq_add_iff`: the homotopy equation holds if and
  only if the numbers of boundary points are even.
* `pairOfPantsKernel_sub_pairOfPantsKernel_eq_add_iff`: the same for the coefficients at given
  capped orbits.
* `pairOfPantsProduct_sub_pairOfPantsProduct_eq_floerDifferential_of_even`: in this case the two
  products of two cycles differ by a boundary.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the invariance of the operations under homotopies of the data.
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

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)
  (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
  (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
  (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))

/-- The **once-broken solutions of a family of data** `K_p`, `J_p`, `p ∈ C`, on the pair of pants
with the capped orbits `p_0`, `p_1` at the inputs and `p_∞` at the output: the pairs of a rigid
solution `(p, u)` of the family and a Floer trajectory for `H_q`, `J_q` of index one, up to
translation, at one of the three ends `q`, with a common capped orbit, and with all caps glued along
the pieces (`TauCeti.SmoothTwoForm.OnceBrokenSolution`). -/
abbrev OnceBrokenPairOfPantsFamily : Type _ :=
  OnceBrokenSolution hσ hc hHs Jq
    (fun p₀ p₁ p₂ ↦ rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂) p₀ p₁ p₂

variable {hσ hc hHs K J C Jq p₀ p₁ p₂}

/-- **The degree of a once-broken solution of a family.** If there is a once-broken solution with
the capped orbits `p_0`, `p_1` and `p_∞`, then `μ(p_∞) = μ(p_0) + μ(p_1) - n + dim P - 1`, where
`2n` is the dimension of the manifold and `dim P` is `Module.finrank ℝ P`. -/
theorem hamiltonianGrading_eq_of_nonempty_onceBrokenPairOfPantsFamily
    (h : Nonempty (OnceBrokenPairOfPantsFamily hσ hc hHs K J C Jq p₀ p₁ p₂)) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) +
          Module.finrank ℝ P - 1 := by
  have := hamiltonianGrading_eq_of_nonempty_onceBrokenSolution
    (e := Module.finrank ℝ P - (Module.finrank ℝ E / 2 : ℕ)) (fun _ _ _ hN ↦ by
      rw [hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsFamilySpace
        (nonempty_coe_sort.1 hN)]
      ring) h
  linarith

/-- **The number of once-broken solutions of a family modulo two** is the sum of the three
coefficients at `p_∞` of `d_∞ h(p_0, p_1)`, `h(d_0 p_0, p_1)` and `h(p_0, d_1 p_1)`, where `h` is
the operation of the family, if it is finite. By
`TauCeti.SmoothTwoForm.finite_onceBrokenPairOfPantsFamily` it is finite if the rigid spaces are. -/
theorem natCast_card_onceBrokenPairOfPantsFamily
    [Finite (OnceBrokenPairOfPantsFamily hσ hc hHs K J C Jq p₀ p₁ p₂)] :
    (Nat.card (OnceBrokenPairOfPantsFamily hσ hc hHs K J C Jq p₀ p₁ p₂) : ZMod 2) =
      kernelComp (pairOfPantsFamilyKernel hσ hc hHs K J C p₀)
          (floerDifferentialKernel hσ hc (hHs .inf) (Jq .inf)) p₁ p₂ +
        (kernelComp (floerDifferentialKernel hσ hc (hHs .zero) (Jq .zero))
            (fun p ↦ pairOfPantsFamilyKernel hσ hc hHs K J C p p₁) p₀ p₂ +
          kernelComp (floerDifferentialKernel hσ hc (hHs .one) (Jq .one))
            (pairOfPantsFamilyKernel hσ hc hHs K J C p₀) p₁ p₂) :=
  natCast_card_onceBrokenSolution fun _ _ _ ↦ by
    rw [pairOfPantsFamilyKernel_eq_ncard, Nat.card_coe_set_eq]

end Family

section Path

variable (K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
  (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
  (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))

/-- The **boundary points of a path of data** `(K_p, J_p)`, `0 ≤ p ≤ 1`, on the pair of pants with
the capped orbits `p_0`, `p_1` at the inputs and `p_∞` at the output. An element is a rigid Floer
pair of pants with these capped orbits for the data at `p = 0` or for the data at `p = 1`, or a
once-broken solution of the path over `[0, 1]`. -/
abbrev PairOfPantsHomotopyBoundary : Type _ :=
  rigidCappedPairOfPantsSpace hσ hc hHs (K 0) (J 0) p₀ p₁ p₂ ⊕
    rigidCappedPairOfPantsSpace hσ hc hHs (K 1) (J 1) p₀ p₁ p₂ ⊕
      OnceBrokenPairOfPantsFamily hσ hc hHs K J (Icc 0 1) Jq p₀ p₁ p₂

variable {hσ hc hHs K J Jq p₀ p₁ p₂}

/-- **The degree of a boundary point of a path of data.** If there is a boundary point with the
capped orbits `p_0`, `p_1` and `p_∞`, then `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_pairOfPantsHomotopyBoundary
    (h : Nonempty (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) := by
  obtain ⟨u | u | u⟩ := h
  · exact hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsSpace ⟨_, u.property⟩
  · exact hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsSpace ⟨_, u.property⟩
  · simpa using hamiltonianGrading_eq_of_nonempty_onceBrokenPairOfPantsFamily ⟨u⟩

/-- **The number of boundary points of a path of data modulo two** is the sum of the five
coefficients at `p_∞` of `p_0 ⋆_0 p_1`, `p_0 ⋆_1 p_1`, `d_∞ h(p_0, p_1)`, `h(d_0 p_0, p_1)` and
`h(p_0, d_1 p_1)`, where `⋆_0` and `⋆_1` are the products for the data at the two ends of the path
and `h` is the operation of the path, if it is finite. By
`TauCeti.SmoothTwoForm.finite_pairOfPantsHomotopyBoundary` it is finite if the rigid spaces are. -/
theorem natCast_card_pairOfPantsHomotopyBoundary
    [Finite (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)] :
    (Nat.card (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂) : ZMod 2) =
      pairOfPantsKernel hσ hc hHs (K 0) (J 0) p₀ p₁ p₂ +
        (pairOfPantsKernel hσ hc hHs (K 1) (J 1) p₀ p₁ p₂ +
          (kernelComp (pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p₀)
              (floerDifferentialKernel hσ hc (hHs .inf) (Jq .inf)) p₁ p₂ +
            (kernelComp (floerDifferentialKernel hσ hc (hHs .zero) (Jq .zero))
                (fun p ↦ pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p p₁) p₀ p₂ +
              kernelComp (floerDifferentialKernel hσ hc (hHs .one) (Jq .one))
                (pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p₀) p₁ p₂))) := by
  have h : Finite (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂) := inferInstance
  have := @Finite.sum_left _ _ h
  have h' := @Finite.sum_right _ _ h
  have := @Finite.sum_left _ _ h'
  have := @Finite.sum_right _ _ h'
  rw [Nat.card_sum, Nat.card_sum, Nat.cast_add, Nat.cast_add,
    natCast_card_onceBrokenPairOfPantsFamily, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← pairOfPantsKernel_eq_ncard, ← pairOfPantsKernel_eq_ncard]

/-- **The homotopy equation at capped orbits is a parity statement.** The difference of the numbers
of rigid Floer pairs of pants modulo two for the data at `p = 1` and at `p = 0` is the sum of the
coefficients at `p_∞` of `d_∞ h(p_0, p_1)`, `h(d_0 p_0, p_1)` and `h(p_0, d_1 p_1)` if and only if
the number of boundary points of the path is even, which only has to be checked if the capped orbits
satisfy `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the dimension of the manifold. -/
theorem pairOfPantsKernel_sub_pairOfPantsKernel_eq_add_iff
    [Finite (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)] :
    pairOfPantsKernel hσ hc hHs (K 1) (J 1) p₀ p₁ p₂ -
        pairOfPantsKernel hσ hc hHs (K 0) (J 0) p₀ p₁ p₂ =
      kernelComp (pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p₀)
          (floerDifferentialKernel hσ hc (hHs .inf) (Jq .inf)) p₁ p₂ +
        (kernelComp (floerDifferentialKernel hσ hc (hHs .zero) (Jq .zero))
            (fun p ↦ pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p p₁) p₀ p₂ +
          kernelComp (floerDifferentialKernel hσ hc (hHs .one) (Jq .one))
            (pairOfPantsFamilyKernel hσ hc hHs K J (Icc 0 1) p₀) p₁ p₂) ↔
      (CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
          CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
            CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) →
        Even (Nat.card (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂))) := by
  rw [← CharTwo.add_eq_zero, CharTwo.sub_eq_add, add_comm (pairOfPantsKernel _ _ _ _ _ _ _ _),
    add_assoc, ← natCast_card_pairOfPantsHomotopyBoundary, ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  by_cases hne : Nonempty (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)
  · exact h (hamiltonianGrading_eq_of_nonempty_pairOfPantsHomotopyBoundary hne)
  · have := not_nonempty_iff.1 hne
    simp

end Path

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
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Finitely many once-broken solutions of a compact family.** Let `K_p`, `J_p` be a smooth family
of Floer data on the pair of pants over a compact set `C` of parameters, with fixed ends `H_q`,
`J_q` and nondegenerate one-periodic orbits of the `H_q`. Suppose that there are finitely many rigid
solutions of the family for any three capped orbits, and finitely many Floer trajectories of index
one, up to translation, for any two. Then there are finitely many once-broken solutions with the
capped orbits `p_0`, `p_1` and `p_∞`: only finitely many capped orbits occur at the breaking. -/
theorem finite_onceBrokenPairOfPantsFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O C : Set P} {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s →
      J p (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x)
    (hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqper : ∀ q, Periodic (Jq q) 1)
    (hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hfam : ∀ p₀ p₁ p₂,
      (rigidCappedPairOfPantsFamilySpace (a := a) hσ hc hHs K J C p₀ p₁ p₂).Finite)
    (htraj : ∀ q (p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)),
      (rigidFloerTrajectorySpace hσ hc (hHs q) (Jq q) p.2 p'.2 0).Finite)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Finite (OnceBrokenPairOfPantsFamily hσ hc hHs K J C Jq p₀ p₁ p₂) := by
  have := fun p₀ p₁ p₂ ↦ (hfam p₀ p₁ p₂).to_subtype
  have hiso (q y hy) := hσ.isNondegenerate
    |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs q).of_le (by simp)) hy (hnd q y hy)
  obtain ⟨D, hD⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace hσ hc
    hHs ha hKH hH (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
      fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩) hJt hJe hO hC hCO hK
  refine finite_onceBrokenSolution hσ ha hc hH hHs hJq hJqper hJqt hnd htraj
    (fun _ _ _ h ↦ hD _ _ _ (nonempty_coe_sort.1 h)) (fun p₀ p₁ T ↦ ?_) p₀ p₁ p₂
  simpa only [nonempty_coe_sort] using
    finite_setOf_nonempty_rigidCappedPairOfPantsFamilySpace_and_le_hamiltonianAction hσ ha hc hO hC
      hCO hK hKH hH hHs hJ hJt hJe hiso p₀ p₁ T

section Path

variable {O : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hO : IsOpen O) (hIO : Icc 0 1 ⊆ O)
  (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
  (hKH : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((Icc 0 1 ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
  (hJt : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
  (hJe : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q s t x, T₀ ≤ s →
    J p (positiveEndChart q (s, t)) x = Jq q (q.endSign * t) x)
  (hJq : ∀ q α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (Jq q))
    (univ ×ˢ (extChartAt I α).target))
  (hJqper : ∀ q, Periodic (Jq q) 1)
  (hJqt : ∀ q t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (Jq q t x))
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (hzero : ∀ p₀ p₁ p₂,
    (rigidCappedPairOfPantsSpace (a := a) hσ hc hHs (K 0) (J 0) p₀ p₁ p₂).Finite)
  (hone : ∀ p₀ p₁ p₂,
    (rigidCappedPairOfPantsSpace (a := a) hσ hc hHs (K 1) (J 1) p₀ p₁ p₂).Finite)
  (hfam : ∀ p₀ p₁ p₂,
    (rigidCappedPairOfPantsFamilySpace (a := a) hσ hc hHs K J (Icc 0 1) p₀ p₁ p₂).Finite)
  (htraj : ∀ q (p p' : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)),
    (rigidFloerTrajectorySpace hσ hc (hHs q) (Jq q) p.2 p'.2 0).Finite)

include ha hO hIO hK hKH hH hJ hJt hJe hJq hJqper hJqt hnd hzero hone hfam htraj

/-- **Finitely many boundary points of a path of data.** Suppose that there are finitely many rigid
Floer pairs of pants for the data at the two ends of the path, and finitely many rigid solutions of
the path, for any three capped orbits, and finitely many Floer trajectories of index one, up to
translation, for any two. Then the path has finitely many boundary points with the capped orbits
`p_0`, `p_1` and `p_∞`. -/
theorem finite_pairOfPantsHomotopyBoundary
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Finite (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂) :=
  have := (hzero p₀ p₁ p₂).to_subtype
  have := (hone p₀ p₁ p₂).to_subtype
  have := finite_onceBrokenPairOfPantsFamily hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt hJe
    hJq hJqper hJqt hnd hfam htraj p₀ p₁ p₂
  inferInstance

variable [∀ q, Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]

/-- **The homotopy equation between two pair-of-pants products is a parity statement.** Let
`(K_p, J_p)`, `0 ≤ p ≤ 1`, be a smooth path of Floer data with fixed ends. Suppose that there are
finitely many rigid Floer pairs of pants for the data at `p = 0` and at `p = 1`, and finitely many
rigid solutions of the path, for any three capped orbits, and finitely many Floer trajectories of
index one, up to translation, for any two, as in monotone manifolds for regular data
(`TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsSpace`,
`TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsFamilySpace`,
`TauCeti.SmoothTwoForm.finite_rigidFloerTrajectorySpace`). Let `⋆_0` and `⋆_1` be the products for
the data at the two ends, and `h` the operation of the path. Then the homotopy equation
`f ⋆_1 g - f ⋆_0 g = d_∞ h(f, g) + h(d_0 f, g) + h(f, d_1 g)` holds for all completed chains `f` and
`g` modulo two if and only if the number of boundary points of the path is even for any capped
orbits `p_0`, `p_1`, `p_∞` with `μ(p_∞) = μ(p_0) + μ(p_1) - n`, where `2n` is the dimension of the
manifold.

The smoothness, periodicity and tameness of the end structures `J_q` follow from those of the path,
as for `TauCeti.SmoothTwoForm.forall_floerDifferential_pairOfPantsProduct_eq_add_iff`. They are
hypotheses since the differentials take them as arguments. -/
theorem forall_pairOfPantsProduct_sub_pairOfPantsProduct_eq_add_iff :
    -- The products take the isolation of the orbits, which follows from their nondegeneracy, and
    -- the smoothness of the data at a parameter, which follows from that of the path.
    haveI hiso (q : Puncture) (y : ℝ → M)
        (hy : y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
      hσ.isNondegenerate
        |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          ((hHs q).of_le (by simp)) hy (hnd q y hy)
    haveI hKp (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
        (x : M) (v : ℂ) := (hK p (hIO hp) z hz x v).contMDiffAt_prod_prod_slice_right
    haveI hJp (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (α : M) :=
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
        (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) (p := p)
        fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩
    haveI h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    haveI h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    (∀ (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
        (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))),
      pairOfPantsProduct (K := K 1) hσ ha hc (hKp 1 h1) (hKH 1 h1) hH hHs (hJp 1 h1) (hJt 1 h1)
            (hJe 1 h1) hiso f g -
          pairOfPantsProduct (K := K 0) hσ ha hc (hKp 0 h0) (hKH 0 h0) hH hHs (hJp 0 h0) (hJt 0 h0)
            (hJe 0 h0) hiso f g =
        floerDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
            (hnd .inf) (pairOfPantsFamilyProduct hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt
              hJe hiso f g) +
          (pairOfPantsFamilyProduct hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt hJe hiso
              (floerDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
                (hJqt .zero) (hnd .zero) f) g +
            pairOfPantsFamilyProduct hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt hJe hiso f
              (floerDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
                (hJqt .one) (hnd .one) g))) ↔
      ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
        (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
        (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
          CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
            CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) →
        Even (Nat.card (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)) := by
  have hiso (q y hy) := hσ.isNondegenerate
    |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs q).of_le (by simp)) hy (hnd q y hy)
  have hKp (p) (hp : p ∈ Icc (0 : ℝ) 1) (z) (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :=
    (hK p (hIO hp) z hz x v).contMDiffAt_prod_prod_slice_right
  have hJp (p) (hp : p ∈ Icc (0 : ℝ) 1) (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry
    (hJ α) (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) (p := p)
      fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbd (p) (hp : p ∈ Icc (0 : ℝ) 1) := exists_hamiltonianAction_le_of_pairOfPantsKernel_ne_zero
    (K := K p) hσ hc hHs ha (hKp p hp) (hKH p hp) hH (hJp p hp) (hJt p hp) (hJe p hp)
  have hmem (p) (hp : p ∈ Icc (0 : ℝ) 1) := pairOfPantsKernel_mem_novikovModule (K := K p) hσ ha hc
    (hKp p hp) (hKH p hp) hH hHs (hJp p hp) (hJt p hp) (hJe p hp) hiso
  obtain ⟨⟨C₀, hn⟩, C₁, hn'⟩ := And.intro (hbd 0 h0) (hbd 1 h1)
  obtain ⟨D, hk⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hKH
    hH hJp hJt hJe hO isCompact_Icc hIO hK
  have hδ (q p p') (h : floerDifferentialKernel hσ hc (hHs q) (Jq q) p p' ≠ 0) :
      CappedOrbit.hamiltonianAction hσ ha (hHs q) p' ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs q) p + 0 := by
    rw [add_zero]
    exact (hamiltonianAction_lt_of_floerDifferentialKernel_ne_zero ha (hH q) (hJq q) (hJqper q)
      (hJqt q) h).le
  have hδfin (q) := floerDifferentialKernel_mem_novikovModule hσ ha hc (hHs q) (hH q) (hJq q)
    (hJqper q) (hJqt q) (hnd q)
  have hfin := finite_pairOfPantsHomotopyBoundary hσ ha hc hO hIO hK hKH hH hHs hJ hJt hJe hJq
    hJqper hJqt hnd hzero hone hfam htraj
  -- All chains have degree `0` for the zero grading, so there are no signs in the equation.
  have key := forall_kernelProduct_sub_kernelProduct_eq_add_iff (d₁ := fun _ ↦ 0)
    hn (hmem 0 h0) hn' (hmem 1 h1)
    hk (pairOfPantsFamilyKernel_mem_novikovModule hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ
      hJt hJe hiso)
    (hδ .zero) (hδfin .zero) (hδ .one) (hδfin .one) (hδ .inf) (hδfin .inf)
  simp only [
    pairOfPantsProduct_eq_kernelProduct (K := K 0) hσ ha hc (hKp 0 h0) (hKH 0 h0) hH hHs (hJp 0 h0)
      (hJt 0 h0) (hJe 0 h0) hiso hn,
    pairOfPantsProduct_eq_kernelProduct (K := K 1) hσ ha hc (hKp 1 h1) (hKH 1 h1) hH hHs (hJp 1 h1)
      (hJt 1 h1) (hJe 1 h1) hiso hn',
    pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt hJe
      hiso hk,
    floerDifferential_eq_kernelMap hσ ha hc (hHs _) (hH _) (hJq _) (hJqper _) (hJqt _) (hnd _)
      (hδ _)]
  simp only [negOnePowCast_smul_eq_self_of_charTwo
    (A := NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))),
    negOnePowCast_zero, one_mul] at key
  refine Iff.trans ⟨fun h _ f _ g ↦ h f g, fun h f g ↦ h 0 f (mem_gradeBy_iff.2 fun _ _ ↦ rfl) g⟩
    (key.trans (forall₃_congr fun _ _ _ ↦ pairOfPantsKernel_sub_pairOfPantsKernel_eq_add_iff))

/-- **The products of cycles for two choices of data differ by a boundary.** In the situation of
`TauCeti.SmoothTwoForm.forall_pairOfPantsProduct_sub_pairOfPantsProduct_eq_add_iff`, suppose that
the number of boundary points of the path is even for any capped orbits `p_0`, `p_1`, `p_∞` with
`μ(p_∞) = μ(p_0) + μ(p_1) - n`. If `f` and `g` are cycles of the Floer differentials at the two
inputs, then `f ⋆_1 g - f ⋆_0 g = d_∞ h(f, g)`. -/
theorem pairOfPantsProduct_sub_pairOfPantsProduct_eq_floerDifferential_of_even
    (heven : ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
        CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
          CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) →
      Even (Nat.card (PairOfPantsHomotopyBoundary hσ hc hHs K J Jq p₀ p₁ p₂)))
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : floerDifferential hσ ha hc (hHs .zero) (hH .zero) (hJq .zero) (hJqper .zero)
      (hJqt .zero) (hnd .zero) f = 0)
    (hg : floerDifferential hσ ha hc (hHs .one) (hH .one) (hJq .one) (hJqper .one)
      (hJqt .one) (hnd .one) g = 0) :
    haveI hiso (q : Puncture) (y : ℝ → M)
        (hy : y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
      hσ.isNondegenerate
        |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
          ((hHs q).of_le (by simp)) hy (hnd q y hy)
    haveI hKp (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
        (x : M) (v : ℂ) := (hK p (hIO hp) z hz x v).contMDiffAt_prod_prod_slice_right
    haveI hJp (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (α : M) :=
      contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
        (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) (p := p)
        fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩
    haveI h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    haveI h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    pairOfPantsProduct (K := K 1) hσ ha hc (hKp 1 h1) (hKH 1 h1) hH hHs (hJp 1 h1) (hJt 1 h1)
          (hJe 1 h1) hiso f g -
        pairOfPantsProduct (K := K 0) hσ ha hc (hKp 0 h0) (hKH 0 h0) hH hHs (hJp 0 h0) (hJt 0 h0)
          (hJe 0 h0) hiso f g =
      floerDifferential hσ ha hc (hHs .inf) (hH .inf) (hJq .inf) (hJqper .inf) (hJqt .inf)
        (hnd .inf) (pairOfPantsFamilyProduct hσ ha hc hO isCompact_Icc hIO hK hKH hH hHs hJ hJt hJe
          hiso f g) := by
  have h := (forall_pairOfPantsProduct_sub_pairOfPantsProduct_eq_add_iff hσ ha hc hO hIO hK hKH hH
    hHs hJ hJt hJe hJq hJqper hJqt hnd hzero hone hfam htraj).2 heven f g
  rw [hf, hg] at h
  simpa using h

end Path

end Closed

end TauCeti.SmoothTwoForm
