/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Kernel
public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.Topology
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Support
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The mod-two product of a family of data on the pair of pants

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`, and let `K_p`, `J_p` be a
family of Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, with `K_p` smooth in a parameter `p` of
an open subset `O` of a normed space `P`. Over a compact set `C ⊆ O` the `J_p` are smooth jointly in
the parameter and tamed by `σ`, and the data are equal to `H_q(t) dt` and `J_q(t)` far out on every
end `q`, with isolated one-periodic orbits of the `H_q`, for instance nondegenerate ones. This file
defines the operation of the family on completed Floer chains modulo two,

`h(a, b)(p_∞) = ∑ a(p_0) b(p_1) #{(p, u)}`,

where `(p, u)` runs over the rigid solutions of the family: `p ∈ C`, and `u` is a Floer pair of
pants of index `-dim P` for the data at `p`, with input orbits `p_0`, `p_1` and output orbit `p_∞`,
such that the cap of `p_∞` is glued from those of `p_0` and `p_1` along `u`.

This is the operation of `TauCeti.Floer.classCountKernel` for the counts of
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount`. For chains in a symplectic vector space, without
caps, the operation of a family is `TauCeti.SymplecticForm.pairOfPantsFamilyProduct`.

For a point this is the pair-of-pants product `TauCeti.SmoothTwoForm.pairOfPantsProduct`, which is
defined in this way in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product`.
For `P = ℝ` and `C = [0, 1]` the family is a path between two choices of data for the pair-of-pants
product, and `h` is the candidate for a chain homotopy between the two products. This is meant for
regular paths with finitely many rigid solutions. The homotopy equation
`∂h + h(∂ ⊗ 1) + h(1 ⊗ ∂) = ⋆₁ - ⋆₀` is not proved here; it is reduced to the parity of the numbers
of boundary points of the path in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Homotopy`. This file
constructs `h` for every compact family and proves the following properties.

* **It is defined.** The action bound `A(p_∞) ≤ A(p_0) + A(p_1) + D` holds for nonzero coefficients
  with one constant `D` for all parameters in `C`, since the integrated curvatures of a compact
  family are uniformly bounded. The finiteness condition on the output holds since the solutions
  over `C` with given orbits represent only finitely many classes below every area level.
* **It is bilinear over the Novikov ring** of `M` over `ZMod 2`, and jointly continuous.
* **It has degree `-dim P`** for the cochain degrees `n - μ`, so degree `-1` for a path of data. It
  sends chains of actions at most `D₀` and `D₁` to a chain of action at most `D₀ + D₁ + D`.

Here and below `dim P` is `Module.finrank ℝ P`. It is the dimension of `P` when `P` is
finite-dimensional, which is the case in which the rigid solutions are those of the expected
dimension zero; for an infinite-dimensional `P` it is `0`, and the statements hold with this formal
shift.

A coefficient for which there are infinitely many solutions is `0` by convention. For monotone
manifolds see `TauCeti.SmoothTwoForm.finite_rigidFloerPairOfPantsFamilySpace`. If the numbers of
solutions over two parameter sets are finite and there is no rigid solution over their intersection,
the operation over the union is the sum of the two operations.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidCappedPairOfPantsFamilySpace`: the rigid solutions of a family with given capped orbits.
* `pairOfPantsFamilyKernel`: the coefficient of a capped output orbit in the operation of a family
  on two capped input orbits.
* `pairOfPantsFamilyProduct`: the operation of a family on completed chains.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidCappedPairOfPantsFamilySpace_mono`, `rigidCappedPairOfPantsFamilySpace_union`,
  `rigidCappedPairOfPantsFamilySpace_empty`: the dependence of the rigid solutions with given capped
  orbits on the parameter set.
* `pairOfPantsFamilyKernel_def`, `pairOfPantsFamilyKernel_mk`: the coefficients as a kernel of
  `TauCeti.Floer.classCountKernel` and as counts.
* `pairOfPantsFamilyKernel_eq_ncard`: the coefficients as numbers of elements of
  `rigidCappedPairOfPantsFamilySpace`.
* `hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsFamilySpace`,
  `exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace`: the degree and the
  action bound of capped orbits with a rigid solution.
* `finite_setOf_nonempty_rigidCappedPairOfPantsFamilySpace_and_le_hamiltonianAction`: only finitely
  many capped outputs of action at least a given level have a rigid solution.
* `hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero`: the action bound for a given bound of
  the curvature, for data which are smooth at each parameter.
* `exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero`: the action bound, uniform over
  the family.
* `IsSymplectic.eventually_forall_mem_periodicSolutions_eq`, `contMDiffAt_perturbation_of_family`,
  `contDiffOn_almostComplexInChartAt_of_family`: nondegenerate orbits are isolated, and the data at
  one parameter of a smooth family are smooth.
* `pairOfPantsFamilyKernel_mem_novikovModule`: the operation on two capped orbits is a completed
  combination.
* `pairOfPantsFamilyKernel_vadd`: the recapping law of the coefficients, with
  `pairOfPantsFamilyKernel_vadd_left` and `pairOfPantsFamilyKernel_vadd_right` for one input and the
  output.
* `pairOfPantsFamilyKernel_union`, `pairOfPantsFamilyProduct_union`: additivity in the parameter
  set, for finite sets of rigid solutions and if there is none over the overlap.
* `pairOfPantsFamilyProduct_apply_val`: the coefficients of the operation.
* `coeff_coordinates_pairOfPantsFamilyProduct_basis`: the matrix of the operation.
* `pairOfPantsFamilyProduct_mem_potentialFiltration`: the shift of the action filtration.
* `pairOfPantsFamilyProduct_mem_gradeBy`: the operation has degree `-dim P`, that is,
  `-Module.finrank ℝ P`.
* `continuous_pairOfPantsFamilyProduct`: joint continuity.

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

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (K : P → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)

/-- The **rigid solutions of a family with given capped orbits**: the pairs `(p, u)` of a parameter
`p ∈ C` and a Floer pair of pants `u : S → M` for the data `K_p`, `J_p`, of index `-dim P`, with the
orbits of the capped orbits `p_0`, `p_1` at the inputs and `p_∞` at the output, and for which the
cap of `p_∞` is glued from those of `p_0` and `p_1`, so that the class of `u` relative to the three
caps is zero. -/
def rigidCappedPairOfPantsFamilySpace
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    Set (P × C(thricePuncturedSphereReal, M)) :=
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C (x := fun q ↦ (p q).1) (fun q ↦ (p q).2) 0

/-- The defining equation of `TauCeti.SmoothTwoForm.rigidCappedPairOfPantsFamilySpace`: with
`p = Puncture.rec p₀ p₁ p₂`, the rigid solutions of class `0` relative to the caps of `p`. -/
theorem rigidCappedPairOfPantsFamilySpace_def
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂ =
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C
        (x := fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).1)
        (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) 0 :=
  (rfl)

/-- For orbits `x_q` with cap classes `κ_q`, the rigid solutions of a family with these capped
orbits are those of class `0`. -/
theorem rigidCappedPairOfPantsFamilySpace_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, κ .inf⟩ = rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ 0 := by
  have h : (Puncture.rec ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ :
      ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) = fun q ↦ ⟨x q, κ q⟩ := by
    funext q
    cases q <;> rfl
  have key (p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t))
      (hp : p = fun q ↦ ⟨x q, κ q⟩) :
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C (x := fun q ↦ (p q).1)
        (fun q ↦ (p q).2) 0 = rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ 0 := by
    subst hp
    rfl
  rw [rigidCappedPairOfPantsFamilySpace_def]
  exact key _ h

/-- The rigid solutions of a family with given capped orbits over a union of parameter sets. -/
theorem rigidCappedPairOfPantsFamilySpace_union (C' : Set P)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J (C ∪ C') p₀ p₁ p₂ =
      rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂ ∪
        rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C' p₀ p₁ p₂ := by
  simp only [rigidCappedPairOfPantsFamilySpace_def, rigidFloerPairOfPantsFamilySpace_union]

/-- There are no rigid solutions with given capped orbits over the empty set of parameters. -/
@[simp]
theorem rigidCappedPairOfPantsFamilySpace_empty
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J ∅ p₀ p₁ p₂ = ∅ := by
  rw [rigidCappedPairOfPantsFamilySpace_def, rigidFloerPairOfPantsFamilySpace_empty]

/-- **The coefficients of the operation of a family of data.** The coefficient of the capped orbit
`p_∞` of `H_∞` in the operation on the capped orbits `p_0` of `H_0` and `p_1` of `H_1` is the number
modulo two of the rigid solutions `(p, u)` of the family over `C` with these orbits whose class
relative to the three caps is zero, that is, for which the cap of `p_∞` is glued from those of `p_0`
and `p_1` along `u`. The number is read as `0` if there are infinitely many such solutions, as in
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount`. -/
def pairOfPantsFamilyKernel (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) : ZMod 2 :=
  classCountKernel (fun _ κ A ↦ (pairOfPantsFamilyCount hσ hc hHs K J C κ A : ZMod 2)) p₀ p₁ p₂

/-- The defining equation of `TauCeti.SmoothTwoForm.pairOfPantsFamilyKernel`: it is the kernel of
`TauCeti.Floer.classCountKernel` for the counts of the family modulo two. -/
theorem pairOfPantsFamilyKernel_def : pairOfPantsFamilyKernel (a := a) hσ hc hHs K J C =
    classCountKernel (fun _ κ A ↦ (pairOfPantsFamilyCount hσ hc hHs K J C κ A : ZMod 2)) := (rfl)

/-- The coefficient of the operation of a family at three capped orbits is the number modulo two of
the rigid solutions with these capped orbits, read as `0` if there are infinitely many. -/
theorem pairOfPantsFamilyKernel_eq_ncard
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ =
      (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).ncard := by
  rw [pairOfPantsFamilyKernel_def, classCountKernel_def, pairOfPantsFamilyCount_def,
    rigidCappedPairOfPantsFamilySpace_def]

/-- The coefficients of the operation of a family at orbits `x_q` with cap classes `κ_q` are the
counts of `TauCeti.SmoothTwoForm.pairOfPantsFamilyCount` in the class `0`, modulo two. -/
@[simp]
theorem pairOfPantsFamilyKernel_mk
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ =
      pairOfPantsFamilyCount hσ hc hHs K J C κ 0 :=
  classCountKernel_mk _ κ

/-- The operation of a family over the empty set of parameters has zero coefficients. -/
@[simp]
theorem pairOfPantsFamilyKernel_empty :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs K J ∅ = 0 := by
  funext p₀ p₁ p₂
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  exact (pairOfPantsFamilyKernel_mk hσ hc hHs K J ∅ fun q ↦ (p q).2).trans (by simp)

variable {hσ hc hHs K J C}

/-- A pair `(p, f)` is a rigid solution of a family with the capped orbits `p_0`, `p_1` and `p_∞`
exactly when `p ∈ C` and `f` is the restriction of a Floer pair of pants `u` for the data at `p`
with these orbits, of index `-dim P` and of class `0` relative to their caps, where
`Puncture.rec p₀ p₁ p₂` is the family of the three capped orbits. -/
@[simp]
theorem mem_rigidCappedPairOfPantsFamilySpace
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    {r : P × C(thricePuncturedSphereReal, M)} :
    r ∈ rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂ ↔ r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (Puncture.rec p₀ p₁ p₂ q :
        CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).1.val (q.endSign * t)) u),
      hu.index hσ hc hHs (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) + Module.finrank ℝ P = 0 ∧
        hu.productClass (fun q ↦ (Puncture.rec p₀ p₁ p₂ q :
          CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)).2) = 0 ∧
            ∀ z, r.2 z = u z := by
  rw [rigidCappedPairOfPantsFamilySpace_def, mem_rigidFloerPairOfPantsFamilySpace]

/-- The rigid solutions with given capped orbits over a smaller set of parameters are rigid
solutions with these capped orbits. -/
theorem rigidCappedPairOfPantsFamilySpace_mono {C' : Set P} (h : C ⊆ C')
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂ ⊆
      rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C' p₀ p₁ p₂ := by
  simpa only [rigidCappedPairOfPantsFamilySpace_def] using
    rigidFloerPairOfPantsFamilySpace_mono h

/-- **The coefficients of the operation of a family are additive in the parameter set**, if for all
capped orbits there are finitely many rigid solutions of class `0` over each of the two parameter
sets, and none over their intersection. -/
theorem pairOfPantsFamilyKernel_union {C' : Set P}
    (hd : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J (C ∩ C') κ 0 = ∅)
    (hC : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ 0).Finite)
    (hC' : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C' κ 0).Finite) :
    pairOfPantsFamilyKernel (a := a) hσ hc hHs K J (C ∪ C') =
      pairOfPantsFamilyKernel hσ hc hHs K J C + pairOfPantsFamilyKernel hσ hc hHs K J C' := by
  funext p₀ p₁ p₂
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  have h (C : Set P) := pairOfPantsFamilyKernel_mk hσ hc hHs K J C fun q ↦ (p q).2
  refine (h _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (h C) (h C')).symm)
  rw [pairOfPantsFamilyCount_union (hd _ _) (hC _ _) (hC' _ _), Nat.cast_add]

/-- If a coefficient of the operation of a family is nonzero, there is a rigid solution of the
family with the three capped orbits. -/
theorem nonempty_rigidCappedPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0) :
    (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty :=
  nonempty_of_ncard_ne_zero fun h₀ ↦ h (by rw [pairOfPantsFamilyKernel_eq_ncard, h₀, Nat.cast_zero])

/-- **The degree of a rigid solution of a family.** If there is a rigid solution of a family with
the capped orbits `p_0`, `p_1` and `p_∞`, then `μ(p_∞) = μ(p_0) + μ(p_1) - n + dim P`, where `2n` is
the dimension of the manifold and `dim P` is `Module.finrank ℝ P`. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsFamilySpace
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) +
          Module.finrank ℝ P := by
  rw [rigidCappedPairOfPantsFamilySpace_def] at h
  simpa using hamiltonianGrading_eq_of_nonempty_rigidFloerPairOfPantsFamilySpace h

/-- **The degree of the coefficients.** If the coefficient of `p_∞` in the operation of a family on
`p_0` and `p_1` is nonzero, then `μ(p_∞) = μ(p_0) + μ(p_1) - n + dim P`, where `2n` is the dimension
of the manifold and `dim P` is `Module.finrank ℝ P`. -/
theorem hamiltonianGrading_eq_of_pairOfPantsFamilyKernel_ne_zero
    {p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)}
    {p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)}
    {p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)}
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p₂ =
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p₀ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p₁ - (Module.finrank ℝ E / 2 : ℕ) +
          Module.finrank ℝ P :=
  hamiltonianGrading_eq_of_nonempty_rigidCappedPairOfPantsFamilySpace
    (nonempty_rigidCappedPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero h)

section Recapping

variable [PathConnectedSpace M]

variable (hσ hc hHs K J C)

/-- The counts modulo two satisfy the recapping law of
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount_vadd`, in the form in which
`TauCeti.Floer.classCountKernel` uses it. -/
private theorem natCast_pairOfPantsFamilyCount_vadd
    (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c)
    (B : Puncture → SphericalPeriodGroup a c) :
    (pairOfPantsFamilyCount hσ hc hHs K J C (fun q ↦ B q +ᵥ κ q) A : ZMod 2) =
      pairOfPantsFamilyCount hσ hc hHs K J C κ (A + B .zero + B .one - B .inf) := by
  rw [pairOfPantsFamilyCount_vadd]

/-- **The recapping law of the rigid solutions of a family with given capped orbits.** Recapping the
inputs by `B₀` and `B₁`, and the output by `B₀ + B₁`, does not change the rigid solutions. -/
theorem rigidCappedPairOfPantsFamilySpace_vadd (B₀ B₁ : SphericalPeriodGroup a c)
    (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ₀ : OrbitCapClass a c x₀)
    (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ₁ : OrbitCapClass a c x₁)
    (x₂ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ₂ : OrbitCapClass a c x₂) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C ⟨x₀, B₀ +ᵥ κ₀⟩ ⟨x₁, B₁ +ᵥ κ₁⟩
      ⟨x₂, (B₀ + B₁) +ᵥ κ₂⟩ =
        rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩ := by
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) :=
    Puncture.rec ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩
  let B : Puncture → SphericalPeriodGroup a c := Puncture.rec B₀ B₁ (B₀ + B₁)
  have h := rigidFloerPairOfPantsFamilySpace_vadd hσ hc hHs K J C (fun q ↦ (p q).2) 0 B
  rw [show 0 + B .zero + B .one - B .inf = 0 by simp [B]] at h
  exact (rigidCappedPairOfPantsFamilySpace_mk hσ hc hHs K J C fun q ↦ B q +ᵥ (p q).2).trans
    (h.trans (rigidCappedPairOfPantsFamilySpace_mk hσ hc hHs K J C fun q ↦ (p q).2).symm)

/-- **The rigid solutions of a family at a recapped output.** Relative to reference caps `κ_q`, the
rigid solutions whose output is recapped by `B` are those of class `-B`. -/
theorem rigidCappedPairOfPantsFamilySpace_vadd_inf
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, B +ᵥ κ .inf⟩ = rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ (-B) := by
  have h := rigidCappedPairOfPantsFamilySpace_mk hσ hc hHs K J C fun q ↦
    (Puncture.rec 0 0 B : Puncture → _) q +ᵥ κ q
  rw [rigidFloerPairOfPantsFamilySpace_vadd] at h
  simpa using h

/-- **The recapping law of the coefficients of a family.** Recapping the inputs by `B₀` and `B₁`,
and the output by `B₀ + B₁`, does not change the coefficients of the operation of a family. -/
theorem pairOfPantsFamilyKernel_vadd (B₀ B₁ : SphericalPeriodGroup a c)
    (x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ₀ : OrbitCapClass a c x₀)
    (x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ₁ : OrbitCapClass a c x₁)
    (x₂ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ₂ : OrbitCapClass a c x₂) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x₀, B₀ +ᵥ κ₀⟩ ⟨x₁, B₁ +ᵥ κ₁⟩ ⟨x₂, (B₀ + B₁) +ᵥ κ₂⟩ =
      pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩ :=
  classCountKernel_vadd_add (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) B₀ B₁ x₀ κ₀ x₁ κ₁ x₂ κ₂

/-- Recapping the first input and the output by `B` does not change the coefficients of the
operation of a family. -/
@[simp]
theorem pairOfPantsFamilyKernel_vadd_left (B : SphericalPeriodGroup a c)
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1)
    (κ : OrbitCapClass a c y) (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨y, B +ᵥ κ⟩ p₁ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsFamilyKernel hσ hc hHs K J C ⟨y, κ⟩ p₁ ⟨z, κ'⟩ :=
  classCountKernel_vadd_left (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) B y κ p₁ z κ'

/-- Recapping the second input and the output by `B` does not change the coefficients of the
operation of a family. -/
@[simp]
theorem pairOfPantsFamilyKernel_vadd_right (B : SphericalPeriodGroup a c)
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1)
    (κ : OrbitCapClass a c y)
    (z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1)
    (κ' : OrbitCapClass a c z) :
    pairOfPantsFamilyKernel hσ hc hHs K J C p₀ ⟨y, B +ᵥ κ⟩ ⟨z, B +ᵥ κ'⟩ =
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ ⟨y, κ⟩ ⟨z, κ'⟩ :=
  classCountKernel_vadd_right (X := fun q t ↦ σ.hamiltonianVectorField (H q t))
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) B p₀ y κ z κ'

/-- **The coefficients at a recapped output.** Relative to reference caps `κ_q`, the coefficient of
the output recapped by `B` is the count of rigid solutions of the family in the class `-B`. -/
theorem pairOfPantsFamilyKernel_vadd_inf
    {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    pairOfPantsFamilyKernel hσ hc hHs K J C ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩
      ⟨x .inf, B +ᵥ κ .inf⟩ = pairOfPantsFamilyCount hσ hc hHs K J C κ (-B) :=
  classCountKernel_vadd_inf (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) κ B

end Recapping

section Action

variable (hσ hc hHs) {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJ : ∀ p ∈ C, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J p))
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)

include ha hKH hH hJ hJt hJe

/-- **The action of the output of a rigid solution of a family.** Let `K_p` and `J_p` be smooth for
each `p ∈ C`, with no condition in the parameter, and suppose that for all `p ∈ C` the integrated
curvature of `K_p` along every map `S → M` is at least `-D`. If there is a rigid solution of the
family with the capped orbits `p_0`, `p_1` and `p_∞`, then `A(p_∞) ≤ A(p_0) + A(p_1) + D`. -/
theorem hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace
    (hK : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K p (equivRealProdCLM.symm z) x v) (z, x))
    {D : ℝ}
    (hD : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -D ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))
    (h : (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D := by
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) := Puncture.rec p₀ p₁ p₂
  obtain ⟨⟨t, f⟩, hr⟩ := h
  obtain ⟨ht, u, hu, -, huA, -⟩ := mem_rigidCappedPairOfPantsFamilySpace.1 hr
  have := hu.hamiltonianAction_le_add_add_area_productClass_add hσ ha (K := K t) (hK t ht)
    (hKH t ht) hH hHs (hJ t ht) (hJt t ht) (hJe t ht) (hD t ht u hu.contMDiffOn_one.continuousOn)
    fun q ↦ (p q).2
  rwa [huA, map_zero, add_zero] at this

/-- **The action bound of the coefficients of a family.** Let `K_p` and `J_p` be smooth for each
`p ∈ C`, with no condition in the parameter, and suppose that for all `p ∈ C` the integrated
curvature of `K_p` along every map `S → M` is at least `-D`. If the coefficient of `p_∞` in the
operation of the family on `p_0` and `p_1` is nonzero, then `A(p_∞) ≤ A(p_0) + A(p_1) + D`. -/
theorem hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero
    (hK : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K p (equivRealProdCLM.symm z) x v) (z, x))
    {D : ℝ}
    (hD : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -D ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t))
    (h : pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D :=
  hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace hσ hc hHs ha hKH hH hJ hJt hJe
    hK hD p₀ p₁ p₂ (nonempty_rigidCappedPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero h)

/-- **The action bound is uniform over a compact family.** The rigid solutions of a family whose
perturbations are smooth jointly in the parameter over an open set `O ⊇ C`, and whose almost complex
structures `J_p` are smooth for each `p ∈ C`, satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace` for some
constant. -/
theorem exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace {O : Set P}
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x)) :
    ∃ D : ℝ, ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D := by
  obtain ⟨D, -, hD⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
      (H := fun _ ↦ H) hO hC hCO (fun p hp z hz x v ↦ (hK p hp z hz x v).of_le (by simp)) hKH
      (fun _ _ ↦ hH) (fun _ _ q ↦ (hHs q).of_le (by simp)) isCompact_univ
  exact ⟨D, hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace hσ hc hHs ha hKH hH
    hJ hJt hJe (fun p hp z hz x v ↦ (hK p (hCO hp) z hz x v).contMDiffAt_prod_prod_slice_right)
    fun p hp u _ ↦ (abs_le.1 (hD p hp u (mapsTo_univ _ _))).1⟩

/-- The coefficients of the operation of a family whose perturbations are smooth jointly in the
parameter over an open set `O ⊇ C`, with `C` compact, and whose almost complex structures `J_p` are
smooth for each `p ∈ C`, satisfy the action bound of
`TauCeti.SmoothTwoForm.hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero` for some
constant. -/
theorem exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero {O : Set P}
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x)) :
    ∃ D : ℝ, ∀ (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
      (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t))
      (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)),
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
            CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D := by
  obtain ⟨D, hD⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedPairOfPantsFamilySpace hσ hc
    hHs ha hKH hH hJ hJt hJe hO hC hCO hK
  exact ⟨D, fun p₀ p₁ p₂ h ↦
    hD p₀ p₁ p₂ (nonempty_rigidCappedPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero h)⟩

end Action

section Slices

/-! ### The data at one parameter

The operation of a family takes the isolation of the one-periodic orbits, and the data at one
parameter are smooth. Both follow from the usual hypotheses on the family. -/

omit [I.Boundaryless] [CompactSpace M] in
/-- If all one-periodic orbits of the Hamiltonians `H_q` are nondegenerate, then they are isolated,
in the form in which `TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct` takes it. -/
theorem IsSymplectic.eventually_forall_mem_periodicSolutions_eq (hσ : σ.IsSymplectic)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
        y' 0 = z → y' = y :=
  fun q y hy ↦ hσ.isNondegenerate
    |>.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs q).of_le (by simp)) hy (hnd q y hy)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] in
/-- If the perturbations `K_p` of a family are smooth jointly in the parameter over `O ⊇ C`, then
`K_p` is smooth for each `p ∈ C`. -/
theorem contMDiffAt_perturbation_of_family {O : Set P} (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x)) :
    ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K p (equivRealProdCLM.symm z) x v) (z, x) :=
  fun p hp z hz x v ↦ (hK p (hCO hp) z hz x v).contMDiffAt_prod_prod_slice_right

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If the almost complex structures `J_p` of a family are smooth jointly in the parameter over `C`,
then `J_p` is smooth for each `p ∈ C`. -/
theorem contDiffOn_almostComplexInChartAt_of_family
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)) :
    ∀ p ∈ C, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J p))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
  fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩

end Slices

end Kernel

section Product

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
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O C : Set P}
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section Data

variable (hσ : σ.IsSymplectic)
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
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)

variable
  (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      y' 0 = z → y' = y)

include ha hO hC hCO hK hKH hH hJ hJt hJe hiso

/-- **Finitely many outputs above every action level, for a compact family.** For capped input
orbits `p_0` and `p_1` and every `T`, only finitely many capped output orbits of action at least `T`
have a rigid solution of the family, whether or not the rigid solutions are finite in number. -/
theorem finite_setOf_nonempty_rigidCappedPairOfPantsFamilySpace_and_le_hamiltonianAction
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) (T : ℝ) :
    {p₂ | (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty ∧
      T ≤ CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂}.Finite := by
  have : Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1) :=
    ((hσ.isNondegenerate.finite_periodicSolutions_hamiltonianVectorField_of_eventually_eq
      ((hHs .inf).of_le (by simp)) (hiso .inf)).subset
        contractiblePeriodicSolutions_subset).to_subtype
  -- Fix a reference cap `k y` of every output orbit `y`.
  let k (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1) :
    OrbitCapClass a c y := Classical.arbitrary _
  -- It suffices to bound the recappings of each output orbit by their period.
  refine (forall_finite_ge_iff_forall_finite_vadd_lt
    (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf)) k
    {p₂ | (rigidCappedPairOfPantsFamilySpace hσ hc hHs K J C p₀ p₁ p₂).Nonempty}).2
      (fun y L ↦ ?_) T
  -- The solutions with the output recapped by `B` have class `-B`.
  let p : ∀ q, CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t) :=
    Puncture.rec p₀ p₁ ⟨y, k y⟩
  refine ((finite_setOf_exists_productClass_eq_and_area_lt_of_isCompact hC hKH hH hHs hJ hJe hiso
    hσ hO hCO hK hJt ha (fun q ↦ (p q).2) L).image Neg.neg).subset
      fun B ⟨⟨r, hr⟩, hL⟩ ↦ ⟨-B, ⟨?_, ?_⟩, neg_neg B⟩
  · rw [rigidCappedPairOfPantsFamilySpace_vadd_inf hσ hc hHs K J C (fun q ↦ (p q).2) B] at hr
    obtain ⟨hrC, u, hu, -, huB, -⟩ := mem_rigidFloerPairOfPantsFamilySpace.1 hr
    exact ⟨r.1, hrC, u, hu, huB⟩
  · simpa using hL

/-- **The operation of a family on two capped orbits is a completed combination.** For capped input
orbits `p_0` and `p_1` and every `T`, only finitely many capped output orbits of action at least `T`
have a nonzero coefficient. -/
theorem pairOfPantsFamilyKernel_mem_novikovModule
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  mem_iff_finite_ge.2 fun T ↦
    (finite_setOf_nonempty_rigidCappedPairOfPantsFamilySpace_and_le_hamiltonianAction hσ ha hc hO hC
      hCO hK hKH hH hHs hJ hJt hJe hiso p₀ p₁ T).subset fun _ ⟨h, hT⟩ ↦
        ⟨nonempty_rigidCappedPairOfPantsFamilySpace_of_pairOfPantsFamilyKernel_ne_zero h, hT⟩

variable [∀ q, Finite (contractiblePeriodicSolutions
  (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]

/-- **The mod-two operation of a compact family of data on the pair of pants** on completed Floer
chains in a closed connected symplectic manifold, as a bilinear map over the Floer Novikov ring. The
coefficient of the capped orbit `p_∞` in the operation on `a` and `b` is the finite sum of
`a(p_0) b(p_1)` times the number of rigid solutions `(p, u)` of the family along which the cap of
`p_∞` is glued from those of `p_0` and `p_1`
(`TauCeti.SmoothTwoForm.pairOfPantsFamilyProduct_apply_val`), read as `0` if there are infinitely
many (`TauCeti.SmoothTwoForm.pairOfPantsFamilyKernel`). For a path of data, with `P = ℝ` and
`C = [0, 1]`, this is the candidate for a chain homotopy between the pair-of-pants products for the
data at the two ends, for regular paths with finitely many rigid solutions; see
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Family.Homotopy`. There are
finitely many contractible orbits since they are isolated in a compact manifold; this is an instance
argument, since the module structures over the Novikov ring depend on it. -/
def pairOfPantsFamilyProduct :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    -- The linear maps into the output form a module over the Novikov ring only given this
    -- instance. Instance search does not find it: applying `smulCommClass_self` there fails to
    -- unify its scalar actions with those of the transported structure `NovikovModule.module`,
    -- whereas with explicit types its `CommMonoid` and `MulAction` arguments are found.
    haveI := smulCommClass_self
      (NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
        (c.comp (sphericalClasses M 1).subtype))
      (NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)))
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) →ₗ[
        NovikovRing (ZMod 2) (a.comp (sphericalClasses M 1).subtype)
          (c.comp (sphericalClasses M 1).subtype)]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf)) :=
  novikovKernelProduct (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .zero))
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .one))
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf))
    (exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hKH hH
      (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
        fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩)
      hJt hJe hO hC hCO hK).choose_spec
    (pairOfPantsFamilyKernel_mem_novikovModule hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso)
    (pairOfPantsFamilyKernel_vadd_left hσ hc hHs K J C)
    (pairOfPantsFamilyKernel_vadd_right hσ hc hHs K J C)

/-- The operation of a family is the kernel product (`TauCeti.NovikovModule.kernelProduct`) of its
coefficients, for any constant `D` in the action bound. -/
theorem pairOfPantsFamilyProduct_eq_kernelProduct {D : ℝ}
    (hn : ∀ p₀ p₁ p₂, pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ p₂ ≠ 0 →
      CappedOrbit.hamiltonianAction hσ ha (hHs .inf) p₂ ≤
        CappedOrbit.hamiltonianAction hσ ha (hHs .zero) p₀ +
          CappedOrbit.hamiltonianAction hσ ha (hHs .one) p₁ + D)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g =
      kernelProduct hn (pairOfPantsFamilyKernel_mem_novikovModule hσ ha hc hO hC hCO hK hKH hH hHs
        hJ hJt hJe hiso) f g := by
  ext p
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_apply_val,
    kernelProduct_apply_val]

/-- The coefficient of the capped orbit `p_∞` in the operation of a family. The sum has finitely
many nonzero terms. -/
@[simp]
theorem pairOfPantsFamilyProduct_apply_val
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)))
    (p₂ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g).val p₂ =
      ∑ᶠ p : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ×
          CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)),
        f.val p.1 * g.val p.2 * pairOfPantsFamilyKernel hσ hc hHs K J C p.1 p.2 p₂ := by
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_apply_val]

/-- **The operation of a family on two capped orbits.** The operation on the capped orbits `p_0` and
`p_1`, as chains, has the coefficients `TauCeti.SmoothTwoForm.pairOfPantsFamilyKernel` of `p_0` and
`p_1`. -/
@[simp]
theorem pairOfPantsFamilyProduct_ofFinsupp_single_val
    (p₀ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t))
    (p₁ : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) (Finsupp.single p₀ 1))
      (ofFinsupp (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
        (Finsupp.single p₁ 1))).val =
      pairOfPantsFamilyKernel hσ hc hHs K J C p₀ p₁ := by
  rw [pairOfPantsFamilyProduct, novikovKernelProduct_apply, kernelProduct_ofFinsupp_single_val]

/-- **The matrix of the operation of a family.** Let `κ q y` be reference caps of the orbits `y` of
the `H_q`. In the operation on the reference capped orbits `(y_0, κ_0)` and `(y_1, κ_1)`, the
coordinate at the output orbit `y_∞` is a Novikov series whose coefficient at `B` is the count
`TauCeti.SmoothTwoForm.pairOfPantsFamilyCount` in the class `-B` relative to the reference caps,
modulo two. -/
theorem coeff_coordinates_pairOfPantsFamilyProduct_basis
    (κ : ∀ q, ∀ y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      OrbitCapClass a c y)
    (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
    (B : SphericalPeriodGroup a c) :
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .zero))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .one))
    letI := module (R := ZMod 2)
      (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := c) hσ ha (hHs .inf))
    (coordinates (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .inf)) (κ .inf)
      (pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .zero)) (κ .zero) (y .zero))
        (basis (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha (hHs .one)) (κ .one) (y .one)))
      (y .inf)).coeff B =
      pairOfPantsFamilyCount hσ hc hHs K J C (fun q ↦ κ q (y q)) (-B) :=
  coeff_coordinates_novikovKernelProduct_classCountKernel_basis
    (natCast_pairOfPantsFamilyCount_vadd hσ hc hHs K J C) _ _ _ _ _ κ y B

/-- **The operation of a family shifts the action filtration.** Suppose that for all `p ∈ C` the
integrated curvature of `K_p` along every map `S → M` is at least `-D`. The operation on chains
supported on capped orbits of action at most `D₀` and `D₁` is supported on capped orbits of action
at most `D₀ + D₁ + D`. -/
theorem pairOfPantsFamilyProduct_mem_potentialFiltration {D : ℝ}
    (hD : ∀ p ∈ C, ∀ u : ℝ × ℝ → M, ContinuousOn u thricePuncturedSphereReal →
      -D ≤ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z)) {D₀ D₁ : ℝ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) D₀)
    (hg : g ∈ potentialFiltration (ZMod 2)
      (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) D₁) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (D₀ + D₁ + D) := by
  rw [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso
    (hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hKH hH
      (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
        fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩) hJt hJe
      (fun p hp z hz x v ↦ (hK p (hCO hp) z hz x v).contMDiffAt_prod_prod_slice_right) hD)]
  exact kernelProduct_mem_potentialFiltration _ _ hf hg

/-- **The operation of a family has degree `-dim P`.** Let the capped orbits be graded by the
cochain degree `n - μ`, where `2n` is the dimension of the manifold. The operation on chains of
degrees `i` and `j` has degree `i + j - dim P`, where `dim P` is `Module.finrank ℝ P`, the dimension
of `P` if it is finite-dimensional. For a path of data the degree is `i + j - 1`, as for a chain
homotopy between products. -/
theorem pairOfPantsFamilyProduct_mem_gradeBy {i j : ℤ}
    {f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))}
    {g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))}
    (hf : f ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) p) i)
    (hg : g ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .one) p)
      j) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .inf))
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) p)
        (i + j - Module.finrank ℝ P) := by
  obtain ⟨D, hn⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hKH
    hH (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩)
    hJt hJe hO hC hCO hK
  rw [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso hn,
    sub_eq_add_neg]
  refine kernelProduct_mem_gradeBy hn _ (fun p₀ p₁ p₂ h ↦ ?_) hf hg
  rw [hamiltonianGrading_eq_of_pairOfPantsFamilyKernel_ne_zero h]
  ring

/-- The operation of a family is jointly continuous for the topologies given by the action
filtrations. -/
theorem continuous_pairOfPantsFamilyProduct : Continuous fun p :
    NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)) ×
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one)) ↦
        pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso p.1 p.2 := by
  obtain ⟨D, hn⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha hKH
    hH (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ h ↦ ⟨⟨hp, h.1⟩, h.2⟩)
    hJt hJe hO hC hCO hK
  simpa only [pairOfPantsFamilyProduct_eq_kernelProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe
    hiso hn] using continuous_kernelProduct hn _

end Data

section Parameters

/-! ### Dependence on the parameter set -/

variable [∀ q, Finite (contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)]
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hO : IsOpen O)
  (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    ∀ᶠ z in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      y' 0 = z → y' = y)

/-- The operation of a family over the empty set of parameters is zero. -/
@[simp]
theorem pairOfPantsFamilyProduct_empty (hC : IsCompact (∅ : Set P)) (hCO : ∅ ⊆ O)
    (hKH : ∀ p ∈ (∅ : Set P), ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((∅ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ (∅ : Set P), ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ (∅ : Set P), ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsFamilyProduct hσ ha hc hO hC hCO hK hKH hH hHs hJ hJt hJe hiso f g = 0 := by
  ext p₂
  simp

/-- **The operation of a family is additive in the parameter set**, if for all capped orbits there
are finitely many rigid solutions of class `0` over each of the two compact parameter sets `C` and
`C'`, and none over their intersection. For consecutive intervals this says that subdividing a path
of data adds the operations. -/
theorem pairOfPantsFamilyProduct_union {C' : Set P} (hC : IsCompact C) (hC' : IsCompact C')
    (hCO : C ∪ C' ⊆ O)
    (hKH : ∀ p ∈ C ∪ C', ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      (((C ∪ C') ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C ∪ C', ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C ∪ C', ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hd : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      rigidFloerPairOfPantsFamilySpace hσ hc hHs K J (C ∩ C') κ 0 = ∅)
    (hfin : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C κ 0).Finite)
    (hfin' : ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)),
      (rigidFloerPairOfPantsFamilySpace hσ hc hHs K J C' κ 0).Finite)
    (f : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .zero)))
    (g : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := c) hσ ha (hHs .one))) :
    pairOfPantsFamilyProduct hσ ha hc hO (hC.union hC') hCO hK hKH hH hHs hJ hJt hJe hiso f g =
      pairOfPantsFamilyProduct hσ ha hc hO hC (subset_union_left.trans hCO) hK
        (fun p hp ↦ hKH p (.inl hp)) hH hHs
        (fun α ↦ (hJ α).mono (prod_mono (prod_mono subset_union_left subset_rfl) subset_rfl))
        (fun p hp ↦ hJt p (.inl hp)) (fun p hp ↦ hJe p (.inl hp)) hiso f g +
      pairOfPantsFamilyProduct hσ ha hc hO hC' (subset_union_right.trans hCO) hK
        (fun p hp ↦ hKH p (.inr hp)) hH hHs
        (fun α ↦ (hJ α).mono (prod_mono (prod_mono subset_union_right subset_rfl) subset_rfl))
        (fun p hp ↦ hJt p (.inr hp)) (fun p hp ↦ hJe p (.inr hp)) hiso f g := by
  ext p₂
  obtain ⟨D, hn⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha
    (fun p hp ↦ hKH p (.inl hp)) hH
    (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
      fun _ h ↦ ⟨⟨.inl hp, h.1⟩, h.2⟩)
    (fun p hp ↦ hJt p (.inl hp)) (fun p hp ↦ hJe p (.inl hp)) hO hC (subset_union_left.trans hCO) hK
  obtain ⟨D', hn'⟩ := exists_hamiltonianAction_le_of_pairOfPantsFamilyKernel_ne_zero hσ hc hHs ha
    (fun p hp ↦ hKH p (.inr hp)) hH
    (fun _ hp α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
      fun _ h ↦ ⟨⟨.inr hp, h.1⟩, h.2⟩)
    (fun p hp ↦ hJt p (.inr hp)) (fun p hp ↦ hJe p (.inr hp)) hO hC'
    (subset_union_right.trans hCO) hK
  simp only [Submodule.coe_add, Pi.add_apply,
    pairOfPantsFamilyProduct_apply_val, pairOfPantsFamilyKernel_union hd hfin hfin', mul_add]
  exact finsum_add_distrib (finite_support_mul_kernel hn f g p₂)
    (finite_support_mul_kernel hn' f g p₂)

end Parameters

end Product

end TauCeti.SmoothTwoForm
