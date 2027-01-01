/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace.Count.Basic
public import TauCeti.RingTheory.NovikovModule.Tensor.Topology
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace.Count.Support

/-!
# The mod-two associativity operator in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`. Fix a neck length `L > 4`
and a compact set `P` of parameters, and let `K_τ` and `J_τ` be Floer data on the spheres `S_τ` with
three moving input ends of the members `(L, τ)` of the associativity family, smooth jointly in `τ`,
which for `τ ∈ P` are `H_i(t) dt`, `Jin i t` and `Hout(t) dt`, `Jout t` far out on the ends, with
`J_τ` tamed by `σ` and nondegenerate one-periodic orbits of the `H_i` and of `Hout`. For a subset
`Q` of `P` of dimension `d` this file defines the operator

`h(a ⊗ b ⊗ c)(p') = ∑ a(p₀) b(p₁) c(p₂) #{(τ, u)}`

on completed Floer chains modulo two, where `(τ, u)` runs over the rigid pairs of a parameter
`τ ∈ Q` and a Floer solution `u` of index `-d` on `S_τ` with input orbits `p₀`, `p₁`, `p₂` and
output orbit `p'` for which the cap of `p'` is glued from those of the inputs along `u`. The numbers
are the counts of `TauCeti.SmoothTwoForm.associativityCount` in the class `0`, read modulo two.

For `d = 0` and `Q = {τ}` this is the operation with three inputs counted on the single sphere
`S_τ`. For `d = 1`, `Q = [-1, 2]` and regular data which for `τ ≤ -1` and `τ ≥ 2` are the plumbed
data of `(x₁ x₂) x₃` and `x₁ (x₂ x₃)`, as `TauCeti.Floer.associativityPerturbation` is, it is the
candidate for the homotopy between the two operations counted on the plumbed spheres of neck length
`L`. Comparing these operations with the composed products `(a ⋆ b) ⋆ c` and `a ⋆ (b ⋆ c)` needs the
limit of long necks `L → ∞`, by gluing and compactness, with a threshold on `L` which depends on the
energy; this further step is not treated here. The operator is defined on the completed triple
tensor product, as the kernel map of its coefficients, which is the form in which a homotopy enters
`TauCeti.NovikovModule.kernelProduct_kernelProduct_sub_kernelProduct_kernelProduct_of_mem_gradeBy`.

* **The operator is defined.** The energy identity gives `A(p') ≤ A(p₀) + A(p₁) + A(p₂) + C` if the
  coefficient is nonzero, where `-C` is a lower bound for the integrated curvatures of the `K_τ`,
  `τ ∈ P`. Given the inputs, finitely many outputs above every action level have a nonzero
  coefficient.
* **It is invariant under recapping.** Recapping the inputs by `B₀`, `B₁`, `B₂` is recapping the
  output by `B₀ + B₁ + B₂`.
* **It has degree `-d`** for the cochain degree `n - μ`, and it raises the action by at most `C`.

The coefficients are numbers of pairs when these are finite in number. A coefficient for which there
are infinitely many pairs is `0` by convention, and then the operator has no geometric meaning. The
construction itself does not need the finiteness. The chain homotopy equation is not proved here.

The construction is adapted from that of the pair-of-pants product in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Product`. In particular the proof
that finitely many outputs above every action level have a rigid pair follows that of
`TauCeti.SmoothTwoForm.finite_setOf_nonempty_rigidCappedPairOfPantsSpace_and_le_hamiltonianAction`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `associativityInputs`: three capped input orbits as a family over the inputs.
* `rigidCappedAssociativitySpace`: the rigid pairs with given capped orbits.
* `associativityKernel`: the coefficient of a capped output orbit at three capped input orbits.
* `associativityOperator`: the operator on the completed triple tensor product.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `associativityKernel_def`, `associativityKernel_eq_ncard`: the coefficients as counts of rigid
  pairs and as numbers of elements of `rigidCappedAssociativitySpace`.
* `mem_rigidCappedAssociativitySpace`: the elements of the rigid spaces, and
  `rigidCappedAssociativitySpace_vadd`, `rigidCappedAssociativitySpace_vadd_out`: their recapping
  laws.
* `rigidCappedAssociativitySpace_singleton` and `associativityKernel_singleton`: over a single
  parameter `τ` the rigid pairs are the solutions on the sphere `S_τ`, and the coefficients are
  their numbers.
* `finite_setOf_nonempty_rigidCappedAssociativitySpace_and_le_hamiltonianAction`: only finitely many
  capped outputs of action at least a given level have a rigid pair.
* `associativityKernel_vadd`: the recapping law of the coefficients, and
  `associativityKernel_vadd_left`, `associativityKernel_vadd_middle` and
  `associativityKernel_vadd_right` for one input at a time.
* `associativityKernel_mem_novikovModule`: the value on three capped orbits is a completed
  combination.
* `associativityOperator_apply_val`: the coefficients of the image of a chain, and
  `associativityOperator_tensor_apply_val` those of `h(a ⊗ b ⊗ c)`.
* `associativityOperator_mem_potentialFiltration`: the shift of the action filtration.
* `associativityOperator_mem_gradeBy`: the operator has degree `-d`, and
  `associativityOperator_tensor_mem_gradeBy` its case for `h(a ⊗ b ⊗ c)`.
* `continuous_associativityOperator`: continuity.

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

section Kernel

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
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

/-- **The three capped input orbits as a family.** The capped orbits `q = ((p₀, p₁), p₂)` of `H₀`,
`H₁` and `H₂` as a family over the three inputs, the form in which
`TauCeti.SmoothTwoForm.associativityCount` takes them. -/
def associativityInputs (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)
  | 0 => q.1.1
  | 1 => q.1.2
  | 2 => q.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The first of the three capped orbits, as a member of the family. -/
@[simp]
theorem associativityInputs_zero (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    associativityInputs q 0 = q.1.1 :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The second of the three capped orbits, as a member of the family. -/
@[simp]
theorem associativityInputs_one (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    associativityInputs q 1 = q.1.2 :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The third of the three capped orbits, as a member of the family. -/
@[simp]
theorem associativityInputs_two (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    associativityInputs q 2 = q.2 :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Every family of three capped orbits is the family of its members. -/
@[simp]
theorem associativityInputs_eta
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)) :
    associativityInputs ((p 0, p 1), p 2) = p := by
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Replacing the first member of the family of the three capped orbits replaces the first input. -/
@[simp]
theorem update_associativityInputs_zero
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 0 t)) :
    update (associativityInputs q) 0 r = associativityInputs ((r, q.1.2), q.2) := by
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Replacing the second member of the family of the three capped orbits replaces the second
input. -/
@[simp]
theorem update_associativityInputs_one
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 1 t)) :
    update (associativityInputs q) 1 r = associativityInputs ((q.1.1, r), q.2) := by
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Replacing the third member of the family of the three capped orbits replaces the third input. -/
@[simp]
theorem update_associativityInputs_two
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (r : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 2 t)) :
    update (associativityInputs q) 2 r = associativityInputs (q.1, r) := by
  funext i
  fin_cases i <;> rfl

/-- The **rigid pairs of the associativity family with given capped orbits**, over a set `Q` of
parameters of dimension `d`: the pairs `(τ, u)` of a parameter `τ ∈ Q` and a Floer solution `u` on
`S_τ` of index `-d` with the orbits of the capped orbits `p i` at the inputs and of `p'` at the
output, for which the cap of `p'` is glued from those of the `p i` along `u`, so that the class of
`u` relative to the four caps is zero. -/
def rigidCappedAssociativitySpace
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    Set (Σ τ : ℝ,
      C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M)) :=
  rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (p i).1) (fun i ↦ (p i).2)
    p'.2 0

/-- The defining equation of `TauCeti.SmoothTwoForm.rigidCappedAssociativitySpace`: the rigid pairs
of class `0` relative to the caps of the `p i` and of `p'`. -/
theorem rigidCappedAssociativitySpace_def
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p' =
      rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (p i).1)
        (fun i ↦ (p i).2) p'.2 0 :=
  (rfl)

/-- **The rigid pairs with given capped orbits over a single parameter.** The rigid pairs over `{τ}`
are the pairs of `τ` and a map `S_τ → M` which is the restriction of a Floer solution for `K_τ` and
`J_τ` of index `-d` and of class `0` relative to the caps of the `p i` and of `p'`. -/
theorem rigidCappedAssociativitySpace_singleton (τ : ℝ)
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    rigidCappedAssociativitySpace hL hσ hc hHs hHouts d {τ} K J p p' =
      Sigma.mk τ '' {f :
          C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M) |
        ∃ (u : ℝ × ℝ → M)
          (hu : IsFloerPuncturedSphere σ
            (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
            (fun i ↦ (p i).1.val) p'.1.val u),
          hu.associativityIndex hL hσ hc hHs hHouts (fun i ↦ (p i).2) p'.2 = -d ∧
            hu.associativityClass hL (fun i ↦ (p i).2) p'.2 = 0 ∧ ∀ z, f z = u z} := by
  rw [rigidCappedAssociativitySpace_def, rigidAssociativitySpace_singleton]

/-- **The coefficients of the associativity operator.** The coefficient of the capped orbit `p'` of
`Hout` at the capped orbits `q = ((p₀, p₁), p₂)` of `H₀`, `H₁` and `H₂` is the number modulo two of
the rigid pairs `(τ, u)` of the associativity family over the set `Q` of parameters of dimension `d`
with these orbits whose class relative to the four caps is zero, that is, for which the cap of `p'`
is glued from those of the inputs along `u`
(`TauCeti.SmoothTwoForm.rigidCappedAssociativitySpace`). The number is read as `0` if there are
infinitely many such pairs, as in `TauCeti.SmoothTwoForm.associativityCount`. -/
def associativityKernel (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) : ZMod 2 :=
  associativityCount hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (associativityInputs q i).1)
    (fun i ↦ (associativityInputs q i).2) p'.2 0

/-- The coefficients of the associativity operator at arbitrary capped orbits `q` and `p'` are the
counts of `TauCeti.SmoothTwoForm.associativityCount` in the class `0`, modulo two, at the family
`TauCeti.SmoothTwoForm.associativityInputs` of the three inputs. -/
theorem associativityKernel_def
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    associativityKernel hL hσ hc hHs hHouts d Q K J q p' =
      associativityCount hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (associativityInputs q i).1)
        (fun i ↦ (associativityInputs q i).2) p'.2 0 :=
  (rfl)

/-- The coefficient of the associativity operator at the capped orbits `q` and `p'` is the number
modulo two of the rigid pairs with these capped orbits, read as `0` if there are infinitely many. -/
theorem associativityKernel_eq_ncard
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    associativityKernel hL hσ hc hHs hHouts d Q K J q p' =
      (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (associativityInputs q)
        p').ncard := by
  rw [associativityKernel_def, associativityCount_def, rigidCappedAssociativitySpace_def]

/-- **The coefficients over a single parameter.** The coefficient of the associativity operator over
`{τ}` at the capped orbits `q` and `p'` is the number modulo two of the maps `S_τ → M` which are
restrictions of Floer solutions for `K_τ` and `J_τ` of index `-d` and of class `0` relative to the
caps, read as `0` if there are infinitely many. In particular it depends only on the data on the
sphere `S_τ`. -/
theorem associativityKernel_singleton (τ : ℝ)
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    associativityKernel hL hσ hc hHs hHouts d {τ} K J q p' =
      {f : C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M) |
        ∃ (u : ℝ × ℝ → M)
          (hu : IsFloerPuncturedSphere σ
            (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
            (fun i ↦ (associativityInputs q i).1.val) p'.1.val u),
          hu.associativityIndex hL hσ hc hHs hHouts (fun i ↦ (associativityInputs q i).2) p'.2 =
              -d ∧
            hu.associativityClass hL (fun i ↦ (associativityInputs q i).2) p'.2 = 0 ∧
              ∀ z, f z = u z}.ncard := by
  rw [associativityKernel_def, associativityCount_singleton]

/-- The coefficients of the associativity operator at orbits `x i` and `y` with cap classes `κ i`
and `κ'` are the counts of `TauCeti.SmoothTwoForm.associativityCount` in the class `0`, modulo
two. -/
theorem associativityKernel_mk
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts d Q K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩) ⟨y, κ'⟩ =
      associativityCount hL hσ hc hHs hHouts d Q K J κ κ' 0 := by
  have h : associativityInputs ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩) = fun i ↦ ⟨x i, κ i⟩ := by
    funext i
    fin_cases i <;> rfl
  have key (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
      (hp : p = fun i ↦ ⟨x i, κ i⟩) :
      associativityCount hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (p i).1) (fun i ↦ (p i).2) κ' 0 =
        associativityCount hL hσ hc hHs hHouts d Q K J κ κ' 0 := by
    subst hp
    rfl
  exact congrArg Nat.cast (key _ h)

variable {hL hσ hc hHs hHouts d Q K J}

/-- A pair `(τ, f)` of a parameter and a map `S_τ → M` is a rigid pair with the capped orbits `p i`
at the inputs and `p'` at the output exactly when `τ ∈ Q` and `f` is the restriction of a Floer
solution `u` on `S_τ` with these orbits, of index `-d` and of class `0` relative to their caps. -/
@[simp]
theorem mem_rigidCappedAssociativitySpace
    {p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)}
    {f : Σ τ : ℝ,
      C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M)} :
    f ∈ rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p' ↔
      f.1 ∈ Q ∧ ∃ (u : ℝ × ℝ → M)
        (hu : IsFloerPuncturedSphere σ
          (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) f.1)
          (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) f.1) (K f.1) (J f.1)
          (fun i ↦ (p i).1.val) p'.1.val u),
        hu.associativityIndex hL hσ hc hHs hHouts (fun i ↦ (p i).2) p'.2 = -d ∧
          hu.associativityClass hL (fun i ↦ (p i).2) p'.2 = 0 ∧ ∀ z, f.2 z = u z := by
  rw [rigidCappedAssociativitySpace_def, mem_rigidAssociativitySpace]

/-- If a coefficient of the associativity operator is nonzero, there is a rigid pair with the four
capped orbits. -/
theorem nonempty_rigidCappedAssociativitySpace_of_associativityKernel_ne_zero
    {q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)}
    (h : associativityKernel hL hσ hc hHs hHouts d Q K J q p' ≠ 0) :
    (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (associativityInputs q)
      p').Nonempty :=
  nonempty_of_ncard_ne_zero fun h₀ ↦ h (by rw [associativityKernel_eq_ncard, h₀, Nat.cast_zero])

/-- **The degree of a rigid pair.** If there is a rigid pair over a set of parameters of dimension
`d` with the capped orbits `p i` at the inputs and `p'` at the output, then
`μ(p') = ∑ i, μ(p i) - 2n + d`, where `2n` is the dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace
    {p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)}
    (h : (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p').Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
      ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) (p i) - Module.finrank ℝ E + d := by
  rw [rigidCappedAssociativitySpace_def] at h
  simpa using hamiltonianGrading_eq_of_nonempty_rigidAssociativitySpace h

/-- **The degree of the coefficients.** If the coefficient of `p'` at `((p₀, p₁), p₂)` is nonzero,
then `μ(p') = μ(p₀) + μ(p₁) + μ(p₂) - 2n + d`, where `2n` is the dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_associativityKernel_ne_zero
    {q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)}
    (h : associativityKernel hL hσ hc hHs hHouts d Q K J q p' ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
      CappedOrbit.hamiltonianGrading hσ hc (hHs 0) q.1.1 +
        CappedOrbit.hamiltonianGrading hσ hc (hHs 1) q.1.2 +
        CappedOrbit.hamiltonianGrading hσ hc (hHs 2) q.2 - Module.finrank ℝ E + d := by
  simpa [Fin.sum_univ_three] using hamiltonianGrading_eq_of_nonempty_rigidCappedAssociativitySpace
    (nonempty_rigidCappedAssociativitySpace_of_associativityKernel_ne_zero h)

section Recapping

variable [PathConnectedSpace M]

variable (hL hσ hc hHs hHouts d Q K J)

/-- **The recapping law of the rigid spaces.** Recapping the inputs by classes `B i`, and the output
by their sum, does not change the rigid pairs. -/
@[simp]
theorem rigidCappedAssociativitySpace_vadd (B : Fin 3 → SphericalPeriodGroup a ch)
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (fun i ↦ ⟨x i, B i +ᵥ κ i⟩)
        ⟨y, (∑ i, B i) +ᵥ κ'⟩ =
      rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J (fun i ↦ ⟨x i, κ i⟩) ⟨y, κ'⟩ := by
  rw [rigidCappedAssociativitySpace_def, rigidCappedAssociativitySpace_def,
    rigidAssociativitySpace_vadd, zero_add, sub_self]

/-- **The rigid spaces at a recapped output.** The rigid pairs with the capped orbits `p i` whose
output is recapped by `B` are those of class `-B` relative to the original caps. -/
theorem rigidCappedAssociativitySpace_vadd_out
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ' : OrbitCapClass a ch y) (B : SphericalPeriodGroup a ch) :
    rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p ⟨y, B +ᵥ κ'⟩ =
      rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J (x := fun i ↦ (p i).1)
        (fun i ↦ (p i).2) κ' (-B) := by
  have h := rigidAssociativitySpace_vadd hL hσ hc hHs hHouts d Q K J (fun i ↦ (p i).2) κ' 0 0 B
  rw [rigidCappedAssociativitySpace_def]
  simpa using h

/-- **The recapping law of the coefficients.** Recapping the inputs by classes `B i`, and the output
by their sum, does not change the coefficients of the associativity operator. -/
theorem associativityKernel_vadd (B : Fin 3 → SphericalPeriodGroup a ch)
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts d Q K J
        ((⟨x 0, B 0 +ᵥ κ 0⟩, ⟨x 1, B 1 +ᵥ κ 1⟩), ⟨x 2, B 2 +ᵥ κ 2⟩) ⟨y, (∑ i, B i) +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts d Q K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩)
        ⟨y, κ'⟩ := by
  rw [associativityKernel_mk hL hσ hc hHs hHouts d Q K J (fun i ↦ B i +ᵥ κ i),
    associativityKernel_mk, associativityCount_vadd, zero_add, sub_self]

/-- **Recapping the first input.** Recapping the first input and the output by the same class `B`
does not change the coefficients of the associativity operator. -/
@[simp]
theorem associativityKernel_vadd_left (B : SphericalPeriodGroup a ch)
    {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H 0 t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ₀ : OrbitCapClass a ch x₀) (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 1 t))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 2 t)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts d Q K J ((⟨x₀, B +ᵥ κ₀⟩, p₁), p₂) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts d Q K J ((⟨x₀, κ₀⟩, p₁), p₂) ⟨y, κ'⟩ := by
  obtain ⟨x₁, κ₁⟩ := p₁
  obtain ⟨x₂, κ₂⟩ := p₂
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₁ = κ₁ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₂ = κ₂ := zero_vadd _ _
  have hB : ∑ i, ![B, 0, 0] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts d Q K J
        ((⟨x₀, B +ᵥ κ₀⟩, ⟨x₁, (0 : SphericalPeriodGroup a ch) +ᵥ κ₁⟩),
          ⟨x₂, (0 : SphericalPeriodGroup a ch) +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![B, 0, 0] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts d Q K J ![B, 0, 0]
      (fun i ↦ (associativityInputs ((⟨x₀, κ₀⟩, ⟨x₁, κ₁⟩), ⟨x₂, κ₂⟩) i).2) κ'

/-- **Recapping the second input.** Recapping the second input and the output by the same class `B`
does not change the coefficients of the associativity operator. -/
@[simp]
theorem associativityKernel_vadd_middle (B : SphericalPeriodGroup a ch)
    {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H 1 t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 0 t)) (κ₁ : OrbitCapClass a ch x₁)
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 2 t)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts d Q K J ((p₀, ⟨x₁, B +ᵥ κ₁⟩), p₂) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts d Q K J ((p₀, ⟨x₁, κ₁⟩), p₂) ⟨y, κ'⟩ := by
  obtain ⟨x₀, κ₀⟩ := p₀
  obtain ⟨x₂, κ₂⟩ := p₂
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₀ = κ₀ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₂ = κ₂ := zero_vadd _ _
  have hB : ∑ i, ![0, B, 0] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts d Q K J
        ((⟨x₀, (0 : SphericalPeriodGroup a ch) +ᵥ κ₀⟩, ⟨x₁, B +ᵥ κ₁⟩),
          ⟨x₂, (0 : SphericalPeriodGroup a ch) +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![0, B, 0] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts d Q K J ![0, B, 0]
      (fun i ↦ (associativityInputs ((⟨x₀, κ₀⟩, ⟨x₁, κ₁⟩), ⟨x₂, κ₂⟩) i).2) κ'

/-- **Recapping the third input.** Recapping the third input and the output by the same class `B`
does not change the coefficients of the associativity operator. -/
@[simp]
theorem associativityKernel_vadd_right (B : SphericalPeriodGroup a ch)
    {x₂ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H 2 t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 0 t))
    (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 1 t)) (κ₂ : OrbitCapClass a ch x₂)
    (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts d Q K J ((p₀, p₁), ⟨x₂, B +ᵥ κ₂⟩) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts d Q K J ((p₀, p₁), ⟨x₂, κ₂⟩) ⟨y, κ'⟩ := by
  obtain ⟨x₀, κ₀⟩ := p₀
  obtain ⟨x₁, κ₁⟩ := p₁
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₀ = κ₀ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₁ = κ₁ := zero_vadd _ _
  have hB : ∑ i, ![0, 0, B] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts d Q K J
        ((⟨x₀, (0 : SphericalPeriodGroup a ch) +ᵥ κ₀⟩,
          ⟨x₁, (0 : SphericalPeriodGroup a ch) +ᵥ κ₁⟩), ⟨x₂, B +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![0, 0, B] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts d Q K J ![0, 0, B]
      (fun i ↦ (associativityInputs ((⟨x₀, κ₀⟩, ⟨x₁, κ₁⟩), ⟨x₂, κ₂⟩) i).2) κ'

/-- **The coefficients at a recapped output.** Relative to reference caps `κ i` and `κ'`, the
coefficient of the output recapped by `B` is the count of rigid pairs in the class `-B`. -/
theorem associativityKernel_vadd_out
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y)
    (B : SphericalPeriodGroup a ch) :
    associativityKernel hL hσ hc hHs hHouts d Q K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩)
        ⟨y, B +ᵥ κ'⟩ =
      associativityCount hL hσ hc hHs hHouts d Q K J κ κ' (-B) := by
  have h := associativityCount_vadd hL hσ hc hHs hHouts d Q K J κ κ' 0 0 B
  rw [associativityKernel_mk]
  simpa using congrArg (Nat.cast : ℕ → ZMod 2) h

end Recapping

section Action

variable (hL hσ hc hHs hHouts) {P : Set ℝ} (hQ : Q ⊆ P) {T₀ : ℝ}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hKin : ∀ τ ∈ P, ∀ i z x v, T₀ ≤ z.re →
    K τ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
        (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
  (hKout : ∀ τ ∈ P, ∀ z x v, z.re ≤ -T₀ →
    K τ (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
  (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1)
  (hJt : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
    (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J τ z x))
  (hJin : ∀ τ ∈ P, ∀ i s t x, T₀ ≤ s →
    J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
        (s, t)) x = Jin i t x)
  (hJout : ∀ τ ∈ P, ∀ s t x, T₀ ≤ s → J τ (endChart inf (-s, t)) x = Jout t x)

include hQ ha hKin hKout hH hHout hJt hJin hJout

/-- **The action of the output of a rigid pair.** Suppose that for `τ` in the subset `Q` of `P` the
integrated curvature of `K_τ` along every map `S_τ → M` is at least `-C`. If there is a rigid pair
over `Q` with the capped orbits `p i` at the inputs and `p'` at the output, then
`A(p') ≤ ∑ i, A(p i) + C`. The data need to be smooth only for each fixed `τ ∈ P`. -/
theorem hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace
    (hK : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K τ (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ τ ∈ P, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J τ))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target)) {C : ℝ}
    (hC : ∀ τ ∈ Q, ∀ u : ℝ × ℝ → M,
      ContinuousOn u (movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)) →
      -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.hamiltonianCurvature (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t))
    (h : (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p').Nonempty) :
    CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
      ∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) (p i) + C := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨hτQ, u, hu, -, huA, -⟩ := mem_rigidCappedAssociativitySpace.1 hf
  have hτ := hQ hτQ
  have := hu.hamiltonianAction_le_sum_add_area_associativityClass_add hL hσ ha (hK _ hτ)
    (hKin _ hτ) (hKout _ hτ) hH hHs hHout hHouts (hJ _ hτ) (hJt _ hτ) (hJin _ hτ) (hJout _ hτ)
    (hC _ hτQ u hu.contMDiffOn_one.continuousOn) (fun i ↦ (p i).2) p'.2
  rwa [huA, map_zero, add_zero] at this

/-- For a compact set `P` of parameters, the rigid pairs over a subset of `P` satisfy the action
bound of `TauCeti.SmoothTwoForm.hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace` for
some constant. -/
theorem exists_hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace (hP : IsCompact P)
    (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
    (hJ : ∀ τ ∈ P, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J τ))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target)) :
    ∃ C : ℝ, ∀ (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
      (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
      (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p').Nonempty →
        CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
          ∑ i, CappedOrbit.hamiltonianAction hσ ha (hHs i) (p i) + C := by
  obtain ⟨C, -, hC⟩ := exists_abs_setIntegral_hamiltonianCurvature_associativity_le
    hσ.isNondegenerate (by linarith) hP (fun τ z hz x v ↦ (hK τ z hz x v).of_le (by simp)) hKin
    hKout hH (fun i ↦ (hHs i).of_le (by simp)) hHout (hHouts.of_le (by simp))
  exact ⟨C, hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace hL hσ hc hHs hHouts hQ ha
    hKin hKout hH hHout hJt hJin hJout
    (fun τ _ z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right) hJ
    fun τ hτ u _ ↦ (abs_le.1 (hC τ (hQ hτ) u)).1⟩

/-- **The action bound of the coefficients.** Suppose that for `τ ∈ Q` the integrated curvature of
`K_τ` along every map `S_τ → M` is at least `-C`. If the coefficient of `p'` at `((p₀, p₁), p₂)` is
nonzero, then `A(p') ≤ A(p₀) + A(p₁) + A(p₂) + C`. The data need to be smooth only for each fixed
`τ ∈ P`. -/
theorem hamiltonianAction_le_of_associativityKernel_ne_zero
    (hK : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K τ (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ τ ∈ P, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J τ))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target)) {C : ℝ}
    (hC : ∀ τ ∈ Q, ∀ u : ℝ × ℝ → M,
      ContinuousOn u (movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)) →
      -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.hamiltonianCurvature (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t))
    (h : associativityKernel hL hσ hc hHs hHouts d Q K J q p' ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
        CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
        CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C := by
  simpa [Fin.sum_univ_three] using hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace
    hL hσ hc hHs hHouts hQ ha hKin hKout hH hHout hJt hJin hJout hK hJ hC _ _
    (nonempty_rigidCappedAssociativitySpace_of_associativityKernel_ne_zero h)

/-- For a compact set `P` of parameters, the coefficients of the associativity operator satisfy the
action bound of `TauCeti.SmoothTwoForm.hamiltonianAction_le_of_associativityKernel_ne_zero` for some
constant. -/
theorem exists_hamiltonianAction_le_of_associativityKernel_ne_zero (hP : IsCompact P)
    (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
    (hJ : ∀ τ ∈ P, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (J τ))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ) ×ˢ
        (extChartAt I α).target)) :
    ∃ C : ℝ, ∀ (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
      (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)),
      associativityKernel hL hσ hc hHs hHouts d Q K J q p' ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C := by
  obtain ⟨C, hC⟩ := exists_hamiltonianAction_le_of_nonempty_rigidCappedAssociativitySpace
    (d := d) hL hσ hc hHs hHouts hQ ha hKin hKout hH hHout hJt hJin hJout hP hK hJ
  refine ⟨C, fun q p' h ↦ ?_⟩
  simpa [Fin.sum_univ_three] using
    hC _ _ (nonempty_rigidCappedAssociativitySpace_of_associativityKernel_ne_zero h)

end Action

end Kernel

section Operator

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
  {L T₀ : ℝ} {P Q : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ} {H : Fin 3 → ℝ → M → ℝ}
  {Hout : ℝ → M → ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hL : 4 < L) (hσ : σ.IsSymplectic)
  (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (d : ℕ) (hP : IsCompact P) (hQ : Q ⊆ P)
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
  (hnd : ∀ i, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) (p 0))
  (hndout : ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (p 0))

include ha hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout hnd hndout

/-- **Finitely many outputs above every action level.** For capped input orbits `p i` and every `T`,
only finitely many capped output orbits of action at least `T` have a rigid pair over `Q`, whether
or not the rigid pairs are finite in number. -/
theorem finite_setOf_nonempty_rigidCappedAssociativitySpace_and_le_hamiltonianAction
    (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t)) (T : ℝ) :
    {p' | (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p').Nonempty ∧
      T ≤ CappedOrbit.hamiltonianAction hσ ha hHouts p'}.Finite := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hHouts.of_le (by simp)) fun γ hγ ↦
        hndout γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  -- Fix a reference cap `k y` of every output orbit `y`.
  let k (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1) :
    OrbitCapClass a ch y := Classical.arbitrary _
  -- It suffices to bound the recappings of each output orbit by their period.
  refine (forall_finite_ge_iff_forall_finite_vadd_lt
    (CappedOrbit.hamiltonianAction_vadd_eq_sub (c := ch) hσ ha hHouts) k
    {p' | (rigidCappedAssociativitySpace hL hσ hc hHs hHouts d Q K J p p').Nonempty}).2
      (fun y C ↦ ?_) T
  -- The solutions with the output recapped by `B` have class `-B`.
  refine ((finite_setOf_associativityClass_eq_and_area_lt hL hP hK hKin hKout hH hHs hHout hHouts hJ
    hJin hJout hnd hndout hσ hJt ha (fun i ↦ (p i).2) (k y) C).image Neg.neg).subset
      fun B ⟨⟨f, hf⟩, hC⟩ ↦ ⟨-B, ⟨?_, ?_⟩, neg_neg B⟩
  · rw [rigidCappedAssociativitySpace_vadd_out] at hf
    obtain ⟨hτ, u, hu, -, huB, -⟩ := mem_rigidAssociativitySpace.1 hf
    exact ⟨f.1, hQ hτ, u, hu, huB⟩
  · simpa using hC

/-- **The value on three capped orbits is a completed combination.** For capped input orbits
`q = ((p₀, p₁), p₂)` and every `T`, only finitely many capped output orbits of action at least `T`
have a nonzero coefficient. -/
theorem associativityKernel_mem_novikovModule
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    associativityKernel hL hσ hc hHs hHouts d Q K J q ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts) :=
  mem_iff_finite_ge.2 fun T ↦
    (finite_setOf_nonempty_rigidCappedAssociativitySpace_and_le_hamiltonianAction hL hσ ha hc hHs
      hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout hnd hndout (associativityInputs q)
      T).subset fun _ ⟨h, hT⟩ ↦
        ⟨nonempty_rigidCappedAssociativitySpace_of_associativityKernel_ne_zero h, hT⟩

/-- **The mod-two associativity operator** of completed Floer chains in a closed connected
symplectic manifold: the linear map on the completed triple tensor product whose coefficients
(`TauCeti.SmoothTwoForm.associativityKernel`) are the numbers modulo two of the rigid pairs of a
parameter `τ ∈ Q` and a Floer solution of index `-d` on the sphere of the member `(L, τ)` of the
associativity family, along which the cap of the output is glued from those of the inputs. Here `Q`
is a subset, thought of as `d`-dimensional, of a compact set `P` over which the data are cylindrical
on the ends. A coefficient is read as `0` if there are infinitely many such pairs, so the operator
counts pairs only where they are finite in number.

For `d = 0` and `Q = {τ}` it is the operation counted on the sphere of the member `(L, τ)`. For
`d = 1` and `Q = [τ₀, τ₁]` it is a candidate for a homotopy between the operations at `τ₀` and at
`τ₁`; the chain homotopy equation is not proved here. -/
def associativityOperator :
    NovikovModule (ZMod 2) (fun q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)) ↦
        CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2) →ₗ[ZMod 2]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts) :=
  kernelMap (exists_hamiltonianAction_le_of_associativityKernel_ne_zero hL hσ hc hHs hHouts hQ ha
      hKin hKout hH hHout hJt hJin hJout hP hK fun _ _ α ↦
        contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩).choose_spec
    (associativityKernel_mem_novikovModule hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ
      hJt hJin hJout hnd hndout)

/-- The associativity operator is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its
coefficients, for any constant `C` in the action bound. -/
theorem associativityOperator_eq_kernelMap {C : ℝ}
    (hn : ∀ (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) p',
      associativityKernel hL hσ hc hHs hHouts d Q K J q p' ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C) :
    associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout =
      kernelMap hn (associativityKernel_mem_novikovModule hL hσ ha hc hHs hHouts d hP hQ hK hKin
        hKout hH hHout hJ hJt hJin hJout hnd hndout) := by
  ext f p'
  rw [associativityOperator, kernelMap_apply_val, kernelMap_apply_val]

/-- **The coefficients of the image of a chain.** The coefficient of the capped orbit `p'` in the
image of a chain `f` of the completed triple tensor product. The sum has finitely many nonzero
terms. -/
@[simp]
theorem associativityOperator_apply_val
    (f : NovikovModule (ZMod 2)
      (fun q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
        CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
        CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)) ↦
        CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout f).val p' =
      ∑ᶠ q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)),
        f.val q * associativityKernel hL hσ hc hHs hHouts d Q K J q p' := by
  rw [associativityOperator, kernelMap_apply_val]

/-- **The coefficients of the associativity operator.** The coefficient of the capped orbit `p'` in
`h(a ⊗ b ⊗ c)`. The sum has finitely many nonzero terms. -/
theorem associativityOperator_tensor_apply_val
    (f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0)))
    (f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1)))
    (f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout (tensor (tensor f₀ f₁) f₂)).val p' =
      ∑ᶠ q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)),
        f₀.val q.1.1 * f₁.val q.1.2 * f₂.val q.2 *
          associativityKernel hL hσ hc hHs hHouts d Q K J q p' := by
  rw [associativityOperator_apply_val]
  simp only [tensor_apply_val]

/-- **The value on three capped orbits.** The associativity operator sends the capped orbits
`((p₀, p₁), p₂)`, as a chain, to the chain with their coefficients
`TauCeti.SmoothTwoForm.associativityKernel`. -/
@[simp]
theorem associativityOperator_ofFinsupp_single_val
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout (ofFinsupp _ (Finsupp.single q 1))).val =
      associativityKernel hL hσ hc hHs hHouts d Q K J q := by
  rw [associativityOperator, kernelMap_ofFinsupp_single_val]

/-- **The associativity operator shifts the action filtration.** Suppose that for `τ ∈ Q` the
integrated curvature of `K_τ` along every map `S_τ → M` is at least `-C`. Then the operator raises
the action level of every chain by at most `C`. -/
theorem associativityOperator_mem_potentialFiltration {C : ℝ}
    (hC : ∀ τ ∈ Q, ∀ u : ℝ × ℝ → M,
      ContinuousOn u (movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)) →
      -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.hamiltonianCurvature (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) z (u z)) {D : ℝ}
    {f : NovikovModule (ZMod 2)
      (fun q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)) ↦
        CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2)}
    (hf : f ∈ potentialFiltration (ZMod 2) _ D) :
    associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout f ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)
        (D + C) := by
  rw [associativityOperator_eq_kernelMap hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ
    hJt hJin hJout hnd hndout (hamiltonianAction_le_of_associativityKernel_ne_zero hL hσ hc hHs
      hHouts hQ ha hKin hKout hH hHout hJt hJin hJout
      (fun τ _ z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right)
      (fun _ _ α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩)
      hC)]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The associativity operator has degree `-d`.** Let the capped orbits be graded by the cochain
degree `n - μ`, where `2n` is the dimension of the manifold, and the triples of capped orbits by the
sum of the three degrees. The operator sends chains of degree `k` to chains of degree `k - d`. -/
theorem associativityOperator_mem_gradeBy {k : ℤ}
    {f : NovikovModule (ZMod 2)
      (fun q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)) ↦
        CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2)}
    (hf : f ∈ gradeBy (ZMod 2) _
      (fun q ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 0) q.1.1 +
        ((Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 1) q.1.2) +
        ((Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 2) q.2)) k) :
    associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout f ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hHouts p)
        (k - d) := by
  rw [associativityOperator, sub_eq_add_neg]
  refine kernelMap_mem_gradeBy _ _ (fun q p' h ↦ ?_) hf
  have hn : 2 * (Module.finrank ℝ E / 2) = Module.finrank ℝ E :=
    Nat.two_mul_div_two_of_even
      (hσ.isNondegenerate.symplecticFormAt (p'.1.val 0)).even_finrank
  rw [hamiltonianGrading_eq_of_associativityKernel_ne_zero h]
  lia

/-- **The degree of `h(a ⊗ b ⊗ c)`.** Let the capped orbits be graded by the cochain degree `n - μ`,
where `2n` is the dimension of the manifold. For chains `a`, `b` and `c` of degrees `i`, `j` and
`l`, the chain `h(a ⊗ b ⊗ c)` has degree `i + j + l - d`. -/
theorem associativityOperator_tensor_mem_gradeBy {i j l : ℤ}
    {f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0))}
    {f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1))}
    {f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))}
    (hf₀ : f₀ ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 0) p) i)
    (hf₁ : f₁ ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 1) p) j)
    (hf₂ : f₂ ∈ gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2))
      (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc (hHs 2) p) l) :
    associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt hJin hJout
        hnd hndout (tensor (tensor f₀ f₁) f₂) ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hHouts p)
        (i + j + l - d) :=
  associativityOperator_mem_gradeBy hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt
    hJin hJout hnd hndout (tensor_mem_gradeBy (tensor_mem_gradeBy hf₀ hf₁) hf₂)

/-- The associativity operator is continuous for the topologies given by the action
filtrations. -/
theorem continuous_associativityOperator :
    Continuous (associativityOperator hL hσ ha hc hHs hHouts d hP hQ hK hKin hKout hH hHout hJ hJt
      hJin hJout hnd hndout) :=
  continuous_kernelMap _ _

end Operator

end TauCeti.SmoothTwoForm
