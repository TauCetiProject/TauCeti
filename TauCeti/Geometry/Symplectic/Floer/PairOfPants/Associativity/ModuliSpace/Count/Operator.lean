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
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The mod-two associativity operator in a closed symplectic manifold

Let `(M, σ)` be a closed connected symplectic manifold of dimension `2n`. Fix a neck length `L > 4`
and a compact set `P` of parameters, and let `K_τ` and `J_τ` be Floer data on the spheres `S_τ` with
three moving input ends of the members `(L, τ)` of the associativity family, smooth jointly in `τ`,
which for `τ ∈ P` are `H_i(t) dt`, `Jin i t` and `Hout(t) dt`, `Jout t` far out on the ends, with
`J_τ` tamed by `σ` and nondegenerate one-periodic orbits of the `H_i` and of `Hout`. This file
defines the operator

`h(a ⊗ b ⊗ c)(p') = ∑ a(p₀) b(p₁) c(p₂) #{(τ, u)}`

on completed Floer chains modulo two, where `(τ, u)` runs over the rigid pairs of a parameter
`τ ∈ P` and a Floer solution `u` on `S_τ` with input orbits `p₀`, `p₁`, `p₂` and output orbit `p'`
for which the cap of `p'` is glued from those of the inputs along `u`. The numbers are the counts of
`TauCeti.SmoothTwoForm.associativityCount` in the class `0`, read modulo two.

For `P = [-1, 2]` and regular data which for `τ ≤ -1` and `τ ≥ 2` are the plumbed data of
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)`, as `TauCeti.Floer.associativityPerturbation` is, this is the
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
* **It has degree `-1`** for the cochain degree `n - μ`, and it raises the action by at most `C`.

The coefficients are numbers of pairs when these are finite in number. A coefficient for which there
are infinitely many pairs is `0` by convention, and then the operator has no geometric meaning. The
construction itself does not need the finiteness. The chain homotopy equation between the two
plumbed operations at the neck length `L`, which for regular data comes from the boundary of the
one-dimensional spaces of pairs, is not proved here.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `associativityInputs`: three capped input orbits as a family over the inputs.
* `associativityKernel`: the coefficient of a capped output orbit at three capped input orbits.
* `associativityOperator`: the operator on the completed triple tensor product.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `associativityKernel_def`: the coefficients as counts of rigid pairs.
* `associativityKernel_vadd`: the recapping law of the coefficients, and
  `associativityKernel_vadd_left`, `associativityKernel_vadd_middle` and
  `associativityKernel_vadd_right` for one input at a time.
* `associativityKernel_mem_novikovModule`: the value on three capped orbits is a completed
  combination.
* `associativityOperator_apply_val`: the coefficients of the image of a chain, and
  `associativityOperator_tensor_apply_val` those of `h(a ⊗ b ⊗ c)`.
* `associativityOperator_mem_potentialFiltration`: the shift of the action filtration.
* `associativityOperator_tensor_mem_gradeBy`: the operator has degree `-1`.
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
  (P : Set ℝ) (K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ)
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

/-- **The coefficients of the associativity operator.** The coefficient of the capped orbit `p'` of
`Hout` at the capped orbits `q = ((p₀, p₁), p₂)` of `H₀`, `H₁` and `H₂` is the number modulo two of
the rigid pairs `(τ, u)` of the associativity family with `τ ∈ P` and with these orbits whose class
relative to the four caps is zero, that is, for which the cap of `p'` is glued from those of the
inputs along `u`. The number is read as `0` if there are infinitely many such pairs, as in
`TauCeti.SmoothTwoForm.associativityCount`. -/
def associativityKernel (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) : ZMod 2 :=
  associativityCount hL hσ hc hHs hHouts P K J (x := fun i ↦ (associativityInputs q i).1)
    (fun i ↦ (associativityInputs q i).2) p'.2 0

/-- The coefficients of the associativity operator at arbitrary capped orbits `q` and `p'` are the
counts of `TauCeti.SmoothTwoForm.associativityCount` in the class `0`, modulo two, at the family
`TauCeti.SmoothTwoForm.associativityInputs` of the three inputs. -/
theorem associativityKernel_def
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    associativityKernel hL hσ hc hHs hHouts P K J q p' =
      associativityCount hL hσ hc hHs hHouts P K J (x := fun i ↦ (associativityInputs q i).1)
        (fun i ↦ (associativityInputs q i).2) p'.2 0 :=
  (rfl)

/-- The coefficients of the associativity operator at orbits `x i` and `y` with cap classes `κ i`
and `κ'` are the counts of `TauCeti.SmoothTwoForm.associativityCount` in the class `0`, modulo
two. -/
theorem associativityKernel_mk
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts P K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩) ⟨y, κ'⟩ =
      associativityCount hL hσ hc hHs hHouts P K J κ κ' 0 := by
  have h : associativityInputs ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩) = fun i ↦ ⟨x i, κ i⟩ := by
    funext i
    fin_cases i <;> rfl
  have key (p : ∀ i, CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H i t))
      (hp : p = fun i ↦ ⟨x i, κ i⟩) :
      associativityCount hL hσ hc hHs hHouts P K J (x := fun i ↦ (p i).1) (fun i ↦ (p i).2) κ' 0 =
        associativityCount hL hσ hc hHs hHouts P K J κ κ' 0 := by
    subst hp
    rfl
  exact congrArg Nat.cast (key _ h)

variable {hL hσ hc hHs hHouts P K J}

/-- If a coefficient of the associativity operator is nonzero, there is a rigid pair with the four
orbits, of class `0` relative to the four caps. -/
theorem nonempty_rigidAssociativitySpace_of_associativityKernel_ne_zero
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    {κ : ∀ i, OrbitCapClass a ch (x i)} {κ' : OrbitCapClass a ch y}
    (h : associativityKernel hL hσ hc hHs hHouts P K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩)
      ⟨y, κ'⟩ ≠ 0) :
    (rigidAssociativitySpace hL hσ hc hHs hHouts P K J κ κ' 0).Nonempty := by
  rw [associativityKernel_mk] at h
  exact nonempty_rigidAssociativitySpace_of_associativityCount_ne_zero fun h₀ ↦ h (by simp [h₀])

/-- **The degree of the coefficients.** If the coefficient of `p'` at `((p₀, p₁), p₂)` is nonzero,
then `μ(p') = μ(p₀) + μ(p₁) + μ(p₂) - 2n + 1`, where `2n` is the dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_associativityKernel_ne_zero
    {q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))}
    {p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)}
    (h : associativityKernel hL hσ hc hHs hHouts P K J q p' ≠ 0) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts p' =
      CappedOrbit.hamiltonianGrading hσ hc (hHs 0) q.1.1 +
        CappedOrbit.hamiltonianGrading hσ hc (hHs 1) q.1.2 +
        CappedOrbit.hamiltonianGrading hσ hc (hHs 2) q.2 - Module.finrank ℝ E + 1 := by
  rw [associativityKernel_def] at h
  have := hamiltonianGrading_eq_of_nonempty_rigidAssociativitySpace
    (nonempty_rigidAssociativitySpace_of_associativityCount_ne_zero
      (ne_of_apply_ne (Nat.cast : ℕ → ZMod 2) (by rwa [Nat.cast_zero])))
  simpa [Fin.sum_univ_three] using this

section Recapping

variable [PathConnectedSpace M]

variable (hL hσ hc hHs hHouts P K J)

/-- **The recapping law of the coefficients.** Recapping the inputs by classes `B i`, and the output
by their sum, does not change the coefficients of the associativity operator. -/
theorem associativityKernel_vadd (B : Fin 3 → SphericalPeriodGroup a ch)
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts P K J
        ((⟨x 0, B 0 +ᵥ κ 0⟩, ⟨x 1, B 1 +ᵥ κ 1⟩), ⟨x 2, B 2 +ᵥ κ 2⟩) ⟨y, (∑ i, B i) +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts P K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩)
        ⟨y, κ'⟩ := by
  rw [associativityKernel_mk hL hσ hc hHs hHouts P K J (fun i ↦ B i +ᵥ κ i),
    associativityKernel_mk, associativityCount_vadd, zero_add, sub_self]

/-- **Recapping the first input.** Recapping the first input and the output by the same class `B`
does not change the coefficients of the associativity operator. -/
@[simp]
theorem associativityKernel_vadd_left (B : SphericalPeriodGroup a ch)
    {x₀ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H 0 t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ₀ : OrbitCapClass a ch x₀) (p₁ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 1 t))
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 2 t)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts P K J ((⟨x₀, B +ᵥ κ₀⟩, p₁), p₂) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts P K J ((⟨x₀, κ₀⟩, p₁), p₂) ⟨y, κ'⟩ := by
  obtain ⟨x₁, κ₁⟩ := p₁
  obtain ⟨x₂, κ₂⟩ := p₂
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₁ = κ₁ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₂ = κ₂ := zero_vadd _ _
  have hB : ∑ i, ![B, 0, 0] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts P K J
        ((⟨x₀, B +ᵥ κ₀⟩, ⟨x₁, (0 : SphericalPeriodGroup a ch) +ᵥ κ₁⟩),
          ⟨x₂, (0 : SphericalPeriodGroup a ch) +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![B, 0, 0] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts P K J ![B, 0, 0]
      (fun i ↦ (associativityInputs ((⟨x₀, κ₀⟩, ⟨x₁, κ₁⟩), ⟨x₂, κ₂⟩) i).2) κ'

/-- **Recapping the second input.** Recapping the second input and the output by the same class `B`
does not change the coefficients of the associativity operator. -/
@[simp]
theorem associativityKernel_vadd_middle (B : SphericalPeriodGroup a ch)
    {x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H 1 t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (p₀ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 0 t)) (κ₁ : OrbitCapClass a ch x₁)
    (p₂ : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (H 2 t)) (κ' : OrbitCapClass a ch y) :
    associativityKernel hL hσ hc hHs hHouts P K J ((p₀, ⟨x₁, B +ᵥ κ₁⟩), p₂) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts P K J ((p₀, ⟨x₁, κ₁⟩), p₂) ⟨y, κ'⟩ := by
  obtain ⟨x₀, κ₀⟩ := p₀
  obtain ⟨x₂, κ₂⟩ := p₂
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₀ = κ₀ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₂ = κ₂ := zero_vadd _ _
  have hB : ∑ i, ![0, B, 0] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts P K J
        ((⟨x₀, (0 : SphericalPeriodGroup a ch) +ᵥ κ₀⟩, ⟨x₁, B +ᵥ κ₁⟩),
          ⟨x₂, (0 : SphericalPeriodGroup a ch) +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![0, B, 0] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts P K J ![0, B, 0]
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
    associativityKernel hL hσ hc hHs hHouts P K J ((p₀, p₁), ⟨x₂, B +ᵥ κ₂⟩) ⟨y, B +ᵥ κ'⟩ =
      associativityKernel hL hσ hc hHs hHouts P K J ((p₀, p₁), ⟨x₂, κ₂⟩) ⟨y, κ'⟩ := by
  obtain ⟨x₀, κ₀⟩ := p₀
  obtain ⟨x₁, κ₁⟩ := p₁
  -- The other two inputs are recapped by `0`.
  have h₁ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₀ = κ₀ := zero_vadd _ _
  have h₂ : (0 : SphericalPeriodGroup a ch) +ᵥ κ₁ = κ₁ := zero_vadd _ _
  have hB : ∑ i, ![0, 0, B] i = B := by simp [Fin.sum_univ_three]
  calc _ = associativityKernel hL hσ hc hHs hHouts P K J
        ((⟨x₀, (0 : SphericalPeriodGroup a ch) +ᵥ κ₀⟩,
          ⟨x₁, (0 : SphericalPeriodGroup a ch) +ᵥ κ₁⟩), ⟨x₂, B +ᵥ κ₂⟩)
        ⟨y, (∑ i, ![0, 0, B] i) +ᵥ κ'⟩ := by rw [h₁, h₂, hB]
    _ = _ := associativityKernel_vadd hL hσ hc hHs hHouts P K J ![0, 0, B]
      (fun i ↦ (associativityInputs ((⟨x₀, κ₀⟩, ⟨x₁, κ₁⟩), ⟨x₂, κ₂⟩) i).2) κ'

/-- **The coefficients at a recapped output.** Relative to reference caps `κ i` and `κ'`, the
coefficient of the output recapped by `B` is the count of rigid pairs in the class `-B`. -/
theorem associativityKernel_vadd_out
    {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
    {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y)
    (B : SphericalPeriodGroup a ch) :
    associativityKernel hL hσ hc hHs hHouts P K J ((⟨x 0, κ 0⟩, ⟨x 1, κ 1⟩), ⟨x 2, κ 2⟩)
        ⟨y, B +ᵥ κ'⟩ =
      associativityCount hL hσ hc hHs hHouts P K J κ κ' (-B) := by
  have h := associativityCount_vadd hL hσ hc hHs hHouts P K J κ κ' 0 0 B
  rw [associativityKernel_mk]
  simpa using congrArg (Nat.cast : ℕ → ZMod 2) h

end Recapping

section Action

variable (hL hσ hc hHs hHouts) {T₀ : ℝ}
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

include ha hKin hKout hH hHout hJt hJin hJout

/-- **The action bound of the coefficients.** Suppose that for `τ ∈ P` the integrated curvature of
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
    (hC : ∀ τ ∈ P, ∀ u : ℝ × ℝ → M,
      ContinuousOn u (movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)) →
      -C ≤ ∫ z in movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
        σ.hamiltonianCurvature (fun z x ↦ K τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K τ (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t))
    (h : associativityKernel hL hσ hc hHs hHouts P K J q p' ≠ 0) :
    CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
      CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
        CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
        CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C := by
  rw [associativityKernel_def] at h
  obtain ⟨f, hf⟩ := nonempty_rigidAssociativitySpace_of_associativityCount_ne_zero
    (ne_of_apply_ne (Nat.cast : ℕ → ZMod 2) (by rwa [Nat.cast_zero]))
  obtain ⟨hτ, u, hu, -, huA, -⟩ := mem_rigidAssociativitySpace.1 hf
  have := hu.hamiltonianAction_le_sum_add_area_associativityClass_add hL hσ ha (hK _ hτ)
    (hKin _ hτ) (hKout _ hτ) hH hHs hHout hHouts (hJ _ hτ) (hJt _ hτ) (hJin _ hτ) (hJout _ hτ)
    (hC _ hτ u hu.contMDiffOn_one.continuousOn) (fun i ↦ (associativityInputs q i).2) p'.2
  rwa [huA, map_zero, add_zero, Fin.sum_univ_three, associativityInputs_zero,
    associativityInputs_one, associativityInputs_two] at this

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
      associativityKernel hL hσ hc hHs hHouts P K J q p' ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C := by
  obtain ⟨C, -, hC⟩ := exists_abs_setIntegral_hamiltonianCurvature_associativity_le
    hσ.isNondegenerate (by linarith) hP (fun τ z hz x v ↦ (hK τ z hz x v).of_le (by simp)) hKin
    hKout hH (fun i ↦ (hHs i).of_le (by simp)) hHout (hHouts.of_le (by simp))
  exact ⟨C, hamiltonianAction_le_of_associativityKernel_ne_zero hL hσ hc hHs hHouts ha hKin hKout hH
    hHout hJt hJin hJout (fun τ _ z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right) hJ
    fun τ hτ u _ ↦ (abs_le.1 (hC τ hτ u)).1⟩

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
  {L T₀ : ℝ} {P : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ} {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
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
  (hnd : ∀ i, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) (p 0))
  (hndout : ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (p 0))

include ha hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd hndout

/-- **The value on three capped orbits is a completed combination.** For capped input orbits
`q = ((p₀, p₁), p₂)` and every `T`, only finitely many capped output orbits of action at least `T`
have a nonzero coefficient. -/
theorem associativityKernel_mem_novikovModule
    (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) :
    associativityKernel hL hσ hc hHs hHouts P K J q ∈
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts) := by
  have : Finite (contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1) :=
    (hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      (hHouts.of_le (by simp)) fun γ hγ ↦
        hndout γ (contractiblePeriodicSolutions_subset hγ)).to_subtype
  -- Fix a reference cap `k y` of every output orbit `y`.
  let k (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1) :
    OrbitCapClass a ch y := Classical.arbitrary _
  refine (mem_iff_forall_finite_vadd_lt
    (CappedOrbit.hamiltonianAction_vadd_eq_sub hσ ha hHouts) k _).2 fun y Λ ↦ ?_
  -- The recapping `B` of the output has the count in the class `-B` as its coefficient.
  refine ((finite_setOf_associativityCount_ne_zero_and_area_lt hL hσ ha hc hP hK hKin hKout hH hHs
    hHout hHouts hJ hJt hJin hJout hnd hndout (fun i ↦ (associativityInputs q i).2) (k y) Λ).image
      Neg.neg).subset fun B ⟨hne, hΛ⟩ ↦ ⟨-B, ⟨?_, ?_⟩, neg_neg B⟩
  · refine fun h₀ ↦ hne ?_
    have h := associativityCount_vadd hL hσ hc hHs hHouts P K J
      (fun i ↦ (associativityInputs q i).2) (k y) 0 0 B
    rw [associativityKernel_def]
    simpa [h₀] using congrArg (Nat.cast : ℕ → ZMod 2) h
  · simpa using hΛ

/-- **The mod-two associativity operator** of completed Floer chains in a closed connected
symplectic manifold: the linear map on the completed triple tensor product whose coefficients
(`TauCeti.SmoothTwoForm.associativityKernel`) are the numbers modulo two of the rigid pairs of a
parameter `τ ∈ P` and a Floer solution on the sphere of the member `(L, τ)` of the associativity
family, along which the cap of the output is glued from those of the inputs. A coefficient is read
as `0` if there are infinitely many such pairs, so the operator counts pairs only where they are
finite in number. It is a candidate for a homotopy between the two operations counted on the plumbed
spheres of neck length `L`; the chain homotopy equation is not proved here. -/
def associativityOperator :
    NovikovModule (ZMod 2) (fun q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)) ↦
        CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
          CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2) →ₗ[ZMod 2]
      NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts) :=
  kernelMap (exists_hamiltonianAction_le_of_associativityKernel_ne_zero hL hσ hc hHs hHouts ha hKin
      hKout hH hHout hJt hJin hJout hP hK fun _ _ α ↦
        contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩).choose_spec
    (associativityKernel_mem_novikovModule hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt
      hJin hJout hnd hndout)

/-- The associativity operator is the kernel map (`TauCeti.NovikovModule.kernelMap`) of its
coefficients, for any constant `C` in the action bound. -/
theorem associativityOperator_eq_kernelMap {C : ℝ}
    (hn : ∀ (q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t))) p',
      associativityKernel hL hσ hc hHs hHouts P K J q p' ≠ 0 →
        CappedOrbit.hamiltonianAction hσ ha hHouts p' ≤
          CappedOrbit.hamiltonianAction hσ ha (hHs 0) q.1.1 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 1) q.1.2 +
            CappedOrbit.hamiltonianAction hσ ha (hHs 2) q.2 + C) :
    associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout =
      kernelMap hn (associativityKernel_mem_novikovModule hL hσ ha hc hHs hHouts hP hK hKin hKout hH
        hHout hJ hJt hJin hJout hnd hndout) := by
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
    (associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout f).val p' =
      ∑ᶠ q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)),
        f.val q * associativityKernel hL hσ hc hHs hHouts P K J q p' := by
  rw [associativityOperator, kernelMap_apply_val]

/-- **The coefficients of the associativity operator.** The coefficient of the capped orbit `p'` in
`h(a ⊗ b ⊗ c)`. The sum has finitely many nonzero terms. -/
theorem associativityOperator_tensor_apply_val
    (f₀ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 0)))
    (f₁ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 1)))
    (f₂ : NovikovModule (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha (hHs 2)))
    (p' : CappedOrbit a ch fun t ↦ σ.hamiltonianVectorField (Hout t)) :
    (associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout (tensor (tensor f₀ f₁) f₂)).val p' =
      ∑ᶠ q : (CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 0 t)) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 1 t))) ×
      CappedOrbit a ch (fun t ↦ σ.hamiltonianVectorField (H 2 t)),
        f₀.val q.1.1 * f₁.val q.1.2 * f₂.val q.2 *
          associativityKernel hL hσ hc hHs hHouts P K J q p' := by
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
    (associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout (ofFinsupp _ (Finsupp.single q 1))).val =
      associativityKernel hL hσ hc hHs hHouts P K J q := by
  rw [associativityOperator, kernelMap_ofFinsupp_single_val]

/-- **The associativity operator shifts the action filtration.** Suppose that for `τ ∈ P` the
integrated curvature of `K_τ` along every map `S_τ → M` is at least `-C`. Then the operator raises
the action level of every chain by at most `C`. -/
theorem associativityOperator_mem_potentialFiltration {C : ℝ}
    (hC : ∀ τ ∈ P, ∀ u : ℝ × ℝ → M,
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
    associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout f ∈
      potentialFiltration (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)
        (D + C) := by
  rw [associativityOperator_eq_kernelMap hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt
    hJin hJout hnd hndout (hamiltonianAction_le_of_associativityKernel_ne_zero hL hσ hc hHs hHouts
      ha hKin hKout hH hHout hJt hJin hJout
      (fun τ _ z hz x v ↦ (hK τ z hz x v).contMDiffAt_prod_prod_slice_right)
      (fun _ _ α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun _ hw ↦ ⟨hw.1, hw.2⟩)
      hC)]
  exact kernelMap_mem_potentialFiltration _ _ hf

/-- **The associativity operator has degree `-1`.** Let the capped orbits be graded by the cochain
degree `n - μ`, where `2n` is the dimension of the manifold. For chains `a`, `b` and `c` of degrees
`i`, `j` and `l`, the chain `h(a ⊗ b ⊗ c)` has degree `i + j + l - 1`. -/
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
    associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin hJout hnd
        hndout (tensor (tensor f₀ f₁) f₂) ∈
      gradeBy (ZMod 2) (CappedOrbit.hamiltonianAction (c := ch) hσ ha hHouts)
        (fun p ↦ (Module.finrank ℝ E / 2 : ℕ) - CappedOrbit.hamiltonianGrading hσ hc hHouts p)
        (i + j + l - 1) := by
  rw [associativityOperator, sub_eq_add_neg]
  refine kernelMap_mem_gradeBy _ _ (fun q p' h ↦ ?_)
    (tensor_mem_gradeBy (tensor_mem_gradeBy hf₀ hf₁) hf₂)
  have hn : 2 * (Module.finrank ℝ E / 2) = Module.finrank ℝ E :=
    Nat.two_mul_div_two_of_even
      (hσ.isNondegenerate.symplecticFormAt (p'.1.val 0)).even_finrank
  rw [hamiltonianGrading_eq_of_associativityKernel_ne_zero h]
  lia

/-- The associativity operator is continuous for the topologies given by the action
filtrations. -/
theorem continuous_associativityOperator :
    Continuous (associativityOperator hL hσ ha hc hHs hHouts hP hK hKin hKout hH hHout hJ hJt hJin
      hJout hnd hndout) :=
  continuous_kernelMap _ _

end Operator

end TauCeti.SmoothTwoForm
