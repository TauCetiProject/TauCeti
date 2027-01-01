/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.PuncturedNeighborhoods
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.RingTheory.NovikovModule.Bilinear
import TauCeti.Geometry.Symplectic.Floer.Cap.NovikovModule

/-!
# Products of capped orbits from counts of classes

An operation of Hamiltonian Floer theory with two inputs and one output counts maps `u` from the
pair of pants to a manifold `M`, whose ends are contractible one-periodic orbits `x_0`, `x_1` and
`x_∞`. The maps are sorted by their class `A` in the period group, relative to cap classes `κ_q` of
the orbits, and so an operation starts from a function `N(x, κ, A)`. Recapping the orbits by classes
`B_q` changes the class of a map by `B_∞ - B_0 - B_1`, so the counts satisfy the recapping law

`N(x, B + κ, A) = N(x, κ, A + B_0 + B_1 - B_∞)`.

This file turns such a function into the kernel of a product on completed combinations of capped
orbits. The coefficient of the capped orbit `(x_∞, κ_∞)` in the product of `(x_0, κ_0)` and
`(x_1, κ_1)` is `N(x, κ, 0)`: the count of the maps along which `κ_∞` is glued from `κ_0` and `κ_1`.
The recapping law makes the kernel invariant under recapping an input together with the output,
which gives a product that is bilinear over the Novikov ring. If there are finitely many
contractible output orbits and only finitely many classes below each area level have a nonzero
count, then the kernel has completed outputs.

The pair-of-pants product and the operations of families of data on the pair of pants, which are
candidates for homotopies between products, are of this form.

## Main definitions

* `TauCeti.Floer.classCountKernel`: the kernel on capped orbits given by counts of classes.

## Main results

In the namespace `TauCeti.Floer`:

* `classCountKernel_def`, `classCountKernel_mk`: the coefficients of the kernel.
* `classCountKernel_vadd_left`, `classCountKernel_vadd_right`: invariance under recapping.
* `classCountKernel_vadd_inf`: the kernel at a recapped output is the count in another class.
* `classCountKernel_mem_novikovModule`: the kernel has completed outputs.
* `coeff_coordinates_novikovKernelProduct_classCountKernel_basis`: the matrix of the product in
  reference caps.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  coefficients of operations over the Novikov ring.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the completed Floer complex.
-/

public section

noncomputable section

open Function Set TauCeti.ThricePuncturedSphere AlgebraicTopology

namespace TauCeti.Floer

open NovikovModule

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {X : Puncture → ℝ → (x : M) → TangentSpace I x} {R : Type*}

variable (N : ∀ x : ∀ q, contractiblePeriodicSolutions (X q) 1,
  (∀ q, OrbitCapClass a c (x q)) → SphericalPeriodGroup a c → R)

/-- **The kernel of an operation given by counts of classes.** Let `N(x, κ, A)` be a count for
contractible orbits `x_q` with cap classes `κ_q` and a class `A` of the period group. The
coefficient of the capped orbit `(x_∞, κ_∞)` in the product of `(x_0, κ_0)` and `(x_1, κ_1)` is
`N(x, κ, 0)`. -/
def classCountKernel (p₀ : CappedOrbit a c (X .zero)) (p₁ : CappedOrbit a c (X .one))
    (p₂ : CappedOrbit a c (X .inf)) : R :=
  let p : ∀ q, CappedOrbit a c (X q) := Puncture.rec p₀ p₁ p₂
  N (fun q ↦ (p q).1) (fun q ↦ (p q).2) 0

/-- The defining equation of `TauCeti.Floer.classCountKernel`: the kernel at capped orbits `p_q` is
the count in the class `0` for their orbits and cap classes. -/
theorem classCountKernel_def (p₀ : CappedOrbit a c (X .zero)) (p₁ : CappedOrbit a c (X .one))
    (p₂ : CappedOrbit a c (X .inf)) :
    classCountKernel N p₀ p₁ p₂ =
      N (fun q ↦ (Puncture.rec p₀ p₁ p₂ q : CappedOrbit a c (X q)).1)
        (fun q ↦ (Puncture.rec p₀ p₁ p₂ q : CappedOrbit a c (X q)).2) 0 := (rfl)

/-- The kernel at orbits `x_q` with cap classes `κ_q` is the count in the class `0`. -/
@[simp]
theorem classCountKernel_mk {x : ∀ q, contractiblePeriodicSolutions (X q) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    classCountKernel N ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ = N x κ 0 := by
  have h : (Puncture.rec ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, κ .inf⟩ :
      ∀ q, CappedOrbit a c (X q)) = fun q ↦ ⟨x q, κ q⟩ := by
    funext q
    cases q <;> rfl
  exact congrArg (fun p : ∀ q, CappedOrbit a c (X q) ↦ N (fun q ↦ (p q).1) (fun q ↦ (p q).2) 0) h

section Recapping

variable [PathConnectedSpace M] {N}
  (hN : ∀ (x : ∀ q, contractiblePeriodicSolutions (X q) 1) (κ : ∀ q, OrbitCapClass a c (x q))
    (A : SphericalPeriodGroup a c) (B : Puncture → SphericalPeriodGroup a c),
    N x (fun q ↦ B q +ᵥ κ q) A = N x κ (A + B .zero + B .one - B .inf))

include hN

/-- **The recapping law of the kernel.** Recapping the inputs by `B₀` and `B₁`, and the output by
`B₂`, changes the class of the count from `0` to `B₀ + B₁ - B₂`. -/
theorem classCountKernel_vadd {x : ∀ q, contractiblePeriodicSolutions (X q) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B₀ B₁ B₂ : SphericalPeriodGroup a c) :
    classCountKernel N ⟨x .zero, B₀ +ᵥ κ .zero⟩ ⟨x .one, B₁ +ᵥ κ .one⟩ ⟨x .inf, B₂ +ᵥ κ .inf⟩ =
      N x κ (B₀ + B₁ - B₂) := by
  have h := hN x κ 0 (Puncture.rec B₀ B₁ B₂)
  rw [← classCountKernel_mk N, zero_add] at h
  exact h

/-- Recapping the inputs by `B₀` and `B₁`, and the output by `B₀ + B₁`, does not change the
kernel. -/
theorem classCountKernel_vadd_add (B₀ B₁ : SphericalPeriodGroup a c)
    (x₀ : contractiblePeriodicSolutions (X .zero) 1) (κ₀ : OrbitCapClass a c x₀)
    (x₁ : contractiblePeriodicSolutions (X .one) 1) (κ₁ : OrbitCapClass a c x₁)
    (x₂ : contractiblePeriodicSolutions (X .inf) 1) (κ₂ : OrbitCapClass a c x₂) :
    classCountKernel N ⟨x₀, B₀ +ᵥ κ₀⟩ ⟨x₁, B₁ +ᵥ κ₁⟩ ⟨x₂, (B₀ + B₁) +ᵥ κ₂⟩ =
      classCountKernel N ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩ := by
  let p : ∀ q, CappedOrbit a c (X q) := Puncture.rec ⟨x₀, κ₀⟩ ⟨x₁, κ₁⟩ ⟨x₂, κ₂⟩
  refine (classCountKernel_vadd hN (fun q ↦ (p q).2) B₀ B₁ (B₀ + B₁)).trans ?_
  rw [sub_self]
  exact (classCountKernel_mk N fun q ↦ (p q).2).symm

/-- Recapping the first input and the output by `B` does not change the kernel. -/
theorem classCountKernel_vadd_left (B : SphericalPeriodGroup a c)
    (y : contractiblePeriodicSolutions (X .zero) 1) (κ : OrbitCapClass a c y)
    (p₁ : CappedOrbit a c (X .one)) (z : contractiblePeriodicSolutions (X .inf) 1)
    (κ' : OrbitCapClass a c z) :
    classCountKernel N ⟨y, B +ᵥ κ⟩ p₁ ⟨z, B +ᵥ κ'⟩ = classCountKernel N ⟨y, κ⟩ p₁ ⟨z, κ'⟩ := by
  simpa using classCountKernel_vadd_add hN B 0 y κ p₁.1 p₁.2 z κ'

/-- Recapping the second input and the output by `B` does not change the kernel. -/
theorem classCountKernel_vadd_right (B : SphericalPeriodGroup a c)
    (p₀ : CappedOrbit a c (X .zero)) (y : contractiblePeriodicSolutions (X .one) 1)
    (κ : OrbitCapClass a c y) (z : contractiblePeriodicSolutions (X .inf) 1)
    (κ' : OrbitCapClass a c z) :
    classCountKernel N p₀ ⟨y, B +ᵥ κ⟩ ⟨z, B +ᵥ κ'⟩ = classCountKernel N p₀ ⟨y, κ⟩ ⟨z, κ'⟩ := by
  simpa using classCountKernel_vadd_add hN 0 B p₀.1 p₀.2 y κ z κ'

/-- The kernel at the output recapped by `B` is the count in the class `-B`. -/
theorem classCountKernel_vadd_inf {x : ∀ q, contractiblePeriodicSolutions (X q) 1}
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    classCountKernel N ⟨x .zero, κ .zero⟩ ⟨x .one, κ .one⟩ ⟨x .inf, B +ᵥ κ .inf⟩ =
      N x κ (-B) := by
  simpa using classCountKernel_vadd hN κ 0 0 B

/-- **The kernel has completed outputs.** If there are finitely many contractible output orbits,
for all orbits and cap classes only finitely many classes below every area level have a nonzero
count, and the potential `F` of the output orbits increases by the area under recapping, then only
finitely many outputs above every level of `F` have a nonzero coefficient in the product of two
given capped orbits. -/
theorem classCountKernel_mem_novikovModule [Semiring R]
    [Finite (contractiblePeriodicSolutions (X .inf) 1)] {F : CappedOrbit a c (X .inf) → ℝ}
    (hF : ∀ (y : contractiblePeriodicSolutions (X .inf) 1) (B : SphericalPeriodGroup a c)
      (κ : OrbitCapClass a c y), F ⟨y, B +ᵥ κ⟩ = F ⟨y, κ⟩ - (-PeriodGroup.area _ _) B)
    (hfin : ∀ (x : ∀ q, contractiblePeriodicSolutions (X q) 1)
      (κ : ∀ q, OrbitCapClass a c (x q)) (L : ℝ),
      {A | N x κ A ≠ 0 ∧ PeriodGroup.area _ _ A < L}.Finite)
    (p₀ : CappedOrbit a c (X .zero)) (p₁ : CappedOrbit a c (X .one)) :
    classCountKernel N p₀ p₁ ∈ NovikovModule R F := by
  -- Fix a reference cap `k y` of every output orbit `y`.
  let k (y : contractiblePeriodicSolutions (X .inf) 1) : OrbitCapClass a c y :=
    Classical.arbitrary _
  refine (CappedOrbit.mem_novikovModule_iff hF k _).2 fun y L ↦ ?_
  -- The output with its cap changed by `-A` has the count in the class `A` as its coefficient.
  let p : ∀ q, CappedOrbit a c (X q) := Puncture.rec p₀ p₁ ⟨y, k y⟩
  refine (hfin _ (fun q ↦ (p q).2) L).subset fun A ⟨hne, hL⟩ ↦ ⟨?_, hL⟩
  rwa [← neg_neg A, ← classCountKernel_vadd_inf hN fun q ↦ (p q).2]

end Recapping

/-- **The matrix of an operation given by counts of classes.** Let `κ q y` be reference caps of the
orbits `y`. In the product of the reference capped orbits of `y_0` and `y_1`, the coordinate at the
output orbit `y_∞` is a Novikov series whose coefficient at `B` is the count in the class `-B`
relative to the reference caps. -/
theorem coeff_coordinates_novikovKernelProduct_classCountKernel_basis [PathConnectedSpace M]
    [CommSemiring R] [∀ q, Finite (contractiblePeriodicSolutions (X q) 1)]
    {N : ∀ x : ∀ q, contractiblePeriodicSolutions (X q) 1,
      (∀ q, OrbitCapClass a c (x q)) → SphericalPeriodGroup a c → R}
    (hN : ∀ (x : ∀ q, contractiblePeriodicSolutions (X q) 1) (κ : ∀ q, OrbitCapClass a c (x q))
      (A : SphericalPeriodGroup a c) (B : Puncture → SphericalPeriodGroup a c),
      N x (fun q ↦ B q +ᵥ κ q) A = N x κ (A + B .zero + B .one - B .inf))
    {F₀ : CappedOrbit a c (X .zero) → ℝ} {F₁ : CappedOrbit a c (X .one) → ℝ}
    {F₂ : CappedOrbit a c (X .inf) → ℝ} {C : ℝ}
    (hF₀ : ∀ y (B : SphericalPeriodGroup a c) (κ : OrbitCapClass a c y),
      F₀ ⟨y, B +ᵥ κ⟩ = F₀ ⟨y, κ⟩ - (-PeriodGroup.area _ _) B)
    (hF₁ : ∀ y (B : SphericalPeriodGroup a c) (κ : OrbitCapClass a c y),
      F₁ ⟨y, B +ᵥ κ⟩ = F₁ ⟨y, κ⟩ - (-PeriodGroup.area _ _) B)
    (hF₂ : ∀ y (B : SphericalPeriodGroup a c) (κ : OrbitCapClass a c y),
      F₂ ⟨y, B +ᵥ κ⟩ = F₂ ⟨y, κ⟩ - (-PeriodGroup.area _ _) B)
    (hn : ∀ p₀ p₁ p₂, classCountKernel N p₀ p₁ p₂ ≠ 0 → F₂ p₂ ≤ F₀ p₀ + F₁ p₁ + C)
    (hfin : ∀ p₀ p₁, classCountKernel N p₀ p₁ ∈ NovikovModule R F₂)
    (κ : ∀ q, ∀ y : contractiblePeriodicSolutions (X q) 1, OrbitCapClass a c y)
    (y : ∀ q, contractiblePeriodicSolutions (X q) 1) (B : SphericalPeriodGroup a c) :
    letI := module (R := R) hF₀
    letI := module (R := R) hF₁
    letI := module (R := R) hF₂
    (coordinates hF₂ (κ .inf) (novikovKernelProduct hF₀ hF₁ hF₂ hn hfin
      (classCountKernel_vadd_left hN) (classCountKernel_vadd_right hN)
      (basis hF₀ (κ .zero) (y .zero)) (basis hF₁ (κ .one) (y .one))) (y .inf)).coeff B =
      N y (fun q ↦ κ q (y q)) (-B) := by
  classical
  have (q : Puncture) := Fintype.ofFinite (contractiblePeriodicSolutions (X q) 1)
  rw [novikovKernelProduct_apply, coordinates_kernelProduct hF₀ hF₁ hF₂ hn hfin
    (classCountKernel_vadd_left hN) (classCountKernel_vadd_right hN) (κ .zero) (κ .one) (κ .inf),
    coordinates_basis, coordinates_basis]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, kernelMatrix_coeff]
  exact classCountKernel_vadd_inf hN (fun q ↦ κ q (y q)) B

end TauCeti.Floer
