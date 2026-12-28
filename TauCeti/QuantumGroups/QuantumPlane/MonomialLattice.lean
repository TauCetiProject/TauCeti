/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic
public import TauCeti.QuantumGroups.QuantumPlane.HomogeneousModule

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm

/-!
# The monomial lattice in the quantum plane

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, and write `v` also for its
image in `K`. Let `D` be a Cartan datum with one simple root `α = αᵢ`, `ω` a weight with
`⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. Let `U_A = integralForm D K` be Lusztig's integral form, which
acts on the degree-`n` part of the quantum plane over `K` with parameter `vᵢ` through
`TauCeti.QuantumPlane.homogeneousModule`.

The **monomial lattice** `M_A(n)` is the `A`-span of the monomials `w_j = y^j x^(n - j)`,
`0 ≤ j ≤ n`. It is stable under `U_A`, for every `K`: the divided powers `Eᵢ^(r)` and `Fᵢ^(r)` act
on the `w_j` with Gaussian binomials as coefficients, or are zero when `[r]_(vᵢ)! = 0`, and the
`w_j` are weight vectors.

The map from `V(nω)` to the degree-`n` part with `v_(nω) ↦ w_0 = x^n` takes the Weyl lattice
`V_A(nω) = U_A v_(nω)` into `M_A(n)`, and `Fᵢ^(j) v_(nω)` to `[n choose j]_(vᵢ) w_j` when
`[j]_(vᵢ)! ≠ 0`.

## Main definitions

* `TauCeti.QuantumPlane.monomialLattice`: the lattice `M_A(n)`, as a module over `U_A`.
* `TauCeti.QuantumPlane.monomialLatticeBasis`: the basis `w_0, …, w_n` of `M_A(n)` over `A`, when
  `A → K` is injective.
* `TauCeti.QuantumPlane.weylLatticeToMonomialLattice`: the `U_A`-linear map `V_A(nω) → M_A(n)`.

## Main results

* `TauCeti.QuantumPlane.toralBinomial_smul_homogeneousBasis`: the toral binomials on the `w_j`.
* `TauCeti.QuantumPlane.coe_weylLatticeToMonomialLattice_quantumDividedPower_f`: this map sends
  `Fᵢ^(j) v_(nω)` to `[n choose j]_(vᵢ) w_j`, when `[j]_(vᵢ)! ≠ 0`.
* `TauCeti.QuantumPlane.weylLatticeToMonomialLattice_injective`: the map `V_A(nω) → M_A(n)` is
  injective when `[n]_(vᵢ)! ≠ 0`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Propositions 1.22 and 3.3.
-/

public section

noncomputable section

open LaurentPolynomial
open _root_.Module

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] {i : ι} {ω : X}
  (hω : D.coweight ω i = 1) {n : ℕ}

local notation "v" => laurentParameter K

/-- The `ℤ[v, v⁻¹]`-module structure of the degree-`n` part of the quantum plane over `K` is
compatible with the module structure `TauCeti.QuantumPlane.homogeneousModule`. -/
theorem isScalarTower_laurentPolynomial_homogeneousModule :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    IsScalarTower ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D v)
      (homogeneousSubmodule (v ^ D.symmetrizer i) n) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_homogeneousModule (laurentParameter_ne_zero K) hω (n := n)
  .to₁₃₄ _ K _ _

/-! ### The toral binomials on monomials -/

/-- `[K_y; c choose m] w_j = [⟨nω - jα, y⟩ + c choose m]_v w_j`, when `[m]_v! ≠ 0`. -/
theorem toralBinomial_smul_homogeneousBasis (y : Y) (c : ℤ) {m : ℕ}
    (hm : quantumFactorial v m ≠ 0) (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    toralBinomial D v v y c m • homogeneousBasis (v ^ D.symmetrizer i) n j =
      signedLaurentQuantumBinomial (D.pairing (n • ω - (j : ℕ) • D.root i) y + c) m •
        homogeneousBasis (v ^ D.symmetrizer i) n j := by
  intro _
  have _ := isScalarTower_homogeneousModule (laurentParameter_ne_zero K) hω (n := n)
  rw [toralBinomial_smul_of_mem_weightSpace
    (homogeneousBasis_mem_weightSpace (laurentParameter_ne_zero K) hω j) y c hm, algebraMap_smul]

/-- `[K_(t hᵢ); c choose m] w_j = [t (n - 2j) + c choose m]_v w_j`, when `[m]_v! ≠ 0`. -/
theorem toralBinomial_zsmul_coroot_smul_homogeneousBasis (t c : ℤ) {m : ℕ}
    (hm : quantumFactorial v m ≠ 0) (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    toralBinomial D v v (t • D.coroot i) c m • homogeneousBasis (v ^ D.symmetrizer i) n j =
      signedLaurentQuantumBinomial (t * (n - 2 * (j : ℕ)) + c) m •
        homogeneousBasis (v ^ D.symmetrizer i) n j := by
  intro _
  rw [toralBinomial_smul_homogeneousBasis hω _ c hm, map_zsmul, ← D.coweight_def]
  simp [hω, mul_comm (j : ℤ)]

/-! ### The monomial lattice -/

/-- The generators of `U_A` map the `ℤ[v, v⁻¹]`-span of the monomials into itself. -/
private theorem integralFormGenerators_subset_smul_mem_span_homogeneousBasis :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    integralFormGenerators D K ⊆
      {x | ∀ w ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)),
        x • w ∈ Submodule.span ℤ[T;T⁻¹]
          (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n))} := by
  intro _
  have _ := isScalarTower_homogeneousModule (laurentParameter_ne_zero K) hω (n := n)
  have hmem (a r : ℕ) (j : Fin (n + 1)) : quantumBinomial (v ^ D.symmetrizer i) a r •
      homogeneousBasis (v ^ D.symmetrizer i) n j ∈
        Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)) := by
    rw [← algebraMap_laurentQuantumBinomialAt, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine integralFormGenerators_subset_smul_mem_span
    (M := homogeneousSubmodule (v ^ D.symmetrizer i) n) ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, homogeneousBasis_mem_weightSpace (laurentParameter_ne_zero K) hω j⟩
  · rintro l r _ ⟨j, rfl⟩
    rw [Subsingleton.elim l i]
    by_cases hr : quantumFactorial (v ^ D.symmetrizer i) r = 0
    · rw [quantumDividedPower_def, hr, inv_zero, zero_smul, zero_smul]
      exact Submodule.zero_mem _
    · rw [homogeneousModule_smul, homogeneousAction_quantumDividedPower_e_basis _ hω i hr]
      exact hmem _ _ _
  · rintro l r _ ⟨j, rfl⟩
    rw [Subsingleton.elim l i, homogeneousModule_smul]
    rcases lt_or_ge n (j + r) with h | h
    · rw [homogeneousAction_quantumDividedPower_f_basis_of_lt _ hω i h]
      exact Submodule.zero_mem _
    by_cases hr : quantumFactorial (v ^ D.symmetrizer i) r = 0
    · rw [quantumDividedPower_def, hr, inv_zero, zero_smul, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · rw [homogeneousAction_quantumDividedPower_f_basis _ hω i hr h]
      exact hmem _ _ _

variable (K n) in
/-- The **monomial lattice** `M_A(n)`: the `ℤ[v, v⁻¹]`-span of the monomials `w_j = y^j x^(n - j)`
in the degree-`n` part of the quantum plane over `K` with parameter `v^(dᵢ)`, as a module over the
integral form `U_A`. -/
def monomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    Submodule (integralForm D K) (homogeneousSubmodule (v ^ D.symmetrizer i) n) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  integralFormSubmodule
    (Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)))
    (integralFormGenerators_subset_smul_mem_span_homogeneousBasis hω)

/-- The monomial lattice is an additive group. Instance search does not find
`Submodule.addCommGroup` here, because it does not identify the two additive structures of the
degree-`n` part unless that module is given. -/
instance addCommGroupMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    AddCommGroup (monomialLattice K hω n) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  Submodule.addCommGroup (R := integralForm D K)
    (M := homogeneousSubmodule (v ^ D.symmetrizer i) n) _

@[simp]
theorem mem_monomialLattice {w : homogeneousSubmodule (v ^ D.symmetrizer i) n} :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    w ∈ monomialLattice K hω n ↔
      w ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)) := by
  intro _
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  rw [monomialLattice, mem_integralFormSubmodule]

/-- As an `ℤ[v, v⁻¹]`-module, the monomial lattice is the span of the monomials. -/
theorem restrictScalars_monomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹] =
      Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)) := by
  intro _ _
  ext w
  rw [Submodule.restrictScalars_mem]
  exact mem_monomialLattice hω

/-- The monomials `w_j` lie in the monomial lattice. -/
theorem homogeneousBasis_mem_monomialLattice (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    homogeneousBasis (v ^ D.symmetrizer i) n j ∈ monomialLattice K hω n :=
  (mem_monomialLattice hω).mpr (Submodule.subset_span ⟨j, rfl⟩)

variable (K n) in
/-- The monomials `w_0, …, w_n` form a basis of the monomial lattice over `ℤ[v, v⁻¹]`, when
`ℤ[v, v⁻¹] → K` is injective. -/
def monomialLatticeBasis [FaithfulSMul ℤ[T;T⁻¹] K] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  have h : (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹] =
      Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)) :=
    restrictScalars_monomialLattice hω
  let b := Basis.restrictScalars (M := homogeneousSubmodule (v ^ D.symmetrizer i) n)
    ℤ[T;T⁻¹] (homogeneousBasis (v ^ D.symmetrizer i) n)
  Basis.map (M := Submodule.span ℤ[T;T⁻¹] (Set.range (homogeneousBasis (v ^ D.symmetrizer i) n)))
    b (LinearEquiv.ofEq _ _ h.symm)

/-- The basis vector `monomialLatticeBasis K hω n j` is the monomial `w_j`. -/
@[simp]
theorem coe_monomialLatticeBasis_apply [FaithfulSMul ℤ[T;T⁻¹] K] (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialLatticeBasis K hω n j : homogeneousSubmodule (v ^ D.symmetrizer i) n) =
      homogeneousBasis (v ^ D.symmetrizer i) n j := by
  intro _ _
  rw [monomialLatticeBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.restrictScalars_apply]

/-! ### The comparison with the Weyl lattice -/

/-- The map from `V(nω)` to the degree-`n` part takes the Weyl lattice into the monomial
lattice. -/
theorem ofIrreducibleIntegrable_mem_monomialLattice {w : IrreducibleIntegrable D v (n • ω)}
    (hw : w ∈ weylLattice D K (n • ω)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n w ∈ monomialLattice K hω n := by
  intro _
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  rw [map_smul, ofIrreducibleIntegrable_highestVector]
  exact (monomialLattice K hω n).smul_mem ⟨x, hx⟩ (homogeneousBasis_mem_monomialLattice hω 0)

variable (K n) in
/-- The `U_A`-linear map `V_A(nω) → M_A(n)` from the Weyl lattice to the monomial lattice, with
`v_(nω) ↦ w_0 = x^n`: the restriction of `TauCeti.QuantumPlane.ofIrreducibleIntegrable`. -/
def weylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    weylLattice D K (n • ω) →ₗ[integralForm D K] monomialLattice K hω n :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  ((ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n).restrictScalars
    (integralForm D K)).restrict fun _ hw => by
      rw [LinearMap.restrictScalars_apply]
      exact ofIrreducibleIntegrable_mem_monomialLattice hω hw

@[simp]
theorem coe_weylLatticeToMonomialLattice_apply (w : weylLattice D K (n • ω)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    (weylLatticeToMonomialLattice K hω n w : homogeneousSubmodule (v ^ D.symmetrizer i) n) =
      ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n w :=
  (rfl)

/-- When `[n]_(vᵢ)! ≠ 0`, the map from the Weyl lattice to the monomial lattice is injective. -/
theorem weylLatticeToMonomialLattice_injective
    (hn : quantumFactorial (v ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    Function.Injective (weylLatticeToMonomialLattice K hω n) := by
  intro _ w w' h
  refine Subtype.ext
    ((ofIrreducibleIntegrable_bijective (laurentParameter_ne_zero K) hω hn).injective ?_)
  rw [← coe_weylLatticeToMonomialLattice_apply, h, coe_weylLatticeToMonomialLattice_apply]

/-- The map from the Weyl lattice to the monomial lattice sends `Fᵢ^(j) v_(nω)` to
`[n choose j]_(vᵢ) w_j`, when `[j]_(vᵢ)! ≠ 0`. When `ℤ[v, v⁻¹] → K` is injective, these are the
bases `weylLatticeBasisOfSubsingleton` and `monomialLatticeBasis`. -/
theorem coe_weylLatticeToMonomialLattice_quantumDividedPower_f {j : Fin (n + 1)}
    (hj : quantumFactorial (v ^ D.symmetrizer i) j ≠ 0) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    (weylLatticeToMonomialLattice K hω n
        ⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v (n • ω),
          smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i j)
            highestVector_mem_weylLattice⟩ : homogeneousSubmodule (v ^ D.symmetrizer i) n) =
      quantumBinomial (v ^ D.symmetrizer i) n j •
        homogeneousBasis (v ^ D.symmetrizer i) n j := by
  intro _
  rw [coe_weylLatticeToMonomialLattice_apply,
    ofIrreducibleIntegrable_quantumDividedPower_f_smul_highestVector _ hω i hj]

end TauCeti.QuantumPlane
