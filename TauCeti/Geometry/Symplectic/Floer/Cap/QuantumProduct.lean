/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CoefficientComparison
public import TauCeti.RingTheory.NovikovModule.Bilinear
public import TauCeti.RingTheory.NovikovSeries.TrilinearProduct

/-!
# The quantum product on capped generators

Let `Ω = ∑_A q^A Ω_A` be a Novikov series of trilinear forms over a class group `G` with area
`ωG`, and `p` a perfect pairing, so that `Ω` defines the product `a ⋆ b` of Novikov series
(`TauCeti.NovikovSeries.trilinearProduct`). For the three-point Gromov–Witten forms of a closed
symplectic manifold and its Poincaré pairing this is the small quantum product, on series with
coefficients in the rational cohomology. Fix finite bases `bV`, `bW`, `bM` of the coefficient
modules, indexed by the generators of three capped complexes, with capped generators `Tₗ` and
reference generators `sₗ`, torsors under the period group `Γ = PeriodGroup ω c`. On the Morse
side of the PSS comparison these are the critical points of three Morse functions. Critical points
index a basis of cohomology only when the Morse differential vanishes, as for a perfect Morse
function; then each critical point represents a cohomology class, matched with a basis vector by
the Morse–singular comparison and Poincaré duality.

A Novikov series `a` with coefficients in the module of `bV` has the coordinate series
`basisCoords bV a i` over `G`. Carried to the Floer Novikov ring by the coefficient comparison
`q^A ↦ e^(-q A)` (`TauCeti.Floer.coefficientComparison`) and placed on the generator `i` with
reference `s₁ i`, they give a completed combination of capped generators: the series with these
coordinates. This file proves that the quantum product goes over to the product of class-indexed
counts given by its structure constants:

* **The quantum product on capped generators.** The combination of the product `a ⋆ b` is the
  product `TauCeti.NovikovModule.novikovProductOfMatrix` of the combinations of `a` and `b`, for
  the matrix of the compared structure constants
  `TauCeti.NovikovSeries.trilinearProductMatrix`
  (`TauCeti.Floer.coordinates_symm_coefficientComparison_basisCoords_trilinearProduct`). So the
  counts `M` of the Morse quantum product of `TauCeti.Geometry.Symplectic.Floer.Cap.Comparison`
  compute the quantum product when they are its structure constants, which needs critical points
  indexing cohomology bases as above; in the left dual basis of a basis `e`, the coefficient of
  `q^A` in the `(i, j, k)` constant is
  `Ω_A(bV i, bW j, e_k)` (`TauCeti.NovikovSeries.coeff_trilinearProductMatrix_leftDualBasis`), the
  formula of the quantum product through left Poincaré duals.
* **The index condition.** If the basis vectors `bV i`, `bW j` and `e l` have degrees given by the
  cochain degrees `n - ν` of the reference generators and a degree `dP`, if `Ω_A` has degree
  `m + degree (q A)` on them, and the pairing degree `m` matches `n - ν₀(s₀ k) + dP k`, then the
  structure constants in the left dual basis of `e` satisfy the index condition of rigid product
  counts, `ν₀(s₀ k) - degree (q A) = ν₁(s₁ i) + ν₂(s₂ j) - n`
  (`TauCeti.Floer.sub_degree_eq_of_mem_support_trilinearProductMatrix_leftDualBasis`), the
  hypothesis on the product counts of `TauCeti.Floer.cohomologyGRingOfCounts`. For a closed
  symplectic manifold of dimension `2n`, `m = 2n` is the degree of the Poincaré pairing and
  `degree (q A) = 2 c₁(A)` is the degree axiom of the three-point classes.

No Gromov–Witten form, Morse count or comparison is constructed here: `Ω`, `p` and the bases are
arbitrary, and the identification of the Morse counts with the structure constants is the input
that the Morse quantum operation is to supply.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 11.1, on the quantum product, and Section 12.1, on the
  Piunikhin–Salamon–Schwarz isomorphism.
-/

public section

noncomputable section

namespace TauCeti.Floer

open NovikovModule NovikovSeries PeriodGroup

variable {R S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddCommMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)
  {ι₁ ι₂ ι₀ : Type*} {T₁ : ι₁ → Type*} {T₂ : ι₂ → Type*} {T₀ : ι₀ → Type*}
  (s₁ : ∀ i, T₁ i) (s₂ : ∀ j, T₂ j) (s₀ : ∀ k, T₀ k)
  [CommSemiring R] {V W M P : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair] (bV : Module.Basis ι₁ R V) (bW : Module.Basis ι₂ R W)
  (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) G ωG)

section Product

variable [∀ i, AddTorsor (PeriodGroup ω c) (T₁ i)] [∀ j, AddTorsor (PeriodGroup ω c) (T₂ j)]
  [∀ k, AddTorsor (PeriodGroup ω c) (T₀ k)] [Finite ι₁] [Finite ι₂] [Finite ι₀]
  (bM : Module.Basis ι₀ R M)
  {G₁ : (Σ i, T₁ i) → ℝ} {G₂ : (Σ j, T₂ j) → ℝ} {G₀ : (Σ k, T₀ k) → ℝ}
  (hG₁ : ∀ i γ (D : T₁ i), G₁ ⟨i, γ +ᵥ D⟩ = G₁ ⟨i, D⟩ - (-area ω c) γ)
  (hG₂ : ∀ j γ (D : T₂ j), G₂ ⟨j, γ +ᵥ D⟩ = G₂ ⟨j, D⟩ - (-area ω c) γ)
  (hG₀ : ∀ k γ (D : T₀ k), G₀ ⟨k, γ +ᵥ D⟩ = G₀ ⟨k, D⟩ - (-area ω c) γ)

/-- **The quantum product on capped generators.** Place the coordinate series of Novikov series
with coefficients in modules with finite bases on capped generators, through the coefficient
comparison `q^A ↦ e^(-q A)` and reference generators. Then the combination of the product
`a ⋆ b` of a Novikov series of trilinear forms is the product of the combinations of `a` and `b`
for the matrix of compared structure constants: in reference coordinates,
`(a ⋆ b)ₖ = ∑ᵢ ∑ⱼ aᵢ bⱼ Mᵢⱼₖ`. -/
theorem coordinates_symm_coefficientComparison_basisCoords_trilinearProduct
    (a : NovikovSeries V G ωG) (b : NovikovSeries W G ωG) :
    (coordinates hG₀ s₀).symm
        (fun k => coefficientComparison q hq (basisCoords bM (Ω.trilinearProduct p a b) k)) =
      novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀
        (fun i j k => coefficientComparison q hq (Ω.trilinearProductMatrix p bV bW bM i j k))
        ((coordinates hG₁ s₁).symm fun i => coefficientComparison q hq (basisCoords bV a i))
        ((coordinates hG₂ s₂).symm fun j => coefficientComparison q hq (basisCoords bW b j)) := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  refine (coordinates hG₀ s₀).injective (funext fun k => ?_)
  rw [LinearEquiv.apply_symm_apply, coordinates_novikovProductOfMatrix,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    basisCoords_trilinearProduct p bV bW bM Ω]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.map_mul, RingHom.map_mul]

end Product

section Index

variable [Finite ι₀] [DecidableEq ι₀]
  {ν₁ : (Σ i, T₁ i) → ℤ} {ν₂ : (Σ j, T₂ j) → ℤ} {ν₀ : (Σ k, T₀ k) → ℤ}

/-- **The index condition of the structure constants.** Let the basis vectors `bV i` and `bW j`
have the cochain degrees `n - ν₁(s₁ i)` and `n - ν₂(s₂ j)` of the reference generators, and the
basis vectors `e l` of `P` a degree `dP l`, with `n - ν₀(s₀ l) + dP l = m`, the degree of the
pairing. If `Ω_A(bV i, bW j, e l)` vanishes unless the degrees add up to `m + degree (q A)`, then
the structure constants in the left dual basis of `e` are supported on the classes `A` with
`ν₀(s₀ k) - degree (q A) = ν₁(s₁ i) + ν₂(s₂ j) - n`: the index condition of rigid product counts.
For the three-point forms of a closed symplectic manifold of dimension `2n` and its Poincaré
pairing, `m = 2n` and `degree (q A) = 2 c₁(A)` is the degree axiom. -/
theorem sub_degree_eq_of_mem_support_trilinearProductMatrix_leftDualBasis {n m : ℤ}
    {dP : ι₀ → ℤ} (e : Module.Basis ι₀ R P) (hdP : ∀ l, n - ν₀ ⟨l, s₀ l⟩ + dP l = m)
    (hΩ : ∀ A i j l, Ω.coeff A (bV i) (bW j) (e l) ≠ 0 →
      n - ν₁ ⟨i, s₁ i⟩ + (n - ν₂ ⟨j, s₂ j⟩) + dP l = m + degree ω c (q A))
    {i : ι₁} {j : ι₂} {k : ι₀} {A : G}
    (hA : A ∈ (Ω.trilinearProductMatrix p bV bW (p.leftDualBasis e) i j k).support) :
    ν₀ ⟨k, s₀ k⟩ - degree ω c (q A) = ν₁ ⟨i, s₁ i⟩ + ν₂ ⟨j, s₂ j⟩ - n := by
  have h := add_add_eq_of_mem_support_trilinearProductMatrix_leftDualBasis p bV bW Ω e
    (δ := fun A => degree ω c (q A)) hΩ hA
  linarith [hdP k]

end Index

end TauCeti.Floer
