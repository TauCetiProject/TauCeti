/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Torus.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.ConstantOrbit
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic

/-!
# The graded generators of a small Morse Hamiltonian on the symplectic torus

Let `T = ∀ i : ι ⊕ ι, AddCircle (p i)` be the torus of dimension `2 m`, `m = |ι|`, with its
standard symplectic form `ω_T` (`TauCeti.torusSymplecticForm`), and `f = TauCeti.torusCos p` its
cosine Morse function `x ↦ ∑ i, cos (2π xᵢ / pᵢ)`, which has `(2 m choose j)` critical points of
Morse index `j` (`TauCeti.criticalCount_torusCos`). For small `ε > 0` the contractible
`1`-periodic orbits of the autonomous Hamiltonian `ε f` are the constant orbits at the critical
points of `f`, and the orbit at a critical point of index `j`, capped by the constant disc, has
grading `j - m`
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`). Counting
these orbits by grading
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount`), `ε f` has
exactly `(2 m choose j)` constant capped orbits of grading `j - m`
(`TauCeti.Floer.exists_pos_forall_encard_grading_const_torusCos`), the Betti number `b_j(T)`: the
generators of grading `k` of the Floer complex of `ε f` are as many as the rank of `H_(k + m)(T)`,
the rank that the isomorphism `FH_k(ε f) ≅ H_(k + m)(T)` gives to its homology.

On the two-torus (`m = 1`) the four critical points of `f`, one minimum, two saddles and one
maximum, give generators of gradings `-1`, `0`, `0` and `1`
(`TauCeti.Floer.exists_pos_forall_encard_grading_const_torusCos_of_card_eq_one`), matching
`H_0(T²)`, `H_1(T²)` and `H_2(T²)` of ranks `1`, `2` and `1`. The torus is symplectically
aspherical, so its capped Floer theory has trivial period group and these integer gradings are
not identified with one another by recapping.

## Main results

* `TauCeti.Floer.exists_pos_forall_encard_grading_const_torusCos`: for small `ε > 0`, `ε f` has
  `(2 m choose j)` constant capped orbits of grading `j - m`.
* `TauCeti.Floer.exists_pos_forall_encard_grading_const_torusCos_of_card_eq_one`: on the two-torus,
  `1`, `2` and `1` of gradings `-1`, `0` and `1`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 1 (Floer homology of small Morse Hamiltonians) and
  Lecture 2 (the grading of their constant orbits).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

open Set Module AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer

variable {ι : Type} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (∀ i, AddCircle (p i))) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (∀ i, AddCircle (p i))) →+ ℤ}
  (hc : ∀ y a, c (hurewiczIntHom (∀ i, AddCircle (p i)) y 1 a) =
    (isSymplectic_torusSymplecticForm p).isNondegenerate.firstChernHom y a)

/-- **The graded generators of a small Morse Hamiltonian on the torus.** On the torus
`T = ∀ i : ι ⊕ ι, AddCircle (p i)` of dimension `2 m` with its standard symplectic form, there is
`ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of the autonomous
Hamiltonian `Ham t = ε • torusCos p`, the contractible `1`-periodic orbits of `X` capped by the
constant disc with grading `j - m` are `(2 m choose j)` in number, the Betti number `b_j(T)`. -/
theorem exists_pos_forall_encard_grading_const_torusCos :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ∀ i, AddCircle (p i)) →
          TangentSpace (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
          (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)).tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × (∀ i, AddCircle (p i)) ↦
            (⟨q.2, X q.1 q.2⟩ : TangentBundle (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) _)))
        {Ham : ℝ → (∀ i, AddCircle (p i)) → ℝ}
        (hXH : ∀ t, (torusSymplecticForm p).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • torusCos p) → ∀ j : ℕ,
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX (isSymplectic_torusSymplecticForm p) hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = (j : ℤ) - Fintype.card ι}.encard =
          (Fintype.card (ι ⊕ ι)).choose j := by
  obtain ⟨ε₀, hε₀, h⟩ := CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount
    (isSymplectic_torusSymplecticForm p) hc (isMorse_torusCos p)
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε j ↦ ?_⟩
  have hn : finrank ℝ (ι ⊕ ι → ℝ) / 2 = Fintype.card ι := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  have hj := h ε hε hεle hX hXH hHam hHamε j
  rw [hn, criticalCount_torusCos] at hj
  exact hj

/-- **The graded generators of a small Morse Hamiltonian on the two-torus.** On the standard
symplectic two-torus, for `ι` with a single element, there is `ε₀ > 0` such that for
`0 < ε ≤ ε₀` the Hamiltonian `ε • torusCos p` has, capped by the constant disc, one contractible
`1`-periodic orbit of grading `-1`, two of grading `0` and one of grading `1`: the ranks of
`H_0(T²)`, `H_1(T²)` and `H_2(T²)`. -/
theorem exists_pos_forall_encard_grading_const_torusCos_of_card_eq_one
    (hι : Fintype.card ι = 1) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ∀ i, AddCircle (p i)) →
          TangentSpace (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
          (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)).tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × (∀ i, AddCircle (p i)) ↦
            (⟨q.2, X q.1 q.2⟩ : TangentBundle (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) _)))
        {Ham : ℝ → (∀ i, AddCircle (p i)) → ℝ}
        (hXH : ∀ t, (torusSymplecticForm p).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • torusCos p) →
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX (isSymplectic_torusSymplecticForm p) hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = -1}.encard = 1 ∧
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX (isSymplectic_torusSymplecticForm p) hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = 0}.encard = 2 ∧
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          CappedOrbit.grading hX (isSymplectic_torusSymplecticForm p) hXH hHam hc
            ⟨x, OrbitCapClass.const ω c hx⟩ = 1}.encard = 1 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_encard_grading_const_torusCos p hc
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε ↦ ?_⟩
  have hj := h ε hε hεle hX hXH hHam hHamε
  simp only [Fintype.card_sum, hι] at hj
  refine ⟨?_, ?_, ?_⟩
  · simpa using hj 0
  · simpa using hj 1
  · simpa using hj 2

end TauCeti.Floer
