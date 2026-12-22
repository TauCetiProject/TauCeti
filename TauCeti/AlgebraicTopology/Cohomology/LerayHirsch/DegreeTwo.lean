/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
import TauCeti.Algebra.DirectSum.Pow

/-!
# The Leray–Hirsch basis of the powers of a class of degree two

Let `p : E ⟶ B` be a map, `K` a commutative ring and `c ∈ H²(E; K)` a class for which the
Leray–Hirsch map of the powers `1, c, …, cᴺ` is bijective in degree `2 (N + 1)`, as for a bundle
with fibre `CPᴺ` and a class restricting to a generator on the fibres
(`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace`).
Then every class `y ∈ H^{2 (N + 1)}(E; K)` has unique coordinates `bᵢ ∈ H^{2 (i + 1)}(B; K)`,
`i ≤ N`, with

`y = ∑_{i ≤ N} p^* bᵢ c^{N - i}`

in the commutative ring `⨁ i, H²ⁱ(E; K)` of classes of even degree
(`TopCat.existsUnique_sum_evenSingularCohomologyAlgHom_mul_pow_eq`): only the classes of positive
even degree of `B` occur, since the exponents are at most `N`. For `y = c^{N + 1}` this is the monic
relation satisfied by `c`, from which the Chern classes of a complex vector bundle are read off.

## Main results

* `TopCat.of_evenSingularCohomology_singularCohomologyPow`: the cup powers of a class of degree two
  are its powers in the even cohomology ring.
* `TopCat.existsUnique_sum_evenSingularCohomologyAlgHom_mul_pow_eq`: the coordinates of a class of
  degree `2 (N + 1)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.1 (the Leray–Hirsch theorem).
* A. Hatcher, *Vector Bundles and K-Theory*, §3.1 (the relation defining the Chern classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped DirectSum

universe w

namespace TopCat

variable {K : Type w} [CommRing K]

/-- The cohomology `Hⁿ(X; K)` with unit coefficients, as a type. -/
private abbrev UnitCohomology (K : Type w) [CommRing K] (X : TopCat.{w}) (n : ℕ) : Type w :=
  X.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n

/-- In the even cohomology ring, the cup power `cⁱ ∈ H²ⁱ(X; K)` of a class `c` of degree two is the
`i`-th power of `c`. -/
theorem of_evenSingularCohomology_singularCohomologyPow {X : TopCat.{w}}
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 2) (i : ℕ) :
    DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) i (singularCohomologyPow c i (mul_comm i 2)) =
      DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) 1 c ^ i := by
  rw [singularCohomologyPow_eq_of_one_pow_apply]
  exact (DirectSum.of_one_pow_eq_of_apply (A := fun i ↦ UnitCohomology K X (2 * i)) c i).symm

/-- In the even cohomology ring, a cup product of classes of degrees `2 i` and `2 j`, in any degree
`2 n` with `2 i + 2 j = 2 n`, is their product. -/
private theorem of_even_singularCup {X : TopCat.{w}} {i j n : ℕ} (h : 2 * i + 2 * j = 2 * n)
    (a : UnitCohomology K X (2 * i)) (b : UnitCohomology K X (2 * j)) :
    DirectSum.of (fun i ↦ UnitCohomology K X (2 * i)) n
        (X.singularCup K (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) h a b) =
      DirectSum.of (fun i ↦ UnitCohomology K X (2 * i)) i a *
        DirectSum.of (fun i ↦ UnitCohomology K X (2 * i)) j b := by
  obtain rfl : i + j = n := by omega
  exact (of_mul_of_evenSingularCohomology X a b).symm

/-- The index set of the Leray–Hirsch decomposition of `H^{2 (N + 1)}(E; K)` in the powers
`1, c, …, cᴺ` of a class of degree two. -/
private abbrev Index (N : ℕ) : Type :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * (N + 1)}, {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1}

/-- The summand holding the coefficient of `c^{N - i}`, a class of degree `2 (i + 1)` of the
base. -/
private abbrev index {N : ℕ} (i : Fin (N + 1)) : Index N :=
  ⟨⟨(2 * (N - i), 2 * (i + 1)), by have := i.isLt; dsimp only; omega⟩, ⟨N - i, Nat.sub_le N i, rfl⟩⟩

private theorem index_injective {N : ℕ} : Function.Injective (index (N := N)) := fun i i' h ↦ by
  have := congrArg (fun j : Index N ↦ j.1.val.2) h
  exact Fin.ext (by simpa [index] using this)

/-- Every summand holds the coefficient of a power `c^{N - i}` with `i ≤ N`. -/
private theorem index_surjective {N : ℕ} : Function.Surjective (index (N := N)) := by
  rintro ⟨⟨⟨d, q⟩, h⟩, ⟨k, hk, hd⟩⟩
  dsimp only at h hd
  subst hd
  obtain ⟨i, hi, rfl⟩ : ∃ i, i ≤ N ∧ k = N - i := ⟨N - k, by omega, by omega⟩
  obtain rfl : q = 2 * (i + 1) := by omega
  exact ⟨⟨i, by omega⟩, rfl⟩

variable {E B : TopCat.{w}} (p : E ⟶ B)

/-- The Leray–Hirsch vector whose coordinate at `c^{N - i}` is `b i`. -/
private def vector {N : ℕ} (b : ∀ i : Fin (N + 1), UnitCohomology K B (2 * (i + 1))) :
    ⨁ j : Index N, UnitCohomology K B j.1.val.2 :=
  ∑ i, DirectSum.lof K _ (fun j : Index N ↦ UnitCohomology K B j.1.val.2) (index i) (b i)

private theorem vector_apply {N : ℕ} (b : ∀ i : Fin (N + 1), UnitCohomology K B (2 * (i + 1)))
    (i : Fin (N + 1)) : vector b (index i) = b i := by
  rw [vector, DirectSum.sum_apply, Finset.sum_eq_single i]
  · exact DirectSum.lof_apply _ _ _
  · intro i' _ hi'
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    exact fun h ↦ hi' (index_injective h).symm
  · simp

/-- The Leray–Hirsch map sends the vector with coordinates `b i` to `∑ p^* bᵢ c^{N - i}`. -/
private theorem of_lerayHirsch_vector {N : ℕ} (c : UnitCohomology K E 2)
    (b : ∀ i : Fin (N + 1), UnitCohomology K B (2 * (i + 1))) :
    DirectSum.of (fun i ↦ (E.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) (N + 1)
        (lerayHirsch p (2 * (N + 1)) (fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
          singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) (vector b)) =
      ∑ i : Fin (N + 1), evenSingularCohomologyAlgHom p (DirectSum.of (fun i ↦
          (B.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) (2 * i) :
            Type w)) (i + 1) (b i)) * DirectSum.of (fun i ↦ (E.singularCohomology
          (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) 1 c ^ (N - i) := by
  rw [vector, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evenSingularCohomologyAlgHom_of, ← of_evenSingularCohomology_singularCohomologyPow]
  exact (congrArg _ (lerayHirsch_lof _ _ _ _ _ _ _ _)).trans (of_even_singularCup _ _ _)

/-- **Coordinates in the powers of a class of degree two.** If the Leray–Hirsch map of the powers
`1, c, …, cᴺ` of `c ∈ H²(E; K)` is bijective in degree `2 (N + 1)`, then every class
`y ∈ H^{2 (N + 1)}(E; K)` is `∑_{i ≤ N} p^* bᵢ c^{N - i}` in the even cohomology ring of `E` for
unique classes `bᵢ ∈ H^{2 (i + 1)}(B; K)`. -/
theorem existsUnique_sum_evenSingularCohomologyAlgHom_mul_pow_eq {N : ℕ}
    (c : E.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 2)
    (hc : Function.Bijective (lerayHirsch p (2 * (N + 1)) fun d
      (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)))
    (y : E.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) (2 * (N + 1))) :
    ∃! b : ∀ i : Fin (N + 1), B.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) (2 * (i + 1)),
      ∑ i : Fin (N + 1), evenSingularCohomologyAlgHom p (DirectSum.of (fun i ↦
          (B.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) (2 * i) :
            Type w)) (i + 1) (b i)) * DirectSum.of (fun i ↦ (E.singularCohomology
          (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) 1 c ^ (N - i) =
        DirectSum.of (fun i ↦ (E.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) (2 * i) : Type w)) (N + 1) y := by
  obtain ⟨v, rfl⟩ := hc.2 y
  -- A vector is that of its coordinates, since every summand is one of the `index i`.
  have hv : vector (fun i ↦ v (index i)) = v := by
    ext j
    obtain ⟨i, rfl⟩ := index_surjective j
    rw [vector_apply (fun i ↦ v (index i))]
  refine ⟨fun i ↦ v (index i), ?_, fun b hb ↦ ?_⟩
  · exact (of_lerayHirsch_vector p c _).symm.trans (by rw [hv])
  · have h := (of_lerayHirsch_vector p c b).trans hb
    have h' := hc.1 (DirectSum.of_injective (β := fun i ↦ UnitCohomology K E (2 * i)) _ h)
    exact funext fun i ↦ by rw [← h', vector_apply]

end TopCat
