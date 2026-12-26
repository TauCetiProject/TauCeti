/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The characteristic polynomial and semilinear maps

Let `σ : R →+* S` be a homomorphism of commutative rings, let `M` and `N` be free modules of the
same finite rank over `R` and `S`, and let `F : M → N` be a `σ`-semilinear map whose range spans
`N`, that is, whose linearization `S ⊗ M → N` is bijective. If `F` intertwines an endomorphism `f`
of `M` with an endomorphism `g` of `N`, then `g` has the matrix `σ(A)` in the image of a basis in
which `f` has the matrix `A`. So the characteristic polynomial of `g` is the image of that of `f`
under `σ`.

For `M = N` and `f = g` this says that `σ` fixes the coefficients of the characteristic polynomial
of each endomorphism that commutes with `F`. This is how the characteristic polynomial of an
endomorphism of an isocrystal, or of the Sen operator of a `(φ, Γ)`-module, descends to the fixed
ring.

## Main results

* `LinearMap.charpoly_eq_map_of_comp_eq`: the characteristic polynomials of intertwined
  endomorphisms.
* `LinearMap.trace_eq_map_of_comp_eq` and `LinearMap.det_eq_map_of_comp_eq`: the same for the trace
  and the determinant.
* `LinearMap.charpoly_mem_lifts_of_forall_comp_eq`: the characteristic polynomial of an endomorphism
  that commutes with a family of semilinear maps has its coefficients in the common fixed ring.

## References

* S. Sen, *Continuous cohomology and p-adic Galois representations*, Invent. Math. 62 (1980),
  89–116.
-/

public section

open Module Polynomial Submodule

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module S N] [Module.Free S N] [Module.Finite S N]

omit [Module.Free S N] [Module.Finite S N] in
/-- Bases of the source and the target of a semilinear map with spanning range in which intertwined
endomorphisms have the matrices `A` and `σ(A)`. -/
private theorem exists_basis_toMatrix_eq_map [Nontrivial S] {F : M →ₛₗ[σ] N}
    (hF : span S (Set.range F) = ⊤)
    (hrank : finrank R M = finrank S N) {f : M →ₗ[R] M} {g : N →ₗ[S] N}
    (h : ∀ x, F (f x) = g (F x)) :
    ∃ (b : Basis (Fin (finrank S N)) R M) (c : Basis (Fin (finrank S N)) S N),
      toMatrix c c g = (toMatrix b b f).map σ := by
  have := σ.domain_nontrivial
  let b : Basis (Fin (finrank S N)) R M := finBasisOfFinrankEq R M hrank
  have hspan : ⊤ ≤ span S (Set.range (F ∘ b)) := by
    rw [← hF, span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smulₛₗ]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  let c : Basis (Fin (finrank S N)) S N :=
    .mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Fintype.card_fin _)) hspan
  have hc (i) : c i = F (b i) := Basis.mk_apply ..
  refine ⟨b, c, ?_⟩
  ext i j
  have hj : g (c j) = ∑ k, σ (toMatrix b b f k j) • c k := by
    rw [hc, ← h, ← b.sum_repr (f (b j)), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smulₛₗ, hc, toMatrix_apply]
  rw [toMatrix_apply, hj, c.repr_sum_self, Matrix.map_apply]

variable {F : M →ₛₗ[σ] N} (hF : span S (Set.range F) = ⊤) (hrank : finrank R M = finrank S N)
  {f : M →ₗ[R] M} {g : N →ₗ[S] N} (h : ∀ x, F (f x) = g (F x))

include hF hrank h

/-- **Characteristic polynomials of intertwined endomorphisms.** If a `σ`-semilinear map with
spanning range between free modules of the same finite rank intertwines `f` with `g`, then the
characteristic polynomial of `g` is the image under `σ` of that of `f`. -/
theorem charpoly_eq_map_of_comp_eq : g.charpoly = f.charpoly.map σ := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim _ _
  obtain ⟨b, c, hbc⟩ := exists_basis_toMatrix_eq_map hF hrank h
  rw [← charpoly_toMatrix g c, hbc, ← charpoly_toMatrix f b, Matrix.charpoly_map]

omit [Module.Free S N] [Module.Finite S N] in
/-- The trace of `g` is the image under `σ` of the trace of `f`, if a `σ`-semilinear map with
spanning range intertwines `f` with `g`. -/
theorem trace_eq_map_of_comp_eq : trace S N g = σ (trace R M f) := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim _ _
  obtain ⟨b, c, hbc⟩ := exists_basis_toMatrix_eq_map hF hrank h
  rw [trace_eq_matrix_trace S c, hbc, trace_eq_matrix_trace R b, AddMonoidHom.map_trace]

omit [Module.Free S N] [Module.Finite S N] in
/-- The determinant of `g` is the image under `σ` of the determinant of `f`, if a `σ`-semilinear
map with spanning range intertwines `f` with `g`. -/
theorem det_eq_map_of_comp_eq : LinearMap.det g = σ (LinearMap.det f) := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim _ _
  obtain ⟨b, c, hbc⟩ := exists_basis_toMatrix_eq_map hF hrank h
  rw [← det_toMatrix c, hbc, ← det_toMatrix b, RingHom.map_det, RingHom.mapMatrix_apply]

omit hF hrank h

/-- **Descent of the characteristic polynomial.** If an endomorphism `f` commutes with semilinear
maps `F i` whose ranges span, for instance the operators of a semilinear group action, and if each
element of `R` that all the ring endomorphisms `σ i` fix comes from `A`, then the characteristic
polynomial of `f` comes from a polynomial over `A`. -/
theorem charpoly_mem_lifts_of_forall_comp_eq {A ι : Type*} [CommRing A] {j : A →+* R}
    {σ : ι → R →+* R} (hj : ∀ r, (∀ i, σ i r = r) → r ∈ j.range) {F : ∀ i, M →ₛₗ[σ i] M}
    (hF : ∀ i, span R (Set.range (F i)) = ⊤) {f : M →ₗ[R] M} (h : ∀ i x, F i (f x) = f (F i x)) :
    f.charpoly ∈ lifts j := by
  refine (lifts_iff_coeff_lifts _).2 fun n ↦ hj _ fun i ↦ ?_
  rw [← coeff_map, ← charpoly_eq_map_of_comp_eq (hF i) rfl (h i)]

end LinearMap
