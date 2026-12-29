/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# The characteristic polynomial and semilinear maps

Let `σ : R →+* S` be a homomorphism of commutative rings, let `M` and `N` be free modules of the
same finite rank over `R` and `S`, and let `F : M → N` be a `σ`-semilinear map whose range spans
`N`. If `F` intertwines an endomorphism `f` of `M` with an endomorphism `g` of `N`, then the
characteristic polynomial of `g` is the image under `σ` of that of `f`. The same holds for the trace
(`LinearMap.trace_eq_map_of_comp_eq`) and the determinant (`LinearMap.det_eq_map_of_comp_eq`).

For `M = N` and `f = g` this says that `σ` fixes the coefficients of the characteristic polynomial
of each endomorphism that commutes with a `σ`-semilinear map whose range spans `M`. This is how the
characteristic polynomial of an endomorphism of an isocrystal, or of the Sen operator of a
`(φ, Γ)`-module, descends to the fixed ring.

## Main results

* `LinearMap.charpoly_eq_map_of_comp_eq`: the characteristic polynomials of endomorphisms
  intertwined by a semilinear map with spanning range between free modules of the same finite rank.
* `LinearMap.charpoly_mem_lifts_of_forall_comp_eq`: if an endomorphism of a finite free module
  commutes with a family of semilinear maps, each with spanning range, and the common fixed elements
  of their ring endomorphisms come from a semiring `A`, then its characteristic polynomial comes
  from a polynomial over `A`.

## References

* S. Sen, *Continuous cohomology and p-adic Galois representations*, Invent. Math. 62 (1980),
  89–116.
-/

public section

open Module Polynomial Submodule

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **Characteristic polynomials of intertwined endomorphisms.** Let `F : M → N` be a `σ`-semilinear
map between free modules of the same finite rank over commutative rings `R` and `S`, and let the
range of `F` span `N`. If `F` intertwines an endomorphism `f` of `M` with an endomorphism `g` of
`N`, then the characteristic polynomial of `g` is the image under `σ` of that of `f`. -/
theorem charpoly_eq_map_of_comp_eq {S N : Type*} [CommRing S] {σ : R →+* S} [AddCommGroup N]
    [Module S N] [Module.Free S N] [Module.Finite S N] {F : M →ₛₗ[σ] N}
    (hF : span S (Set.range F) = ⊤) (hrank : finrank R M = finrank S N) {f : M →ₗ[R] M}
    {g : N →ₗ[S] N} (h : ∀ x, g (F x) = F (f x)) : g.charpoly = f.charpoly.map σ := by
  let b := Free.chooseBasis R M
  obtain ⟨c, -, hc⟩ := b.exists_basis_toMatrix_eq_map hF hrank h
  rw [← charpoly_toMatrix g c, hc, ← charpoly_toMatrix f b, Matrix.charpoly_map]

/-- **Descent of the characteristic polynomial.** Let `f` be an endomorphism of a finite free module
over a commutative ring `R`. Suppose that `f` commutes with `σ i`-semilinear maps `F i`, each of
whose ranges spans the module, for instance the operators of a semilinear group action. If each
element of `R` that all the ring endomorphisms `σ i` fix is in the image of `j : A → R`, then the
characteristic polynomial of `f` is the image under `j` of a polynomial over `A`. -/
theorem charpoly_mem_lifts_of_forall_comp_eq {A ι : Type*} [Semiring A] {j : A →+* R}
    {σ : ι → R →+* R} (hj : ∀ r, (∀ i, σ i r = r) → r ∈ Set.range j) {F : ∀ i, M →ₛₗ[σ i] M}
    (hF : ∀ i, span R (Set.range (F i)) = ⊤) {f : M →ₗ[R] M} (h : ∀ i x, f (F i x) = F i (f x)) :
    f.charpoly ∈ lifts j :=
  mem_lifts_of_forall_map_eq (S := Set.range σ) (fun r hr ↦ hj r (Set.forall_mem_range.1 hr)) <|
    Set.forall_mem_range.2 fun i ↦ (charpoly_eq_map_of_comp_eq (hF i) rfl (h i)).symm

end LinearMap
