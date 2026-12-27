/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Intertwiner
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner

/-!
# Conjugacy of orthogonal and symplectic triples under isometries

Let `B` be a nondegenerate symmetric or alternating bilinear form on a finite-dimensional space
`V` over an algebraically closed field `K` of characteristic zero. Two zero-inclusive triples in the
orthogonal or symplectic Lie algebra `skewAdjointLieSubalgebra B` are conjugate under the isometry
group of `B`, that is under `O(V, B)` or `Sp(V, B)`, exactly when their weight filtrations on `V`
have the same dimensions
(`TauCeti.IsSl2TripleOrZero.finrank_weightFiltration_eq_iff_exists_isometry`). Equivalently, the
triples have isomorphic restrictions to `V`, or their nilpositive elements have the same Jordan
type.

In the symplectic case the isometry group acts by inner automorphisms, so this is also inner
conjugacy; see `TauCeti/Algebra/Lie/Sl2/TripleOrZero/Recognition.lean`. In the orthogonal case it is
not: an isometry of determinant `-1` need not act by an inner automorphism. In positive dimension,
for Jordan types with only even parts the class under `O(V, B)` splits into two classes under
`SO(V, B)`. On the zero space the zero triple forms a single class.

## References

* D. Matvieievskyi, *On the affinization of a nilpotent orbit cover*, arXiv:2003.09356,
  Proposition 2.1.1 and the paragraph after it.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Lemma 10.9.
-/

public section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.IsSl2TripleOrZero

variable {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

/-- **Weight filtrations classify triples up to isometry.** Let `B` be a nondegenerate bilinear
form with `B y x = ε * B x y`; so `B` is symmetric for `ε = 1` and alternating for `ε = -1`. Two
zero-inclusive triples of skew-adjoint endomorphisms have weight filtrations of the same dimensions
on `V` if and only if conjugation by an isometry of `B` carries one to the other. -/
theorem finrank_weightFiltration_eq_iff_exists_isometry (hB : B.Nondegenerate) {ε : K}
    (hε : ∀ x y, B y x = ε * B x y) {h e f h' e' f' : skewAdjointLieSubalgebra B}
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f') :
    (∀ i : ℤ, finrank K (weightFiltration K h V i) = finrank K (weightFiltration K h' V i)) ↔
      ∃ g ∈ B.isometryGroup, g.conj (h : End K V) = h' ∧ g.conj (e : End K V) = e' ∧
        g.conj (f : End K V) = f' := by
  have hconj (g : V ≃ₗ[K] V) (X Y : skewAdjointLieSubalgebra B) :
      g.conj (X : End K V) = Y ↔ ∀ v, g ((X : End K V) v) = (Y : End K V) (g v) := by
    refine ⟨fun hXY v ↦ by simp [← hXY, LinearEquiv.conj_apply], fun hXY ↦ LinearMap.ext fun v ↦ ?_⟩
    simpa [LinearEquiv.conj_apply] using hXY (g.symm v)
  simp only [hconj, t.finrank_weightFiltration_eq_iff_exists_intertwiner t',
    LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨g, _, hgh, hge, hgf⟩ ↦ ⟨g, fun v ↦ ⟨hgh v, hge v, hgf v⟩⟩⟩
  -- The three operators are skew-adjoint, so the intertwiner respects their adjoints.
  have hskew (X : skewAdjointLieSubalgebra B) :
      LinearMap.IsAdjointPair B B (X : End K V) (-X : End K V) := fun x y ↦ by
    simpa using skewAdjointLieSubalgebra.apply_left X x y
  let T : Fin 3 → skewAdjointLieSubalgebra B := ![h, e, f]
  let T' : Fin 3 → skewAdjointLieSubalgebra B := ![h', e', f']
  have huT (i : Fin 3) (v : V) : u ((T i : End K V) v) = (T' i : End K V) (u v) := by
    fin_cases i
    exacts [(hu v).1, (hu v).2.1, (hu v).2.2]
  obtain ⟨g, hg⟩ := LinearMap.BilinForm.exists_isometryEquiv_of_intertwine two_ne_zero hB hB hε hε
    (fun i ↦ hskew (T i)) (fun i ↦ hskew (T' i)) u huT fun i v ↦ by simp [huT]
  exact ⟨g.toLinearEquiv, LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ g.map_app y x,
    hg 0, hg 1, hg 2⟩

end TauCeti.IsSl2TripleOrZero
