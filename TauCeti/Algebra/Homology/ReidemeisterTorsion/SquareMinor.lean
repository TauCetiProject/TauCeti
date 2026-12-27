/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Data.Fin.Sum
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The square-minor formula for Reidemeister torsion

Let `C` be a `ℤ`-graded chain complex of vector spaces over a field `F`, with ordered bases
`c i` of each `C.X i`. Split each basis into a first block `Eᵢ` of `q i` vectors followed by a
second block `Dᵢ` of `p i` vectors, so that `n i = q i + p i`, and assume `p (j + 1) = q j`: the
block `Dⱼ₊₁` of `Cⱼ₊₁` has as many vectors as the block `Eⱼ` of `Cⱼ`. The *square minor*
`HomologicalComplex.torsionMinor c hn hpq j` is the square matrix of the differential
`d : Cⱼ₊₁ → Cⱼ` restricted to the span of `Dⱼ₊₁` and followed by the coordinate projection onto
the span of `Eⱼ`; its rows are indexed by `Eⱼ` and its columns by `Dⱼ₊₁`. The differential itself
need not map `Dⱼ₊₁` into the span of `Eⱼ`.

If every square minor is invertible, then `C` is acyclic
(`HomologicalComplex.acyclic_of_det_torsionMinor_ne_zero`): in each degree `j` the boundaries
`d (Dⱼ₊₁)` and the vectors `Dⱼ` form a basis of `Cⱼ`, whose matrix with respect to `c j` is
block triangular with diagonal blocks the square minor and the identity. Conversely, the bases of
an acyclic complex can be reordered so that every square minor is invertible
(`HomologicalComplex.exists_det_squareMinor_reindex_ne_zero`): take for `Dⱼ` basis vectors whose
classes form a basis of the quotient of `Cⱼ` by the boundaries. So a complex is acyclic exactly when
it has a nonvanishing square-minor chart after reordering its bases
(`HomologicalComplex.acyclic_iff_exists_det_torsionMinor_ne_zero`). Applied to these boundary
bases and to the lifts `Dⱼ₊₁`, the defining alternating product of the torsion becomes a product of
minors. For a bounded complex this gives the *square-minor formula*
(`HomologicalComplex.reidemeisterTorsion_eq_finprod_det_torsionMinor`)

`τ(C) = ∏ⱼ det (Aⱼ) ^ ((-1) ^ (j + 1))`,

where `Aⱼ = torsionMinor c hn hpq j` is the square minor of `d : Cⱼ₊₁ → Cⱼ`. There is no
additional sign when each `Eᵢ` precedes `Dᵢ` in the basis `c i`. Coordinate blocks in any other
position are obtained by reordering the bases, which multiplies the torsion by the product of the
signs of the reorderings (`HomologicalComplex.reidemeisterTorsion_reindex`). For a complex
concentrated in two consecutive degrees `i = j + 1` and `j`, the only nontrivial minor is the
matrix of the differential itself, so `τ = det (d) ^ ((-1) ^ i)`, with `0 ^ (±1) = 0` covering the
complex that is not acyclic (`HomologicalComplex.reidemeisterTorsion_eq_det_zpow`). In degrees `1`
and `0` this is the normalization `τ = det (d)⁻¹`
(`HomologicalComplex.reidemeisterTorsion_eq_inv_det`). When both terms
have rank one and the differential is multiplication by `a`, the torsion is `a⁻¹`
(`HomologicalComplex.reidemeisterTorsion_eq_inv_of_rank_one`).

The arguments only involve one differential `Cⱼ → Cᵢ` at a time, so they are first carried out
for a complex of any shape and two arbitrary degrees, with the condition `p j = q i` as a
hypothesis. The two-periodic square-minor formula in
`TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.SquareMinor` uses the same API.

## Main definitions

* `HomologicalComplex.squareMinor`: for a complex of any shape, the square minor of the
  differential `Cⱼ → Cᵢ`, with columns the last `p j` basis vectors of `Cⱼ` and rows the first
  `q i` coordinates of `Cᵢ`.
* `HomologicalComplex.squareMinorLift`, `HomologicalComplex.squareMinorBoundaryBasis`: the columns
  of the square minor, and their images under the differential, which form a basis of the
  boundaries when the square minors are invertible.
* `HomologicalComplex.torsionMinor`: the square minor of the differential `Cⱼ₊₁ → Cⱼ` of a
  `ℤ`-graded chain complex.

## Main results

* `HomologicalComplex.exactAt_of_det_squareMinor_ne_zero`: a complex is exact in a degree where
  the square minors of the incoming and outgoing differentials are invertible.
* `HomologicalComplex.torsionBracket_eq_det_squareMinor`: the bracket of the boundary bases
  `squareMinorBoundaryBasis` and the lifts `squareMinorLift` is the determinant of a square minor.
* `HomologicalComplex.acyclic_of_det_torsionMinor_ne_zero`: a complex whose square minors are all
  invertible is acyclic.
* `HomologicalComplex.exists_det_squareMinor_reindex_ne_zero`: conversely, for a shape whose
  differentials go from `i + 1` to `i`, the bases of an acyclic complex can be reordered so that
  all square minors are invertible.
* `HomologicalComplex.acyclic_iff_exists_det_torsionMinor_ne_zero`: a `ℤ`-graded complex is
  acyclic exactly when its square minors are invertible after reordering its bases.
* `HomologicalComplex.reidemeisterTorsion_eq_finprod_det_torsionMinor`: the square-minor formula.
* `HomologicalComplex.reidemeisterTorsion_eq_det_zpow`: a complex concentrated in two consecutive
  degrees `i = j + 1` and `j` has torsion `det (d) ^ ((-1) ^ i)`.
* `HomologicalComplex.reidemeisterTorsion_eq_inv_det`: a complex concentrated in degrees `1` and
  `0` has torsion the inverse of the determinant of its differential.
* `HomologicalComplex.reidemeisterTorsion_eq_inv_of_rank_one`: a complex with one basis vector in
  each of the degrees `1` and `0`, and none elsewhere, whose differential is multiplication by `a`,
  has torsion `a⁻¹`.

## References

* V. Turaev, *Introduction to Combinatorial Torsions*, Birkhäuser 2001, Chapter I, Section 2
  (matrices and τ-chains).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, Appendix A, Proposition A.2 (existence of invertible minors for acyclic complexes).
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F]

section General

/-! ### The square minor of a differential between two degrees

For a complex of any shape, the arguments only involve a single differential `d : Cⱼ → Cᵢ`
between two based spaces, so they are stated for two arbitrary degrees `i` and `j` with the
condition `p j = q i` as a hypothesis. This avoids rewriting degrees such as `i + 1 + 1` inside
dependent types and serves both `ℤ`-graded and two-periodic complexes. -/

variable {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat F) cs}
  {n q p : ι → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, n i = q i + p i)

/-- The square minor of the differential `d : Cⱼ → Cᵢ` in the bases `c j` and `c i`, each split
by `hn` into a first block `E` of `q` vectors followed by a second block `D` of `p` vectors: its
entry at `(r, k)` is the coordinate along the `r`-th vector of `Eᵢ` of the image under `d` of the
`k`-th vector of `Dⱼ`. It is square because `p j = q i`. -/
def squareMinor (i j : ι) (h : p j = q i) : Matrix (Fin (q i)) (Fin (q i)) F :=
  (LinearMap.toMatrix (c j) (c i) (C.d j i).hom).submatrix
    (fun r ↦ Fin.cast (hn i).symm (Fin.castAdd (p i) r))
    (fun k ↦ Fin.cast (hn j).symm (Fin.natAdd (q j) (Fin.cast h.symm k)))

/-- The entries of the square minor `squareMinor c hn i j h`. -/
@[simp]
theorem squareMinor_apply (i j : ι) (h : p j = q i) (r k : Fin (q i)) :
    squareMinor c hn i j h r k = (c i).repr ((C.d j i).hom (c j
      (Fin.cast (hn j).symm (Fin.natAdd (q j) (Fin.cast h.symm k)))))
      (Fin.cast (hn i).symm (Fin.castAdd (p i) r)) :=
  LinearMap.toMatrix_apply ..

/-- The vectors of the block `Dⱼ` of the basis `c j`, indexed by `Fin (q i)`: the columns of the
square minor `squareMinor c hn i j h`, whose images under `d : Cⱼ → Cᵢ` are the boundary basis
`squareMinorBoundaryBasis` of `Bᵢ`. -/
def squareMinorLift (i j : ι) (h : p j = q i) (r : Fin (q i)) : C.X j :=
  c j (Fin.cast (hn j).symm (Fin.natAdd (q j) (Fin.cast h.symm r)))

/-- The lift `squareMinorLift c hn i j h r` is the vector of `c j` indexing the `r`-th column of
the square minor `squareMinor c hn i j h`. -/
@[simp]
theorem squareMinorLift_apply (i j : ι) (h : p j = q i) (r : Fin (q i)) :
    squareMinorLift c hn i j h r =
      c j (Fin.cast (hn j).symm (Fin.natAdd (q j) (Fin.cast h.symm r))) :=
  (rfl)

/-- The splitting of the basis indices of `C.X i` into the first `q i` and the last `p i`. -/
private def splitEquiv (i : ι) : Fin (q i) ⊕ Fin (p i) ≃ Fin (n i) :=
  finSumFinEquiv.trans (finCongr (hn i).symm)

private theorem splitEquiv_inl (i : ι) (r : Fin (q i)) :
    splitEquiv hn i (.inl r) = Fin.cast (hn i).symm (Fin.castAdd (p i) r) :=
  rfl

private theorem splitEquiv_inr (i : ι) (k : Fin (p i)) :
    splitEquiv hn i (.inr k) = Fin.cast (hn i).symm (Fin.natAdd (q i) k) :=
  rfl

private theorem splitEquiv_symm_cast_natAdd (i : ι) (k : Fin (p i)) :
    (splitEquiv hn i).symm (Fin.cast (hn i).symm (Fin.natAdd (q i) k)) = .inr k := by
  rw [← splitEquiv_inr hn, Equiv.symm_apply_apply]

/-- The family of `Cᵢ` made of the boundaries `d (Dⱼ)` followed by the block `Dᵢ` of `c i`. -/
private def minorFamily (i j : ι) (h : p j = q i) : Fin (q i) ⊕ Fin (p i) → C.X i :=
  Sum.elim (fun r ↦ (C.d j i).hom (squareMinorLift c hn i j h r))
    fun k ↦ c i (splitEquiv hn i (.inr k))

/-- The determinant of `minorFamily` with respect to `c i`, with its indices split, is that of the
square minor: the matrix is block lower triangular with diagonal blocks the minor and the
identity. -/
private theorem det_minorFamily (i j : ι) (h : p j = q i) :
    ((c i).reindex (splitEquiv hn i).symm).det (minorFamily c hn i j h) =
      (squareMinor c hn i j h).det := by
  classical
  rw [Basis.det_apply]
  have : ((c i).reindex (splitEquiv hn i).symm).toMatrix (minorFamily c hn i j h) =
      Matrix.fromBlocks (squareMinor c hn i j h) 0
        ((LinearMap.toMatrix (c j) (c i) (C.d j i).hom).submatrix
          (fun k ↦ splitEquiv hn i (.inr k))
          (fun r ↦ splitEquiv hn j (.inr (Fin.cast h.symm r)))) 1 := by
    ext (r | k) (r' | k')
    · simp [Basis.toMatrix_apply, minorFamily, splitEquiv_inl, splitEquiv_inr]
    · simp [Basis.toMatrix_apply, minorFamily]
    · simp [Basis.toMatrix_apply, minorFamily, LinearMap.toMatrix_apply,
        splitEquiv_inr]
    · simp [Basis.toMatrix_apply, minorFamily, Finsupp.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- The bracket in degree `j` of a boundary basis `b₁` of `Bⱼ = d (Cᵢ)` made of the images of the
lifts `squareMinorLift c hn j i h₁`, followed by the lifts `squareMinorLift c hn k j h₂` of a basis
`b₀` of `d (Cⱼ)`, is the determinant of the square minor of `d : Cᵢ → Cⱼ`. -/
theorem torsionBracket_eq_det_squareMinor {i j k : ι} (hi : cs.prev j = i) (hk : cs.next j = k)
    (hex : C.ExactAt j) {h₁ : p i = q j} {h₂ : p j = q k}
    (b₁ : Basis (Fin (q j)) F (LinearMap.range (C.d i j).hom))
    (b₀ : Basis (Fin (q k)) F (LinearMap.range (C.d j k).hom))
    (hb₁ : ∀ r, (b₁ r : C.X j) = (C.d i j).hom (squareMinorLift c hn j i h₁ r))
    (hs : ∀ l, (C.d j k).hom (squareMinorLift c hn k j h₂ l) = b₀ l) :
    torsionBracket c hi hk hex b₁ b₀ (squareMinorLift c hn k j h₂) hs =
      (squareMinor c hn j i h₁).det := by
  have hn' : n j = q j + q k := by rw [hn, h₂]
  have hfam : Fin.append (fun r ↦ (b₁ r : C.X j)) (squareMinorLift c hn k j h₂) ∘ Fin.cast hn' =
      minorFamily c hn j i h₁ ∘ (splitEquiv hn j).symm := by
    ext l
    obtain ⟨m | m, rfl⟩ := (splitEquiv hn j).surjective l
    · have : Fin.cast hn' (splitEquiv hn j (.inl m)) = Fin.castAdd (q k) m :=
        Fin.ext (by simp [splitEquiv_inl])
      simp [this, hb₁, minorFamily]
    · have : Fin.cast hn' (splitEquiv hn j (.inr m)) = Fin.natAdd (q j) (Fin.cast h₂ m) :=
        Fin.ext (by simp [splitEquiv_inr])
      rw [Function.comp_apply, Function.comp_apply, this, Fin.append_right,
        Equiv.symm_apply_apply]
      simp [minorFamily, splitEquiv_inr]
  rw [torsionBracket_eq_det_append c _ _ _ _ _ _ _ hn', hfam, ← Basis.det_reindex,
    det_minorFamily]

variable {c hn}

private theorem basis_minorFamily {i j : ι} {h : p j = q i}
    (hA : (squareMinor c hn i j h).det ≠ 0) :
    LinearIndependent F (minorFamily c hn i j h) ∧
      Submodule.span F (Set.range (minorFamily c hn i j h)) = ⊤ :=
  (Basis.is_basis_iff_det _).2 (by rw [det_minorFamily]; exact hA.isUnit)

/-- When the square minor of `Cⱼ → Cᵢ` is invertible, `minorFamily` is a basis of `Cᵢ`. -/
private def minorBasis {i j : ι} {h : p j = q i} (hA : (squareMinor c hn i j h).det ≠ 0) :
    Basis (Fin (q i) ⊕ Fin (p i)) F (C.X i) :=
  .mk (basis_minorFamily hA).1 (basis_minorFamily hA).2.ge

private theorem coe_minorBasis {i j : ι} {h : p j = q i} (hA : (squareMinor c hn i j h).det ≠ 0) :
    ⇑(minorBasis hA) = minorFamily c hn i j h :=
  Basis.coe_mk _ _

/-- The boundaries `d (Dⱼ) ⊆ Cᵢ` are linearly independent. -/
private theorem linearIndependent_minorFamily_inl {i j : ι} {h : p j = q i}
    (hA : (squareMinor c hn i j h).det ≠ 0) :
    LinearIndependent F fun r ↦ minorFamily c hn i j h (.inl r) := by
  simpa [Function.comp_def, coe_minorBasis] using
    (minorBasis hA).linearIndependent.comp _ Sum.inl_injective

/-- The differential `Cⱼ → Cₖ` of `x` only sees the coordinates of `x` along `Dⱼ` in the basis
`minorBasis` of `Cⱼ`, which become coordinates along the boundaries `d (Dⱼ) ⊆ Cₖ`. -/
private theorem d_eq_sum {i j k : ι} {h₁ : p i = q j} (h₂ : p j = q k)
    (hA : (squareMinor c hn j i h₁).det ≠ 0) (x : C.X j) :
    (C.d j k).hom x = ∑ m : Fin (p j), (minorBasis hA).repr x (.inr m) •
      minorFamily c hn k j h₂ (.inl (Fin.cast h₂ m)) := by
  conv_lhs => rw [← (minorBasis hA).sum_repr x]
  simp [Fintype.sum_sum_type, coe_minorBasis, minorFamily, splitEquiv_inr,
    d_comp_d_apply]

/-- If the square minors of the differentials `Cᵢ → Cⱼ` into and `Cⱼ → Cₖ` out of degree `j` are
invertible, then `C` is exact at `j`: a cycle has no coordinates along `Dⱼ` in `minorBasis`, so it
is the boundary of the corresponding combination of the block `Dᵢ`. -/
theorem exactAt_of_det_squareMinor_ne_zero {i j k : ι} (hi : cs.prev j = i) (hk : cs.next j = k)
    {h₁ : p i = q j} {h₂ : p j = q k} (hA₁ : (squareMinor c hn j i h₁).det ≠ 0)
    (hA₂ : (squareMinor c hn k j h₂).det ≠ 0) : C.ExactAt j := by
  rw [C.exactAt_iff' i j k hi hk, ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h0 : ∀ m, (minorBasis hA₁).repr x (.inr m) = 0 := by
    have := (linearIndependent_minorFamily_inl hA₂).comp _ (Fin.cast_injective h₂)
    exact Fintype.linearIndependent_iff.1 this _ ((d_eq_sum h₂ hA₁ x).symm.trans hx)
  refine ⟨∑ r, (minorBasis hA₁).repr x (.inl r) • squareMinorLift c hn j i h₁ r, ?_⟩
  conv_rhs => rw [← (minorBasis hA₁).sum_repr x]
  simp [Fintype.sum_sum_type, h0, coe_minorBasis, minorFamily]

/-- When the square minors of `d : Cⱼ → Cₖ` and of `d : Cᵢ → Cⱼ` are invertible, the images
`d (Dⱼ)` of the lifts `squareMinorLift c hn k j h₁` form a basis of the boundaries
`Bₖ = d (Cⱼ)`. -/
def squareMinorBoundaryBasis {i j k : ι} {h₁ : p j = q k} {h₀ : p i = q j}
    (hA₁ : (squareMinor c hn k j h₁).det ≠ 0) (hA₀ : (squareMinor c hn j i h₀).det ≠ 0) :
    Basis (Fin (q k)) F (LinearMap.range (C.d j k).hom) :=
  .mk (v := fun r ↦ ⟨_, LinearMap.mem_range_self _ (squareMinorLift c hn k j h₁ r)⟩)
    (.of_comp (Submodule.subtype _) (linearIndependent_minorFamily_inl hA₁)) <| by
      rintro ⟨_, x, rfl⟩ -
      have : (⟨_, LinearMap.mem_range_self _ x⟩ : LinearMap.range (C.d j k).hom) =
          ∑ m : Fin (p j), (minorBasis hA₀).repr x (.inr m) •
            ⟨_, LinearMap.mem_range_self _ (squareMinorLift c hn k j h₁ (Fin.cast h₁ m))⟩ :=
        Subtype.ext (by simp [d_eq_sum h₁ hA₀ x, minorFamily])
      rw [this]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The vectors of `squareMinorBoundaryBasis` are the images under the differential of the
lifts `squareMinorLift`. -/
@[simp]
theorem coe_squareMinorBoundaryBasis {i j k : ι} {h₁ : p j = q k} {h₀ : p i = q j}
    (hA₁ : (squareMinor c hn k j h₁).det ≠ 0) (hA₀ : (squareMinor c hn j i h₀).det ≠ 0)
    (r : Fin (q k)) :
    (squareMinorBoundaryBasis hA₁ hA₀ r : C.X k) =
      (C.d j k).hom (squareMinorLift c hn k j h₁ r) := by
  simp [squareMinorBoundaryBasis]

end General

/-! ### Every acyclic complex has a nonvanishing square-minor chart

Conversely to `exactAt_of_det_squareMinor_ne_zero`, the bases of an acyclic complex can be
reordered so that all square minors are invertible. Write `Bᵢ` for the boundaries in degree `i`.
Choose in each degree `i` basis vectors `Dᵢ` whose classes form a basis of `Cᵢ ⧸ Bᵢ`. By
exactness, `d : Cᵢ₊₁ → Cᵢ` is injective on the span of `Dᵢ₊₁`, which is a complement of the cycles,
so `d (Dᵢ₊₁)` is a basis of `Bᵢ`, and `d (Dᵢ₊₁)` followed by `Dᵢ` is a basis of `Cᵢ`. Moving `Dᵢ`
to the end of the basis of `Cᵢ` makes this the family whose determinant is the square minor.

The statement is for a shape in which the differentials go from `i + 1` to `i`, as for chain
complexes graded by `ℤ` and for two-periodic complexes. -/

section Existence

variable {ι : Type*} [Add ι] [One ι] {cs : ComplexShape ι}
  {C : HomologicalComplex (ModuleCat F) cs} {n : ι → ℕ}

variable (hrel : ∀ i, cs.Rel (i + 1) i) (hC : C.Acyclic) (c : ∀ i, Basis (Fin (n i)) F (C.X i))
include hrel hC

/-- If the classes of the basis vectors `a'` of `Cᵢ₊₁` form a basis of `Cᵢ₊₁ ⧸ Bᵢ₊₁` and those of
the basis vectors `a` of `Cᵢ` form a basis of `Cᵢ ⧸ Bᵢ`, then the images under `d` of the first,
followed by the second, form a basis of `Cᵢ`. -/
private theorem isBasis_sumElim (i : ι) {κ' κ : Type} {a' : κ' → Fin (n (i + 1))}
    {a : κ → Fin (n i)}
    (hli' : LinearIndependent F
      ((LinearMap.range (C.d (i + 1 + 1) (i + 1)).hom).mkQ ∘ c (i + 1) ∘ a'))
    (hsp' : Submodule.span F
      (Set.range ((LinearMap.range (C.d (i + 1 + 1) (i + 1)).hom).mkQ ∘ c (i + 1) ∘ a')) = ⊤)
    (hli : LinearIndependent F ((LinearMap.range (C.d (i + 1) i).hom).mkQ ∘ c i ∘ a))
    (hsp : Submodule.span F (Set.range ((LinearMap.range (C.d (i + 1) i).hom).mkQ ∘ c i ∘ a)) =
      ⊤) :
    LinearIndependent F (Sum.elim (fun k ↦ (C.d (i + 1) i).hom (c (i + 1) (a' k))) (c i ∘ a)) ∧
      Submodule.span F
        (Set.range (Sum.elim (fun k ↦ (C.d (i + 1) i).hom (c (i + 1) (a' k))) (c i ∘ a))) =
        ⊤ := by
  set d := (C.d (i + 1) i).hom
  set W := LinearMap.range d
  set W' := LinearMap.range (C.d (i + 1 + 1) (i + 1)).hom
  have hW' : W' ≤ LinearMap.ker d := by
    rintro _ ⟨y, rfl⟩
    simp [d, d_comp_d_apply]
  -- The vectors `a'` span a complement of `W' = ker d`, on which `d` is injective.
  have hdisj : Disjoint (Submodule.span F (Set.range (c (i + 1) ∘ a'))) (LinearMap.ker d) := by
    have := Submodule.range_ker_disjoint hli'
    rw [Submodule.ker_mkQ] at this
    exact this.mono_right <| (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 <|
      (C.exactAt_iff' _ _ _ (cs.prev_eq' (hrel _)) (cs.next_eq' (hrel _))).1 (hC (i + 1))
  have hdli : LinearIndependent F (d ∘ c (i + 1) ∘ a') := (hli'.of_comp _).map hdisj
  -- The images `d (a')` span `W`.
  have hsup' : W' ⊔ Submodule.span F (Set.range (c (i + 1) ∘ a')) = ⊤ := by
    rw [← Submodule.map_mkQ_eq_top, ← Submodule.span_image, ← Set.range_comp]
    exact hsp'
  have hWle : W ≤ Submodule.span F (Set.range (d ∘ c (i + 1) ∘ a')) := by
    simpa [W, Submodule.map_sup, LinearMap.le_ker_iff_map.1 hW', Submodule.map_span,
      ← Set.range_comp] using (congrArg (Submodule.map d) hsup').ge
  have hex : Function.Exact (Submodule.span F (Set.range (d ∘ c (i + 1) ∘ a'))).subtype W.mkQ :=
    LinearMap.exact_iff.2 <| by
      rw [Submodule.ker_mkQ, Submodule.range_subtype]
      exact le_antisymm hWle
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ ↦ LinearMap.mem_range_self _ _))
  -- The images `d (a')` are a basis of `W`, and the vectors `a` lift a basis of `Cᵢ ⧸ W`, so
  -- together they form the basis of `Cᵢ` given by the short exact sequence `0 → W → Cᵢ → Cᵢ ⧸ W`.
  let b := Basis.ofExactLift (Submodule.injective_subtype _) hex (Basis.span hdli)
    (Basis.mk hli hsp.ge) (c i ∘ a) fun k ↦ (Basis.mk_apply hli hsp.ge k).symm
  have hb : ⇑b = Sum.elim (fun k ↦ d (c (i + 1) (a' k))) (c i ∘ a) := by
    ext (k | k) <;> simp [b]
  exact hb ▸ ⟨b.linearIndependent, b.span_eq⟩

/-- **Every acyclic complex has a nonvanishing square-minor chart.** Let `C` be an acyclic complex
of vector spaces, for a shape in which the differentials go from `i + 1` to `i`, with finite
ordered bases `c i`. Then the bases can be reordered by permutations `σ i`, and split into a first
block of `q i` vectors followed by a second block of `p i` vectors with `p (i + 1) = q i`, so that
every square minor of `d : Cᵢ₊₁ → Cᵢ` in the reordered bases is invertible. -/
theorem exists_det_squareMinor_reindex_ne_zero :
    ∃ (q p : ι → ℕ) (hn : ∀ i, n i = q i + p i) (hpq : ∀ i, p (i + 1) = q i)
      (σ : ∀ i, Equiv.Perm (Fin (n i))),
      ∀ i, (squareMinor (fun i ↦ (c i).reindex (σ i)) hn i (i + 1) (hpq i)).det ≠ 0 := by
  classical
  choose κ a ha hli hsp using fun i ↦
    (LinearMap.range (C.d (i + 1) i).hom).exists_linearIndependent_mkQ (c i).span_eq
  have (i : ι) : Fintype (κ i) := Fintype.ofInjective (a i) (ha i)
  set p : ι → ℕ := fun i ↦ Fintype.card (κ i)
  have hbasis (i : ι) := isBasis_sumElim hrel hC c i (hli (i + 1)) (hsp (i + 1)) (hli i) (hsp i)
  have hn (i : ι) : n i = p (i + 1) + p i := by
    rw [← Fintype.card_sum, ← Module.finrank_eq_card_basis (.mk (hbasis i).1 (hbasis i).2.ge),
      Module.finrank_eq_card_basis (c i), Fintype.card_fin]
  -- Move the chosen vectors `a i` to the second block of the basis of `Cᵢ`.
  have hτ (i : ι) : ∃ τ : Fin (p (i + 1)) ⊕ Fin (p i) ≃ Fin (n i),
      ∀ k, τ (.inr k) = a i ((Fintype.equivFin (κ i)).symm k) := by
    obtain ⟨l, e, he⟩ :=
      ((Fintype.equivFin (κ i)).symm.toEmbedding.trans ⟨a i, ha i⟩).exists_equiv_sum_fin
    obtain rfl : l = p (i + 1) := by
      have : p i + l = n i := by simpa [p] using Fintype.card_congr e
      linarith [hn i]
    exact ⟨(Equiv.sumComm _ _).trans e, he⟩
  choose τ hτ using hτ
  refine ⟨fun i ↦ p (i + 1), p, hn, fun _ ↦ rfl,
    fun i ↦ ((splitEquiv hn i).symm.trans (τ i)).symm, fun i ↦ ?_⟩
  -- The family whose determinant is the square minor is the basis of `isBasis_sumElim`,
  -- reindexed along the enumerations of the chosen vectors.
  have hfam : minorFamily (fun i ↦ (c i).reindex (((splitEquiv hn i).symm.trans (τ i)).symm)) hn
      i (i + 1) rfl = Sum.elim (fun k ↦ (C.d (i + 1) i).hom (c (i + 1) (a (i + 1) k)))
        (c i ∘ a i) ∘ Equiv.sumCongr (Fintype.equivFin (κ (i + 1))).symm
          (Fintype.equivFin (κ i)).symm := by
    ext (r | k)
    · simp [minorFamily, splitEquiv_symm_cast_natAdd, hτ]
    · simp [minorFamily, hτ]
  rw [← det_minorFamily, ← isUnit_iff_ne_zero, ← Basis.is_basis_iff_det, hfam]
  refine ⟨(hbasis i).1.comp _ (Equiv.injective _), ?_⟩
  rw [Set.range_comp, Set.range_eq_univ.2 (Equiv.surjective _), Set.image_univ]
  exact (hbasis i).2

end Existence

/-! ### Chain complexes graded by `ℤ` -/

section Graded

variable {C : ChainComplex (ModuleCat F) ℤ} {n q p : ℤ → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, n i = q i + p i)
  (hpq : ∀ j, p (j + 1) = q j)

/-- The square minor of the differential `d : Cⱼ₊₁ → Cⱼ` in the bases `c (j + 1)` and `c j`, each
split by `hn` into a first block `E` of `q` vectors followed by a second block `D` of `p` vectors:
its entry at `(r, k)` is the coordinate along the `r`-th vector of `Eⱼ` of the image under `d` of
the `k`-th vector of `Dⱼ₊₁`. It is square because `p (j + 1) = q j`. -/
def torsionMinor (j : ℤ) : Matrix (Fin (q j)) (Fin (q j)) F :=
  squareMinor c hn j (j + 1) (hpq j)

/-- The entries of the square minor `torsionMinor c hn hpq j`. -/
@[simp]
theorem torsionMinor_apply (j : ℤ) (r k : Fin (q j)) :
    torsionMinor c hn hpq j r k = (c j).repr ((C.d (j + 1) j).hom (c (j + 1)
      (Fin.cast (hn (j + 1)).symm (Fin.natAdd (q (j + 1)) (Fin.cast (hpq j).symm k)))))
      (Fin.cast (hn j).symm (Fin.castAdd (p j) r)) :=
  squareMinor_apply ..

/-- The square minor `torsionMinor c hn hpq j` is the square minor `squareMinor` of the
differential `Cⱼ₊₁ → Cⱼ`. -/
theorem torsionMinor_eq_squareMinor (j : ℤ) :
    torsionMinor c hn hpq j = squareMinor c hn j (j + 1) (hpq j) := by
  rw [torsionMinor]

variable {c hn hpq}

variable (hA : ∀ j, (torsionMinor c hn hpq j).det ≠ 0)
include hA

/-- A complex whose square minors `torsionMinor c hn hpq j` are all invertible is acyclic. -/
theorem acyclic_of_det_torsionMinor_ne_zero : C.Acyclic := fun i ↦ by
  simp only [torsionMinor_eq_squareMinor] at hA
  simpa using exactAt_of_det_squareMinor_ne_zero (c := c) (hn := hn) (j := i - 1 + 1)
    (by simp) (by simp) (hA (i - 1 + 1)) (hA (i - 1))

omit hA in
/-- **Acyclicity through square minors.** A `ℤ`-graded complex with finite ordered bases `c i` is
acyclic exactly when, after reordering the bases by permutations `σ i` and splitting them into
blocks of `q i` and `p i` vectors with `p (j + 1) = q j`, every square minor is invertible. -/
theorem acyclic_iff_exists_det_torsionMinor_ne_zero (c : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    C.Acyclic ↔ ∃ (q p : ℤ → ℕ) (hn : ∀ i, n i = q i + p i) (hpq : ∀ j, p (j + 1) = q j)
      (σ : ∀ i, Equiv.Perm (Fin (n i))),
      ∀ j, (torsionMinor (fun i ↦ (c i).reindex (σ i)) hn hpq j).det ≠ 0 :=
  ⟨fun hC ↦ exists_det_squareMinor_reindex_ne_zero (fun _ ↦ rfl) hC c,
    fun ⟨_, _, _, _, _, hA⟩ ↦ acyclic_of_det_torsionMinor_ne_zero hA⟩

/-- **The square-minor formula.** Let `C` be a bounded complex with bases `c i`, each split by
`hn` into a first block `Eᵢ` of `q i` vectors followed by a second block `Dᵢ` of `p i` vectors,
with `p (j + 1) = q j`. If every square minor `Aⱼ = torsionMinor c hn hpq j` of the differential
`Cⱼ₊₁ → Cⱼ` is invertible, then the torsion of `C` is `∏ⱼ det (Aⱼ) ^ ((-1) ^ (j + 1))`; the
complex is then acyclic by `acyclic_of_det_torsionMinor_ne_zero`, so this product is nonzero. -/
theorem reidemeisterTorsion_eq_finprod_det_torsionMinor (hfin : {i | n i ≠ 0}.Finite) :
    C.reidemeisterTorsion c =
      ∏ᶠ j : ℤ, (torsionMinor c hn hpq j).det ^ ((j + 1).negOnePow : ℤ) := by
  have hshift : ∏ᶠ j : ℤ, (torsionMinor c hn hpq j).det ^ ((j + 1).negOnePow : ℤ) =
      ∏ᶠ j : ℤ, (torsionMinor c hn hpq (j + 1)).det ^ ((j + 1 + 1).negOnePow : ℤ) :=
    (finprod_comp_equiv (Equiv.addRight 1)).symm
  have hA' (j : ℤ) : (squareMinor c hn j (j + 1) (hpq j)).det ≠ 0 := by
    simpa only [torsionMinor_eq_squareMinor] using hA j
  rw [reidemeisterTorsion_eq_finprod (c := c) hfin (acyclic_of_det_torsionMinor_ne_zero hA)
      (fun j ↦ squareMinorBoundaryBasis (hA' j) (hA' (j + 1)))
      (fun j ↦ squareMinorLift c hn j (j + 1) (hpq j))
      (fun j r ↦ (coe_squareMinorBoundaryBasis (hA' j) (hA' (j + 1)) r).symm),
    hshift]
  refine finprod_congr fun j ↦ ?_
  rw [torsionBracket_eq_det_squareMinor c hn _ _ _ _ _
    (coe_squareMinorBoundaryBasis (hA' (j + 1)) (hA' (j + 1 + 1)))]
  simp only [Int.negOnePow_succ, neg_neg, torsionMinor_eq_squareMinor]

end Graded

/-! ### Complexes concentrated in two consecutive degrees -/

section TwoTerm

variable {C : ChainComplex (ModuleCat F) ℤ} {n : ℤ → ℕ} {c : ∀ i, Basis (Fin (n i)) F (C.X i)}
  {i j : ℤ}

/-- The first block of the split bases of a complex concentrated in degrees `j + 1` and `j`: the
basis in degree `j`. -/
private abbrev twoTermRows (n : ℤ → ℕ) (j k : ℤ) : ℕ := if k = j then n j else 0

/-- The second block of the split bases of a complex concentrated in degrees `i` and `i - 1`: the
basis in degree `i`. -/
private abbrev twoTermCols (n : ℤ → ℕ) (i k : ℤ) : ℕ := if k = i then n i else 0

/-- The bases of a complex concentrated in degrees `i = j + 1` and `j` split into the blocks
`twoTermRows n j` and `twoTermCols n i`. -/
private theorem twoTermRows_add_twoTermCols (hij : j + 1 = i)
    (hn : ∀ k, k ≠ i → k ≠ j → n k = 0) (k : ℤ) :
    n k = twoTermRows n j k + twoTermCols n i k := by
  by_cases hj : k = j
  · simp [twoTermRows, twoTermCols, hj, show j ≠ i by omega]
  by_cases hi : k = i
  · simp [twoTermRows, twoTermCols, hi, show i ≠ j by omega]
  simp [twoTermRows, twoTermCols, hj, hi, hn k hi hj]

/-- The second block in degree `k + 1` has the size of the first block in degree `k`, as the
square-minor formula requires. -/
private theorem twoTermCols_add_one (hij : j + 1 = i) (h : n j = n i) (k : ℤ) :
    twoTermCols n i (k + 1) = twoTermRows n j k := by
  by_cases hk : k = j
  · simp [twoTermRows, twoTermCols, hk, hij, h]
  · simp [twoTermRows, twoTermCols, hk, show k + 1 ≠ i by omega]

/-- The only square minor of a complex concentrated in degrees `i = j + 1` and `j` that is not
empty is the matrix of `Cᵢ → Cⱼ`, after renumbering. -/
private theorem det_torsionMinor_twoTerm (hij : j + 1 = i) (hn : ∀ k, k ≠ i → k ≠ j → n k = 0)
    (h : n j = n i) (k : ℤ) :
    (torsionMinor c (twoTermRows_add_twoTermCols hij hn) (twoTermCols_add_one hij h) k).det =
      if k = j then
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).submatrix _root_.id (Fin.cast h)).det
      else 1 := by
  subst hij
  split_ifs with hk
  · subst hk
    have hr : twoTermRows n k k = n k := by simp [twoTermRows]
    rw [← Matrix.det_submatrix_equiv_self (finCongr hr)]
    congr 1
    ext r l
    simp only [torsionMinor_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
    -- The first block in degree `k + 1` is empty, so the column index is unchanged.
    refine congrFun (congrArg (fun v ↦ ⇑((c k).repr ((C.d (k + 1) k).hom (c (k + 1) v))))
      (Fin.ext ?_)) _
    simp [twoTermCols, twoTermRows]
  · exact Matrix.det_eq_one_of_card_eq_zero (by simp [twoTermRows, hk])

/-- An acyclic complex concentrated in degrees `i = j + 1` and `j` has a differential `Cᵢ → Cⱼ` of
nonzero determinant: exactness in degree `j`, whose outgoing differential lands in the zero space,
makes it surjective, so the images of the basis `c i` form a basis of `Cⱼ`. -/
private theorem det_ne_zero_of_acyclic (hij : j + 1 = i) (hn : ∀ k, k ≠ i → k ≠ j → n k = 0)
    (h : n j = n i) (hC : C.Acyclic) :
    ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).submatrix _root_.id (Fin.cast h)).det ≠ 0 := by
  subst hij
  have : IsEmpty (Fin (n (j - 1))) := by rw [hn (j - 1) (by omega) (by omega)]; infer_instance
  have hker : LinearMap.ker (C.d j (j - 1)).hom = ⊤ := LinearMap.ker_eq_top.2
    (LinearMap.ext fun x ↦ (c (j - 1)).repr.injective (Subsingleton.elim _ _))
  have hrange : LinearMap.range (C.d (j + 1) j).hom = ⊤ :=
    ((C.exactAt_iff_range_eq_ker (by simp) (by simp)).1 (hC j)).trans hker
  have hspan : Submodule.span F
      (Set.range fun k ↦ (C.d (j + 1) j).hom (c (j + 1) (Fin.cast h k))) = ⊤ := by
    rw [show (fun k ↦ (C.d (j + 1) j).hom (c (j + 1) (Fin.cast h k))) =
      ((C.d (j + 1) j).hom ∘ c (j + 1)) ∘ finCongr h from funext fun k ↦ by simp [finCongr_apply],
      (finCongr h).surjective.range_comp, Set.range_comp, Submodule.span_image,
      (c (j + 1)).span_eq, Submodule.map_top, hrange]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
    (by rw [Fintype.card_fin, finrank_eq_card_basis (c j), Fintype.card_fin])
  convert ((c j).is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero using 1
  rw [Basis.det_apply]
  congr 1
  ext r k
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

/-- **The torsion of a complex concentrated in two consecutive degrees.** If `C` has bases of the
same size in the degrees `i = j + 1` and `j`, and none elsewhere, then its torsion is
`det (d) ^ ((-1) ^ i)`, where `det (d)` is the determinant of the matrix of its differential
`Cᵢ → Cⱼ` in these bases. When the determinant vanishes the complex is not acyclic, and both
sides are `0`. -/
theorem reidemeisterTorsion_eq_det_zpow (hij : j + 1 = i) (hn : ∀ k, k ≠ i → k ≠ j → n k = 0)
    (h : n j = n i) :
    C.reidemeisterTorsion c =
      ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).submatrix _root_.id (Fin.cast h)).det ^
        (i.negOnePow : ℤ) := by
  have hfin : {k | n k ≠ 0}.Finite :=
    (Set.toFinite {i, j}).subset fun k hk ↦ by
      by_contra h'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h'
      exact hk (hn k h'.1 h'.2)
  have hdet := det_torsionMinor_twoTerm (c := c) hij hn h
  by_cases hA : ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).submatrix _root_.id
    (Fin.cast h)).det = 0
  · rw [hA, zero_zpow _ (Units.ne_zero _), C.reidemeisterTorsion_eq_zero_iff c hfin]
    exact fun hC ↦ det_ne_zero_of_acyclic hij hn h hC hA
  · have hA' (k : ℤ) : (torsionMinor c (twoTermRows_add_twoTermCols hij hn)
        (twoTermCols_add_one hij h) k).det ≠ 0 := by
      rw [hdet]
      split_ifs
      exacts [hA, one_ne_zero]
    rw [reidemeisterTorsion_eq_finprod_det_torsionMinor hA' hfin,
      finprod_eq_single _ j fun k hk ↦ by simp [hdet, hk], hdet]
    simp [hij]

/-- **The torsion of a complex concentrated in degrees `1` and `0`.** If `C` has bases of the same
size in the degrees `1` and `0`, and none elsewhere, then its torsion is the inverse of the
determinant of the matrix of its differential `C₁ → C₀` in these bases. When the determinant
vanishes the complex is not acyclic, and both sides are `0`. -/
theorem reidemeisterTorsion_eq_inv_det (hn : ∀ i, i ≠ 0 → i ≠ 1 → n i = 0) (h : n 0 = n 1) :
    C.reidemeisterTorsion c =
      ((LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom).submatrix _root_.id (Fin.cast h)).det⁻¹ := by
  rw [reidemeisterTorsion_eq_det_zpow (zero_add 1) (fun k h₁ h₀ ↦ hn k h₀ h₁) h,
    Int.negOnePow_one, Units.val_neg, Units.val_one, zpow_neg_one]

/-- **The torsion of a complex of rank one in degrees `1` and `0`.** If `C` has one basis vector in
each of the degrees `1` and `0`, and none elsewhere, and its differential `C₁ → C₀` is
multiplication by `a` in these bases, then its torsion is `a⁻¹`. When `a = 0` the complex is not
acyclic, and both sides are `0`. -/
theorem reidemeisterTorsion_eq_inv_of_rank_one
    (hn : ∀ i, n i = if i = 0 ∨ i = 1 then 1 else 0) {a : F}
    (ha : ∀ r k, LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom r k = a) :
    C.reidemeisterTorsion c = a⁻¹ := by
  have h₀ : n 0 = 1 := by simp [hn]
  rw [reidemeisterTorsion_eq_inv_det (fun i h₀ h₁ ↦ by simp [hn, h₀, h₁]) (by simp [hn]),
    Matrix.det_eq_elem_of_card_eq_one (by simp [h₀]) ⟨0, by simp [h₀]⟩, Matrix.submatrix_apply, ha]

end TwoTerm

end HomologicalComplex
