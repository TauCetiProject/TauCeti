/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Ring.NegOnePow
import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ShortComplex.Splitting
public import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Alternating.Append
public import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Exact

/-!
# The torsion of a based chain complex over a field

Let `C` be a `ℤ`-graded chain complex of vector spaces over a field `F`, with an ordered basis
`c i : Basis (Fin (n i)) F (C.X i)` in each degree. Write `Bⱼ ⊆ Cⱼ` for the space of boundaries,
the image of `d : Cⱼ₊₁ → Cⱼ`. When `C` is acyclic, every sequence

`0 → Bⱼ₊₁ → Cⱼ₊₁ → Bⱼ → 0`

is short exact, so a basis `bⱼ₊₁` of `Bⱼ₊₁`, a basis `bⱼ` of `Bⱼ` and lifts `sⱼ` of `bⱼ` through
`d` give an ordered basis `(bⱼ₊₁, sⱼ)` of `Cⱼ₊₁`. The *bracket* `[bⱼ₊₁ sⱼ / cⱼ₊₁]` is its
determinant with respect to `cⱼ₊₁` (`HomologicalComplex.torsionBracket`), and the torsion of `C` is
the alternating product

`τ(C) = ∏ⱼ [bⱼ₊₁ sⱼ / cⱼ₊₁] ^ ((-1) ^ j)`,

so that the bracket in degree `i` carries the exponent `(-1) ^ (i + 1)`. With this convention a
complex concentrated in degrees `1` and `0` has torsion the inverse of the determinant of its
differential (`HomologicalComplex.reidemeisterTorsion_eq_det_zpow`); for instance multiplication
by `a ≠ 0` on `F`, from degree `1` to degree `0`, has torsion `a⁻¹`. The torsion of a complex
that is not acyclic is defined to be `0` (`HomologicalComplex.reidemeisterTorsion`), and so is
that of an unbounded complex, for which the alternating product is not defined.

The brackets, and the chosen bases of the boundaries used to define the torsion, make sense for
chain complexes indexed by any type with a `+ 1`; the torsion of complexes indexed by `ZMod 2` is
`ChainComplex.parityTorsion`. A linear equivalence carrying the basis, the boundary basis and the
lifts of one bracket to those of another, the lifts rescaled by a scalar `a`, multiplies the
bracket by `a ^ q`, where `q` is the number of lifts
(`HomologicalComplex.torsionBracket_eq_pow_mul`).

For a bounded complex the alternating product does not depend on the boundary bases nor on the
lifts (`HomologicalComplex.reidemeisterTorsion_eq_finprod`): changing the lifts does not change
any bracket, and changing `bⱼ` multiplies the brackets in degrees `j + 1` and `j` by the same
determinant, which enters with opposite exponents. The torsion of a bounded complex vanishes
exactly when the complex is not acyclic (`HomologicalComplex.reidemeisterTorsion_eq_zero_iff`).

Replacing the chain bases `c i` by `c' i` multiplies the torsion by `∏ᵢ [c'ᵢ / cᵢ] ^ ((-1) ^ i)`,
where `[c'ᵢ / cᵢ]` is the determinant of `c' i` with respect to `c i`
(`HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det`). In particular reordering the chain
bases multiplies the torsion by the signs of the permutations, and rescaling the basis vectors by
units multiplies it by the alternating product of their products.

The torsion is invariant under isomorphisms of based complexes: transporting the bases of `C`
along an isomorphism `e : C ≅ D` gives `D` the same torsion
(`HomologicalComplex.reidemeisterTorsion_map`).
Combined with the basis-change formula, if `Aᵢ` is the matrix of `eᵢ` in given bases of `Cᵢ` and
`Dᵢ`, then `τ(C) = τ(D) · ∏ᵢ det (Aᵢ) ^ ((-1) ^ i)`
(`HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det_toMatrix`). This is the formula
`τ(A⁻¹ d A) = τ(d) · ∏ᵢ det (Aᵢ) ^ ((-1) ^ i)` for a differential `d` conjugated by degreewise
automorphisms `Aᵢ`.

The torsion is multiplicative in short exact sequences
(`HomologicalComplex.reidemeisterTorsion_eq_mul_of_shortExact`): if `0 → C₁ → C₂ → C₃ → 0` is a
short exact sequence of chain complexes with `C₁` and `C₃` acyclic, and the bases of `C₂` are the
images of the bases of `C₁` followed by lifts of the bases of `C₃`, then
`τ(C₂) = ε · τ(C₁) · τ(C₃)`, where `ε = ∏ⱼ (-1) ^ (dim B₃,ⱼ₊₁ · dim B₁,ⱼ)` is the sign of the
exchange of the boundaries of `C₃` in degree `j + 1` with the lifts of the boundaries of `C₁` in
degree `j`. To prove it, the boundaries of `C₂` in each degree are given the basis made of the
boundaries of `C₁` followed by lifts of the boundaries of `C₃`, using that the boundaries form a
short exact sequence `0 → B₁,ⱼ → B₂,ⱼ → B₃,ⱼ → 0` when `C₃` is acyclic
(`HomologicalComplex.shortExactBoundaryBasis`). With these boundary bases each bracket of `C₂` is
the product of the brackets of `C₁` and `C₃` up to a sign, for complexes of any shape
(`HomologicalComplex.torsionBracket_shortExactBoundaryBasis`), which also gives the
multiplicativity of the torsion of two-periodic complexes
(`HomologicalComplex.parityTorsion_eq_mul_of_shortExact`).

When the short exact sequence splits, no acyclicity is needed
(`HomologicalComplex.reidemeisterTorsion_eq_mul_of_splitting`): the homology of `C₁` and `C₃` is a
retract of that of `C₂` (`CategoryTheory.ShortComplex.Splitting.acyclic_X₁`,
`CategoryTheory.ShortComplex.Splitting.acyclic_X₃`), so `C₂` is acyclic exactly when `C₁` and `C₃`
are, and otherwise both sides are `0`. In particular the torsion of a direct sum `C₁ ⊞ C₃`, based
in each degree by the basis of `C₁` followed by the basis of `C₃`
(`HomologicalComplex.biprodXBasis`), is `ε · τ(C₁) · τ(C₃)` with the same sign
(`HomologicalComplex.reidemeisterTorsion_biprod`), since the biproduct is the middle term of the
split short exact sequence `0 → C₁ → C₁ ⊞ C₃ → C₃ → 0`.

The torsion is compatible with scalar extension along a homomorphism of fields `φ : F →+* K`
(`HomologicalComplex.map_reidemeisterTorsion`): if `D` is a complex over `K` with bases `e i` in
which the matrices of the differentials are the images under `φ` of those of `C` in the bases
`c i`, then `τ(D) = φ(τ(C))`. The ranks of the differentials do not change under `φ`, so `D` is
acyclic exactly when `C` is (`HomologicalComplex.acyclic_iff_of_toMatrix_eq`), and the brackets
of `D` are computed from the images of the boundary bases and lifts of `C` under the semilinear map
`Module.Basis.semilinearMap φ (c i) (e i)`, whose determinants are the images under `φ` of those
in `C`. These comparisons of boundary bases and brackets hold for complexes of any shape
(`HomologicalComplex.boundaryBasisSemilinearMap`,
`HomologicalComplex.torsionBracket_semilinearMap`). Thus the torsion of a based complex over a
ring with several residue or fraction fields can be compared componentwise along the field
homomorphisms between them.

## Main declarations

* `HomologicalComplex.torsionBracket`: the bracket `[bⱼ₊₁ sⱼ / cⱼ₊₁]` of a degree, defined for
  complexes of any shape.
* `HomologicalComplex.torsionBracket_eq_det_append`: the bracket is the determinant of the boundary
  basis followed by the lifts.
* `HomologicalComplex.torsionBracket_eq_pow_mul`: the transport of a bracket along a linear
  equivalence.
* `HomologicalComplex.boundaryBasisSemilinearMap`,
  `HomologicalComplex.torsionBracket_semilinearMap`: the boundary bases and brackets of a scalar
  extension along a homomorphism of fields.
* `HomologicalComplex.reidemeisterTorsion`: the torsion of a based chain complex.
* `HomologicalComplex.reidemeisterTorsion_eq_finprod`: for a bounded acyclic complex, the torsion
  is the alternating product of the brackets for any boundary bases and lifts.
* `HomologicalComplex.reidemeisterTorsion_eq_zero_iff`: the torsion of a bounded complex vanishes
  if and only if the complex is not acyclic.
* `HomologicalComplex.reidemeisterTorsion_eq_det_zpow`: the torsion of an acyclic complex
  concentrated in two consecutive degrees.
* `HomologicalComplex.reidemeisterTorsion_eq_one`: a complex with empty bases, such as the zero
  complex, has torsion `1`.
* `HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det`: the change of the torsion under a
  change of the chain bases.
* `HomologicalComplex.reidemeisterTorsion_reindex`,
  `HomologicalComplex.reidemeisterTorsion_eq_reindex_mul`: the change of the torsion under a
  reordering of the chain bases, read in either direction.
* `HomologicalComplex.reidemeisterTorsion_unitsSMul`: the change of the torsion under a rescaling
  of the chain basis vectors by units.
* `HomologicalComplex.reidemeisterTorsion_map`: the torsion is invariant under isomorphisms of
  based complexes.
* `HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det_toMatrix`: the change of the torsion
  under an isomorphism of complexes, in terms of the determinants of its matrices.
* `HomologicalComplex.shortExactBoundaryBasis`,
  `HomologicalComplex.torsionBracket_shortExactBoundaryBasis`: the boundary bases of the middle term
  of a short exact sequence of complexes of any shape, in which its brackets are products of the
  brackets of the outer terms up to sign.
* `HomologicalComplex.reidemeisterTorsion_eq_mul_of_shortExact`: the multiplicativity of the
  torsion in a based short exact sequence of acyclic complexes.
* `HomologicalComplex.reidemeisterTorsion_eq_mul_of_splitting`: the multiplicativity of the
  torsion in a based split short exact sequence, with no acyclicity hypothesis.
* `HomologicalComplex.reidemeisterTorsion_biprod`: the torsion of a direct sum of based complexes.
* `HomologicalComplex.map_reidemeisterTorsion`: the torsion of the scalar extension of a based
  complex along a homomorphism of fields is the image of its torsion.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §1.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F]

section Bracket

variable {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat F) cs} {n : ι → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i))
  {i j k : ι} (hi : cs.prev j = i) (hk : cs.next j = k) (h : C.ExactAt j) {p q : ℕ}
  (b₁ : Basis (Fin p) F (LinearMap.range (C.d i j).hom))
  (b₀ : Basis (Fin q) F (LinearMap.range (C.d j k).hom))
  (s : Fin q → C.X j) (hs : ∀ l, (C.d j k).hom (s l) = b₀ l)

/-- The basis `(b₁, s)` of `Cⱼ` made of a basis `b₁` of the boundaries `Bⱼ`, the image of the
differential from the previous degree `i`, followed by lifts `s` of a basis `b₀` of the image of
the differential to the next degree `k`. -/
private def bracketBasis : Basis (Fin p ⊕ Fin q) F (C.X j) :=
  Basis.ofExactLift (Submodule.injective_subtype _)
    (exact_subtype_rangeRestrict hi hk h) b₁ b₀ s fun l ↦ Subtype.ext (hs l)

include c hi hk h b₁ b₀ in
/-- In a degree `j` where `C` is exact, the dimension `n j` of `Cⱼ` is the sum of the dimensions
`p` and `q` of the images of the differentials into and out of `Cⱼ`. -/
theorem eq_add_of_exactAt : n j = p + q := by
  let _ : Module.Finite F (C.X j) := .of_basis (c j)
  have hdim := (exact_subtype_rangeRestrict hi hk h).finrank_eq_add
    (Submodule.injective_subtype _) (C.d j k).hom.surjective_rangeRestrict
  simpa only [finrank_eq_card_basis (c j), finrank_eq_card_basis b₁,
    finrank_eq_card_basis b₀, Fintype.card_fin] using hdim

/-- The bracket `[b₁ s / cⱼ]`: the determinant, with respect to the basis `c j` of `Cⱼ`, of the
family made of a basis `b₁` of the boundaries `Bⱼ ⊆ Cⱼ`, the image of the differential from the
previous degree `i`, followed by lifts `s` of a basis `b₀` of the image of the differential from
`Cⱼ` to the next degree `k`. For a chain complex graded by `ℤ` and `j + 1` in place of `j`, this
is the bracket `[bⱼ₊₁ sⱼ / cⱼ₊₁]`. -/
def torsionBracket : F :=
  ((c j).reindex ((finCongr (eq_add_of_exactAt c hi hk h b₁ b₀)).trans
    finSumFinEquiv.symm)).det (bracketBasis hi hk h b₁ b₀ s hs)

/-- The bracket `[b₁ s / cⱼ]` is the determinant, with respect to the basis `c j` of `Cⱼ`, of the
family `(b₁, s)` obtained by appending the lifts `s` to the basis `b₁` of the boundaries `Bⱼ`. -/
theorem torsionBracket_eq_det_append (hn : n j = p + q) :
    torsionBracket c hi hk h b₁ b₀ s hs =
      (c j).det (Fin.append (fun l ↦ (b₁ l : C.X j)) s ∘ Fin.cast hn) := by
  rw [torsionBracket, Basis.det_reindex]
  congr 1
  ext l
  obtain ⟨m, rfl⟩ := (finCongr hn.symm).surjective l
  induction m using Fin.addCases <;> simp [bracketBasis]

/-- **Transport of a bracket along a linear equivalence.** Let `e : Cⱼ ≃ Dⱼ'` be a linear
equivalence carrying the basis `c j` to the basis `d j'`, the boundary basis `b₁` of `C` to the
boundary basis `b₁'` of `D`, and the lifts `s` of `C`, rescaled by `a`, to the lifts `s'` of `D`.
Then the bracket of `D` is `a ^ q` times the bracket of `C`, where `q` is the number of lifts. -/
theorem torsionBracket_eq_pow_mul {ι' : Type*} {cs' : ComplexShape ι'}
    {D : HomologicalComplex (ModuleCat F) cs'} {m : ι' → ℕ} {d : ∀ i, Basis (Fin (m i)) F (D.X i)}
    {i' j' k' : ι'} (hi' : cs'.prev j' = i') (hk' : cs'.next j' = k') (h' : D.ExactAt j')
    (b₁' : Basis (Fin p) F (LinearMap.range (D.d i' j').hom))
    (b₀' : Basis (Fin q) F (LinearMap.range (D.d j' k').hom))
    (s' : Fin q → D.X j') (hs' : ∀ l, (D.d j' k').hom (s' l) = b₀' l)
    (e : C.X j ≃ₗ[F] D.X j') (hm : m j' = n j) (hd : ∀ l, d j' l = e (c j (Fin.cast hm l)))
    (hb₁ : ∀ l, (b₁' l : D.X j') = e (b₁ l)) (a : F) (hs's : ∀ l, s' l = a • e (s l)) :
    torsionBracket d hi' hk' h' b₁' b₀' s' hs' = a ^ q * torsionBracket c hi hk h b₁ b₀ s hs := by
  have hn := eq_add_of_exactAt c hi hk h b₁ b₀
  have hdc : d j' = ((c j).map e).reindex (finCongr hm.symm) :=
    Basis.eq_of_apply_eq fun l ↦ by simp [hd]
  -- Both brackets are determinants with respect to `c j` reindexed to `Fin (p + q)`.
  have hdet (v : Fin (p + q) → C.X j) :
      (c j).det (v ∘ Fin.cast hn) = ((c j).reindex (finCongr hn)).det v := by
    simp [Basis.det_reindex, Function.comp_def]
  rw [torsionBracket_eq_det_append d hi' hk' h' b₁' b₀' s' hs' (hm.trans hn),
    torsionBracket_eq_det_append c hi hk h b₁ b₀ s hs hn, hdc, Basis.det_reindex, Basis.det_map]
  have hv : e.symm ∘ ((Fin.append (fun l ↦ (b₁' l : D.X j')) s' ∘ Fin.cast (hm.trans hn)) ∘
      finCongr hm.symm) = Fin.append (fun l ↦ (b₁ l : C.X j)) (a • s) ∘ Fin.cast hn := by
    ext l
    obtain ⟨l, rfl⟩ := (finCongr hn.symm).surjective l
    induction l using Fin.addCases <;> simp [hb₁, hs's]
  rw [hv, hdet, hdet, AlternatingMap.map_append_smul, smul_eq_mul]

/-- Reindexing the boundary bases of a bracket along equalities of their lengths does not change
the bracket. -/
theorem torsionBracket_reindex {p' q' : ℕ} (hp : p = p') (hq : q = q') :
    torsionBracket c hi hk h (b₁.reindex (finCongr hp)) (b₀.reindex (finCongr hq))
      (s ∘ Fin.cast hq.symm) (fun l ↦ by simp [hs]) = torsionBracket c hi hk h b₁ b₀ s hs := by
  subst hp hq
  congr 1 <;> simp

/-- Replacing the boundary bases and the lifts in a bracket multiplies it by the determinants of
the new boundary bases with respect to the old ones; in particular the bracket does not depend on
the lifts. -/
theorem torsionBracket_eq_mul
    (b₁' : Basis (Fin p) F (LinearMap.range (C.d i j).hom))
    (b₀' : Basis (Fin q) F (LinearMap.range (C.d j k).hom))
    (s' : Fin q → C.X j) (hs' : ∀ l, (C.d j k).hom (s' l) = b₀' l) :
    torsionBracket c hi hk h b₁' b₀' s' hs' =
      torsionBracket c hi hk h b₁ b₀ s hs * (b₁.det b₁' * b₀.det b₀') := by
  simp only [torsionBracket, bracketBasis]
  exact Basis.det_ofExactLift _ _ _ _ _ _ _ _ _ _ _

/-- Replacing the basis `c j` of `Cⱼ` by `c' j` multiplies a bracket by the determinant of `c j`
with respect to `c' j`. -/
theorem torsionBracket_eq_det_mul (c' : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    torsionBracket c' hi hk h b₁ b₀ s hs =
      (c' j).det (c j) * torsionBracket c hi hk h b₁ b₀ s hs := by
  rw [torsionBracket, torsionBracket, ← Basis.det_mul_det _ ((c j).reindex
    ((finCongr (eq_add_of_exactAt c hi hk h b₁ b₀)).trans finSumFinEquiv.symm))]
  simp [Basis.det_reindex, Function.comp_assoc, -Equiv.symm_trans, -Equiv.coe_trans]

/-- A bracket is nonzero. -/
@[simp]
theorem torsionBracket_ne_zero : torsionBracket c hi hk h b₁ b₀ s hs ≠ 0 :=
  (Basis.isUnit_det _ _).ne_zero

/-- The bracket in a degree where the complex vanishes is `1`. -/
@[simp]
theorem torsionBracket_eq_one (hn : n j = 0) : torsionBracket c hi hk h b₁ b₀ s hs = 1 := by
  have : IsEmpty (Fin (n j)) := by rw [hn]; infer_instance
  simp [torsionBracket, Basis.det_reindex]

/-- In a degree `j` where the boundaries `Bⱼ` fill `Cⱼ` (that is, the differential out of `Cⱼ`
vanishes, as the dimension `n j` is `p`), the bracket is the determinant of the basis `b₁` of
`Bⱼ`. -/
theorem torsionBracket_eq_det_left (hp : n j = p) :
    torsionBracket c hi hk h b₁ b₀ s hs = (c j).det fun l ↦ (b₁ (Fin.cast hp l) : C.X j) := by
  have hq : q = 0 := by have := eq_add_of_exactAt c hi hk h b₁ b₀; omega
  subst hq
  rw [torsionBracket, Basis.det_reindex]
  congr 1
  ext l
  have : Fin.cast (eq_add_of_exactAt c hi hk h b₁ b₀) l = Fin.castAdd 0 (Fin.cast hp l) :=
    Fin.ext rfl
  rw [Function.comp_apply, Equiv.trans_apply, finCongr_apply, this,
    finSumFinEquiv_symm_apply_castAdd, bracketBasis, Basis.ofExactLift_inl]
  rfl

/-- In a degree `j` where `Cⱼ` has no nonzero boundaries (that is, `Bⱼ = 0`, as the dimension
`n j` is `q`), the bracket is the determinant of the lifts `s` of the basis `b₀` of the image of
the differential out of `Cⱼ`. -/
theorem torsionBracket_eq_det_right (hq : n j = q) :
    torsionBracket c hi hk h b₁ b₀ s hs = (c j).det (s ∘ Fin.cast hq) := by
  have hp : p = 0 := by have := eq_add_of_exactAt c hi hk h b₁ b₀; omega
  subst hp
  rw [torsionBracket, Basis.det_reindex]
  congr 1
  ext l
  have : Fin.cast (eq_add_of_exactAt c hi hk h b₁ b₀) l = Fin.natAdd 0 (Fin.cast hq l) :=
    Fin.ext (by simp)
  rw [Function.comp_apply, Equiv.trans_apply, finCongr_apply, this,
    finSumFinEquiv_symm_apply_natAdd, bracketBasis, Basis.ofExactLift_inr]
  rfl

end Bracket

section Chosen

variable {ι : Type*} {cs : ComplexShape ι} (C : HomologicalComplex (ModuleCat F) cs) {n : ι → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The basis `Module.finBasis` of the boundaries in degree `j`, the image of the differential
from degree `k`, used to define the torsions of a based complex. -/
def chosenBoundaryBasis (k j : ι) :
    Basis (Fin (finrank F (LinearMap.range (C.d k j).hom))) F (LinearMap.range (C.d k j).hom) :=
  haveI : Module.Finite F (C.X k) := .of_basis (c k)
  finBasis F _

/-- Lifts of `chosenBoundaryBasis C c k j` through the differential, chosen by
`Function.surjInv`. -/
def chosenBoundaryLift (k j : ι) (l : Fin (finrank F (LinearMap.range (C.d k j).hom))) : C.X k :=
  Function.surjInv (C.d k j).hom.surjective_rangeRestrict (chosenBoundaryBasis C c k j l)

/-- The lifts `chosenBoundaryLift C c k j` are mapped by the differential to the basis
`chosenBoundaryBasis C c k j`. -/
@[simp]
theorem chosenBoundaryLift_spec (k j : ι) (l) :
    (C.d k j).hom (chosenBoundaryLift C c k j l) = chosenBoundaryBasis C c k j l :=
  congrArg Subtype.val (Function.surjInv_eq (C.d k j).hom.surjective_rangeRestrict _)

end Chosen

section ScalarExtensionBracket

/-! ### Boundary bases and brackets under scalar extension -/

variable {ι : Type*} {cs : ComplexShape ι} {C : HomologicalComplex (ModuleCat F) cs} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) F (C.X i)} {K : Type*} [Field K] (φ : F →+* K)
  {D : HomologicalComplex (ModuleCat K) cs} {e : ∀ i, Basis (Fin (n i)) K (D.X i)} {i j : ι}

/-- The image of a boundary under the `φ`-semilinear map `semilinearMap φ (c j) (e j)` is a
boundary of `D`, when the matrix of `D.d i j` is the image under `φ` of that of `C.d i j`. -/
private theorem semilinearMap_mem_range_d
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ)
    {x : C.X j} (hx : x ∈ LinearMap.range (C.d i j).hom) :
    (c j).semilinearMap φ (e j) x ∈ LinearMap.range (D.d i j).hom := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, LinearMap.toMatrix_eq_map_toMatrix_iff.1 hd y⟩

/-- Let the matrix of the differential `D.d i j` in the bases `e` be the image under a
homomorphism of fields `φ` of the matrix of `C.d i j` in the bases `c`. The images of a basis `b`
of the boundaries `im (C.d i j)` under the `φ`-semilinear map `semilinearMap φ (c j) (e j)` form a
basis of the boundaries `im (D.d i j)` (`HomologicalComplex.coe_boundaryBasisSemilinearMap`). -/
def boundaryBasisSemilinearMap
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ)
    {p : ℕ} (b : Basis (Fin p) F (LinearMap.range (C.d i j).hom)) :
    Basis (Fin p) K (LinearMap.range (D.d i j).hom) :=
  haveI : Module.Finite K (D.X i) := .of_basis (e i)
  basisOfLinearIndependentOfCardEqFinrank'
    (fun l ↦ ⟨_, semilinearMap_mem_range_d φ hd (b l).property⟩)
    (LinearIndependent.of_comp (LinearMap.range (D.d i j).hom).subtype
      ((Basis.linearIndependent_semilinearMap_comp_iff φ φ.injective (c j) (e j)).2
        (b.linearIndependent.map' _ (LinearMap.range (C.d i j).hom).ker_subtype)))
    (by rw [Fintype.card_fin, finrank_range_d_eq_of_toMatrix_eq φ hd, finrank_eq_card_basis b,
      Fintype.card_fin])

/-- The vectors of `boundaryBasisSemilinearMap φ hd b` are the images of those of `b`. -/
@[simp]
theorem coe_boundaryBasisSemilinearMap
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ)
    {p : ℕ} (b : Basis (Fin p) F (LinearMap.range (C.d i j).hom)) (l : Fin p) :
    (boundaryBasisSemilinearMap φ hd b l : D.X j) = (c j).semilinearMap φ (e j) (b l) := by
  simp [boundaryBasisSemilinearMap]

/-- **Brackets under scalar extension.** Let `φ : F →+* K` be a homomorphism of fields, and let
`C` and `D` be exact in degree `j`. For a bracket of `C` in degree `j`, built from a basis `b₁` of
the boundaries `im (C.d i j)` and lifts `s` of a basis of `im (C.d j k)`, take for `D` the basis
`b₁'` of `im (D.d i j)` whose vectors are the images of `b₁`, a basis `b₀'` of `im (D.d j k)`, and
as lifts of `b₀'` the images of `s`, all under the `φ`-semilinear map
`semilinearMap φ (c j) (e j)`. Then the bracket of `D` is the image under `φ` of the bracket of
`C`. -/
theorem torsionBracket_semilinearMap {k : ι} (hi : cs.prev j = i) (hk : cs.next j = k)
    (h : C.ExactAt j) (h' : D.ExactAt j) {p q : ℕ}
    (b₁ : Basis (Fin p) F (LinearMap.range (C.d i j).hom))
    (b₀ : Basis (Fin q) F (LinearMap.range (C.d j k).hom))
    (s : Fin q → C.X j) (hs : ∀ l, (C.d j k).hom (s l) = b₀ l)
    (b₁' : Basis (Fin p) K (LinearMap.range (D.d i j).hom))
    (b₀' : Basis (Fin q) K (LinearMap.range (D.d j k).hom))
    (hb₁ : ∀ l, (b₁' l : D.X j) = (c j).semilinearMap φ (e j) (b₁ l))
    (hs' : ∀ l, (D.d j k).hom ((c j).semilinearMap φ (e j) (s l)) = b₀' l) :
    torsionBracket e hi hk h' b₁' b₀' ((c j).semilinearMap φ (e j) ∘ s) hs' =
      φ (torsionBracket c hi hk h b₁ b₀ s hs) := by
  have hn := eq_add_of_exactAt c hi hk h b₁ b₀
  rw [torsionBracket_eq_det_append e _ _ h' _ _ _ _ hn,
    torsionBracket_eq_det_append c _ _ h _ _ _ _ hn,
    ← Basis.det_comp_semilinearMap φ (c j) (e j)]
  congr 1
  ext l
  obtain ⟨m, rfl⟩ := (finCongr hn.symm).surjective l
  induction m using Fin.addCases <;> simp [hb₁]

end ScalarExtensionBracket

section ShortExactBracket

/-! ### Brackets in a short exact sequence -/

variable {ι : Type*} {cs : ComplexShape ι} {C' C C'' : HomologicalComplex (ModuleCat F) cs}
  {f : C' ⟶ C} {g : C ⟶ C''} (hf : ∀ i, Function.Injective (f.f i).hom)
  (hfg : ∀ i, Function.Exact (f.f i).hom (g.f i).hom) (hg : ∀ i, Function.Surjective (g.f i).hom)
  {p' p'' : ℕ} {i j : ι}

/-- The basis of the boundaries `Bⱼ = im (Cᵢ → Cⱼ)` of the middle term of a degreewise short exact
sequence `0 → C' → C → C'' → 0`, made of the images of a basis `b'` of `B'ⱼ` followed by the
boundaries of lifts `t` to `Cᵢ` of lifts to `C''ᵢ` of a basis `b''` of `B''ⱼ`. It is a basis
because the boundaries form a short exact sequence `0 → B'ⱼ → Bⱼ → B''ⱼ → 0` when `C''` is exact
in degree `i`. -/
def shortExactBoundaryBasis (hij : cs.next i = j) (h'' : C''.ExactAt i)
    (b' : Basis (Fin p') F (LinearMap.range (C'.d i j).hom))
    (b'' : Basis (Fin p'') F (LinearMap.range (C''.d i j).hom)) (t : Fin p'' → C.X i)
    (ht : ∀ k, (C''.d i j).hom ((g.f i).hom (t k)) = b'' k) :
    Basis (Fin (p' + p'')) F (LinearMap.range (C.d i j).hom) :=
  (Basis.ofExactLift (f.boundaryMap_injective i (hf j))
    (Hom.exact_boundaryMap rfl hij (hfg i) (hg (cs.prev i)) h'') b' b''
    (fun k ↦ ⟨(C.d i j).hom (t k), t k, rfl⟩)
    fun k ↦ Subtype.ext ((Hom.coe_boundaryMap g _ _ _).trans
      ((Hom.comm_apply g _ _ _).symm.trans (ht k)))).reindex finSumFinEquiv

/-- The vectors of `shortExactBoundaryBasis` are the images of `b'` followed by the boundaries of
the lifts `t`. -/
theorem coe_shortExactBoundaryBasis (hij : cs.next i = j) (h'' : C''.ExactAt i)
    (b' : Basis (Fin p') F (LinearMap.range (C'.d i j).hom))
    (b'' : Basis (Fin p'') F (LinearMap.range (C''.d i j).hom)) (t : Fin p'' → C.X i)
    (ht : ∀ k, (C''.d i j).hom ((g.f i).hom (t k)) = b'' k) :
    (fun k ↦ (shortExactBoundaryBasis hf hfg hg hij h'' b' b'' t ht k : C.X j)) =
      Fin.append (fun k ↦ (f.f j).hom (b' k)) fun k ↦ (C.d i j).hom (t k) := by
  ext k
  induction k using Fin.addCases <;> simp [shortExactBoundaryBasis]

/-- The differentials of the images of lifts `s'` of `b'` followed by the lifts `t` are the vectors
of `shortExactBoundaryBasis`. -/
theorem d_append_shortExactBoundaryBasis (hij : cs.next i = j) (h'' : C''.ExactAt i)
    (b' : Basis (Fin p') F (LinearMap.range (C'.d i j).hom))
    (b'' : Basis (Fin p'') F (LinearMap.range (C''.d i j).hom)) (t : Fin p'' → C.X i)
    (ht : ∀ k, (C''.d i j).hom ((g.f i).hom (t k)) = b'' k) (s' : Fin p' → C'.X i)
    (hs' : ∀ k, (C'.d i j).hom (s' k) = b' k) (k : Fin (p' + p'')) :
    (C.d i j).hom (Fin.append (fun k ↦ (f.f i).hom (s' k)) t k) =
      shortExactBoundaryBasis hf hfg hg hij h'' b' b'' t ht k := by
  rw [congrFun (coe_shortExactBoundaryBasis hf hfg hg hij h'' b' b'' t ht) k]
  induction k using Fin.addCases <;> simp [Hom.comm_apply, hs']

/-- Lifts to `Cᵢ`, through the degreewise surjection `g`, of the lifts
`chosenBoundaryLift C'' c'' i j` of the chosen basis of the boundaries of `C''` into degree `j`,
chosen by `Function.surjInv`. -/
def shortExactBoundaryLift {n'' : ι → ℕ} (c'' : ∀ i, Basis (Fin (n'' i)) F (C''.X i)) (i j : ι)
    (k : Fin (finrank F (LinearMap.range (C''.d i j).hom))) : C.X i :=
  Function.surjInv (hg i) (chosenBoundaryLift C'' c'' i j k)

/-- The lifts `shortExactBoundaryLift` are mapped by `g` and the differential of `C''` to the
chosen basis of the boundaries of `C''`. -/
theorem shortExactBoundaryLift_spec {n'' : ι → ℕ} (c'' : ∀ i, Basis (Fin (n'' i)) F (C''.X i))
    (i j : ι) (k) : (C''.d i j).hom ((g.f i).hom (shortExactBoundaryLift hg c'' i j k)) =
      chosenBoundaryBasis C'' c'' i j k := by
  rw [shortExactBoundaryLift, Function.surjInv_eq (hg i), chosenBoundaryLift_spec]

variable {n' n'' : ι → ℕ} {c' : ∀ i, Basis (Fin (n' i)) F (C'.X i)}
  {c'' : ∀ i, Basis (Fin (n'' i)) F (C''.X i)} {c : ∀ i, Basis (Fin (n' i + n'' i)) F (C.X i)}
  (hc' : ∀ i k, c i (Fin.castAdd (n'' i) k) = (f.f i).hom (c' i k))
  (hc'' : ∀ i k, (g.f i).hom (c i (Fin.natAdd (n' i) k)) = c'' i k)

include hc' hc'' in
/-- **The bracket of the middle term of a short exact sequence.** Let `0 → C' → C → C'' → 0` be a
degreewise short exact sequence of complexes, with compatible bases: the basis of `Cᵢ` is the image
of the basis of `C'ᵢ` followed by lifts of the basis of `C''ᵢ`. In a degree `j`, between the
degrees `i` and `k`, where `C'`, `C` and `C''` are exact, compute the bracket of `C` with the
boundary bases `shortExactBoundaryBasis` and with the images of lifts `s'` of `C'` followed by
lifts `t₀` through `C → C''` of lifts of `C''`. It is the product of the brackets of `C'` and
`C''`, up to the sign `(-1) ^ (p'' * q')` of the exchange of the boundaries `B''ⱼ`, of dimension
`p''`, with the `q'` lifts of the boundaries of `C'` in degree `k`. -/
theorem torsionBracket_shortExactBoundaryBasis {k : ι} (hi : cs.prev j = i) (hk : cs.next j = k)
    (hij : cs.next i = j) (hC : C.ExactAt j) (h' : C'.ExactAt j) (h''₁ : C''.ExactAt i)
    (h''₀ : C''.ExactAt j) {q' q'' : ℕ}
    (b'₁ : Basis (Fin p') F (LinearMap.range (C'.d i j).hom))
    (b''₁ : Basis (Fin p'') F (LinearMap.range (C''.d i j).hom))
    (t₁ : Fin p'' → C.X i) (ht₁ : ∀ l, (C''.d i j).hom ((g.f i).hom (t₁ l)) = b''₁ l)
    (b'₀ : Basis (Fin q') F (LinearMap.range (C'.d j k).hom))
    (b''₀ : Basis (Fin q'') F (LinearMap.range (C''.d j k).hom))
    (t₀ : Fin q'' → C.X j) (ht₀ : ∀ l, (C''.d j k).hom ((g.f j).hom (t₀ l)) = b''₀ l)
    (s' : Fin q' → C'.X j) (hs' : ∀ l, (C'.d j k).hom (s' l) = b'₀ l) :
    torsionBracket c hi hk hC (shortExactBoundaryBasis hf hfg hg hij h''₁ b'₁ b''₁ t₁ ht₁)
        (shortExactBoundaryBasis hf hfg hg hk h''₀ b'₀ b''₀ t₀ ht₀)
        (Fin.append (fun l ↦ (f.f j).hom (s' l)) t₀)
        (d_append_shortExactBoundaryBasis hf hfg hg hk h''₀ b'₀ b''₀ t₀ ht₀ s' hs') =
      (-1) ^ (p'' * q') * (torsionBracket c' hi hk h' b'₁ b'₀ s' hs' *
        torsionBracket c'' hi hk h''₀ b''₁ b''₀ (fun l ↦ (g.f j).hom (t₀ l)) ht₀) := by
  have hn' := eq_add_of_exactAt c' hi hk h' b'₁ b'₀
  have hn'' := eq_add_of_exactAt c'' hi hk h''₀ b''₁ b''₀
  have hN : n' j + n'' j = p' + q' + (p'' + q'') := by omega
  rw [torsionBracket_eq_det_append c _ _ hC _ _ _ _ (by omega), coe_shortExactBoundaryBasis,
    torsionBracket_eq_det_append c' _ _ h' b'₁ b'₀ s' hs' hn',
    torsionBracket_eq_det_append c'' _ _ h''₀ b''₁ b''₀ _ ht₀ hn'']
  -- Exchange the boundaries of the lifts of `B''ⱼ` with the lifts of `B'ₖ`; the resulting family is
  -- block triangular with respect to the compatible basis `c j`.
  have hsw := ((c j).reindex (finCongr hN)).det.map_append_append_comm
    (fun l ↦ (f.f j).hom (b'₁ l)) (fun l ↦ (f.f j).hom (s' l))
    (fun l ↦ (C.d i j).hom (t₁ l)) t₀
  rw [Basis.det_reindex, Basis.det_reindex] at hsw
  rw [show Fin.cast (show n' j + n'' j = p' + p'' + (q' + q'') by omega) =
      Fin.cast (show p' + q' + (p'' + q'') = p' + p'' + (q' + q'') by omega) ∘ finCongr hN
      from funext fun _ ↦ by simp,
    ← Function.comp_assoc, hsw,
    Basis.eq_reindex_ofExactLift (hf j) (hfg j) (c' j) (c'' j) _ (hc' j) (hc'' j),
    Basis.det_reindex,
    Basis.ofExactLift_det_eq_mul _ _ _ _ _ _
      (Fin.append (fun l ↦ (b'₁ l : C'.X j)) s' ∘ Fin.cast hn')
      (Fin.append (fun l ↦ (b''₁ l : C''.X j)) (fun l ↦ (g.f j).hom (t₀ l)) ∘
        Fin.cast hn'') _ ?_ ?_]
  · simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_comm q',
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- It remains to check, block by block, that the reordered family is made of the images of the
  -- family `(b'₁, s')` of `C'ⱼ` followed by lifts of the family `(b''₁, g ∘ t₀)` of `C''ⱼ`.
  · have hl (m : Fin (p' + q')) : finCongr hN (finSumFinEquiv (.inl (finCongr hn'.symm m))) =
        Fin.castAdd (p'' + q'') m := Fin.ext (by simp)
    intro l
    obtain ⟨m, rfl⟩ := (finCongr hn'.symm).surjective l
    rw [Function.comp_apply, Function.comp_apply, hl]
    induction m using Fin.addCases <;> simp
  · have hr (m : Fin (p'' + q'')) : finCongr hN (finSumFinEquiv (.inr (finCongr hn''.symm m))) =
        Fin.natAdd (p' + q') m := Fin.ext (by simp; omega)
    intro l
    obtain ⟨m, rfl⟩ := (finCongr hn''.symm).surjective l
    rw [Function.comp_apply, Function.comp_apply, hr]
    induction m using Fin.addCases <;> simp [← Hom.comm_apply, ht₁]

end ShortExactBracket

variable (C : ChainComplex (ModuleCat F) ℤ)

variable {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The alternating product of the brackets of an acyclic complex, for the bases
`chosenBoundaryBasis` of the boundaries and the lifts `chosenBoundaryLift`. -/
private def torsionOfAcyclic (h : C.Acyclic) : F :=
  ∏ᶠ j : ℤ, torsionBracket c (by simp) (by simp) (h (j + 1))
    (chosenBoundaryBasis C c (j + 1 + 1) (j + 1)) (chosenBoundaryBasis C c (j + 1) j)
    (chosenBoundaryLift C c (j + 1) j) (chosenBoundaryLift_spec C c (j + 1) j) ^
      (j.negOnePow : ℤ)

/-- The torsion of a chain complex of vector spaces with ordered bases `c i` of each `C.X i`: the
alternating product `∏ⱼ [bⱼ₊₁ sⱼ / cⱼ₊₁] ^ ((-1) ^ j)` of the brackets when `C` is acyclic and
bounded (only finitely many `n i` are nonzero), for a choice of bases `bⱼ` of the boundaries and
lifts `sⱼ` of `bⱼ`, and `0` otherwise. The product does not depend on these choices
(`reidemeisterTorsion_eq_finprod`). -/
def reidemeisterTorsion : F := by
  classical
  exact if h : C.Acyclic ∧ {i | n i ≠ 0}.Finite then torsionOfAcyclic C c h.1 else 0

/-- The torsion of a complex that is not acyclic is `0`. -/
@[simp]
theorem reidemeisterTorsion_of_not_acyclic (h : ¬C.Acyclic) : C.reidemeisterTorsion c = 0 := by
  simp [reidemeisterTorsion, h]

/-- The torsion of an unbounded complex, one with infinitely many nonzero `n i`, is `0`. -/
@[simp]
theorem reidemeisterTorsion_of_not_finite (hn : ¬{i | n i ≠ 0}.Finite) :
    C.reidemeisterTorsion c = 0 := by
  simp [reidemeisterTorsion, hn]

/-- The torsion of a bounded acyclic complex is nonzero. -/
theorem reidemeisterTorsion_ne_zero (hn : {i | n i ≠ 0}.Finite) (h : C.Acyclic) :
    C.reidemeisterTorsion c ≠ 0 := by
  rw [reidemeisterTorsion, dite_eq_left ⟨h, hn⟩, torsionOfAcyclic]
  exact finprod_ne_zero fun j ↦ zpow_ne_zero _ (torsionBracket_ne_zero c _ _ _ _ _ _ _)

/-- The torsion of a bounded based complex vanishes if and only if the complex is not acyclic. -/
theorem reidemeisterTorsion_eq_zero_iff (hn : {i | n i ≠ 0}.Finite) :
    C.reidemeisterTorsion c = 0 ↔ ¬C.Acyclic :=
  ⟨fun h₀ h ↦ C.reidemeisterTorsion_ne_zero c hn h h₀, C.reidemeisterTorsion_of_not_acyclic c⟩

include c in
/-- For a bounded complex, the determinants of one family of bases of the boundaries with respect
to another have finite multiplicative support: they are `1` where the complex vanishes. -/
theorem hasFiniteMulSupport_det_range_d (hn : {i | n i ≠ 0}.Finite) {r : ℤ → ℕ}
    (b b' : ∀ j, Basis (Fin (r j)) F (LinearMap.range (C.d (j + 1) j).hom)) :
    Function.HasFiniteMulSupport fun j ↦ (b j).det (b' j) :=
  hn.subset <| Function.mulSupport_subset_iff'.2 fun j hj ↦ by
    have : IsEmpty (Fin (r j)) := by
      rw [← Fintype.card_fin (r j), ← finrank_eq_card_basis (b j),
        finrank_range_d_eq_zero C c (by simpa using hj)]
      infer_instance
    simp

section Bounded

variable {C c} (hn : {i | n i ≠ 0}.Finite) (h : C.Acyclic)

include hn in
/-- For a bounded complex, the alternating brackets have finite multiplicative support. -/
theorem hasFiniteMulSupport_torsionBracket
    (b : ∀ j, Basis (Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom))) F
      (LinearMap.range (C.d (j + 1) j).hom))
    (s : ∀ j, Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom)) → C.X (j + 1))
    (hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k) :
    Function.HasFiniteMulSupport fun j : ℤ ↦
      torsionBracket c (by simp) (by simp) (h (j + 1)) (b (j + 1)) (b j) (s j) (hs j) ^
        (j.negOnePow : ℤ) :=
  (hn.preimage (add_left_injective (1 : ℤ)).injOn).subset <|
    Function.mulSupport_subset_iff'.2 fun j hj ↦ by
      rw [torsionBracket_eq_one c _ _ _ _ _ _ _ (by simpa using hj), one_zpow]

include hn h in
/-- For a bounded acyclic complex, the alternating product of the brackets does not depend on the
bases of the boundaries nor on the lifts. -/
private theorem finprod_torsionBracket_eq
    (b b' : ∀ j, Basis (Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom))) F
      (LinearMap.range (C.d (j + 1) j).hom))
    (s s' : ∀ j, Fin (finrank F (LinearMap.range (C.d (j + 1) j).hom)) → C.X (j + 1))
    (hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k)
    (hs' : ∀ j k, (C.d (j + 1) j).hom (s' j k) = b' j k) :
    ∏ᶠ j : ℤ, torsionBracket c (by simp) (by simp) (h (j + 1)) (b' (j + 1)) (b' j) (s' j) (hs' j) ^
        (j.negOnePow : ℤ) =
      ∏ᶠ j : ℤ, torsionBracket c (by simp) (by simp) (h (j + 1)) (b (j + 1)) (b j) (s j) (hs j) ^
        (j.negOnePow : ℤ) := by
  -- Changing the boundary bases multiplies the bracket in degree `j + 1` by
  -- `[b'ⱼ₊₁ / bⱼ₊₁] [b'ⱼ / bⱼ]`.
  refine (finprod_congr fun j ↦ ?_).trans (TauCeti.finprod_mul_mul_add_one_zpow_negOnePow _
    (hasFiniteMulSupport_det_range_d C c hn b b') fun j ↦ (Basis.isUnit_det _ _).ne_zero)
  rw [torsionBracket_eq_mul c _ _ (h (j + 1)) (b (j + 1)) (b j) (s j) (hs j)]

include hn in
/-- For a bounded acyclic complex, the torsion is the alternating product
`∏ⱼ [bⱼ₊₁ sⱼ / cⱼ₊₁] ^ ((-1) ^ j)` of the brackets, for any bases `bⱼ` of the boundaries and any
lifts `sⱼ` of `bⱼ`; the bases `bⱼ` may be indexed by any `Fin (r j)`. -/
theorem reidemeisterTorsion_eq_finprod {r : ℤ → ℕ}
    (b : ∀ j, Basis (Fin (r j)) F (LinearMap.range (C.d (j + 1) j).hom))
    (s : ∀ j, Fin (r j) → C.X (j + 1))
    (hs : ∀ j k, (C.d (j + 1) j).hom (s j k) = b j k) :
    C.reidemeisterTorsion c =
      ∏ᶠ j : ℤ, torsionBracket c (by simp) (by simp) (h (j + 1)) (b (j + 1)) (b j) (s j) (hs j) ^
        (j.negOnePow : ℤ) := by
  have hr (j : ℤ) : r j = finrank F (LinearMap.range (C.d (j + 1) j).hom) := by
    rw [finrank_eq_card_basis (b j), Fintype.card_fin]
  rw [reidemeisterTorsion, dite_eq_left ⟨h, hn⟩, torsionOfAcyclic,
    finprod_torsionBracket_eq hn h (fun j ↦ (b j).reindex (finCongr (hr j)))
      (fun j ↦ chosenBoundaryBasis C c (j + 1) j) (fun j ↦ s j ∘ Fin.cast (hr j).symm)
      (fun j ↦ chosenBoundaryLift C c (j + 1) j) (fun j k ↦ by simp [hs])
      (fun j ↦ chosenBoundaryLift_spec C c (j + 1) j)]
  exact finprod_congr fun j ↦ by rw [torsionBracket_reindex]

end Bounded

section BasisChange

variable (c' : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The determinants of one family of bases with respect to another have finite multiplicative
support when the complex is bounded. -/
private theorem hasFiniteMulSupport_det_zpow (hn : {i | n i ≠ 0}.Finite) (e : ℤ → ℤ) :
    Function.HasFiniteMulSupport fun i : ℤ ↦ (c i).det (c' i) ^ e i :=
  hn.subset <| Function.mulSupport_subset_iff'.2 fun i hi ↦ by
    have : IsEmpty (Fin (n i)) := by rw [show n i = 0 by simpa using hi]; infer_instance
    simp

/-- The basis-change formula for the torsion: replacing the bases `c i` of `C` by `c' i`
multiplies the torsion by `∏ᵢ [c'ᵢ / cᵢ] ^ ((-1) ^ i)`, where `[c'ᵢ / cᵢ]` is the determinant of
`c' i` with respect to `c i`. This holds for every complex, both sides being `0` when `C` is
not acyclic or is unbounded. -/
theorem reidemeisterTorsion_eq_mul_finprod_det :
    C.reidemeisterTorsion c' =
      C.reidemeisterTorsion c * ∏ᶠ i : ℤ, (c i).det (c' i) ^ (i.negOnePow : ℤ) := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · simp [reidemeisterTorsion_of_not_finite _ _ hn]
  by_cases h : C.Acyclic
  swap
  · simp [reidemeisterTorsion_of_not_acyclic _ _ h]
  -- Compute both torsions with the same boundary bases and lifts; the brackets then differ by
  -- the factors `[cⱼ₊₁ / c'ⱼ₊₁] ^ ((-1) ^ j) = [c'ⱼ₊₁ / cⱼ₊₁] ^ ((-1) ^ (j + 1))`.
  have hD : Function.HasFiniteMulSupport fun j : ℤ ↦
      (c (j + 1)).det (c' (j + 1)) ^ ((j + 1).negOnePow : ℤ) :=
    (hasFiniteMulSupport_det_zpow C c c' hn fun i ↦ (i.negOnePow : ℤ)).preimage
      (add_left_injective 1).injOn
  have hshift : ∏ᶠ i : ℤ, (c i).det (c' i) ^ (i.negOnePow : ℤ) =
      ∏ᶠ j : ℤ, (c (j + 1)).det (c' (j + 1)) ^ ((j + 1).negOnePow : ℤ) :=
    (finprod_comp_equiv (Equiv.addRight 1)).symm
  let b (j : ℤ) := chosenBoundaryBasis C c (j + 1) j
  let s (j : ℤ) := chosenBoundaryLift C c (j + 1) j
  have hs (j : ℤ) := chosenBoundaryLift_spec C c (j + 1) j
  rw [reidemeisterTorsion_eq_finprod (c := c) hn h b s hs,
    reidemeisterTorsion_eq_finprod (c := c') hn h b s hs, hshift]
  refine (finprod_congr fun j ↦ ?_).trans
    (finprod_mul_distrib (hasFiniteMulSupport_torsionBracket hn h b s hs) hD)
  have hinv : (c (j + 1)).det (c' (j + 1)) = ((c' (j + 1)).det (c (j + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by rw [Basis.det_mul_det, Basis.det_self]
  rw [torsionBracket_eq_det_mul c (c' := c'), mul_zpow, mul_comm]
  simp only [Int.negOnePow_succ, Units.val_neg, zpow_neg]
  congr 1
  rw [hinv, inv_zpow, inv_inv]

/-- Reordering the bases `c i` of `C` by permutations `σ i` multiplies the torsion by the product
of the signs of the `σ i`. -/
theorem reidemeisterTorsion_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.reidemeisterTorsion (fun i ↦ (c i).reindex (σ i)) =
      C.reidemeisterTorsion c * ∏ᶠ i : ℤ, ((Equiv.Perm.sign (σ i) : ℤ) : F) := by
  rw [reidemeisterTorsion_eq_mul_finprod_det C c]
  congr 1
  refine finprod_congr fun i ↦ ?_
  rw [Basis.coe_reindex, AlternatingMap.map_perm, Basis.det_self, Equiv.Perm.sign_symm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with hσ | hσ <;>
    rcases Int.units_eq_one_or i.negOnePow with hi | hi <;>
    simp only [hσ, hi, one_smul, Units.val_one, Int.cast_one, Units.neg_smul,
      Units.val_neg, Int.cast_neg, zpow_neg, zpow_one, inv_neg, inv_one]

/-- The torsion in the bases `c i` is the torsion in the bases reordered by permutations `σ i`,
times the product of the signs of the `σ i`. -/
theorem reidemeisterTorsion_eq_reindex_mul (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.reidemeisterTorsion c =
      C.reidemeisterTorsion (fun i ↦ (c i).reindex (σ i)) *
        ∏ᶠ i : ℤ, ((Equiv.Perm.sign (σ i) : ℤ) : F) := by
  have hc : (fun i ↦ ((c i).reindex (σ i)).reindex (σ i).symm) = c :=
    funext fun i ↦ Basis.eq_of_apply_eq fun x ↦ by simp
  simpa only [hc, Equiv.Perm.sign_symm] using
    reidemeisterTorsion_reindex C (fun i ↦ (c i).reindex (σ i)) fun i ↦ (σ i).symm

/-- Rescaling the vectors of the bases `c i` of `C` by units `w i k` multiplies the torsion by
`∏ᵢ (∏ₖ w i k) ^ ((-1) ^ i)`. -/
theorem reidemeisterTorsion_unitsSMul (w : ∀ i, Fin (n i) → Fˣ) :
    C.reidemeisterTorsion (fun i ↦ (c i).unitsSMul (w i)) =
      C.reidemeisterTorsion c * ∏ᶠ i : ℤ, (∏ k, (w i k : F)) ^ (i.negOnePow : ℤ) := by
  rw [reidemeisterTorsion_eq_mul_finprod_det C c]
  simp

end BasisChange

section TwoDegrees

variable {C c} {j : ℤ} (h : C.Acyclic) (hn : ∀ i, i ≠ j + 1 → i ≠ j + 1 + 1 → n i = 0)

include c in
private theorem eq_zero_of_eq_zero {i : ℤ} (hi : n i = 0) (x : C.X i) : x = 0 := by
  have : IsEmpty (Fin (n i)) := by rw [hi]; infer_instance
  exact (c i).repr.injective (Subsingleton.elim _ _)

include c h hn in
/-- For an acyclic complex concentrated in degrees `j + 1` and `j + 2`, the differential
`Cⱼ₊₂ → Cⱼ₊₁` is injective. -/
private theorem injective_d_of_concentrated :
    Function.Injective (C.d (j + 1 + 1) (j + 1)).hom := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_rangeRestrict,
    (exact_subtype_rangeRestrict (i := j + 1 + 1 + 1) (k := j + 1) (by simp) (by simp)
      (h (j + 1 + 1))).linearMap_ker_eq, Submodule.range_subtype, eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [eq_zero_of_eq_zero (c := c) (hn (j + 1 + 1 + 1) (by omega) (by omega)) x, map_zero]
  exact zero_mem _

variable (c) in
include c h hn in
/-- An acyclic complex concentrated in degrees `j + 1` and `j + 2` has bases of the same size in
both degrees, as its differential `Cⱼ₊₂ → Cⱼ₊₁` is then an isomorphism. -/
theorem card_eq_card_of_concentrated : n (j + 1) = n (j + 1 + 1) := by
  have hsurj : Function.Surjective (C.d (j + 1 + 1) (j + 1)).hom := fun y ↦ by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := ((exact_subtype_rangeRestrict (i := j + 1 + 1) (k := j)
      (by simp) (by simp) (h (j + 1))) y).1
        (Subtype.ext (eq_zero_of_eq_zero (c := c) (hn j (by omega) (by omega)) _))
    exact ⟨x, hx⟩
  exact (card_eq_card_of_bijective_d (c (j + 1 + 1)) (c (j + 1))
    ⟨injective_d_of_concentrated (c := c) h hn, hsurj⟩).symm

include hn h in
/-- The torsion of an acyclic complex concentrated in two consecutive degrees `j + 1` and `j + 2`
is `det (d) ^ ((-1) ^ j)`, where `det (d)` is the determinant of the differential
`Cⱼ₊₂ → Cⱼ₊₁` in the bases `c (j + 2)` and `c (j + 1)`. For `j = -1` this is the normalization
of the torsion: a complex concentrated in degrees `1` and `0` has torsion `det (d)⁻¹`, so that
multiplication by `a ≠ 0` on `F`, from degree `1` to degree `0`, has torsion `a⁻¹`. -/
theorem reidemeisterTorsion_eq_det_zpow :
    C.reidemeisterTorsion c = ((c (j + 1)).det fun k ↦
      (C.d (j + 1 + 1) (j + 1)).hom (c (j + 1 + 1)
        (Fin.cast (card_eq_card_of_concentrated c h hn) k))) ^ (j.negOnePow : ℤ) := by
  classical
  -- The images of the basis `c (j + 2)` form a basis of the boundaries `Bⱼ₊₁ = Cⱼ₊₁`, with the
  -- basis `c (j + 2)` itself as lifts; elsewhere the boundaries vanish.
  let β := (c (j + 1 + 1)).map
    (LinearEquiv.ofInjective _ (injective_d_of_concentrated (c := c) h hn))
  have hr : n (j + 1 + 1) = finrank F (LinearMap.range (C.d (j + 1 + 1) (j + 1)).hom) := by
    rw [finrank_eq_card_basis β, Fintype.card_fin]
  let b := Function.update (fun j ↦ chosenBoundaryBasis C c (j + 1) j) (j + 1)
    (β.reindex (finCongr hr))
  let s := Function.update (fun j ↦ chosenBoundaryLift C c (j + 1) j) (j + 1)
    (c (j + 1 + 1) ∘ Fin.cast hr.symm)
  have hs (i : ℤ) (k) : (C.d (i + 1) i).hom (s i k) = b i k := by
    by_cases hi : i = j + 1
    · subst hi
      simp [s, b, β]
    · simp only [s, b, Function.update_of_ne hi]
      exact chosenBoundaryLift_spec C c (i + 1) i k
  have hfin : {i | n i ≠ 0}.Finite :=
    (Set.toFinite {j + 1, j + 1 + 1}).subset fun i hi ↦ by
      by_contra hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi'
      exact hi (hn i hi'.1 hi'.2)
  rw [reidemeisterTorsion_eq_finprod hfin h b s hs,
    finprod_eq_prod_of_mulSupport_subset (s := {j, j + 1}), Finset.prod_pair (by omega),
    torsionBracket_eq_det_left c _ _ (h (j + 1)) (b (j + 1)) (b j) (s j) (hs j)
      ((card_eq_card_of_concentrated c h hn).trans hr),
    torsionBracket_eq_det_right c _ _ (h (j + 1 + 1)) (b (j + 1 + 1)) (b (j + 1)) (s (j + 1))
      (hs (j + 1)) hr]
  · simp [s, b, β, Function.comp_def, Basis.det_self]
  · intro i hi
    by_contra hi'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hi'
    refine hi ?_
    beta_reduce
    rw [torsionBracket_eq_one c _ _ _ _ _ _ _ (hn _ (by omega) (by omega)), one_zpow]

end TwoDegrees

variable {C c} in
/-- A complex all of whose bases are empty, such as the zero complex, has torsion `1`. -/
theorem reidemeisterTorsion_eq_one (hn : ∀ i, n i = 0) : C.reidemeisterTorsion c = 1 := by
  have hX (i : ℤ) : Subsingleton (C.X i) := ⟨fun x y ↦ by
    rw [eq_zero_of_eq_zero (c := c) (hn i) x, eq_zero_of_eq_zero (c := c) (hn i) y]⟩
  have h : C.Acyclic := fun i ↦ (C.exactAt_iff i).2 <|
    ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (C.X i))
  rw [reidemeisterTorsion_eq_finprod (by simp [hn]) h (fun j ↦ chosenBoundaryBasis C c (j + 1) j)
    (fun j ↦ chosenBoundaryLift C c (j + 1) j) (fun j ↦ chosenBoundaryLift_spec C c (j + 1) j)]
  exact finprod_eq_one_of_forall_eq_one fun j ↦ by
    rw [torsionBracket_eq_one c _ _ _ _ _ _ _ (hn _), one_zpow]

section ShortExact

/-! ### Multiplicativity in short exact sequences -/

/-- If the middle term of a sequence of based complexes is unbounded, then so is one of the outer
terms, so both sides of the multiplicativity formula are `0`, whatever the sign `ε`. -/
private theorem reidemeisterTorsion_eq_mul_of_not_finite {C₁ C₂ C₃ : ChainComplex (ModuleCat F) ℤ}
    {n₁ n₃ : ℤ → ℕ} (c₁ : ∀ i, Basis (Fin (n₁ i)) F (C₁.X i))
    (c₃ : ∀ i, Basis (Fin (n₃ i)) F (C₃.X i)) (c₂ : ∀ i, Basis (Fin (n₁ i + n₃ i)) F (C₂.X i))
    (hn : ¬{i | n₁ i + n₃ i ≠ 0}.Finite) (ε : F) :
    C₂.reidemeisterTorsion c₂ = ε * (C₁.reidemeisterTorsion c₁ * C₃.reidemeisterTorsion c₃) := by
  rw [reidemeisterTorsion_of_not_finite C₂ c₂ hn]
  by_cases hn₁ : {i | n₁ i ≠ 0}.Finite
  · have hn₃ : ¬{i | n₃ i ≠ 0}.Finite := fun hn₃ ↦
      hn ((hn₁.union hn₃).subset fun i hi ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢; omega)
    simp [reidemeisterTorsion_of_not_finite C₃ c₃ hn₃]
  · simp [reidemeisterTorsion_of_not_finite C₁ c₁ hn₁]

/-- **Multiplicativity of the torsion.** Let `0 → C₁ → C₂ → C₃ → 0` be a short exact sequence of
chain complexes of vector spaces, with `C₁` and `C₃` acyclic, and with compatible bases: the basis
`c₂ i` of `C₂ᵢ` is the image of the basis `c₁ i` of `C₁ᵢ` followed by lifts of the basis `c₃ i` of
`C₃ᵢ`. Then `τ(C₂) = ε · τ(C₁) · τ(C₃)`, with the sign `ε = ∏ⱼ (-1) ^ (dim B₃,ⱼ₊₁ · dim B₁,ⱼ)`
given by the dimensions of the boundaries `Bₖ,ⱼ ⊆ Cₖ,ⱼ`. This also holds when the complexes are
unbounded, both sides being `0`. -/
theorem reidemeisterTorsion_eq_mul_of_shortExact {S : ShortComplex (ChainComplex (ModuleCat F) ℤ)}
    (hS : S.ShortExact) (h₁ : S.X₁.Acyclic) (h₃ : S.X₃.Acyclic) {n₁ n₃ : ℤ → ℕ}
    (c₁ : ∀ i, Basis (Fin (n₁ i)) F (S.X₁.X i)) (c₃ : ∀ i, Basis (Fin (n₃ i)) F (S.X₃.X i))
    (c₂ : ∀ i, Basis (Fin (n₁ i + n₃ i)) F (S.X₂.X i))
    (hc₁ : ∀ i k, c₂ i (Fin.castAdd (n₃ i) k) = (S.f.f i).hom (c₁ i k))
    (hc₃ : ∀ i k, (S.g.f i).hom (c₂ i (Fin.natAdd (n₁ i) k)) = c₃ i k) :
    S.X₂.reidemeisterTorsion c₂ =
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (S.X₃.d (j + 1 + 1) (j + 1)).hom) *
        finrank F (LinearMap.range (S.X₁.d (j + 1) j).hom))) *
      (S.X₁.reidemeisterTorsion c₁ * S.X₃.reidemeisterTorsion c₃) := by
  by_cases hn : {i | n₁ i + n₃ i ≠ 0}.Finite
  swap
  · exact reidemeisterTorsion_eq_mul_of_not_finite c₁ c₃ c₂ hn _
  have hn₁ : {i | n₁ i ≠ 0}.Finite :=
    hn.subset fun i hi ↦ by simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  have hn₃ : {i | n₃ i ≠ 0}.Finite :=
    hn.subset fun i hi ↦ by simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  have hf := hS.moduleCat_injective_f_f
  have hfg := hS.moduleCat_exact_f_f
  have hg := hS.moduleCat_surjective_g_f
  -- Compute the torsion of `C₂` with the boundary bases `shortExactBoundaryBasis` built from the
  -- chosen boundary bases of `C₁` and `C₃`, and lifts `t` of the chosen lifts of `C₃`.
  let t (j : ℤ) := shortExactBoundaryLift hg c₃ (j + 1) j
  have ht (j : ℤ) := shortExactBoundaryLift_spec hg c₃ (j + 1) j
  let β (j : ℤ) := shortExactBoundaryBasis hf hfg hg (by simp) (h₃ (j + 1))
    (chosenBoundaryBasis S.X₁ c₁ (j + 1) j) (chosenBoundaryBasis S.X₃ c₃ (j + 1) j) (t j) (ht j)
  let s (j : ℤ) :=
    Fin.append (fun k ↦ (S.f.f (j + 1)).hom (chosenBoundaryLift S.X₁ c₁ (j + 1) j k)) (t j)
  have hs (j : ℤ) : ∀ k, (S.X₂.d (j + 1) j).hom (s j k) = β j k :=
    d_append_shortExactBoundaryBasis hf hfg hg _ (h₃ (j + 1)) _ _ _ (ht j) _
      (chosenBoundaryLift_spec S.X₁ c₁ (j + 1) j)
  have hτ₁ := hasFiniteMulSupport_torsionBracket (c := c₁) hn₁ h₁
    (fun j ↦ chosenBoundaryBasis S.X₁ c₁ (j + 1) j)
    (fun j ↦ chosenBoundaryLift S.X₁ c₁ (j + 1) j)
    (fun j ↦ chosenBoundaryLift_spec S.X₁ c₁ (j + 1) j)
  have hτ₃ := hasFiniteMulSupport_torsionBracket (c := c₃) hn₃ h₃
    (fun j ↦ chosenBoundaryBasis S.X₃ c₃ (j + 1) j)
    (fun j k ↦ (S.g.f (j + 1)).hom (t j k)) ht
  -- The Koszul sign is `1` in every degree where `C₁` vanishes.
  have hε : Function.HasFiniteMulSupport fun j : ℤ ↦
      (-1 : F) ^ (finrank F (LinearMap.range (S.X₃.d (j + 1 + 1) (j + 1)).hom) *
        finrank F (LinearMap.range (S.X₁.d (j + 1) j).hom)) := by
    simpa only [Nat.mul_comm] using hasFiniteMulSupport_neg_one_pow_finrank_mul S.X₁ c₁ hn₁
      fun j ↦ finrank F (LinearMap.range (S.X₃.d (j + 1 + 1) (j + 1)).hom)
  rw [reidemeisterTorsion_eq_finprod hn (hS.acyclic_X₂ h₁ h₃) β s hs,
    reidemeisterTorsion_eq_finprod hn₁ h₁ (fun j ↦ chosenBoundaryBasis S.X₁ c₁ (j + 1) j)
      (fun j ↦ chosenBoundaryLift S.X₁ c₁ (j + 1) j)
      (fun j ↦ chosenBoundaryLift_spec S.X₁ c₁ (j + 1) j),
    reidemeisterTorsion_eq_finprod hn₃ h₃ (fun j ↦ chosenBoundaryBasis S.X₃ c₃ (j + 1) j)
      (fun j k ↦ (S.g.f (j + 1)).hom (t j k)) ht,
    ← finprod_mul_distrib hτ₁ hτ₃, ← finprod_mul_distrib hε (hτ₁.fun_mul hτ₃)]
  refine finprod_congr fun j ↦ ?_
  rw [torsionBracket_shortExactBoundaryBasis hf hfg hg hc₁ hc₃ (h' := h₁ (j + 1))
    (hs' := chosenBoundaryLift_spec S.X₁ c₁ (j + 1) j), mul_zpow, mul_zpow]
  congr 1
  rcases Int.units_eq_one_or j.negOnePow with hj | hj <;> simp [hj, ← inv_pow]

end ShortExact

section Splitting

/-! ### Split short exact sequences and direct sums -/

/-- **Torsion of a split short exact sequence.** Let `0 → C₁ → C₂ → C₃ → 0` be a split short exact
sequence of chain complexes of vector spaces, with compatible bases: the basis `c₂ i` of `C₂ᵢ` is
the image of the basis `c₁ i` of `C₁ᵢ` followed by lifts of the basis `c₃ i` of `C₃ᵢ`. Then
`τ(C₂) = ε · τ(C₁) · τ(C₃)`, with the sign `ε = ∏ⱼ (-1) ^ (dim B₃,ⱼ₊₁ · dim B₁,ⱼ)` given by the
dimensions of the boundaries `Bₖ,ⱼ ⊆ Cₖ,ⱼ`. This holds for all complexes: when `C₁` or `C₃` is
not acyclic, neither is `C₂`, and both sides are `0`. -/
theorem reidemeisterTorsion_eq_mul_of_splitting
    {S : ShortComplex (ChainComplex (ModuleCat F) ℤ)} (σ : S.Splitting) {n₁ n₃ : ℤ → ℕ}
    (c₁ : ∀ i, Basis (Fin (n₁ i)) F (S.X₁.X i)) (c₃ : ∀ i, Basis (Fin (n₃ i)) F (S.X₃.X i))
    (c₂ : ∀ i, Basis (Fin (n₁ i + n₃ i)) F (S.X₂.X i))
    (hc₁ : ∀ i k, c₂ i (Fin.castAdd (n₃ i) k) = (S.f.f i).hom (c₁ i k))
    (hc₃ : ∀ i k, (S.g.f i).hom (c₂ i (Fin.natAdd (n₁ i) k)) = c₃ i k) :
    S.X₂.reidemeisterTorsion c₂ =
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (S.X₃.d (j + 1 + 1) (j + 1)).hom) *
        finrank F (LinearMap.range (S.X₁.d (j + 1) j).hom))) *
      (S.X₁.reidemeisterTorsion c₁ * S.X₃.reidemeisterTorsion c₃) := by
  by_cases h : S.X₁.Acyclic ∧ S.X₃.Acyclic
  · exact reidemeisterTorsion_eq_mul_of_shortExact σ.shortExact h.1 h.2 c₁ c₃ c₂ hc₁ hc₃
  rw [reidemeisterTorsion_of_not_acyclic _ _ fun h₂ ↦ h ⟨σ.acyclic_X₁ h₂, σ.acyclic_X₃ h₂⟩]
  rcases not_and_or.1 h with h | h <;> simp [reidemeisterTorsion_of_not_acyclic _ _ h]

variable {C₁ C₃ : ChainComplex (ModuleCat F) ℤ} {n₁ n₃ : ℤ → ℕ}

/-- **Torsion of a direct sum.** The torsion of the biproduct `C₁ ⊞ C₃` of two based complexes,
based in each degree by the basis of `C₁` followed by the basis of `C₃`, is
`τ(C₁ ⊞ C₃) = ε · τ(C₁) · τ(C₃)`, with the sign `ε = ∏ⱼ (-1) ^ (dim B₃,ⱼ₊₁ · dim B₁,ⱼ)` given by
the dimensions of the boundaries `Bₖ,ⱼ ⊆ Cₖ,ⱼ`. This holds for all complexes: `C₁ ⊞ C₃` is acyclic
exactly when `C₁` and `C₃` both are, and both sides are `0` otherwise. -/
theorem reidemeisterTorsion_biprod (c₁ : ∀ i, Basis (Fin (n₁ i)) F (C₁.X i))
    (c₃ : ∀ i, Basis (Fin (n₃ i)) F (C₃.X i)) :
    (C₁ ⊞ C₃).reidemeisterTorsion (fun i ↦ (biprodXBasis (c₁ i) (c₃ i)).reindex finSumFinEquiv) =
      (∏ᶠ j : ℤ, (-1 : F) ^ (finrank F (LinearMap.range (C₃.d (j + 1 + 1) (j + 1)).hom) *
        finrank F (LinearMap.range (C₁.d (j + 1) j).hom))) *
      (C₁.reidemeisterTorsion c₁ * C₃.reidemeisterTorsion c₃) :=
  reidemeisterTorsion_eq_mul_of_splitting (ShortComplex.Splitting.ofHasBinaryBiproduct C₁ C₃) c₁ c₃
    _ (by simp) (by simp [← ModuleCat.comp_apply])

end Splitting

section ScalarExtension

/-! ### Scalar extension along a homomorphism of fields -/

variable {C c} {K : Type*} [Field K] (φ : F →+* K) {D : ChainComplex (ModuleCat K) ℤ}
  {e : ∀ i, Basis (Fin (n i)) K (D.X i)}
  (hd : ∀ i, LinearMap.toMatrix (e (i + 1)) (e i) (D.d (i + 1) i).hom =
    (LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map φ)

include hd in
/-- **Scalar extension of the torsion.** Let `φ : F →+* K` be a homomorphism of fields, and let
`D` be a complex of vector spaces over `K` with bases `e i` in which the matrices of the
differentials are the images under `φ` of the matrices of the differentials of `C` in the bases
`c i`; that is, `(D, e)` is the scalar extension of `(C, c)` along `φ`. Then the torsion of `D` is
the image under `φ` of the torsion of `C`. This holds for every complex: `D` is acyclic exactly when
`C` is, and both torsions are `0` otherwise. -/
theorem map_reidemeisterTorsion : φ (C.reidemeisterTorsion c) = D.reidemeisterTorsion e := by
  by_cases hn : {i | n i ≠ 0}.Finite
  swap
  · simp [reidemeisterTorsion_of_not_finite _ _ hn]
  have hDC : D.Acyclic ↔ C.Acyclic :=
    acyclic_iff_of_toMatrix_eq φ fun i j (hij : j + 1 = i) ↦ hij ▸ hd j
  by_cases h : C.Acyclic
  swap
  · rw [reidemeisterTorsion_of_not_acyclic C c h, reidemeisterTorsion_of_not_acyclic D e
      (mt hDC.1 h), map_zero]
  have hD := hDC.2 h
  have hcomm (j : ℤ) (x : C.X (j + 1)) :
      (D.d (j + 1) j).hom ((c (j + 1)).semilinearMap φ (e (j + 1)) x) =
        (c j).semilinearMap φ (e j) ((C.d (j + 1) j).hom x) :=
    LinearMap.toMatrix_eq_map_toMatrix_iff.1 (hd j) x
  -- The images of the chosen boundary bases of `C` form boundary bases of `D`, and the images of
  -- the chosen lifts are lifts of them.
  let b (j : ℤ) := boundaryBasisSemilinearMap φ (hd j) (chosenBoundaryBasis C c (j + 1) j)
  have hs (j : ℤ) (k) :
      (D.d (j + 1) j).hom
        ((c (j + 1)).semilinearMap φ (e (j + 1)) (chosenBoundaryLift C c (j + 1) j k)) =
        b j k := by
    rw [coe_boundaryBasisSemilinearMap, hcomm, chosenBoundaryLift_spec]
  rw [reidemeisterTorsion_eq_finprod hn h (fun j ↦ chosenBoundaryBasis C c (j + 1) j)
      (fun j ↦ chosenBoundaryLift C c (j + 1) j)
      (fun j ↦ chosenBoundaryLift_spec C c (j + 1) j),
    reidemeisterTorsion_eq_finprod hn hD b
      (fun j ↦ (c (j + 1)).semilinearMap φ (e (j + 1)) ∘ chosenBoundaryLift C c (j + 1) j) hs]
  refine (MonoidHom.map_finprod_of_injective (φ : F →* K) φ.injective _).trans
    (finprod_congr fun j ↦ ?_)
  rw [MonoidHom.coe_ofClass, map_zpow₀, torsionBracket_semilinearMap φ _ _ (h (j + 1)) (hD (j + 1))
    _ _ _ _ _ _ (coe_boundaryBasisSemilinearMap φ (hd (j + 1)) _) (hs j)]

end ScalarExtension

section Iso

variable {C} {D : ChainComplex (ModuleCat F) ℤ} (e : C ≅ D)

/-- The torsion is invariant under isomorphisms of based complexes: transporting the bases `c i`
of `C` along an isomorphism `e : C ≅ D` gives bases of `D` for which `D` has the same torsion as
`C`. -/
theorem reidemeisterTorsion_map :
    D.reidemeisterTorsion (fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv) =
      C.reidemeisterTorsion c := by
  -- `D` with the transported bases is the scalar extension of `C` along the identity: the
  -- matrices of the differentials agree.
  refine (map_reidemeisterTorsion (RingHom.id F) fun i ↦ ?_).symm
  ext k l
  simp only [LinearMap.toMatrix_apply, Basis.map_repr, Iso.toLinearEquiv_symm, Basis.map_apply,
    Iso.toLinearEquiv_apply, Hom.isoApp_hom, Hom.comm_apply, LinearEquiv.trans_apply, Iso.symm_hom,
    Hom.isoApp_inv, RingHom.coe_id, Matrix.map_apply, id_eq]
  rw [← ConcreteCategory.comp_apply, ← comp_f, e.hom_inv_id, id_f, ConcreteCategory.id_apply]

/-- The torsion under an isomorphism `e : C ≅ D` of complexes with bases `c i` and `c' i`: if
`Aᵢ` is the matrix of `eᵢ : Cᵢ → Dᵢ` in the bases `c i` and `c' i`, then
`τ(C, c) = τ(D, c') · ∏ᵢ det (Aᵢ) ^ ((-1) ^ i)`. When `C` and `D` have the same chain spaces and
bases, the differential of `C` is the conjugate `A⁻¹ d A` of the differential `d` of `D` by the
degreewise automorphisms `Aᵢ`, and this is the formula
`τ(A⁻¹ d A) = τ(d) · ∏ᵢ det (Aᵢ) ^ ((-1) ^ i)`. -/
theorem reidemeisterTorsion_eq_mul_finprod_det_toMatrix (c' : ∀ i, Basis (Fin (n i)) F (D.X i)) :
    C.reidemeisterTorsion c = D.reidemeisterTorsion c' *
      ∏ᶠ i : ℤ, (LinearMap.toMatrix (c i) (c' i) (e.hom.f i).hom).det ^ (i.negOnePow : ℤ) := by
  rw [← reidemeisterTorsion_map c e, reidemeisterTorsion_eq_mul_finprod_det D c']
  congr 1
  refine finprod_congr fun i ↦ ?_
  rw [Basis.det_apply]
  congr 3
  ext k
  simp

end Iso

end HomologicalComplex
