/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Extend
public import TauCeti.AlgebraicTopology.Cellular.Covering
public import TauCeti.RepresentationTheory.Rep.Free

/-!
# The based cellular chain complex of a regular cover over the group ring

Let `p : E → B` be the quotient covering map of a free action of a group `G` on `E`
(`IsQuotientCoveringMap p G`), and let `C` be a CW complex in the Hausdorff space `B`, lifted to
the CW complex `p ⁻¹' C`. The cellular chain complex of the lift is a chain complex of
representations of `G` (`TauCeti.cellularChainComplexRep`), each term free on chosen lifts of the
cells of `C` (`TauCeti.cellularChainRepIsoFree`).

This file turns it into a based chain complex of modules over the group ring `R[G]`, indexed by
`ℤ`. When `G` is commutative, so that `R[G]` is a commutative ring, this is the form taken by the
based-complex constructions on chain complexes of modules, such as the coordinate base change
`HomologicalComplex.matrixBaseChange` along a ring homomorphism out of `R[G]` and the Reidemeister
torsion of the resulting complex. The complex
`TauCeti.cellularChainComplexGroupRing` is the image of the equivariant cellular chain complex
under `Rep.toModuleMonoidAlgebra`, extended by zero to negative degrees. Given lifts `s n i` of the
`n`-cells `i` of `C`, numbered by `e n : cell C n ≃ Fin (k n)`, its term in degree `n` has the
basis `TauCeti.cellularChainComplexGroupRingBasis` whose `j`-th vector corresponds to the cellular
basis vector of the lifted cell `s n ((e n).symm j)`.

In these bases the differentials are the equivariant cellular incidence matrices
(`TauCeti.cellularChainComplexGroupRingBasis_repr_d`): the coefficient of `g` in the entry at
`(j, i)` of the differential from degree `n + 1` to degree `n` is the cellular incidence number of
the lifted cells `s (n + 1) ((e (n + 1)).symm i)` and `g • s n ((e n).symm j)`. For a commutative
group this is the matrix of the differential (`TauCeti.toMatrix_cellularChainComplexGroupRing_d`),
so the coordinate base change along `φ : R[G] →+* K` has as differentials the images under `φ` of
these group-ring incidence matrices (`HomologicalComplex.toMatrix_matrixBaseChange_d`).

The lifts are determined only up to the action of `G`: if the lifts `s'` are the translates
`g n i • s n i` of the lifts `s`, the basis vector of a cell `i` for `s'` is the deck monomial
`[g n i]` times its basis vector for `s`, whatever the numberings of the cells
(`TauCeti.cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul`).

## Main definitions

* `TauCeti.cellularChainComplexGroupRing`: the cellular chain complex of the lift, as a chain
  complex of `R[G]`-modules indexed by `ℤ`.
* `TauCeti.cellularChainComplexGroupRingXIso`: its term in degree `n ≥ 0` is the `R[G]`-module of
  the `n`-th equivariant cellular chain group.
* `TauCeti.cellularChainComplexGroupRingBasis`: its bases given by numbered lifts of the cells.

## Main results

* `TauCeti.cellularChainComplexGroupRing_d`, `TauCeti.isZero_cellularChainComplexGroupRing_X`: its
  differentials in nonnegative degrees are the equivariant cellular differentials, and it vanishes
  in negative degrees.
* `TauCeti.cellularChainComplexGroupRingBasis_natCast_apply`: the basis vectors are the cellular
  basis vectors of the chosen lifts.
* `TauCeti.coeff_cellularChainComplexGroupRingBasis_repr`: the coordinates of a chain are its
  cellular coefficients on the translates of the chosen lifts.
* `TauCeti.cellularChainComplexGroupRingBasis_repr_d`: the coordinates of the differential of a
  basis vector are the cellular incidence numbers of the lifted cells.
* `TauCeti.toMatrix_cellularChainComplexGroupRing_d`: for a commutative group, the matrices of the
  differentials are the equivariant cellular incidence matrices.
* `TauCeti.cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul`: translating the lifts
  multiplies the basis vectors by deck monomials.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section I.4, free `G`-complexes
  and their cellular chains.
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426: the cellular chain
  complex of a covering as a based free complex over the group ring.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (C : Set B) {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex C] (R : Type w) [CommRing R]

/-- **The cellular chain complex of a regular cover over the group ring**: the cellular chain
complex of the lift `p ⁻¹' C` of `C`, as a chain complex of modules over `R[G]` through the action
of `G` by covering translations, extended by zero to negative degrees. -/
def cellularChainComplexGroupRing : ChainComplex (ModuleCat.{w} (MonoidAlgebra R G)) ℤ :=
  ((Rep.toModuleMonoidAlgebra.{w, w, w}.mapHomologicalComplex _).obj
    (cellularChainComplexRep C hG R)).extend ComplexShape.embeddingDownNatDownInt

/-- In degree `n ≥ 0`, the term of `TauCeti.cellularChainComplexGroupRing` is the `R[G]`-module of
the `n`-th term of the equivariant cellular chain complex `TauCeti.cellularChainComplexRep`. -/
def cellularChainComplexGroupRingXIso (n : ℕ) :
    (cellularChainComplexGroupRing C hG R).X n ≅
      Rep.toModuleMonoidAlgebra.obj ((cellularChainComplexRep C hG R).X n) :=
  HomologicalComplex.extendXIso _ _ (ComplexShape.embeddingDownNatDownInt_f n)

/-- In negative degrees, `TauCeti.cellularChainComplexGroupRing` is zero. -/
lemma isZero_cellularChainComplexGroupRing_X {i : ℤ} (hi : i < 0) :
    IsZero ((cellularChainComplexGroupRing C hG R).X i) :=
  HomologicalComplex.isZero_extend_embeddingDownNatDownInt_X _ hi

/-- Between nonnegative degrees, the differential of `TauCeti.cellularChainComplexGroupRing` is the
`R[G]`-linear map attached to the equivariant cellular differential. -/
lemma cellularChainComplexGroupRing_d (i j : ℕ) :
    (cellularChainComplexGroupRing C hG R).d i j =
      (cellularChainComplexGroupRingXIso C hG R i).hom ≫
        Rep.toModuleMonoidAlgebra.map ((cellularChainComplexRep C hG R).d i j) ≫
          (cellularChainComplexGroupRingXIso C hG R j).inv :=
  HomologicalComplex.extend_d_eq _ _ _ _

variable (s : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
  (hs : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s n i)).1 = i)

/-- The term of degree `n` of the equivariant cellular chain complex, as the free representation
on the `n`-cells of `C`, the generator at `i` corresponding to the lifted cell `s n i`. -/
private def cellularChainComplexRepXIsoFree (n : ℕ) :
    (cellularChainComplexRep C hG R).X n ≅ Rep.free R G (cell C n) :=
  eqToIso (cellularChainComplexRep_X C hG R n) ≪≫ cellularChainRepIsoFree C hG R (s n) (hs n)

variable {k : ℕ → ℕ} (e : ∀ n, cell C n ≃ Fin (k n))

/-- The basis of `TauCeti.cellularChainComplexGroupRing` given by lifts `s n i` of the cells of
`C`, numbered by `e n`: in degree `n ≥ 0` its `j`-th vector corresponds to the cellular basis
vector of the lifted cell `s n ((e n).symm j)`, and it is empty in negative degrees. -/
def cellularChainComplexGroupRingBasis (i : ℤ) :
    Basis (Fin (extendRank k i)) (MonoidAlgebra R G)
      ((cellularChainComplexGroupRing C hG R).X i) :=
  ChainComplex.extendBasis _
    (fun n ↦ (Rep.asModuleBasisOfIsoFree
      (cellularChainComplexRepXIsoFree C hG R s hs n)).reindex (e n)) i

/-- The `j`-th basis vector of `TauCeti.cellularChainComplexGroupRingBasis` in degree `n ≥ 0` is
the cellular basis vector of the lifted cell `s n ((e n).symm j)`, read in the cellular chain
group of the lift through `TauCeti.cellularChainComplexGroupRingXIso` and
`TauCeti.cellularChainComplexRep_X`. -/
theorem cellularChainComplexGroupRingBasis_natCast_apply (n : ℕ)
    (j : Fin (extendRank k n)) :
    letI := cwComplexPreimage C hG.isCoveringMap
    haveI := hG.isCoveringMap.t2Space
    (eqToHom (cellularChainComplexRep_X C hG R n)).hom
        (((cellularChainComplexRep C hG R).X n).ρ.asModuleEquiv
          ((cellularChainComplexGroupRingXIso C hG R n).hom.hom
            (cellularChainComplexGroupRingBasis C hG R s hs e n j))) =
      cellularChainBasis (p ⁻¹' C) R n (s n ((e n).symm j)) := by
  let := cwComplexPreimage C hG.isCoveringMap
  have := hG.isCoveringMap.t2Space
  unfold cellularChainComplexGroupRingBasis cellularChainComplexGroupRingXIso
    cellularChainComplexGroupRing
  rw [ChainComplex.extendBasis_natCast_apply, ModuleCat.hom_inv_apply, Basis.reindex_apply,
    Rep.asModuleEquiv_asModuleBasisOfIsoFree]
  have hinv : (cellularChainComplexRepXIsoFree C hG R s hs n).inv ≫
      eqToHom (cellularChainComplexRep_X C hG R n) =
        (cellularChainRepIsoFree C hG R (s n) (hs n)).inv := by
    simp [cellularChainComplexRepXIsoFree]
  have h := congrArg (fun f ↦ f.hom (Finsupp.single ((e n).symm j) (MonoidAlgebra.single 1 1)))
    hinv
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  rw [h, cellularChainRepIsoFree_inv_hom_single, one_smul]

/-- **The coordinates in the based cellular chain complex over the group ring are the cellular
coefficients of the lifts**: the coefficient of `g` in the coordinate at `j` of a chain `x` in
degree `n ≥ 0` is the coefficient of `x`, read in the cellular chain group of the lift through
`TauCeti.cellularChainComplexGroupRingXIso` and `TauCeti.cellularChainComplexRep_X`, on the lifted
cell `g • s n ((e n).symm j)`. -/
theorem coeff_cellularChainComplexGroupRingBasis_repr (n : ℕ)
    (x : (cellularChainComplexGroupRing C hG R).X n) (j : Fin (extendRank k n)) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    (((cellularChainComplexGroupRingBasis C hG R s hs e n).repr x) j).coeff g =
      (cellularChainBasis (p ⁻¹' C) R n).repr
        ((eqToHom (cellularChainComplexRep_X C hG R n)).hom
          (((cellularChainComplexRep C hG R).X n).ρ.asModuleEquiv
            ((cellularChainComplexGroupRingXIso C hG R n).hom.hom x)))
        (g • s n ((e n).symm j)) := by
  let := cwComplexPreimage C hG.isCoveringMap
  let := cellPreimageMulAction C hG n
  have := hG.isCoveringMap.t2Space
  -- In degree `n`, the coordinates are those in the free basis of the image of `x` in the
  -- equivariant cellular chain group.
  have hx : (cellularChainComplexGroupRingBasis C hG R s hs e n).repr x =
      ((Rep.asModuleBasisOfIsoFree (cellularChainComplexRepXIsoFree C hG R s hs n)).reindex
        (e n)).repr ((cellularChainComplexGroupRingXIso C hG R n).hom.hom x) :=
    ChainComplex.extendBasis_natCast_repr _ _ n x
  rw [hx, Basis.repr_reindex_apply, Rep.asModuleBasisOfIsoFree_repr]
  simp only [cellularChainComplexRepXIsoFree, Iso.trans_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  exact coeff_cellularChainRepIsoFree_hom_hom_apply C hG R (s n) (hs n) _ _ g

/-- **The differentials of the based cellular chain complex over the group ring are the
equivariant cellular incidence numbers**: the coefficient of `g` in the coordinate at `j` of the
differential of the `i`-th basis vector in degree `n + 1` is the coefficient, in the cellular
boundary of the lifted cell `s (n + 1) ((e (n + 1)).symm i)`, of the lifted cell
`g • s n ((e n).symm j)`. -/
theorem cellularChainComplexGroupRingBasis_repr_d (n : ℕ)
    (i : Fin (extendRank k (n + 1 : ℕ))) (j : Fin (extendRank k n))
    (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    (((cellularChainComplexGroupRingBasis C hG R s hs e n).repr
        ((cellularChainComplexGroupRing C hG R).d (n + 1 : ℕ) n
          (cellularChainComplexGroupRingBasis C hG R s hs e (n + 1 : ℕ) i))) j).coeff g =
      (cellularChainBasis (p ⁻¹' C) R n).repr
        ((cellularDifferential (p ⁻¹' C) (ModuleCat.of R R) n).hom
          (cellularChainBasis (p ⁻¹' C) R (n + 1) (s (n + 1) ((e (n + 1)).symm i))))
        (g • s n ((e n).symm j)) := by
  let := cwComplexPreimage C hG.isCoveringMap
  let := cellPreimageMulAction C hG n
  have := hG.isCoveringMap.t2Space
  -- Up to the transports of the free identifications, the differential is the equivariant
  -- cellular differential.
  have hd : (cellularChainComplexRepXIsoFree C hG R s hs (n + 1)).inv ≫
      (cellularChainComplexRep C hG R).d (n + 1) n ≫
        (cellularChainComplexRepXIsoFree C hG R s hs n).hom =
      (cellularChainRepIsoFree C hG R (s (n + 1)) (hs (n + 1))).inv ≫
        cellularDifferentialRep C hG R n ≫ (cellularChainRepIsoFree C hG R (s n) (hs n)).hom := by
    simp [cellularChainComplexRepXIsoFree, cellularChainComplexRep_d]
  have h := congrArg (fun f ↦ ((f.hom (Finsupp.single ((e (n + 1)).symm i)
    (MonoidAlgebra.single 1 1))) ((e n).symm j)).coeff g) hd
  simp only [Rep.hom_comp] at h
  unfold cellularChainComplexGroupRingBasis cellularChainComplexGroupRing
  rw [ChainComplex.extendBasis_repr_extend_d, Basis.repr_reindex_apply, Basis.reindex_apply,
    Functor.mapHomologicalComplex_obj_d, Rep.asModuleBasisOfIsoFree_repr_toModuleMonoidAlgebra_map]
  refine h.trans ?_
  simp only [Representation.IntertwiningMap.comp_apply]
  rw [cellularChainRepIsoFree_inv_hom_single, one_smul, coeff_cellularChainRepIsoFree_hom_hom_apply]
  exact congrArg (fun x ↦ (cellularChainBasis (p ⁻¹' C) R n).repr x (g • s n ((e n).symm j)))
    (LinearMap.congr_fun (cellularDifferentialRep_hom_toLinearMap C hG R n) _)

/-- **Translating the lifts multiplies the cellular basis vectors by deck monomials.** If the
lifts `s'` are the translates `g n i • s n i` of the lifts `s`, then in degree `n ≥ 0` the basis
vector of `TauCeti.cellularChainComplexGroupRingBasis` for `s'` and the numbering `e'` is the deck
monomial `[g n i]` times the basis vector for `s` and `e` of the same cell `i`. -/
theorem cellularChainComplexGroupRingBasis_natCast_apply_of_eq_smul
    {s' : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n}
    {hs' : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s' n i)).1 = i}
    {e' : ∀ n, cell C n ≃ Fin (k n)} {g : ∀ n, cell C n → G}
    (hss' : letI := cwComplexPreimage C hG.isCoveringMap
      ∀ n i, letI := cellPreimageMulAction C hG n; s' n i = g n i • s n i)
    (n : ℕ) (j : Fin (extendRank k n)) :
    cellularChainComplexGroupRingBasis C hG R s' hs' e' n j =
      MonoidAlgebra.of R G (g n ((e' n).symm j)) •
        cellularChainComplexGroupRingBasis C hG R s hs e n (e n ((e' n).symm j)) := by
  let := cwComplexPreimage C hG.isCoveringMap
  let := cellPreimageMulAction C hG n
  have := hG.isCoveringMap.t2Space
  classical
  -- Compare the coordinates in the basis for `s` and `e`, coefficient by coefficient.
  refine (cellularChainComplexGroupRingBasis C hG R s hs e n).repr.injective <|
    Finsupp.ext fun j' ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun h ↦ ?_
  rw [coeff_cellularChainComplexGroupRingBasis_repr,
    cellularChainComplexGroupRingBasis_natCast_apply, Basis.repr_self, LinearEquiv.map_smul,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul,
    MonoidAlgebra.of_apply]
  -- The lifted cell `s' n i` is `h • s n i'` exactly when `i' = i` and `h = g n i`.
  have hcell : ∀ i i' : cell C n, s' n i = h • s n i' ↔ i = i' ∧ g n i = h := by
    intro i i'
    rw [hss']
    refine ⟨fun hgh ↦ ?_, fun ⟨hii', hgh⟩ ↦ by rw [← hii', hgh]⟩
    have hii' : i = i' := by
      have := congrArg (fun c ↦ (cellPreimageEquiv C hG.isCoveringMap n c).1) hgh
      simpa only [cellPreimageEquiv_smul_fst, hs] using this
    subst hii'
    have := isCancelSMul_cellPreimage C hG (n := n)
    exact ⟨rfl, IsCancelSMul.right_cancel _ _ _ hgh⟩
  by_cases hj : e n ((e' n).symm j) = j'
  · subst hj
    simp only [Equiv.symm_apply_apply, ite_true]
    rw [mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr ((hcell _ _).trans (and_iff_right rfl)) rfl rfl
  · rw [ite_eq_right hj, mul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_eq_right]
    rw [hcell]
    rintro ⟨hii', -⟩
    exact hj (by rw [hii', Equiv.apply_symm_apply])

/-- **The matrices of the differentials of the based cellular chain complex over the group ring
are the equivariant cellular incidence matrices.** For a commutative group `G`, the coefficient of
`g` in the entry at `(j, i)` of the matrix of the differential from degree `n + 1` to degree `n`
is the coefficient, in the cellular boundary of the lifted cell `s (n + 1) ((e (n + 1)).symm i)`,
of the lifted cell `g • s n ((e n).symm j)`. -/
theorem toMatrix_cellularChainComplexGroupRing_d {E B : Type w} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (C : Set B) {G : Type w} [CommGroup G] [MulAction G E]
    (hG : IsQuotientCoveringMap p G) [T2Space B] [CWComplex C] (R : Type w) [CommRing R]
    (s : ∀ n, cell C n → letI := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) n)
    (hs : ∀ n i, (cellPreimageEquiv C hG.isCoveringMap n (s n i)).1 = i) {k : ℕ → ℕ}
    (e : ∀ n, cell C n ≃ Fin (k n)) (n : ℕ) (j : Fin (extendRank k n))
    (i : Fin (extendRank k (n + 1 : ℕ))) (g : G) :
    letI := cwComplexPreimage C hG.isCoveringMap
    letI := cellPreimageMulAction C hG n
    haveI := hG.isCoveringMap.t2Space
    (LinearMap.toMatrix (cellularChainComplexGroupRingBasis C hG R s hs e (n + 1 : ℕ))
        (cellularChainComplexGroupRingBasis C hG R s hs e n)
        ((cellularChainComplexGroupRing C hG R).d (n + 1 : ℕ) n).hom j i).coeff g =
      (cellularChainBasis (p ⁻¹' C) R n).repr
        ((cellularDifferential (p ⁻¹' C) (ModuleCat.of R R) n).hom
          (cellularChainBasis (p ⁻¹' C) R (n + 1) (s (n + 1) ((e (n + 1)).symm i))))
        (g • s n ((e n).symm j)) := by
  rw [LinearMap.toMatrix_apply]
  exact cellularChainComplexGroupRingBasis_repr_d C hG R s hs e n i j g

end TauCeti
