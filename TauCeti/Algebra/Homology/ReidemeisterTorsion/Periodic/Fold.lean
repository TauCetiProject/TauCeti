/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.ParityFold
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Homology
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# The torsion of the parity fold of a bounded complex

Let `C` be a `ℤ`-graded chain complex of vector spaces, vanishing outside a finite set `S` of
degrees, and let `ChainComplex.parityFold C S` be its parity fold, the two-periodic complex whose
term of parity `r` is the product `∏ C.X j` over the degrees `j ∈ S` of parity `r`
(`TauCeti.Algebra.Homology.Periodic.ParityFold`). This is how the finite parity complex of a
Floer–Novikov theory whose relative grading is an integer grading relates to that integer complex.

Give each `C.X j` a basis `c j`, and the term of parity `r` of the fold the basis made of the bases
`c j` of the degrees of parity `r`, in an order `e r` (`ChainComplex.parityFoldBasis`). In these
bases the matrices of the differentials of the fold are made of those of `C`
(`ChainComplex.toMatrix_parityFold_d`), over any commutative ring. Over a field, give each
homology group `H_j(C)` a basis `h j`. The homology of parity `r` of the fold is the product of the
`H_j(C)` over the degrees of parity `r` (`ChainComplex.parityFoldHomologyEquiv`);
give it the basis made of the bases `h j`, in an order `f r`
(`ChainComplex.parityFoldHomologyBasis`). Then the torsion with based homology
`HomologicalComplex.parityTorsionWithHomology` of the two-periodic complex is, up to sign, the
torsion with based homology `HomologicalComplex.reidemeisterTorsionWithHomology` of `C`
(`ChainComplex.parityTorsionWithHomology_parityFold_eq_reidemeisterTorsionWithHomology_or_eq_neg`),
whether or not `C` is acyclic. For an acyclic complex the homology bases are empty, and this says
that the torsion `HomologicalComplex.parityTorsion` of the based fold is, up to sign, the
Reidemeister torsion `HomologicalComplex.reidemeisterTorsion` of `C`
(`ChainComplex.homologicalComplex_parityTorsion_parityFold_eq_reidemeisterTorsion_or_eq_neg`).

Both torsions are made of the same brackets: the torsion of `C` is the alternating product
`∏ⱼ [bⱼ zⱼ sⱼ₋₁ / cⱼ] ^ ((-1) ^ (j + 1))`, the brackets of odd degrees in the numerator, and the
torsion of the fold is the bracket of its odd term over the bracket of its even term. Taking the
bases of the boundaries, the homology representatives and the lifts of the fold to be those of
`C`, each concentrated in its degree, the vectors whose determinant is the bracket of the fold in
parity `r` are those of the brackets of `C` in the degrees of parity `r`, each concentrated in its
degree, in another order. The determinant of such a block family in the product basis is the
product of the determinants of the blocks (`Module.Basis.det_pi_single`), and the reordering
contributes a sign. The sign depends on the orders `e`, `f` and on the dimensions of the boundaries
and the homology, and torsions of parity complexes are in any case only defined up to sign when
their bases come from unordered generators; reordering the bases changes the torsion of the fold by
the signs of the permutations (`HomologicalComplex.parityTorsion_reindex`).

## Main definitions

* `ChainComplex.parityFoldBasis S c e`: the bases of the parity fold made of the bases `c j` of the
  terms of `C`.
* `ChainComplex.parityFoldHomologyBasis h f hS`: the bases of the homology of the parity fold made
  of the bases `h j` of the homologies of `C`.

## Main results

* `ChainComplex.toMatrix_parityFold_d`: the matrices of the differentials of the based parity fold
  are made of the matrices of the differentials of `C`.
* `ChainComplex.parityTorsionWithHomology_parityFold_eq_reidemeisterTorsionWithHomology_or_eq_neg`:
  the torsion with based homology of the parity fold is, up to sign, that of `C`.
* `ChainComplex.homologicalComplex_parityTorsion_parityFold_eq_reidemeisterTorsion_or_eq_neg`:
  the torsion of the based parity fold is, up to sign, the Reidemeister torsion of `C`.

## References

* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
-/

public section

noncomputable section

open CategoryTheory Limits Module

namespace ChainComplex

section BoundaryBasis

open HomologicalComplex (chosenBoundaryBasis chosenBoundaryLift chosenBoundaryLift_spec)

variable {F : Type*} [Field F] {C : ChainComplex (ModuleCat F) ℤ} {S : Finset ℤ}
  {n : ℤ → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The boundaries of `C` vanish in a degree outside `S`. -/
private theorem finrank_range_d_eq_zero_of_notMem (hS : ∀ j ∉ S, IsZero (C.X j)) {i k : ℤ}
    (hk : k ∉ S) : finrank F (LinearMap.range (C.d i k).hom) = 0 := by
  have := ModuleCat.subsingleton_of_isZero (hS k hk)
  exact Module.finrank_zero_of_subsingleton

/-- The boundaries of `C` vanish out of a degree outside `S`. -/
private theorem finrank_range_d_eq_zero_of_notMem_left (hS : ∀ j ∉ S, IsZero (C.X j))
    {i k : ℤ} (hi : i ∉ S) : finrank F (LinearMap.range (C.d i k).hom) = 0 := by
  have := ModuleCat.subsingleton_of_isZero (hS i hi)
  rw [LinearMap.range_eq_bot.2 (Subsingleton.elim _ _), finrank_bot]

variable (S) in
/-- The chosen lifts of the boundaries of `C` out of the degrees of parity `r`, as vectors of the
parity fold concentrated in one degree. -/
private def foldLift (r : ZMod 2)
    (t : Σ i : parityFoldDegrees S r, Fin (finrank F (LinearMap.range (C.d i (i - 1)).hom))) :
    ∀ j : parityFoldDegrees S r, C.X j :=
  Pi.single t.fst (chosenBoundaryLift C c t.fst (t.fst - 1) t.snd)

variable (S) in
/-- The images in the parity fold of the chosen lifts `foldLift`: the chosen bases of the
boundaries of `C` into the degrees of parity `s`, as vectors concentrated in one degree. -/
private def foldBoundary (r s : ZMod 2)
    (t : Σ i : parityFoldDegrees S r, Fin (finrank F (LinearMap.range (C.d i (i - 1)).hom))) :
    ∀ j : parityFoldDegrees S s, C.X j :=
  ((C.parityFold S).d r s).hom (foldLift S c r t)

/-- The components of the vectors `foldBoundary`. -/
private theorem foldBoundary_apply {r s : ZMod 2} (i : parityFoldDegrees S r)
    (l : Fin (finrank F (LinearMap.range (C.d i (i - 1)).hom))) (k : parityFoldDegrees S s) :
    foldBoundary S c r s ⟨i, l⟩ k = (C.d i k).hom (chosenBoundaryLift C c i (i - 1) l) :=
  parityFold_d_single_apply C S i _ k

/-- The image of a chosen lift is the chosen boundary basis vector, concentrated in the degree
below. -/
private theorem foldBoundary_eq {r s : ZMod 2} (i : parityFoldDegrees S r)
    (k : parityFoldDegrees S s) (hik : (i : ℤ) = k + 1)
    (l : Fin (finrank F (LinearMap.range (C.d i (i - 1)).hom))) :
    foldBoundary S c r s ⟨i, l⟩ =
      Pi.single k ((C.d i k).hom (chosenBoundaryLift C c i (i - 1) l)) :=
  parityFold_d_single C S i k hik _

/-- If `C` vanishes outside `S`, the vectors `foldBoundary` are linearly independent. -/
private theorem linearIndependent_foldBoundary (hS : ∀ j ∉ S, IsZero (C.X j)) {r s : ZMod 2}
    (hrs : r + 1 = s) : LinearIndependent F (foldBoundary S c r s) := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨i, l⟩
  by_cases hi : (i : ℤ) - 1 ∈ S
  swap
  · have h₀ := finrank_range_d_eq_zero_of_notMem hS (i := i) hi
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq l.isLt h₀)).elim
  -- Read off the component in degree `i - 1`, where only the vectors coming from degree `i` live.
  let k : parityFoldDegrees S s :=
    ⟨i - 1, by rw [← hrs]; exact mem_parityFoldDegrees_sub_one i.property hi⟩
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sigma] at hk
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun l' _ ↦ by
    rw [foldBoundary, foldLift, parityFold_d_single_apply_of_ne C S i' _ k fun h ↦
      hi' (Subtype.ext (by dsimp only [k] at h; omega)), smul_zero]) (by simp)] at hk
  simp only [foldBoundary_apply, k, chosenBoundaryLift_spec] at hk
  exact Fintype.linearIndependent_iff.1
    ((chosenBoundaryBasis C c i (i - 1)).linearIndependent.map' _ (Submodule.ker_subtype _))
    (fun l ↦ g ⟨i, l⟩) hk l

/-- The vectors `foldBoundary` span the boundaries of the parity fold. -/
private theorem span_foldBoundary {r s : ZMod 2} :
    Submodule.span F (Set.range (foldBoundary S c r s)) =
      LinearMap.range ((C.parityFold S).d r s).hom := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  rintro _ ⟨x, rfl⟩
  rw [← Finset.univ_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  -- Write the boundary of the component `x i` in the chosen basis, and lift it.
  let b := chosenBoundaryBasis C c i (i - 1)
  let y : LinearMap.range (C.d i (i - 1)).hom := ⟨_, x i, rfl⟩
  let u := ∑ l, b.repr y l • chosenBoundaryLift C c i (i - 1) l
  have hu : (C.d i (i - 1)).hom (x i - u) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul, chosenBoundaryLift_spec]
    rw [sub_eq_zero]
    have h := congrArg Subtype.val (b.sum_repr y)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  have hsplit : (Pi.single i (x i) : ∀ j : parityFoldDegrees S r, C.X j) =
      Pi.single i (x i - u) + ∑ l, b.repr y l •
        (Pi.single i (chosenBoundaryLift C c i (i - 1) l) :
          ∀ j : parityFoldDegrees S r, C.X j) := by
    have hlin := map_sum (LinearMap.single F (fun j : parityFoldDegrees S r ↦ C.X j) i)
      (fun l ↦ b.repr y l • chosenBoundaryLift C c i (i - 1) l) Finset.univ
    simp only [map_smul, LinearMap.coe_single] at hlin
    rw [← hlin, ← Pi.single_add, sub_add_cancel]
  rw [hsplit, map_add, parityFold_d_single_eq_zero C S i _ hu, zero_add, map_sum]
  exact Submodule.sum_mem _ fun l _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, l⟩, rfl⟩)

/-- The basis of the boundaries of the parity fold made of the vectors `foldBoundary`. -/
private def foldBoundaryBasis (hS : ∀ j ∉ S, IsZero (C.X j)) {r s : ZMod 2} (hrs : r + 1 = s) :
    Basis (Fin (Fintype.card (Σ i : parityFoldDegrees S r,
      Fin (finrank F (LinearMap.range (C.d i (i - 1)).hom))))) F
      (LinearMap.range ((C.parityFold S).d r s).hom) :=
  ((Basis.span (linearIndependent_foldBoundary c hS hrs)).map
    (LinearEquiv.ofEq _ _ (span_foldBoundary c))).reindex (Fintype.equivFin _)

private theorem coe_foldBoundaryBasis (hS : ∀ j ∉ S, IsZero (C.X j)) {r s : ZMod 2}
    (hrs : r + 1 = s) (t) :
    (foldBoundaryBasis c hS hrs t : (C.parityFold S).X s) =
      foldBoundary S c r s ((Fintype.equivFin _).symm t) := by
  simp only [foldBoundaryBasis, Basis.reindex_apply, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.span_apply]

/-- The lifts `foldLift` are lifts of the basis `foldBoundaryBasis`. -/
private theorem foldLift_spec (hS : ∀ j ∉ S, IsZero (C.X j)) {r s : ZMod 2} (hrs : r + 1 = s)
    (t) : ((C.parityFold S).d r s).hom ((foldLift S c r ∘ (Fintype.equivFin _).symm) t) =
      foldBoundaryBasis c hS hrs t :=
  (coe_foldBoundaryBasis c hS hrs t).symm

end BoundaryBasis

section Basis

variable {R : Type*} [Ring R] {C : ChainComplex (ModuleCat R) ℤ} {S : Finset ℤ} {n : ℤ → ℕ}
  (c : ∀ i, Basis (Fin (n i)) R (C.X i)) {m : ZMod 2 → ℕ}
  (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r))

variable (S) in
/-- The basis of the term of parity `r` of the parity fold made of the bases `c j` of the terms of
`C` of parity `r`, ordered by `e r`. -/
def parityFoldBasis (r : ZMod 2) : Basis (Fin (m r)) R ((C.parityFold S).X r) :=
  (Pi.basis fun j : parityFoldDegrees S r ↦ c j).reindex (e r)

/-- The basis vectors of `parityFoldBasis` are the basis vectors of the terms of `C`, each
concentrated in its degree. -/
@[simp]
theorem parityFoldBasis_apply (r : ZMod 2) (t : Fin (m r)) :
    parityFoldBasis S c e r t = Pi.single ((e r).symm t).fst (c _ ((e r).symm t).snd) := by
  rw [parityFoldBasis, Basis.reindex_apply, Pi.basis_apply]

/-- The coordinates of a vector in `parityFoldBasis` are the coordinates of its components in the
bases of the terms of `C`. -/
@[simp]
theorem parityFoldBasis_repr (r : ZMod 2) (x : (C.parityFold S).X r) (t : Fin (m r)) :
    (parityFoldBasis S c e r).repr x t = (c _).repr (x ((e r).symm t).fst) ((e r).symm t).snd := by
  rw [parityFoldBasis, Basis.repr_reindex_apply, Pi.basis_repr]

end Basis

/-- **The matrices of the differentials of the based parity fold.** In the bases
`parityFoldBasis`, the entry of the differential of the parity fold at the basis vectors
`(j, a)` of parity `r` and `(k, b)` of parity `s` is the entry at `a` and `b` of the matrix of the
differential `C.d j k` in the bases `c j` and `c k`. -/
theorem toMatrix_parityFold_d {R : Type*} [CommRing R] {C : ChainComplex (ModuleCat R) ℤ}
    {S : Finset ℤ} {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) R (C.X i)) {m : ZMod 2 → ℕ}
    (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r)) (r s : ZMod 2)
    (u : Fin (m s)) (t : Fin (m r)) :
    LinearMap.toMatrix (parityFoldBasis S c e r) (parityFoldBasis S c e s)
        ((C.parityFold S).d r s).hom u t =
      LinearMap.toMatrix (c ((e r).symm t).fst) (c ((e s).symm u).fst)
        (C.d ((e r).symm t).fst ((e s).symm u).fst).hom ((e s).symm u).snd ((e r).symm t).snd := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, parityFoldBasis_repr,
    parityFoldBasis_apply, parityFold_d_single_apply]

section Torsion

open HomologicalComplex (chosenBoundaryBasis chosenBoundaryLift chosenBoundaryLift_spec
  chosenCycle chosenCycle_spec torsionBracketWithHomology)

variable {F : Type*} [Field F] {C : ChainComplex (ModuleCat F) ℤ} {S : Finset ℤ}
  {n : ℤ → ℕ}
  (c : ∀ i, Basis (Fin (n i)) F (C.X i)) {m : ZMod 2 → ℕ}
  (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r))

variable {k : ℤ → ℕ} (h : ∀ i, Basis (Fin (k i)) F (C.homology i)) {μ : ZMod 2 → ℕ}
  (f : ∀ r, (Σ j : parityFoldDegrees S r, Fin (k j)) ≃ Fin (μ r))

/-- The basis of the homology of parity `r` of the parity fold made of the bases `h j` of the
homologies of `C` in the degrees of parity `r`, ordered by `f r`, through the identification
`ChainComplex.parityFoldHomologyEquiv` of that homology with their product. -/
def parityFoldHomologyBasis (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2) :
    Basis (Fin (μ r)) F ((C.parityFold S).homology r) :=
  ((Pi.basis fun j : parityFoldDegrees S r ↦ h j).reindex (f r)).map
    (parityFoldHomologyEquiv hS r).symm

/-- The basis vectors of `parityFoldHomologyBasis` are the classes corresponding to the basis
vectors of the homologies of `C`, each concentrated in its degree. -/
@[simp]
theorem parityFoldHomologyBasis_apply (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2)
    (t : Fin (μ r)) :
    parityFoldHomologyBasis h f hS r t =
      (parityFoldHomologyEquiv hS r).symm
        (Pi.single ((f r).symm t).fst (h _ ((f r).symm t).snd)) := by
  rw [parityFoldHomologyBasis, Basis.map_apply, Basis.reindex_apply, Pi.basis_apply]

/-- The coordinates of a homology class in `parityFoldHomologyBasis` are the coordinates of its
components, through `ChainComplex.parityFoldHomologyEquiv`, in the bases of the homologies of
`C`. -/
@[simp]
theorem parityFoldHomologyBasis_repr (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2)
    (x : (C.parityFold S).homology r) (t : Fin (μ r)) :
    (parityFoldHomologyBasis h f hS r).repr x t =
      (h _).repr (parityFoldHomologyEquiv hS r x ((f r).symm t).fst) ((f r).symm t).snd := by
  rw [parityFoldHomologyBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Basis.repr_reindex_apply, Pi.basis_repr]

/-- The chosen cycles of `C` representing the homology bases `h j`, each concentrated in its
degree, as cycles of the parity fold. -/
private def foldCycle (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2) (t : Fin (μ r)) :
    (C.parityFold S).cycles r :=
  (parityFoldCyclesEquiv hS r).symm
    (Pi.single ((f r).symm t).fst (chosenCycle C h _ ((f r).symm t).snd))

/-- The cycles `foldCycle` represent the basis `parityFoldHomologyBasis` of the homology of the
parity fold. -/
private theorem foldCycle_spec (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2) (t : Fin (μ r)) :
    (C.parityFold S).homologyπ r (foldCycle h f hS r t) = parityFoldHomologyBasis h f hS r t := by
  rw [foldCycle, ← parityFoldHomologyEquiv_symm_apply, parityFoldHomologyBasis_apply]
  congr 1
  funext j
  by_cases hj : j = ((f r).symm t).fst
  · subst hj
    simp [chosenCycle_spec]
  · simp [Pi.single_eq_of_ne hj]

/-- The cycle `foldCycle` is the chosen representative of a homology basis vector of `C`,
concentrated in its degree. -/
private theorem iCycles_foldCycle (hS : ∀ j ∉ S, IsZero (C.X j)) (r : ZMod 2) (t : Fin (μ r)) :
    (C.parityFold S).iCycles r (foldCycle h f hS r t) =
      Pi.single ((f r).symm t).fst (C.iCycles _ (chosenCycle C h _ ((f r).symm t).snd)) := by
  funext j
  rw [foldCycle, iCycles_parityFoldCyclesEquiv_symm_apply]
  by_cases hj : j = ((f r).symm t).fst
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- The bracket of `C` in degree `j`, for the chosen bases of the boundaries, the chosen
representatives of the homology basis `h j` and the chosen lifts. -/
private def chosenBracket (j : ℤ) : F :=
  torsionBracketWithHomology c (ChainComplex.prev ℤ j) (ChainComplex.next ℤ j)
    (chosenBoundaryBasis C c (j + 1) j) (h j) (chosenCycle C h j) (chosenCycle_spec C h j)
    (chosenBoundaryBasis C c j (j - 1)) (chosenBoundaryLift C c j (j - 1))
    (chosenBoundaryLift_spec C c j (j - 1))

/-- The family of vectors of `C.X j` whose determinant is the bracket `chosenBracket`: the chosen
basis of the boundaries, followed by the chosen representatives of the homology basis and by the
chosen lifts. -/
private def chosenBracketFamily (j : ℤ) : Fin (n j) → C.X j :=
  Fin.append (Fin.append (fun l ↦ (chosenBoundaryBasis C c (j + 1) j l : C.X j))
      fun l ↦ C.iCycles j (chosenCycle C h j l)) (chosenBoundaryLift C c j (j - 1)) ∘
    Fin.cast (HomologicalComplex.eq_add_add_of_homology c (ChainComplex.prev ℤ j)
      (ChainComplex.next ℤ j) (chosenBoundaryBasis C c (j + 1) j) (h j) (chosenCycle C h j)
      (chosenCycle_spec C h j) (chosenBoundaryBasis C c j (j - 1))
      (chosenBoundaryLift C c j (j - 1)) (chosenBoundaryLift_spec C c j (j - 1)))

private theorem chosenBracket_eq_det (j : ℤ) :
    chosenBracket c h j = (c j).det (chosenBracketFamily c h j) :=
  HomologicalComplex.torsionBracketWithHomology_eq_det_append c _ _ _ _ _ _ _ _ _ _

private theorem linearIndependent_chosenBracketFamily (j : ℤ) :
    LinearIndependent F (chosenBracketFamily c h j) :=
  ((c j).is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (by
    rw [← chosenBracket_eq_det]
    exact HomologicalComplex.torsionBracketWithHomology_ne_zero c _ _ _ _ _ _ _ _ _))).1

/-- The vectors of the brackets of `C` in the degrees of parity `r`, each concentrated in its
degree, are distinct. -/
private theorem injective_single_chosenBracketFamily (r : ZMod 2) :
    Function.Injective fun x : Σ j : parityFoldDegrees S r, Fin (n j) ↦
      (Pi.single x.fst (chosenBracketFamily c h x.fst x.snd) :
        ∀ j : parityFoldDegrees S r, C.X j) := by
  rintro ⟨j, a⟩ ⟨j', a'⟩ hjj
  by_cases hj : j = j'
  · subst hj
    exact congrArg (Sigma.mk j)
      ((linearIndependent_chosenBracketFamily c h j).injective (Pi.single_injective j hjj))
  · have := congrFun hjj j
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj] at this
    exact ((linearIndependent_chosenBracketFamily c h j).ne_zero a this).elim

/-- In `ZMod 2`, the parity following the parity `s` following `r` is `r` again. -/
private theorem add_one_eq_of_add_one_eq {r s : ZMod 2} (h : r + 1 = s) : s + 1 = r := by
  rw [← h, CharTwo.add_cancel_right]

/-- Every vector of a bracket of `C` in a degree `j` of parity `r`, concentrated in degree `j`, is a
vector of the family of the bracket of the parity fold in parity `r`: a basis vector of the
boundaries of `C.X j` is the image of a chosen lift out of degree `j + 1`, a representative of the
homology basis is a cycle `foldCycle`, and a lift out of degree `j` is a chosen lift. -/
private theorem exists_foldBracket_eq (hS : ∀ j ∉ S, IsZero (C.X j)) {r s : ZMod 2}
    (hrs : r + 1 = s) (j : parityFoldDegrees S r) (a : Fin (n j)) :
    ∃ u, Fin.append (Fin.append (fun l ↦
        (foldBoundaryBasis c hS (add_one_eq_of_add_one_eq hrs) l : (C.parityFold S).X r))
        fun l ↦ (C.parityFold S).iCycles r (foldCycle h f hS r l))
        (foldLift S c r ∘ (Fintype.equivFin _).symm) u =
      Pi.single j (chosenBracketFamily c h j a) := by
  have hnj := HomologicalComplex.eq_add_add_of_homology c (ChainComplex.prev ℤ j)
    (ChainComplex.next ℤ j) (chosenBoundaryBasis C c (j + 1) j) (h j) (chosenCycle C h j)
    (chosenCycle_spec C h j) (chosenBoundaryBasis C c j (j - 1))
    (chosenBoundaryLift C c j (j - 1)) (chosenBoundaryLift_spec C c j (j - 1))
  obtain ⟨a', rfl⟩ : ∃ a', a = Fin.cast hnj.symm a' := ⟨Fin.cast hnj a, by simp⟩
  simp only [chosenBracketFamily, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  induction a' using Fin.addCases with
  | left a' =>
    induction a' using Fin.addCases with
    | left l =>
      by_cases hj1 : (j : ℤ) + 1 ∈ S
      swap
      · have h₀ := finrank_range_d_eq_zero_of_notMem_left hS (k := j) hj1
        exact (Nat.not_lt_zero _ (lt_of_lt_of_eq l.isLt h₀)).elim
      let i : parityFoldDegrees S s :=
        ⟨j + 1, by rw [← hrs]; exact mem_parityFoldDegrees_add_one j.property hj1⟩
      have key : ∀ a : ℤ, a = j →
          ∃ l' : Fin (finrank F (LinearMap.range (C.d (j + 1) a).hom)),
            (C.d (j + 1) j).hom (chosenBoundaryLift C c (j + 1) a l') =
              chosenBoundaryBasis C c (j + 1) j l := by
        rintro a rfl
        exact ⟨l, chosenBoundaryLift_spec C c _ _ l⟩
      obtain ⟨l', hl'⟩ := key ((j : ℤ) + 1 - 1) (add_sub_cancel_right _ _)
      refine ⟨Fin.castAdd _ (Fin.castAdd _ (Fintype.equivFin _ ⟨i, l'⟩)), ?_⟩
      rw [Fin.append_left, Fin.append_left, coe_foldBoundaryBasis, Equiv.symm_apply_apply,
        foldBoundary_eq c i j rfl, Fin.append_left, Fin.append_left]
      exact congrArg _ hl'
    | right l =>
      refine ⟨Fin.castAdd _ (Fin.natAdd _ (f r ⟨j, l⟩)), ?_⟩
      rw [Fin.append_left, Fin.append_right, iCycles_foldCycle, Equiv.symm_apply_apply,
        Fin.append_left, Fin.append_right]
  | right l =>
    refine ⟨Fin.natAdd _ (Fintype.equivFin _ ⟨j, l⟩), ?_⟩
    rw [Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right,
      foldLift]

/-- **The brackets of the parity fold.** In parity `r`, with the boundary bases `foldBoundaryBasis`,
the representatives `foldCycle` of the homology basis `parityFoldHomologyBasis` and the lifts
`foldLift`, the bracket of the parity fold is, up to sign, the product of the brackets of `C` in
the degrees of `S` of parity `r`: the vectors whose determinant it is are those of the brackets of
`C`, each concentrated in its degree, in another order. -/
private theorem torsionBracketWithHomology_parityFoldBasis (hS : ∀ j ∉ S, IsZero (C.X j))
    {r s : ZMod 2} (hrs : r + 1 = s) :
    ∃ ε : ℤˣ, torsionBracketWithHomology (parityFoldBasis S c e)
      ((ComplexShape.up _).prev_eq' (add_one_eq_of_add_one_eq hrs))
      ((ComplexShape.up _).next_eq' hrs) (foldBoundaryBasis c hS (add_one_eq_of_add_one_eq hrs))
      (parityFoldHomologyBasis h f hS r) (foldCycle h f hS r) (foldCycle_spec h f hS r)
      (foldBoundaryBasis c hS hrs) (foldLift S c r ∘ (Fintype.equivFin _).symm)
      (foldLift_spec c hS hrs) = ε • ∏ j : parityFoldDegrees S r, chosenBracket c h j := by
  classical
  have hsr := add_one_eq_of_add_one_eq hrs
  have hi : (ComplexShape.up (ZMod 2)).prev r = s := (ComplexShape.up _).prev_eq' hsr
  have hk : (ComplexShape.up (ZMod 2)).next r = s := (ComplexShape.up _).next_eq' hrs
  have hn := HomologicalComplex.eq_add_add_of_homology (parityFoldBasis S c e) hi hk
    (foldBoundaryBasis c hS hsr) (parityFoldHomologyBasis h f hS r) (foldCycle h f hS r)
    (foldCycle_spec h f hS r) (foldBoundaryBasis c hS hrs)
    (foldLift S c r ∘ (Fintype.equivFin _).symm) (foldLift_spec c hS hrs)
  rw [HomologicalComplex.torsionBracketWithHomology_eq_det_append _ hi hk _ _ _ _ _ _ _ hn,
    parityFoldBasis, Basis.det_reindex]
  have hdet : (Pi.basis fun j : parityFoldDegrees S r ↦ c j).det
      (fun x : Σ j : parityFoldDegrees S r, Fin (n j) ↦
        Pi.single x.fst (chosenBracketFamily c h x.fst x.snd)) =
      ∏ j : parityFoldDegrees S r, chosenBracket c h j :=
    (Module.Basis.det_pi_single _ fun j : parityFoldDegrees S r ↦
      chosenBracketFamily c h j).trans
        (Finset.prod_congr rfl fun j _ ↦ (chosenBracket_eq_det c h j).symm)
  rw [← hdet]
  refine (Pi.basis fun j : parityFoldDegrees S r ↦ c j).det.exists_map_eq_units_smul
    (injective_single_chosenBracketFamily c h r) fun x ↦ ?_
  obtain ⟨u, hu⟩ := exists_foldBracket_eq c h f hS hrs x.fst x.snd
  exact ⟨(e r).symm (Fin.cast hn.symm u), by simp [hu]⟩

/-- The bracket of `C` in degree `j` does not depend on how the degree `j - 1` is written. -/
private theorem torsionBracketWithHomology_chosen_congr {j k k' : ℤ}
    (hk : (ComplexShape.down ℤ).next j = k) (hk' : (ComplexShape.down ℤ).next j = k') :
    torsionBracketWithHomology c (ChainComplex.prev ℤ j) hk (chosenBoundaryBasis C c (j + 1) j)
        (h j) (chosenCycle C h j) (chosenCycle_spec C h j) (chosenBoundaryBasis C c j k)
        (chosenBoundaryLift C c j k) (chosenBoundaryLift_spec C c j k) =
      torsionBracketWithHomology c (ChainComplex.prev ℤ j) hk' (chosenBoundaryBasis C c (j + 1) j)
        (h j) (chosenCycle C h j) (chosenCycle_spec C h j) (chosenBoundaryBasis C c j k')
        (chosenBoundaryLift C c j k') (chosenBoundaryLift_spec C c j k') := by
  obtain rfl : k = k' := hk.symm.trans hk'
  rfl

/-- The torsion with based homology of a complex vanishing outside `S` is the product of its
brackets in the odd degrees of `S` over the product of its brackets in the even degrees. -/
private theorem reidemeisterTorsionWithHomology_eq_prod_mul_inv_prod (hS : ∀ j ∉ S, n j = 0) :
    C.reidemeisterTorsionWithHomology c h = (∏ j : parityFoldDegrees S 1, chosenBracket c h j) *
      (∏ j : parityFoldDegrees S 0, chosenBracket c h j)⁻¹ := by
  classical
  have hfin : {i | n i ≠ 0}.Finite :=
    S.finite_toSet.subset fun i hi ↦ by_contra fun h ↦ hi (hS i h)
  rw [HomologicalComplex.reidemeisterTorsionWithHomology_eq_finprod hfin
    (fun j ↦ chosenBoundaryBasis C c (j + 1) j) (chosenCycle C h) (chosenCycle_spec C h)
    (fun j ↦ chosenBoundaryLift C c (j + 1) j) (fun j ↦ chosenBoundaryLift_spec C c (j + 1) j)]
  -- Reindex by the degree `i = j + 1` of the bracket, and restrict to `S`.
  let g (i : ℤ) : F := chosenBracket c h i ^ ((i - 1).negOnePow : ℤ)
  have hshift : ∏ᶠ j : ℤ, torsionBracketWithHomology c (by simp) (by simp)
      (chosenBoundaryBasis C c (j + 1 + 1) (j + 1)) (h (j + 1)) (chosenCycle C h (j + 1))
      (chosenCycle_spec C h (j + 1)) (chosenBoundaryBasis C c (j + 1) j)
      (chosenBoundaryLift C c (j + 1) j) (chosenBoundaryLift_spec C c (j + 1) j) ^
        (j.negOnePow : ℤ) = ∏ᶠ j : ℤ, g (Equiv.addRight 1 j) :=
    finprod_congr fun j ↦ by
      simp only [g, Equiv.coe_addRight, add_sub_cancel_right, chosenBracket]
      rw [torsionBracketWithHomology_chosen_congr c h]
  rw [hshift, finprod_comp_equiv (Equiv.addRight 1) (f := g),
    finprod_eq_prod_of_mulSupport_subset g (s := S) fun i hi ↦ by_contra fun hiS ↦ hi (by
      simp only [g, chosenBracket]
      rw [HomologicalComplex.torsionBracketWithHomology_eq_one c _ _ _ _ _ _ _ _ _ (hS i hiS),
        one_zpow]),
    ← Finset.prod_filter_mul_prod_filter_not S fun i : ℤ ↦ (i : ZMod 2) = 1]
  -- The brackets of odd degree enter with exponent `1`, those of even degree with exponent `-1`.
  have hodd : ∀ i ∈ parityFoldDegrees S 1, g i = chosenBracket c h i := fun i hi ↦ by
    have : Even (i - 1) :=
      (ZMod.intCast_eq_one_iff_odd.1 (Finset.mem_filter.1 hi).2).sub_odd odd_one
    simp [g, Int.negOnePow_even _ this]
  have h0 : S.filter (fun i : ℤ ↦ ¬(i : ZMod 2) = 1) = parityFoldDegrees S 0 :=
    Finset.filter_congr fun i _ ↦ by
      generalize (i : ZMod 2) = t
      revert t
      decide
  have heven : ∀ i ∈ parityFoldDegrees S 0, g i = (chosenBracket c h i)⁻¹ := fun i hi ↦ by
    have : Odd (i - 1) :=
      (ZMod.intCast_eq_zero_iff_even.1 (Finset.mem_filter.1 hi).2).sub_odd odd_one
    simp [g, Int.negOnePow_odd _ this]
  rw [h0, Finset.prod_congr rfl hodd, Finset.prod_congr rfl heven, Finset.prod_inv_distrib,
    ← Finset.prod_coe_sort (parityFoldDegrees S 1),
    ← Finset.prod_coe_sort (parityFoldDegrees S 0)]

/-- **The torsion with based homology of the parity fold.** Let `C` be a chain complex of vector
spaces over a field, vanishing outside the finite set of degrees `S`, based by `c` and with
homology based by `h`. Give each term of its parity fold the basis made of the bases of the terms
of `C` of that parity, in any order `e`, and each homology group of the fold the basis made of the
bases of the homologies of `C` of that parity, in any order `f`. Then the torsion with based
homology of the parity fold is, up to sign, that of `C`. -/
theorem parityTorsionWithHomology_parityFold_eq_reidemeisterTorsionWithHomology_or_eq_neg
    (hS : ∀ j ∉ S, IsZero (C.X j)) :
    (C.parityFold S).parityTorsionWithHomology (parityFoldBasis S c e)
        (parityFoldHomologyBasis h f hS) = C.reidemeisterTorsionWithHomology c h ∨
      (C.parityFold S).parityTorsionWithHomology (parityFoldBasis S c e)
        (parityFoldHomologyBasis h f hS) = -C.reidemeisterTorsionWithHomology c h := by
  -- Outside `S` the terms vanish, so their bases are empty.
  have hn (j : ℤ) (hj : j ∉ S) : n j = 0 := by
    have := ModuleCat.subsingleton_of_isZero (hS j hj)
    simpa using (Module.finrank_eq_card_basis (c j)).symm.trans Module.finrank_zero_of_subsingleton
  have h10 : (1 : ZMod 2) + 1 = 0 := by decide
  obtain ⟨ε₁, h₁⟩ := torsionBracketWithHomology_parityFoldBasis c e h f hS h10
  obtain ⟨ε₀, h₀⟩ := torsionBracketWithHomology_parityFoldBasis c e h f hS (zero_add 1)
  rw [HomologicalComplex.parityTorsionWithHomology_eq _ _ (foldBoundaryBasis c hS h10)
    (foldBoundaryBasis c hS (zero_add 1)) _ (foldCycle_spec h f hS 0) _ (foldCycle_spec h f hS 1)
    _ (foldLift_spec c hS (zero_add 1)) _ (foldLift_spec c hS h10), h₁, h₀,
    reidemeisterTorsionWithHomology_eq_prod_mul_inv_prod c h hn]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> simp [neg_mul, mul_neg, inv_neg]

/-- **The torsion of the parity fold.** Let `C` be a chain complex of vector spaces over a field,
based by `c` and vanishing outside the finite set of degrees `S`, and give each term of its parity
fold the basis made of the bases of the terms of `C` of that parity, in any order `e`. Then the
torsion of the parity fold is, up to sign, the Reidemeister torsion of `C`. Both vanish when `C` is
not acyclic. -/
theorem homologicalComplex_parityTorsion_parityFold_eq_reidemeisterTorsion_or_eq_neg
    (hS : ∀ j ∉ S, n j = 0) :
    (C.parityFold S).parityTorsion (parityFoldBasis S c e) = C.reidemeisterTorsion c ∨
      (C.parityFold S).parityTorsion (parityFoldBasis S c e) = -C.reidemeisterTorsion c := by
  have hS' : ∀ j ∉ S, IsZero (C.X j) := fun j hj ↦ by
    have : IsEmpty (Fin (n j)) := by rw [hS j hj]; infer_instance
    have := (c j).repr.toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  by_cases hC : C.Acyclic
  swap
  · left
    rw [HomologicalComplex.parityTorsion_of_not_acyclic _ _
      (mt (parityFold_acyclic_iff hS').1 hC),
      HomologicalComplex.reidemeisterTorsion_of_not_acyclic _ _ hC]
  -- The homology vanishes, so its bases are empty, and the torsions are those with homology.
  have (j : ℤ) : Subsingleton (C.homology j) :=
    ModuleCat.subsingleton_of_isZero (hC j).isZero_homology
  let h₀ : ∀ j, Basis (Fin 0) F (C.homology j) := fun _ ↦ Basis.empty _
  let f₀ : ∀ r, (Σ _ : parityFoldDegrees S r, Fin 0) ≃ Fin 0 := fun _ ↦ Equiv.equivOfIsEmpty _ _
  rw [← HomologicalComplex.parityTorsionWithHomology_eq_parityTorsion _
      (parityFoldHomologyBasis h₀ f₀ hS') ((parityFold_acyclic_iff hS').2 hC),
    ← HomologicalComplex.reidemeisterTorsionWithHomology_eq_reidemeisterTorsion (h := h₀) hC]
  exact parityTorsionWithHomology_parityFold_eq_reidemeisterTorsionWithHomology_or_eq_neg c e h₀ f₀
    hS'

end Torsion

end ChainComplex
