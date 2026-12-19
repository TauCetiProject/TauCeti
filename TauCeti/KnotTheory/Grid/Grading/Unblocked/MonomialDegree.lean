/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.KnotTheory.Grid.Unblocked
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Gradings of `GC⁻` by the degrees of its monomials

The unblocked grid chain module `GC⁻` is free over the coefficient ring `R` on the monomial
generators `V^e · x` (`GridChainMinus.monomialChainBasis` in `Unblocked.lean`), one for each grid
state `x` and exponent vector `e`. So any function `deg : GridState n → (Fin n →₀ ℕ) → ι`
assigning a degree to each monomial generator grades `GC⁻` over `R`: the piece of degree `a`
consists of the chains all of whose monomials have degree `a`. The bigrading
`OddComponentGridDiagram.bigradedChainMinusGrading`, the Alexander grading
`OddComponentGridDiagram.alexanderChainMinusGrading` and the Alexander multigrading
`GridDiagram.componentAlexanderChainMinusGrading` are all of this form.

This file proves once, for an arbitrary degree function, that these pieces make `GC⁻` an internal
direct sum, and gives the two closure criteria every such grading uses: maps given by a matrix of
polynomial coefficients, such as the unblocked differential, and multiplication by a monomial send
homogeneous chains to homogeneous chains as soon as they move the degree of every monomial
generator by the same map of degrees. It also records finite
generation and bases of pieces supported on prescribed degree sets.

## Main definitions

* `TauCeti.GridChainMinus.monomialDegreeSupported`: the chains of `GC⁻` all of whose monomials
  have degree in a prescribed set.
* `TauCeti.GridChainMinus.monomialDegreeSupportedBasis`: the ground-semiring basis of
  `monomialDegreeSupported`.
* `TauCeti.GridChainMinus.monomialDegreePiece`: the chains of `GC⁻` all of whose monomials have a
  prescribed degree.
* `TauCeti.GridChainMinus.monomialDegreeGrading`: the internal grading of `GC⁻` formed by these
  pieces.

## Main results

* `TauCeti.GridChainMinus.iSup_monomialDegreePiece_eq_top`,
  `TauCeti.GridChainMinus.iSupIndep_monomialDegreePiece`: the pieces span `GC⁻` and are
  independent.
* `TauCeti.GridChainMinus.finite_monomialDegreeSupported` and
  `TauCeti.GridChainMinus.finite_monomialDegreePiece`: finite generation when only finitely many
  monomial generators have degree in the given set or degree.
* `TauCeti.GridChainMinus.monomial_smul_mem_monomialDegreePiece`: multiplication by a monomial
  moves the degree of homogeneous chains as it moves the degree of each monomial generator.
  Multiplication by a variable also reflects homogeneity when it moves degrees injectively
  (`TauCeti.GridChainMinus.X_smul_mem_monomialDegreePiece_iff`).
* `TauCeti.GridChainMinus.matrixMap_mem_monomialDegreePiece`: a map given by a matrix of
  polynomial coefficients moves the degree of homogeneous chains as multiplication by the monomials
  of its coefficients moves the degree of each monomial generator.
* `TauCeti.GridChainMinus.support_decompose_monomialDegreeGrading_subset`: every monomial of a
  homogeneous component of a chain is a monomial of the chain.
* `TauCeti.GridChainMinus.finite_state_exponent_of_sub_degree_eq`,
  `TauCeti.GridChainMinus.sub_two_mul_degree_add_left` and
  `TauCeti.GridChainMinus.sub_two_mul_degree_add_sum_single`: the finiteness and the degree changes
  shared by every bidegree `b x - |e| • (2, 1)` in which each variable has bidegree `(-2, -1)`.
* `TauCeti.GridDiagram.unblockedDifferential_mem_monomialDegreePiece`: the unblocked differential
  moves the degree of homogeneous chains as the rectangles it counts move the degree of each
  monomial generator.
-/

public section

namespace TauCeti

open MvPolynomial

namespace GridChainMinus

section Semiring

variable {n : ℕ} (R : Type*) [CommSemiring R] {ι : Type*}

/-- The chains of `GC⁻` all of whose monomials `V^e · x` have degree `deg x e` in an arbitrary set
`S`. For example, taking `S` to be a singleton gives the homogeneous piece `monomialDegreePiece`,
taking its complement is used to prove independence of the pieces, and taking degree sets with
finitely many basis monomials gives finitely generated submodules. -/
noncomputable def monomialDegreeSupported (deg : GridState n → (Fin n →₀ ℕ) → ι)
    (S : Set ι) : Submodule R (GridChainMinus R n) :=
  ⨅ x, (restrictSupport R {e | deg x e ∈ S}).comap (FunLike.evalLinearMap _ _ x)

variable {R} {deg : GridState n → (Fin n →₀ ℕ) → ι}

/-- A chain is supported in a set of degrees exactly when every monomial occurring in it has
degree in that set. -/
@[simp]
theorem mem_monomialDegreeSupported {S : Set ι} {c : GridChainMinus R n} :
    c ∈ monomialDegreeSupported R deg S ↔ ∀ x : GridState n, ∀ e ∈ (c x).support, deg x e ∈ S := by
  simp only [monomialDegreeSupported, Submodule.mem_iInf, Submodule.mem_comap,
    FunLike.evalLinearMap_apply, mem_restrictSupport_iff, Set.subset_def, Finset.mem_coe,
    Set.mem_ofPred_eq]

/-- Enlarging the set of degrees enlarges the supported submodule. -/
theorem monomialDegreeSupported_mono {S T : Set ι} (h : S ⊆ T) :
    monomialDegreeSupported R deg S ≤ monomialDegreeSupported R deg T :=
  iInf_mono fun _ => Submodule.comap_mono (restrictSupport_mono R fun _ he => h he)

/-- The chains supported in a set `S` of degrees form the `R`-span of the monomial basis elements
whose degrees lie in `S`. -/
theorem monomialDegreeSupported_eq_span (R : Type*) [CommSemiring R]
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι) :
    monomialDegreeSupported R deg S =
      Submodule.span R
        (monomialChainBasis (n := n) R ''
          {ix : Σ _ : GridState n, Fin n →₀ ℕ | deg ix.fst ix.snd ∈ S}) := by
  let b := monomialChainBasis (n := n) R
  ext c
  rw [b.mem_span_image]
  constructor
  · intro hc ix hix
    rw [Finset.mem_coe, Finsupp.mem_support_iff, monomialChainBasis_repr] at hix
    exact mem_monomialDegreeSupported.mp hc ix.fst ix.snd (MvPolynomial.mem_support_iff.mpr hix)
  · intro hc
    rw [mem_monomialDegreeSupported]
    intro x e he
    have hmem : (⟨x, e⟩ : Σ _ : GridState n, Fin n →₀ ℕ) ∈ (b.repr c).support := by
      rw [Finsupp.mem_support_iff, monomialChainBasis_repr]
      exact MvPolynomial.mem_support_iff.mp he
    exact hc hmem

/-- The `R`-basis of `monomialDegreeSupported R deg S` given by the monomial generators whose
degrees lie in `S`. -/
noncomputable def monomialDegreeSupportedBasis (R : Type*) [CommSemiring R]
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι) :
    Module.Basis
      {ix : Σ _ : GridState n, Fin n →₀ ℕ // deg ix.fst ix.snd ∈ S}
      R (monomialDegreeSupported R deg S) :=
  Module.Basis.ofSpanEq
    ((monomialChainBasis (n := n) R).linearIndependent.comp Subtype.val Subtype.val_injective)
    (by
      rw [monomialDegreeSupported_eq_span R deg S, Set.image_eq_range]
      rfl)

/-- Coercing a basis element of `monomialDegreeSupported` into `GC⁻` gives the corresponding
monomial basis element of `GC⁻`. -/
@[simp]
theorem coe_monomialDegreeSupportedBasis_apply (R : Type*) [CommSemiring R]
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι)
    (i : {ix : Σ _ : GridState n, Fin n →₀ ℕ // deg ix.fst ix.snd ∈ S}) :
    ((monomialDegreeSupportedBasis R deg S i :
        monomialDegreeSupported R deg S) : GridChainMinus R n) =
      monomialChainBasis (n := n) R i.val :=
  Module.Basis.coe_ofSpanEq _ _ i

/-- The coordinate of a supported chain `c` in `monomialDegreeSupportedBasis` at `i = (x, e)` is
the polynomial coefficient `((c : GridChainMinus R n) x).coeff e`. -/
@[simp]
theorem monomialDegreeSupportedBasis_repr {R : Type*} [CommSemiring R]
    {deg : GridState n → (Fin n →₀ ℕ) → ι} {S : Set ι}
    (c : monomialDegreeSupported R deg S)
    (i : {ix : Σ _ : GridState n, Fin n →₀ ℕ // deg ix.fst ix.snd ∈ S}) :
    (monomialDegreeSupportedBasis R deg S).repr c i =
      ((c : GridChainMinus R n) i.val.fst).coeff i.val.snd := by
  classical
  have hfun :
      (FunLike.evalLinearMap _ _ i).comp (monomialDegreeSupportedBasis R deg S).repr.toLinearMap =
        (FunLike.evalLinearMap _ _ i.val).comp
          ((monomialChainBasis (n := n) R).repr.toLinearMap.comp
            (monomialDegreeSupported R deg S).subtype) := by
    refine (monomialDegreeSupportedBasis R deg S).ext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
      Submodule.coe_subtype, coe_monomialDegreeSupportedBasis_apply,
      Module.Basis.repr_self_apply, Subtype.val_injective.eq_iff]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    Submodule.coe_subtype, monomialChainBasis_repr] using LinearMap.congr_fun hfun c

/-- When only finitely many monomial generators have degree in `S`, the supported submodule is
finitely generated over `R`. -/
theorem finite_monomialDegreeSupported (R : Type*) [CommSemiring R]
    {deg : GridState n → (Fin n →₀ ℕ) → ι} {S : Set ι}
    (hfin : {ix : Σ _ : GridState n, Fin n →₀ ℕ | deg ix.fst ix.snd ∈ S}.Finite) :
    Module.Finite R (monomialDegreeSupported R deg S) := by
  rw [monomialDegreeSupported_eq_span]
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span (hfin.image _))

variable (R deg) in
/-- The chains of `GC⁻` homogeneous of degree `a`: those all of whose monomials `V^e · x` have
degree `deg x e = a`.

The variables move the degree, so this is a submodule over the coefficient ring `R` only, not over
`R[V₀, …, V_{n-1}]`. -/
noncomputable def monomialDegreePiece (a : ι) : Submodule R (GridChainMinus R n) :=
  monomialDegreeSupported R deg {a}

variable (R deg) in
/-- Supporting on a singleton degree set `{a}` gives the homogeneous piece. -/
@[simp]
theorem monomialDegreeSupported_singleton (a : ι) :
    monomialDegreeSupported R deg {a} = monomialDegreePiece R deg a := by
  rw [monomialDegreePiece]

/-- The degree-`a` piece is the `R`-span of the monomial basis elements of degree `a`. -/
theorem monomialDegreePiece_eq_span (R : Type*) [CommSemiring R]
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (a : ι) :
    monomialDegreePiece R deg a =
      Submodule.span R
        (monomialChainBasis (n := n) R ''
          {ix : Σ _ : GridState n, Fin n →₀ ℕ | deg ix.fst ix.snd = a}) := by
  rw [monomialDegreePiece]
  simpa only [Set.mem_singleton_iff] using monomialDegreeSupported_eq_span R deg {a}

/-- When only finitely many monomial generators have degree `a`, the degree-`a` piece is finitely
generated over `R`. -/
theorem finite_monomialDegreePiece (R : Type*) [CommSemiring R]
    {deg : GridState n → (Fin n →₀ ℕ) → ι} {a : ι}
    (hfin : {ix : Σ _ : GridState n, Fin n →₀ ℕ | deg ix.fst ix.snd = a}.Finite) :
    Module.Finite R (monomialDegreePiece R deg a) := by
  rw [← monomialDegreeSupported_singleton]
  exact finite_monomialDegreeSupported R (by simpa only [Set.mem_singleton_iff] using hfin)

/-- A chain is homogeneous of degree `a` exactly when every monomial occurring in it has degree
`a`. -/
@[simp]
theorem mem_monomialDegreePiece {a : ι} {c : GridChainMinus R n} :
    c ∈ monomialDegreePiece R deg a ↔ ∀ x : GridState n, ∀ e ∈ (c x).support, deg x e = a := by
  simp only [monomialDegreePiece, mem_monomialDegreeSupported, Set.mem_singleton_iff]

variable (R deg) in
/-- A single monomial generator `V^e · x`, with any coefficient, is homogeneous of its own
degree. -/
theorem single_monomial_mem_monomialDegreePiece (x : GridState n) (e : Fin n →₀ ℕ) (b : R) :
    (Finsupp.single x (monomial e b) : GridChainMinus R n) ∈
      monomialDegreePiece R deg (deg x e) := by
  rw [mem_monomialDegreePiece]
  intro z f hf
  rcases eq_or_ne z x with rfl | hzx
  · rw [Finsupp.single_eq_same] at hf
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hf)]
  · rw [Finsupp.single_eq_of_ne hzx] at hf
    simp at hf

/-- Multiplying by the monomial `V^d` sends chains homogeneous of degree `a` to chains homogeneous
of degree `φ a` when it moves the degree of every monomial generator by `φ`. -/
theorem monomial_smul_mem_monomialDegreePiece (d : Fin n →₀ ℕ) (b : R) {φ : ι → ι}
    (hφ : ∀ x e, deg x (d + e) = φ (deg x e)) {a : ι} {c : GridChainMinus R n}
    (hc : c ∈ monomialDegreePiece R deg a) :
    (monomial d b : MvPolynomial (Fin n) R) • c ∈ monomialDegreePiece R deg (φ a) := by
  classical
  rw [mem_monomialDegreePiece] at hc ⊢
  intro z f hf
  rw [smul_apply, smul_eq_mul] at hf
  obtain ⟨b, hb, e, he, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hf)
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb), hφ, hc z e he]

/-- A map `f` of `GC⁻` with matrix coefficients `M`, so that `f c` has coefficient
`∑ₓ c x * M x y` at `y`, sends chains homogeneous of degree `a` to chains homogeneous of degree
`φ a` when multiplying each monomial generator `V^e · x` by a monomial of `M x y` and passing to `y`
moves its degree by `φ`. -/
theorem matrixMap_mem_monomialDegreePiece
    {M : GridState n → GridState n → MvPolynomial (Fin n) R}
    {f : GridChainMinus R n → GridChainMinus R n} (hf : ∀ c y, f c y = c.sum fun x p => p * M x y)
    {φ : ι → ι} (hφ : ∀ x y, ∀ w ∈ (M x y).support, ∀ e, deg y (e + w) = φ (deg x e)) {a : ι}
    {c : GridChainMinus R n} (hc : c ∈ monomialDegreePiece R deg a) :
    f c ∈ monomialDegreePiece R deg (φ a) := by
  classical
  rw [mem_monomialDegreePiece] at hc ⊢
  intro z g hg
  rw [hf, Finsupp.sum] at hg
  obtain ⟨w, -, hgw⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hg)
  obtain ⟨e, he, d, hd, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hgw)
  rw [hφ w z d hd e, hc w e he]

/-- Multiplying by the variable `V_i` reflects homogeneity as well as moving the degree, when it
moves the degree of every monomial generator by an injective map `φ`. -/
theorem X_smul_mem_monomialDegreePiece_iff (i : Fin n) {φ : ι → ι} (hφinj : Function.Injective φ)
    (hφ : ∀ x e, deg x (Finsupp.single i 1 + e) = φ (deg x e)) {a : ι}
    {c : GridChainMinus R n} :
    (X i : MvPolynomial (Fin n) R) • c ∈ monomialDegreePiece R deg (φ a) ↔
      c ∈ monomialDegreePiece R deg a := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [mem_monomialDegreePiece] at hc ⊢
    intro x e he
    have hmem : Finsupp.single i 1 + e ∈ (((X i : MvPolynomial (Fin n) R) • c) x).support := by
      simpa only [smul_apply, smul_eq_mul, MvPolynomial.mem_support_iff,
        coeff_X_mul] using MvPolynomial.mem_support_iff.mp he
    exact hφinj ((hφ x e).symm.trans (hc x _ hmem))
  · have h := monomial_smul_mem_monomialDegreePiece (Finsupp.single i 1) (1 : R) hφ hc
    rwa [← X] at h

/-! ### `GC⁻` is the direct sum of the pieces -/

variable (R deg)

/-- The pieces of `GC⁻` span it: every chain is a finite sum of monomial multiples of grid-state
generators. -/
theorem iSup_monomialDegreePiece_eq_top : ⨆ a, monomialDegreePiece R deg a = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro c -
  induction c using Finsupp.induction with
  | zero => exact Submodule.zero_mem _
  | single_add x p c _ _ ih =>
    refine Submodule.add_mem _ ?_ ih
    have hp : (Finsupp.single x p : GridChainMinus R n) =
        ∑ e ∈ p.support, Finsupp.single x (monomial e (p.coeff e)) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      exact map_sum (Finsupp.singleAddHom x) _ _
    rw [hp]
    exact Submodule.sum_mem _ fun e _ =>
      Submodule.mem_iSup_of_mem (deg x e) (single_monomial_mem_monomialDegreePiece R deg x e _)

/-- The pieces of `GC⁻` are independent: every monomial of a chain has exactly one degree. -/
theorem iSupIndep_monomialDegreePiece : iSupIndep (monomialDegreePiece R deg) := by
  intro a
  rw [Submodule.disjoint_def]
  intro c hc hc'
  rw [mem_monomialDegreePiece] at hc
  have hcompl : c ∈ monomialDegreeSupported R deg {a}ᶜ :=
    iSup₂_le (fun _ hb => monomialDegreeSupported_mono (Set.singleton_subset_iff.mpr hb)) hc'
  refine Finsupp.ext fun z => ?_
  rw [zero_apply, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun e he =>
    Set.mem_compl_singleton_iff.mp (mem_monomialDegreeSupported.mp hcompl z e he) (hc z e he)

end Semiring

section Ring

variable {n : ℕ} (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
  (deg : GridState n → (Fin n →₀ ℕ) → ι)

/-- `GC⁻` is the internal direct sum of its pieces of each degree.

The coefficient ring is a `CommRing` here because independence plus spanning gives an internal
direct sum only over a ring (`DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`). -/
theorem isInternal_monomialDegreePiece : DirectSum.IsInternal (monomialDegreePiece R deg) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_monomialDegreePiece R deg) (iSup_monomialDegreePiece_eq_top R deg)

/-- The internal grading of `GC⁻` over the coefficient ring `R` by the degrees `deg x e` of its
monomial generators `V^e · x`. -/
noncomputable def monomialDegreeGrading : InternalGrading R (GridChainMinus R n) ι :=
  ⟨monomialDegreePiece R deg, isInternal_monomialDegreePiece R deg⟩

/-- The pieces of the grading by monomial degrees are the homogeneous pieces. -/
@[simp]
theorem monomialDegreeGrading_piece (a : ι) :
    (monomialDegreeGrading R deg).piece a = monomialDegreePiece R deg a :=
  (rfl)

/-- Every monomial of a homogeneous component of a chain of `GC⁻` is a monomial of the chain. -/
theorem support_decompose_monomialDegreeGrading_subset (c : GridChainMinus R n) (a : ι)
    (x : GridState n) :
    ((DirectSum.decompose (monomialDegreeGrading R deg).piece c a : GridChainMinus R n)
      x).support ⊆ (c x).support := by
  classical
  intro e he
  have hmem (q : ι) {f : Fin n →₀ ℕ}
      (hf : f ∈ ((DirectSum.decompose (monomialDegreeGrading R deg).piece c q :
        GridChainMinus R n) x).support) : deg x f = q := by
    have hq : (DirectSum.decompose (monomialDegreeGrading R deg).piece c q :
        GridChainMinus R n) ∈ monomialDegreePiece R deg q := by
      rw [← monomialDegreeGrading_piece]
      exact (DirectSum.decompose (monomialDegreeGrading R deg).piece c q).property
    rw [mem_monomialDegreePiece] at hq
    exact hq x f hf
  rw [MvPolynomial.mem_support_iff] at he ⊢
  rw [← DirectSum.sum_support_decompose (monomialDegreeGrading R deg).piece c,
    sum_apply, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem a (DFinsupp.mem_support_iff.mpr fun h0 => he (by simp [h0]))]
  · exact he
  · intro q _ hqa
    by_contra hne
    exact hqa ((hmem q (MvPolynomial.mem_support_iff.mpr hne)).symm.trans
      (hmem a (MvPolynomial.mem_support_iff.mpr he)))

end Ring

/-! ### Bidegrees in which each variable has bidegree `(-2, -1)` -/

section Bidegree

variable {n : ℕ}

/-- Only finitely many monomial generators `V^e · x` have `a x - |e| = k`, for any integer grading
`a` of grid states: the state ranges over a finite set, and then `k` fixes the total degree of
`e`. -/
theorem finite_state_exponent_of_sub_degree_eq (a : GridState n → ℤ) (k : ℤ) :
    {ix : Σ _ : GridState n, Fin n →₀ ℕ | a ix.fst - (ix.snd.degree : ℤ) = k}.Finite := by
  refine (Set.finite_iUnion fun x : GridState n ↦
    (Finsupp.finite_of_degree_eq (a x - k).toNat).image (Sigma.mk x)).subset ?_
  rintro ⟨x, e⟩ (h : a x - (e.degree : ℤ) = k)
  exact Set.mem_iUnion.mpr ⟨x, e, by dsimp; omega, rfl⟩

/-- With each variable of bidegree `(-2, -1)`, multiplying `V^e` by `V^d` lowers the bidegree
`v - |e| • (2, 1)` by `|d|` times `(2, 1)`. -/
theorem sub_two_mul_degree_add_left (v : ℤ × ℤ) (d e : Fin n →₀ ℕ) :
    v - (2 * ((d + e).degree : ℤ), ((d + e).degree : ℤ)) =
      v - (2 * (e.degree : ℤ), (e.degree : ℤ)) - (2 * (d.degree : ℤ), (d.degree : ℤ)) := by
  have hdeg : ((d + e).degree : ℤ) = (d.degree : ℤ) + (e.degree : ℤ) := by
    rw [map_add]
    push_cast
    ring
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, hdeg]
    ring
  · simp only [Prod.snd_sub, hdeg]
    ring

/-- With each variable of bidegree `(-2, -1)`, multiplying `V^e` by the squarefree monomial
`∏_{c ∈ S} V_c` and passing from a state of bidegree `v` to one of bidegree `w` lowers the bidegree
by `δ` when `w` lies `(2 |S|, |S|) - δ` above `v`. This is the shape of a rectangle counted by the
unblocked differential (`δ = (1, 0)`) or by an `X`-marking homotopy (`δ = (1, 1)`). -/
theorem sub_two_mul_degree_add_sum_single {v w : ℤ × ℤ} (δ : ℤ × ℤ) {S : Finset (Fin n)}
    (hM : w.fst - 2 * (S.card : ℤ) = v.fst - δ.fst) (hA : w.snd - (S.card : ℤ) = v.snd - δ.snd)
    (e : Fin n →₀ ℕ) :
    w - (2 * ((e + ∑ c ∈ S, Finsupp.single c 1).degree : ℤ),
        ((e + ∑ c ∈ S, Finsupp.single c 1).degree : ℤ)) =
      v - (2 * (e.degree : ℤ), (e.degree : ℤ)) - δ := by
  have hsum : ((e + ∑ c ∈ S, Finsupp.single (M := ℕ) c 1).degree : ℤ) =
      (e.degree : ℤ) + (S.card : ℤ) := by
    rw [map_add, map_sum]
    simp
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, hsum]
    omega
  · simp only [Prod.snd_sub, hsum]
    omega

end Bidegree

end GridChainMinus

namespace GridDiagram

open GridChainMinus

variable {n : ℕ} (G : GridDiagram n) {R : Type*} [CommSemiring R] {ι : Type*}
  {deg : GridState n → (Fin n →₀ ℕ) → ι}

/-- The unblocked grid differential sends chains homogeneous of degree `a` to chains homogeneous of
degree `φ a` when every rectangle it counts, together with multiplication by its weight `V^{O(r)}`,
moves the degree of every monomial generator by `φ`. -/
theorem unblockedDifferential_mem_monomialDegreePiece {φ : ι → ι}
    (hφ : ∀ x y : GridState n, ∀ r ∈ G.unblockedRectangles x y, ∀ e,
      deg y (e + ∑ c ∈ G.OColumns r.toGridRectangle, Finsupp.single c 1) = φ (deg x e))
    {a : ι} {c : GridChainMinus R n} (hc : c ∈ monomialDegreePiece R deg a) :
    G.unblockedDifferential R c ∈ monomialDegreePiece R deg (φ a) :=
  matrixMap_mem_monomialDegreePiece (G.unblockedDifferential_apply_apply R)
    (fun x y _ hw e ↦ by
      obtain ⟨r, hr, rfl⟩ :=
        G.exists_mem_unblockedRectangles_of_mem_support_unblockedCoefficient R hw
      exact hφ x y r hr e) hc

end GridDiagram

end TauCeti
