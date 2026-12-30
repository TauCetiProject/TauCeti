/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential

import Mathlib.Algebra.Field.ZMod

/-!
# The mod-two Floer complex

Let `H` be a Hamiltonian on a symplectic vector space `(V, ω)`, let `J` be a family of almost
complex structures and let `K` be a set containing finitely many one-periodic orbits of `H`. When
the matrix `TauCeti.SymplecticForm.floerMatrix` of the mod-two counts of connecting trajectories in
`K` squares to zero, it is the differential of a cochain complex. This file constructs that complex,
in two forms.

* **The Floer complex** `TauCeti.SymplecticForm.floerComplex` over `ZMod 2`. Its term of degree `n`
  has the orbits in `K` of degree `n` as a basis (`TauCeti.SymplecticForm.floerComplexBasis`), and
  its differential is `∂x = ∑ y, floerMatrix x y • y`
  (`TauCeti.SymplecticForm.floerComplex_d_basis`). So the total dimension of its cohomology is at
  most the number of orbits (`TauCeti.SymplecticForm.sum_finrank_homology_floerComplex_le_card`).
* **The Floer twisting cocycle** `TauCeti.SymplecticForm.floerTwistingCocycle` over an arbitrary
  differential graded algebra `𝒜` over `ZMod 2`. Its entries are the same counts, as scalars of
  degree zero of `𝒜`, and the index of an orbit is minus its degree. Its twisted complex with
  coefficients in a differential graded right `𝒜`-module `M` is the Floer complex with coefficients
  in `M`: it is the tensor product of `M` with the Floer complex
  (`TauCeti.SymplecticForm.tensorFloerComplexIso`).

**The action filtration.** Floer trajectories raise the action
`TauCeti.SymplecticForm.hamiltonianAction`, so the differential lowers its negative
`-A_H(x) = -½ ∫ ω(x, x') dt - ∫ H(t, x(t)) dt`, the action in the convention of the reference by
Barraud, Damian, Humilière and Oancea. In the form
`TauCeti.SymplecticForm.floerTwistingCocycle_m_eq_zero_of_neg_hamiltonianAction_lt` this is the
hypothesis of the general results on action filtrations of twisted complexes: the orbits with
`-A_H < b` span a subcomplex, whose quotient is the complex of the orbits with `-A_H ≥ b`
(`TauCeti.TwistingCocycle.actionShortComplex_shortExact`), and the classes represented below the
level `b` are the image of the cohomology of the subcomplex
(`TauCeti.TwistingCocycle.actionHomologyFiltration_eq_range_homologyMap`).

That the matrix squares to zero is an assumption here. It is proved in
`TauCeti.Geometry.Symplectic.Floer.Gluing.Differential` for regular data with an a priori bound.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

noncomputable section

open CategoryTheory Function Matrix Module MonoidalCategory MulOpposite Set
open scoped TensorProduct

namespace TauCeti.SymplecticForm

universe uV uA

/-! ### The complex over the field with two elements -/

section Complex

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} (J : ℝ → V → AlmostComplexStructure V) (K : Set V)
  (hH : ContDiff ℝ 2 (uncurry H)) [Fintype (ω.periodicOrbitsIn H K)]
  (hsq : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)

/-- **The mod-two Floer complex** of the one-periodic orbits of `H` in `K`, for a Floer matrix which
squares to zero: the cochain complex over `ZMod 2` whose term of degree `n` is free on the orbits of
degree `n` (`TauCeti.SymplecticForm.floerComplexBasis`), with the differential
`∂x = ∑ y, floerMatrix x y • y` (`TauCeti.SymplecticForm.floerComplex_d_basis`). -/
def floerComplex : CochainComplex (ModuleCat.{uV} (ZMod 2)) ℤ :=
  gradedMatrixComplex (floerDegree hH) (ω.floerMatrix J K hH)
    (fun _ _ ↦ floerDegree_eq_add_one_of_floerMatrix_ne_zero) hsq

/-- The basis of the term of degree `n` of the Floer complex given by the orbits of degree `n`. -/
def floerComplexBasis (n : ℤ) :
    Module.Basis {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} (ZMod 2)
      ((ω.floerComplex J K hH hsq).X n) :=
  gradedMatrixComplexBasis (floerDegree hH) (ω.floerMatrix J K hH)
    (fun _ _ ↦ floerDegree_eq_add_one_of_floerMatrix_ne_zero) hsq n

/-- **The Floer differential** sends an orbit `x` to `∑ y, floerMatrix x y • y`. -/
@[simp]
theorem floerComplex_d_basis (m n : ℤ) (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = m}) :
    ((ω.floerComplex J K hH hsq).d m n).hom (ω.floerComplexBasis J K hH hsq m x) =
      ∑ y : {y : ω.periodicOrbitsIn H K // floerDegree hH y = n},
        ω.floerMatrix J K hH x y • ω.floerComplexBasis J K hH hsq n y :=
  gradedMatrixComplex_d_basis m n x

/-- The terms of the Floer complex are finite-dimensional. -/
instance (n : ℤ) : Module.Finite (ZMod 2) ((ω.floerComplex J K hH hsq).X n) :=
  .of_basis (ω.floerComplexBasis J K hH hsq n)

/-- The dimension of the Floer complex in degree `n` is the number of orbits of degree `n`. -/
theorem finrank_floerComplex_X (n : ℤ) :
    finrank (ZMod 2) ((ω.floerComplex J K hH hsq).X n) =
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  finrank_gradedMatrixComplex_X n

/-- **Floer cohomology bounds the number of orbits.** The dimensions of the cohomology of the Floer
complex, summed over any finite set of degrees, add up to at most the number of one-periodic orbits
in `K`. -/
theorem sum_finrank_homology_floerComplex_le_card (S : Finset ℤ) :
    ∑ n ∈ S, finrank (ZMod 2) ((ω.floerComplex J K hH hsq).homology n) ≤
      Fintype.card (ω.periodicOrbitsIn H K) :=
  sum_finrank_homology_le_card_of_homotopyEquiv
    (HomotopyEquiv.refl (gradedMatrixComplex (floerDegree hH) (ω.floerMatrix J K hH) _ hsq)) S

/-- If the Floer matrix vanishes, the dimension of the cohomology of the Floer complex in degree `n`
is the number of orbits of degree `n`. -/
theorem finrank_homology_floerComplex_of_floerMatrix_eq_zero (h0 : ω.floerMatrix J K hH = 0)
    (n : ℤ) : finrank (ZMod 2) ((ω.floerComplex J K hH hsq).homology n) =
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  finrank_homology_gradedMatrixComplex_of_eq_zero h0 n

variable {H' : ℝ → V → ℝ} {J' : ℝ → V → AlmostComplexStructure V} {K' : Set V}
  {hH' : ContDiff ℝ 2 (uncurry H')} [Fintype (ω.periodicOrbitsIn H' K')]
  {hsq' : ω.floerMatrix J' K' hH' * ω.floerMatrix J' K' hH' = 0}

/-- The bijection between the orbits of degree `n` given by a degree-preserving bijection of the
orbits. -/
private def degreeEquiv (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K')
    (hdeg : ∀ x, floerDegree hH' (e x) = floerDegree hH x) (n : ℤ) :
    {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} ≃
      {y : ω.periodicOrbitsIn H' K' // floerDegree hH' y = n} :=
  e.subtypeEquiv fun x ↦ by rw [hdeg]

/-- **Identifying Floer complexes.** Let `e` be a bijection from the one-periodic orbits of `H` in
`K` to those of `H'` in `K'` which preserves the degrees and the entries of the Floer matrices. Then
the Floer complexes are isomorphic, by the isomorphism sending each orbit `x` to `e x`
(`TauCeti.SymplecticForm.floerComplexIsoOfEquiv_hom_f_basis`). -/
def floerComplexIsoOfEquiv (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K')
    (hdeg : ∀ x, floerDegree hH' (e x) = floerDegree hH x)
    (hmat : (ω.floerMatrix J' K' hH').submatrix e e = ω.floerMatrix J K hH) :
    ω.floerComplex J K hH hsq ≅ ω.floerComplex J' K' hH' hsq' :=
  (isoGradedMatrixComplexOfBasis (floerDegree hH) (ω.floerMatrix J K hH)
    (fun _ _ ↦ floerDegree_eq_add_one_of_floerMatrix_ne_zero) hsq
    (fun n ↦ (ω.floerComplexBasis J' K' hH' hsq' n).reindex (degreeEquiv ω K hH e hdeg n).symm)
    fun m n x ↦ by
      simp only [Basis.reindex_apply, Equiv.symm_symm, floerComplex_d_basis]
      rw [← (degreeEquiv ω K hH e hdeg n).sum_comp]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [← hmat]; rfl).symm

/-- The isomorphism `TauCeti.SymplecticForm.floerComplexIsoOfEquiv` sends each orbit `x` to
`e x`. -/
@[simp]
theorem floerComplexIsoOfEquiv_hom_f_basis (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K')
    (hdeg : ∀ x, floerDegree hH' (e x) = floerDegree hH x)
    (hmat : (ω.floerMatrix J' K' hH').submatrix e e = ω.floerMatrix J K hH) (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((ω.floerComplexIsoOfEquiv J K hH hsq (hsq' := hsq') e hdeg hmat).hom.f n).hom
        (ω.floerComplexBasis J K hH hsq n x) =
      ω.floerComplexBasis J' K' hH' hsq' n ⟨e x, (hdeg x).trans x.property⟩ :=
  (isoGradedMatrixComplexOfBasis_inv_f_basis _ _ n x).trans (Basis.reindex_apply _ _ _)

end Complex

/-! ### The twisting cocycle over a differential graded algebra -/

section Cocycle

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} (J : ℝ → V → AlmostComplexStructure V) (K : Set V)
  (hH : ContDiff ℝ 2 (uncurry H)) [Fintype (ω.periodicOrbitsIn H K)]
  {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜]
  {d : A →ₗ[ZMod 2] A} (h : IsDGAlgebra 𝒜 d)
  (hsq : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)

/-- **The Floer twisting cocycle** over a differential graded algebra `𝒜` over `ZMod 2`, for a Floer
matrix which squares to zero. The generators are the one-periodic orbits of `H` in `K`, the index is
minus the Floer degree, and the entries are those of the Floer matrix, as scalars in `𝒜`. -/
def floerTwistingCocycle :
    TwistingCocycle 𝒜 d (ω.periodicOrbitsIn H K) fun x ↦ -floerDegree hH x where
  m x y := algebraMap (ZMod 2) A (ω.floerMatrix J K hH x y)
  mem_graded x y := by
    by_cases hxy : ω.floerMatrix J K hH x y = 0
    · rw [hxy, map_zero]
      exact zero_mem _
    · rw [floerDegree_eq_add_one_of_floerMatrix_ne_zero hxy, show
        -(floerDegree hH x + 1) - -floerDegree hH x + 1 = 0 by ring]
      exact SetLike.algebraMap_mem_graded 𝒜 _
  twisting x y := by
    -- The nonzero terms of the sum all have the sign `-1`.
    have hterm (z : ω.periodicOrbitsIn H K) :
        (-floerDegree hH x - -floerDegree hH z).negOnePow •
          (algebraMap (ZMod 2) A (ω.floerMatrix J K hH x z) *
            algebraMap (ZMod 2) A (ω.floerMatrix J K hH z y)) =
          -algebraMap (ZMod 2) A (ω.floerMatrix J K hH x z * ω.floerMatrix J K hH z y) := by
      by_cases hxz : ω.floerMatrix J K hH x z = 0
      · simp [hxz]
      · rw [floerDegree_eq_add_one_of_floerMatrix_ne_zero hxz, show
          -floerDegree hH x - -(floerDegree hH x + 1) = 1 by ring, Int.negOnePow_one,
          Units.neg_smul, one_smul, map_mul]
    simp_rw [hterm, Finset.sum_neg_distrib, ← map_sum]
    rw [h.map_algebraMap, ← Matrix.mul_apply, hsq, Matrix.zero_apply, map_zero, neg_zero]
  one_sided x y hxy := by
    rw [floerMatrix_apply_of_floerDegree_ne (by omega), map_zero]

/-- The entries of the Floer twisting cocycle are those of the Floer matrix. -/
@[simp]
theorem floerTwistingCocycle_m (x y : ω.periodicOrbitsIn H K) :
    (floerTwistingCocycle J K hH h hsq).m x y =
      algebraMap (ZMod 2) A (ω.floerMatrix J K hH x y) :=
  (rfl)

end Cocycle

/-! ### The tensor product description -/

section Tensor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} (J : ℝ → V → AlmostComplexStructure V) (K : Set V)
  (hH : ContDiff ℝ 2 (uncurry H)) [Fintype (ω.periodicOrbitsIn H K)]
  {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜]
  {d : A →ₗ[ZMod 2] A} {h : IsDGAlgebra 𝒜 d}
  (hsq : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)
  {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Module Aᵐᵒᵖ M] [IsScalarTower (ZMod 2) Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule (ZMod 2) M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[ZMod 2] M} (hM : IsDGRightModule h ℳ dM)

omit [Fintype (ω.periodicOrbitsIn H K)] in
/-- The Floer matrix raises the degree, written as the double negative `-(-floerDegree hH x)` of
the index of the Floer twisting cocycle, by one. -/
private theorem neg_neg_floerDegree_eq_add_one (x y : ω.periodicOrbitsIn H K)
    (hxy : ω.floerMatrix J K hH x y ≠ 0) :
    - -floerDegree hH y = - -floerDegree hH x + 1 := by
  rw [neg_neg, neg_neg, floerDegree_eq_add_one_of_floerMatrix_ne_zero hxy]

/-- The orbits of degree `n`, with the degree written as a double negative. -/
private def negNegEquiv (n : ℤ) : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} ≃
    {x : ω.periodicOrbitsIn H K // - -floerDegree hH x = n} :=
  Equiv.subtypeEquivRight fun x ↦ by rw [neg_neg]

/-- The Floer differential in the basis of orbits, with the degrees written as double negatives. -/
private theorem floerComplex_d_reindex_negNegEquiv (m n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // - -floerDegree hH x = m}) :
    ((ω.floerComplex J K hH hsq).d m n).hom
        ((ω.floerComplexBasis J K hH hsq m).reindex (negNegEquiv K hH m) x) =
      ∑ y : {y : ω.periodicOrbitsIn H K // - -floerDegree hH y = n}, ω.floerMatrix J K hH x y •
        (ω.floerComplexBasis J K hH hsq n).reindex (negNegEquiv K hH n) y := by
  simp only [Basis.reindex_apply, floerComplex_d_basis]
  rw [← (negNegEquiv K hH n).symm.sum_comp]
  rfl

/-- The Floer complex is the complex of the Floer matrix for the degrees written as double
negatives. -/
private def floerComplexIsoNegNeg : ω.floerComplex J K hH hsq ≅
    gradedMatrixComplex (fun x ↦ - -floerDegree hH x) (ω.floerMatrix J K hH)
      (neg_neg_floerDegree_eq_add_one J K hH) hsq :=
  isoGradedMatrixComplexOfBasis _ _ _ _
    (fun n ↦ (ω.floerComplexBasis J K hH hsq n).reindex (negNegEquiv K hH n))
    (floerComplex_d_reindex_negNegEquiv J K hH hsq)

/-- The isomorphism `floerComplexIsoNegNeg` sends each orbit to itself. -/
private theorem floerComplexIsoNegNeg_hom_f_basis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexIsoNegNeg J K hH hsq).hom.f n).hom (ω.floerComplexBasis J K hH hsq n x) =
      gradedMatrixComplexBasis _ _ _ _ n (negNegEquiv K hH n x) := by
  have h := isoGradedMatrixComplexOfBasis_hom_f_basis (D := ω.floerMatrix J K hH)
    (hD := neg_neg_floerDegree_eq_add_one J K hH) (hDD := hsq)
    (fun n ↦ (ω.floerComplexBasis J K hH hsq n).reindex (negNegEquiv K hH n))
    (floerComplex_d_reindex_negNegEquiv J K hH hsq) n (negNegEquiv K hH n x)
  rwa [Basis.reindex_apply, Equiv.symm_apply_apply] at h

/-- The entries of the Floer twisting cocycle act on every module by the entries of the Floer
matrix. -/
theorem op_floerTwistingCocycle_m_smul (x y : ω.periodicOrbitsIn H K) (α : M) :
    op ((floerTwistingCocycle J K hH h hsq).m x y) • α = ω.floerMatrix J K hH x y • α := by
  rw [floerTwistingCocycle_m, ← MulOpposite.algebraMap_apply, algebraMap_smul]

/-- **The Floer complex with coefficients is a tensor product.** For a differential graded right
module `M` over `𝒜`, the twisted complex of the Floer twisting cocycle with coefficients in `M` is
the tensor product of the underlying complex of `M` with the Floer complex over `ZMod 2`. It sends
`α ⊗ x` to `α ⊗ x`
(`twistedCochainComplexXEquiv_tensorFloerComplexIso_hom_f_ιTensorObj_tmul_basis`). The space `V` and
the module `M` live in the universe of `ZMod 2`, where the monoidal category of complexes is
formed. -/
def tensorFloerComplexIso :
    gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x) ⊗
        ω.floerComplex J K hH hsq ≅
      (floerTwistingCocycle J K hH h hsq).twistedCochainComplex dM hM :=
  whiskerLeftIso _ (floerComplexIsoNegNeg J K hH hsq) ≪≫
    TwistingCocycle.twistedCochainComplexMatrixTensorIso hM (floerTwistingCocycle J K hH h hsq)
      (ω.floerMatrix J K hH) (neg_neg_floerDegree_eq_add_one J K hH) hsq
      (op_floerTwistingCocycle_m_smul J K hH hsq)

/-- The isomorphism `TauCeti.SymplecticForm.tensorFloerComplexIso` sends `α ⊗ x`, for an element `α`
of degree `p` of the coefficients and an orbit `x` of degree `q`, to `α ⊗ x`. -/
@[simp]
theorem twistedCochainComplexXEquiv_tensorFloerComplexIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq (ω.periodicOrbitsIn H K)] (p q n : ℤ) (hpq : p + q = n)
    (α : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X p)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = q}) :
    (twistedCochainComplexXEquiv (floerTwistingCocycle J K hH h hsq).mem_graded
        (floerTwistingCocycle J K hH h hsq).twisting hM n
        (((tensorFloerComplexIso J K hH hsq hM).hom.f n).hom
          ((HomologicalComplex.ιTensorObj
            (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
            (ω.floerComplex J K hH hsq) p q n hpq).hom
              (α ⊗ₜ ω.floerComplexBasis J K hH hsq q x))) : ω.periodicOrbitsIn H K → M) =
      Pi.single x.val (gradedCochainComplexXEquiv p α : M) := by
  rw [tensorFloerComplexIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, whiskerLeftIso_hom, ← id_tensorHom]
  refine Eq.trans (congrArg (fun z ↦ (twistedCochainComplexXEquiv _ _ hM n
    (((TwistingCocycle.twistedCochainComplexMatrixTensorIso hM _ _ _ hsq _).hom.f n).hom z) :
      ω.periodicOrbitsIn H K → M)) ((HomologicalComplex.ι_tensorHom_apply _ _ _ _ _ _ _ _).trans
        (congrArg _ (congrArg _ (floerComplexIsoNegNeg_hom_f_basis J K hH hsq q x))))) ?_
  open TwistingCocycle in
  exact twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
    hM _ _ _ hsq _ p q n hpq α (negNegEquiv K hH q x)

end Tensor

/-! ### The action filtration -/

section Action

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
  {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜]
  {d : A →ₗ[ZMod 2] A} {h : IsDGAlgebra 𝒜 d}
  {hsq : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0}

/-- **The Floer differential lowers the negative of the action.** Suppose that the nonzero entries
of the Floer matrix raise the action `A_H`, as they do for a compact set `K` on which `ω` tames `J`
(`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero`). Then the entry of the Floer
twisting cocycle at `(x, y)` vanishes if `-A_H(x) < -A_H(y)`. This is the hypothesis on the action
`x ↦ -A_H(x)` in the results on action filtrations of twisted complexes, such as
`TauCeti.TwistingCocycle.actionShortComplex_shortExact`. -/
theorem floerTwistingCocycle_m_eq_zero_of_neg_hamiltonianAction_lt
    (hact : ∀ x y : ω.periodicOrbitsIn H K, ω.floerMatrix J K hH x y ≠ 0 →
      ω.hamiltonianAction H x < ω.hamiltonianAction H y) (x y : ω.periodicOrbitsIn H K)
    (hxy : -ω.hamiltonianAction H x < -ω.hamiltonianAction H y) :
    (floerTwistingCocycle J K hH h hsq).m x y = 0 := by
  rw [floerTwistingCocycle_m, not_not.1 fun h0 ↦ (hact x y h0).not_gt (neg_lt_neg_iff.1 hxy),
    map_zero]

end Action

end TauCeti.SymplecticForm
