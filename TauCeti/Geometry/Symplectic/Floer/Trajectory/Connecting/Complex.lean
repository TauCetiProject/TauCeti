/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.GeneratorBasis
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential

/-!
# The mod-two Floer complex and its action filtration

Let `H` be a time-dependent Hamiltonian on a symplectic vector space `(V, ω)`, let `J` be a family
of almost complex structures, and let `K` be a set containing finitely many one-periodic orbits of
`H`. The matrix `TauCeti.SymplecticForm.floerMatrix` counts, modulo two, the connecting trajectories
in `K` between these orbits. When it squares to zero, it is the differential of a complex, the
**Floer complex** `TauCeti.SymplecticForm.floerComplex`. This file defines the complex, filters it
by the action, and derives what the orbits say about its homology.

The equation `∂² = 0` is the hypothesis `hDD` below. It is a theorem for regular data that satisfy
an a priori bound (`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero`), in particular for regular
data on a large ball when `H` is `a ‖x‖² + b(t)` outside a smaller ball, with `a` not an integer
multiple of `π` (`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_self_eq_zero`). It also holds
whenever the matrix is zero.

* **The complex.** The term of degree `n` has the orbits of degree `n` as a basis
  (`TauCeti.SymplecticForm.floerComplexBasis`), where the degree
  `TauCeti.SymplecticForm.floerDegree` is the Conley–Zehnder index of a nondegenerate orbit, and
  `∂x = ∑ y, floerMatrix x y • y` (`TauCeti.SymplecticForm.floerComplex_d_floerComplexBasis`). So
  the grading is cohomological.
* **DG coefficients.** The Floer matrix defines a twisting cocycle over every differential graded
  algebra over `ZMod 2` (`TauCeti.SymplecticForm.floerTwistingCocycle`), and the Floer complex is
  its twisted complex with coefficients in `ZMod 2`. This cocycle sees only the numbers of
  trajectories, not the loops that they trace out: its twisted complex with coefficients in `M` is
  the tensor product of `M` with the Floer complex, as proved in
  `TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex.Tensor`.
* **Comparison.** A bijection of the orbits that preserves the degrees and the entries of the Floer
  matrices identifies the Floer complexes (`TauCeti.SymplecticForm.floerComplexIsoOfEquiv`). If it
  lowers the action `𝒜_H` of every orbit by `δ`, it carries the level `b` of the action filtration
  of the homology below onto the level `b - δ`
  (`TauCeti.SymplecticForm.map_floerHomologyFiltration_floerComplexIsoOfEquiv`) and lowers every
  spectral invariant by `δ`
  (`TauCeti.SymplecticForm.spectralInvariant_homologyMap_floerComplexIsoOfEquiv`).
* **The action filtration.** The action functional that decreases along the differential is
  `𝒜_H = -A`, for `A` the action `TauCeti.SymplecticForm.hamiltonianAction`: the Floer matrix
  raises `A` (`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero`), which the
  results on the filtration take as a hypothesis. So the orbits with `𝒜_H < b` span a subcomplex
  `TauCeti.SymplecticForm.floerSublevelComplex`. It is part of a short
  exact sequence with the quotient complex on the orbits with `𝒜_H ≥ b`
  (`TauCeti.SymplecticForm.floerActionShortComplex_shortExact`), and the image of its homology is
  the level `b` of a filtration of the homology
  (`TauCeti.SymplecticForm.floerHomologyFiltration_eq_range_homologyMap`). The spectral invariant
  of a nonzero class of degree `n` is the action of an orbit of degree `n`
  (`TauCeti.SymplecticForm.exists_floerDegree_eq_and_spectralInvariant_eq`).
* **Ranks.** The dimension of the homology in degree `n` is at most the number of orbits of degree
  `n` (`TauCeti.SymplecticForm.finrank_homology_floerComplex_le`), so the total dimension bounds the
  number of orbits from below (`TauCeti.SymplecticForm.sum_finrank_homology_floerComplex_le`). It is
  equal to that number if the degrees `n - 1` and `n + 1`, or the degree `n`, contain no orbit
  (`TauCeti.SymplecticForm.finrank_homology_floerComplex_of_forall_ne`), or if the Floer matrix
  vanishes (`TauCeti.SymplecticForm.finrank_homology_floerComplex_of_floerMatrix_eq_zero`). These
  are the results on complexes of graded matrices, read through
  `TauCeti.SymplecticForm.floerComplexIsoGradedMatrixComplex`.

For Hamiltonians quadratic at infinity, the independence of the complex from `K` and its action
filtration are treated in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex.QuadraticAtInfinity`. That the
homology does not depend on `J`, or on compactly supported changes of `H`, is not addressed
here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action filtration.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9.
* M. Usher, *Spectral numbers in Floer theories*, Compositio Math. 144 (2008), 1581–1592.
-/

public section

noncomputable section

open CategoryTheory Function Matrix Module

namespace TauCeti.SymplecticForm

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
  (hDD : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)

/-! ### The Floer cocycle over a differential graded algebra -/

section Cocycle

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A}
  [GradedAlgebra 𝒜] {d : A →ₗ[ZMod 2] A} (hd : d 1 = 0)

/-- **The twisting cocycle of the Floer matrix.** If the Floer matrix squares to zero, its entries,
read in a graded algebra `𝒜` over `ZMod 2` with a differential `d` that kills `1`, such as a
differential graded algebra, form a twisting cocycle on the one-periodic orbits in `K`, the cocycle
`TauCeti.TwistingCocycle.ofMatrix` of this matrix. The index of an orbit is minus its degree, since
the entries raise the degree and a twisting cocycle lowers the index. -/
def floerTwistingCocycle :
    TwistingCocycle 𝒜 d (ω.periodicOrbitsIn H K) fun x ↦ -floerDegree hH x :=
  .ofMatrix hd (ω.floerMatrix J K hH) (fun x y hxy ↦ by
    rw [neg_neg, neg_neg, floerDegree_eq_add_one_of_floerMatrix_ne_zero hxy]) hDD

/-- The entries of the Floer cocycle are the entries of the Floer matrix. -/
@[simp]
theorem floerTwistingCocycle_m (x y : ω.periodicOrbitsIn H K) :
    (floerTwistingCocycle (𝒜 := 𝒜) hDD hd).m x y =
      algebraMap (ZMod 2) A (ω.floerMatrix J K hH x y) :=
  TwistingCocycle.ofMatrix_m ..

/-- The entries of the Floer cocycle act on every module by the entries of the Floer matrix. -/
theorem op_floerTwistingCocycle_m_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module Aᵐᵒᵖ M] [IsScalarTower (ZMod 2) Aᵐᵒᵖ M] (x y : ω.periodicOrbitsIn H K) (α : M) :
    MulOpposite.op ((floerTwistingCocycle (𝒜 := 𝒜) hDD hd).m x y) • α =
      ω.floerMatrix J K hH x y • α :=
  TwistingCocycle.op_ofMatrix_m_smul ..

end Cocycle

/-! ### The Floer complex -/

/-- **The mod-two Floer complex** of `(H, J)` in `K`, for a Floer matrix that squares to zero: the
cochain complex over `ZMod 2` generated by the one-periodic orbits in `K`, graded by
`TauCeti.SymplecticForm.floerDegree`, whose differential counts the connecting trajectories in `K`.
It is the twisted complex of the Floer cocycle with coefficients in `ZMod 2`. The definition is
reducible, so that the results on twisted complexes apply to it. -/
abbrev floerComplex : CochainComplex (ModuleCat (ZMod 2)) ℤ :=
  (floerTwistingCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDD
      (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero).twistedCochainComplex 0
    (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule

/-- **The orbits of degree `n` are a basis** of the term of degree `n` of the Floer complex. -/
def floerComplexBasis (n : ℤ) :
    Basis {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} (ZMod 2) ((floerComplex hDD).X n) :=
  TwistingCocycle.generatorBasis _ (fun _ ↦ (neg_neg _).symm) n

/-- The orbit `x`, as an element of the Floer complex, is the function `Pi.single x 1` on the
orbits. -/
@[simp]
theorem twistedCochainComplexXEquiv_floerComplexBasis [DecidableEq (ω.periodicOrbitsIn H K)]
    (n : ℤ) (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
      (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n (floerComplexBasis hDD n x) :
        ω.periodicOrbitsIn H K → ZMod 2) = Pi.single x.val 1 :=
  TwistingCocycle.twistedCochainComplexXEquiv_generatorBasis _ _ n x

/-- The coordinate of a chain of the Floer complex at an orbit is its value there. -/
@[simp]
theorem floerComplexBasis_repr_apply (n : ℤ) (f : (floerComplex hDD).X n)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    (floerComplexBasis hDD n).repr f x =
      (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n f :
          ω.periodicOrbitsIn H K → ZMod 2) x :=
  TwistingCocycle.generatorBasis_repr_apply _ _ n f x

/-- **The Floer differential.** The differential of an orbit `x` is `∑ y, n(x, y) • y`, where
`n(x, y)` is the entry of the Floer matrix, the number of connecting trajectories from `x` to `y`
modulo translation and modulo two. -/
@[simp]
theorem floerComplex_d_floerComplexBasis (n n' : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplex hDD).d n n').hom (floerComplexBasis hDD n x) =
      ∑ y : {y : ω.periodicOrbitsIn H K // floerDegree hH y = n'},
        ω.floerMatrix J K hH x y • floerComplexBasis hDD n' y := by
  simp [floerComplexBasis]

/-- **The Floer complex is the complex of the graded matrix** `TauCeti.SymplecticForm.floerMatrix`,
so that the results on complexes of graded matrices apply to it. -/
def floerComplexIsoGradedMatrixComplex :
    floerComplex hDD ≅ gradedMatrixComplex (floerDegree hH) (ω.floerMatrix J K hH)
      (fun _ _ ↦ floerDegree_eq_add_one_of_floerMatrix_ne_zero) hDD :=
  isoGradedMatrixComplexOfBasis _ _ _ _ (floerComplexBasis hDD)
    (floerComplex_d_floerComplexBasis hDD)

/-- The isomorphism with the complex of the Floer matrix sends orbits to orbits. -/
@[simp]
theorem floerComplexIsoGradedMatrixComplex_hom_f_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexIsoGradedMatrixComplex hDD).hom.f n).hom (floerComplexBasis hDD n x) =
      gradedMatrixComplexBasis (floerDegree hH) (ω.floerMatrix J K hH) _ hDD n x :=
  isoGradedMatrixComplexOfBasis_hom_f_basis _ _ n x

/-- The inverse of the isomorphism with the complex of the Floer matrix sends orbits to orbits. -/
@[simp]
theorem floerComplexIsoGradedMatrixComplex_inv_f_gradedMatrixComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexIsoGradedMatrixComplex hDD).inv.f n).hom
        (gradedMatrixComplexBasis (floerDegree hH) (ω.floerMatrix J K hH) _ hDD n x) =
      floerComplexBasis hDD n x :=
  isoGradedMatrixComplexOfBasis_inv_f_basis _ _ n x

/-! ### Identifying Floer complexes -/

section OfEquiv

variable {H' : ℝ → V → ℝ} {J' : ℝ → V → AlmostComplexStructure V} {K' : Set V}
  {hH' : ContDiff ℝ 2 (uncurry H')} [Fintype (ω.periodicOrbitsIn H' K')]
  (hDD' : ω.floerMatrix J' K' hH' * ω.floerMatrix J' K' hH' = 0)
  (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K')
  (hdeg : ∀ x, floerDegree hH' (e x) = floerDegree hH x)
  (hmat : (ω.floerMatrix J' K' hH').submatrix e e = ω.floerMatrix J K hH)

/-- **Identifying Floer complexes.** Let `e` be a bijection from the one-periodic orbits of `H` in
`K` to those of `H'` in `K'` which preserves the degrees and the entries of the Floer matrices. Then
the Floer complexes are isomorphic, by the isomorphism sending each orbit `x` to `e x`
(`TauCeti.SymplecticForm.floerComplexIsoOfEquiv_hom_f_floerComplexBasis`). -/
def floerComplexIsoOfEquiv : floerComplex hDD ≅ floerComplex hDD' :=
  floerComplexIsoGradedMatrixComplex hDD ≪≫ gradedMatrixComplexIsoOfEquiv e hdeg hmat ≪≫
    (floerComplexIsoGradedMatrixComplex hDD').symm

/-- The isomorphism `TauCeti.SymplecticForm.floerComplexIsoOfEquiv` sends each orbit `x` to
`e x`. -/
@[simp]
theorem floerComplexIsoOfEquiv_hom_f_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom.f n).hom (floerComplexBasis hDD n x) =
      floerComplexBasis hDD' n ⟨e x, (hdeg x).trans x.property⟩ := by
  simp only [floerComplexIsoOfEquiv, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    floerComplexIsoGradedMatrixComplex_hom_f_floerComplexBasis,
    gradedMatrixComplexIsoOfEquiv_hom_f_basis,
    floerComplexIsoGradedMatrixComplex_inv_f_gradedMatrixComplexBasis]

/-- The inverse of `TauCeti.SymplecticForm.floerComplexIsoOfEquiv` sends each orbit `y` to
`e.symm y`. -/
@[simp]
theorem floerComplexIsoOfEquiv_inv_f_floerComplexBasis (n : ℤ)
    (y : {y : ω.periodicOrbitsIn H' K' // floerDegree hH' y = n}) :
    ((floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).inv.f n).hom (floerComplexBasis hDD' n y) =
      floerComplexBasis hDD n
        ⟨e.symm y, (hdeg _).symm.trans ((congrArg _ (e.apply_symm_apply y)).trans y.property)⟩ := by
  simp only [floerComplexIsoOfEquiv, Iso.trans_inv, Iso.symm_inv, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    floerComplexIsoGradedMatrixComplex_hom_f_floerComplexBasis,
    gradedMatrixComplexIsoOfEquiv_inv_f_basis,
    floerComplexIsoGradedMatrixComplex_inv_f_gradedMatrixComplexBasis]

/-- The inverse of the isomorphism of a bijection `e` of the orbits is the isomorphism of the
inverse bijection. -/
theorem floerComplexIsoOfEquiv_symm :
    (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).symm =
      floerComplexIsoOfEquiv hDD' hDD e.symm
        (fun y ↦ by rw [← hdeg, e.apply_symm_apply])
        (by rw [← hmat, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]) := by
  ext n : 3
  refine (floerComplexBasis hDD' n).ext fun y ↦ ?_
  rw [Iso.symm_hom, floerComplexIsoOfEquiv_inv_f_floerComplexBasis,
    floerComplexIsoOfEquiv_hom_f_floerComplexBasis]

/-- The coefficient of the image of a chain at the orbit `e x` is the coefficient of the chain at
the orbit `x`. -/
theorem twistedCochainComplexXEquiv_floerComplexIsoOfEquiv_hom_f_apply (n : ℤ)
    (f : (floerComplex hDD).X n) (x : ω.periodicOrbitsIn H K) :
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n
        (((floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom.f n).hom f) :
          ω.periodicOrbitsIn H' K' → ZMod 2) (e x) =
      (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n f :
          ω.periodicOrbitsIn H K → ZMod 2) x := by
  classical
  by_cases hx : floerDegree hH x = n
  · -- Both sides are linear in the chain, and agree on the orbits.
    rw [← floerComplexBasis_repr_apply hDD n f ⟨x, hx⟩,
      ← floerComplexBasis_repr_apply hDD' n _ ⟨e x, (hdeg x).trans hx⟩]
    refine LinearMap.congr_fun (f := (floerComplexBasis hDD' n).coord _ ∘ₗ
        ((floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom.f n).hom)
      (g := (floerComplexBasis hDD n).coord _) ((floerComplexBasis hDD n).ext fun y ↦ ?_) f
    rw [LinearMap.comp_apply, floerComplexIsoOfEquiv_hom_f_floerComplexBasis, Basis.coord_apply,
      Basis.coord_apply, Basis.repr_self, Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [Subtype.ext_iff, e.apply_eq_iff_eq]
  · -- A chain of degree `n` has no component at an orbit of another degree.
    have h0 {H₀ : ℝ → V → ℝ} {J₀ : ℝ → V → AlmostComplexStructure V} {K₀ : Set V}
        {hH₀ : ContDiff ℝ 2 (uncurry H₀)} [Fintype (ω.periodicOrbitsIn H₀ K₀)]
        (hD₀ : ω.floerMatrix J₀ K₀ hH₀ * ω.floerMatrix J₀ K₀ hH₀ = 0) (g : (floerComplex hD₀).X n)
        {y : ω.periodicOrbitsIn H₀ K₀} (hy : floerDegree hH₀ y ≠ n) :
        (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
          (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n g :
            ω.periodicOrbitsIn H₀ K₀ → ZMod 2) y = 0 :=
      ((mem_trivialGrading_iff _ _).1 (mem_twistedTotalGrading_iff.1 (Subtype.property _)
        y)).resolve_left (by omega)
    rw [h0 hDD _ hx, h0 hDD' _ fun h ↦ hx ((hdeg x).symm.trans h)]

end OfEquiv

/-! ### Ranks of Floer homology -/

/-- The terms of the Floer complex are finite-dimensional. -/
instance (n : ℤ) : Module.Finite (ZMod 2) ((floerComplex hDD).X n) :=
  .of_basis (floerComplexBasis hDD n)

/-- The dimension of the Floer complex in degree `n` is the number of orbits of degree `n`. -/
theorem finrank_floerComplex_X (n : ℤ) :
    finrank (ZMod 2) ((floerComplex hDD).X n) =
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  finrank_eq_card_basis (floerComplexBasis hDD n)

/-- The dimension of Floer homology in degree `n` is at most the number of orbits of degree `n`. In
particular it vanishes in a degree without orbits. -/
theorem finrank_homology_floerComplex_le (n : ℤ) :
    finrank (ZMod 2) ((floerComplex hDD).homology n) ≤
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  (HomologicalComplex.homologyMapIso (floerComplexIsoGradedMatrixComplex hDD)
    n).toLinearEquiv.finrank_eq.trans_le (finrank_homology_gradedMatrixComplex_le n)

/-- **Floer homology bounds the number of orbits.** Summed over any finite set of degrees, the
dimension of Floer homology is at most the number of one-periodic orbits in `K`. -/
theorem sum_finrank_homology_floerComplex_le (S : Finset ℤ) :
    ∑ n ∈ S, finrank (ZMod 2) ((floerComplex hDD).homology n) ≤
      Fintype.card (ω.periodicOrbitsIn H K) := by
  rw [Finset.sum_congr rfl fun n _ ↦ (HomologicalComplex.homologyMapIso
    (floerComplexIsoGradedMatrixComplex hDD) n).toLinearEquiv.finrank_eq]
  exact (sum_finrank_homology_gradedMatrixComplex_le S).trans (Finset.card_le_univ _)

/-- **The lacunary principle.** If no two orbits of consecutive degrees have one of them in degree
`n`, for instance if all degrees have the same parity, the dimension of Floer homology in degree `n`
is the number of orbits of degree `n`. -/
theorem finrank_homology_floerComplex_of_forall_ne (n : ℤ)
    (h : ∀ x y : ω.periodicOrbitsIn H K, floerDegree hH y = floerDegree hH x + 1 →
      floerDegree hH x ≠ n ∧ floerDegree hH y ≠ n) :
    finrank (ZMod 2) ((floerComplex hDD).homology n) =
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  (HomologicalComplex.homologyMapIso (floerComplexIsoGradedMatrixComplex hDD)
    n).toLinearEquiv.finrank_eq.trans (finrank_homology_gradedMatrixComplex_of_forall_ne n
      fun x y hxy ↦ h x y (floerDegree_eq_add_one_of_floerMatrix_ne_zero hxy))

/-- If the Floer matrix vanishes, the dimension of Floer homology in degree `n` is the number of
orbits of degree `n`, whatever the degrees of the other orbits. -/
theorem finrank_homology_floerComplex_of_floerMatrix_eq_zero (h0 : ω.floerMatrix J K hH = 0)
    (n : ℤ) : finrank (ZMod 2) ((floerComplex hDD).homology n) =
      Fintype.card {x : ω.periodicOrbitsIn H K // floerDegree hH x = n} :=
  (HomologicalComplex.homologyMapIso (floerComplexIsoGradedMatrixComplex hDD)
    n).toLinearEquiv.finrank_eq.trans (finrank_homology_gradedMatrixComplex_of_eq_zero h0 n)

/-! ### The action filtration of Floer homology -/

/-- **The action filtration of Floer homology**: the classes of degree `n` represented by a cycle
supported on the orbits with `𝒜_H < b`, where `𝒜_H` is minus the action
`TauCeti.SymplecticForm.hamiltonianAction`. -/
abbrev floerHomologyFiltration (n : ℤ) (b : ℝ) :
    Submodule (ZMod 2) ((floerComplex hDD).homology n) :=
  (floerTwistingCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDD
      (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero).actionHomologyFiltration
    (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule
    (fun x : ω.periodicOrbitsIn H K ↦ -ω.hamiltonianAction H x) n b

section OfEquiv

variable {H' : ℝ → V → ℝ} {J' : ℝ → V → AlmostComplexStructure V} {K' : Set V}
  {hH' : ContDiff ℝ 2 (uncurry H')} [Fintype (ω.periodicOrbitsIn H' K')]
  (hDD' : ω.floerMatrix J' K' hH' * ω.floerMatrix J' K' hH' = 0)
  (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K')
  (hdeg : ∀ x, floerDegree hH' (e x) = floerDegree hH x)
  (hmat : (ω.floerMatrix J' K' hH').submatrix e e = ω.floerMatrix J K hH) {δ : ℝ}
  (hδ : ∀ x, ω.hamiltonianAction H' (e x) = ω.hamiltonianAction H x + δ)

include hδ in
/-- If a bijection `e` of the orbits preserves the degrees and the entries of the Floer matrices,
and lowers the action `𝒜 = -A` of every orbit by `δ`, the isomorphism on Floer homology carries the
level `b` into the level `b - δ`. This is one inclusion of
`TauCeti.SymplecticForm.map_floerHomologyFiltration_floerComplexIsoOfEquiv`. -/
private theorem map_floerHomologyFiltration_floerComplexIsoOfEquiv_le (n : ℤ) (b : ℝ) :
    (floerHomologyFiltration hDD n b).map (HomologicalComplex.homologyMap
        (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom n).hom ≤
      floerHomologyFiltration hDD' n (b - δ) := by
  rw [floerHomologyFiltration, floerHomologyFiltration,
    TwistingCocycle.actionHomologyFiltration_def, TwistingCocycle.actionHomologyFiltration_def]
  refine HomologicalComplex.map_moduleCatHomologyImage_le _ ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, TwistingCocycle.mem_actionFiltration_generatorSubmodule_iff] at hf
  rw [TwistingCocycle.mem_actionFiltration_generatorSubmodule_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [twistedCochainComplexXEquiv_floerComplexIsoOfEquiv_hom_f_apply]
  exact hf x (by linarith [hδ x])

include hδ in
/-- **A bijection of the orbits that shifts the action shifts the action filtration.** If `e`
preserves the degrees and the entries of the Floer matrices, and lowers the action `𝒜 = -A` of every
orbit by `δ`, the isomorphism on Floer homology carries the level `b` onto the level `b - δ`. -/
theorem map_floerHomologyFiltration_floerComplexIsoOfEquiv (n : ℤ) (b : ℝ) :
    (floerHomologyFiltration hDD n b).map (HomologicalComplex.homologyMap
        (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom n).hom =
      floerHomologyFiltration hDD' n (b - δ) := by
  refine le_antisymm (map_floerHomologyFiltration_floerComplexIsoOfEquiv_le hDD hDD' e hdeg hmat hδ
    n b) fun σ hσ ↦ ?_
  -- The inverse isomorphism is that of `e.symm`, which raises the action by `δ`.
  have hinv := map_floerHomologyFiltration_floerComplexIsoOfEquiv_le hDD' hDD e.symm
    (fun y ↦ by rw [← hdeg, e.apply_symm_apply])
    (by rw [← hmat, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]) (δ := -δ)
    (fun y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply, hδ, add_neg_cancel_right]) n (b - δ)
  rw [sub_neg_eq_add, sub_add_cancel, ← floerComplexIsoOfEquiv_symm hDD hDD' e hdeg hmat] at hinv
  exact ⟨_, hinv ⟨σ, hσ, rfl⟩, ConcreteCategory.congr_hom (HomologicalComplex.homologyMapIso
    (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat) n).inv_hom_id σ⟩

include hδ in
/-- **A bijection of the orbits that shifts the action shifts spectral invariants.** If `e`
preserves the degrees and the entries of the Floer matrices, and lowers the action `𝒜 = -A` of every
orbit by `δ`, the isomorphism on Floer homology lowers every spectral invariant by `δ`. -/
theorem spectralInvariant_homologyMap_floerComplexIsoOfEquiv {n : ℤ}
    (σ : (floerComplex hDD).homology n) :
    spectralInvariant (floerHomologyFiltration hDD' n)
        (HomologicalComplex.homologyMap (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat).hom n σ) =
      spectralInvariant (floerHomologyFiltration hDD n) σ - δ := by
  rw [← spectralInvariant_comp_add_right, ← spectralInvariant_map_linearEquiv
    (HomologicalComplex.homologyMapIso (floerComplexIsoOfEquiv hDD hDD' e hdeg hmat)
      n).toLinearEquiv]
  refine congrArg₂ spectralInvariant (funext fun b ↦ ?_) rfl
  exact ((map_floerHomologyFiltration_floerComplexIsoOfEquiv hDD hDD' e hdeg hmat hδ n
    (b + δ)).trans (by rw [add_sub_cancel_right])).symm

end OfEquiv

/-- **Spectrality.** The spectral invariant of a nonzero Floer homology class of degree `n`, the
infimum of the levels at which it is represented, is the action `𝒜_H = -A` of a one-periodic orbit
of degree `n`. -/
theorem exists_floerDegree_eq_and_spectralInvariant_eq {n : ℤ} {σ : (floerComplex hDD).homology n}
    (hσ : σ ≠ 0) :
    ∃ x : ω.periodicOrbitsIn H K, floerDegree hH x = n ∧
      spectralInvariant (floerHomologyFiltration hDD n) σ = (-ω.hamiltonianAction H x : ℝ) :=
  TwistingCocycle.exists_degree_eq_and_spectralInvariant_eq _ (fun _ ↦ (neg_neg _).symm)
    (fun x : ω.periodicOrbitsIn H K ↦ -ω.hamiltonianAction H x) hσ

end Complex

/-! ### The sublevel complexes -/

section Action

/-! The results of this section take as hypothesis `hact` that the Floer differential raises the
action `A`, that is, decreases `𝒜_H = -A`. For a periodic Hamiltonian, a compact set `K` and a
smooth family of tame almost complex structures on an inner product space, this is
`TauCeti.SymplecticForm.hamiltonianAction_lt_of_floerMatrix_ne_zero`. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
  (hDD : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)
  (hact : ∀ x y : ω.periodicOrbitsIn H K,
    ω.floerMatrix J K hH x y ≠ 0 → ω.hamiltonianAction H x < ω.hamiltonianAction H y)

include hact in
/-- **The Floer cocycle does not raise `𝒜_H = -A`.** This is the hypothesis on actions of the
filtration results for twisted complexes, for coefficients in any graded algebra over `ZMod 2`. -/
theorem floerTwistingCocycle_m_eq_zero_of_lt {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜] {d : A →ₗ[ZMod 2] A} (hd : d 1 = 0)
    (x y : ω.periodicOrbitsIn H K) (hxy : -ω.hamiltonianAction H x < -ω.hamiltonianAction H y) :
    (floerTwistingCocycle (𝒜 := 𝒜) hDD hd).m x y = 0 := by
  rw [floerTwistingCocycle_m]
  by_contra hne
  exact (neg_lt_neg_iff.1 hxy).not_gt (hact x y fun h0 ↦ hne (by rw [h0, map_zero]))

open scoped Classical in
/-- **The action exact sequence** of the Floer complex: the inclusion of the subcomplex spanned by
the orbits with `𝒜_H < b`, followed by the projection onto the quotient complex, on the orbits with
`𝒜_H ≥ b`. Here `𝒜_H` is minus the action `TauCeti.SymplecticForm.hamiltonianAction`. -/
abbrev floerActionShortComplex (b : ℝ) : ShortComplex (CochainComplex (ModuleCat (ZMod 2)) ℤ) :=
  (floerTwistingCocycle (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDD
      (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero).actionShortComplex
    (act := fun x : ω.periodicOrbitsIn H K ↦ -ω.hamiltonianAction H x)
    (floerTwistingCocycle_m_eq_zero_of_lt (𝒜 := trivialGrading (ZMod 2) (ZMod 2)) hDD hact
      (isDGAlgebra_trivialGrading (ZMod 2)).map_one_eq_zero)
    (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule b

/-- The action sequence of the Floer complex is short exact, so it induces a long exact sequence in
homology. -/
theorem floerActionShortComplex_shortExact (b : ℝ) :
    (floerActionShortComplex hDD hact b).ShortExact := by
  classical
  exact TwistingCocycle.actionShortComplex_shortExact _ _ _ b

/-- **The sublevel complex** `FC^{<b}`: the complex generated by the one-periodic orbits in `K` with
`𝒜_H < b`, where `𝒜_H` is minus the action `TauCeti.SymplecticForm.hamiltonianAction`, with the
entries of the Floer matrix between them as differential. -/
abbrev floerSublevelComplex (b : ℝ) : CochainComplex (ModuleCat (ZMod 2)) ℤ :=
  (floerActionShortComplex hDD hact b).X₁

/-- The inclusion `FC^{<b} ⟶ FC` of the sublevel complex. -/
abbrev floerSublevelInclusion (b : ℝ) :
    floerSublevelComplex hDD hact b ⟶ floerComplex hDD :=
  (floerActionShortComplex hDD hact b).f

/-- The orbits of degree `n` with `𝒜_H < b` are a basis of the term of degree `n` of `FC^{<b}`. -/
def floerSublevelComplexBasis (b : ℝ) (n : ℤ) :
    Basis {x : {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} //
      floerDegree hH x.val = n} (ZMod 2) ((floerSublevelComplex hDD hact b).X n) :=
  -- By `TwistingCocycle.actionShortComplex_def` and `TwistingCocycle.restrictShortComplex_X₁`,
  -- `floerSublevelComplex` unfolds to the twisted complex of the Floer cocycle restricted to the
  -- orbits with `𝒜_H < b`. This and the lemmas below rely on that unfolding: the types of the basis
  -- vectors depend on it, so these lemmas cannot be used to rewrite.
  TwistingCocycle.generatorBasis _ (fun _ ↦ (neg_neg _).symm) n

/-- The orbit `x`, as an element of `FC^{<b}`, is the function `Pi.single x 1` on the orbits with
`𝒜_H < b`. -/
@[simp]
theorem twistedCochainComplexXEquiv_floerSublevelComplexBasis (b : ℝ)
    [DecidableEq {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b}] (n : ℤ)
    (x : {x : {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} //
      floerDegree hH x.val = n}) :
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
      (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n
        (floerSublevelComplexBasis hDD hact b n x) :
        {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} → ZMod 2) =
      Pi.single x.val 1 :=
  TwistingCocycle.twistedCochainComplexXEquiv_generatorBasis _ _ n x

/-- The coordinate of a chain of `FC^{<b}` at an orbit is its value there. -/
@[simp]
theorem floerSublevelComplexBasis_repr_apply (b : ℝ) (n : ℤ)
    (f : (floerSublevelComplex hDD hact b).X n)
    (x : {x : {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} //
      floerDegree hH x.val = n}) :
    (floerSublevelComplexBasis hDD hact b n).repr f x =
      (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded _) (TwistingCocycle.twisting _)
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule n f :
          {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} → ZMod 2) x :=
  TwistingCocycle.generatorBasis_repr_apply _ _ n f x

/-- **`FC^{<b}` is the subcomplex spanned by the orbits with `𝒜_H < b`**: the inclusion sends each
orbit to itself. -/
@[simp]
theorem floerSublevelInclusion_f_floerSublevelComplexBasis (b : ℝ) (n : ℤ)
    (x : {x : {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} //
      floerDegree hH x.val = n}) :
    ((floerSublevelInclusion hDD hact b).f n).hom
        (floerSublevelComplexBasis hDD hact b n x) =
      floerComplexBasis hDD n ⟨x.val.val, x.property⟩ := by
  classical
  -- By `TwistingCocycle.actionShortComplex_def` and `TwistingCocycle.restrictShortComplex_f`, the
  -- inclusion unfolds to `(ContinuationCocycle.ofRestrict …).continuationHom`. Rewriting with these
  -- lemmas fails, since the type of `floerSublevelComplexBasis` depends on the unfolded term.
  exact TwistingCocycle.ofRestrict_continuationHom_f_generatorBasis _ _ _ _ n x

/-- The differential of `FC^{<b}` has the entries of the Floer matrix. -/
@[simp]
theorem floerSublevelComplex_d_floerSublevelComplexBasis (b : ℝ) (n n' : ℤ)
    (x : {x : {x : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H x < b} //
      floerDegree hH x.val = n}) :
    ((floerSublevelComplex hDD hact b).d n n').hom
        (floerSublevelComplexBasis hDD hact b n x) =
      ∑ y : {y : {y : ω.periodicOrbitsIn H K | -ω.hamiltonianAction H y < b} //
          floerDegree hH y.val = n'},
        ω.floerMatrix J K hH x.val.val y.val.val •
          floerSublevelComplexBasis hDD hact b n' y :=
  -- `floerSublevelComplex` unfolds to the twisted complex of the restricted cocycle, as in
  -- `floerSublevelComplexBasis`.
  (TwistingCocycle.twistedCochainComplex_d_generatorBasis _ _ n n' x).trans
    (Finset.sum_congr rfl fun y _ ↦ by
      rw [TwistingCocycle.restrict_m, floerTwistingCocycle_m, Algebra.algebraMap_self_apply]
      -- What remains is the definition of `floerSublevelComplexBasis`.
      rfl)

/-- **The filtration of Floer homology comes from the sublevel complexes**: the level `b` is the
image of the homology of `FC^{<b}`. -/
theorem floerHomologyFiltration_eq_range_homologyMap (n : ℤ) (b : ℝ) :
    floerHomologyFiltration hDD n b = LinearMap.range
      (HomologicalComplex.homologyMap (floerSublevelInclusion hDD hact b) n).hom := by
  classical
  exact TwistingCocycle.actionHomologyFiltration_eq_range_homologyMap
    (floerTwistingCocycle_m_eq_zero_of_lt hDD hact _) n b

end Action

end TauCeti.SymplecticForm
