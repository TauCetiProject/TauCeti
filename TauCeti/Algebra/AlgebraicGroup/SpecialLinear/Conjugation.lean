/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Projective
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Conjugation from the special linear group to the projective general linear group

Construct the coordinate morphism of `SLₙ → PGLₙ` by restricting the general linear
conjugation morphism. In coordinates, it sends the generic matrix of `PGLₙ ⊆ GL_{n²}` to
the conjugation matrix of the generic matrix of `SLₙ` and its inverse. Over every commutative
value algebra it sends a determinant-one matrix to its inner automorphism of the matrix
algebra. Over a field, its scheme-theoretic kernel is the represented centre of `SLₙ`, which
for positive `n` is `μₙ`. This identifies the whole kernel scheme, including its infinitesimal
structure when the characteristic divides `n`. The morphism commutes with base change
(`TauCeti.SpecialLinear.baseChangeMap_conjugationMap_comp`).

A class of invertible matrices over a commutative ring lifts to `SLₙ` exactly when its determinant
is an `n`-th power (`TauCeti.SpecialLinear.pointOfMatrix_mem_range_mapDomain_conjugationMap_iff`).
A cocharacter of `SL₂` becomes trivial in `PGL₂` at every unit of square one
(`TauCeti.SpecialLinear.pointsHom_conjugationMap_two_comp_eq_one`).
The morphism is surjective on algebraically closed field-valued points. That it is a central
isogeny over a field is proved in `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Examples 5.49 and 21.4.

The construction reuses `ProjectiveGeneralLinear.conjugationMap`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.SpecialLinear

universe u v w

noncomputable section

variable (n : ℕ)

/-- The coordinate morphism of `SLₙ → PGLₙ`, given by conjugation on the matrix algebra. -/
def conjugationMap (R : Type u) [CommRing R] :
    ProjectiveGeneralLinear.coordinateHopfAlgebra n R ⟶ coordinateHopfAlgebra R n :=
  ProjectiveGeneralLinear.conjugationMap n R ≫ coordinateMap R n

/-- The special-linear conjugation morphism is the restriction of general-linear conjugation. -/
theorem conjugationMap_def (R : Type u) [CommRing R] :
    conjugationMap n R =
      ProjectiveGeneralLinear.conjugationMap n R ≫ coordinateMap R n := (rfl)

/-- **The homomorphism `SLₙ → PGLₙ` commutes with base change.** -/
@[reassoc]
theorem baseChangeMap_conjugationMap_comp (R : Type u) [CommRing R] (K : Type (max u v))
    [CommRing K] [Algebra R K] :
    CommHopfAlgCat.baseChangeMap (K := K) (conjugationMap n R) ≫
        (coordinateHopfAlgebraBaseChangeIso R K n).hom =
      (ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso n R K).hom ≫
        conjugationMap n K := by
  rw [conjugationMap_def, conjugationMap_def,
    ← ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp_assoc,
    ← baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom,
    ← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc]

/-- **`SLₙ → PGLₙ` in coordinates**: the conjugation homomorphism sends the generic matrix of
`GL_{n²}`, read in `O(PGLₙ)`, to the conjugation matrix of the generic matrix `X` of `SLₙ`, whose
entry at `((p, q), (i, j))` is `Xₚᵢ (X⁻¹)ⱼq`. -/
theorem map_genericMatrix_conjugationMap (R : Type u) [CommRing R] :
    (GeneralLinear.genericMatrix R (n * n)).map
        (CommHopfAlgCat.mkQuotient _ (ProjectiveGeneralLinear.definingHopfIdeal n R) ≫
          conjugationMap n R).hom =
      ProjectiveGeneralLinear.conjugationMatrix
        ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom)
        ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom)⁻¹ := by
  have h := congrArg (Matrix.map · (coordinateMap R n).hom)
    (ProjectiveGeneralLinear.map_genericMatrix_conjugationMap n R)
  simp only [Matrix.map_map, ProjectiveGeneralLinear.conjugationMatrix_map] at h
  rw [← (coordinateMap R n).hom.coe_toAlgHom, ← GeneralLinear.map_inv_genericMatrix,
    (coordinateMap R n).hom.coe_toAlgHom, ← h, conjugationMap_def, ← Category.assoc,
    CommHopfAlgCat.hom_comp, BialgHom.coe_comp]

/-- The image of `O(PGLₙ) → O(SLₙ)` contains the products `Xₚᵢ (X⁻¹)ⱼq` of an entry of the generic
matrix `X` of `SLₙ` and an entry of its inverse. -/
theorem genericMatrix_mul_inv_mem_range_conjugationMap (R : Type u) [CommRing R] (p i j q : Fin n) :
    (GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom p i *
        ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom)⁻¹ j q ∈
      (conjugationMap n R).hom.toAlgHom.range := by
  have h := congrFun (congrFun (map_genericMatrix_conjugationMap n R)
    (finProdFinEquiv (p, q))) (finProdFinEquiv (i, j))
  rw [ProjectiveGeneralLinear.conjugationMatrix_apply] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [← h]
  exact ⟨_, rfl⟩

/-- On algebra-valued points, the conjugation morphism sends a special-linear matrix to its
inner automorphism of the matrix algebra. -/
@[simp]
theorem pointsMulEquiv_conjugationMap {R : Type u} [CommRing R]
    (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A) :
    ProjectiveGeneralLinear.pointsMulEquiv n R A
        (toConv (g.ofConv.comp ((conjugationMap n R).hom :
          ProjectiveGeneralLinear.coordinateHopfAlgebra n R →ₐ[R]
            coordinateHopfAlgebra R n))) =
      Matrix.GeneralLinearGroup.innerAut
        (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) n g)) := by
  have h := ProjectiveGeneralLinear.pointsMulEquiv_conjugationMap n R A
    (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
      (definingHopfIdeal R n) A g)
  rw [pointsMulEquiv_toGL] at h
  have hq : (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
      (definingHopfIdeal R n) A g).ofConv =
      g.ofConv.comp ((coordinateMap R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        coordinateHopfAlgebra R n) := by
    ext x
    exact CommHopfAlgCat.quotientPointsHom_apply_apply _ _ A g x
  rw [hq] at h
  simpa only [conjugationMap_def, CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_assoc] using h

/-- On `B`-points, `SLₙ → PGLₙ` sends a matrix to its class. -/
theorem mapDomain_conjugationMap {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B]
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    BialgHom.mapDomain (conjugationMap n R).hom g =
      ProjectiveGeneralLinear.pointOfMatrix n
        (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := B) n g)) := by
  apply (ProjectiveGeneralLinear.pointsMulEquiv n R (CommAlgCat.of R B)).injective
  rw [ProjectiveGeneralLinear.pointsMulEquiv_pointOfMatrix, BialgHom.mapDomain_apply]
  exact pointsMulEquiv_conjugationMap n (CommAlgCat.of R B) g

/-- **A cocharacter of `SL₂`, composed with `SL₂ → PGL₂`, is trivial at every unit `u` with
`u ^ 2 = 1`**, in particular at `-1`, on points with values in any commutative algebra. -/
theorem pointsHom_conjugationMap_two_comp_eq_one {R : Type u} [CommRing R] {B : Type w}
    [CommRing B] [Algebra R B]
    (ν : coordinateHopfAlgebra R 2 ⟶ _root_.CommHopfAlgCat.of R (LaurentPolynomial R))
    {u : Bˣ} (hu : u ^ 2 = 1) :
    Cocharacter.pointsHom B (conjugationMap 2 R ≫ ν).hom u = 1 := by
  have hinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq, hu])
  let M (w : Bˣ) := pointsMulEquiv (R := R) (A := B) 2 (Cocharacter.pointsHom B ν.hom w)
  -- The matrix at `u` is its own inverse, that is, its adjugate, so its diagonal entries agree.
  have hdiag : M u 0 0 = M u 1 1 := by
    have h : M u = (M u)⁻¹ := by simp only [M, ← map_inv, hinv]
    rw [h, Matrix.SpecialLinearGroup.inv_apply_zero_zero, ← h]
  -- Inverting `T` negates an off-diagonal Laurent polynomial `p`. Its terms then cancel in pairs at
  -- `u` and at `1`, except for the constant one, so `p` takes the same value at `u` and at `1`.
  have hoff (i j : Fin 2) (hij : i ≠ j) : M u i j = 0 := by
    let p := ν.hom ((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom i j)
    have hM (w : Bˣ) : M w i j = laurentEval (R := R) w p := by
      rw [coe_pointsMulEquiv_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply,
        ofConv_toConv, AlgHom.comp_apply, ofConv_toConv, BialgHom.coe_toAlgHom]
    have hneg (N : Matrix.SpecialLinearGroup (Fin 2) (LaurentPolynomial R)) :
        N⁻¹ i j = -N i j := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, N.inv_apply_zero_one, N.inv_apply_one_zero, absurd rfl hij]
    have hp : LaurentPolynomial.invert p = -p := by
      have h := congrArg (fun g ↦ (pointsMulEquiv (R := R) (A := LaurentPolynomial R) 2 g) i j)
        (Cocharacter.genericPoint_oppositeCocharacter (A := R) ν.hom)
      simp only [BialgHom.genericPoint_self, map_inv, hneg] at h
      rwa [coe_pointsMulEquiv_apply, coe_pointsMulEquiv_apply, ofConv_toConv, ofConv_toConv,
        BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, BialgHom.oppositeCocharacter_apply] at h
    have hval (w : Bˣ) (hw : w⁻¹ = w) : M w i j = -algebraMap R B (p.coeff 0) := by
      have h := congrArg (laurentEval (R := R) w) (LaurentPolynomial.toLaurent_trunc_add_invert p)
      simpa [hp, hw, ← hM] using h.symm
    rw [hval u hinv, ← hval 1 inv_one]
    simp [M, hij]
  rw [Cocharacter.pointsHom_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← Cocharacter.pointsHom_apply, mapDomain_conjugationMap,
    ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff,
    Matrix.GeneralLinearGroup.mem_center_iff_entries, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  exact ⟨hoff 0 1 zero_ne_one, hoff 1 0 one_ne_zero, hdiag⟩

/-- The scheme-theoretic kernel on any commutative value algebra consists precisely of the
central special-linear matrices. -/
theorem mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff
    {R : Type u} [CommRing R] (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup _
        (CommHopfAlgCat.kernelHopfIdeal (conjugationMap n R)) A ↔
      pointsMulEquiv (R := R) (A := A) n g ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin n) A) := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    ← Matrix.SpecialLinearGroup.toGL_mem_center_iff,
    ← Matrix.GeneralLinearGroup.innerAut_eq_one_iff,
    ← pointsMulEquiv_conjugationMap, MulEquiv.map_eq_one_iff]

/-- Two points of `SLₙ` have the same image in `PGLₙ` exactly when they differ by a central
matrix. -/
theorem mapPointsFunctor_conjugationMap_app_eq_iff {R : Type u} [CommRing R] (A : CommAlgCat.{w} R)
    (g h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (conjugationMap n R)).app A g =
        (CommHopfAlgCat.Hom.mapPointsFunctor (conjugationMap n R)).app A h ↔
      (pointsMulEquiv (R := R) (A := A) n g)⁻¹ * pointsMulEquiv (R := R) (A := A) n h ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin n) A) := by
  let f := ((CommHopfAlgCat.Hom.mapPointsFunctor (conjugationMap n R)).app A).hom
  rw [← map_inv, ← map_mul, ← mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff,
    CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor, eq_comm]
  exact f.eq_iff

/-- Over a field, the kernel of `SLₙ → PGLₙ` is the represented centre of `SLₙ`.
The equality is of defining Hopf ideals, so also detects nonreduced central subgroup schemes. -/
theorem kernelHopfIdeal_conjugationMap {k : Type u} [Field k] :
    CommHopfAlgCat.kernelHopfIdeal (conjugationMap n k) =
      CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) := by
  -- Follow the universal-point kernel argument for `ProjectiveGeneralLinear.conjugationMap`.
  have hmem : ∀ (A : CommAlgCat.{u} k)
      (g : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k n) A),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup _
          (CommHopfAlgCat.kernelHopfIdeal (conjugationMap n k)) A ↔
        g ∈ CommHopfAlgCat.centerPointsSubgroup _ A := by
    intro A g
    rw [mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff,
      ← map_centerPointsSubgroup_pointsMulEquiv_eq_center n A]
    exact ⟨fun ⟨g', hg', h⟩ => (pointsMulEquiv (R := k) n).injective h ▸ hg',
      fun hg => Subgroup.mem_map_of_mem _ hg⟩
  apply le_antisymm
  · -- Test the kernel ideal on the generic point of the represented centre, rather than
    -- only on field-valued points, which would lose its infinitesimal structure.
    let A : CommAlgCat.{u} k := CommAlgCat.of k (coordinateHopfAlgebra k n ⧸
      (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)).toIdeal)
    let q : HopfAlgebra.points (R := k) (H := coordinateHopfAlgebra k n) A :=
      toConv (Ideal.Quotient.mkₐ k _)
    have hq : q ∈ CommHopfAlgCat.centerPointsSubgroup _ A :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ A q).mpr fun y hy =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hy)
    intro x hx
    have hx0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ A q).mp
      ((hmem A q).mpr hq) x hx
    exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
  · rw [CommHopfAlgCat.centerDefiningIdeal_le_iff,
      CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
    intro A g hg
    exact (CommHopfAlgCat.mem_centerPointsSubgroup_iff _ A g).mp ((hmem A g).mp hg)

/-- Conjugation from `SLₙ` to `PGLₙ` is surjective on algebraically closed field-valued points,
in every characteristic and also in rank zero. -/
theorem mapPointsFunctor_conjugationMap_app_surjective {R : Type u} [CommRing R]
    (K : Type w) [Field K] [IsAlgClosed K] [Algebra R K] :
    Function.Surjective
      ((CommHopfAlgCat.Hom.mapPointsFunctor (conjugationMap n R)).app (CommAlgCat.of R K)) := by
  -- Combine Mathlib's `PSL ≃ PGL` equivalence over algebraically closed fields with the
  -- Skolem–Noether identification `Matrix.ProjGenLinGroup.innerAut_bijective`.
  intro q
  obtain ⟨p, hp⟩ := (Matrix.ProjGenLinGroup.innerAut_bijective (n := Fin n) K).2
    (ProjectiveGeneralLinear.pointsMulEquiv n R _ q)
  obtain ⟨s, hs⟩ := (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed
    (n := Fin n) (F := K)).symm.surjective p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
  refine ⟨(pointsMulEquiv (R := R) (A := K) n).symm g,
    (ProjectiveGeneralLinear.pointsMulEquiv n R _).injective ?_⟩
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    pointsMulEquiv_conjugationMap, MulEquiv.apply_symm_apply]
  rw [← Matrix.ProjGenLinGroup.innerAut_mk]
  have hs' : Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk g) = p := by
    simpa using hs
  exact (congrArg Matrix.ProjGenLinGroup.innerAut hs').trans hp

/-- **A class of invertible matrices lifts to `SLₙ` exactly when its determinant is an `n`-th
power**, over every commutative ring. -/
theorem pointOfMatrix_mem_range_mapDomain_conjugationMap_iff {R : Type u} [CommRing R]
    {B : Type w} [CommRing B] [Algebra R B] {g : Matrix.GeneralLinearGroup (Fin n) B} :
    ProjectiveGeneralLinear.pointOfMatrix n g ∈
        (BialgHom.mapDomain (A := B) (conjugationMap n R).hom).range ↔
      ∃ c : Bˣ, c ^ n = Matrix.GeneralLinearGroup.det g := by
  have h (s : Matrix.SpecialLinearGroup (Fin n) B) :
      ProjectiveGeneralLinear.pointOfMatrix (R := R) n s.toGL =
          ProjectiveGeneralLinear.pointOfMatrix n g ↔
        s.toPGL = Matrix.ProjGenLinGroup.mk g := by
    rw [← (ProjectiveGeneralLinear.pointsMulEquiv n R (CommAlgCat.of R B)).injective.eq_iff,
      ProjectiveGeneralLinear.pointsMulEquiv_pointOfMatrix,
      ProjectiveGeneralLinear.pointsMulEquiv_pointOfMatrix, ← Matrix.ProjGenLinGroup.innerAut_mk,
      ← Matrix.ProjGenLinGroup.innerAut_mk, Matrix.ProjGenLinGroup.innerAut_injective.eq_iff,
      MonoidHom.comp_apply]
  have hdet := Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff (g := g)
  rw [Fintype.card_fin] at hdet
  rw [← hdet, MonoidHom.mem_range, MonoidHom.mem_range,
    (pointsMulEquiv (R := R) (A := B) n).surjective.exists]
  exact exists_congr fun s ↦ by rw [mapDomain_conjugationMap, h]

end

end TauCeti.SpecialLinear
