/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant.Congruence
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.LinearAlgebra.SymplecticOLattice.Matrix
public import TauCeti.LinearAlgebra.SymplecticOLattice.Similitude
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.AlgebraicGroup.Hopf.IntPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The similitude group scheme of a symplectic `O`-lattice

Let `L` be a symplectic `O`-lattice. The functor sending a commutative ring `R` to the group
`L.similitudePoints R` of `O ⊗ R`-linear similitudes of `R ⊗ L` is represented by an affine group
scheme over `ℤ`, the closed subgroup scheme of `GL(L) × 𝔾_m` cut out by commutation with `O` and by
the multiplier equation `⟨g x, g y⟩ = r ⟨x, y⟩`. This is the similitude group scheme of an integral
PEL datum with lattice `L`. It need not be flat or smooth over `ℤ`.

A basis `b` of the lattice identifies `GL(L)` with `GLₙ`, and `L.coordinate b` is the
coordinate Hopf algebra of `TauCeti.EquivariantSimilitude` for the Gram matrix of the pairing and
the matrices of the elements of `O`. The points do not refer to the basis
(`SymplecticOLattice.coordinatePoints`), and different bases give canonically isomorphic Hopf
algebras (`SymplecticOLattice.coordinateIso`).

## Main declarations

* `SymplecticOLattice.coordinate`: the coordinate Hopf algebra over `ℤ`.
* `SymplecticOLattice.coordinatePoints`: its `R`-points, under convolution, are
  `L.similitudePoints R`, naturally in `R` (`coordinatePoints_mapValue`) and compatibly with the
  multiplier character (`similitudeMultiplier_coordinatePoints`).
* `SymplecticOLattice.isometryCoordinate` and `SymplecticOLattice.isometryCoordinatePoints`: the
  kernel of the multiplier, representing the `O`-linear isometries, naturally in the ring
  (`isometryCoordinatePoints_mapValue`).
* `SymplecticOLattice.coordinateIso` and `SymplecticOLattice.isometryCoordinateIso`: independence of
  the basis, compatibly with the multiplier and with the inclusion of the isometries. The
  isomorphisms `coordinateIso` are compatible with each other (`coordinateIso_refl`,
  `coordinateIso_symm`, `coordinateIso_trans`).
* `SymplecticOLattice.definingHopfIdeal_eq_symplecticSimilitude_definingHopfIdeal`: for `O = ℤ` and
  a lattice with standard Gram matrix, the similitude group scheme is `GSp₂ₘ`, as a closed subgroup
  scheme of `GL₂ₘ × 𝔾_m`. Its isometry group scheme is then `Sp₂ₘ`
  (`SymplecticOLattice.isometryCoordinateIsoSymplectic`).

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Definition 1.2.1.5 and
  Remark 1.2.1.6.
-/

public section

noncomputable section

open CategoryTheory Matrix WithConv
open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V) {n : ℕ} (b : Module.Basis (Fin n) ℤ L.lattice)

/-! ### Similitudes as matrices -/

section MatrixPoints

variable {R : Type*} [CommRing R]

private theorem toGL_mem_pointsSubgroup_iff
    (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) :
    ((b.baseChange R).toGL p.1, p.2) ∈
        EquivariantSimilitude.pointsSubgroup ℤ n (L.gramMatrix b) (L.actionMatrices b) R ↔
      p ∈ L.similitudePoints R := by
  have hform : (∀ x y, L.baseChange R (p.1 x) (p.1 y) = p.2 * L.baseChange R x y) ↔
      (L.baseChange R).comp p.1.toLinearMap p.1.toLinearMap = (p.2 : R) • L.baseChange R := by
    simp only [LinearMap.ext_iff₂, LinearMap.BilinForm.comp_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearEquiv.coe_toLinearMap]
  rw [EquivariantSimilitude.mem_pointsSubgroup_iff, mem_similitudePoints_iff, and_comm, hform,
    ← (LinearMap.BilinForm.toMatrix (b.baseChange R)).injective.eq_iff,
    LinearMap.BilinForm.toMatrix_comp (b.baseChange R) (b.baseChange R), map_smul,
    Module.Basis.coe_toGL, baseChange_def, LinearMap.BilinForm.toMatrix_baseChange,
    gramMatrix_def]
  refine and_congr_left fun _ ↦ ?_
  simp only [mem_actionMatrices_iff, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun a ↦ ?_
  rw [← Module.Basis.toMatrix_baseChange_baseChange, commute_iff_eq, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul, (LinearMap.toMatrix _ _).injective.eq_iff, LinearMap.ext_iff]
  simp only [baseChangeToModuleEnd_apply]
  exact forall_congr' fun x ↦ eq_comm

/-- The similitudes of `R ⊗ L`, written as matrices in a basis of the lattice. -/
def similitudePointsEquivMatrix : L.similitudePoints R ≃*
    EquivariantSimilitude.pointsSubgroup ℤ n (L.gramMatrix b) (L.actionMatrices b) R :=
  Subgroup.congrOfMapEq ((b.baseChange R).toGL.prodCongr (MulEquiv.refl Rˣ)) <|
    Subgroup.map_equiv_eq_of_forall_mem_iff _ (L.toGL_mem_pointsSubgroup_iff b)

@[simp]
theorem coe_similitudePointsEquivMatrix (p : L.similitudePoints R) :
    (L.similitudePointsEquivMatrix b p : GL (Fin n) R × Rˣ) =
      ((b.baseChange R).toGL (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1,
        (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2) :=
  Subgroup.coe_congrOfMapEq_apply ..

/-- The similitude with matrix `g` and multiplier `r` is the automorphism with matrix `g`, together
with `r`. -/
@[simp]
theorem coe_similitudePointsEquivMatrix_symm
    (q : EquivariantSimilitude.pointsSubgroup ℤ n (L.gramMatrix b) (L.actionMatrices b) R) :
    ((L.similitudePointsEquivMatrix b).symm q : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) =
      ((b.baseChange R).toGL.symm (q : GL (Fin n) R × Rˣ).1, (q : GL (Fin n) R × Rˣ).2) :=
  Subgroup.coe_congrOfMapEq_symm_apply ..

/-- Writing similitudes as matrices commutes with change of rings. -/
theorem similitudePointsEquivMatrix_similitudeMap {S : Type*} [CommRing S] (φ : R →+* S)
    (p : L.similitudePoints R) :
    L.similitudePointsEquivMatrix b (L.similitudeMap φ p) =
      EquivariantSimilitude.pointsSubgroupMap ℤ n (L.gramMatrix b) (L.actionMatrices b)
        φ.toIntAlgHom (L.similitudePointsEquivMatrix b p) := by
  apply Subtype.ext
  rw [EquivariantSimilitude.coe_pointsSubgroupMap, coe_similitudePointsEquivMatrix,
    coe_similitudePointsEquivMatrix]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · have h := b.map_toMatrixAlgEquiv_baseChange φ.toIntAlgHom p.val.1.toLinearMap
      (L.similitudeMap φ p).val.1.toLinearMap fun z ↦ by
        simpa only [LinearMap.rTensor_def, LinearEquiv.coe_toLinearMap] using
          (L.similitudeMap_apply_rTensor φ p z).symm
    rw [LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.toMatrixAlgEquiv_eq_toMatrix,
      ← Module.Basis.coe_toGL, ← Module.Basis.coe_toGL] at h
    rw [Prod.map_fst, Matrix.GeneralLinearGroup.val_map_apply, RingHom.coe_coe, h]
  · simp only [coe_similitudeMap, Prod.map_snd, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.toIntAlgHom_apply]

end MatrixPoints

/-! ### The coordinate Hopf algebra -/

/-- **The coordinate Hopf algebra of the similitude group scheme** of a symplectic `O`-lattice,
over `ℤ`, in a basis of the lattice. It is the quotient of `O(GLₙ × 𝔾_m)` by the equations saying
that `g` commutes with `O` and that `⟨g x, g y⟩ = r ⟨x, y⟩`. -/
abbrev coordinate : _root_.CommHopfAlgCat.{0} ℤ :=
  EquivariantSimilitude.coordinateHopfAlgebra ℤ n (L.gramMatrix b) (L.actionMatrices b)

/-- The coordinate morphism `O(𝔾_m) ⟶ O(G)` of the multiplier character. -/
abbrev similitudeMultiplierCoordinateMap :
    _root_.CommHopfAlgCat.of ℤ (LaurentPolynomial ℤ) ⟶ L.coordinate b :=
  EquivariantSimilitude.multiplierCoordinateMap ℤ n (L.gramMatrix b) (L.actionMatrices b)

section Points

variable (R : Type*) [CommRing R]

/-- **The `R`-points of the similitude group scheme are the `O ⊗ R`-linear similitudes of
`R ⊗ L`.** -/
def coordinatePoints :
    HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R) ≃*
      L.similitudePoints R :=
  (EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b)).trans
    (L.similitudePointsEquivMatrix b).symm

variable {R}

/-- The matrices of the similitude attached to a point are those of the point. -/
@[simp]
theorem similitudePointsEquivMatrix_coordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
    L.similitudePointsEquivMatrix b (L.coordinatePoints b R f) =
      EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b) (A := R) f :=
  MulEquiv.apply_symm_apply _ _

/-- The similitude attached to a point is the automorphism whose matrix is that of the point,
together with the multiplier of the point. -/
@[simp]
theorem coe_coordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
    (L.coordinatePoints b R f : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) =
      ((b.baseChange R).toGL.symm (EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b)
          (L.actionMatrices b) (A := R) f : GL (Fin n) R × Rˣ).1,
        (EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b) (A := R) f :
          GL (Fin n) R × Rˣ).2) := by
  rw [coordinatePoints, MulEquiv.trans_apply, coe_similitudePointsEquivMatrix_symm]

/-- The multiplier of the similitude attached to a point is the value of the point on the
multiplier character. -/
theorem similitudeMultiplier_coordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
    (L.similitudeMultiplier R (L.coordinatePoints b R f) : R) =
      f.ofConv ((L.similitudeMultiplierCoordinateMap b).hom (LaurentPolynomial.T 1)) := by
  rw [← EquivariantSimilitude.pointsMulEquiv_snd, similitudeMultiplier_apply, coe_coordinatePoints]

/-- **The identification of points is natural in the ring.** -/
theorem coordinatePoints_mapValue {S : Type*} [CommRing S] (φ : R →+* S)
    (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
    L.coordinatePoints b S (AlgHom.mapValue (H := L.coordinate b) φ.toIntAlgHom f) =
      L.similitudeMap φ (L.coordinatePoints b R f) := by
  apply (L.similitudePointsEquivMatrix b).injective
  rw [similitudePointsEquivMatrix_similitudeMap, similitudePointsEquivMatrix_coordinatePoints,
    similitudePointsEquivMatrix_coordinatePoints]
  exact EquivariantSimilitude.pointsMulEquiv_mapValue ℤ n _ _ φ.toIntAlgHom f

end Points

/-! ### The isometry group scheme -/

/-- **The coordinate Hopf algebra of the isometry group scheme**, the kernel of the multiplier. -/
abbrev isometryCoordinate : _root_.CommHopfAlgCat.{0} ℤ :=
  EquivariantSimilitude.multiplierKernelCoordinateHopfAlgebra ℤ n (L.gramMatrix b)
    (L.actionMatrices b)

section IsometryPoints

variable (R : Type*) [CommRing R]

/-- **The `R`-points of the isometry group scheme are the `O ⊗ R`-linear isometries of
`R ⊗ L`.** -/
def isometryCoordinatePoints :
    HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R) ≃*
      L.isometryPoints R :=
  (EquivariantSimilitude.multiplierKernelPointsMulEquiv ℤ n (L.gramMatrix b)
      (L.actionMatrices b)).trans <|
    (Subgroup.congrOfMapEq (L.similitudePointsEquivMatrix b) <|
      Subgroup.map_equiv_eq_of_forall_mem_iff _ fun p ↦ by
        rw [mem_ker_similitudeMultiplier_iff, EquivariantSimilitude.mem_ker_multiplierPoints_iff,
          coe_similitudePointsEquivMatrix]).symm.trans
    (L.isometryPointsEquivKer R).symm

variable {R}

/-- The isometry attached to a point is the automorphism whose matrix is that of the point. -/
@[simp]
theorem coe_isometryCoordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R)) :
    (L.isometryCoordinatePoints b R f : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) =
      (b.baseChange R).toGL.symm (EquivariantSimilitude.multiplierKernelPointsMulEquiv ℤ n
        (L.gramMatrix b) (L.actionMatrices b) (A := R) f).val.val.1 := by
  rw [isometryCoordinatePoints, MulEquiv.trans_apply, MulEquiv.trans_apply,
    coe_isometryPointsEquivKer_symm, Subgroup.coe_congrOfMapEq_symm_apply,
    coe_similitudePointsEquivMatrix_symm]

/-- The inclusion of the isometry group scheme into the similitude group scheme is `g ↦ (g, 1)` on
points. -/
theorem coe_coordinatePoints_quotientPointsHom
    (f : HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R)) :
    (L.coordinatePoints b R (CommHopfAlgCat.quotientPointsHom (L.coordinate b)
        (EquivariantSimilitude.multiplierKernelHopfIdeal ℤ n (L.gramMatrix b) (L.actionMatrices b))
        (CommAlgCat.of ℤ R) f) : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) =
      ((L.isometryCoordinatePoints b R f : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice), 1) := by
  rw [coe_coordinatePoints, ← EquivariantSimilitude.coe_multiplierKernelPointsMulEquiv,
    coe_isometryCoordinatePoints]
  exact Prod.ext rfl <| (EquivariantSimilitude.mem_ker_multiplierPoints_iff _).mp
    (EquivariantSimilitude.multiplierKernelPointsMulEquiv ℤ n (L.gramMatrix b)
      (L.actionMatrices b) (A := R) f).property

/-- **The identification of the points of the isometry group scheme is natural in the ring.** -/
theorem isometryCoordinatePoints_mapValue {S : Type*} [CommRing S] (φ : R →+* S)
    (f : HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R)) :
    L.isometryCoordinatePoints b S
        (AlgHom.mapValue (H := L.isometryCoordinate b) φ.toIntAlgHom f) =
      L.isometryMap φ (L.isometryCoordinatePoints b R f) := by
  have h := congrArg Prod.fst (L.coe_coordinatePoints_quotientPointsHom b
    (AlgHom.mapValue (H := L.isometryCoordinate b) φ.toIntAlgHom f))
  rw [← CommHopfAlgCat.mapValue_quotientPointsHom, coordinatePoints_mapValue, coe_similitudeMap,
    coe_coordinatePoints_quotientPointsHom] at h
  exact Subtype.ext (h.symm.trans (L.coe_isometryMap φ _).symm)

end IsometryPoints

/-! ### Independence of the basis -/

section Basis

variable (b' : Module.Basis (Fin n) ℤ L.lattice)

/-- **The coordinate Hopf algebra does not depend on the basis**: the canonical isomorphism between
those of two bases, inducing the identity on similitudes
(`coordinatePoints_coordinateIso`). -/
def coordinateIso : L.coordinate b' ≅ L.coordinate b :=
  EquivariantSimilitude.coordinateHopfAlgebraCongr ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b)
    (L.transpose_toMatrixGL_mul_gramMatrix_mul_toMatrixGL b b')
    (L.mem_actionMatrices_iff_toMatrixGL_mul_mul_inv_mem b b')

/-- Change of basis induces the identity on similitudes. -/
@[simp]
theorem coordinatePoints_coordinateIso {R : Type*} [CommRing R]
    (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
    L.coordinatePoints b' R ((CommHopfAlgCat.Hom.mapPointsFunctor
        (L.coordinateIso b b').hom).app (CommAlgCat.of ℤ R) f) =
      L.coordinatePoints b R f := by
  apply (L.similitudePointsEquivMatrix b').injective
  refine (L.similitudePointsEquivMatrix_coordinatePoints b' _).trans
    ((EquivariantSimilitude.pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr
      _ _ _ _ f).trans ?_)
  rw [← similitudePointsEquivMatrix_coordinatePoints]
  apply Subtype.ext
  rw [EquivariantSimilitude.coe_pointsSubgroupCongr, coe_similitudePointsEquivMatrix,
    coe_similitudePointsEquivMatrix]
  refine Prod.ext ?_ rfl
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  -- Both sides are the matrix of the same map from the basis `b'` to the basis `b`.
  refine Units.ext ?_
  have hP : (Matrix.GeneralLinearGroup.map (algebraMap ℤ R)
      ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b) : Matrix (Fin n) (Fin n) R) =
        (b.baseChange R).toMatrix (b'.baseChange R) := by
    rw [Module.Basis.baseChange_toMatrix_baseChange, Matrix.GeneralLinearGroup.val_map_apply,
      LinearEquiv.coe_toMatrixGL, LinearEquiv.refl_toLinearMap,
      LinearMap.toMatrix_id_eq_basis_toMatrix]
  rw [Units.val_mul, Units.val_mul, hP, Module.Basis.coe_toGL, Module.Basis.coe_toGL,
    linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]

/-- **The change of basis is determined by its action on points**: a morphism of coordinate Hopf
algebras that induces the identity on similitudes is that of `coordinateIso`. -/
theorem eq_coordinateIso_hom_of_forall_coordinatePoints {φ : L.coordinate b' ⟶ L.coordinate b}
    (hφ : ∀ (R : Type) [CommRing R]
      (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)),
      L.coordinatePoints b' R
          ((CommHopfAlgCat.Hom.mapPointsFunctor φ).app (CommAlgCat.of ℤ R) f) =
        L.coordinatePoints b R f) :
    φ = (L.coordinateIso b b').hom := by
  have key (R : Type) [CommRing R]
      (f : HopfAlgebra.points (R := ℤ) (H := L.coordinate b) (CommAlgCat.of ℤ R)) :
      (CommHopfAlgCat.Hom.mapPointsFunctor φ).app (CommAlgCat.of ℤ R) f =
        (CommHopfAlgCat.Hom.mapPointsFunctor (L.coordinateIso b b').hom).app
          (CommAlgCat.of ℤ R) f :=
    (L.coordinatePoints b' R).injective
      ((hφ R f).trans (L.coordinatePoints_coordinateIso b b' f).symm)
  refine CommHopfAlgCat.Hom.ext (DFunLike.ext _ _ fun h ↦ ?_)
  -- Evaluate at the generic point, the identity of the coordinate ring. `coordinatePoints` uses the
  -- `ℤ`-algebra structure that the target has as a ring, so the identity is transported to it.
  have := DFunLike.congr_fun (congrArg ofConv (key (L.coordinate b)
    (AlgHom.intPointsCongr _ _ (toConv (AlgHom.id ℤ (L.coordinate b)))))) h
  rwa [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, AlgHom.intPointsCongr_apply,
    AlgHom.intPointsCongr_apply] at this

/-- The change of basis from a basis to itself is the identity. -/
@[simp]
theorem coordinateIso_refl : L.coordinateIso b b = Iso.refl (L.coordinate b) :=
  Iso.ext <| Eq.symm <| L.eq_coordinateIso_hom_of_forall_coordinatePoints b b fun R _ f ↦ by
    refine congrArg (L.coordinatePoints b R) (ofConv_injective (AlgHom.ext fun h ↦ ?_))
    exact CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply (𝟙 _) _ f h

/-- Changes of basis compose. -/
@[simp]
theorem coordinateIso_trans (b'' : Module.Basis (Fin n) ℤ L.lattice) :
    L.coordinateIso b' b'' ≪≫ L.coordinateIso b b' = L.coordinateIso b b'' :=
  Iso.ext <| L.eq_coordinateIso_hom_of_forall_coordinatePoints b b'' fun R _ f ↦
    (congrArg (L.coordinatePoints b'' R)
      (CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply _ _ _ f)).trans <|
    (L.coordinatePoints_coordinateIso b' b'' _).trans (L.coordinatePoints_coordinateIso b b' f)

/-- Changes of basis compose, as morphisms of coordinate Hopf algebras. -/
@[reassoc (attr := simp)]
theorem coordinateIso_hom_comp_coordinateIso_hom (b'' : Module.Basis (Fin n) ℤ L.lattice) :
    (L.coordinateIso b' b'').hom ≫ (L.coordinateIso b b').hom = (L.coordinateIso b b'').hom := by
  rw [← Iso.trans_hom, coordinateIso_trans]

/-- The inverse of a change of basis is the change of basis in the other direction. -/
@[simp]
theorem coordinateIso_symm : (L.coordinateIso b b').symm = L.coordinateIso b' b :=
  Iso.ext <| by
    -- Cancel `coordinateIso b b'` on the left of both sides.
    rw [Iso.symm_hom, ← cancel_epi (L.coordinateIso b b').hom, Iso.hom_inv_id,
      coordinateIso_hom_comp_coordinateIso_hom, coordinateIso_refl, Iso.refl_hom]

/-- **The multiplier character does not depend on the basis.** -/
@[reassoc (attr := simp)]
theorem similitudeMultiplierCoordinateMap_comp_coordinateIso_hom :
    L.similitudeMultiplierCoordinateMap b' ≫ (L.coordinateIso b b').hom =
      L.similitudeMultiplierCoordinateMap b :=
  EquivariantSimilitude.multiplierCoordinateMap_comp_coordinateHopfAlgebraCongr_hom ..

/-- **The coordinate Hopf algebra of the isometry group scheme does not depend on the basis**: the
canonical isomorphism between those of two bases, induced by `coordinateIso` and inducing the
identity on isometries (`isometryCoordinatePoints_isometryCoordinateIso`). -/
def isometryCoordinateIso : L.isometryCoordinate b' ≅ L.isometryCoordinate b :=
  EquivariantSimilitude.multiplierKernelCoordinateHopfAlgebraCongr
    ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b)
    (L.transpose_toMatrixGL_mul_gramMatrix_mul_toMatrixGL b b')
    (L.mem_actionMatrices_iff_toMatrixGL_mul_mul_inv_mem b b')

/-- The changes of basis for isometries and for similitudes commute with the quotient maps, the
inclusions of the isometry group schemes in the similitude group schemes. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_isometryCoordinateIso_hom :
    CommHopfAlgCat.mkQuotient (L.coordinate b') (EquivariantSimilitude.multiplierKernelHopfIdeal ℤ n
          (L.gramMatrix b') (L.actionMatrices b')) ≫ (L.isometryCoordinateIso b b').hom =
      (L.coordinateIso b b').hom ≫ CommHopfAlgCat.mkQuotient (L.coordinate b)
        (EquivariantSimilitude.multiplierKernelHopfIdeal ℤ n (L.gramMatrix b)
          (L.actionMatrices b)) :=
  EquivariantSimilitude.mkQuotient_comp_multiplierKernelCoordinateHopfAlgebraCongr_hom ..

open EquivariantSimilitude in
/-- Change of basis induces the identity on isometries. -/
@[simp]
theorem isometryCoordinatePoints_isometryCoordinateIso {R : Type*} [CommRing R]
    (f : HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R)) :
    L.isometryCoordinatePoints b' R ((CommHopfAlgCat.Hom.mapPointsFunctor
        (L.isometryCoordinateIso b b').hom).app (CommAlgCat.of ℤ R) f) =
      L.isometryCoordinatePoints b R f := by
  -- Compare the underlying similitudes, on which `coordinateIso` induces the identity.
  have h := (congrArg (L.coordinatePoints b' R)
    (quotientPointsHom_mapPointsFunctor_multiplierKernelCoordinateHopfAlgebraCongr _
      (L.transpose_toMatrixGL_mul_gramMatrix_mul_toMatrixGL b b')
      (L.mem_actionMatrices_iff_toMatrixGL_mul_mul_inv_mem b b') (CommAlgCat.of ℤ R) f)).trans
    (L.coordinatePoints_coordinateIso b b' _)
  have h' := (L.coe_coordinatePoints_quotientPointsHom b' _).symm.trans
    ((congrArg Subtype.val h).trans (L.coe_coordinatePoints_quotientPointsHom b f))
  exact Subtype.ext (congrArg Prod.fst h')

end Basis

/-! ### Comparison with `GSp` and `Sp` -/

/-- **For a symplectic `ℤ`-lattice with standard Gram matrix the similitude group scheme is
`GSp₂ₘ`**, as a closed subgroup scheme of `GL₂ₘ × 𝔾_m`. -/
theorem definingHopfIdeal_eq_symplecticSimilitude_definingHopfIdeal {V : Type*}
    [AddCommGroup V] [Module ℚ V] (L : SymplecticOLattice ℤ V) {m : ℕ}
    (b : Module.Basis (Fin (m + m)) ℤ L.lattice) (hb : L.gramMatrix b = JFin m ℤ) :
    EquivariantSimilitude.definingHopfIdeal ℤ (m + m) (L.gramMatrix b) (L.actionMatrices b) =
      SymplecticSimilitude.definingHopfIdeal ℤ m := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun g ↦ ?_
  refine (EquivariantSimilitude.mem_definingPointsSubgroup_iff ℤ _ _ _ (A := A) g).trans
    (Iff.trans ?_ (ConstantFormSimilitude.mem_definingPointsSubgroup_iff ℤ _ _ (A := A) g).symm)
  rw [EquivariantSimilitude.mem_pointsSubgroup_iff, hb]
  refine Iff.trans ?_ (SymplecticSimilitude.mem_pointsSubgroup_iff' _).symm
  rw [JFin_map]
  refine and_iff_left ?_
  intro s hs
  obtain ⟨a, rfl⟩ := L.exists_eq_smul_one_of_mem_actionMatrices b (fun a ↦ ⟨a, Int.cast_id⟩) hs
  rw [zsmul_one, ← RingHom.mapMatrix_apply, map_intCast]
  exact Int.cast_commute a _

section Symplectic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : SymplecticOLattice ℤ V) {m : ℕ}
  (b : Module.Basis (Fin (m + m)) ℤ L.lattice) (hb : L.gramMatrix b = JFin m ℤ)

/-- **For a symplectic `ℤ`-lattice with standard Gram matrix the isometry group scheme is
`Sp₂ₘ`.** -/
def isometryCoordinateIsoSymplectic :
    L.isometryCoordinate b ≅ Symplectic.coordinateHopfAlgebra ℤ m :=
  eqToIso (CommHopfAlgCat.quotient_quotient_eq_of_eq
      (ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal ℤ (m + m))
      (L.definingHopfIdeal_eq_symplecticSimilitude_definingHopfIdeal b hb)
      (EquivariantSimilitude.multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal ..)
      (ConstantFormSimilitude.multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal
        ..)) ≪≫
    (ConstantFormSimilitude.multiplierKernelCoordinateIso ℤ (m + m) (JFin m ℤ)).symm

/-- The identification of the isometry group scheme with `Sp₂ₘ` is compatible with the closed
immersions into `GL₂ₘ × 𝔾_m`, where that of `Sp₂ₘ` is `h ↦ (h, 1)`. As these are surjective on
coordinate algebras, this determines the identification. -/
theorem coordinateMap_comp_mkQuotient_comp_isometryCoordinateIsoSymplectic_hom :
    EquivariantSimilitude.coordinateMap ℤ (m + m) (L.gramMatrix b) (L.actionMatrices b) ≫
        CommHopfAlgCat.mkQuotient _ (EquivariantSimilitude.multiplierKernelHopfIdeal ℤ (m + m)
          (L.gramMatrix b) (L.actionMatrices b)) ≫
        (L.isometryCoordinateIsoSymplectic b hb).hom =
      ConstantFormSimilitude.coordinateMap ℤ (m + m) (JFin m ℤ) ≫
        ConstantFormSimilitude.kernelInclusionCoordinateMap ℤ (m + m) (JFin m ℤ) := by
  rw [ConstantFormSimilitude.kernelInclusionCoordinateMap_def,
    ConstantFormSimilitude.coordinateMap_def, EquivariantSimilitude.coordinateMap_def,
    isometryCoordinateIsoSymplectic, Iso.trans_hom, eqToIso.hom, Iso.symm_hom]
  exact CommHopfAlgCat.mkQuotient_comp_mkQuotient_comp_eqToHom_assoc
    (ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal ℤ (m + m))
    (L.definingHopfIdeal_eq_symplecticSimilitude_definingHopfIdeal b hb)
    (EquivariantSimilitude.multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal ..)
    (ConstantFormSimilitude.multiplierKernelHopfIdeal_eq_quotientMultiplierKernelHopfIdeal ..) _

end Symplectic

end TauCeti.SymplecticOLattice
