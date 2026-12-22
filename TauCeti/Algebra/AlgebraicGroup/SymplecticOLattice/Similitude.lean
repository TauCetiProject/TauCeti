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
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.SymplecticOLattice.Similitude
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# The similitude group scheme of a symplectic `O`-lattice

Let `L` be a symplectic `O`-lattice. The functor sending a commutative ring `R` to the group
`L.similitudePoints R` of `O ⊗ R`-linear similitudes of `R ⊗ L` is represented by an affine group
scheme over `ℤ`, the closed subgroup scheme of `GL(L) × 𝔾_m` cut out by commutation with `O` and by
the multiplier equation `⟨g x, g y⟩ = r ⟨x, y⟩`. This is the similitude group scheme of an integral
PEL datum with lattice `L`. It need not be flat or smooth over `ℤ`.

A basis `b` of the lattice identifies `GL(L)` with `GLₙ`, and `L.similitudeCoordinate b` is the
coordinate Hopf algebra of `TauCeti.EquivariantSimilitude` for the Gram matrix of the pairing and
the matrices of the elements of `O`. The points do not refer to the basis
(`SymplecticOLattice.coordinatePoints`), and different bases give canonically isomorphic Hopf
algebras (`SymplecticOLattice.similitudeCoordinateIso`).

## Main declarations

* `SymplecticOLattice.similitudeCoordinate`: the coordinate Hopf algebra over `ℤ`.
* `SymplecticOLattice.coordinatePoints`: its `R`-points, under convolution, are
  `L.similitudePoints R`, naturally in `R` (`coordinatePoints_mapValue`) and compatibly with the
  multiplier character (`similitudeMultiplier_coordinatePoints`).
* `SymplecticOLattice.isometryCoordinate` and `SymplecticOLattice.isometryCoordinatePoints`: the
  kernel of the multiplier, representing the `O`-linear isometries.
* `SymplecticOLattice.similitudeCoordinateIso`: independence of the basis.
* `SymplecticOLattice.definingHopfIdeal_eq_symplecticSimilitude`: for `O = ℤ` and a lattice with
  standard Gram matrix, the similitude group scheme is `GSp₂ₘ`, as a closed subgroup scheme of
  `GL₂ₘ × 𝔾_m`. Its isometry group scheme is then `Sp₂ₘ`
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

/-! ### Matrices of the pairing and of the order -/

/-- The Gram matrix of the integral pairing. -/
def gramMatrix : Matrix (Fin n) (Fin n) ℤ := LinearMap.BilinForm.toMatrix b L.integralPairing

@[simp]
theorem gramMatrix_apply (i j : Fin n) : L.gramMatrix b i j = L.integralPairing (b i) (b j) :=
  LinearMap.BilinForm.toMatrix_apply ..

/-- The matrices of the elements of the order acting on the lattice. -/
def actionMatrices : Set (Matrix (Fin n) (Fin n) ℤ) :=
  Set.range fun a : O ↦ LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice a)

theorem mem_actionMatrices_iff {s : Matrix (Fin n) (Fin n) ℤ} :
    s ∈ L.actionMatrices b ↔
      ∃ a : O, LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice a) = s :=
  Iff.rfl

/-- Integers in the order act by scalar matrices. -/
@[simp]
theorem toMatrix_toLinearMap_intCast (a : ℤ) :
    LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice (a : O)) = a • 1 := by
  have h : DistribSMul.toLinearMap ℤ L.lattice (a : O) = a • LinearMap.id :=
    LinearMap.ext fun x ↦ Int.cast_smul_eq_zsmul O a x
  rw [h, map_zsmul, LinearMap.toMatrix_id]

/-! ### Similitudes as matrices -/

section MatrixPoints

variable {R : Type*} [CommRing R]

private theorem toGL_mem_pointsSubgroup_iff
    (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) :
    ((b.baseChange R).toGL p.1, p.2) ∈
        EquivariantSimilitude.pointsSubgroup ℤ n (L.gramMatrix b) (L.actionMatrices b) R ↔
      p ∈ L.similitudePoints R := by
  have hform : (∀ x y, L.baseChange R (p.1 x) (p.1 y) = p.2 * L.baseChange R x y) ↔
      (L.baseChange R).comp p.1.toLinearMap p.1.toLinearMap = (p.2 : R) • L.baseChange R :=
    ⟨fun h ↦ LinearMap.ext₂ h, fun h x y ↦ LinearMap.congr_fun₂ h x y⟩
  rw [EquivariantSimilitude.mem_pointsSubgroup_iff, mem_similitudePoints_iff, and_comm, hform,
    ← (LinearMap.BilinForm.toMatrix (b.baseChange R)).injective.eq_iff,
    LinearMap.BilinForm.toMatrix_comp (b.baseChange R) (b.baseChange R), map_smul,
    Module.Basis.coe_toGL, baseChange_def, LinearMap.BilinForm.toMatrix_baseChange, gramMatrix]
  refine and_congr_left fun _ ↦ Set.forall_mem_range.trans (forall_congr' fun a ↦ ?_)
  have hact : (LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice a)).map
      (algebraMap ℤ R) = LinearMap.toMatrix (b.baseChange R) (b.baseChange R)
        ((DistribSMul.toLinearMap ℤ L.lattice a).baseChange R) := by
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [hact, commute_iff_eq, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul, (LinearMap.toMatrix _ _).injective.eq_iff, LinearMap.ext_iff]
  simp only [baseChangeToModuleEnd_apply]
  exact forall_congr' fun x ↦ eq_comm

/-- The similitudes of `R ⊗ L`, written as matrices in a basis of the lattice. -/
def similitudePointsEquivMatrix : L.similitudePoints R ≃*
    EquivariantSimilitude.pointsSubgroup ℤ n (L.gramMatrix b) (L.actionMatrices b) R :=
  Subgroup.congrOfMapEq ((b.baseChange R).toGL.prodCongr (MulEquiv.refl Rˣ)) <|
    Subgroup.ext fun p ↦ by
      obtain ⟨q, rfl⟩ := ((b.baseChange R).toGL.prodCongr (MulEquiv.refl Rˣ)).surjective p
      refine Subgroup.mem_map_equiv.trans ?_
      rw [MulEquiv.symm_apply_apply]
      exact (L.toGL_mem_pointsSubgroup_iff b q).symm

@[simp]
theorem coe_similitudePointsEquivMatrix (p : L.similitudePoints R) :
    (L.similitudePointsEquivMatrix b p : GL (Fin n) R × Rˣ) =
      ((b.baseChange R).toGL (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1,
        (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2) :=
  Subgroup.coe_congrOfMapEq_apply ..

/-- Writing similitudes as matrices commutes with change of rings. -/
theorem similitudePointsEquivMatrix_similitudeMap {S : Type*} [CommRing S] (φ : R →+* S)
    (p : L.similitudePoints R) :
    L.similitudePointsEquivMatrix b (L.similitudeMap φ p) =
      EquivariantSimilitude.pointsSubgroupMap ℤ n (L.gramMatrix b) (L.actionMatrices b)
        φ.toIntAlgHom (L.similitudePointsEquivMatrix b p) := by
  have hrepr (x : R ⊗[ℤ] L.lattice) (i : Fin n) :
      (b.baseChange S).repr (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) i =
        φ ((b.baseChange R).repr x i) := by
    induction x using TensorProduct.inductionOn with
    | tmul r x => simp
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  apply Subtype.ext
  rw [EquivariantSimilitude.coe_pointsSubgroupMap, coe_similitudePointsEquivMatrix,
    coe_similitudePointsEquivMatrix]
  refine Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) ?_
  swap
  · have h := L.similitudeMultiplier_similitudeMap φ p
    rw [similitudeMultiplier_apply, similitudeMultiplier_apply] at h
    exact h
  have h := L.similitudeMap_apply_rTensor φ p (1 ⊗ₜ b j)
  simp only [LinearMap.rTensor_tmul, map_one, AlgHom.toLinearMap_apply] at h
  rw [Module.Basis.coe_toGL, LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    LinearEquiv.coe_toLinearMap, h, hrepr]
  simp [LinearMap.toMatrix_apply]

end MatrixPoints

/-! ### The coordinate Hopf algebra -/

/-- **The coordinate Hopf algebra of the similitude group scheme** of a symplectic `O`-lattice,
over `ℤ`, in a basis of the lattice. It is the quotient of `O(GLₙ × 𝔾_m)` by the equations saying
that `g` commutes with `O` and that `⟨g x, g y⟩ = r ⟨x, y⟩`. -/
abbrev similitudeCoordinate : _root_.CommHopfAlgCat.{0} ℤ :=
  EquivariantSimilitude.coordinateHopfAlgebra ℤ n (L.gramMatrix b) (L.actionMatrices b)

/-- The coordinate morphism `O(𝔾_m) ⟶ O(G)` of the multiplier character. -/
abbrev similitudeMultiplierCoordinateMap :
    _root_.CommHopfAlgCat.of ℤ (LaurentPolynomial ℤ) ⟶ L.similitudeCoordinate b :=
  EquivariantSimilitude.multiplierCoordinateMap ℤ n (L.gramMatrix b) (L.actionMatrices b)

section Points

variable (R : Type*) [CommRing R]

/-- **The `R`-points of the similitude group scheme are the `O ⊗ R`-linear similitudes of
`R ⊗ L`.** -/
def coordinatePoints :
    HopfAlgebra.points (R := ℤ) (H := L.similitudeCoordinate b) (CommAlgCat.of ℤ R) ≃*
      L.similitudePoints R :=
  (EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b)).trans
    (L.similitudePointsEquivMatrix b).symm

variable {R}

/-- The matrices of the similitude attached to a point are those of the point. -/
@[simp]
theorem similitudePointsEquivMatrix_coordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.similitudeCoordinate b) (CommAlgCat.of ℤ R)) :
    L.similitudePointsEquivMatrix b (L.coordinatePoints b R f) =
      EquivariantSimilitude.pointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b) (A := R) f :=
  MulEquiv.apply_symm_apply _ _

/-- The multiplier of the similitude attached to a point is the value of the point on the
multiplier character. -/
theorem similitudeMultiplier_coordinatePoints
    (f : HopfAlgebra.points (R := ℤ) (H := L.similitudeCoordinate b) (CommAlgCat.of ℤ R)) :
    (L.similitudeMultiplier R (L.coordinatePoints b R f) : R) =
      f.ofConv ((L.similitudeMultiplierCoordinateMap b).hom (LaurentPolynomial.T 1)) := by
  rw [← EquivariantSimilitude.pointsMulEquiv_snd, ← similitudePointsEquivMatrix_coordinatePoints,
    coe_similitudePointsEquivMatrix, similitudeMultiplier_apply]

/-- **The identification of points is natural in the ring.** -/
theorem coordinatePoints_mapValue {S : Type*} [CommRing S] (φ : R →+* S)
    (f : HopfAlgebra.points (R := ℤ) (H := L.similitudeCoordinate b) (CommAlgCat.of ℤ R)) :
    L.coordinatePoints b S (AlgHom.mapValue (H := L.similitudeCoordinate b) φ.toIntAlgHom f) =
      L.similitudeMap φ (L.coordinatePoints b R f) := by
  apply (L.similitudePointsEquivMatrix b).injective
  rw [similitudePointsEquivMatrix_similitudeMap, similitudePointsEquivMatrix_coordinatePoints,
    similitudePointsEquivMatrix_coordinatePoints]
  exact EquivariantSimilitude.pointsMulEquiv_mapValue ℤ n _ _ φ.toIntAlgHom f

end Points

/-! ### The isometry group scheme -/

/-- **The coordinate Hopf algebra of the isometry group scheme**, the kernel of the multiplier. -/
abbrev isometryCoordinate : _root_.CommHopfAlgCat.{0} ℤ :=
  EquivariantSimilitude.isometryCoordinateHopfAlgebra ℤ n (L.gramMatrix b) (L.actionMatrices b)

section IsometryPoints

variable (R : Type*) [CommRing R]

/-- **The `R`-points of the isometry group scheme are the `O ⊗ R`-linear isometries of
`R ⊗ L`.** -/
def isometryCoordinatePoints :
    HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R) ≃*
      L.isometryPoints R :=
  (EquivariantSimilitude.isometryPointsMulEquiv ℤ n (L.gramMatrix b) (L.actionMatrices b)).trans <|
    (Subgroup.congrOfMapEq (L.similitudePointsEquivMatrix b) (Subgroup.ext fun p ↦ by
      obtain ⟨q, rfl⟩ := (L.similitudePointsEquivMatrix b).surjective p
      refine Subgroup.mem_map_equiv.trans ?_
      rw [MulEquiv.symm_apply_apply, MonoidHom.mem_ker, MonoidHom.mem_ker,
        EquivariantSimilitude.multiplierPoints_apply, coe_similitudePointsEquivMatrix,
        similitudeMultiplier_apply])).symm.trans (L.isometryPointsEquivKer R).symm

variable {R}

/-- The inclusion of the isometry group scheme into the similitude group scheme is `g ↦ (g, 1)` on
points. -/
theorem coe_coordinatePoints_quotientPointsHom
    (f : HopfAlgebra.points (R := ℤ) (H := L.isometryCoordinate b) (CommAlgCat.of ℤ R)) :
    (L.coordinatePoints b R (CommHopfAlgCat.quotientPointsHom (L.similitudeCoordinate b)
        (EquivariantSimilitude.isometryHopfIdeal ℤ n (L.gramMatrix b) (L.actionMatrices b))
        (CommAlgCat.of ℤ R) f) : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) =
      ((L.isometryCoordinatePoints b R f : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice), 1) := by
  rw [← coe_isometryPointsEquivKer]
  refine congrArg Subtype.val ((L.similitudePointsEquivMatrix b).injective ?_)
  rw [similitudePointsEquivMatrix_coordinatePoints,
    ← EquivariantSimilitude.coe_isometryPointsMulEquiv]
  simp [isometryCoordinatePoints]

end IsometryPoints

/-! ### Independence of the basis -/

section Basis

variable (b' : Module.Basis (Fin n) ℤ L.lattice)

/-- The change-of-basis matrix from `b'` to `b`. -/
private def basisGL : GL (Fin n) ℤ :=
  ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩

private theorem gramMatrix_basisGL :
    (basisGL L b b' : Matrix (Fin n) (Fin n) ℤ)ᵀ * L.gramMatrix b * basisGL L b b' =
      L.gramMatrix b' :=
  LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b b' L.integralPairing

private theorem mem_actionMatrices_basisGL (s : Matrix (Fin n) (Fin n) ℤ) :
    s ∈ L.actionMatrices b' ↔
      (basisGL L b b' : Matrix (Fin n) (Fin n) ℤ) * s * ((basisGL L b b')⁻¹ : GL (Fin n) ℤ) ∈
        L.actionMatrices b := by
  have h (f : L.lattice →ₗ[ℤ] L.lattice) : (basisGL L b b' : Matrix (Fin n) (Fin n) ℤ) *
      LinearMap.toMatrix b' b' f * ((basisGL L b b')⁻¹ : GL (Fin n) ℤ) = LinearMap.toMatrix b b f :=
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix ..
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (h _).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp only [← h] at ha
    exact (Units.mul_right_inj _).mp ((Units.mul_left_inj _).mp ha)

/-- **The coordinate Hopf algebra does not depend on the basis**: the canonical isomorphism between
those of two bases, inducing the identity on similitudes
(`coordinatePoints_similitudeCoordinateIso`). -/
def similitudeCoordinateIso : L.similitudeCoordinate b' ≅ L.similitudeCoordinate b :=
  EquivariantSimilitude.coordinateIso (basisGL L b b') (L.gramMatrix_basisGL b b')
    (L.mem_actionMatrices_basisGL b b')

/-- Change of basis induces the identity on similitudes. -/
@[simp]
theorem coordinatePoints_similitudeCoordinateIso {R : Type} [CommRing R]
    (f : HopfAlgebra.points (R := ℤ) (H := L.similitudeCoordinate b) (CommAlgCat.of ℤ R)) :
    L.coordinatePoints b' R ((CommHopfAlgCat.Hom.mapPointsFunctor
        (L.similitudeCoordinateIso b b').hom).app (CommAlgCat.of ℤ R) f) =
      L.coordinatePoints b R f := by
  apply (L.similitudePointsEquivMatrix b').injective
  refine (L.similitudePointsEquivMatrix_coordinatePoints b' _).trans
    ((EquivariantSimilitude.pointsMulEquiv_mapPointsFunctor_coordinateIso_hom _ _ _ _ f).trans ?_)
  rw [← similitudePointsEquivMatrix_coordinatePoints]
  apply Subtype.ext
  rw [EquivariantSimilitude.coe_pointsSubgroupCongr, coe_similitudePointsEquivMatrix,
    coe_similitudePointsEquivMatrix]
  refine Prod.ext ?_ rfl
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  -- Both sides are the matrix of the same map from the basis `b'` to the basis `b`.
  refine Units.ext ?_
  have hP : (Matrix.GeneralLinearGroup.map (algebraMap ℤ R) (basisGL L b b') :
      Matrix (Fin n) (Fin n) R) = (b.baseChange R).toMatrix (b'.baseChange R) := by
    ext i j
    simp [basisGL, Module.Basis.toMatrix_apply]
  rw [Units.val_mul, Units.val_mul, hP, Module.Basis.coe_toGL, Module.Basis.coe_toGL,
    linearMap_toMatrix_mul_basis_toMatrix, basis_toMatrix_mul_linearMap_toMatrix]

end Basis

/-! ### Comparison with `GSp` and `Sp` -/

section KernelQuotient

open ConstantFormSimilitude (ambientHopfAlgebra inr)

variable {m : ℕ} {I J : HopfIdeal ℤ (ambientHopfAlgebra ℤ m)}
  {K : HopfIdeal ℤ (CommHopfAlgCat.quotient (ambientHopfAlgebra ℤ m) I)}
  {K' : HopfIdeal ℤ (CommHopfAlgCat.quotient (ambientHopfAlgebra ℤ m) J)}

/-- Equal Hopf ideals of `O(GLₘ × 𝔾_m)` give the same multiplier kernel. -/
private def multiplierKernelCongr (h : I = J)
    (hK : K = CommHopfAlgCat.kernelHopfIdeal (inr ℤ m ≫ CommHopfAlgCat.mkQuotient _ I))
    (hK' : K' = CommHopfAlgCat.kernelHopfIdeal (inr ℤ m ≫ CommHopfAlgCat.mkQuotient _ J)) :
    CommHopfAlgCat.quotient (CommHopfAlgCat.quotient (ambientHopfAlgebra ℤ m) I) K ≅
      CommHopfAlgCat.quotient (CommHopfAlgCat.quotient (ambientHopfAlgebra ℤ m) J) K' :=
  eqToIso (by subst h hK hK'; rfl)

private theorem mkQuotient_multiplierKernelCongr_hom (h : I = J)
    (hK : K = CommHopfAlgCat.kernelHopfIdeal (inr ℤ m ≫ CommHopfAlgCat.mkQuotient _ I))
    (hK' : K' = CommHopfAlgCat.kernelHopfIdeal (inr ℤ m ≫ CommHopfAlgCat.mkQuotient _ J)) :
    CommHopfAlgCat.mkQuotient _ I ≫ CommHopfAlgCat.mkQuotient _ K ≫
        (multiplierKernelCongr h hK hK').hom =
      CommHopfAlgCat.mkQuotient _ J ≫ CommHopfAlgCat.mkQuotient _ K' := by
  subst h hK hK'
  simp [multiplierKernelCongr]

end KernelQuotient

/-- For `O = ℤ` the matrices of the order are scalar. -/
private theorem exists_eq_smul_one_of_mem_actionMatrices {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : SymplecticOLattice ℤ V) {n : ℕ} (b : Module.Basis (Fin n) ℤ L.lattice)
    {s : Matrix (Fin n) (Fin n) ℤ} (hs : s ∈ L.actionMatrices b) : ∃ a : ℤ, s = a • 1 := by
  obtain ⟨a, rfl⟩ := hs
  exact ⟨a, L.toMatrix_toLinearMap_intCast b a⟩

/-- **For a symplectic `ℤ`-lattice with standard Gram matrix the similitude group scheme is
`GSp₂ₘ`**, as a closed subgroup scheme of `GL₂ₘ × 𝔾_m`. -/
theorem definingHopfIdeal_eq_symplecticSimilitude {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : SymplecticOLattice ℤ V) {m : ℕ} (b : Module.Basis (Fin (m + m)) ℤ L.lattice)
    (hb : L.gramMatrix b = JFin m ℤ) :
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
  obtain ⟨a, rfl⟩ := L.exists_eq_smul_one_of_mem_actionMatrices b hs
  rw [zsmul_one, ← RingHom.mapMatrix_apply, map_intCast]
  exact Int.cast_commute a _

section Symplectic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : SymplecticOLattice ℤ V) {m : ℕ}
  (b : Module.Basis (Fin (m + m)) ℤ L.lattice) (hb : L.gramMatrix b = JFin m ℤ)

/-- **For a symplectic `ℤ`-lattice with standard Gram matrix the isometry group scheme is
`Sp₂ₘ`.** -/
def isometryCoordinateIsoSymplectic :
    L.isometryCoordinate b ≅ Symplectic.coordinateHopfAlgebra ℤ m :=
  multiplierKernelCongr
      (K' := ConstantFormSimilitude.multiplierKernelHopfIdeal ℤ (m + m) (JFin m ℤ))
      (L.definingHopfIdeal_eq_symplecticSimilitude b hb)
      (by rw [EquivariantSimilitude.isometryHopfIdeal_def,
        EquivariantSimilitude.multiplierCoordinateMap_def,
        EquivariantSimilitude.coordinateMap_def])
      (by rw [ConstantFormSimilitude.multiplierKernelHopfIdeal_def,
        ConstantFormSimilitude.multiplierCoordinateMap_def,
        ConstantFormSimilitude.coordinateMap_def]) ≪≫
    (ConstantFormSimilitude.multiplierKernelCoordinateIso ℤ (m + m) (JFin m ℤ)).symm

/-- The identification of the isometry group scheme with `Sp₂ₘ` is compatible with the closed
immersions into `GL₂ₘ × 𝔾_m`, where that of `Sp₂ₘ` is `h ↦ (h, 1)`. As these are surjective on
coordinate algebras, this determines the identification. -/
theorem coordinateMap_isometryCoordinateIsoSymplectic_hom :
    EquivariantSimilitude.coordinateMap ℤ (m + m) (L.gramMatrix b) (L.actionMatrices b) ≫
        CommHopfAlgCat.mkQuotient _ (EquivariantSimilitude.isometryHopfIdeal ℤ (m + m)
          (L.gramMatrix b) (L.actionMatrices b)) ≫
        (L.isometryCoordinateIsoSymplectic b hb).hom =
      ConstantFormSimilitude.coordinateMap ℤ (m + m) (JFin m ℤ) ≫
        ConstantFormSimilitude.kernelInclusionCoordinateMap ℤ (m + m) (JFin m ℤ) := by
  rw [ConstantFormSimilitude.kernelInclusionCoordinateMap_def,
    ConstantFormSimilitude.coordinateMap_def, EquivariantSimilitude.coordinateMap_def,
    isometryCoordinateIsoSymplectic, Iso.trans_hom, Iso.symm_hom]
  simp only [← Category.assoc]
  congr 1
  simpa only [Category.assoc] using mkQuotient_multiplierKernelCongr_hom ..

end Symplectic

end TauCeti.SymplecticOLattice
