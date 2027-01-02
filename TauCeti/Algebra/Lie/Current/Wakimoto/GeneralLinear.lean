/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.HomogeneousChart
public import TauCeti.Algebra.Lie.Current.Wakimoto.HomogeneousChart
public import TauCeti.Algebra.Lie.GeneralLinear.InvariantForm
public import TauCeti.RingTheory.Flat.HasUniqueDiv

/-!
# The Wakimoto homomorphism of `gl_n`

Let `Φ` be an invariant form on the Lie algebra `gl_n` of matrices over a commutative ring
`R` with torsion-free additive group, and let `a` be a central value, so that the level is
`κ = -a Φ`. Let `M` be the beta-gamma system of the pairs `i < j`, and let `π` be the Heisenberg
vertex algebra of the diagonal matrices for the form
`κ(y, z) + ∑_{i < j} (y_i - y_j) (z_i - z_j)` (`TauCeti.CurrentAlgebra.glWakimotoForm`), the
restriction of `κ` shifted by half the Killing form. We construct the **Wakimoto homomorphism**
`V_κ(gl_n) → M ⊗ π` (`TauCeti.CurrentAlgebra.glWakimotoHom`), for every `n` and every level. Here
the additive group of `V_κ(gl_n)` is also assumed to be torsion-free, as it is over every
`ℚ`-algebra; the affine currents (`TauCeti.CurrentAlgebra.isAffineCurrentMap_glWakimotoCurrent`)
need this only for `R`.

The functions of the gamma variables are those of the group `N₊` of upper unitriangular matrices,
which is the big cell of the flag variety `B₋ \ GL_n` for the group `B₋` of lower triangular
matrices (`TauCeti.GeneralLinear.isHomogeneousChart_upperUnitriangular`). The Lie algebra of `N₊`
acts by the left-invariant derivations `∑_{i < j} (g x)_{ij} ∂/∂g_{ij}`. The coefficient of
`∂/∂g_{ij}` involves only the entries `g_{ik}` with `k < j`, so these fields form a triangular frame
for the weight `j` of `g_{ij}`. The result is then the case of a chart
(`LieSubalgebra.IsHomogeneousChart.isAffineCurrentMap_wakimotoCurrent`), composed with the
projection from `𝔟₋` to the diagonal matrices. This is possible because the trace form of `𝔟₋` on
`gl_n ⧸ 𝔟₋` and the invariant form `Φ` depend on `𝔟₋` only on the diagonal entries.

## Main definitions

* `TauCeti.CurrentAlgebra.glWakimotoForm`: the form of the bosons.
* `TauCeti.CurrentAlgebra.glWakimotoAlgebra`: the free field algebra `M ⊗ π`.
* `TauCeti.CurrentAlgebra.glWakimotoCurrent`: the Wakimoto currents of `gl_n`.
* `TauCeti.CurrentAlgebra.glWakimotoHom`: the Wakimoto homomorphism of `gl_n`.

## Main results

* `TauCeti.CurrentAlgebra.isAffineCurrentMap_glWakimotoCurrent`: the Wakimoto currents satisfy the
  operator product expansion of the affine currents of `gl_n`.
* `TauCeti.CurrentAlgebra.isTriangularFrame_upperUnitriangular`: the strictly upper triangular
  matrices form a triangular frame on the big cell.
* `TauCeti.CurrentAlgebra.glWakimotoCurrent_apply`: the current of any matrix, in terms of its
  vector field, its one-form and its correction on the big cell.
* `TauCeti.CurrentAlgebra.glWakimotoCurrent_of_mem_strictUpperTriangular` and
  `TauCeti.CurrentAlgebra.glWakimotoCurrent_diagonal`: the currents of the strictly upper triangular
  and of the diagonal matrices.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  Theorems 6.1.6 and 6.2.1.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial WithConv Matrix TauCeti.Bialgebra TauCeti.GeneralLinear Derivation

namespace TauCeti.CurrentAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "I" => UpperUnitriangular.Index (Fin n)
local notation "chart" => LieSubalgebra.IsHomogeneousChart.mapValue
  (isHomogeneousChart_upperUnitriangular R n)
    (AlgEquiv.symm (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)))

variable (R n) in
/-- **The strictly upper triangular matrices form a triangular frame** on the big cell `N₊` of the
flag variety of `GL_n`, in the coordinates given by the matrix entries: the coefficient of
`∂/∂g_{ij}` in a left-invariant vector field of `N₊` involves only entries `g_{ik}` with `k < j`. -/
theorem isTriangularFrame_upperUnitriangular :
    IsTriangularFrame (chart).vectorField ((strictUpperTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom) :=
  LieSubalgebra.IsHomogeneousChart.isTriangularFrame_of_subgroup
    (isHomogeneousChart_upperUnitriangular R n) _
    (comap_strictUpperTriangular_toSubmodule_eq_range R n) (fun i : I ↦ i.val.2)
    fun y i j hij ↦ by
      rw [AlgEquiv.symm_symm, UpperUnitriangular.leftInvariantDerivation_X, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [_root_.map_smul, AlgEquiv.symm_apply_apply, Derivation.map_smul]
      split_ifs with hk
      · have hne : j.val.2 ≠ k := (hk.trans_le hij).ne'
        rcases lt_trichotomy i.val.1 k with h | h | h
        · rw [UpperUnitriangular.genericMatrix_apply_of_lt R _ h,
            pderiv_X_of_ne fun h' ↦ hne (by rw [← h']), smul_zero]
        · rw [h, UpperUnitriangular.genericMatrix_apply_diag, Derivation.map_one_eq_zero, smul_zero]
        · rw [UpperUnitriangular.genericMatrix_apply_eq_zero_of_gt R _ h, map_zero, smul_zero]
      · rw [zero_smul]

private theorem correction_eq_zero {x : Module.Dual R
    (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))}
    (hx : x ∈ (strictUpperTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom) :
    (chart).correction x = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule,
    comap_strictUpperTriangular_toSubmodule_eq_range] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [(isHomogeneousChart_upperUnitriangular R n).correction_mapValue,
    (isHomogeneousChart_upperUnitriangular R n).correction_dualCotangentMap, map_zero]

/-- An invariant form vanishes on pairs of an element of the frame and an upper triangular
matrix. -/
private theorem comp_apply_eq_zero {Φ : LinearMap.BilinForm R (Matrix (Fin n) (Fin n) R)}
    (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R)) {x y : Module.Dual R
      (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))}
    (hx : x ∈ (strictUpperTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom)
    (hy : y ∈ (upperTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom) :
    Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap x y = 0 := by
  rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    cotangentDualMatrixLieEquiv_apply] at hx hy
  rw [LinearMap.BilinForm.comp_apply]
  exact hΦ.apply_eq_zero_of_mem_strictUpperTriangular hx hy

/-! ### The Wakimoto homomorphism -/

section Wakimoto

variable (Φ : LinearMap.BilinForm R (Matrix (Fin n) (Fin n) R))
  (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R)) (a : R)

/-- The form of the bosons of the Wakimoto realization of `gl_n` at the level `κ = -a Φ`, on the
space `R^n` of diagonal matrices: `κ(y, z) + ∑_{i < j} (y_i - y_j) (z_i - z_j)`. The sum is half the
Killing form, so that this is the restriction of `κ` shifted by the critical level. -/
def glWakimotoForm : LinearMap.BilinForm R (Fin n → R) :=
  let pr (k : Fin n) : (Fin n → R) →ₗ[R] R := LinearMap.proj k
  ∑ i : I, LinearMap.BilinForm.linMulLin (pr i.val.1 - pr i.val.2) (pr i.val.1 - pr i.val.2) -
    a • Φ.comp (diagonalLinearMap (Fin n) R R) (diagonalLinearMap (Fin n) R R)

/-- The form of the bosons of the Wakimoto realization of `gl_n`. -/
@[simp]
theorem glWakimotoForm_apply (y z : Fin n → R) : glWakimotoForm Φ a y z =
    ∑ i : I, (y i.val.1 - y i.val.2) * (z i.val.1 - z i.val.2) -
      a * Φ (diagonal y) (diagonal z) := by
  simp [glWakimotoForm, LinearMap.sum_apply, LinearMap.BilinForm.linMulLin_apply]

include hΦ in
/-- The form of the bosons is symmetric, as invariant forms on `gl_n` are. -/
theorem glWakimotoForm_isSymm : (glWakimotoForm Φ a).IsSymm :=
  ⟨fun y z ↦ by simp [glWakimotoForm_apply, hΦ.isSymm_matrix.eq (diagonal y), mul_comm]⟩

/-- The free field algebra of the Wakimoto realization of `gl_n` for the form `Φ` at the central
value `a`: the beta-gamma system of the entries above the diagonal, tensored with the Heisenberg
vertex algebra of `glWakimotoForm Φ a`. -/
def glWakimotoAlgebra [HasUniqueDiv R] : FormalVertexAxioms R
    (MvPolynomial (UpperUnitriangular.Index (Fin n) × (ℕ ⊕ ℕ)) R ⊗[R]
      HeisenbergFockSpace R (Fin n → R)) :=
  (BetaGamma.formalVertexAxioms (ι := I)).tensorProduct
    (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦ a))

/-- The Wakimoto free field algebra is the tensor product of the beta-gamma system with the
Heisenberg vertex algebra of `TauCeti.CurrentAlgebra.glWakimotoForm Φ a`. -/
theorem glWakimotoAlgebra_def [HasUniqueDiv R] :
    glWakimotoAlgebra Φ hΦ a = (BetaGamma.formalVertexAxioms (ι := I)).tensorProduct
      (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦ a)) :=
  (rfl)

/-- The vacuum of the Wakimoto free field algebra is `1 ⊗ 1`. -/
@[simp]
theorem glWakimotoAlgebra_vacuum [HasUniqueDiv R] :
    (glWakimotoAlgebra Φ hΦ a).vacuum = 1 ⊗ₜ 1 := by
  simp [glWakimotoAlgebra_def, FormalVertexAxioms.tensorProduct_vacuum]

/-- The translation of the Wakimoto free field algebra is the sum of the translations of the
beta-gamma system and of the Fock space. -/
@[simp]
theorem glWakimotoAlgebra_translation [HasUniqueDiv R] :
    (glWakimotoAlgebra Φ hΦ a).translation =
      (BetaGamma.translation (R := R) (ι := I)).toLinearMap.rTensor _ +
        (HeisenbergFockSpace.translation (R := R) (H := Fin n → R)).toLinearMap.lTensor _ := by
  simp [glWakimotoAlgebra_def, FormalVertexAxioms.tensorProduct_translation]

/-- **The Wakimoto currents of `gl_n`**: the linear map sending a matrix `x` to the state of its
vector field on the upper unitriangular matrices, of the correcting one-form, and of the diagonal
part of its correction, with values in the bosons. -/
def glWakimotoCurrent [HasUniqueDiv R] : Matrix (Fin n) (Fin n) R →ₗ[R]
    MvPolynomial (UpperUnitriangular.Index (Fin n) × (ℕ ⊕ ℕ)) R ⊗[R]
      HeisenbergFockSpace R (Fin n → R) :=
  (isTriangularFrame_upperUnitriangular R n).wakimotoCurrent
    (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦ a))
    ((SymmetricAlgebra.ι R (ℕ →₀ (Fin n → R)) ∘ₗ Finsupp.lsingle 0) ∘ₗ
      (comapLowerTriangularDiag R n).toLinearMap)
    (chart).correction
    (Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap) a ∘ₗ
    cotangentDualMatrixEquiv.symm.toLinearMap

/-- The Wakimoto current of a matrix `x` is the state of the vector field, the correcting one-form
and the correction of `x` on the big cell. -/
theorem glWakimotoCurrent_apply [HasUniqueDiv R] (x : Matrix (Fin n) (Fin n) R) :
    glWakimotoCurrent Φ hΦ a x = wakimotoState
      (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦ a))
      ((SymmetricAlgebra.ι R (ℕ →₀ (Fin n → R)) ∘ₗ Finsupp.lsingle 0) ∘ₗ
        (comapLowerTriangularDiag R n).toLinearMap)
      (((chart).vectorField (cotangentDualMatrixEquiv.symm x),
        (isTriangularFrame_upperUnitriangular R n).oneForm
          (a • Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap)
          (cotangentDualMatrixEquiv.symm x)),
        (chart).correction (cotangentDualMatrixEquiv.symm x)) :=
  (isTriangularFrame_upperUnitriangular R n).wakimotoCurrent_apply _ _ _ _ _ _

/-- **The Wakimoto currents of `gl_n` are affine currents** for the form `Φ` at the central
value `a`. -/
theorem isAffineCurrentMap_glWakimotoCurrent [HasUniqueDiv R] :
    IsAffineCurrentMap Φ a (glWakimotoAlgebra Φ hΦ a) (glWakimotoCurrent Φ hΦ a) := by
  have : IsLieAbelian (Fin n → R) :=
    ⟨fun x y ↦ by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩
  let e := cotangentDualMatrixLieEquiv R n
  have hj := (isAffineCurrentMap_ι_single_zero _ (glWakimotoForm_isSymm Φ hΦ a)).comp_lieHom
    (comapLowerTriangularDiag R n)
  have h := (chart).isAffineCurrentMap_wakimotoCurrent
    (Φ := Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap)
    (a := a) (isTriangularFrame_upperUnitriangular R n)
    (BialgHom.mapValue_mapValue_toConv_eq_one _ _ fun i ↦ by
      rw [AlgEquiv.symm_symm, UpperUnitriangular.coordinateHopfAlgebra_counit_X])
    (fun x hx ↦ correction_eq_zero hx) hj
    (fun x y z ↦ by
      have := congrArg (a * ·) (hΦ (e x) (e y) (e z))
      rw [← LieEquiv.map_lie, ← LieEquiv.map_lie] at this
      simpa [e] using this)
    ⟨fun x y ↦ by simpa using congrArg (a * ·) (hΦ.isSymm_matrix.eq _ _)⟩
    (fun x hx y hy ↦ mul_eq_zero_of_right a
      (comp_apply_eq_zero hΦ hx (strictUpperTriangular_le_upperTriangular hy)))
    fun x y ↦ by
      -- both forms depend only on the diagonal entries of lower triangular matrices
      have hd : Φ (cotangentDualMatrixEquiv x.val) (cotangentDualMatrixEquiv y.val) =
          Φ (diagonal (cotangentDualMatrixEquiv x.val).diag)
            (diagonal (cotangentDualMatrixEquiv y.val).diag) :=
        hΦ.apply_eq_apply_diagonal_of_mem_lowerTriangular
          (by simpa using (LieSubalgebra.mem_comap _ _).mp x.property)
          (by simpa using (LieSubalgebra.mem_comap _ _).mp y.property)
      rw [traceForm_quotient_eq_sum_of_mem_iff_mem_lowerTriangular e
        fun _ ↦ LieSubalgebra.mem_comap _ _]
      -- the sum in `glWakimotoForm` cancels the trace form, and `hd` identifies the rest
      simp [e, hd]
  have hE : (Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap).comp
      (e.symm.toLieHom : _ →ₗ[R] _)
      (e.symm.toLieHom : _ →ₗ[R] _) = Φ :=
    LinearMap.ext₂ fun x y ↦ by simp [e]
  have he : (e.symm.toLieHom : Matrix (Fin n) (Fin n) R →ₗ[R] _) =
      cotangentDualMatrixEquiv.symm.toLinearMap :=
    LinearMap.ext fun x ↦ by simp [e]
  have h' := h.comp_lieHom e.symm.toLieHom
  rw [hE, he] at h'
  rw [glWakimotoAlgebra_def, glWakimotoCurrent]
  exact h'

/-- **The Wakimoto current of a strictly upper triangular matrix** `x` needs no correction. It is
the lift of the left-invariant vector field `∑_{i < j} (g x)_{ij} ∂/∂g_{ij}` on the upper
unitriangular matrices `g`. -/
theorem glWakimotoCurrent_of_mem_strictUpperTriangular [HasUniqueDiv R]
    {x : Matrix (Fin n) (Fin n) R} (hx : x ∈ strictUpperTriangular R (Fin n)) :
    glWakimotoCurrent Φ hΦ a x = BetaGamma.derivationState (mkDerivation R fun i : I ↦
      ∑ k, x k i.val.2 • UpperUnitriangular.genericMatrix R (Fin n) i.val.1 k) ⊗ₜ[R] 1 := by
  have hx' : cotangentDualMatrixEquiv.symm x ∈ (strictUpperTriangular R (Fin n)).comap
      (cotangentDualMatrixLieEquiv R n).toLieHom := by simpa using hx
  obtain ⟨y, hy⟩ : cotangentDualMatrixEquiv.symm x ∈ LinearMap.range
      (Derivation.dualCotangentMap (UpperUnitriangular.coordinateMap R n).hom) := by
    rwa [← comap_strictUpperTriangular_toSubmodule_eq_range]
  have hxy (k j : Fin n) : x k j = if h : k < j then UpperUnitriangular.tangentCoordinates R (Fin n)
      (cotangentLinearEquiv (B := R) y) ⟨(k, j), h⟩ else 0 := by
    rw [← UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap,
      ← cotangentLinearEquiv_dualCotangentMap, hy, ← cotangentDualMatrixEquiv_apply,
      LinearEquiv.apply_symm_apply]
  rw [glWakimotoCurrent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (isTriangularFrame_upperUnitriangular R n).wakimotoCurrent_of_mem _ _ (fun z hz w hw ↦
      mul_eq_zero_of_right a (comp_apply_eq_zero hΦ hz
        (strictUpperTriangular_le_upperTriangular hw))) hx' (correction_eq_zero hx'),
    HeisenbergFockSpace.formalVertexAxioms_vacuum]
  congr 2
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  rw [mkDerivation_X, (isHomogeneousChart_upperUnitriangular R n).vectorField_mapValue, ← hy,
    (isHomogeneousChart_upperUnitriangular R n).vectorField_dualCotangentMap, conjAlgEquiv_apply,
    AlgEquiv.symm_symm, UpperUnitriangular.leftInvariantDerivation_X, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [_root_.map_smul, AlgEquiv.symm_apply_apply, hxy]

/-- **The Wakimoto current of a diagonal matrix** with entries `yᵢ` is the lift of the vector field
`∑_{i < j} (y_j - y_i) g_{ij} ∂/∂g_{ij}` on the upper unitriangular matrices `g`, plus the boson of
`y`. The correcting one-form vanishes. -/
theorem glWakimotoCurrent_diagonal [HasUniqueDiv R] (y : Fin n → R) :
    glWakimotoCurrent Φ hΦ a (diagonal y) =
      BetaGamma.derivationState (mkDerivation R fun i : I ↦
        (y i.val.2 - y i.val.1) • X i) ⊗ₜ[R] 1 +
      1 ⊗ₜ[R] SymmetricAlgebra.ι R (ℕ →₀ (Fin n → R)) (Finsupp.single 0 y) := by
  have hv : (chart).vectorField (cotangentDualMatrixEquiv.symm (diagonal y)) =
      mkDerivation R fun i : I ↦ (y i.val.2 - y i.val.1) • X i := by
    rw [(isHomogeneousChart_upperUnitriangular R n).vectorField_mapValue,
      vectorField_diagonal_eq]
    ext i
    simp
  -- the one-form vanishes, because its contractions with the fields of the frame do
  have hφ : (isTriangularFrame_upperUnitriangular R n).oneForm
      (a • Φ.comp cotangentDualMatrixEquiv.toLinearMap cotangentDualMatrixEquiv.toLinearMap)
      (cotangentDualMatrixEquiv.symm (diagonal y)) = 0 := by
    refine (isTriangularFrame_upperUnitriangular R n).ext_form fun z hz ↦ ?_
    obtain ⟨w, hw⟩ := (isTriangularFrame_upperUnitriangular R n).exists_weight
    have hΦz := comp_apply_eq_zero hΦ hz
      (y := cotangentDualMatrixEquiv.symm (diagonal y))
      (by simpa using (mem_upperTriangular_iff_blockTriangular.mp
        (diagonalCartan_le_upperTriangular (diagonal_mem_diagonalCartan y))))
    rw [(isTriangularFrame_upperUnitriangular R n).liftKaehlerDifferential_oneForm _ hz, hv,
      doubleContraction_eq_sum, map_zero, Finset.sum_eq_zero, zero_sub, neg_eq_zero]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hΦz, smul_zero, map_zero]
    · refine fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hij
      · rw [hw z hz j j le_rfl, zero_mul]
      · rw [mkDerivation_X, Derivation.map_smul, pderiv_X_of_ne hij, smul_zero, mul_zero]
  rw [glWakimotoCurrent_apply, wakimotoState_apply, hv, hφ, map_zero, add_zero,
    HeisenbergFockSpace.formalVertexAxioms_vacuum,
    (isHomogeneousChart_upperUnitriangular R n).correction_mapValue, correction_diagonal_eq]
  simp

variable [HasUniqueDiv R] [HasUniqueDiv (VacuumModule Φ hΦ hΦ.isSymm_matrix a)]

/-- **The Wakimoto homomorphism of `gl_n`**: the morphism of formal vertex algebras from the affine
vertex algebra of `gl_n`, for an invariant form `Φ` at the central value `a`, to the
tensor product of the beta-gamma system of the entries above the diagonal with the Heisenberg vertex
algebra of the diagonal matrices for the shifted level `glWakimotoForm Φ a`. It sends the generating
state `x₋₁|0⟩` to the Wakimoto current of `x`. Both `R` and the affine vertex algebra are assumed to
have torsion-free additive groups, which is automatic over a `ℚ`-algebra. -/
def glWakimotoHom :
    (vacuumFormalVertexAxioms Φ hΦ hΦ.isSymm_matrix a).Hom (glWakimotoAlgebra Φ hΦ a) :=
  vacuumVertexLift (isAffineCurrentMap_glWakimotoCurrent Φ hΦ a) hΦ hΦ.isSymm_matrix

/-- The Wakimoto homomorphism of `gl_n` sends `x₋₁|0⟩` to the Wakimoto current of `x`. -/
@[simp]
theorem glWakimotoHom_vacuumCurrentState (x : Matrix (Fin n) (Fin n) R) :
    glWakimotoHom Φ hΦ a (vacuumCurrentState Φ hΦ hΦ.isSymm_matrix a x) =
      glWakimotoCurrent Φ hΦ a x :=
  vacuumVertexLift_vacuumCurrentState _ x

end Wakimoto

end TauCeti.CurrentAlgebra
