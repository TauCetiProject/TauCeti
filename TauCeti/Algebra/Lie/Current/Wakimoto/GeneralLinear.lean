/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Tangent
public import TauCeti.Algebra.Lie.Current.Wakimoto.HomogeneousChart
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.RingTheory.Flat.HasUniqueDiv

/-!
# The Wakimoto homomorphism of `gl_n`

Let `Φ` be an invariant symmetric form on the Lie algebra `gl_n` of matrices over a commutative ring
`R` with torsion-free additive group, and let `a` be a central value, so that the level is
`κ = -a Φ`. Let `M` be the beta-gamma system of the pairs `i < j`, and let `π` be the Heisenberg
vertex algebra of the diagonal matrices for the form
`κ(y, z) + ∑_{i < j} (y_i - y_j) (z_i - z_j)` (`TauCeti.CurrentAlgebra.glWakimotoForm`), the
restriction of `κ` shifted by half the Killing form. We construct the **Wakimoto homomorphism**
`V_κ(gl_n) → M ⊗ π` (`TauCeti.CurrentAlgebra.glWakimotoHom`), for every `n` and every level.

The functions of the gamma variables are those of the group `N₊` of upper unitriangular matrices,
which is the big cell of the flag variety `B₋ \ GL_n` for the group `B₋` of lower triangular
matrices. The Lie algebra of `N₊` acts by the left-invariant derivations `∑_{i < j} (g x)_{ij}
∂/∂g_{ij}`. The coefficient of `∂/∂g_{ij}` involves only the entries `g_{ik}` with `k < j`, so these
fields form a triangular frame for the weight `j` of `g_{ij}`. The result is then the case of a
chart (`LieSubalgebra.IsHomogeneousChart.isAffineCurrentMap_wakimotoCurrent`), composed with the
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
* `TauCeti.CurrentAlgebra.glWakimotoCurrent_of_mem_strictUpperTriangular`: the currents of the
  strictly upper triangular matrices.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  Theorems 6.1.6 and 6.2.1.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial WithConv Matrix TauCeti.Bialgebra Derivation

namespace TauCeti.CurrentAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "𝔤" => Module.Dual R
  (Bialgebra.CotangentSpace R (GeneralLinear.coordinateHopfAlgebra R n))
local notation "𝔲" => Module.Dual R
  (Bialgebra.CotangentSpace R (UpperUnitriangular.coordinateHopfAlgebra R (Fin n)))
local notation "I" => UpperUnitriangular.Index (Fin n)

/-! ### The Lie algebra -/

/-- The Lie algebra of `GL_n`, as matrices. -/
private def matrixEquiv :
    Module.Dual R (Bialgebra.CotangentSpace R (GeneralLinear.coordinateHopfAlgebra R n)) ≃ₗ⁅R⁆
      Matrix (Fin n) (Fin n) R :=
  (cotangentDualLieEquiv (R := R) (H := GeneralLinear.coordinateHopfAlgebra R n)).trans
    (GeneralLinear.tangentLieEquivMatrix (R := R) (B := R) n)

private theorem matrixEquiv_apply (x : 𝔤) : matrixEquiv x =
    GeneralLinear.tangentMatrix n (cotangentLinearEquiv (B := R) x) := by
  rw [matrixEquiv, LieEquiv.trans_apply, cotangentDualLieEquiv_apply,
    GeneralLinear.tangentLieEquivMatrix_apply]

/-- The lower triangular matrices, as a subalgebra of the Lie algebra of `GL_n`. -/
private def borel (R : Type u) [CommRing R] (n : ℕ) : LieSubalgebra R
    (Module.Dual R (Bialgebra.CotangentSpace R (GeneralLinear.coordinateHopfAlgebra R n))) :=
  (lieSubalgebraOfSubalgebra R (Matrix (Fin n) (Fin n) R)
    (blockTriangularSubalgebra R R (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ))).comap
      (matrixEquiv (R := R) (n := n)).toLieHom

private theorem mem_borel_iff {x : 𝔤} : x ∈ borel R n ↔ (matrixEquiv x).IsLowerTriangular :=
  Iff.rfl

/-- The strictly upper triangular matrices, as a subalgebra of the Lie algebra of `GL_n`. -/
private def strictUpper (R : Type u) [CommRing R] (n : ℕ) : LieSubalgebra R
    (Module.Dual R (Bialgebra.CotangentSpace R (GeneralLinear.coordinateHopfAlgebra R n))) :=
  (strictUpperTriangular R (Fin n)).comap (matrixEquiv (R := R) (n := n)).toLieHom

private theorem mem_strictUpper_iff {x : 𝔤} :
    x ∈ strictUpper R n ↔ ∀ i j, j ≤ i → matrixEquiv x i j = 0 :=
  mem_strictUpperTriangular_iff

private theorem isCompl_strictUpper_borel :
    IsCompl (strictUpper R n).toSubmodule (borel R n).toSubmodule := by
  refine IsCompl.of_eq (le_bot_iff.mp fun x hx ↦ ?_) (top_le_iff.mp fun x _ ↦ ?_)
  · refine (Submodule.mem_bot R).mpr (matrixEquiv.injective (Matrix.ext fun i j ↦ ?_))
    rw [map_zero]
    rcases le_or_gt j i with h | h
    · exact mem_strictUpper_iff.mp hx.left i j h
    · exact mem_borel_iff.mp hx.right h
  · let y : Matrix (Fin n) (Fin n) R := .of fun i j ↦ if i < j then matrixEquiv x i j else 0
    refine Submodule.mem_sup.mpr ⟨matrixEquiv.symm y, ?_, matrixEquiv.symm (matrixEquiv x - y), ?_,
      by rw [← map_add, add_sub_cancel, LieEquiv.symm_apply_apply]⟩
    · exact mem_strictUpper_iff.mpr fun i j hij ↦ by simp [y, hij]
    · exact mem_borel_iff.mpr fun i j hij ↦ by
        simp [y, show i < j from hij]

/-! ### The chart -/

private instance : Module.Projective R
    (Bialgebra.CotangentSpace R (UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) :=
  have : Algebra.FormallySmooth R (UpperUnitriangular.coordinateHopfAlgebra R (Fin n)) :=
    .of_equiv (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n))
  inferInstance

/-- The inclusion of the upper unitriangular group, as a homomorphism of coordinate rings. -/
private abbrev incl (R : Type u) [CommRing R] (n : ℕ) :
    GeneralLinear.coordinateHopfAlgebra R n →ₐc[R]
      UpperUnitriangular.coordinateHopfAlgebra R (Fin n) :=
  (UpperUnitriangular.coordinateMap R n).hom

private theorem strictUpper_eq_range :
    (strictUpper R n).toSubmodule = LinearMap.range (dualCotangentMap (incl R n)) := by
  ext x
  rw [LieSubalgebra.mem_toSubmodule, mem_strictUpper_iff, LinearMap.mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨(cotangentLinearEquiv (B := R)).symm
      ((UpperUnitriangular.tangentCoordinatesEquiv R (Fin n)).symm
        fun ij ↦ matrixEquiv x ij.val.1 ij.val.2), matrixEquiv.injective ?_⟩
    refine (matrixEquiv_apply _).trans ?_
    rw [cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply]
    exact UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap_tangentCoordinatesEquiv_symm
      (fun i j hij ↦ hx i j (le_of_lt hij)) fun i ↦ hx i i le_rfl
  · rintro ⟨y, rfl⟩ i j hij
    rw [matrixEquiv_apply, cotangentLinearEquiv_dualCotangentMap,
      UpperUnitriangular.tangentMatrix_derivationComp_coordinateMap, dite_eq_right hij.not_gt]

private theorem isCompl_range :
    IsCompl (LinearMap.range (dualCotangentMap (incl R n))) (borel R n).toSubmodule :=
  strictUpper_eq_range (R := R) (n := n) ▸ isCompl_strictUpper_borel

private theorem injective_dualCotangentMap_incl :
    Function.Injective (dualCotangentMap (incl R n)) :=
  BialgHom.dualCotangentMap_injective_of_surjective _
    (UpperUnitriangular.coordinateMap_surjective R n)

/-- The coordinates of the upper unitriangular group given by the matrix entries. -/
private abbrev coord (R : Type u) [CommRing R] (n : ℕ) :
    UpperUnitriangular.coordinateHopfAlgebra R (Fin n) ≃ₐ[R] MvPolynomial
      (UpperUnitriangular.Index (Fin n)) R :=
  (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)).symm

/-- The big cell of the flag variety is a chart. -/
private theorem isChart (R : Type u) [CommRing R] (n : ℕ) :
    (borel R n).IsHomogeneousChart (toConv (incl R n : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
      UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) :=
  BialgHom.isHomogeneousChart_toConv _ injective_dualCotangentMap_incl isCompl_range

private theorem leftInvariantDerivation_X (y : 𝔲) (i : I) :
    (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n)).symm
      (leftInvariantDerivation (cotangentLinearEquiv (B := R) y)
        (UpperUnitriangular.coordinateHopfAlgebraAlgEquiv R (Fin n) (X i))) =
      ∑ k, matrixEquiv (dualCotangentMap (incl R n) y) k i.val.2 •
        UpperUnitriangular.genericMatrix R (Fin n) i.val.1 k := by
  rw [leftInvariantDerivation_apply, UpperUnitriangular.coordinateHopfAlgebra_comul_X, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.tensorComponent_tmul, _root_.map_smul, AlgEquiv.symm_apply_apply,
    matrixEquiv_apply, cotangentLinearEquiv_dualCotangentMap, GeneralLinear.tangentMatrix_apply,
    algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    UpperUnitriangular.coordinateMap_genericMatrix_apply]
  rfl

private theorem isTriangularFrame : IsTriangularFrame
    ((isChart R n).mapValue (coord R n)).vectorField (strictUpper R n) :=
  (isChart R n).isTriangularFrame_of_subgroup _ injective_dualCotangentMap_incl
    strictUpper_eq_range (fun i : I ↦ i.val.2) fun y i j hij ↦ by
      rw [AlgEquiv.symm_symm, leftInvariantDerivation_X, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Derivation.map_smul]
      rcases le_or_gt i.val.2 k with hk | hk
      · have h : dualCotangentMap (incl R n) y ∈ (strictUpper R n).toSubmodule :=
          strictUpper_eq_range (R := R) (n := n) ▸ LinearMap.mem_range_self _ y
        rw [mem_strictUpper_iff.mp h k i.val.2 hk, zero_smul]
      · have hne : j.val.2 ≠ k := fun h ↦ absurd hij (not_le.mpr (h ▸ hk))
        rcases lt_trichotomy i.val.1 k with h | h | h
        · rw [UpperUnitriangular.genericMatrix_apply_of_lt R _ h,
            pderiv_X_of_ne fun h' ↦ hne (by rw [← h']), smul_zero]
        · rw [h, UpperUnitriangular.genericMatrix_apply_diag, Derivation.map_one_eq_zero, smul_zero]
        · rw [UpperUnitriangular.genericMatrix_apply_eq_zero_of_gt R _ h, map_zero, smul_zero]

/-! ### The shift of the level -/

private theorem lie_lie_single_apply {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i j : Fin n) :
    ⁅A, ⁅B, single i j (1 : R)⁆⁆ i j = (A i i - A j j) * (B i i - B j j) := by
  have hmid (C D : Matrix (Fin n) (Fin n) R) :
      (C * single i j (1 : R) * D) i j = C i i * D j j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp
  simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, Matrix.sub_apply]
  have h1 := congrFun (hA.diag_mul hB) i
  have h2 := congrFun (hB.diag_mul hA) j
  simp only [Matrix.diag_apply, Pi.mul_apply] at h1 h2
  rw [← Matrix.mul_assoc, mul_single_apply_same, ← Matrix.mul_assoc, hmid, hmid, Matrix.mul_assoc,
    single_mul_apply_same, h1, h2]
  ring

private theorem traceForm_borel (x y : borel R n) :
    LieModule.traceForm R (borel R n) (𝔤 ⧸ (borel R n).toLieSubmodule) x y =
      ∑ i : I, (matrixEquiv (x : 𝔤) i.val.1 i.val.1 - matrixEquiv (x : 𝔤) i.val.2 i.val.2) *
        (matrixEquiv (y : 𝔤) i.val.1 i.val.1 - matrixEquiv (y : 𝔤) i.val.2 i.val.2) := by
  let f : 𝔤 →ₗ[R] I → R := LinearMap.pi fun i ↦
    Matrix.entryLinearMap R R i.val.1 i.val.2 ∘ₗ (matrixEquiv (R := R) (n := n)).toLinearEquiv
  have hf (v : 𝔤) (i : I) : f v i = matrixEquiv v i.val.1 i.val.2 := rfl
  have hker : (borel R n).toSubmodule = LinearMap.ker f := by
    ext v
    rw [LieSubalgebra.mem_toSubmodule, mem_borel_iff, LinearMap.mem_ker, funext_iff]
    exact ⟨fun h i ↦ h i.property, fun h i j hij ↦ h ⟨(i, j), hij⟩⟩
  have hsingle (i : I) : f (matrixEquiv.symm (single i.val.1 i.val.2 1)) = Pi.single i 1 := by
    ext k
    rw [hf, LieEquiv.apply_symm_apply, Matrix.single_apply, Pi.single_apply]
    exact if_congr ⟨fun h ↦ Subtype.ext (Prod.ext h.1.symm h.2.symm), by rintro rfl; simp⟩ rfl rfl
  have hsurj : Function.Surjective f := fun u ↦
    ⟨matrixEquiv.symm (.of fun i j ↦ if h : i < j then u ⟨(i, j), h⟩ else 0), funext fun i ↦ by
      rw [hf, LieEquiv.apply_symm_apply, Matrix.of_apply, dite_eq_left i.property]⟩
  let q : (𝔤 ⧸ (borel R n).toLieSubmodule) ≃ₗ[R] I → R :=
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hsurj
  have hq (v : 𝔤) : q (LieSubmodule.Quotient.mk v) = f v := rfl
  have hqs (i : I) : (Module.Basis.ofEquivFun q) i =
      LieSubmodule.Quotient.mk (matrixEquiv.symm (single i.val.1 i.val.2 1)) :=
    q.injective <| by rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply, hq, hsingle]
  rw [LieModule.traceForm_apply_apply,
    LinearMap.trace_eq_matrix_trace R (Module.Basis.ofEquivFun q), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hqs, Module.Basis.ofEquivFun_repr_apply]
  -- the action on the quotient is the bracket of representatives
  refine Eq.trans
    (b := f ⁅(x : 𝔤), ⁅(y : 𝔤), matrixEquiv.symm (single i.val.1 i.val.2 1)⁆⁆ i) rfl ?_
  rw [hf, LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.apply_symm_apply]
  exact lie_lie_single_apply (mem_borel_iff.mp x.property) (mem_borel_iff.mp y.property) _ _

/-! ### Invariant forms -/

section InvariantForm

variable [HasUniqueDiv R] {Φ : LinearMap.BilinForm R (Matrix (Fin n) (Fin n) R)}

/-- An invariant form pairs only matrix units of opposite heights. -/
private theorem apply_single_single_eq_zero (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R))
    {i j k l : Fin n} (h : (i : ℤ) + k ≠ j + l) (r s : R) :
    Φ (single i j r) (single k l s) = 0 := by
  let D : Matrix (Fin n) (Fin n) R := diagonal fun i ↦ ((i : ℤ) : R)
  have hD (i j : Fin n) (r : R) : ⁅D, single i j r⁆ = ((i : ℤ) - j) • single i j r := by
    ext a b
    simp only [D, LieRing.of_associative_ring_bracket, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, single_apply, zsmul_eq_mul]
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      push_cast
      ring
    · simp
  have h1 := hΦ D (single i j r) (single k l s)
  rw [hD, hD, map_zsmul, map_zsmul, LinearMap.smul_apply, ← add_eq_zero_iff_eq_neg,
    ← add_smul] at h1
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega)).mp h1

/-- An invariant form depends only on the entries whose heights add up to zero. -/
private theorem apply_eq_apply_of_forall (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R))
    {x y x' y' : Matrix (Fin n) (Fin n) R}
    (h : ∀ i j k l : Fin n, (i : ℤ) + k = j + l →
      Φ (single i j (x i j)) (single k l (y k l)) = Φ (single i j (x' i j)) (single k l (y' k l))) :
    Φ x y = Φ x' y' := by
  have key (x y : Matrix (Fin n) (Fin n) R) : Φ x y =
      ∑ i, ∑ j, ∑ k, ∑ l, Φ (single i j (x i j)) (single k l (y k l)) := by
    conv_lhs => rw [matrix_eq_sum_single x]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [matrix_eq_sum_single y]
    simp only [map_sum]
  rw [key, key]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
    fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hh : (i : ℤ) + k = j + l
  · exact h i j k l hh
  · rw [apply_single_single_eq_zero hΦ hh, apply_single_single_eq_zero hΦ hh]

private theorem apply_eq_zero_of_mem_strictUpperTriangular
    (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R)) {x y : Matrix (Fin n) (Fin n) R}
    (hx : x ∈ strictUpperTriangular R (Fin n)) (hy : y ∈ strictUpperTriangular R (Fin n)) :
    Φ x y = 0 := by
  rw [mem_strictUpperTriangular_iff] at hx hy
  rw [← LinearMap.map_zero (Φ 0)]
  refine apply_eq_apply_of_forall hΦ fun i j k l h ↦ ?_
  rcases le_or_gt j i with hij | hij
  · simp [hx i j hij]
  · simp [hy k l (by omega)]

private theorem apply_eq_apply_diagonal (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R))
    {x y : Matrix (Fin n) (Fin n) R} (hx : x.IsLowerTriangular)
    (hy : y.IsLowerTriangular) : Φ x y = Φ (diagonal x.diag) (diagonal y.diag) := by
  refine apply_eq_apply_of_forall hΦ fun i j k l h ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hx (show i < j from hij), hij.ne]
  · obtain rfl : k = l := by omega
    simp
  · simp [hy (show k < l by omega), (show k < l by omega).ne]

end InvariantForm

/-! ### The Wakimoto homomorphism -/

section Wakimoto

variable (Φ : LinearMap.BilinForm R (Matrix (Fin n) (Fin n) R))
  (hΦ : Φ.lieInvariant (Matrix (Fin n) (Fin n) R)) (hΦs : Φ.IsSymm) (a : R)

/-- The form of the bosons of the Wakimoto realization of `gl_n` at the level `κ = -a Φ`, on the
space `R^n` of diagonal matrices: `κ(y, z) + ∑_{i < j} (y_i - y_j) (z_i - z_j)`. The sum is half the
Killing form, so that this is the restriction of `κ` shifted by the critical level. -/
def glWakimotoForm : LinearMap.BilinForm R (Fin n → R) :=
  let pr (k : Fin n) : (Fin n → R) →ₗ[R] R := LinearMap.proj k
  ∑ i : I, LinearMap.BilinForm.linMulLin (pr i.val.1 - pr i.val.2) (pr i.val.1 - pr i.val.2) -
    a • Φ.comp (diagonalLinearMap (Fin n) R R) (diagonalLinearMap (Fin n) R R)

/-- The form of the bosons of the Wakimoto realization of `gl_n`. -/
theorem glWakimotoForm_apply (y z : Fin n → R) : glWakimotoForm Φ a y z =
    ∑ i : I, (y i.val.1 - y i.val.2) * (z i.val.1 - z i.val.2) -
      a * Φ (diagonal y) (diagonal z) := by
  simp [glWakimotoForm, LinearMap.sum_apply, LinearMap.BilinForm.linMulLin_apply]

include hΦs in
/-- The form of the bosons is symmetric if `Φ` is. -/
theorem glWakimotoForm_isSymm : (glWakimotoForm Φ a).IsSymm :=
  ⟨fun y z ↦ by simp [glWakimotoForm_apply, hΦs.eq (diagonal y), mul_comm]⟩

/-- The diagonal part of a lower triangular matrix, a homomorphism to the abelian Lie algebra
`R^n`. -/
private def borelDiag : borel R n →ₗ⁅R⁆ Fin n → R where
  toLinearMap := Matrix.diagLinearMap (Fin n) R R ∘ₗ
    (matrixEquiv (R := R) (n := n)).toLinearEquiv.toLinearMap ∘ₗ (borel R n).toSubmodule.subtype
  map_lie' {x y} := by
    have hx := mem_borel_iff.mp x.property
    have hy := mem_borel_iff.mp y.property
    refine Eq.trans (b := (matrixEquiv ⁅(x : 𝔤), (y : 𝔤)⁆).diag) rfl ?_
    rw [LieEquiv.map_lie, LieRing.of_associative_ring_bracket, diag_sub, hx.diag_mul hy,
      hy.diag_mul hx]
    rfl

private theorem borelDiag_apply (x : borel R n) : borelDiag x = (matrixEquiv (x : 𝔤)).diag := rfl

/-- The free field algebra of the Wakimoto realization of `gl_n` for the form `Φ` at the central
value `a`: the beta-gamma system of the entries above the diagonal, tensored with the Heisenberg
vertex algebra of `glWakimotoForm Φ a`. -/
abbrev glWakimotoAlgebra [HasUniqueDiv R] : FormalVertexAxioms R
    (MvPolynomial (UpperUnitriangular.Index (Fin n) × (ℕ ⊕ ℕ)) R ⊗[R]
      HeisenbergFockSpace R (Fin n → R)) :=
  (BetaGamma.formalVertexAxioms (ι := I)).tensorProduct
    (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦs a))

/-- **The Wakimoto currents of `gl_n`**: the linear map sending a matrix `x` to the state of its
vector field on the upper unitriangular matrices, of the correcting one-form, and of the diagonal
part of its correction, with values in the bosons. -/
def glWakimotoCurrent [HasUniqueDiv R] : Matrix (Fin n) (Fin n) R →ₗ[R]
    MvPolynomial (UpperUnitriangular.Index (Fin n) × (ℕ ⊕ ℕ)) R ⊗[R]
      HeisenbergFockSpace R (Fin n → R) :=
  isTriangularFrame.wakimotoCurrent
    (HeisenbergFockSpace.formalVertexAxioms _ (glWakimotoForm_isSymm Φ hΦs a))
    ((SymmetricAlgebra.ι R (ℕ →₀ (Fin n → R)) ∘ₗ Finsupp.lsingle 0) ∘ₗ borelDiag.toLinearMap)
    ((isChart R n).mapValue (coord R n)).correction
    (Φ.comp matrixEquiv.toLinearEquiv.toLinearMap matrixEquiv.toLinearEquiv.toLinearMap) a ∘ₗ
      (matrixEquiv (R := R) (n := n)).symm.toLinearEquiv.toLinearMap

include hΦ in
/-- **The Wakimoto currents of `gl_n` are affine currents** for the form `Φ` at the central
value `a`. -/
theorem isAffineCurrentMap_glWakimotoCurrent [HasUniqueDiv R] :
    IsAffineCurrentMap Φ a (glWakimotoAlgebra Φ hΦs a) (glWakimotoCurrent Φ hΦs a) := by
  have : IsLieAbelian (Fin n → R) := ⟨fun x y ↦ funext fun i ↦ sub_eq_zero.mpr (mul_comm _ _)⟩
  let E := (matrixEquiv (R := R) (n := n)).toLinearEquiv.toLinearMap
  have hj := (isAffineCurrentMap_ι_single_zero _ (glWakimotoForm_isSymm Φ hΦs a)).comp_lieHom
    (borelDiag (R := R) (n := n))
  have h := ((isChart R n).mapValue (coord R n)).isAffineCurrentMap_wakimotoCurrent
    (Φ := Φ.comp E E) (a := a) isTriangularFrame isCompl_strictUpper_borel
    (LieSubalgebra.IsHomogeneousChart.mapValue_mapValue_eq_one_of_subgroup _ _ fun i ↦ by
      rw [AlgEquiv.symm_symm, UpperUnitriangular.coordinateHopfAlgebra_counit_X])
    (fun x hx ↦ (isChart R n).correction_eq_zero_of_subgroup _ strictUpper_eq_range hx) hj
    (fun x y z ↦ by
      have := congrArg (a * ·) (hΦ (matrixEquiv x) (matrixEquiv y) (matrixEquiv z))
      rwa [← LieEquiv.map_lie, ← LieEquiv.map_lie, mul_neg] at this)
    ⟨fun x y ↦ congrArg (a * ·) (hΦs.eq _ _)⟩
    (fun x hx y hy ↦ mul_eq_zero_of_right a (apply_eq_zero_of_mem_strictUpperTriangular hΦ hx hy))
    fun x y ↦ by
      have hd : Φ.comp E E (x : 𝔤) (y : 𝔤) = _ :=
        apply_eq_apply_diagonal hΦ (mem_borel_iff.mp x.property) (mem_borel_iff.mp y.property)
      rw [hd, traceForm_borel, one_mul]
      refine (congrArg Neg.neg (glWakimotoForm_apply Φ a (borelDiag x) (borelDiag y))).trans ?_
      rw [neg_sub]
      rfl
  have hE : (Φ.comp E E).comp ((matrixEquiv (R := R) (n := n)).symm.toLieHom : _ →ₗ[R] _)
      ((matrixEquiv (R := R) (n := n)).symm.toLieHom : _ →ₗ[R] _) = Φ :=
    LinearMap.ext₂ fun x y ↦ by simp [E]
  have h' := h.comp_lieHom (matrixEquiv (R := R) (n := n)).symm.toLieHom
  rw [hE] at h'
  exact h'

include hΦ in
/-- **The Wakimoto current of a strictly upper triangular matrix** `x` needs no correction. It is
the lift of the left-invariant vector field `∑_{i < j} (g x)_{ij} ∂/∂g_{ij}` on the upper
unitriangular matrices `g`. -/
theorem glWakimotoCurrent_of_mem_strictUpperTriangular [HasUniqueDiv R]
    {x : Matrix (Fin n) (Fin n) R} (hx : x ∈ strictUpperTriangular R (Fin n)) :
    glWakimotoCurrent Φ hΦs a x = BetaGamma.derivationState (mkDerivation R fun i : I ↦
      ∑ k, x k i.val.2 • UpperUnitriangular.genericMatrix R (Fin n) i.val.1 k) ⊗ₜ[R] 1 := by
  have hx' : matrixEquiv.symm x ∈ strictUpper R n :=
    mem_strictUpper_iff.mpr (by rwa [LieEquiv.apply_symm_apply, ← mem_strictUpperTriangular_iff])
  obtain ⟨y, hy⟩ : matrixEquiv.symm x ∈ LinearMap.range (dualCotangentMap (incl R n)) :=
    strictUpper_eq_range (R := R) (n := n) ▸ hx'
  refine (isTriangularFrame.wakimotoCurrent_of_mem _ _ (fun z hz w hw ↦ mul_eq_zero_of_right a
    (apply_eq_zero_of_mem_strictUpperTriangular hΦ hz hw)) hx'
      ((isChart R n).correction_eq_zero_of_subgroup _ strictUpper_eq_range hx')).trans ?_
  rw [HeisenbergFockSpace.formalVertexAxioms_vacuum]
  congr 2
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  rw [mkDerivation_X, (isChart R n).vectorField_mapValue, ← hy,
    LieSubalgebra.IsHomogeneousChart.vectorField_dualCotangentMap, conjAlgEquiv_apply,
    AlgEquiv.symm_symm, leftInvariantDerivation_X, hy, LieEquiv.apply_symm_apply]

variable [HasUniqueDiv R] [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

/-- **The Wakimoto homomorphism of `gl_n`**: the morphism of formal vertex algebras from the affine
vertex algebra of `gl_n`, for an invariant symmetric form `Φ` at the central value `a`, to the
tensor product of the beta-gamma system of the entries above the diagonal with the Heisenberg vertex
algebra of the diagonal matrices for the shifted level `glWakimotoForm Φ a`. It sends the generating
state `x₋₁|0⟩` to the Wakimoto current of `x`. -/
def glWakimotoHom :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).Hom (glWakimotoAlgebra Φ hΦs a) :=
  vacuumVertexLift (isAffineCurrentMap_glWakimotoCurrent Φ hΦ hΦs a) hΦ hΦs

/-- The Wakimoto homomorphism of `gl_n` sends `x₋₁|0⟩` to the Wakimoto current of `x`. -/
@[simp]
theorem glWakimotoHom_vacuumCurrentState (x : Matrix (Fin n) (Fin n) R) :
    glWakimotoHom Φ hΦ hΦs a (vacuumCurrentState Φ hΦ hΦs a x) = glWakimotoCurrent Φ hΦs a x :=
  vacuumVertexLift_vacuumCurrentState _ x

end Wakimoto

end TauCeti.CurrentAlgebra
