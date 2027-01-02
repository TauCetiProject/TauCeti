/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.CoordinateRealification
public import TauCeti.LinearAlgebra.Complex.Orientation.Basic

/-!
# Real Euclidean coordinates of complex Euclidean space

`TauCeti.complexEuclideanRealLinearIsometryEquiv` identifies complex Euclidean space, regarded
as a real inner product space, with real Euclidean space of twice the dimension. Each real part
is immediately followed by its imaginary part, including in dimension zero.

The construction uses Mathlib's `Pi.orthonormalBasis` and `Complex.orthonormalBasisOneI`
together with the norm-preserving reindexing `LinearIsometryEquiv.piLpCongrLeft`. Because this
basis ordering agrees with `Module.Basis.complexToReal` reindexed by
`TauCeti.complexRealIndexEquiv`, the coordinate equivalence carries the canonical real orientation
`TauCeti.complexOrientation` of `EuclideanSpace ℂ (Fin n)` to the standard orientation of
`EuclideanSpace ℝ (Fin (2 * n))`
(`TauCeti.map_complexEuclideanRealLinearIsometryEquiv_complexOrientation`). The resulting isometry
can transport real manifold models and orientations without changing their chart carriers.

`TauCeti.complexEuclideanEquivRealProd` keeps the real and imaginary parts in separate blocks.
For any index type `ι`, the map `z ↦ (Re z, Im z)` is a continuous real-linear equivalence
from `EuclideanSpace ℂ ι` to `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` in the product topology.
When `ι` is finite, its inverse `(x, y) ↦ x + i y` carries the sum of the real inner products to
`Re ⟪·, ·⟫_ℂ` (`TauCeti.real_inner_complexEuclideanEquivRealProd_symm`), and in particular
`‖x‖² + ‖y‖²` to `‖x + i y‖²` (`TauCeti.norm_complexEuclideanEquivRealProd_symm_sq`).
The complex coordinates `x i + y i * I` are the continuous real-linear maps
`TauCeti.complexCoordCLM i`, which together determine the topology of the product
(`TauCeti.isInducing_complexCoordCLM`).

In dimension two, `TauCeti.euclideanULiftComplexEquiv` reads the Euclidean plane
`EuclideanSpace ℝ (ULift (Fin 2))` as `ℂ` through `x ↦ x₀ + x₁ i`, sending the standard basis to
the basis `(1, i)`; its inverse has coordinates the real and imaginary parts.

Its components and the embedding `x ↦ x + i 0` are also available separately, as the continuous
real-linear maps `EuclideanSpace.reCLM`, `EuclideanSpace.imCLM : EuclideanSpace ℂ ι →L[ℝ]
EuclideanSpace ℝ ι` and `EuclideanSpace.ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι`,
each of operator norm at most `1` when `ι` is finite. They pass real operators on spaces of
`ℝⁿ`-valued functions to complex ones. Dually, the real inner product with the basis vector
`single i c` is `Re (conj(zᵢ) c)` (`EuclideanSpace.real_inner_single_right`); for `c = 1` and
`c = i` these are the real and imaginary parts of the `i`-th coordinate, which combine to
`conj(zᵢ)` (`EuclideanSpace.real_inner_single_one_sub_I_mul`).
-/

public section

namespace TauCeti

/-- The standard real coordinates of complex Euclidean space, preserving the Euclidean norm.
Each real part is immediately followed by the corresponding imaginary part. -/
noncomputable def complexEuclideanRealLinearIsometryEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (Pi.orthonormalBasis (fun _ : Fin n ↦ Complex.orthonormalBasisOneI)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans (complexRealIndexEquiv n)))

/-- The coordinates are read through the real basis `(1, I)` of `ℂ`. At an interleaved index,
`simp` uses this formula before the general quotient and remainder formula. -/
@[simp↓ high]
theorem complexEuclideanRealLinearIsometryEquiv_apply_complexRealIndexEquiv {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) (a : Fin 2) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, a)) =
      Complex.basisOneI.repr (v j) a := by
  simp only [complexEuclideanRealLinearIsometryEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply]
  simpa only [WithLp.toLp_ofLp, Complex.orthonormalBasisOneI_repr_apply,
    Complex.coe_basisOneI_repr] using
    (Pi.orthonormalBasis_repr (fun _ : Fin n ↦ Complex.orthonormalBasisOneI) v.ofLp ⟨j, a⟩)

/-- The coordinate at index `k` is the real or imaginary part selected by its remainder modulo
`2`, of the complex coordinate selected by its quotient by `2`. -/
@[simp↓]
theorem complexEuclideanRealLinearIsometryEquiv_apply {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (k : Fin (2 * n)) :
    complexEuclideanRealLinearIsometryEquiv n v k =
      ![(v (Fin.cast (Nat.mul_comm 2 n) k).divNat).re,
        (v (Fin.cast (Nat.mul_comm 2 n) k).divNat).im]
        (Fin.cast (Nat.mul_comm 2 n) k).modNat := by
  have hk : complexRealIndexEquiv n
      ((Fin.cast (Nat.mul_comm 2 n) k).divNat, (Fin.cast (Nat.mul_comm 2 n) k).modNat) = k := by
    rw [complexRealIndexEquiv_apply, ← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply,
      Fin.cast_cast, Fin.cast_eq_self]
  conv_lhs => rw [← hk]
  rw [complexEuclideanRealLinearIsometryEquiv_apply_complexRealIndexEquiv]
  simp

/-- The even coordinates are the real parts. -/
theorem complexEuclideanRealLinearIsometryEquiv_apply_re {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, 0)) = (v j).re := by
  simp

/-- The odd coordinates are the imaginary parts. -/
theorem complexEuclideanRealLinearIsometryEquiv_apply_im {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    complexEuclideanRealLinearIsometryEquiv n v (complexRealIndexEquiv n (j, 1)) = (v j).im := by
  simp

/-- After dropping the Euclidean norm wrappers, the interleaved isometry agrees with the
coordinate equivalence on plain functions. -/
theorem ofLp_complexEuclideanRealLinearIsometryEquiv {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) :
    WithLp.ofLp (complexEuclideanRealLinearIsometryEquiv n v) =
      complexPiEquivRealPi n (WithLp.ofLp v) := by
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv n).surjective j
  rw [complexPiEquivRealPi_apply_complexRealIndexEquiv]
  simpa only [Complex.coe_basisOneI_repr] using
    complexEuclideanRealLinearIsometryEquiv_apply_complexRealIndexEquiv v i k

/-- The inverse reconstructs each complex coordinate from its real and imaginary parts. -/
@[simp↓]
theorem complexEuclideanRealLinearIsometryEquiv_symm_apply {n : ℕ}
    (v : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    (complexEuclideanRealLinearIsometryEquiv n).symm v j =
      (v (complexRealIndexEquiv n (j, 0)) : ℂ) +
        v (complexRealIndexEquiv n (j, 1)) * Complex.I := by
  obtain ⟨z, rfl⟩ := (complexEuclideanRealLinearIsometryEquiv n).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply, complexEuclideanRealLinearIsometryEquiv_apply_re,
    complexEuclideanRealLinearIsometryEquiv_apply_im, Complex.re_add_im]

/-- Under `complexEuclideanRealLinearIsometryEquiv n`, the real basis `(e₀, I • e₀, e₁, I • e₁, …)`
underlying the standard complex basis of `EuclideanSpace ℂ (Fin n)` maps to the standard real basis
of `EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem basis_map_complexEuclideanRealLinearIsometryEquiv (n : ℕ) :
    (((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.complexToReal).reindex
      (complexRealIndexEquiv n)).map (complexEuclideanRealLinearIsometryEquiv n).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis := by
  refine Module.Basis.eq_of_apply_eq fun k ↦ ?_
  obtain ⟨⟨j, a⟩, rfl⟩ := (complexRealIndexEquiv n).surjective k
  ext m
  obtain ⟨⟨j', a'⟩, rfl⟩ := (complexRealIndexEquiv n).surjective m
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, Module.Basis.complexToReal_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, (complexRealIndexEquiv n).injective.eq_iff, Prod.mk.injEq]
  rw [complexEuclideanRealLinearIsometryEquiv_apply_complexRealIndexEquiv]
  by_cases hj : j' = j
  · subst hj
    fin_cases a <;> fin_cases a' <;> simp
  · simp [hj]

/-- After reindexing the canonical real orientation of `EuclideanSpace ℂ (Fin n)` to `Fin (2 * n)`,
`complexEuclideanRealLinearIsometryEquiv n` maps it directly to the standard orientation of
`EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem map_complexEuclideanRealLinearIsometryEquiv_reindex_complexOrientation (n : ℕ) :
    Orientation.map _ (complexEuclideanRealLinearIsometryEquiv n).toLinearEquiv
        (Orientation.reindex ℝ _ (finCongr (by rw [finrank_euclideanSpace_fin]))
          (complexOrientation (EuclideanSpace ℂ (Fin n)))) =
      (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.orientation := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.complexOrientation_eq_reindex
        finrank_euclideanSpace_fin.symm,
    ← Module.Basis.orientation_reindex, ← Module.Basis.orientation_map,
    basis_map_complexEuclideanRealLinearIsometryEquiv n]

/-- `complexEuclideanRealLinearIsometryEquiv n` carries the canonical real orientation of
`EuclideanSpace ℂ (Fin n)` to the standard orientation of `EuclideanSpace ℝ (Fin (2 * n))`, up to
the index cast from `finrank ℂ (EuclideanSpace ℂ (Fin n)) = n`. -/
@[simp]
theorem map_complexEuclideanRealLinearIsometryEquiv_complexOrientation (n : ℕ) :
    Orientation.map _ (complexEuclideanRealLinearIsometryEquiv n).toLinearEquiv
        (complexOrientation (EuclideanSpace ℂ (Fin n))) =
      Orientation.reindex ℝ _ (finCongr (by rw [finrank_euclideanSpace_fin]))
        (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.orientation := by
  rw [← map_complexEuclideanRealLinearIsometryEquiv_reindex_complexOrientation n,
    Orientation.map_reindex]
  exact ((Orientation.reindex ℝ _
    (finCongr (by rw [finrank_euclideanSpace_fin]))).symm_apply_apply _).symm

/-! ### Real and imaginary parts -/

section RealProd

open scoped InnerProductSpace

variable (ι : Type*)

/-- The real and imaginary parts `z ↦ (Re z, Im z)` of complex Euclidean space, as a continuous
real-linear equivalence with the doubled real Euclidean space. Its inverse is the identification
`(x, y) ↦ x + i y`. -/
def complexEuclideanEquivRealProd :
    EuclideanSpace ℂ ι ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι where
  toFun z := (WithLp.toLp 2 fun i ↦ (z i).re, WithLp.toLp 2 fun i ↦ (z i).im)
  map_add' z w := by ext <;> simp
  map_smul' c z := by ext <;> simp
  invFun p := WithLp.toLp 2 fun i ↦ (p.1 i : ℂ) + p.2 i * Complex.I
  left_inv z := by ext i; apply Complex.ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {ι}

/-- The first component of `TauCeti.complexEuclideanEquivRealProd` is the real part. -/
@[simp]
theorem complexEuclideanEquivRealProd_apply_fst (z : EuclideanSpace ℂ ι) (i : ι) :
    (complexEuclideanEquivRealProd ι z).1 i = (z i).re :=
  (rfl)

/-- The second component of `TauCeti.complexEuclideanEquivRealProd` is the imaginary part. -/
@[simp]
theorem complexEuclideanEquivRealProd_apply_snd (z : EuclideanSpace ℂ ι) (i : ι) :
    (complexEuclideanEquivRealProd ι z).2 i = (z i).im :=
  (rfl)

/-- The inverse of `TauCeti.complexEuclideanEquivRealProd` is `(x, y) ↦ x + i y`. -/
@[simp]
theorem complexEuclideanEquivRealProd_symm_apply
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    (complexEuclideanEquivRealProd ι).symm p i = p.1 i + p.2 i * Complex.I :=
  (rfl)

/-- The complex coordinate `q i + p i * I` of a pair `(q, p)` of real vectors, bundled as a
continuous real-linear map. -/
noncomputable def complexCoordCLM (i : ι) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp
    (complexEuclideanEquivRealProd ι).symm.toContinuousLinearMap

/-- Applying `complexCoordCLM i` reads coordinate `i` of the reconstructed complex vector. -/
@[simp]
theorem complexCoordCLM_apply (i : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexCoordCLM i x = (complexEuclideanEquivRealProd ι).symm x i := by
  simp [complexCoordCLM]

/-- The complex coordinates determine the topology of the doubled real Euclidean space. -/
theorem isInducing_complexCoordCLM :
    Topology.IsInducing
      fun (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) ↦ complexCoordCLM j x := by
  have h : (fun (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) ↦ complexCoordCLM j x) =
      PiLp.homeomorph 2 (fun _ : ι ↦ ℂ) ∘ (complexEuclideanEquivRealProd ι).symm.toHomeomorph := by
    funext x j
    rw [complexCoordCLM_apply, Function.comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      ← Homeomorph.coe_toEquiv, PiLp.toEquiv_homeomorph, WithLp.equiv_apply]
  rw [h]
  exact (PiLp.homeomorph 2 _).isInducing.comp
    (complexEuclideanEquivRealProd ι).symm.toHomeomorph.isInducing

section Fintype

variable [Fintype ι]

/-- The identification `(x, y) ↦ x + i y` carries the sum of the real inner products of the two
factors to the real inner product `Re ⟪·, ·⟫_ℂ`. -/
theorem real_inner_complexEuclideanEquivRealProd_symm
    (u w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ⟪(complexEuclideanEquivRealProd ι).symm u, (complexEuclideanEquivRealProd ι).symm w⟫_ℝ =
      ⟪u.1, w.1⟫_ℝ + ⟪u.2, w.2⟫_ℝ := by
  simp only [PiLp.inner_apply, complexEuclideanEquivRealProd_symm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.inner, Complex.mul_re]

/-- The identification `(x, y) ↦ x + i y` carries `‖x‖² + ‖y‖²` to `‖x + i y‖²`. -/
theorem norm_complexEuclideanEquivRealProd_symm_sq (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖(complexEuclideanEquivRealProd ι).symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_complexEuclideanEquivRealProd_symm,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end Fintype

end RealProd

/-! ### The Euclidean plane as `ℂ` -/

section Plane

/-- The Euclidean norm of a real pair is the modulus of the complex number with these
coordinates. -/
theorem norm_toLp_two_fin_two (b : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 b‖ = ‖(b 0 : ℂ) + b 1 * Complex.I‖ := by
  rw [← Complex.orthonormalBasisOneI.repr.symm.norm_map]
  simp


universe w

open Module

/-- The Euclidean plane `EuclideanSpace ℝ (ULift (Fin 2))` read as `ℂ`, through `x ↦ x₀ + x₁ i`:
the linear equivalence sending the standard basis to the basis `(1, i)` of `ℂ`. -/
noncomputable def euclideanULiftComplexEquiv :
    EuclideanSpace ℝ (ULift.{w} (Fin 2)) ≃L[ℝ] ℂ :=
  (((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift).toBasis.equiv
    Complex.basisOneI (Equiv.refl _)).toContinuousLinearEquiv

/-- Reading `ℂ` back as the Euclidean plane carries the basis `(1, i)` to the standard basis. -/
lemma basisOneI_map_euclideanULiftComplexEquiv_symm :
    Complex.basisOneI.map euclideanULiftComplexEquiv.{w}.symm.toLinearEquiv =
      ((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift).toBasis := by
  -- `Basis.equiv_symm` and `Basis.map_equiv`: the map of a basis along `Basis.equiv`.
  simp [euclideanULiftComplexEquiv]

/-- The Euclidean plane read as `ℂ` sends `x` to `x₀ + x₁ i`. -/
@[simp]
lemma euclideanULiftComplexEquiv_apply (x : EuclideanSpace ℝ (ULift.{w} (Fin 2))) :
    euclideanULiftComplexEquiv x = x ⟨0⟩ + x ⟨1⟩ * Complex.I := by
  set b := ((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift).toBasis
  have hb (i : Fin 2) : euclideanULiftComplexEquiv (b i) = Complex.basisOneI i :=
    Basis.equiv_apply _ _ _ _
  have h0 : euclideanULiftComplexEquiv (EuclideanSpace.single ⟨0⟩ 1) = 1 := by
    simpa [b] using hb 0
  have h1 : euclideanULiftComplexEquiv (EuclideanSpace.single ⟨1⟩ 1) = Complex.I := by
    simpa [b] using hb 1
  conv_lhs => rw [← b.sum_repr x]
  simp [b, Fin.sum_univ_two, h0, h1, mul_comm]

/-- The first coordinate of `ℂ` read as the Euclidean plane is the real part. -/
@[simp]
lemma euclideanULiftComplexEquiv_symm_apply_zero (z : ℂ) :
    euclideanULiftComplexEquiv.{w}.symm z ⟨0⟩ = z.re := by
  simpa using (congrArg Complex.re
    (euclideanULiftComplexEquiv_apply.{w} (euclideanULiftComplexEquiv.symm z))).symm

/-- The second coordinate of `ℂ` read as the Euclidean plane is the imaginary part. -/
@[simp]
lemma euclideanULiftComplexEquiv_symm_apply_one (z : ℂ) :
    euclideanULiftComplexEquiv.{w}.symm z ⟨1⟩ = z.im := by
  simpa using (congrArg Complex.im
    (euclideanULiftComplexEquiv_apply.{w} (euclideanULiftComplexEquiv.symm z))).symm

end Plane

end TauCeti

/-! ### Componentwise real part, imaginary part and embedding -/

namespace EuclideanSpace

open TauCeti

variable {ι : Type*}

/-- The componentwise real part `EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι`, the first component
of `TauCeti.complexEuclideanEquivRealProd`. -/
noncomputable def reCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.fst ℝ _ _).comp (complexEuclideanEquivRealProd ι).toContinuousLinearMap

/-- The componentwise imaginary part `EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι`, the second
component of `TauCeti.complexEuclideanEquivRealProd`. -/
noncomputable def imCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.snd ℝ _ _).comp (complexEuclideanEquivRealProd ι).toContinuousLinearMap

/-- The componentwise embedding `EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι`, `x ↦ x + i 0` under
`TauCeti.complexEuclideanEquivRealProd`. -/
noncomputable def ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  (complexEuclideanEquivRealProd ι).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

/-- The coordinates of `EuclideanSpace.reCLM z` are the real parts of those of `z`. -/
@[simp]
theorem reCLM_apply (z : EuclideanSpace ℂ ι) (i : ι) : reCLM z i = (z i).re := by
  simp [reCLM]

/-- The coordinates of `EuclideanSpace.imCLM z` are the imaginary parts of those of `z`. -/
@[simp]
theorem imCLM_apply (z : EuclideanSpace ℂ ι) (i : ι) : imCLM z i = (z i).im := by
  simp [imCLM]

/-- The coordinates of `EuclideanSpace.ofRealCLM x` are those of `x`, read as complex numbers. -/
@[simp]
theorem ofRealCLM_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    ofRealCLM x i = (x i : ℂ) := by
  simp [ofRealCLM]

/-- Splitting a complex vector gives the pair of its real and imaginary projections. -/
theorem _root_.TauCeti.complexEuclideanEquivRealProd_apply (z : EuclideanSpace ℂ ι) :
    complexEuclideanEquivRealProd ι z = (reCLM z, imCLM z) := by
  ext <;> simp

/-- The real and imaginary parts of `ofRealCLM x + i ofRealCLM y` are `x` and `y`. -/
theorem ofRealCLM_add_I_smul (x y : EuclideanSpace ℝ ι) :
    ofRealCLM x + Complex.I • ofRealCLM y = (complexEuclideanEquivRealProd ι).symm (x, y) := by
  ext i
  simp [mul_comm Complex.I]

/-- Every complex vector is its real part plus `i` times its imaginary part. -/
theorem ofRealCLM_reCLM_add_I_smul (z : EuclideanSpace ℂ ι) :
    ofRealCLM (reCLM z) + Complex.I • ofRealCLM (imCLM z) = z := by
  rw [ofRealCLM_add_I_smul, ← complexEuclideanEquivRealProd_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A real vector, read as a complex one, has real part itself. -/
@[simp]
theorem reCLM_ofRealCLM (x : EuclideanSpace ℝ ι) : reCLM (ofRealCLM x) = x := by
  ext i
  simp

/-- A real vector, read as a complex one, has imaginary part zero. -/
@[simp]
theorem imCLM_ofRealCLM (x : EuclideanSpace ℝ ι) : imCLM (ofRealCLM x) = 0 := by
  ext
  simp

/-- Taking the real part after reading a real vector as a complex one is the identity. -/
@[simp]
theorem reCLM_comp_ofRealCLM :
    reCLM.comp ofRealCLM = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) :=
  ContinuousLinearMap.ext reCLM_ofRealCLM

/-- Taking the imaginary part after reading a real vector as a complex one is zero. -/
@[simp]
theorem imCLM_comp_ofRealCLM :
    imCLM.comp ofRealCLM = (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  ContinuousLinearMap.ext imCLM_ofRealCLM

/-- The real part of a complex multiple: `Re (c z) = Re c Re z - Im c Im z`. -/
theorem reCLM_smul (c : ℂ) (z : EuclideanSpace ℂ ι) :
    reCLM (c • z) = c.re • reCLM z - c.im • imCLM z := by
  ext i
  simp

/-- The imaginary part of a complex multiple: `Im (c z) = Im c Re z + Re c Im z`. -/
theorem imCLM_smul (c : ℂ) (z : EuclideanSpace ℂ ι) :
    imCLM (c • z) = c.im • reCLM z + c.re • imCLM z := by
  ext i
  simp [add_comm]

section Norm

variable [Fintype ι]

/-- For real vectors `x, y`, `‖x + i y‖² = ‖x‖² + ‖y‖²`. -/
theorem norm_ofRealCLM_add_I_smul_sq (x y : EuclideanSpace ℝ ι) :
    ‖ofRealCLM x + Complex.I • ofRealCLM y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [ofRealCLM_add_I_smul, norm_complexEuclideanEquivRealProd_symm_sq]

/-- The embedding `EuclideanSpace ℝ ι → EuclideanSpace ℂ ι` preserves the Euclidean norm. -/
@[simp]
theorem norm_ofRealCLM (x : EuclideanSpace ℝ ι) : ‖ofRealCLM x‖ = ‖x‖ := by
  simpa using norm_ofRealCLM_add_I_smul_sq x 0

/-- The real part of a complex vector has at most its norm. -/
theorem norm_reCLM_le (z : EuclideanSpace ℂ ι) : ‖reCLM z‖ ≤ ‖z‖ := by
  have h := norm_ofRealCLM_add_I_smul_sq (reCLM z) (imCLM z)
  rw [ofRealCLM_reCLM_add_I_smul] at h
  nlinarith [norm_nonneg (reCLM z), norm_nonneg z, sq_nonneg ‖imCLM z‖]

/-- The imaginary part of a complex vector has at most its norm. -/
theorem norm_imCLM_le (z : EuclideanSpace ℂ ι) : ‖imCLM z‖ ≤ ‖z‖ := by
  have h := norm_ofRealCLM_add_I_smul_sq (reCLM z) (imCLM z)
  rw [ofRealCLM_reCLM_add_I_smul] at h
  nlinarith [norm_nonneg (imCLM z), norm_nonneg z, sq_nonneg ‖reCLM z‖]

/-- The componentwise real part has operator norm at most `1`. -/
theorem opNorm_reCLM_le : ‖(reCLM : EuclideanSpace ℂ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_reCLM_le z

/-- The componentwise imaginary part has operator norm at most `1`. -/
theorem opNorm_imCLM_le : ‖(imCLM : EuclideanSpace ℂ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_imCLM_le z

/-- The embedding `EuclideanSpace ℝ ι → EuclideanSpace ℂ ι` has operator norm at most `1`. -/
theorem opNorm_ofRealCLM_le : ‖(ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul, norm_ofRealCLM]

end Norm

section Single

variable [Fintype ι] [DecidableEq ι]

open ComplexConjugate in
/-- The real inner product with `EuclideanSpace.single i c` is the real inner product
`Re (conj(zᵢ) c)` of the `i`-th coordinate with `c`. -/
theorem real_inner_single_right (z : EuclideanSpace ℂ ι) (i : ι) (c : ℂ) :
    inner ℝ z (single i c) = (conj (z i) * c).re := by
  simp [PiLp.inner_apply, Complex.inner, apply_ite Complex.re, mul_comm]

open ComplexConjugate in
/-- `⟪z, eᵢ⟫ - i ⟪z, i eᵢ⟫ = conj(zᵢ)` for the real inner product of `EuclideanSpace ℂ ι`: the
directional derivatives along `eᵢ` and `i eᵢ` combine to twice the holomorphic Wirtinger
derivative. -/
theorem real_inner_single_one_sub_I_mul (z : EuclideanSpace ℂ ι) (i : ι) :
    (inner ℝ z (single i (1 : ℂ)) : ℂ) - Complex.I * inner ℝ z (Complex.I • single i (1 : ℂ)) =
      conj (z i) := by
  have hI : Complex.I • single i (1 : ℂ) = single i Complex.I := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hI, real_inner_single_right, real_inner_single_right]
  apply Complex.ext <;> simp

end Single

end EuclideanSpace
