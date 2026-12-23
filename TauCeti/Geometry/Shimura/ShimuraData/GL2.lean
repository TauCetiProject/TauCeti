/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.StandardHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Category
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Geometry.Shimura.ShimuraData.Pure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CartanInvolution
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normal

/-!
# The pure Shimura datum of `GL₂`

The conjugacy class of the standard homomorphism `h : S → GL₂` over `ℝ`,
`h(a + b i) = [[a, b], [-b, a]]`, makes the rational group `GL₂` a pure Shimura datum
`(GL₂, ℍ^±)`, the datum of the modular curves. Its points are identified with the union
`ℍ^± = ℂ ∖ ℝ` of the two half-planes, equivariantly for the Möbius action of `GL₂(ℝ)`.

The three axioms are checked on `h`.

* **SV1.** Over `ℂ` the homomorphism `h` is conjugate to `(z₁, z₂) ↦ diag(z₁, z₂)`, which acts on
  the matrix entries of `𝔤𝔩₂` through the characters `1`, `z₁ / z₂` and `z₂ / z₁`.
* **SV2.** The quotient of `GL₂` by its center is `PGL₂`, which is also a quotient of `SL₂`. On
  `SL₂` conjugation by `h(i) = [[0, 1], [-1, 0]]` is inverse transpose, whose twisted real form is
  the compact group `SU(2)`, and `SU(2)` surjects onto the twisted real form of `PGL₂`.
* **SV3.** If the composite of `h` with a rational quotient `GL₂ → PGL₂ → Q` is trivial, then the
  kernel of `GL₂(ℂ) → Q(ℂ)` is a normal subgroup containing a conjugate of every diagonal matrix.
  Such a subgroup is all of `GL₂(ℂ)`, so `Q` is trivial.

## Main definitions

* `TauCeti.Shimura.PureDatum.gl2`: the pure Shimura datum `(GL₂, ℍ^±)`.
* `TauCeti.Shimura.PureDatum.gl2.realPointsMulEquiv`: the real points of its group are `GL₂(ℝ)`.
* `TauCeti.Shimura.PureDatum.gl2.pointEquiv`: the points of the datum are `ℍ^±`.
* `TauCeti.Shimura.PureDatum.gl2.centerQuotientIso`: the quotient of its group by the center is
  `PGL₂`.

## Main results

* `TauCeti.DeligneTorus.hasShimuraAdjointHodgeTypes_standardHom`: SV1 for the standard
  homomorphism.
* `TauCeti.Shimura.PureDatum.gl2.pointEquiv_smul`: the identification of the points with `ℍ^±` is
  equivariant.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5.
-/

public section

noncomputable section

open CategoryTheory TauCeti.GeneralLinear WithConv
open scoped TensorProduct MatrixGroups

namespace TauCeti

/-! ### Axiom SV1 -/

namespace DeligneTorus

private theorem two_zpow_injective {a b : ℤ} (h : (2 : ℂ) ^ a = 2 ^ b) : a = b :=
  zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
    (Complex.ofReal_injective (by push_cast; exact h))

/-- The matrix `[[i, 1], [-i, 1]]`, which diagonalizes the standard homomorphism. -/
private def diagonalizer : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; -Complex.I, 1]

private theorem isUnit_det_diagonalizer : IsUnit diagonalizer.det := by
  simp [diagonalizer, Matrix.det_fin_two, ← two_mul]

/-- On the component of type `(p, q)` a point `s` of `S` acts by conjugation by `h(s)` and by the
scalar `z₁ ^ (-p) z₂ ^ (-q)`. -/
private theorem standardMatrix_mul_tangentMatrix_mul_inv {p q : ℤ}
    (s : WithConv (S →ₐ[ℝ] ℂ)) {v} (hv : v ∈ adjointHodgeComponent standardHom p q) :
    (standardMatrix ℂ s : Matrix (Fin 2) (Fin 2) ℂ) *
        tangentMatrix 2 (Derivation.tangentScalarExtensionEquiv (R := ℝ)
          (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ) v) *
          ((standardMatrix ℂ s)⁻¹ : GL (Fin 2) ℂ) =
      (((complexSplitting ℂ s).1 : ℂ) ^ (-p) * ((complexSplitting ℂ s).2 : ℂ) ^ (-q)) •
        tangentMatrix 2 (Derivation.tangentScalarExtensionEquiv v) := by
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ)
  have hs := adjointActionHom_of_mem_adjointHodgeComponent standardHom s hv
  have hid : LinearMap.rTensor _ (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap v = v := by
    have h : (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap = LinearMap.id := by
      ext
      simp
    rw [h, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hid] at hs
  -- The point `h(s)` acts on the matrix of `v` by conjugation.
  have hg : counitPointsMulEquiv 2 (Derivation.pointInCounitAlgebra (CommAlgCat.of ℝ ℂ)
      (standardHom.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s)) = standardMatrix ℂ s :=
    (counitPointsMulEquiv_pointInCounitAlgebra 2 _).trans (standardMatrix_apply s).symm
  have hAd := (congrArg (tangentMatrix 2) (Derivation.tangentScalarExtensionEquiv_adjointActionHom
    (CommAlgCat.of ℝ ℂ) (standardHom.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s) v)).trans
      ((tangentMatrix_adDerivation ..).trans
        (congrArg (fun g : GL (Fin 2) ℂ ↦
          (g : Matrix (Fin 2) (Fin 2) ℂ) * tangentMatrix 2 (e v) * (g⁻¹ : GL (Fin 2) ℂ)) hg))
  refine hAd.symm.trans ((congrArg (fun w ↦ tangentMatrix 2 (e w)) hs).trans ?_)
  simp [e, characterGroup_apply]

/-- If conjugation by `M` scales `X` by `c`, and `Q` conjugates `M` to `D`, then conjugation by `D`
scales `Q X Q⁻¹` by `c`. -/
private theorem mul_conj_eq_smul_conj_mul {M : GL (Fin 2) ℂ} {D Q X : Matrix (Fin 2) (Fin 2) ℂ}
    {c : ℂ} (hQ : IsUnit Q.det) (hD : Q * (M : Matrix (Fin 2) (Fin 2) ℂ) = D * Q)
    (hX : (M : Matrix (Fin 2) (Fin 2) ℂ) * X * (M⁻¹ : GL (Fin 2) ℂ) = c • X) :
    D * (Q * X * Q⁻¹) = c • (Q * X * Q⁻¹ * D) := by
  have hX' : (M : Matrix (Fin 2) (Fin 2) ℂ) * X = c • (X * M) := by
    rw [← Matrix.smul_mul, ← hX, mul_assoc _ _ (M : Matrix (Fin 2) (Fin 2) ℂ), ← Units.val_mul,
      inv_mul_cancel, Units.val_one, mul_one]
  have hM : (M : Matrix (Fin 2) (Fin 2) ℂ) = Q⁻¹ * (D * Q) := by
    rw [← hD, Matrix.nonsing_inv_mul_cancel_left _ _ hQ]
  calc D * (Q * X * Q⁻¹) = Q * (M * X) * Q⁻¹ := by simp only [← mul_assoc, hD]
    _ = c • (Q * (X * M) * Q⁻¹) := by rw [hX', Matrix.mul_smul, Matrix.smul_mul]
    _ = c • (Q * X * Q⁻¹ * D) := by
      rw [hM]
      simp only [mul_assoc, Matrix.mul_nonsing_inv _ hQ, mul_one]

/-- The Hodge types `(p, q)` which occur among the characters `z₁`, `z₂` of the diagonal entries:
an entry `x ≠ 0` in position `(i, j)` on which the points `(2, 2)` and `(2, 1)` act through the type
`(p, q)` forces `p + q = 0` and `|p| ≤ 1`. -/
private theorem add_eq_zero_and_mem_of_two_eq {p q : ℤ} {x : ℂ} (hne : x ≠ 0) (i j : Fin 2)
    (h₁ : ![(2 : ℂ), 2] i * x = 2 ^ (-p) * 2 ^ (-q) * (x * ![(2 : ℂ), 2] j))
    (h₂ : ![(2 : ℂ), 1] i * x = 2 ^ (-p) * (x * ![(2 : ℂ), 1] j)) :
    p + q = 0 ∧ (p = 0 ∨ p = 1 ∨ p = -1) := by
  have hsum : 0 = -p + -q := two_zpow_injective <| by
    rw [zpow_add₀ two_ne_zero, zpow_zero]
    have h2 (k : Fin 2) : ![(2 : ℂ), 2] k = 2 := by fin_cases k <;> simp
    rw [h2, h2] at h₁
    have h3 : x * 2 ≠ 0 := mul_ne_zero hne two_ne_zero
    refine mul_right_cancel₀ h3 ?_
    rw [one_mul, mul_comm _ (2 : ℂ)]
    simpa [mul_comm, mul_left_comm] using h₁
  have hp : p = 0 ∨ p = 1 ∨ p = -1 := by
    have h₂' : ![(2 : ℂ), 1] i = 2 ^ (-p) * ![(2 : ℂ), 1] j := by
      refine mul_right_cancel₀ hne ?_
      simpa [mul_comm, mul_left_comm, mul_assoc, -mul_eq_mul_right_iff,
        -mul_eq_mul_left_iff] using h₂
    fin_cases i <;> fin_cases j
    · refine Or.inl ?_
      have : (2 : ℂ) ^ (0 : ℤ) = 2 ^ (-p) := by
        refine mul_right_cancel₀ (two_ne_zero (α := ℂ)) ?_
        simpa using h₂'
      have := two_zpow_injective this
      omega
    · refine Or.inr (Or.inr ?_)
      have := two_zpow_injective (a := 1) (b := -p) (by simpa using h₂')
      omega
    · refine Or.inr (Or.inl ?_)
      have : (2 : ℂ) ^ (0 : ℤ) = 2 ^ (-p + 1) := by
        rw [zpow_add_one₀ two_ne_zero]
        simpa using h₂'
      have := two_zpow_injective this
      omega
    · refine Or.inl ?_
      have := two_zpow_injective (a := 0) (b := -p) (by simpa using h₂')
      omega
  exact ⟨by omega, hp⟩

/-- **Axiom SV1 for the standard homomorphism** `S → GL₂`: only the Hodge types `(-1, 1)`,
`(0, 0)` and `(1, -1)` occur in `𝔤𝔩₂`. -/
theorem hasShimuraAdjointHodgeTypes_standardHom : HasShimuraAdjointHodgeTypes standardHom := by
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ)
  let X := tangentMatrix 2 (e v)
  let Y := diagonalizer * X * diagonalizer⁻¹
  -- After conjugation by `diagonalizer`, the point with coordinates `(a, b)` acts diagonally.
  have key (a b : ℂˣ) (i j : Fin 2) :
      ![(a : ℂ), b] i * Y i j = (a : ℂ) ^ (-p) * (b : ℂ) ^ (-q) * (Y i j * ![(a : ℂ), b] j) := by
    let s := (complexSplitting ℂ).symm (a, b)
    have h := mul_conj_eq_smul_conj_mul isUnit_det_diagonalizer (mul_standardMatrix s)
      (standardMatrix_mul_tangentMatrix_mul_inv s hv)
    have hij := congrFun (congrFun h i) j
    rwa [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
      MulEquiv.apply_symm_apply] at hij
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have hzero : Y = 0 := by
    ext i j
    by_contra hne
    have h := add_eq_zero_and_mem_of_two_eq (p := p) (q := q) hne i j (key two two i j)
      (by simpa [two] using key two 1 i j)
    omega
  have hX : X = 0 := by
    have h : diagonalizer⁻¹ * Y * diagonalizer = X := by
      dsimp only [Y]
      rw [mul_assoc diagonalizer, Matrix.nonsing_inv_mul_cancel_left _ _ isUnit_det_diagonalizer,
        mul_assoc, Matrix.nonsing_inv_mul _ isUnit_det_diagonalizer, mul_one]
    rw [← h, hzero, mul_zero, zero_mul]
  refine e.injective ((tangentLinearEquivMatrix 2).injective ?_)
  rw [tangentLinearEquivMatrix_apply, map_zero, map_zero]
  exact hX

end DeligneTorus

namespace Shimura

open DeligneTorus

local notation "O₂" K:max => GeneralLinear.coordinateHopfAlgebra K 2
local notation "P₂" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 ℚ
local notation "κ₂" => ProjectiveGeneralLinear.conjugationMap 2 ℚ

/-- The standard homomorphism `S → GL₂` over `ℝ`, with target the real scalar extension of the
rational group `GL₂`. -/
def standardHomRat : CommHopfAlgCat.baseChange (K := ℝ) (O₂ ℚ) ⟶ _root_.CommHopfAlgCat.of ℝ S :=
  (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom ≫ standardHom

/-- `standardHomRat` is the standard homomorphism transported along `O(GL₂)_ℝ ≃ O(GL₂, ℝ)`. -/
theorem standardHomRat_def :
    standardHomRat = (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom ≫ standardHom :=
  (rfl)

/-! ### Points of the real scalar extension of `PGL₂` -/

/-- The homomorphism `GL₂ → PGL₂` over `ℝ`, with target the real scalar extension of the rational
group `PGL₂`. -/
private def toPGL : CommHopfAlgCat.baseChange (K := ℝ) P₂ ⟶ O₂ ℝ :=
  CommHopfAlgCat.baseChangeMap κ₂ ≫ (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom

/-- The matrix of the point given by a matrix. -/
private theorem pointsMulEquiv_generalLinearToPoint {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (g : GL (Fin 2) A) :
    GeneralLinear.pointsMulEquiv 2 (generalLinearToPoint (R := R) 2 g) = g := by
  rw [← GeneralLinear.pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]

section Points

variable {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A]

private theorem generalLinearToPoint_toPGL (g : GL (Fin 2) A) (x : P₂) :
    (BialgHom.mapDomain toPGL.hom (generalLinearToPoint (R := ℝ) 2 g)).ofConv (1 ⊗ₜ[ℚ] x) =
      (generalLinearToPoint (R := ℚ) 2 g).ofConv ((κ₂).hom x) := by
  rw [BialgHom.mapDomain_apply_apply, toPGL, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul,
    generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul]

/-- Two points of a real scalar extension agree if they agree on the rational functions. -/
private theorem point_ext {H : _root_.CommHopfAlgCat.{0} ℚ}
    {p q : CommHopfAlgCat.baseChange (K := ℝ) H →ₐ[ℝ] A}
    (h : ∀ x : H, p (1 ⊗ₜ[ℚ] x) = q (1 ⊗ₜ[ℚ] x)) : p = q := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext h)

/-- Two matrices give the same point of `PGL₂` exactly when they differ by a central matrix. -/
private theorem mapDomain_toPGL_eq_iff (g g' : GL (Fin 2) A) :
    BialgHom.mapDomain toPGL.hom (generalLinearToPoint (R := ℝ) 2 g) =
        BialgHom.mapDomain toPGL.hom (generalLinearToPoint (R := ℝ) 2 g') ↔
      g⁻¹ * g' ∈ Subgroup.center (GL (Fin 2) A) := by
  have hpts (g : GL (Fin 2) A) := (ProjectiveGeneralLinear.pointsMulEquiv_conjugationMap 2 ℚ
    (CommAlgCat.of ℚ A) (generalLinearToPoint (R := ℚ) 2 g)).trans
      (congrArg _ (pointsMulEquiv_generalLinearToPoint g))
  rw [← Matrix.GeneralLinearGroup.ker_innerAut, ← MonoidHom.eq_iff, ← hpts g, ← hpts g',
    (ProjectiveGeneralLinear.pointsMulEquiv 2 ℚ (CommAlgCat.of ℚ A)).injective.eq_iff]
  refine Iff.trans ?_ eq_comm
  constructor
  · intro h
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun (congrArg ofConv h) ((1 : ℝ) ⊗ₜ[ℚ] x)
    exact (generalLinearToPoint_toPGL g x).symm.trans (hx.trans (generalLinearToPoint_toPGL g' x))
  · intro h
    refine ofConv_injective (point_ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun (congrArg ofConv h) x
    exact (generalLinearToPoint_toPGL g x).trans (hx.trans (generalLinearToPoint_toPGL g' x).symm)

end Points

/-- Every complex point of `PGL₂` comes from a matrix of determinant one. -/
private theorem exists_mapDomain_toPGL_eq
    (p : WithConv (CommHopfAlgCat.baseChange (K := ℝ) P₂ →ₐ[ℝ] ℂ)) :
    ∃ s : SL(2, ℂ), BialgHom.mapDomain toPGL.hom
      (generalLinearToPoint (R := ℝ) 2 (s : GL (Fin 2) ℂ)) = p := by
  -- Lift the point to `GL₂(ℂ)` and rescale.
  obtain ⟨q, hq⟩ := ProjectiveGeneralLinear.mapPointsFunctor_conjugationMap_app_surjective 2 ℂ
    (toConv ((p.ofConv.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight))
  let g : GL (Fin 2) ℂ := GeneralLinear.pointsMulEquiv 2 q
  have hg : BialgHom.mapDomain toPGL.hom (generalLinearToPoint (R := ℝ) 2 g) = p := by
    refine ofConv_injective (point_ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun (congrArg ofConv hq) x
    refine (generalLinearToPoint_toPGL g x).trans (Eq.trans ?_ hx)
    rw [show generalLinearToPoint (R := ℚ) 2 g = q from
      (GeneralLinear.pointsMulEquiv_symm_apply 2 g).symm.trans
        ((GeneralLinear.pointsMulEquiv 2).symm_apply_apply q)]
    exact (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply κ₂ (CommAlgCat.of ℚ ℂ) q x).symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((g.det⁻¹ : ℂˣ) : ℂ) two_pos
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact (g.det⁻¹).ne_zero (by rw [← hc]; simp)
  let u : ℂˣ := Units.mk0 c hc₀
  let M : GL (Fin 2) ℂ := g * Matrix.GeneralLinearGroup.scalar (Fin 2) u
  have hM : (M : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    have h : (M : Matrix (Fin 2) (Fin 2) ℂ).det = (g.det : ℂ) * c ^ 2 := by
      simp [M, u, Matrix.det_mul, Matrix.GeneralLinearGroup.scalar]
    rw [h, hc, Units.mul_inv]
  refine ⟨⟨M, hM⟩, ?_⟩
  have hs : Matrix.SpecialLinearGroup.toGL ⟨M, hM⟩ = M := Units.ext rfl
  rw [hs, ← hg, eq_comm, mapDomain_toPGL_eq_iff, inv_mul_cancel_left,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨u, rfl⟩

/-! ### Axiom SV2 -/

/-- The homomorphism `SL₂ → PGL₂` over `ℝ`. -/
private def slToPGL :
    CommHopfAlgCat.baseChange (K := ℝ) P₂ ⟶ SpecialLinear.coordinateHopfAlgebra ℝ 2 :=
  toPGL ≫ SpecialLinear.coordinateMap ℝ 2

private theorem mapDomain_slToPGL {A : Type} [CommRing A] [Algebra ℝ A] (s : SL(2, A)) :
    BialgHom.mapDomain slToPGL.hom
        ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := A) 2).symm s) =
      BialgHom.mapDomain toPGL.hom (generalLinearToPoint (R := ℝ) 2 (s : GL (Fin 2) A)) := by
  have h : BialgHom.mapDomain (SpecialLinear.coordinateMap ℝ 2).hom
      ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := A) 2).symm s) =
        generalLinearToPoint (R := ℝ) 2 (s : GL (Fin 2) A) := by
    refine (GeneralLinear.pointsMulEquiv 2).injective ?_
    rw [pointsMulEquiv_generalLinearToPoint, BialgHom.mapDomain_apply]
    exact (SpecialLinear.toGL_pointsMulEquiv (A := A) ℝ 2 _).symm.trans
      (congrArg _ (MulEquiv.apply_symm_apply _ s))
  rw [← h]
  refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, slToPGL, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

private theorem mapDomain_slToPGL_eq_iff {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
    [IsScalarTower ℚ ℝ A] (s s' : SL(2, A)) :
    BialgHom.mapDomain slToPGL.hom
          ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := A) 2).symm s) =
        BialgHom.mapDomain slToPGL.hom
          ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := A) 2).symm s') ↔
      ((s⁻¹ * s' : SL(2, A)) : GL (Fin 2) A) ∈ Subgroup.center (GL (Fin 2) A) := by
  rw [mapDomain_slToPGL, mapDomain_slToPGL, mapDomain_toPGL_eq_iff, map_mul, map_inv]

/-- The matrix `[[0, 1], [-1, 0]]` as a real point of `SL₂`. -/
private def J : HopfAlgebra.points (R := ℝ) (H := SpecialLinear.coordinateHopfAlgebra ℝ 2)
    (CommAlgCat.of ℝ ℝ) :=
  (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹

/-- The image of `h(i)` in `PGL₂` is that of `[[0, 1], [-1, 0]]`. -/
private theorem mapPointsFunctor_imaginaryUnitPoint :
    (CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat).mapPointsFunctor.app
        (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint =
      slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J := by
  have h : BialgHom.mapDomain standardHom.hom imaginaryUnitPoint =
      generalLinearToPoint (R := ℝ) 2
        ((((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ) := by
    refine (GeneralLinear.pointsMulEquiv 2).injective ?_
    rw [← standardMatrix_apply]
    refine Eq.trans ?_ (pointsMulEquiv_generalLinearToPoint _).symm
    refine Units.ext ?_
    rw [coe_standardMatrix_imaginaryUnitPoint, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  have h' : (CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat) = toPGL ≫ standardHom := by
    rw [standardHomRat_def, toPGL, Category.assoc]
  rw [h', CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  refine Eq.trans ?_ (mapDomain_slToPGL _).symm
  rw [← h]
  rfl

/-- The square of `[[0, 1], [-1, 0]]` is `-1`, which is central, so conjugation by it is an
involution of `PGL₂`. -/
private theorem innerConjugationIso_J_hom_comp_self :
    ((CommHopfAlgCat.baseChange (K := ℝ) P₂).innerConjugationIso
        (slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J)).hom ≫
      ((CommHopfAlgCat.baseChange (K := ℝ) P₂).innerConjugationIso
        (slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J)).hom = 𝟙 _ := by
  have h : slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J *
      slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J = 1 := by
    refine (map_mul (BialgHom.mapDomain (A := ℝ) slToPGL.hom) J J).symm.trans
      (Eq.trans ?_ (map_one (BialgHom.mapDomain (A := ℝ) slToPGL.hom)))
    rw [← map_one (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm, J, ← map_mul]
    refine (mapDomain_slToPGL_eq_iff _ _).2 ?_
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨-1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  refine (congrArg Iso.hom ((CommHopfAlgCat.innerConjugationIso_mul _ _ _).symm.trans
    (congrArg (CommHopfAlgCat.innerConjugationIso _) h))).trans ?_
  exact congrArg Iso.hom (CommHopfAlgCat.innerConjugationIso_one _)

/-- If the image of `s` in `PGL₂(ℂ)` is a twisted real point, then `(s⁻¹)ᵀ` and the complex
conjugate of `s` have the same image in `PGL₂(ℂ)`. -/
private theorem mapDomain_slToPGL_inv_transpose_eq (s : SL(2, ℂ))
    (hp : ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm s).ofConv.comp
        slToPGL.hom.toAlgHom ∈
      twistedRealPoints ((CommHopfAlgCat.baseChange (K := ℝ) P₂).innerConjugationIso
        (slToPGL.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) J))) :
    BialgHom.mapDomain slToPGL.hom
        ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm (s⁻¹).transpose) =
      BialgHom.mapDomain slToPGL.hom ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm
        (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) s)) := by
  let q := (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm s
  rw [mem_twistedRealPoints_iff_comp_eq] at hp
  have hcomm := slToPGL.innerConjugationIso_hom_comp J
  rw [J, SpecialLinear.innerConjugationIso_S_inv] at hcomm
  let θ := (SpecialLinear.inverseTransposeCoordinateIso ℝ 2).hom
  have hθ : BialgHom.mapDomain slToPGL.hom (toConv (q.ofConv.comp θ.hom.toAlgHom)) =
      BialgHom.mapDomain slToPGL.hom (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q) := by
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
    refine Eq.trans ?_ ((DFunLike.congr_fun hp x).trans ?_)
    · exact congrArg q.ofConv (ConcreteCategory.congr_hom hcomm x).symm
    · rw [AlgHom.mapValue_apply]
      rfl
  have hθ' : toConv (q.ofConv.comp θ.hom.toAlgHom) =
      (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm (s⁻¹).transpose := by
    refine (MulEquiv.eq_symm_apply _).2 (Matrix.SpecialLinearGroup.toGL_injective ?_)
    refine (SpecialLinear.toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso _).trans ?_
    rw [toConv_ofConv, MulEquiv.apply_symm_apply]
    refine Units.ext ?_
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.coe_transpose]
  have hconj : AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q =
      (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm
        (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) s) :=
    SpecialLinear.mapValue_pointsMulEquiv_symm_apply ℝ 2 _ s
  rwa [hθ', hconj] at hθ

/-- A matrix `s` of determinant one such that `sᵀ` times the complex conjugate of `s` is scalar is
unitary: the scalar is positive with square `1`. -/
private theorem mem_specialUnitaryGroup_of_transpose_mul_map_eq_scalar (s : SL(2, ℂ)) (c : ℂ)
    (hmat : (s : Matrix (Fin 2) (Fin 2) ℂ).transpose *
      (s : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = Matrix.scalar (Fin 2) c) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h00 : ((Complex.normSq (s 0 0) + Complex.normSq (s 1 0) : ℝ) : ℂ) = c := by
    have h := congrFun (congrFun hmat 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj] using h
  have hdet : c ^ 2 = 1 := by
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe, one_mul,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe,
      map_one] at h
    simpa [Matrix.det_fin_two, sq] using h.symm
  have hc₁ : c = 1 := by
    rw [← h00] at hdet ⊢
    have h : (Complex.normSq (s 0 0) + Complex.normSq (s 1 0)) ^ 2 = 1 := by exact_mod_cast hdet
    exact_mod_cast (pow_eq_one_iff_of_nonneg
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) two_ne_zero).1 h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, s.det_coe⟩
  have h := congrArg Matrix.transpose hmat
  rw [hc₁, map_one, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  exact h

/-- **Axiom SV2 for the standard homomorphism**: conjugation by `h(i)` is a Cartan involution of
`PGL₂`. -/
private theorem isCartanInvolutionAtI_conjugationMap :
    IsCartanInvolutionAtI (CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat) := by
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso, mapPointsFunctor_imaginaryUnitPoint]
  refine SpecialLinear.isCartanInvolution_innerConjugationIso_S_inv.of_forall_exists_comp_eq
    slToPGL (slToPGL.innerConjugationIso_hom_comp J) innerConjugationIso_J_hom_comp_self
      fun p hp ↦ ?_
  obtain ⟨s, hs⟩ := exists_mapDomain_toPGL_eq (toConv p)
  rw [← mapDomain_slToPGL] at hs
  let q := (SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℂ) 2).symm s
  have hq : q.ofConv.comp slToPGL.hom.toAlgHom = p :=
    (congrArg ofConv (BialgHom.mapDomain_apply slToPGL.hom q)).symm.trans (congrArg ofConv hs)
  refine ⟨q.ofConv, ?_, hq⟩
  rw [SpecialLinear.mem_twistedRealPoints_innerConjugationIso_S_inv_iff, toConv_ofConv,
    MulEquiv.apply_symm_apply]
  rw [← hq] at hp
  have hθ := mapDomain_slToPGL_inv_transpose_eq s hp
  rw [mapDomain_slToPGL_eq_iff, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hθ
  obtain ⟨c, hc⟩ := hθ
  have hinv : ((s⁻¹).transpose)⁻¹ = s.transpose := by
    refine inv_eq_of_mul_eq_one_left (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_transpose,
      Matrix.SpecialLinearGroup.coe_transpose, ← Matrix.transpose_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.transpose_one]
  have hmat : (s : Matrix (Fin 2) (Fin 2) ℂ).transpose *
      (s : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = Matrix.scalar (Fin 2) c := by
    rw [hc, hinv]
    rfl
  exact mem_specialUnitaryGroup_of_transpose_mul_map_eq_scalar s c hmat

/-! ### Axiom SV3 -/

/-- A normal subgroup of `GL₂(ℂ)` containing the image of the standard homomorphism contains all
diagonal matrices, and so is `GL₂(ℂ)`. -/
private theorem eq_top_of_forall_standardMatrix_mem {N : Subgroup (GL (Fin 2) ℂ)} [N.Normal]
    (hN : ∀ s : WithConv (S →ₐ[ℝ] ℂ), standardMatrix ℂ s ∈ N) : N = ⊤ := by
  refine eq_top_of_normal_of_diagonal_mem (Units.mk0 2 two_ne_zero)
    (fun h ↦ by simpa using congrArg Units.val h) fun t ↦ ?_
  let P : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Complex.I, 1; -Complex.I, 1] (by simp [Matrix.det_fin_two, ← two_mul])
  let s := (complexSplitting ℂ).symm (t 0, t 1)
  have hP : Matrix.GeneralLinearGroup.diagonal t = P * standardMatrix ℂ s * P⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext ((mul_standardMatrix s).trans ?_).symm
    rw [MulEquiv.apply_symm_apply]
    refine congrArg (· * _) ?_
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [hP]
  exact ‹N.Normal›.conj_mem _ (hN s) P

/-- The homomorphism `GL₂(ℂ) → Q(ℂ)` given by a rational homomorphism `GL₂ → Q`. -/
private def complexPointsMap {Q : _root_.CommHopfAlgCat.{0} ℚ} (f : Q ⟶ O₂ ℚ) :
    GL (Fin 2) ℂ →* WithConv (CommHopfAlgCat.baseChange (K := ℝ) Q →ₐ[ℝ] ℂ) :=
  (BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap f ≫
    (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom).hom).comp
      (GeneralLinear.pointsMulEquiv 2).symm.toMonoidHom

/-- If `GL₂ → Q` is trivial on complex points, then every function on `Q` vanishing at the identity
pulls back to zero, since it vanishes on `GL₂(ℚ)`. -/
private theorem hom_eq_zero_of_ker_complexPointsMap_eq_top {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ O₂ ℚ) (htop : (complexPointsMap f).ker = ⊤) {x : Q}
    (hx₀ : Coalgebra.counit (R := ℚ) x = 0) : f.hom x = 0 :=
  eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by
    have hg : complexPointsMap f (g.map (algebraMap ℚ ℂ)) = 1 := by
      rw [← MonoidHom.mem_ker, htop]
      exact Subgroup.mem_top _
    have hgx := DFunLike.congr_fun (congrArg ofConv hg) ((1 : ℝ) ⊗ₜ[ℚ] x)
    have hl : (complexPointsMap f (g.map (algebraMap ℚ ℂ))).ofConv ((1 : ℝ) ⊗ₜ[ℚ] x) =
        (generalLinearToPoint (R := ℚ) 2 (g.map (algebraMap ℚ ℂ))).ofConv (f.hom x) := by
      refine Eq.trans ?_
        (generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul (K := ℝ) 2 _ _)
      rw [← CommHopfAlgCat.baseChangeMap_apply_tmul]
      simp only [complexPointsMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        GeneralLinear.pointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply]
      rfl
    have hr : (generalLinearToPoint (R := ℚ) 2 (g.map (algebraMap ℚ ℂ))).ofConv (f.hom x) =
        algebraMap ℚ ℂ ((generalLinearToPoint (R := ℚ) 2 g).ofConv (f.hom x)) :=
      (DFunLike.congr_fun (congrArg ofConv
        (toConv_comp_generalLinearToPoint_ofConv (R := ℚ) 2 (Algebra.ofId ℚ ℂ) g)) (f.hom x)).symm
    refine (algebraMap ℚ ℂ).injective ?_
    rw [← hr, ← hl, hgx, map_zero, map_zero]
    simp [AlgHom.convOne_apply, hx₀]

/-- **Axiom SV3 for the standard homomorphism**: it is nontrivial on every nontrivial rational
quotient of `PGL₂`, in the form that a rational homomorphism from `GL₂` with injective coordinate
map which kills `h` is trivial. -/
private theorem augmentation_eq_bot_of_comp_standardHomRat {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ O₂ ℚ) (hf : Function.Injective f.hom)
    (h : CommHopfAlgCat.baseChangeMap f ≫ standardHomRat =
      _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S).comp
        (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q)))) :
    HopfIdeal.augmentation ℚ Q = ⊥ := by
  -- The kernel on complex points contains `h(S(ℂ))`.
  have hstd (s : WithConv (S →ₐ[ℝ] ℂ)) : standardMatrix ℂ s ∈ (complexPointsMap f).ker := by
    rw [MonoidHom.mem_ker]
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    have hx := congrArg s.ofConv (ConcreteCategory.congr_hom
      ((Category.assoc _ _ _).trans h : (CommHopfAlgCat.baseChangeMap f ≫
        (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom) ≫ standardHom = _) x)
    refine Eq.trans ?_ (hx.trans ?_)
    · rw [standardMatrix_apply]
      simp only [complexPointsMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, BialgHom.mapDomain_apply_apply]
      rfl
    · simp [AlgHom.convOne_apply]
  refine (eq_bot_iff).2 fun x hx ↦ hf (Eq.trans ?_ (map_zero _).symm)
  exact hom_eq_zero_of_ker_complexPointsMap_eq_top f (eq_top_of_forall_standardMatrix_mem hstd)
    ((HopfIdeal.mem_augmentation ..).1 hx)

namespace PureDatum

/-! ### The datum -/

local notation "G₂" => GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2

private theorem baseChangeMap_centerQuotientι_comp :
    CommHopfAlgCat.baseChangeMap (K := ℝ) (G₂).obj.centerQuotientι ≫ standardHomRat =
      ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).mapIso
        (ProjectiveGeneralLinear.generalLinearCenterQuotientIso 2 ℚ).symm).hom ≫
        CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat := by
  rw [← ProjectiveGeneralLinear.generalLinearCenterQuotientIso_inv_comp 2 ℚ, ← Category.assoc]
  exact congrArg (· ≫ standardHomRat)
    ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _)

/-- **The pure Shimura datum `(GL₂, ℍ^±)`** of the modular curves: the rational group `GL₂` with the
`GL₂(ℝ)`-conjugacy class of the standard homomorphism `a + b i ↦ [[a, b], [-b, a]]`. -/
-- The group and the class occur in the types of the comparison maps below.
@[expose]
def gl2 : PureDatum :=
  ofHom G₂ standardHomRat
    (by
      rw [standardHomRat_def]
      exact hasShimuraAdjointHodgeTypes_standardHom.comp_of_injective _
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom).1)
    (by
      rw [baseChangeMap_centerQuotientι_comp, IsCartanInvolutionAtI.iso_hom_comp_iff]
      exact isCartanInvolutionAtI_conjugationMap)
    (by
      refine ⟨fun Q f hf hQ h ↦ hQ <| augmentation_eq_bot_of_comp_standardHomRat
        (f ≫ (G₂).obj.centerQuotientι)
        ((G₂).obj.faithfullyFlat_centerQuotientι.injective.comp hf.injective) ?_⟩
      refine Eq.trans (Eq.trans ?_ (Category.assoc _ _ _)) h
      exact congrArg (· ≫ standardHomRat)
        ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _))

namespace gl2

/-- The real points of the group of `gl2` are the invertible real matrices. -/
def realPointsMulEquiv :
    HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ) ≃* GL (Fin 2) ℝ :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm.trans
      (GeneralLinear.pointsMulEquiv 2)

/-- The matrix of a real point of the group of `gl2` consists of its values at the matrix entries
of the generic rational matrix. -/
theorem realPointsMulEquiv_apply
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (i j : Fin 2) :
    realPointsMulEquiv g i j = g.ofConv (1 ⊗ₜ[ℚ] genericMatrix ℚ 2 i j) := by
  rw [genericMatrix_apply]
  refine (congrArg (fun M : GL (Fin 2) ℝ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    ((pointToGeneralLinear_apply ..).trans ?_)
  exact AlgHom.baseChangePointsMulEquiv_symm_apply ..

/-- Read in `O(GL₂, ℝ)`, a real point of the group of `gl2` has the same matrix. -/
private theorem pointsMulEquiv_mapDomain_inv
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) :
    GeneralLinear.pointsMulEquiv 2
        (BialgHom.mapDomain (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv.hom g) =
      realPointsMulEquiv g := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  refine (congrArg (fun M : GL (Fin 2) ℝ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    ((pointToGeneralLinear_apply ..).trans (Eq.trans ?_ (realPointsMulEquiv_apply g i j).symm))
  rw [genericMatrix_apply]
  exact (BialgHom.mapDomain_apply_apply _ _ _).trans
    (congrArg g.ofConv (coordinateHopfAlgebraBaseChangeIso_inv_X ℚ ℝ 2 i j))

/-- Transport of a conjugacy class of homomorphisms along an isomorphism of the source. -/
private def orbitEquiv {A B : _root_.CommHopfAlgCat.{0} ℝ} (e : A ≅ B)
    (h : B ⟶ _root_.CommHopfAlgCat.of ℝ S) {X : ShimuraData.ConjugacyClass A}
    (hX : X = ShimuraData.ConjugacyClass.ofHom (e.hom ≫ h)) :
    X.orbit ≃ MulAction.orbit (HopfAlgebra.points (R := ℝ) (H := B) (CommAlgCat.of ℝ ℝ)) h :=
  e.homFromEquiv.subtypeEquiv fun x ↦ by
    rw [hX, ShimuraData.ConjugacyClass.orbit_ofHom]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨BialgHom.mapDomain e.inv.hom g, ?_⟩
      refine Eq.trans ?_ (CommHopfAlgCat.Hom.comp_smul e.inv g (e.hom ≫ h)).symm
      rw [e.inv_hom_id_assoc]
    · rintro ⟨g, hg⟩
      refine ⟨BialgHom.mapDomain e.hom.hom g, ?_⟩
      refine (CommHopfAlgCat.Hom.comp_smul e.hom g h).symm.trans ?_
      exact (congrArg (e.hom ≫ ·) hg).trans (e.hom_inv_id_assoc x)

private theorem orbitEquiv_smul {A B : _root_.CommHopfAlgCat.{0} ℝ} (e : A ≅ B)
    (h : B ⟶ _root_.CommHopfAlgCat.of ℝ S) {X : ShimuraData.ConjugacyClass A}
    (hX : X = ShimuraData.ConjugacyClass.ofHom (e.hom ≫ h))
    (g : HopfAlgebra.points (R := ℝ) (H := A) (CommAlgCat.of ℝ ℝ)) (x : X.orbit) :
    orbitEquiv e h hX (g • x) = BialgHom.mapDomain e.inv.hom g • orbitEquiv e h hX x :=
  Subtype.ext (CommHopfAlgCat.Hom.comp_smul e.inv g x.val)

private theorem orbitEquiv_eq_mk {A B : _root_.CommHopfAlgCat.{0} ℝ} (e : A ≅ B)
    (h : B ⟶ _root_.CommHopfAlgCat.of ℝ S) {X : ShimuraData.ConjugacyClass A}
    (hX : X = ShimuraData.ConjugacyClass.ofHom (e.hom ≫ h)) (x : X.orbit)
    (hx : x.val = e.hom ≫ h) :
    orbitEquiv e h hX x =
      ⟨(1 : HopfAlgebra.points (R := ℝ) (H := B) (CommAlgCat.of ℝ ℝ)) • h,
        MulAction.mem_orbit _ _⟩ := by
  -- On underlying homomorphisms `orbitEquiv` is composition with `e.inv`.
  refine Subtype.ext ((congrArg (e.inv ≫ ·) hx).trans ?_)
  exact (e.inv_hom_id_assoc h).trans (one_smul _ h).symm

private theorem gl2_X : gl2.X = ShimuraData.ConjugacyClass.ofHom
    ((coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom ≫ standardHom) :=
  congrArg ShimuraData.ConjugacyClass.ofHom standardHomRat_def

/-- **The points of the datum `gl2` are `ℍ^± = ℂ ∖ ℝ`**, through `g h g⁻¹ ↦ g • i`, where `h` is
the standard homomorphism. -/
def pointEquiv : gl2.Point ≃ UpperLowerHalfPlane :=
  (orbitEquiv (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2) standardHom gl2_X).trans
    orbitStandardHomEquiv

/-- **The identification of the points of `gl2` with `ℍ^±` is `GL₂(ℝ)`-equivariant**, for
conjugation and the Möbius action. -/
@[simp]
theorem pointEquiv_smul
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (x : gl2.Point) :
    pointEquiv (g • x) = realPointsMulEquiv g • pointEquiv x :=
  (congrArg orbitStandardHomEquiv (orbitEquiv_smul _ _ gl2_X g x)).trans <|
    (orbitStandardHomEquiv_smul _ _).trans <|
      congrArg (· • pointEquiv x) (pointsMulEquiv_mapDomain_inv g)

/-- The standard homomorphism corresponds to the point `i`. -/
@[simp]
theorem pointEquiv_point :
    pointEquiv (ofHom.point _ _ _ _ _ : gl2.Point) = UpperLowerHalfPlane.I := by
  refine (congrArg orbitStandardHomEquiv
    (orbitEquiv_eq_mk _ _ gl2_X _
      ((ofHom.coe_point _ _ _ _ _).trans standardHomRat_def))).trans ?_
  rw [orbitStandardHomEquiv_mk, map_one, one_smul]

/-- **The quotient of the group of `gl2` by its center is `PGL₂`**, the
group on whose rational quotients axioms SV2 and SV3 for `gl2` are tested. -/
def centerQuotientIso :
    ProjectiveGeneralLinear.coordinateHopfAlgebra 2 ℚ ≅ gl2.G.obj.centerQuotient.obj :=
  ProjectiveGeneralLinear.generalLinearCenterQuotientIso 2 ℚ

/-- The identification of the center quotient with `PGL₂` commutes with the projections from
`GL₂`. -/
@[reassoc (attr := simp)]
theorem centerQuotientIso_hom_comp :
    centerQuotientIso.hom ≫ gl2.G.obj.centerQuotientι =
      ProjectiveGeneralLinear.conjugationMap 2 ℚ :=
  ProjectiveGeneralLinear.generalLinearCenterQuotientIso_hom_comp 2 ℚ

end gl2

end PureDatum

end Shimura

end TauCeti

end
