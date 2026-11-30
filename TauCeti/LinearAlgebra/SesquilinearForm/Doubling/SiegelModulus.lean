/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.SiegelParabolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant

/-!
# The modulus character of the Siegel parabolic of a doubled hermitian space

Let `E / F` be a quadratic étale algebra with involution `star` (formally: a commutative
`F`-algebra whose `star` has fixed ring `F` and which has a unit `t` with `star t = -t`), and let
`(V, h)` be a signed hermitian space over `E` of rank `n`. The Siegel parabolic `P = M N` of the
doubled space `V ⊕ (-V)` (`LinearMap.siegelParabolic`) has unipotent radical the maps `n(X)` for
the skew-adjoint endomorphisms `X` of `V`
(`LinearMap.mem_siegelRadical_iff_exists_siegelUnipotentHom`), an `F`-vector space of dimension
`n ^ 2` (`TauCeti.SignedHermitianSpace.skewAdjointSubmodule`,
`TauCeti.SignedHermitianSpace.finrank_skewAdjointSubmodule`).
A Levi element `m(a, d)`, acting by `d` on the diagonal, with multiplier `c ∈ F`,
`h (a x) (d y) = c h x y`, acts on it by conjugation, `m(a, d) n(X) m(a, d)⁻¹ = n(d X a⁻¹)`
(`TauCeti.SignedHermitianSpace.siegelLeviConj`). The modulus character of `P` is the absolute
value of the determinant of this action, and this file computes the determinant:

`det_F (X ↦ d X a⁻¹) = c ^ (-n ^ 2) * N_{E/F}(det d) ^ n`

(`TauCeti.SignedHermitianSpace.det_siegelLeviConj`). On the unitary group, `c = 1`, this is
`N_{E/F}(det Δ(m)) ^ n` for the restriction `Δ` to the diagonal. Here maps compose as functions.
With matrices acting on row vectors, as in Eischen–Harris–Li–Skinner, matrix products compose
maps in the opposite order, matrix conjugation `n ↦ m n m⁻¹` is the action of `m⁻¹`, and the
determinant becomes `c ^ (n ^ 2) * N_{E/F}(det d) ^ (-n)`
(`TauCeti.SignedHermitianSpace.det_siegelLeviConj_symm`): this is
`δ(m(B, λ)) = |λ|_F ^ (n ^ 2) |det B|_E ^ (-n)` before taking absolute values.

The proof chooses a basis and passes to the coordinates `X ↦ U [X]`, where `U` is the Gram
matrix of `h` rescaled to be hermitian. They identify the skew-adjoint endomorphisms with the
skew-hermitian matrices and the action with the scaled congruence `Y ↦ c⁻¹ C Y Cᴴ` for a matrix
`C` with `det C = det d`, whose determinant is `Matrix.det_smul_skewAdjointConjugate`.

## Main definitions

* `TauCeti.SignedHermitianSpace.skewAdjointSubmodule`: the skew-adjoint endomorphisms of a
  signed hermitian space, as an `F`-subspace.
* `TauCeti.SignedHermitianSpace.siegelLeviConj`: the action `X ↦ d X a⁻¹` of a Levi element of
  the Siegel parabolic on them.

## Main results

* `TauCeti.SignedHermitianSpace.finrank_skewAdjointSubmodule`: the skew-adjoint endomorphisms
  have dimension `n ^ 2` over `F`.
* `TauCeti.SignedHermitianSpace.siegelUnipotentHom_siegelLeviConj`: this action is conjugation in
  the Siegel parabolic.
* `TauCeti.SignedHermitianSpace.det_siegelLeviConj`: its determinant is
  `c ^ (-n ^ 2) * N_{E/F}(det d) ^ n`.
* `TauCeti.SignedHermitianSpace.det_siegelLeviConj_symm`: the determinant of the action of the
  inverse, `c ^ (n ^ 2) * N_{E/F}(det d) ^ (-n)`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.1–4.1.2.
* S. Gelbart, I. Piatetski-Shapiro and S. Rallis, *Explicit constructions of automorphic
  L-functions*, Lecture Notes in Math. 1254 (1987), Part A.
-/

public section

open Module Matrix

namespace TauCeti.SignedHermitianSpace

section SkewAdjoint

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] {ε : ℤˣ} (H : SignedHermitianSpace E V (starRingEnd E) ε)

omit [IsScalarTower F E V] in
private theorem star_algebraMap (r : F) : star (algebraMap F E r) = algebraMap F E r := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]

variable (F) in
/-- The skew-adjoint endomorphisms `X` of a signed hermitian space `(V, h)` over `E`,
`h (X x) y = -h x (X y)`, as a subspace over a ring `F` whose image in `E` is fixed by the
involution. -/
def skewAdjointSubmodule : Submodule F (Module.End E V) where
  toAddSubmonoid := H.form.skewAdjointAddSubgroup.toAddSubmonoid
  smul_mem' r X hX := by
    rw [AddSubgroup.mem_carrier, LinearMap.mem_skewAdjointAddSubgroup_iff] at hX ⊢
    intro x y
    simp only [LinearMap.smul_apply, ← algebraMap_smul E r, LinearMap.map_smulₛₗ,
      starRingEnd_apply, star_algebraMap, hX, smul_neg, RingHom.id_apply]

@[simp]
theorem mem_skewAdjointSubmodule_iff {X : Module.End E V} :
    X ∈ H.skewAdjointSubmodule F ↔ X ∈ H.form.skewAdjointAddSubgroup :=
  Iff.rfl

omit [Module F V] [IsScalarTower F E V] in
/-- If `h (a x) (d y) = c h x y` for a scalar `c ∈ F`, then also `h (d x) (a y) = c h x y`. -/
private theorem form_apply_apply_swap {a d : V ≃ₗ[E] V} {c : Fˣ}
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (x y : V) :
    H.form (d x) (a y) = c • H.form x y := by
  have hc (z : E) : c • z = algebraMap F E c * z := by rw [Units.smul_def, Algebra.smul_def]
  rw [H.form_swap (a y), h, hc, hc, map_mul, starRingEnd_apply (algebraMap F E _), star_algebraMap,
    H.form_swap y x, mul_smul_comm]

omit [Module F V] [IsScalarTower F E V] [StarMul F] [TrivialStar F] [StarModule F E] in
/-- If `m(a, d)` has multiplier `c`, `h (a x) (d y) = c h x y`, then `m(a⁻¹, d⁻¹)` has
multiplier `c⁻¹`. -/
theorem form_symm_apply_symm_apply {a d : V ≃ₗ[E] V} {c : Fˣ}
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (x y : V) :
    H.form (a.symm x) (d.symm y) = c⁻¹ • H.form x y := by
  conv_rhs => rw [← a.apply_symm_apply x, ← d.apply_symm_apply y, h, inv_smul_smul]

variable (F) in
/-- The conjugation action `X ↦ d X a⁻¹` of a Levi element `m(a, d)` of the Siegel parabolic of
`V ⊕ (-V)` with multiplier `c ∈ F`, `h (a x) (d y) = c h x y`, on the skew-adjoint endomorphisms
of `V`. These are the coordinates `X` of the unipotent radical `n(X)`, and
`m(a, d) n(X) m(a, d)⁻¹ = n(d X a⁻¹)` (`siegelUnipotentHom_siegelLeviConj`), so this is the
adjoint action of the Levi factor on the unipotent radical. -/
def siegelLeviConj (a d : V ≃ₗ[E] V) (c : Fˣ) (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    H.skewAdjointSubmodule F →ₗ[F] H.skewAdjointSubmodule F :=
  (LinearMap.mulLeft F (d : Module.End E V) ∘ₗ
    LinearMap.mulRight F (a.symm : Module.End E V)).restrict fun X hX ↦ by
    rw [mem_skewAdjointSubmodule_iff, LinearMap.mem_skewAdjointAddSubgroup_iff] at hX ⊢
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_apply_eq_comp, LinearEquiv.coe_coe]
    calc H.form (d (X (a.symm x))) y = H.form (d (X (a.symm x))) (a (a.symm y)) := by
          rw [a.apply_symm_apply]
      _ = c • H.form (X (a.symm x)) (a.symm y) := form_apply_apply_swap H h _ _
      _ = -(c • H.form (a.symm x) (X (a.symm y))) := by rw [hX, smul_neg]
      _ = -H.form x (d (X (a.symm y))) := by rw [← h, a.apply_symm_apply]

@[simp]
theorem coe_siegelLeviConj_apply (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (X : H.skewAdjointSubmodule F) :
    (H.siegelLeviConj F a d c h X : Module.End E V) =
      (d : Module.End E V) ∘ₗ (X : Module.End E V) ∘ₗ (a.symm : Module.End E V) :=
  (rfl)

/-- The action `siegelLeviConj` is conjugation in the Siegel parabolic:
`m(a, d) n(X) m(a, d)⁻¹ = n(d X a⁻¹)`. -/
theorem siegelUnipotentHom_siegelLeviConj [Invertible (2 : E)] (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) (X : H.skewAdjointSubmodule F) :
    siegelUnipotentHom E V (.ofAdd (H.siegelLeviConj F a d c h X : Module.End E V)) =
      siegelLeviHom E V (a, d) * siegelUnipotentHom E V (.ofAdd (X : Module.End E V)) *
        (siegelLeviHom E V (a, d))⁻¹ := by
  rw [coe_siegelLeviConj_apply, siegelLeviHom_mul_siegelUnipotentHom_mul_inv]

end SkewAdjoint

section Determinant

variable {E V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of `h (f ·) (g ·)` in a basis is `[f]ᴴ G [g]`. -/
private theorem conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix (b : Basis ι E V)
    (f g : Module.End E V) :
    (LinearMap.toMatrix b b f)ᴴ * LinearMap.toMatrix₂ b b H.form * LinearMap.toMatrix b b g =
      Matrix.of fun i j ↦ H.form (f (b i)) (g (b j)) := by
  have := LinearMap.toMatrix₂Aux_mul_map_basis_toMatrixₛₗ H.form b b (f ∘ b) (g ∘ b)
  rw [LinearMap.toMatrix₂Aux_eq, RingHom.coe_id, Matrix.map_id, ← transpose_map,
    show (starRingEnd E : E → E) = star from funext starRingEnd_apply] at this
  rw [LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_eq_basisToMatrix, conjTranspose]
  rw [this]
  ext i j
  simp [LinearMap.toMatrix₂Aux_apply]

/-- A unit `u` with `star u = ε • u`, rescaling an `ε`-hermitian form to a hermitian one. -/
private theorem exists_unit_star_eq_smul {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E) (ε : ℤˣ) :
    ∃ u : Eˣ, star (u : E) = ε • (u : E) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨t, by simpa using skewAdjoint.mem_iff.1 ht⟩

/-- The conjugate transpose of the Gram matrix of an `ε`-hermitian form is `ε` times itself. -/
private theorem conjTranspose_toMatrix₂ (b : Basis ι E V) :
    (LinearMap.toMatrix₂ b b H.form)ᴴ = ε • LinearMap.toMatrix₂ b b H.form := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, H.form_swap (b j) (b i)]

/-- Rescaling the Gram matrix by a unit `u` with `star u = ε • u` makes it hermitian. -/
private theorem conjTranspose_smul_toMatrix₂ (b : Basis ι E V) {u : Eˣ}
    (hu : star (u : E) = ε • (u : E)) :
    ((u : E) • LinearMap.toMatrix₂ b b H.form)ᴴ = (u : E) • LinearMap.toMatrix₂ b b H.form := by
  rw [conjTranspose_smul, hu, conjTranspose_toMatrix₂]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- An endomorphism is skew-adjoint exactly when it is so on a basis. -/
private theorem mem_skewAdjointAddSubgroup_iff_basis (b : Basis ι E V) (X : Module.End E V) :
    X ∈ H.form.skewAdjointAddSubgroup ↔
      ∀ i j, H.form (X (b i)) (b j) = -H.form (b i) (X (b j)) := by
  rw [LinearMap.mem_skewAdjointAddSubgroup_iff]
  refine ⟨fun h i j ↦ h _ _, fun h x y ↦ ?_⟩
  have : H.form.comp X = -H.form.compl₂ X := LinearMap.ext_basis b b fun i j ↦ by simpa using h i j
  simpa using LinearMap.congr_fun₂ this x y

variable {F : Type*} [CommRing F] [StarMul F] [TrivialStar F] [Algebra F E] [StarModule F E]
  [Module F V] [IsScalarTower F E V]

/-- In a basis, with `U = u • G` the Gram matrix rescaled to be hermitian, an endomorphism `X` is
skew-adjoint exactly when `U [X]` is skew-hermitian. -/
private theorem mem_skewAdjointSubmodule_iff_mul_toMatrix_mem (b : Basis ι E V) {u : Eˣ}
    (hu : star (u : E) = ε • (u : E)) (X : Module.End E V) :
    X ∈ H.skewAdjointSubmodule F ↔
      (u : E) • LinearMap.toMatrix₂ b b H.form * LinearMap.toMatrix b b X ∈
        skewAdjoint (Matrix ι ι E) := by
  have h₁ := conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix H b X 1
  have h₂ := conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix H b 1 X
  simp only [LinearMap.toMatrix_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    one_apply_eq_self] at h₁ h₂
  rw [mem_skewAdjointSubmodule_iff, mem_skewAdjointAddSubgroup_iff_basis H b,
    skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_smul_toMatrix₂ H b hu, Matrix.mul_smul,
    smul_mul_assoc, ← smul_neg, u.isUnit.smul_left_cancel, h₁, h₂, ← Matrix.ext_iff]
  simp

/-- **Hermitian coordinates on the skew-adjoint endomorphisms.** In a basis, with `U = u G` the
Gram matrix rescaled by a unit `u`, `star u = ε u`, to be hermitian, `X ↦ U [X]` is an `F`-linear
equivalence from the skew-adjoint endomorphisms onto the skew-hermitian matrices. -/
private theorem exists_skewAdjointSubmodule_equiv [IsArtinianRing E] {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (b : Basis ι E V) :
    ∃ (u : Eˣ) (U : (Matrix ι ι E)ˣ)
      (e : H.skewAdjointSubmodule F ≃ₗ[F] skewAdjoint.submodule F (Matrix ι ι E)),
      (U : Matrix ι ι E) = (u : E) • LinearMap.toMatrix₂ b b H.form ∧
      (U : Matrix ι ι E)ᴴ = U ∧ ∀ X, (e X : Matrix ι ι E) = U * LinearMap.toMatrix b b X := by
  obtain ⟨u, hu⟩ := exists_unit_star_eq_smul ht ε
  have hUunit : IsUnit ((u : E) • LinearMap.toMatrix₂ b b H.form) := by
    simpa [Units.smul_def] using
      (isUnit_smul_iff u (LinearMap.toMatrix₂ b b H.form)).2 (H.isUnit_toMatrix₂ b)
  set U := hUunit.unit
  have hU : (U : Matrix ι ι E) = (u : E) • LinearMap.toMatrix₂ b b H.form := hUunit.unit_spec
  let Φ : Module.End E V ≃ₗ[F] Matrix ι ι E :=
    ((LinearMap.toMatrix b b).trans (U.mulLeftLinearEquiv E (Matrix ι ι E))).restrictScalars F
  have hΦ (X : Module.End E V) : Φ X = (U : Matrix ι ι E) * LinearMap.toMatrix b b X := rfl
  have hmap : (H.skewAdjointSubmodule F).map (Φ : Module.End E V →ₗ[F] Matrix ι ι E) =
      skewAdjoint.submodule F (Matrix ι ι E) := by
    ext P
    rw [Submodule.mem_map_equiv, mem_skewAdjointSubmodule_iff_mul_toMatrix_mem H b hu, ← hU,
      ← hΦ, LinearEquiv.apply_symm_apply]
    -- membership in `skewAdjoint.submodule` is by definition membership in `skewAdjoint`
    exact Iff.rfl
  exact ⟨u, U, Φ.ofSubmodules _ _ hmap, hU, by rw [hU, conjTranspose_smul_toMatrix₂ H b hu],
    fun X ↦ Φ.ofSubmodules_apply hmap X⟩

/-- The conjugation `M ↦ D M A'` in the coordinates `P = U M`, for a hermitian unit `U` with
`Dᴴ U A = c U` and `A A' = 1`, is the scaled congruence `P ↦ c⁻¹ C P Cᴴ` by `C = U D U⁻¹`. -/
private theorem mul_mul_mul_eq_smul_mul_mul_conjTranspose (U : (Matrix ι ι E)ˣ)
    (hU : (U : Matrix ι ι E)ᴴ = U) {A A' D : Matrix ι ι E} (hA : A * A' = 1) (c : Eˣ)
    (hD : Dᴴ * (U : Matrix ι ι E) * A = (c : E) • (U : Matrix ι ι E)) (M : Matrix ι ι E) :
    (U : Matrix ι ι E) * (D * M * A') =
      ((c⁻¹ : Eˣ) : E) • ((U : Matrix ι ι E) * D * (↑U⁻¹ : Matrix ι ι E) *
        ((U : Matrix ι ι E) * M) * ((U : Matrix ι ι E) * D * (↑U⁻¹ : Matrix ι ι E))ᴴ) := by
  have hUinv : (↑U⁻¹ : Matrix ι ι E)ᴴ = ↑U⁻¹ :=
    calc (↑U⁻¹ : Matrix ι ι E)ᴴ
        = (↑U⁻¹ : Matrix ι ι E)ᴴ * ((U : Matrix ι ι E)ᴴ * ↑U⁻¹) := by
          rw [hU, U.mul_inv, Matrix.mul_one]
      _ = ((U : Matrix ι ι E) * ↑U⁻¹)ᴴ * ↑U⁻¹ := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = ↑U⁻¹ := by rw [U.mul_inv, conjTranspose_one, Matrix.one_mul]
  have hC : ((U : Matrix ι ι E) * D * (↑U⁻¹ : Matrix ι ι E))ᴴ = (c : E) • A' :=
    calc ((U : Matrix ι ι E) * D * (↑U⁻¹ : Matrix ι ι E))ᴴ
        = ↑U⁻¹ * (Dᴴ * (U : Matrix ι ι E) * A * A') := by
          rw [Matrix.mul_assoc _ A, hA, Matrix.mul_one, conjTranspose_mul, conjTranspose_mul, hU,
            hUinv]
      _ = (c : E) • A' := by
          rw [hD, smul_mul_assoc, Matrix.mul_smul, ← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
  rw [hC, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

end Determinant

section Modulus

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : F)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)

omit [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V] [Module.Free E V]
  [Module.Finite E V] in
/-- A quadratic algebra over a field is artinian. -/
private theorem isArtinianRing_of_mem_skewAdjoint
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) : IsArtinianRing E := by
  have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  exact IsArtinianRing.of_finite F E

/-- The skew-adjoint endomorphisms of a signed hermitian space of rank `n` over a quadratic étale
algebra `E / F` form an `F`-vector space of dimension `n ^ 2`. -/
theorem finrank_skewAdjointSubmodule
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) : finrank F (H.skewAdjointSubmodule F) = finrank E V ^ 2 := by
  classical
  have := isArtinianRing_of_mem_skewAdjoint hfix ht
  obtain ⟨-, -, e, -⟩ :=
    H.exists_skewAdjointSubmodule_equiv (F := F) ht (Module.Free.chooseBasis E V)
  rw [e.finrank_eq, Matrix.finrank_skewAdjoint_submodule F E _ hfix ht,
    Module.finrank_eq_card_chooseBasisIndex]

omit [Module.Free E V] [Module.Finite E V] in
/-- `det_siegelLeviConj` in a chosen basis. -/
private theorem det_siegelLeviConj_of_basis
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) {ι : Type*} [Fintype ι] (b : Basis ι E V)
    (a d : V ≃ₗ[E] V) (c : Fˣ) (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a d c h) =
      (c : F)⁻¹ ^ Fintype.card ι ^ 2 *
        Algebra.norm F (LinearMap.det (d : Module.End E V)) ^ Fintype.card ι := by
  classical
  have := isArtinianRing_of_mem_skewAdjoint hfix ht
  obtain ⟨u, U, e, hU, hUH, he⟩ := H.exists_skewAdjointSubmodule_equiv (F := F) ht b
  -- the Levi condition in coordinates: `[d]ᴴ U [a] = c U`
  have hD : (LinearMap.toMatrix b b d)ᴴ * (U : Matrix ι ι E) * LinearMap.toMatrix b b a =
      ((Units.map (algebraMap F E) c : Eˣ) : E) • (U : Matrix ι ι E) := by
    rw [hU, Matrix.mul_smul, smul_mul_assoc, conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix,
      smul_comm]
    congr 1
    ext i j
    simp [LinearMap.toMatrix₂_apply, form_apply_apply_swap H h, Units.smul_def, Algebra.smul_def]
  have hA : LinearMap.toMatrix b b a * LinearMap.toMatrix b b a.symm = 1 := by
    rw [← LinearMap.toMatrix_mul, ← LinearEquiv.coe_toLinearMap_mul, LinearEquiv.mul_eq_trans,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  set C : Matrix ι ι E :=
    (U : Matrix ι ι E) * LinearMap.toMatrix b b d * ((U⁻¹ : (Matrix ι ι E)ˣ) : Matrix ι ι E)
  -- in these coordinates the action is the scaled congruence by `C`
  have hconj : H.siegelLeviConj F a d c h =
      (e.symm : _ →ₗ[F] _) ∘ₗ ((c : F)⁻¹ • skewAdjointConjugate F C) ∘ₗ
        (e.symm.symm : _ →ₗ[F] _) := by
    refine LinearMap.ext fun X ↦ e.injective (Subtype.ext ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, LinearMap.smul_apply, Submodule.coe_smul,
      coe_skewAdjointConjugate_apply, he, coe_siegelLeviConj_apply]
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      ← Matrix.mul_assoc (LinearMap.toMatrix b b d),
      mul_mul_mul_eq_smul_mul_mul_conjTranspose U hUH hA _ hD, ← algebraMap_smul E]
    simp [C]
  rw [hconj, LinearMap.det_conj, det_smul_skewAdjointConjugate hfix ht, det_units_conj,
    LinearMap.det_toMatrix]

/-- **The determinant of the Levi action on the Siegel radical.** For a quadratic étale algebra
`E / F` and a signed hermitian space `V` over `E` of rank `n`, the conjugation `X ↦ d X a⁻¹` of a
Levi element `m(a, d)` with multiplier `c` on the skew-adjoint endomorphisms of `V` has
`F`-determinant `c ^ (-n ^ 2) * N_{E/F}(det d) ^ n`. Its absolute value is the modulus character
of the Siegel parabolic of `V ⊕ (-V)` at `m(a, d)`. -/
theorem det_siegelLeviConj (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E))
    {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E) (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a d c h) =
      (c : F)⁻¹ ^ finrank E V ^ 2 *
        Algebra.norm F (LinearMap.det (d : Module.End E V)) ^ finrank E V := by
  classical
  rw [Module.finrank_eq_card_chooseBasisIndex,
    H.det_siegelLeviConj_of_basis hfix ht (Module.Free.chooseBasis E V)]

/-- **The modulus in the row-vector convention.** For matrices acting on row vectors, products
compose maps in the opposite order, so the matrix conjugation `n ↦ m n m⁻¹` is
`n ↦ m⁻¹ ∘ n ∘ m` on maps: the action of `m(a, d)⁻¹ = m(a⁻¹, d⁻¹)`, of multiplier `c⁻¹`, on the
radical. Its `F`-determinant is `c ^ (n ^ 2) * N(det d)⁻¹ ^ n`, which is
`δ(m(B, λ)) = |λ| ^ (n ^ 2) |det B|_E ^ (-n)` before absolute values. -/
theorem det_siegelLeviConj_symm
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (a d : V ≃ₗ[E] V) (c : Fˣ)
    (h : ∀ x y, H.form (a x) (d y) = c • H.form x y) :
    LinearMap.det (H.siegelLeviConj F a.symm d.symm c⁻¹ (H.form_symm_apply_symm_apply h)) =
      (c : F) ^ finrank E V ^ 2 *
        (Algebra.norm F (LinearMap.det (d : Module.End E V)))⁻¹ ^ finrank E V := by
  rw [det_siegelLeviConj H hfix ht, Units.val_inv_eq_inv_val, inv_inv, ← LinearEquiv.coe_det,
    LinearEquiv.det_symm, map_inv, map_units_inv, LinearEquiv.coe_det]

end Modulus

end TauCeti.SignedHermitianSpace
