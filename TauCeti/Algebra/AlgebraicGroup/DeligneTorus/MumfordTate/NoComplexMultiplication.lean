/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.ComplexMultiplication
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.LinearCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.Geometry.Hodge.WeightOne.EllipticEndomorphisms
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.LieSubalgebraFinTwo

/-!
# The Mumford–Tate group of an elliptic curve without complex multiplication

Let `E = ℂ/Λ` be a complex elliptic curve, and choose an `ℝ`-basis `b` of `ℂ` spanning the
rational structure `Λ ⊗ ℚ` of `H₁(E, ℚ)`. The Deligne torus acts on `H₁(E, ℝ) = ℂ` through the
tautological representation, and in the basis `b` this is the homomorphism `h_b : S → GL_{2,ℝ}`
(`TauCeti.DeligneTorus.comoduleDeligneHom`). This file proves that if `E` has no complex
multiplication, that is, if multiplication by a non-real complex number never has a rational
matrix in the basis `b`, then the Mumford–Tate group of `h_b` is all of `GL₂`
(`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot`). For `ℂ/(ℤ + ℤτ)` this
holds exactly when `τ` satisfies no rational quadratic relation
(`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot_iff`). Together with
`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal`, the
complex multiplication case, this classifies the Mumford–Tate groups of elliptic curves.

## The argument

The argument runs through Lie algebras. In characteristic zero a closed subgroup of the
geometrically connected group `GL₂` with the whole Lie algebra `𝔤𝔩₂` is `GL₂` itself
(`TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero`), so it suffices to show that the
rational Lie algebra `L ⊆ 𝔤𝔩₂(ℚ)` of the Mumford–Tate group is everything.

The tangent vector `w ∈ ℂ = Lie(S)` is the dual-number point `1 + ε w` of `S`, which acts on
`ℝ[ε] ⊗ ℂ` by `1 + ε w`. Its image in `GL₂(ℝ[ε])` is `1 + ε M_w`, for `M_w` the matrix of
multiplication by `w` in the basis `b`, and it kills the Mumford–Tate ideal. So `M_w` is a real
tangent vector of the Mumford–Tate group
(`TauCeti.DeligneTorus.tangentLinearEquivMatrix_symm_mem_lieSubalgebra_mumfordTateHopfIdeal`).
Composing with a `ℚ`-linear form `π : ℝ → ℚ` gives a rational tangent vector
(`TauCeti.HopfIdeal.mapValueLinear_mem_lieSubalgebra`): `M_w.map π ∈ L`.

Taking `w = 1` shows `1 ∈ L`, and `J = M_i` is a complex structure, `J * J = -1`. A rational
matrix commuting with `J` is the matrix of a `ℂ`-linear map, multiplication by some `α`, which
is real by hypothesis; so it is scalar. The computation in `𝔤𝔩₂` of
`TauCeti.eq_top_of_forall_map_mem_of_mul_self_eq_neg_one` then shows `L = 𝔤𝔩₂(ℚ)`.

## Main declarations

* `TauCeti.DeligneTorus.tangentLinearEquivMatrix_symm_mem_lieSubalgebra_mumfordTateHopfIdeal`:
  the matrix of multiplication by `w ∈ ℂ` is a real tangent vector of the Mumford–Tate group.
* `TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot`: without complex
  multiplication the Mumford–Tate group is `GL₂`.
* `TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot_iff`: for `ℂ/(ℤ + ℤτ)`, the
  Mumford–Tate group is `GL₂` exactly when `τ` satisfies no rational quadratic relation.

## References

* J. S. Milne, *Shimura varieties and moduli*, §6, Propositions 6.3–6.4 and Corollary 6.5,
  pp. 494–495.
* J. S. Milne, *Introduction to Shimura varieties*, §2, the aside after Definition 2.16, p. 31.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 10 (Lie algebras and smoothness).
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
  TrivSqZeroExt
open scoped TensorProduct DualNumber

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DeligneTorus

/-- `O(S)` as a `ℚ`-algebra through `ℝ`, the target of the rational coordinate maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

private local instance : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-! ### Tangent vectors of the Deligne torus -/

/-- The unit `1 + w ⊗ ε` of `ℂ ⊗ ℝ[ε]`, the dual-number point of `S` with tangent vector `w`. -/
private noncomputable def dualNumberUnit (w : ℂ) : (ℂ ⊗[ℝ] ℝ[ε])ˣ where
  val := 1 + w ⊗ₜ ε
  inv := 1 - w ⊗ₜ ε
  val_inv := by
    have hx : (w ⊗ₜ[ℝ] (ε : ℝ[ε])) * (w ⊗ₜ ε) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero]
    linear_combination -hx
  inv_val := by
    have hx : (w ⊗ₜ[ℝ] (ε : ℝ[ε])) * (w ⊗ₜ ε) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero]
    linear_combination -hx

/-- The dual-number point `1 + ε w` of `S` acts on `ℝ[ε] ⊗ ℂ` by `1 ⊗ v ↦ 1 ⊗ v + ε ⊗ w v`. -/
private theorem endOfPoint_dualNumberUnit (w v : ℂ) :
    letI := tautologicalComodule
    Comodule.endOfPoint ℂ ((pointsMulEquiv ℝ[ε]).symm (dualNumberUnit w)).ofConv
        ((1 : ℝ[ε]) ⊗ₜ[ℝ] v) =
      (1 : ℝ[ε]) ⊗ₜ v + ε ⊗ₜ (w * v) := by
  let _ := tautologicalComodule
  apply (Algebra.TensorProduct.comm ℝ ℝ[ε] ℂ).injective
  rw [comm_endOfPoint_tautologicalComodule, MulEquiv.apply_symm_apply]
  simp [dualNumberUnit, add_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The dual-number point `1 + ε w` of `S` sends the coefficient matrix of the tautological
representation in the basis `b` to `1 + ε M_w`, for `M_w` the matrix of multiplication by `w`. -/
private theorem dualNumberUnit_coefficientMatrix (b : Module.Basis (Fin 2) ℝ ℂ) (w : ℂ)
    (i j : Fin 2) :
    letI := tautologicalComodule
    ((pointsMulEquiv ℝ[ε]).symm (dualNumberUnit w)).ofConv
        (Comodule.coefficientMatrix (C := S) b i j) =
      inl (if i = j then 1 else 0) + inr (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w) i j) := by
  let _ := tautologicalComodule
  have h := congrFun (congrFun (Comodule.toMatrix_endOfPoint (C := S) b
    ((pointsMulEquiv ℝ[ε]).symm (dualNumberUnit w)).ofConv) i) j
  rw [Matrix.map_apply] at h
  rw [← h, LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, endOfPoint_dualNumberUnit,
    map_add, Finsupp.add_apply, Module.Basis.baseChange_repr_tmul,
    Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self, LinearMap.toMatrix_apply,
    LinearMap.mulLeft_apply, Finsupp.single_apply]
  ext <;> by_cases hij : i = j <;> simp [hij, eq_comm]

/-! ### Real tangent vectors of the Mumford–Tate group -/

section Tautological

variable (b : Module.Basis (Fin 2) ℝ ℂ)

/-- **The real Lie algebra of the Mumford–Tate group contains the image of `Lie(S) = ℂ`.** For an
`ℝ`-basis `b` of `ℂ` and `w ∈ ℂ`, the matrix of multiplication by `w` in the basis `b` is a real
tangent vector of the Mumford–Tate group of the tautological representation in that basis. -/
theorem tangentLinearEquivMatrix_symm_mem_lieSubalgebra_mumfordTateHopfIdeal (w : ℂ) :
    letI := tautologicalComodule
    (tangentLinearEquivMatrix (R := ℚ) (B := ℝ) 2).symm
        (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w)) ∈
      (mumfordTateHopfIdeal (comoduleDeligneHom b)).lieSubalgebra (B := ℝ) := by
  let _ := tautologicalComodule
  set D := (tangentLinearEquivMatrix (R := ℚ) (B := ℝ) 2).symm
    (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w))
  have hD (i j : Fin 2) : Bialgebra.CounitAlgebra.algEquivSelf ℚ _ ℝ (D (genericMatrix ℚ 2 i j)) =
      LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w) i j := by
    rw [genericMatrix_apply, ← tangentMatrix_apply, ← tangentLinearEquivMatrix_apply,
      LinearEquiv.apply_symm_apply]
  -- the point `1 + ε D` of `GL₂` is the image under `h_b` of the point `1 + ε w` of `S`
  have hpt : D.dualNumberPoint.ofConv =
      (((pointsMulEquiv ℝ[ε]).symm (dualNumberUnit w)).ofConv.toRingHom.comp
        (rationalCoordinateMap (comoduleDeligneHom b))).toRatAlgHom := by
    refine coordinateHopfAlgebra_algHom_ext ℚ 2 fun i j ↦ ?_
    rw [Derivation.dualNumberPoint_apply, coordinateHopfAlgebra_counit_X, ← genericMatrix_apply,
      hD, RingHom.toRatAlgHom_apply, RingHom.comp_apply,
      rationalCoordinateMap_comoduleDeligneHom_genericMatrix, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, dualNumberUnit_coefficientMatrix]
    by_cases hij : i = j <;> simp [hij]
  rw [HopfIdeal.mem_lieSubalgebra_iff]
  intro x hx
  have hx0 : rationalCoordinateMap (comoduleDeligneHom b) x = 0 := by
    rw [rationalCoordinateMap_apply]
    exact mem_rationalCoordinateKernel.mp
      (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _ hx)
  have h := congrArg (fun φ ↦ (φ x).snd) hpt
  simp only [Derivation.dualNumberPoint_apply, snd_add, snd_inl, snd_inr, zero_add,
    RingHom.toRatAlgHom_apply, RingHom.comp_apply, hx0, map_zero, snd_zero] at h
  exact (Bialgebra.CounitAlgebra.algEquivSelf ℚ _ ℝ).injective (h.trans (map_zero _).symm)

/-- For a `ℚ`-linear form `π : ℝ → ℚ`, the rational matrix `M_w.map π` lies in the rational Lie
algebra of the Mumford–Tate group, read as matrices. -/
private theorem map_toMatrix_mulLeft_mem (w : ℂ) (π : ℝ →ₗ[ℚ] ℚ) :
    letI := tautologicalComodule
    (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w)).map π ∈
      ((mumfordTateHopfIdeal (comoduleDeligneHom b)).lieSubalgebra (B := ℚ)).toSubmodule.map
        (tangentMatrix (R := ℚ) (B := ℚ) 2) := by
  let _ := tautologicalComodule
  refine Submodule.mem_map.mpr ⟨Derivation.mapValueLinear π
    ((tangentLinearEquivMatrix (R := ℚ) (B := ℝ) 2).symm
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ w))),
    HopfIdeal.mapValueLinear_mem_lieSubalgebra _ π
      (tangentLinearEquivMatrix_symm_mem_lieSubalgebra_mumfordTateHopfIdeal b w), ?_⟩
  ext i j
  rw [tangentMatrix_apply, Derivation.algEquivSelf_mapValueLinear_apply, ← tangentMatrix_apply,
    ← tangentLinearEquivMatrix_apply, LinearEquiv.apply_symm_apply, Matrix.map_apply]

/-- A real matrix commuting with the matrix of multiplication by `i` is the matrix of
multiplication by a complex number: the matrix of a `ℂ`-linear endomorphism of `ℂ`. -/
private theorem eq_toMatrix_mulLeft_of_commute {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Commute A (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ Complex.I))) :
    A = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (Matrix.toLin b b A 1)) := by
  set T := Matrix.toLin b b A
  have hT : T ∘ₗ LinearMap.mulLeft ℝ Complex.I = LinearMap.mulLeft ℝ Complex.I ∘ₗ T := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin]
    exact hA.eq
  have hTI : T Complex.I = Complex.I * T 1 := by
    simpa using LinearMap.congr_fun hT 1
  have hTz : T = LinearMap.mulLeft ℝ (T 1) := by
    refine LinearMap.ext fun z ↦ ?_
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    rw [LinearMap.mulLeft_apply, hz, map_add, map_smul, map_smul, hTI, Complex.real_smul,
      Complex.real_smul, Complex.real_smul, Complex.real_smul]
    ring
  rw [← hTz, LinearMap.toMatrix_toLin]

/-- The matrix of multiplication by `i` squares to `-1`. -/
private theorem toMatrix_mulLeft_I_mul_self :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ Complex.I) *
        LinearMap.toMatrix b b (LinearMap.mulLeft ℝ Complex.I) = -1 := by
  rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, Complex.I_mul_I]
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- Without complex multiplication, a rational matrix commuting with the matrix of
multiplication by `i` is scalar: it is the matrix of multiplication by a real number. -/
private theorem mem_range_scalar_of_commute
    (h : ∀ (α : ℂ) (A : Matrix (Fin 2) (Fin 2) ℚ),
      A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α) → α.im = 0)
    {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : Commute (A.map (algebraMap ℚ ℝ))
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ Complex.I))) :
    A ∈ Set.range (Matrix.scalar (Fin 2)) := by
  have hα := eq_toMatrix_mulLeft_of_commute b hA
  set α := Matrix.toLin b b (A.map (algebraMap ℚ ℝ)) 1
  have hαim := h α A hα
  have hre : LinearMap.mulLeft ℝ α = α.re • LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply, Complex.real_smul]
    congr 1
    exact Complex.ext (by simp) (by simp [hαim])
  rw [hre, map_smul, LinearMap.toMatrix_id] at hα
  have hent (i j : Fin 2) : (A i j : ℝ) = α.re * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    simpa using congrFun (congrFun hα i) j
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h00 := hent 0 0
  have h11 := hent 1 1
  simp only [Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero,
    Matrix.one_apply_eq, mul_zero, mul_one, Rat.cast_eq_zero] at h01 h10 h00 h11
  exact mem_range_scalar_fin_two_iff.mpr ⟨h01, h10, by exact_mod_cast h00.trans h11.symm⟩

/-- **Without complex multiplication, the Mumford–Tate group of an elliptic curve is `GL₂`.** Let
`b` be an `ℝ`-basis of `ℂ` such that multiplication by a non-real complex number never has a
rational matrix in the basis `b`: the lattice spanned by `b` has no complex multiplication. Then the
Mumford–Tate group of the tautological representation of `S` in the basis `b` is all of `GL₂`. -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot
    (h : ∀ (α : ℂ) (A : Matrix (Fin 2) (Fin 2) ℚ),
      A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α) → α.im = 0) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) = ⊥ := by
  let _ := tautologicalComodule
  set I := mumfordTateHopfIdeal (comoduleDeligneHom b)
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℚ 2) I ?_
  set L := (I.lieSubalgebra (B := ℚ)).toSubmodule.map (tangentMatrix (R := ℚ) (B := ℚ) 2)
  -- a `ℚ`-linear form `π₀ : ℝ → ℚ` with `π₀ 1 = 1`
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have hπ₀1 : π₀ 1 = 1 := by simpa using LinearMap.congr_fun hπ₀ 1
  have hL : L = ⊤ := by
    refine eq_top_of_forall_map_mem_of_mul_self_eq_neg_one (k := ℚ) (K := ℝ)
      (fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]) ?_ ?_ (toMatrix_mulLeft_I_mul_self b)
      (map_toMatrix_mulLeft_mem b Complex.I) ?_
    · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
      exact ⟨⁅d, e⁆, LieSubalgebra.lie_mem _ hd he, by
        rw [tangentMatrix_lie, LieRing.of_associative_ring_bracket]⟩
    · have h1 := map_toMatrix_mulLeft_mem b 1 π₀
      rwa [LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) hπ₀1] at h1
    · exact fun A _ hA ↦ mem_range_scalar_of_commute b h hA
  rw [eq_top_iff]
  intro d _
  obtain ⟨d', hd', hdd'⟩ := Submodule.mem_map.mp (hL ▸ Submodule.mem_top :
    tangentMatrix (R := ℚ) (B := ℚ) 2 d ∈ L)
  have hdd : d' = d := (tangentLinearEquivMatrix (R := ℚ) (B := ℚ) 2).injective (by
    rwa [tangentLinearEquivMatrix_apply, tangentLinearEquivMatrix_apply])
  rwa [← hdd]

/-- If multiplication by `α` has a rational matrix in the `ℝ`-basis `(1, τ)` of `ℂ`, it preserves
`ℚ + ℚτ`: it is a rational Hodge endomorphism of `ℂ/(ℤ + ℤτ)`. -/
private theorem mem_ellipticHodgeEndomorphisms_of_map_eq_toMatrix_mulLeft {τ α : ℂ}
    (hb0 : b 0 = 1) (hb1 : b 1 = τ) {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    α ∈ ellipticHodgeEndomorphisms τ := by
  have hcol (j : Fin 2) : α * b j = (A 0 j : ℂ) + (A 1 j : ℂ) * τ := by
    have hrepr (i : Fin 2) : b.repr (α * b j) i = (A i j : ℝ) := by
      simpa [LinearMap.toMatrix_apply] using (congrFun (congrFun hA i) j).symm
    conv_lhs => rw [← b.sum_repr (α * b j)]
    rw [Fin.sum_univ_two, hrepr, hrepr, hb0, hb1, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  exact mem_ellipticHodgeEndomorphisms_iff.mpr ⟨A 0 0, A 0 1, A 1 0, A 1 1,
    by simpa [hb0] using hcol 0, by simpa [hb1] using hcol 1⟩

/-- **The Mumford–Tate group of `ℂ/(ℤ + ℤτ)` is `GL₂` exactly without complex multiplication.** Let
`b` be the `ℝ`-basis `(1, τ)` of `ℂ`, spanning `H₁(ℂ/(ℤ + ℤτ), ℚ)`. The Mumford–Tate group of the
tautological representation of `S` in this basis is all of `GL₂` if and only if `τ` satisfies no
rational quadratic relation. Otherwise `τ ^ 2 = p + q τ` and the Mumford–Tate group is the torus
`Res_{ℚ(τ)/ℚ} 𝔾ₘ`
(`TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq`),
which does not contain `diag(1, 2)`. -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot_iff {τ : ℂ} (hb0 : b 0 = 1)
    (hb1 : b 1 = τ) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) = ⊥ ↔
      ∀ c e f : ℚ, (c : ℂ) * τ ^ 2 + e * τ + f = 0 → c = 0 := by
  let _ := tautologicalComodule
  refine ⟨fun hMT c e f hrel ↦ ?_, fun hτ ↦ ?_⟩
  · by_contra hc
    have hsq : τ ^ 2 = ((-f / c : ℚ) : ℂ) + ((-e / c : ℚ) : ℂ) * τ := by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      push_cast
      field_simp
      linear_combination hrel
    have hcent :=
      mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq b hb0 hb1 hsq
    rw [hMT] at hcent
    -- the rational point `diag(1, 2)` would commute with `!![0, p; 1, q]`
    let g : GL (Fin 2) ℚ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 2]) (by simp)
    have hcomm := (centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix _
      (generalLinearToPoint 2 g).ofConv).mp fun x hx ↦ by
        rw [← hcent, HopfIdeal.mem_toIdeal, HopfIdeal.mem_bot] at hx
        rw [hx]
        exact zero_mem _
    have h10 := congrFun (congrFun hcomm.eq 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, g] at h10
  · -- without a quadratic relation, a complex multiplication `α` is rational
    refine mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot b fun α A hA ↦ ?_
    have hmem := mem_ellipticHodgeEndomorphisms_of_map_eq_toMatrix_mulLeft b hb0 hb1 hA
    rw [ellipticHodgeEndomorphisms_eq_bot hτ, Algebra.mem_bot] at hmem
    obtain ⟨q, rfl⟩ := hmem
    simp

end Tautological

end TauCeti.DeligneTorus
