/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.FunctionAlgebra
public import TauCeti.RingTheory.LaurentSeries.ContinuousDerivation
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.VectorField
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Basis
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# The action of vector fields on functions of opers

Let `(h, e, f)` be an `sl₂` triple in a Lie algebra `𝔤` over a field `K`, let `ρ = h / 2`, and fix a
basis `p` of `ker (ad e)`. The connections `d/dX + f + ∑ j, q j ⊗ p j` in Drinfeld–Sokolov normal
form have arbitrary Laurent series `q j` as coordinates. For the principal triple of the Lie algebra
of a group of adjoint type they are the opers on the punctured disc.

A Laurent vector field `a ∂_X` acts on these connections by the infinitesimal change of coordinate
`q ↦ δ_a q`, where `δ_a Q = a Q' + a' (Q + [ρ, Q]) - (1/2) a''' e` for `Q = ∑ j, q j ⊗ p j`
(`IsSl2Triple.operLieDeriv`). This file constructs the resulting continuous derivation `D_a` of the
algebra of functions of `q`,

`(D_a u)(q) = d/dε u(q + ε δ_a q)`,

over every commutative `K`-algebra `R`, for every `a ∈ R((X))`. Only the vector fields
`a ∈ X R[[X]]` are tangent to the group of formal coordinates `X ↦ φ(X)`, `φ(0) = 0`. The others do
not integrate to an action of this group, and the definition does not refer to it. The
compatibility of the two actions is proved here in two forms:

* if `ε² = 0` and `ε a(0) = 0`, then the value of `u` at the pullback of `q` along the coordinate
  `X + ε a` is `u(q) + ε (D_a u)(q)`
  (`IsSl2Triple.eval_operCoordinatesChange_infinitesimal`);
* the two actions are intertwined by the action of coordinates on vector fields: if `φ u` is the
  function `q ↦ u(q^φ)`, then `D_a (φ u) = φ (D_b u)`, where `b = a(φ) / φ'` is the coefficient of
  the pullback of `a ∂_X` along `φ` (`IsSl2Triple.operFunctionLieDeriv_operFunctionCoordChange`).

**Signs.** The derivations satisfy `[D_a, D_b] = -D_{a b' - b a'}`, while
`[a ∂_X, b ∂_X] = (a b' - b a') ∂_X`. The sign appears because pullback is a right action on
connections. So `a ∂_X ↦ -D_a` is a homomorphism of Lie algebras
(`IsSl2Triple.operFunctionLieDerivHom`).

## Main definitions

* `IsSl2Triple.operCoordinatesLieDeriv t p δ a`: the map `q ↦ δ_a q` in the coordinates of the basis
  `p`, over any commutative `K`-algebra with a derivation `δ`.
* `IsSl2Triple.operFunctionLieDeriv t p`: the map `a ↦ D_a`.
* `IsSl2Triple.operFunctionLieDerivHom t p`: the action of the Lie algebra of continuous derivations
  of `K((X))`.

## Main results

* `IsSl2Triple.sum_operCoordinatesLieDeriv_tmul`: comparison with `IsSl2Triple.operLieDeriv`.
* `IsSl2Triple.operCoordinatesLieDeriv_apply_of_mem_eigenspace`: the formula
  `a (q j)' + (d j + 1) a' (q j) - (1/2) a''' e_j`, if `p j` has degree `d j`.
* `IsSl2Triple.operCoordinatesChange_operCoordinatesLieDeriv_sub`: the equivariance of `q ↦ δ_a q`
  under changes of coordinate.
* `IsSl2Triple.continuous_operFunctionLieDeriv_uncurry`: `D_a u` is jointly continuous in `a` and
  `u`.
* `IsSl2Triple.evalFirstOrder_operCoordinatesLieDeriv`: the values of `D_a u`.
* `IsSl2Triple.operFunctionLieDeriv_single_coord`: the formula for `D_a q_(j,m)`, `a = X ^ n`.
* `IsSl2Triple.lie_operFunctionLieDeriv`: the commutator.
* `IsSl2Triple.operFunctionLieDeriv_mem_regularIdeal`: the vector fields in `R[[X]] ∂_X` preserve
  the ideal of the regular opers.
* `IsSl2Triple.evalFirstOrder_operFunctionCoordChange`: the differential of the action of formal
  coordinates.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3 and §4.2.4.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.
-/

public section

noncomputable section

open HahnSeries LieAlgebra Module TauCeti TauCeti.LaurentCoordinateAlgebra TrivSqZeroExt
open scoped LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `K`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace IsSl2Triple

/-! ### The infinitesimal action on coordinates -/

section Coordinates

variable {K 𝔤 ν B B' : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Fintype ν] [CommRing B]
  [Algebra K B] [CommRing B'] [Algebra K B'] {h e f : 𝔤} (t : IsSl2Triple h e f)
  (p : Basis ν K (ad K 𝔤 e).ker) (δ : Derivation K B B)

/-- **The infinitesimal change of the Drinfeld–Sokolov coordinates** `q` along the derivation
`a δ`: the coordinates in the basis `p` of `a δ(Q) + δ(a) (Q + [h / 2, Q]) - (1/2) δ³(a) e`, where
`Q = ∑ j, q j ⊗ p j` (`IsSl2Triple.sum_operCoordinatesLieDeriv_tmul`). -/
def operCoordinatesLieDeriv (a : B) (q : ν → B) (j : ν) : B :=
  a * δ (q j) + δ a * (q j + ∑ k, p.repr ⟨⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆,
    t.lie_inv_two_smul_h_mem_ker_ad_e (p k).property⟩ j • q k) -
      p.repr ⟨e, by simp⟩ j • (2 : K)⁻¹ • δ (δ (δ a))

theorem operCoordinatesLieDeriv_apply (a : B) (q : ν → B) (j : ν) :
    t.operCoordinatesLieDeriv p δ a q j =
      a * δ (q j) + δ a * (q j + ∑ k, p.repr ⟨⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆,
        t.lie_inv_two_smul_h_mem_ker_ad_e (p k).property⟩ j • q k) -
          p.repr ⟨e, by simp⟩ j • (2 : K)⁻¹ • δ (δ (δ a)) :=
  (rfl)

/-- **Comparison with the infinitesimal pullback of canonical representatives**: the element with
coordinates `δ_a q` is `IsSl2Triple.operLieDeriv` of the element with coordinates `q`. -/
theorem sum_operCoordinatesLieDeriv_tmul [Invertible (2 : B)] (a : B) (q : ν → B) :
    ∑ j, t.operCoordinatesLieDeriv p δ a q j ⊗ₜ[K] (p j : 𝔤) =
      t.operLieDeriv δ a (∑ j, q j ⊗ₜ[K] (p j : 𝔤)) := by
  have hx (c : B) {x : 𝔤} (hx : x ∈ (ad K 𝔤 e).ker) :
      ∑ j, (p.repr ⟨x, hx⟩ j • c) ⊗ₜ[K] (p j : 𝔤) = c ⊗ₜ x := by
    simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← p.eq_sum_repr_smul_of_mem hx]
  have hE : ∑ j, (∑ k, p.repr ⟨⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆,
      t.lie_inv_two_smul_h_mem_ker_ad_e (p k).property⟩ j • q k) ⊗ₜ[K] (p j : 𝔤) =
      ∑ k, q k ⊗ₜ ⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆ := by
    simp only [TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ hx _ _
  simp only [operCoordinatesLieDeriv_apply, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hx]
  simp only [← smul_eq_mul (_ : B), ← TensorProduct.smul_tmul' (_ : B), ← Finset.smul_sum,
    TensorProduct.add_tmul, Finset.sum_add_distrib, hE]
  rw [operLieDeriv_def, gradedLieDeriv_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Algebra.smul_def, TauCeti.map_inv_ofNat]
  simp only [map_sum, lie_sum, Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_tmul,
    Derivation.coeFn_coe, ExtendScalars.bracket_tmul, one_mul]

/-- **Naturality** of the infinitesimal change of coordinates in the differential algebra. -/
theorem map_operCoordinatesLieDeriv {δ : Derivation K B B} {δ' : Derivation K B' B'}
    (g : B →ₐ[K] B') (hg : ∀ b, g (δ b) = δ' (g b)) (a : B) (q : ν → B) (j : ν) :
    g (t.operCoordinatesLieDeriv p δ a q j) =
      t.operCoordinatesLieDeriv p δ' (g a) (fun k ↦ g (q k)) j := by
  simp [operCoordinatesLieDeriv_apply, hg]

/-- The infinitesimal change of coordinates is additive in the vector field. -/
@[simp]
theorem operCoordinatesLieDeriv_add (a b : B) (q : ν → B) :
    t.operCoordinatesLieDeriv p δ (a + b) q =
      t.operCoordinatesLieDeriv p δ a q + t.operCoordinatesLieDeriv p δ b q := by
  ext j
  simp only [operCoordinatesLieDeriv_apply, map_add, smul_add, Pi.add_apply]
  ring

/-- The infinitesimal change of coordinates is linear in the vector field over the constants. -/
theorem operCoordinatesLieDeriv_mul_of_apply_eq_zero {c : B} (hc : δ c = 0) (a : B) (q : ν → B) :
    t.operCoordinatesLieDeriv p δ (c * a) q = c • t.operCoordinatesLieDeriv p δ a q := by
  have hδ (x : B) : δ (c * x) = c * δ x := by simp [hc]
  ext j
  simp only [operCoordinatesLieDeriv_apply, hδ, smul_eq_mul, Pi.smul_apply, mul_smul_comm, mul_sub,
    mul_add, mul_assoc]

/-- A derivation `D` which commutes with `δ` and kills `a` carries `δ_a q` to the linear part
`δ_a (D q) - δ_a 0` of the affine map `δ_a` at `D q`. -/
theorem apply_operCoordinatesLieDeriv (D : Derivation K B B) (hD : ∀ b, D (δ b) = δ (D b)) {a : B}
    (ha : D a = 0) (q : ν → B) (j : ν) :
    D (t.operCoordinatesLieDeriv p δ a q j) =
      t.operCoordinatesLieDeriv p δ a (fun k ↦ D (q k)) j -
        t.operCoordinatesLieDeriv p δ a 0 j := by
  simp [operCoordinatesLieDeriv_apply, hD, ha]

private theorem operCoordinatesLieDeriv_commutator_of_invertible [Invertible (2 : B)] (a b : B)
    (q : ν → B) :
    (t.operCoordinatesLieDeriv p δ a (t.operCoordinatesLieDeriv p δ b q) -
        t.operCoordinatesLieDeriv p δ a 0) -
      (t.operCoordinatesLieDeriv p δ b (t.operCoordinatesLieDeriv p δ a q) -
        t.operCoordinatesLieDeriv p δ b 0) =
      t.operCoordinatesLieDeriv p δ (a * δ b - b * δ a) q := by
  refine p.sum_tmul_coe_injective (A := B) ?_
  have h := t.operLieDeriv_commutator δ a b (∑ j, q j ⊗ₜ[K] (p j : 𝔤))
  simp only [Pi.sub_apply, TensorProduct.sub_tmul, Finset.sum_sub_distrib,
    sum_operCoordinatesLieDeriv_tmul] at h ⊢
  rw [← h]
  simp [operLieDeriv_def]

/-- **The infinitesimal changes of coordinates represent the derivations `a δ`**: if `L_a` is the
linear part of the affine map `δ_a`, then `L_a (δ_b q) - L_b (δ_a q) = δ_(a δ(b) - b δ(a)) q`. -/
theorem operCoordinatesLieDeriv_commutator (a b : B) (q : ν → B) :
    (t.operCoordinatesLieDeriv p δ a (t.operCoordinatesLieDeriv p δ b q) -
        t.operCoordinatesLieDeriv p δ a 0) -
      (t.operCoordinatesLieDeriv p δ b (t.operCoordinatesLieDeriv p δ a q) -
        t.operCoordinatesLieDeriv p δ b 0) =
      t.operCoordinatesLieDeriv p δ (a * δ b - b * δ a) q := by
  by_cases h2 : (2 : K) = 0
  · -- In characteristic two `h / 2` and `1 / 2` are zero by convention.
    have h0 (k : ν) : (⟨⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆,
        t.lie_inv_two_smul_h_mem_ker_ad_e (p k).property⟩ : (ad K 𝔤 e).ker) = 0 :=
      Subtype.ext (by simp [h2])
    have hδ (a : B) (q : ν → B) (j : ν) :
        t.operCoordinatesLieDeriv p δ a q j = a * δ (q j) + δ a * q j := by
      simp only [operCoordinatesLieDeriv_apply, h0]
      simp [h2]
    ext j
    simp only [Pi.sub_apply, hδ, Pi.zero_apply, map_zero, mul_zero, add_zero, sub_zero, map_add,
      map_sub, Derivation.leibniz, smul_eq_mul]
    ring
  · let := invertibleOfNonzero h2
    let : Invertible (2 : B) := invertibleTwoOfRingHom (algebraMap K B)
    exact t.operCoordinatesLieDeriv_commutator_of_invertible p δ a b q

/-- **The formula in homogeneous coordinates.** If `p j` is an eigenvector of `ad (h / 2)` with
eigenvalue `d j`, then the coordinate `q j` changes by `a δ(q j) + (d j + 1) δ(a) (q j)`, the Lie
derivative of a differential of degree `d j + 1`, minus `(1/2) δ³(a)` times the `j`-th coordinate
of `e`. -/
theorem operCoordinatesLieDeriv_apply_of_mem_eigenspace {d : ν → ℤ}
    (hd : ∀ j, (p j : 𝔤) ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d j : K)) (a : B) (q : ν → B)
    (j : ν) :
    t.operCoordinatesLieDeriv p δ a q j =
      a * δ (q j) + ((d j + 1 : ℤ) : B) * (δ a * q j) -
        p.repr ⟨e, by simp⟩ j • (2 : K)⁻¹ • δ (δ (δ a)) := by
  classical
  have hk (k : ν) : (⟨⁅(2 : K)⁻¹ • h, (p k : 𝔤)⁆,
      t.lie_inv_two_smul_h_mem_ker_ad_e (p k).property⟩ : (ad K 𝔤 e).ker) = (d k : K) • p k :=
    Subtype.ext (Module.End.mem_eigenspace_iff.1 (hd k))
  simp only [operCoordinatesLieDeriv_apply, hk, map_smul, Basis.repr_self, _root_.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Algebra.smul_def (d _ : K), map_intCast]
  push_cast
  ring

end Coordinates

/-! ### Compatibility with changes of coordinate -/

section CoordinateChange

variable {K 𝔤 ν R : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [Fintype ν] [CommRing R] [Algebra K R] {h e f : 𝔤} (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  (p : Basis ν K (ad K 𝔤 e).ker)

private theorem sum_operCoordinatesChange_tmul [Invertible (2 : R)] (φ : FormalCoordinate R)
    (q : ν → R⸨X⸩) : ∑ j, t.operCoordinatesChange hρ p φ q j ⊗ₜ[K] (p j : 𝔤) =
      t.operCoordChange hρ φ (∑ j, q j ⊗ₜ[K] (p j : 𝔤)) := by
  simpa only [sliceConnection_def, add_right_inj] using
    t.sliceConnection_operCoordinatesChange hρ p φ q

/-- **The change of coordinate `q ↦ q^φ` is an affine map**, with linear part `w ↦ w^φ - 0^φ`, over
the constants. -/
theorem operCoordinatesChange_add_C_mul (φ : FormalCoordinate R) (q w : ν → R⸨X⸩) (c : R) :
    t.operCoordinatesChange hρ p φ (fun j ↦ q j + HahnSeries.C c * w j) = fun j ↦
      t.operCoordinatesChange hρ p φ q j + HahnSeries.C c *
        (t.operCoordinatesChange hρ p φ w j - t.operCoordinatesChange hρ p φ 0 j) := by
  let _ : Invertible (2 : R) :=
    invertibleTwoOfRingHom (algebraMap K R)
  have hc : (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom (HahnSeries.C c) =
      HahnSeries.C c := by
    simp
  refine p.sum_tmul_coe_injective (A := R⸨X⸩) ?_
  simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, ← smul_eq_mul (_ : R⸨X⸩),
    ← TensorProduct.smul_tmul' (_ : R⸨X⸩), ← Finset.smul_sum, TensorProduct.sub_tmul,
    Finset.sum_sub_distrib, sum_operCoordinatesChange_tmul, operCoordChange_eq_sub, map_add,
    gradedPullback_smul, hc, map_zero, TensorProduct.zero_tmul, Pi.zero_apply,
    Finset.sum_const_zero]
  module

/-- **The infinitesimal action is the first-order part of the change of coordinate**: along
`X + ε a`, where `ε² = 0` and `ε a(0) = 0`, the coordinates `q` change to `q + ε δ_a q`. -/
theorem operCoordinatesChange_infinitesimal {ε : R} (hε : ε ^ 2 = 0) {a : R⟦X⟧}
    (ha : ε * PowerSeries.constantCoeff a = 0) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p (FormalCoordinate.infinitesimal ε hε a ha) q = fun j ↦
      q j + HahnSeries.C ε *
        t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K R) (a : R⸨X⸩) q j := by
  let _ : Invertible (2 : R) :=
    invertibleTwoOfRingHom (algebraMap K R)
  refine p.sum_tmul_coe_injective (A := R⸨X⸩) ?_
  simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, ← smul_eq_mul (_ : R⸨X⸩),
    ← TensorProduct.smul_tmul' (_ : R⸨X⸩), ← Finset.smul_sum, sum_operCoordinatesChange_tmul,
    sum_operCoordinatesLieDeriv_tmul, operCoordChange_infinitesimal_apply]

/-- **The infinitesimal changes of coordinates are equivariant.** The linear part `w ↦ w^φ - 0^φ` of
the change of coordinate along `φ` carries `δ_a q` to `δ_b (q^φ)`, where `b = a(φ) / φ'` is the
coefficient of the pullback of the vector field `a ∂_X` along `φ`. -/
theorem operCoordinatesChange_operCoordinatesLieDeriv_sub (φ : FormalCoordinate R) (a : R⸨X⸩)
    (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p φ
        (t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K R) a q) -
      t.operCoordinatesChange hρ p φ 0 =
      t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K R)
        (LaurentSeries.substFormEquiv (-1) φ a) (t.operCoordinatesChange hρ p φ q) := by
  let _ : Invertible (2 : R) :=
    invertibleTwoOfRingHom (algebraMap K R)
  refine p.sum_tmul_coe_injective (A := R⸨X⸩) ?_
  have h := t.smul_gradedPullback_operLieDeriv hρ
    (δ := relativeLaurentSeriesDerivation K R) (δ' := relativeLaurentSeriesDerivation K R)
    (σ := (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom) (v := φ.derivativeUnit)
    (fun b ↦ by simpa using φ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K b) a
    (∑ j, q j ⊗ₜ[K] (p j : 𝔤))
  rw [← operCoordChange_apply] at h
  simp only [Pi.sub_apply, TensorProduct.sub_tmul, Finset.sum_sub_distrib,
    sum_operCoordinatesChange_tmul, sum_operCoordinatesLieDeriv_tmul]
  convert h using 1
  · simp [operCoordChange_eq_sub]
  · congr 1
    simp [LaurentSeries.substFormEquiv_apply, mul_comm]

end CoordinateChange

/-! ### The infinitesimal action on functions -/

section Functions

variable {K 𝔤 ν R : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Fintype ν] [CommRing R]
  [Algebra K R] {h e f : 𝔤} (t : IsSl2Triple h e f) (p : Basis ν K (ad K 𝔤 e).ker)

local notation "𝒜" => LaurentCoordinateAlgebra ν R
local notation "ℱ" => CompletedLaurentSeries ν R
local notation "∂" => Derivation.restrictScalars K (CompletedLaurentSeries.derivative ν R)

open CompletedLaurentSeries

/-- **The action of Laurent vector fields on functions of opers.** For `a ∈ R((X))` this is the
derivation `D_a` of the algebra of functions of the Drinfeld–Sokolov coordinates `q` with
`(D_a u)(q) = d/dε u(q + ε δ_a q)`, where `δ_a` is the infinitesimal change of coordinates along
`a ∂_X` (`IsSl2Triple.evalFirstOrder_operCoordinatesLieDeriv`). -/
def operFunctionLieDeriv : R⸨X⸩ →ₗ[R] Derivation R 𝒜 𝒜 where
  toFun a := vectorField
    (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R a) (universalTuple R))
  map_add' a b := by simp
  map_smul' r a := by
    have hr : ofLaurentSeries ν R (r • a) =
        algebraMap 𝒜 ℱ (algebraMap R 𝒜 r) * ofLaurentSeries ν R a := by
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R 𝒜 ℱ]
    rw [hr, operCoordinatesLieDeriv_mul_of_apply_eq_zero _ _ _ (by simp), algebraMap_smul, map_smul,
      algebraMap_smul, RingHom.id_apply]

/-- The derivation `D_a` is that of the vector field `q ↦ δ_a q`. -/
theorem operFunctionLieDeriv_apply (a : R⸨X⸩) : t.operFunctionLieDeriv p a =
    vectorField (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R a) (universalTuple R)) :=
  (rfl)

/-- The derivative of the coordinate `q_(j,m)` is the coefficient of `X ^ m` in the `j`-th
coordinate of `δ_a q`, for the universal tuple `q`. -/
@[simp]
theorem operFunctionLieDeriv_coord (a : R⸨X⸩) (j : ν) (m : ℤ) :
    t.operFunctionLieDeriv p a (coord j m) =
      coeff m (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R a) (universalTuple R) j) := by
  rw [operFunctionLieDeriv_apply, vectorField_coord]

/-- **The action of vector fields is jointly continuous**: `D_a u` is continuous in `(a, u)`, for
the `X`-adic topology on `R((X))`. -/
theorem continuous_operFunctionLieDeriv_uncurry :
    Continuous fun y : HahnModule ℤ R R × 𝒜 ↦
      t.operFunctionLieDeriv p ((HahnModule.of R).symm y.1) y.2 := by
  have hK : ContinuousConstSMul K ℱ := ⟨fun c ↦ by
    simpa only [algebraMap_smul] using continuous_const_smul (T := ℱ) (algebraMap K R c)⟩
  have hδ : Continuous ∂ := continuous_derivative ν R
  refine continuous_vectorField_uncurry.comp (.prodMk (continuous_pi fun j ↦ ?_) continuous_snd)
  have ha : Continuous fun y : HahnModule ℤ R R × 𝒜 ↦
      ofLaurentSeries ν R ((HahnModule.of R).symm y.1) :=
    (continuous_ofLaurentSeries ν R).comp continuous_fst
  refine .sub (.add (ha.mul continuous_const) (.mul (hδ.comp ha) continuous_const)) ?_
  exact ((((hδ.comp hδ).comp hδ).comp ha).const_smul _).const_smul _

/-- The derivation `D_a` is continuous. -/
@[fun_prop]
theorem continuous_operFunctionLieDeriv (a : R⸨X⸩) : Continuous (t.operFunctionLieDeriv p a) :=
  continuous_vectorField _

/-- **The values of the action**: `u(q + ε δ_a q) = u(q) + ε (D_a u)(q)`, for every tuple `q` of
Laurent series over a commutative `R`-algebra `S`. -/
theorem evalFirstOrder_operCoordinatesLieDeriv {S : Type*} [CommRing S] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] (a : R⸨X⸩) (q : ν → S⸨X⸩) (u : 𝒜) :
    evalFirstOrder q (t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K S)
        (mapAlgHom (Algebra.ofId R S) a) q) (exists_isPoleBound _) (exists_isPoleBound _) u =
      inl (eval q (exists_isPoleBound _) u) +
        inr (eval q (exists_isPoleBound _) (t.operFunctionLieDeriv p a u)) := by
  have hq := exists_isPoleBound q
  let g := (mapCoeff (eval (k := R) q hq)
    (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN)).restrictScalars K
  have hg (x : ℱ) : g (∂ x) = relativeLaurentSeriesDerivation K S (g x) := by
    simp [g]
  have hv : t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K S)
      (mapAlgHom (Algebra.ofId R S) a) q = fun j ↦ g
        (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R a) (universalTuple R) j) := by
    ext1 j
    rw [map_operCoordinatesLieDeriv t p g hg]
    simp [g]
  simp only [hv]
  exact evalFirstOrder_mapCoeff_eq hq _ u

/-- **The commutator of the actions of two vector fields**: `[D_a, D_b] = -D_{a b' - b a'}`. -/
theorem lie_operFunctionLieDeriv (a b : R⸨X⸩) :
    ⁅t.operFunctionLieDeriv p a, t.operFunctionLieDeriv p b⁆ =
      -t.operFunctionLieDeriv p (a * relativeLaurentSeriesDerivation R R b -
        b * relativeLaurentSeriesDerivation R R a) := by
  have hD (a b : R⸨X⸩) (j : ν) : mapDerivation (t.operFunctionLieDeriv p a)
      (t.continuous_operFunctionLieDeriv p a)
        (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R b) (universalTuple R) j) =
      t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R b)
        (t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R a) (universalTuple R)) j -
          t.operCoordinatesLieDeriv p ∂ (ofLaurentSeries ν R b) 0 j := by
    have h := t.apply_operCoordinatesLieDeriv p ∂
      ((mapDerivation _ (t.continuous_operFunctionLieDeriv p a)).restrictScalars K)
      (fun x ↦ by simp) (a := ofLaurentSeries ν R b) (by simp) (universalTuple R) j
    simpa [operFunctionLieDeriv_apply] using h
  refine derivation_ext_of_continuous
    (((t.continuous_operFunctionLieDeriv p a).comp (t.continuous_operFunctionLieDeriv p b)).sub
      ((t.continuous_operFunctionLieDeriv p b).comp (t.continuous_operFunctionLieDeriv p a)))
    (t.continuous_operFunctionLieDeriv p _).neg fun j m ↦ ?_
  have h := congrFun (t.operCoordinatesLieDeriv_commutator p ∂ (ofLaurentSeries ν R a)
    (ofLaurentSeries ν R b) (universalTuple R)) j
  simp only [Derivation.commutator_apply, _root_.neg_apply, operFunctionLieDeriv_coord,
    ← coeff_mapDerivation _ (t.continuous_operFunctionLieDeriv p _), hD]
  rw [← map_sub, ← map_neg]
  congr 1
  simp only [Pi.sub_apply, Derivation.coe_restrictScalars, derivative_ofLaurentSeries, ← map_mul,
    ← map_sub] at h
  rw [← h]
  abel

/-- **The action on coordinates.** If `p j` has degree `d j`, then the derivation for the vector
field `X ^ n ∂_X` takes `q_(j,m)` to `(m - n + 1 + (d j + 1) n) q_(j,m-n+1)`, and if `m = n - 3`,
the constant `(1/2) n (n - 1) (n - 2)` times the `j`-th coordinate of `e` is subtracted. -/
theorem operFunctionLieDeriv_single_coord {d : ν → ℤ}
    (hd : ∀ j, (p j : 𝔤) ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d j : K)) (n : ℤ) (j : ν) (m : ℤ) :
    t.operFunctionLieDeriv p (single n (1 : R)) (coord j m) =
      (m - n + 1 + (d j + 1) * n) • coord j (m - n + 1) -
        if m = n - 3 then algebraMap K 𝒜 (p.repr ⟨e, by simp⟩ j * (2⁻¹ * (n * (n - 1) * (n - 2))))
        else 0 := by
  have h1 := iterate_derivative_ofLaurentSeries_single (ι := ν) 1 n (1 : R)
  have h3 := iterate_derivative_ofLaurentSeries_single (ι := ν) 3 n (1 : R)
  have hP : (descPochhammer ℤ 3).eval n = n * (n - 1) * (n - 2) := by
    simp [descPochhammer_succ_right]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    descPochhammer_one, Polynomial.eval_X, hP] at h1 h3
  rw [operFunctionLieDeriv_coord, operCoordinatesLieDeriv_apply_of_mem_eigenspace _ _ _ hd]
  simp only [Derivation.coe_restrictScalars, h3]
  rw [h1]
  simp only [← algebraMap_smul 𝒜 (_ : K), map_sub, map_add, map_smul,
    coeff_ofLaurentSeries_single_mul, ← zsmul_eq_mul, map_zsmul, smul_mul_assoc, one_smul,
    coeff_derivative, coeff_universalTuple, coeff_ofLaurentSeries, HahnSeries.coeff_single]
  rw [show m - (n - (1 : ℕ)) = m - n + 1 by push_cast; ring, smul_smul, ← add_smul]
  congr 1
  push_cast
  split_ifs
  · simp only [map_intCast, map_ofNat, zsmul_eq_mul, smul_eq_mul, map_one]
    push_cast
    ring
  · simp

/-- **Regular vector fields are tangent to the regular opers**: for `a ∈ R[[X]]` the derivation
`D_a` preserves the ideal of the functions which vanish on tuples of power series. -/
theorem operFunctionLieDeriv_mem_regularIdeal (a : R⟦X⟧) {u : 𝒜} (hu : u ∈ regularIdeal ν R) :
    t.operFunctionLieDeriv p (a : R⸨X⸩) u ∈ regularIdeal ν R := by
  have hr (q : ν → (Stage ν R 0)⸨X⸩) (hq : IsPoleBound q 0) : IsPoleBound
      (t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K (Stage ν R 0))
        (mapAlgHom (Algebra.ofId R (Stage ν R 0)) (a : R⸨X⸩)) q) 0 := by
    rw [isPoleBound_zero_iff] at hq ⊢
    choose q' hq' using hq
    intro j
    refine ⟨t.operCoordinatesLieDeriv p ((d⁄dX : Derivation _ (Stage ν R 0)⟦X⟧ _).restrictScalars K)
      (a.map (algebraMap R (Stage ν R 0))) q' j, ?_⟩
    have h := t.map_operCoordinatesLieDeriv p
      (δ := (d⁄dX : Derivation _ (Stage ν R 0)⟦X⟧ _).restrictScalars K)
      (δ' := relativeLaurentSeriesDerivation K (Stage ν R 0))
      (ofPowerSeriesAlg ℤ K) (fun b ↦ by simp) (a.map (algebraMap R (Stage ν R 0))) q' j
    simp only [coe_ofPowerSeriesAlg, hq'] at h
    rw [h]
    congr 1
    rw [mapAlgHom_apply]
    exact (HahnSeries.map_ofPowerSeries (algebraMap R (Stage ν R 0)) a).symm
  have h := t.evalFirstOrder_operCoordinatesLieDeriv p (a : R⸨X⸩) (genericTuple ν R 0) u
  rw [evalFirstOrder_eq_zero_of_proj_eq_zero _ _ (isPoleBound_genericTuple ν R 0)
    (hr _ (isPoleBound_genericTuple ν R 0)) (mem_regularIdeal_iff.1 hu), eval_genericTuple] at h
  exact mem_regularIdeal_iff.2 (by simpa using (congrArg snd h).symm)

/-- **The action of vector fields is the first-order part of the action of formal coordinates.** Let
`ε² = 0` and `ε a(0) = 0` in `S`, so that `X + ε a` is a formal coordinate. The value of `u` at the
pullback of `q` along this coordinate is `u(q) + ε (D_a u)(q)`. -/
theorem eval_operCoordinatesChange_infinitesimal [CharZero K] [FiniteDimensional K 𝔤]
    (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
    {S : Type*} [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S] {ε : S}
    (hε : ε ^ 2 = 0) {a : R⟦X⟧}
    (ha : ε * PowerSeries.constantCoeff (a.map (algebraMap R S)) = 0) (q : ν → S⸨X⸩) (u : 𝒜) :
    eval (t.operCoordinatesChange hρ p
        (FormalCoordinate.infinitesimal ε hε (a.map (algebraMap R S)) ha) q)
        (exists_isPoleBound _) u =
      eval q (exists_isPoleBound _) u +
        ε * eval q (exists_isPoleBound _) (t.operFunctionLieDeriv p (a : R⸨X⸩) u) := by
  have haS : ((a.map (algebraMap R S) : S⟦X⟧) : S⸨X⸩) =
      mapAlgHom (Algebra.ofId R S) (a : R⸨X⸩) := by
    rw [mapAlgHom_apply]
    exact (HahnSeries.map_ofPowerSeries (algebraMap R S) a).symm
  simp only [operCoordinatesChange_infinitesimal, haS]
  rw [eval_add_C_mul (exists_isPoleBound _) (exists_isPoleBound _) (by rw [← sq, hε]),
    evalFirstOrder_operCoordinatesLieDeriv]
  simp

end Functions

/-! ### The action of the Lie algebra of vector fields -/

section LieAlgebra

variable {K 𝔤 ν : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Fintype ν]
  {h e f : 𝔤} (t : IsSl2Triple h e f) (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The action of the Lie algebra of continuous derivations of `K((X))`** on functions of opers,
by continuous derivations: the vector field `a ∂_X` acts by `-D_a`, where `D_a` is
`IsSl2Triple.operFunctionLieDeriv`. -/
def operFunctionLieDerivHom : continuousDerivationsLieSubalgebra K →ₗ⁅K⁆
    Derivation K (LaurentCoordinateAlgebra ν K) (LaurentCoordinateAlgebra ν K) where
  toFun ξ := -t.operFunctionLieDeriv p (ξ.val (single 1 1))
  map_add' ξ η := by simp [add_comm]
  map_smul' c ξ := by simp
  map_lie' {ξ η} := by
    have h : (⁅ξ, η⁆ : continuousDerivationsLieSubalgebra K).val (single 1 1) =
        ξ.val (single 1 1) * relativeLaurentSeriesDerivation K K (η.val (single 1 1)) -
          η.val (single 1 1) * relativeLaurentSeriesDerivation K K (ξ.val (single 1 1)) := by
      simpa only [relativeLaurentSeriesDerivation_apply] using
        continuousDerivations_lie_apply_single_one ξ η
    rw [h, neg_lie, lie_neg, neg_neg, lie_operFunctionLieDeriv]

/-- The vector field `ξ = ξ(X) ∂_X` acts by `-D_(ξ(X))`. -/
@[simp]
theorem operFunctionLieDerivHom_apply (ξ : continuousDerivationsLieSubalgebra K) :
    t.operFunctionLieDerivHom p ξ =
      -t.operFunctionLieDeriv p (ξ.val (single 1 1)) :=
  (rfl)

variable [CharZero K] [FiniteDimensional K 𝔤]
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))

/-- **The differential of the action of formal coordinates on functions**: if `φ u` is the function
`q ↦ u(q^φ)`, then `(φ u)(q + ε w) = u(q^φ + ε (w^φ - 0^φ))`. -/
theorem evalFirstOrder_operFunctionCoordChange (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (q w : ν → S⸨X⸩) (u : LaurentCoordinateAlgebra ν K) :
    evalFirstOrder q w (exists_isPoleBound _) (exists_isPoleBound _)
        (t.operFunctionCoordChange hρ p φ u) =
      evalFirstOrder (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) w -
          t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) 0)
        (exists_isPoleBound _) (exists_isPoleBound _) u := by
  have hd (q w : ν → S⸨X⸩) :
      (fun j ↦ (dualNumberEquiv (A := S) S).symm (inl (q j) + inr (w j))) =
        fun j ↦ (q j).map (inlAlgHom K S S) +
          HahnSeries.C (DualNumber.eps : DualNumber S) * (w j).map (inlAlgHom K S S) := by
    ext j n <;> simp
  have hφ : FormalCoordinate.map (algebraMap K (DualNumber S)) φ =
      FormalCoordinate.map (inlAlgHom K S S : S →+* DualNumber S)
        (FormalCoordinate.map (algebraMap K S) φ) := by
    rw [← FormalCoordinate.map_comp, AlgHom.comp_algebraMap]
  have h0 (j : ν) := t.map_operCoordinatesChange hρ p (inlAlgHom K S S)
    (FormalCoordinate.map (algebraMap K S) φ) 0 j
  rw [evalFirstOrder_eq_eval _ _ (exists_isPoleBound _), eval_operFunctionCoordChange_map,
    evalFirstOrder_eq_eval _ _ (exists_isPoleBound _)]
  simp only [hd, hφ, operCoordinatesChange_add_C_mul, ← map_operCoordinatesChange]
  congr 2
  ext1 j
  simp only [← mapAlgHom_apply] at h0 ⊢
  rw [Pi.sub_apply, map_sub, h0]
  simp [Pi.zero_def]

/-- **The actions of vector fields and of formal coordinates are compatible**: if `φ u` is the
function `q ↦ u(q^φ)`, then `D_a (φ u) = φ (D_b u)`, where `b = a(φ) / φ'` is the coefficient of the
pullback of the vector field `a ∂_X` along `φ`. -/
theorem operFunctionLieDeriv_operFunctionCoordChange (φ : FormalCoordinate K) (a : K⸨X⸩)
    (u : LaurentCoordinateAlgebra ν K) :
    t.operFunctionLieDeriv p a (t.operFunctionCoordChange hρ p φ u) =
      t.operFunctionCoordChange hρ p φ
        (t.operFunctionLieDeriv p (LaurentSeries.substFormEquiv (-1) φ a) u) := by
  have : Infinite K := CharZero.infinite K
  refine ext_of_forall_eval_eq fun q hq ↦ ?_
  have hid (b : K⸨X⸩) : mapAlgHom (Algebra.ofId K K) b = b := by ext; simp
  have h₁ := t.evalFirstOrder_operCoordinatesLieDeriv p a q (t.operFunctionCoordChange hρ p φ u)
  have h₂ := t.evalFirstOrder_operCoordinatesLieDeriv p (LaurentSeries.substFormEquiv (-1) φ a)
    (t.operCoordinatesChange hρ p φ q) u
  rw [hid] at h₁ h₂
  rw [evalFirstOrder_operFunctionCoordChange, Algebra.algebraMap_self, FormalCoordinate.map_id,
    MonoidHom.id_apply,
    operCoordinatesChange_operCoordinatesLieDeriv_sub, h₂] at h₁
  simpa using (congrArg snd h₁).symm

end LieAlgebra

end IsSl2Triple
