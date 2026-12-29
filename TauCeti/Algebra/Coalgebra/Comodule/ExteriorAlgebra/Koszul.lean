/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.KoszulComplex.SymmetricPower
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.DirectSum.Component
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct

/-!
# The Koszul complex of a comodule

Let `H` be a commutative bialgebra over a commutative ring `R`, let `V` be an `H`-comodule, `A` a
commutative `H`-comodule algebra and `ℓ : V → A` a morphism of comodules. Then the Koszul
differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V` of `ℓ` (`LinearMap.baseChangeKoszulDifferential`) is a morphism
of comodules. For `A = Sym V` its components `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` are morphisms of
comodules too. If `V` is flat over `R`, they form exact sequences, see
`TauCeti.SymmetricAlgebra.exact_symmetricPowerKoszulDifferential`. So for `m > 0` the symmetric
power `Symᵐ V` has an equivariant left resolution by the tensor products `Symᵐ⁻ᵏ V ⊗ ⋀ᵏ V`,
`0 < k ≤ m`, of exterior powers with lower symmetric powers. This holds also in positive
characteristic, where `Symᵐ V` is in general not a direct summand of a tensor power.

The proof is by induction on `k`. Exterior multiplication `V ⊗ ⋀ᵏ V → ⋀ᵏ⁺¹ V` is a morphism of
comodules, and the differential is determined by
`d (a ⊗ v ∧ x) = a ℓ(v) ⊗ x - v ∧ d (a ⊗ x)`.

## Main definitions

* `TauCeti.Comodule.Hom.koszulDifferential`: the Koszul differential of a morphism of comodules from
  `V` to a commutative comodule algebra.
* `TauCeti.Comodule.Hom.symmetricPowerKoszulDifferential`: the graded components for the
  symmetric algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H V : Type*} [CommRing R] [CommSemiring H] [Bialgebra R H]
  [AddCommGroup V] [Module R V] [Comodule R H V]

attribute [local instance] exteriorPower tensor

section Koszul

variable {A : Type*} [CommRing A] [Algebra R A] [ρ : Comodule R H A]

variable (R V A) in
/-- Exterior multiplication by `V` on the second factor of `A ⊗ ⋀ⁿ V`. -/
private noncomputable def wedgeRight (n : ℕ) :
    V ⊗[R] (A ⊗[R] ⋀[R]^n V) →ₗ[R] A ⊗[R] ⋀[R]^(n + 1) V :=
  TensorProduct.lift (LinearMap.lTensorHom A ∘ₗ ExteriorAlgebra.wedgeLeftₗ R V n)

omit [Bialgebra R H] [Comodule R H V] ρ in
/-- Multiplying coefficients is compatible with moving `V` past `A` in `A ⊗ V ⊗ ⋀ⁿ V`. This uses
that `H` is commutative. -/
private theorem tensorCombine_wedge [Algebra R H] (n : ℕ) (p : A ⊗[R] H) (q : V ⊗[R] H)
    (r : ⋀[R]^n V ⊗[R] H) :
    tensorCombine (p ⊗ₜ (TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ R V n)).rTensor H
        (tensorCombine (q ⊗ₜ r))) =
      (wedgeRight R V A n).rTensor H (tensorCombine (q ⊗ₜ tensorCombine (p ⊗ₜ r))) := by
  have h : tensorCombine ∘ₗ ((TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ R V n)).rTensor H ∘ₗ
        tensorCombine).lTensor (A ⊗[R] H) =
      (wedgeRight R V A n).rTensor H ∘ₗ tensorCombine ∘ₗ tensorCombine.lTensor (V ⊗[R] H) ∘ₗ
        (TensorProduct.leftComm R (A ⊗[R] H) (V ⊗[R] H) (⋀[R]^n V ⊗[R] H)).toLinearMap := by
    ext
    simp [wedgeRight, mul_left_comm]
  exact LinearMap.congr_fun h (p ⊗ₜ (q ⊗ₜ r))

/-- Exterior multiplication on the second factor of `A ⊗ ⋀ⁿ V` is equivariant. -/
private theorem coact_wedgeRight (n : ℕ) (v : V) (y : A ⊗[R] ⋀[R]^n V) :
    coact (R := R) (C := H) (wedgeRight R V A n (v ⊗ₜ y)) =
      (wedgeRight R V A n).rTensor H
        (tensorCombine (coact (R := R) (C := H) v ⊗ₜ coact (R := R) (C := H) y)) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | tmul a x =>
    have h : (TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ R V n)).rTensor H
        (tensorCombine (coact (R := R) (C := H) v ⊗ₜ coact (R := R) (C := H) x)) =
          coact (R := R) (C := H) (ExteriorAlgebra.wedgeLeft v n x) := by
      simpa only [tensor_coact, tensorCoact_tmul, Hom.wedgeLeft_tmul,
        Hom.wedgeLeft_toLinearMap, LinearMap.rTensor_def] using
        (Hom.wedgeLeft R H V n).map_coact_apply (v ⊗ₜ x)
    calc coact (R := R) (C := H) (wedgeRight R V A n (v ⊗ₜ (a ⊗ₜ x)))
      _ = coact (R := R) (C := H) (a ⊗ₜ[R] ExteriorAlgebra.wedgeLeft v n x) := by simp [wedgeRight]
      _ = tensorCombine (coact (R := R) (C := H) a ⊗ₜ
            coact (R := R) (C := H) (ExteriorAlgebra.wedgeLeft v n x)) := by
        simp only [tensor_coact, tensorCoact_tmul]
      _ = (wedgeRight R V A n).rTensor H (tensorCombine (coact (R := R) (C := H) v ⊗ₜ
            tensorCombine (coact (R := R) (C := H) a ⊗ₜ coact (R := R) (C := H) x))) := by
        rw [← h, tensorCombine_wedge]
      _ = _ := by simp only [tensor_coact, tensorCoact_tmul]

/-- A linear map `E : A ⊗ ⋀ⁿ⁺¹ V → A ⊗ ⋀ⁿ V` with `E (a ⊗ v ∧ x) = a ℓ(v) ⊗ x - F (v ⊗ a ⊗ x)` is
equivariant if `ℓ` and `F` are. -/
private theorem rTensor_coact_of_recurrence (hA : IsRightComoduleAlgebra ρ) (ℓ : Hom R H V A)
    {n : ℕ}
    {E : A ⊗[R] ⋀[R]^(n + 1) V →ₗ[R] A ⊗[R] ⋀[R]^n V}
    {F : V ⊗[R] (A ⊗[R] ⋀[R]^n V) →ₗ[R] A ⊗[R] ⋀[R]^n V}
    (hE : ∀ a v x, E (a ⊗ₜ ExteriorAlgebra.wedgeLeft v n x) =
      (a * ℓ v) ⊗ₜ x - F (v ⊗ₜ (a ⊗ₜ x)))
    (hF : ∀ v y, F.rTensor H (tensorCombine (coact (R := R) (C := H) v ⊗ₜ
      coact (R := R) (C := H) y)) = coact (R := R) (C := H) (F (v ⊗ₜ y)))
    (z : A ⊗[R] ⋀[R]^(n + 1) V) :
    E.rTensor H (coact (R := R) (C := H) z) = coact (R := R) (C := H) (E z) := by
  have hE' (p : A ⊗[R] H) (q : V ⊗[R] H) (r : ⋀[R]^n V ⊗[R] H) :
      E.rTensor H ((wedgeRight R V A n).rTensor H (tensorCombine (q ⊗ₜ tensorCombine (p ⊗ₜ r)))) =
        tensorCombine ((p * ℓ.toLinearMap.rTensor H q) ⊗ₜ r) -
          F.rTensor H (tensorCombine (q ⊗ₜ tensorCombine (p ⊗ₜ r))) := by
    have h : (E ∘ₗ wedgeRight R V A n + F).rTensor H ∘ₗ tensorCombine ∘ₗ
          tensorCombine.lTensor (V ⊗[R] H) ∘ₗ
            (TensorProduct.leftComm R (A ⊗[R] H) (V ⊗[R] H) (⋀[R]^n V ⊗[R] H)).toLinearMap =
        tensorCombine ∘ₗ (LinearMap.mul' R (A ⊗[R] H) ∘ₗ
            (ℓ.toLinearMap.rTensor H).lTensor (A ⊗[R] H)).rTensor (⋀[R]^n V ⊗[R] H) ∘ₗ
              (TensorProduct.assoc R _ _ _).symm.toLinearMap := by
      ext
      simp [wedgeRight, hE, TensorProduct.sub_tmul, mul_left_comm, mul_assoc]
    rw [eq_sub_iff_add_eq, ← LinearMap.rTensor_comp_apply, ← LinearMap.add_apply,
      ← LinearMap.rTensor_add]
    exact LinearMap.congr_fun h (p ⊗ₜ (q ⊗ₜ r))
  induction z using TensorProduct.inductionOn_tmul_ιMulti with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a w =>
    rw [← Fin.cons_self_tail w, ← ExteriorAlgebra.wedgeLeft_ιMulti]
    generalize exteriorPower.ιMulti R n (Fin.tail w) = x
    have hw : a ⊗ₜ[R] ExteriorAlgebra.wedgeLeft (w 0) n x =
        wedgeRight R V A n (w 0 ⊗ₜ (a ⊗ₜ x)) := by simp [wedgeRight]
    have hFx : F.rTensor H (tensorCombine (coact (R := R) (C := H) (w 0) ⊗ₜ
        tensorCombine (coact (R := R) (C := H) a ⊗ₜ coact (R := R) (C := H) x))) =
          coact (R := R) (C := H) (F (w 0 ⊗ₜ (a ⊗ₜ x))) := by
      simpa only [tensor_coact, tensorCoact_tmul] using hF (w 0) (a ⊗ₜ x)
    have hℓ : coact (R := R) (C := H) (a * ℓ (w 0)) =
        coact (R := R) (C := H) a * ℓ.toLinearMap.rTensor H (coact (R := R) (C := H) (w 0)) := by
      simpa only [LinearMap.rTensor_def, ℓ.map_coact_apply] using hA.coact_mul a (ℓ (w 0))
    calc E.rTensor H (coact (R := R) (C := H) (a ⊗ₜ[R] ExteriorAlgebra.wedgeLeft (w 0) n x))
      _ = E.rTensor H ((wedgeRight R V A n).rTensor H
            (tensorCombine (coact (R := R) (C := H) (w 0) ⊗ₜ
              tensorCombine (coact (R := R) (C := H) a ⊗ₜ coact (R := R) (C := H) x)))) := by
        rw [hw, coact_wedgeRight]
        simp only [tensor_coact, tensorCoact_tmul]
      _ = tensorCombine (coact (R := R) (C := H) (a * ℓ (w 0)) ⊗ₜ coact (R := R) (C := H) x) -
            coact (R := R) (C := H) (F (w 0 ⊗ₜ (a ⊗ₜ x))) := by rw [hE', hFx, hℓ]
      _ = coact (R := R) (C := H) (E (a ⊗ₜ ExteriorAlgebra.wedgeLeft (w 0) n x)) := by
        simp only [hE, map_sub, tensor_coact, tensorCoact_tmul]

/-- If `D : A ⊗ ⋀ⁿ⁺¹ V → A ⊗ ⋀ⁿ V` is equivariant, then so is `v ⊗ y ↦ v ∧ D y`. -/
private theorem rTensor_wedgeRight_comp_lTensor {n : ℕ}
    {D : A ⊗[R] ⋀[R]^(n + 1) V →ₗ[R] A ⊗[R] ⋀[R]^n V}
    (hD : ∀ y, D.rTensor H (coact (R := R) (C := H) y) = coact (R := R) (C := H) (D y))
    (v : V) (y : A ⊗[R] ⋀[R]^(n + 1) V) :
    (wedgeRight R V A n ∘ₗ D.lTensor V).rTensor H
        (tensorCombine (coact (R := R) (C := H) v ⊗ₜ coact (R := R) (C := H) y)) =
      coact (R := R) (C := H) ((wedgeRight R V A n ∘ₗ D.lTensor V) (v ⊗ₜ y)) := by
  have h : (D.lTensor V).rTensor H
        (tensorCombine (coact (R := R) (C := H) v ⊗ₜ coact (R := R) (C := H) y)) =
      tensorCombine (coact (R := R) (C := H) v ⊗ₜ D.rTensor H (coact (R := R) (C := H) y)) := by
    simpa [LinearMap.lTensor_def, LinearMap.rTensor_def] using LinearMap.congr_fun
      (tensorCombine_natural (C := H) (LinearMap.id (R := R) (M := V)) D)
      (coact (R := R) (C := H) v ⊗ₜ coact (R := R) (C := H) y)
  rw [LinearMap.rTensor_comp_apply, h, hD, ← coact_wedgeRight, LinearMap.comp_apply,
    LinearMap.lTensor_tmul]

/-- The Koszul differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V` of a comodule morphism `ℓ : V → A` to a
commutative comodule algebra, as a comodule morphism. -/
noncomputable def Hom.koszulDifferential (hA : IsRightComoduleAlgebra ρ) (ℓ : Hom R H V A) (k : ℕ) :
    Hom R H (A ⊗[R] ⋀[R]^(k + 1) V) (A ⊗[R] ⋀[R]^k V) where
  toLinearMap := (ℓ.toLinearMap.baseChangeKoszulDifferential k).restrictScalars R
  map_coact := by
    rw [← LinearMap.rTensor_def]
    refine LinearMap.ext ?_
    simp only [LinearMap.comp_apply]
    induction k with
    | zero =>
      exact rTensor_coact_of_recurrence hA ℓ (F := 0)
        (fun a v x ↦ by simp [LinearMap.baseChangeKoszulDifferential_zero_tmul_wedgeLeft])
        (fun v y ↦ by simp)
    | succ k ih =>
      refine rTensor_coact_of_recurrence hA ℓ (F := wedgeRight R V A k ∘ₗ
          ((ℓ.toLinearMap.baseChangeKoszulDifferential k).restrictScalars R).lTensor V)
        (fun a v x ↦ ?_) (rTensor_wedgeRight_comp_lTensor ih)
      simp [LinearMap.baseChangeKoszulDifferential_succ_tmul_wedgeLeft, wedgeRight]

@[simp]
theorem Hom.koszulDifferential_toLinearMap (hA : IsRightComoduleAlgebra ρ) (ℓ : Hom R H V A)
    (k : ℕ) : (koszulDifferential hA ℓ k).toLinearMap =
      (ℓ.toLinearMap.baseChangeKoszulDifferential k).restrictScalars R :=
  (rfl)

@[simp]
theorem Hom.koszulDifferential_apply (hA : IsRightComoduleAlgebra ρ) (ℓ : Hom R H V A) (k : ℕ)
    (x : A ⊗[R] ⋀[R]^(k + 1) V) :
    koszulDifferential hA ℓ k x = ℓ.toLinearMap.baseChangeKoszulDifferential k x :=
  (rfl)

-- Not `@[simp]`: `ComoduleCat.ofHom_comp` rewrites the left-hand side to a categorical composite.
/-- The composite of two consecutive Koszul differentials is zero. -/
theorem Hom.koszulDifferential_comp_koszulDifferential (hA : IsRightComoduleAlgebra ρ)
    (ℓ : Hom R H V A) (k : ℕ) :
    (koszulDifferential hA ℓ k).comp (koszulDifferential hA ℓ (k + 1)) = 0 :=
  Hom.toLinearMap_injective <| by
    rw [comp_toLinearMap, koszulDifferential_toLinearMap, koszulDifferential_toLinearMap,
      ← LinearMap.restrictScalars_comp,
      LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential,
      LinearMap.restrictScalars_zero, zero_toLinearMap]

end Koszul

section SymmetricPower

attribute [local instance] symmetricAlgebra symmetricPower

variable (R H V) in
/-- The component `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` of the Koszul differential of the symmetric
algebra of a comodule, as a comodule morphism. -/
noncomputable def Hom.symmetricPowerKoszulDifferential (m k : ℕ) :
    Hom R H (SymmetricAlgebra.homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V)
      (SymmetricAlgebra.homogeneousSubmodule R V (m + 1) ⊗[R] ⋀[R]^k V) where
  toLinearMap := SymmetricAlgebra.symmetricPowerKoszulDifferential R V m k
  map_coact := by
    let i (m k : ℕ) := tensorMap (symmetricPowerSubtype R H V m) (Hom.id R H (⋀[R]^k V))
    have hi (m k : ℕ) : (i m k).toLinearMap =
        (SymmetricAlgebra.homogeneousSubmodule R V m).subtype.rTensor (⋀[R]^k V) := by
      rw [tensorMap_toLinearMap, symmetricPowerSubtype_toLinearMap, id_toLinearMap,
        LinearMap.rTensor_def]
    refine map_coact_of_comp_eq ((koszulDifferential (isRightComoduleAlgebra_symmetricAlgebra R H V)
      (symmetricAlgebraι R H V) k).comp (i m (k + 1))) (i (m + 1) k) ?_ ?_
    · -- The projection to the degree `m + 1` of `Sym V` is a retraction.
      refine LinearMap.injective_of_comp_eq_id _ (((homogeneousProj
        (SymmetricAlgebra.homogeneousSubmodule R V) (m + 1)).rTensor (⋀[R]^k V)).rTensor H) ?_
      rw [hi, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, homogeneousProj_comp_subtype,
        LinearMap.rTensor_id, LinearMap.rTensor_id]
    · rw [comp_toLinearMap, hi, hi, koszulDifferential_toLinearMap, symmetricAlgebraι_toLinearMap]
      exact LinearMap.ext
        (SymmetricAlgebra.subtype_rTensor_symmetricPowerKoszulDifferential m k)

@[simp]
theorem Hom.symmetricPowerKoszulDifferential_toLinearMap (m k : ℕ) :
    (symmetricPowerKoszulDifferential R H V m k).toLinearMap =
      SymmetricAlgebra.symmetricPowerKoszulDifferential R V m k :=
  (rfl)

@[simp]
theorem Hom.symmetricPowerKoszulDifferential_apply (m k : ℕ)
    (x : SymmetricAlgebra.homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V) :
    symmetricPowerKoszulDifferential R H V m k x =
      SymmetricAlgebra.symmetricPowerKoszulDifferential R V m k x :=
  (rfl)

-- Not `@[simp]`: `ComoduleCat.ofHom_comp` rewrites the left-hand side to a categorical composite.
/-- The composite of two consecutive components of the Koszul differential is zero. -/
theorem Hom.symmetricPowerKoszulDifferential_comp_symmetricPowerKoszulDifferential (m k : ℕ) :
    (symmetricPowerKoszulDifferential R H V (m + 1) k).comp
      (symmetricPowerKoszulDifferential R H V m (k + 1)) = 0 :=
  Hom.toLinearMap_injective <| by
    rw [comp_toLinearMap, symmetricPowerKoszulDifferential_toLinearMap,
      symmetricPowerKoszulDifferential_toLinearMap,
      SymmetricAlgebra.symmetricPowerKoszulDifferential_comp_symmetricPowerKoszulDifferential,
      zero_toLinearMap]

end SymmetricPower

end TauCeti.Comodule
