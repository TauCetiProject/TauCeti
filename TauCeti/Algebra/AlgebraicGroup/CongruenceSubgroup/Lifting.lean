/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.HopfAlgebra.Integral
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Lifting homomorphisms along a nilpotent ideal

Let `T = Spec K` be an affine group over `R` with a left invariant integral `φ : K → R` such that
`φ 1 = 1`; the split diagonalizable groups are the main example. Let `G = Spec H` be a smooth affine
group. This file proves that a homomorphism `T → G` given modulo a nilpotent ideal of `R` lifts to a
homomorphism over `R`.

Smoothness gives a lift `f : T → G` of the underlying morphism of schemes, and `f` is
multiplicative modulo the nilpotent ideal. The proof corrects it by averaging. Suppose that `f` is
multiplicative modulo an ideal `J`. Modulo `J ^ 2`, the function `u ↦ f(tu) f(u)⁻¹` on `T` differs
from the constant function `f(t)` by an element of a square-zero ideal, so that integrating it over
`u` gives a point `g(t)` of `G`. Now
`f(stu) f(u)⁻¹ = (f(s(tu)) f(tu)⁻¹) (f(tu) f(u)⁻¹)`,
and by left invariance the average of the first factor over `u` is `g(s)`. Hence `g` is
multiplicative modulo `J ^ 2`, and it agrees with `f` modulo `J`. Repeating this step ends after
finitely many steps because the ideal is nilpotent.

## Main results

* `BialgHom.exists_sub_mem_map_of_isNilpotent`: an algebra homomorphism `H → K` which is compatible
  with comultiplication modulo a nilpotent ideal `I` is congruent modulo `I` to a homomorphism of
  bialgebras.
* `BialgHom.exists_map_id_eq_of_isNilpotent_ker`: if `R → S` is surjective with nilpotent kernel,
  then every homomorphism `T → G` over `S` is the base change of one over `R`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé IX, Théorème 3.6.
-/

public section

open Algebra.TensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing K] [Bialgebra R K] [CommRing H]
  [_root_.HopfAlgebra R H]

section Average

variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The map `T(A) → G(A)` on points given by an algebra homomorphism `f` of coordinate rings, which
need not be a homomorphism of groups. -/
private abbrev onPoints (f : H →ₐ[R] K) (x : WithConv (K →ₐ[R] A)) : WithConv (H →ₐ[R] A) :=
  toConv (x.ofConv.comp f)

/-- The map `f` is multiplicative modulo the ideal `J`. -/
private def IsMulMod (f : H →ₐ[R] K) (J : Ideal R) : Prop :=
  ∀ h, Coalgebra.comul (R := R) (f h) - Algebra.TensorProduct.map f f (Coalgebra.comul h) ∈
    J.map (algebraMap R (K ⊗[R] K))

private theorem IsMulMod.mapValue_onPoints_mul {f : H →ₐ[R] K} {J : Ideal R} (hf : IsMulMod f J)
    (x y : WithConv (K →ₐ[R] A)) :
    AlgHom.mapValue (Ideal.Quotient.mkₐ R (J.map (algebraMap R A))) (onPoints f (x * y)) =
      AlgHom.mapValue (Ideal.Quotient.mkₐ R (J.map (algebraMap R A)))
        (onPoints f x * onPoints f y) := by
  rw [AlgHom.mapValue_quotientMk_eq_iff]
  intro h
  have h₁ := Ideal.mem_map_of_mem (productMap x.ofConv y.ofConv).toRingHom (hf h)
  rw [Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, map_sub,
    RingHom.coe_coe] at h₁
  have h₂ : (productMap x.ofConv y.ofConv).comp (Algebra.TensorProduct.map f f) =
      productMap (x.ofConv.comp f) (y.ofConv.comp f) := by
    ext <;> simp
  have h₃ := DFunLike.congr_fun h₂ (Coalgebra.comul h)
  rw [AlgHom.comp_apply] at h₃
  rw [h₃] at h₁
  convert h₁ using 2
  · exact AlgHom.convMul_apply x y (f h)
  · exact AlgHom.convMul_apply _ _ h

/-- The inclusion `A → A ⊗ K`. -/
private abbrev inl : A →ₐ[R] A ⊗[R] K := includeLeft

/-- The function `u ↦ f(tu) f(u)⁻¹` on `T`, for a point `t` of `T(A)`. -/
private noncomputable def ratio (f : H →ₐ[R] K) (t : WithConv (K →ₐ[R] A)) :
    WithConv (H →ₐ[R] A ⊗[R] K) :=
  onPoints f (AlgHom.mapValue inl t * toConv includeRight) *
    (onPoints f (toConv includeRight))⁻¹

private theorem mapValue_onPoints (f : H →ₐ[R] K) (ψ : A →ₐ[R] B) (x : WithConv (K →ₐ[R] A)) :
    AlgHom.mapValue ψ (onPoints f x) = onPoints f (AlgHom.mapValue ψ x) := by
  simp [onPoints, AlgHom.comp_assoc]

/-- The substitution `u ↦ tu`. -/
private noncomputable def translate (t : WithConv (K →ₐ[R] A)) : A ⊗[R] K →ₐ[A] A ⊗[R] K :=
  Algebra.TensorProduct.lift (Algebra.ofId A _)
    (AlgHom.mapValue inl t * toConv includeRight).ofConv fun _ _ ↦ .all _ _

private theorem ratio_mul (f : H →ₐ[R] K) (s t : WithConv (K →ₐ[R] A)) :
    ratio f (s * t) =
      AlgHom.mapValue ((translate t).restrictScalars R) (ratio f s) * ratio f t := by
  have h₁ : AlgHom.mapValue ((translate t).restrictScalars R)
      (AlgHom.mapValue inl s) = AlgHom.mapValue inl s := by
    rw [AlgHom.mapValue_mapValue]
    congr 1
    ext a
    simp [translate, inl, Algebra.ofId_apply]
  have h₂ : AlgHom.mapValue ((translate t).restrictScalars R) (toConv includeRight) =
      AlgHom.mapValue inl t * toConv includeRight := by
    ext a
    simp [translate]
  rw [ratio, ratio, ratio, map_mul, map_mul, map_inv, mapValue_onPoints, mapValue_onPoints,
    map_mul, h₁, h₂, ← mul_assoc, inv_mul_cancel_right, mul_assoc]

private theorem baseChange_translate {φ : K →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral)
    (t : WithConv (K →ₐ[R] A)) (x : A ⊗[R] K) :
    Module.Dual.baseChange A φ (translate t x) = Module.Dual.baseChange A φ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a k =>
    have key (z : K ⊗[R] K) : Module.Dual.baseChange A φ
        (productMap (AlgHom.mapValue inl t).ofConv includeRight z) =
          t (TensorProduct.rid R K (φ.lTensor K z)) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [inl, Algebra.smul_def, mul_comm]
    have h : translate t (a ⊗ₜ k) = a • productMap (AlgHom.mapValue inl t).ofConv
        includeRight (Coalgebra.comul (R := R) k) := by
      rw [translate, Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply, Algebra.ofId_apply,
        Algebra.smul_def]
      -- The two sides differ by writing the unit map as `algebraMap` or as `includeLeft`.
      rfl
    rw [h, map_smul, key, LinearMap.isLeftInvariantIntegral_iff.mp hφ, map_smul, map_one]
    simp [Algebra.smul_def, mul_comm]

private theorem mapValue_ratio (f : H →ₐ[R] K) (ψ : A →ₐ[R] B) (t : WithConv (K →ₐ[R] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map ψ (.id R K)) (ratio f t) =
      ratio f (AlgHom.mapValue ψ t) := by
  have h₁ : AlgHom.mapValue (Algebra.TensorProduct.map ψ (.id R K))
      (AlgHom.mapValue inl t) = AlgHom.mapValue inl (AlgHom.mapValue ψ t) := by
    ext; simp
  have h₂ : AlgHom.mapValue (Algebra.TensorProduct.map ψ (.id R K)) (toConv includeRight) =
      toConv (includeRight : K →ₐ[R] B ⊗[R] K) := by
    ext; simp
  rw [ratio, ratio, map_mul, map_inv, mapValue_onPoints, mapValue_onPoints, map_mul, h₁, h₂]

private theorem IsMulMod.ratio_sub_mem {f : H →ₐ[R] K} {J : Ideal R} (hf : IsMulMod f J)
    (t : WithConv (K →ₐ[R] A)) (h : H) :
    ratio f t h - algebraMap A (A ⊗[R] K) (t (f h)) ∈
      (J.map (algebraMap R A)).map (algebraMap A (A ⊗[R] K)) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  suffices AlgHom.mapValue (Ideal.Quotient.mkₐ R (J.map (algebraMap R (A ⊗[R] K)))) (ratio f t) =
      AlgHom.mapValue (Ideal.Quotient.mkₐ R (J.map (algebraMap R (A ⊗[R] K))))
        (onPoints f (AlgHom.mapValue inl t)) by
    simpa [inl] using AlgHom.mapValue_quotientMk_eq_iff.mp this h
  rw [ratio, map_mul, hf.mapValue_onPoints_mul, map_mul, map_inv]
  exact mul_inv_cancel_right (G := WithConv (H →ₐ[R] _)) _ _

private theorem baseChange_map (φ : K →ₗ[R] R) (ψ : A →ₐ[R] B) (x : A ⊗[R] K) :
    Module.Dual.baseChange B φ (Algebra.TensorProduct.map ψ (.id R K) x) =
      ψ (Module.Dual.baseChange A φ x) := by
  simpa [Module.Dual.baseChangeEvaluation_one_tmul, LinearMap.rTensor] using!
    ψ.baseChangeEvaluation_rTensor (1 ⊗ₜ φ) x

/-- The average of `u ↦ f(stu) f(u)⁻¹` is the product of the averages for `s` and `t`. -/
private theorem IsMulMod.baseChange_ratio_mul {f : H →ₐ[R] K} {J : Ideal R} (hf : IsMulMod f J)
    {φ : K →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1)
    (hJ : (J.map (algebraMap R A)) ^ 2 = ⊥) (s t : WithConv (K →ₐ[R] A)) (h : H) {p q : H →ₐ[R] A}
    (hp : ∀ h, p h = Module.Dual.baseChange A φ (ratio f s h))
    (hq : ∀ h, q h = Module.Dual.baseChange A φ (ratio f t h)) :
    Module.Dual.baseChange A φ (ratio f (s * t) h) = (toConv p * toConv q) h := by
  have h₁ : Module.Dual.baseChange A φ 1 = 1 := by simp [hφ₁]
  rw [ratio_mul]
  have := LinearMap.toConv_comp_convMul_of_forall
    ((Module.Dual.baseChange A φ).restrictScalars R)
    (α := toConv (AlgHom.mapValue ((translate t).restrictScalars R)
      (ratio f s)).ofConv.toLinearMap) (β := toConv (ratio f t).ofConv.toLinearMap)
    (α' := toConv p.toLinearMap) (β' := toConv q.toLinearMap) fun x y ↦ ?_
  · rw [← AlgHom.toLinearMap_convMul, ← AlgHom.toLinearMap_convMul] at this
    exact LinearMap.congr_fun (WithConv.toConv_injective this) h
  · have hx := Ideal.mem_map_of_mem (translate t).toRingHom (hf.ratio_sub_mem s x)
    rw [Ideal.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, map_sub, RingHom.coe_coe,
      AlgHom.commutes] at hx
    have key := LinearMap.map_mul_of_sub_algebraMap_mem _ h₁ hJ hx (hf.ratio_sub_mem t y)
    rw [baseChange_translate hφ, ← hp, ← hq] at key
    simpa using key

/-- If `g` is the average of the ratios of `f` modulo `J ^ 2`, then `g` is given by the average on
every point of `T` in an algebra killed by `J ^ 2`. -/
private theorem apply_eq_baseChange_ratio {f g : H →ₐ[R] K} {J : Ideal R} {φ : K →ₗ[R] R}
    (hg : ∀ h, Ideal.Quotient.mk (J.map (algebraMap R K)) (g h) = Module.Dual.baseChange _ φ
      (ratio f (toConv (Ideal.Quotient.mkₐ R (J.map (algebraMap R K)))) h))
    (hA : J.map (algebraMap R A) = ⊥) (t : WithConv (K →ₐ[R] A)) (h : H) :
    t (g h) = Module.Dual.baseChange A φ (ratio f t h) := by
  have ht : ∀ x ∈ J.map (algebraMap R K), t x = 0 := fun x hx ↦ by
    have := Ideal.mem_map_of_mem (t.ofConv : K →+* A) hx
    rwa [Ideal.map_map, AlgHom.comp_algebraMap, hA] at this
  have hfac : AlgHom.mapValue (Ideal.Quotient.liftₐ _ t.ofConv ht)
      (toConv (Ideal.Quotient.mkₐ R (J.map (algebraMap R K)))) = t := by
    rw [AlgHom.mapValue_apply]
    exact congrArg toConv (Ideal.Quotient.liftₐ_comp _ _ _)
  conv_rhs => rw [← hfac, ← mapValue_ratio, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, baseChange_map, ← hg]
  -- Both sides are the value of `t` at `g h`, factored through the quotient on the right.
  rfl

/-- The average of the ratios of `f` is multiplicative modulo `J ^ 2`. -/
private theorem IsMulMod.sq {f g : H →ₐ[R] K} {J : Ideal R} (hf : IsMulMod f J)
    {φ : K →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1)
    (hg : ∀ h, Ideal.Quotient.mk ((J ^ 2).map (algebraMap R K)) (g h) = Module.Dual.baseChange _ φ
      (ratio f (toConv (Ideal.Quotient.mkₐ R ((J ^ 2).map (algebraMap R K)))) h)) :
    IsMulMod g (J ^ 2) := by
  intro h
  let D := (K ⊗[R] K) ⧸ (J ^ 2).map (algebraMap R (K ⊗[R] K))
  let π : K ⊗[R] K →ₐ[R] D := Ideal.Quotient.mkₐ R _
  have hD : (J ^ 2).map (algebraMap R D) = ⊥ := by
    rw [← π.comp_algebraMap, ← Ideal.map_map]
    exact Ideal.map_quotient_self _
  -- It suffices to compare the two sides at the two projections `T × T → T`.
  let x : WithConv (K →ₐ[R] D) := toConv (π.comp includeLeft)
  let y : WithConv (K →ₐ[R] D) := toConv (π.comp includeRight)
  have hxy : productMap x.ofConv y.ofConv = π :=
    AlgHom.productMap_comp_includeLeft_includeRight π
  have hxy' : productMap (x.ofConv.comp g) (y.ofConv.comp g) =
      π.comp (Algebra.TensorProduct.map g g) := by
    rw [← hxy]
    ext <;> simp
  have key := apply_eq_baseChange_ratio hg hD
  have h₁ := hf.baseChange_ratio_mul hφ hφ₁ (by rw [← Ideal.map_pow, hD]) x y h
    (p := x.ofConv.comp g) (q := y.ofConv.comp g) (key x) (key y)
  rw [← key, AlgHom.convMul_apply, AlgHom.convMul_apply] at h₁
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun hxy _).symm.trans (h₁.trans (DFunLike.congr_fun hxy' _))

end Average

/-- One step of the approximation: a map `f` which is multiplicative modulo `J` can be corrected
modulo `J` to one which is multiplicative modulo `J ^ 2`. -/
private theorem IsMulMod.exists_sq [Algebra.FormallySmooth R H] {f : H →ₐ[R] K} {J : Ideal R}
    (hf : IsMulMod f J) (hJ : IsNilpotent J) {φ : K →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral)
    (hφ₁ : φ 1 = 1) :
    ∃ g : H →ₐ[R] K, IsMulMod g (J ^ 2) ∧ ∀ h, g h - f h ∈ J.map (algebraMap R K) := by
  let C := K ⧸ (J ^ 2).map (algebraMap R K)
  let m : K →ₐ[R] C := Ideal.Quotient.mkₐ R _
  have hC : (J.map (algebraMap R C)) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, ← m.comp_algebraMap, ← Ideal.map_map]
    exact Ideal.map_quotient_self _
  have h₁ : Module.Dual.baseChange C φ 1 = 1 := by simp [hφ₁]
  obtain ⟨q, hq⟩ := (Module.Dual.baseChange C φ).exists_algHom_apply_eq h₁ hC
    (ratio f (toConv m)).ofConv fun h ↦ ⟨_, hf.ratio_sub_mem (toConv m) h⟩
  have hnil : IsNilpotent ((J ^ 2).map (algebraMap R K)) :=
    (hJ.pow_of_pos two_ne_zero).map (Ideal.mapHom (algebraMap R K))
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift _ hnil q
  have hgq (h : H) : m (g h) = Module.Dual.baseChange C φ (ratio f (toConv m) h) :=
    (DFunLike.congr_fun hg h).trans (hq h)
  refine ⟨g, hf.sq hφ hφ₁ hgq, fun h ↦ ?_⟩
  have h₂ := LinearMap.apply_sub_mem_of_sub_algebraMap_mem _ h₁ (hf.ratio_sub_mem (toConv m) h)
  rw [← hgq, ← m.comp_algebraMap, ← Ideal.map_map] at h₂
  rw [← map_sub] at h₂
  exact (Ideal.mem_quotient_iff_mem (Ideal.map_mono (Ideal.pow_le_self two_ne_zero))).mp h₂

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing K] [Bialgebra R K] [CommRing H]
  [HopfAlgebra R H]

/-- **Correcting an approximate homomorphism.** Let `T = Spec K` be an affine group with a left
invariant integral `φ` such that `φ 1 = 1`, and let `G = Spec H` be a formally smooth affine group.
If a morphism of schemes `f : T → G` is a homomorphism modulo a nilpotent ideal `I`, then there is
a homomorphism `T → G` which agrees with `f` modulo `I`. -/
theorem exists_sub_mem_map_of_isNilpotent [Algebra.FormallySmooth R H] {φ : K →ₗ[R] R}
    (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1) {I : Ideal R} (hI : IsNilpotent I)
    (f : H →ₐ[R] K)
    (hf : ∀ h, Coalgebra.comul (R := R) (f h) -
      Algebra.TensorProduct.map f f (Coalgebra.comul h) ∈ I.map (algebraMap R (K ⊗[R] K))) :
    ∃ g : H →ₐc[R] K, ∀ h, g h - f h ∈ I.map (algebraMap R K) := by
  have key (n : ℕ) : ∃ g : H →ₐ[R] K, IsMulMod g (I ^ 2 ^ n) ∧
      ∀ h, g h - f h ∈ I.map (algebraMap R K) := by
    induction n with
    | zero => exact ⟨f, by simpa using! hf, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hgf⟩ := ih
      obtain ⟨g', hg', hgg'⟩ := hg.exists_sq (hI.pow_of_pos (by positivity)) hφ hφ₁
      refine ⟨g', by rwa [pow_succ, pow_mul], fun h ↦ ?_⟩
      have := Ideal.map_mono (f := algebraMap R K) (Ideal.pow_le_self (by positivity)) (hgg' h)
      simpa using add_mem this (hgf h)
  obtain ⟨n, hn⟩ := hI
  obtain ⟨g, hg, hgf⟩ := key n
  have hbot : I ^ 2 ^ n = ⊥ := pow_eq_zero_of_le n.lt_two_pow_self.le hn
  have hmul (h : H) : Coalgebra.comul (R := R) (g h) =
      Algebra.TensorProduct.map g g (Coalgebra.comul h) := by
    simpa [IsMulMod, hbot, sub_eq_zero] using hg h
  have hg' : (Algebra.TensorProduct.map g g).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R K).comp g := AlgHom.ext fun h ↦ (hmul h).symm
  exact ⟨.ofAlgHom g (g.counitAlgHom_comp_of_map_comp_comulAlgHom hg') hg', hgf⟩

/-- **Homomorphisms lift along nilpotent ideals.** Let `T = Spec K` be an affine group over `R` with
a left invariant integral `φ` such that `φ 1 = 1`, and let `G = Spec H` be a formally smooth affine
group. If `R → S` is surjective with nilpotent kernel, every homomorphism `T → G` over `S` is the
base change of a homomorphism over `R`. -/
theorem exists_map_id_eq_of_isNilpotent_ker [Algebra.FormallySmooth R H] {φ : K →ₗ[R] R}
    (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1) {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) (hker : IsNilpotent (RingHom.ker (algebraMap R S)))
    (g₀ : S ⊗[R] H →ₐc[S] S ⊗[R] K) :
    ∃ g : H →ₐc[R] K, Bialgebra.TensorProduct.map (BialgHom.id S S) g = g₀ := by
  -- Lift the underlying algebra homomorphism, then correct it.
  let γ : H →ₐ[R] S ⊗[R] K := (g₀ : S ⊗[R] H →ₐ[S] S ⊗[R] K).restrictScalars R |>.comp includeRight
  have hK := Algebra.TensorProduct.ker_includeRight_of_surjective (T := K) hS
  have hsurj : Function.Surjective (includeRight : K →ₐ[R] S ⊗[R] K) :=
    includeRight_surjective K hS
  let f := Algebra.FormallySmooth.liftOfSurjective γ includeRight hsurj
    (hK ▸ hker.map (Ideal.mapHom (algebraMap R K)))
  have hf (h : H) : (1 : S) ⊗ₜ[R] f h = g₀ (1 ⊗ₜ h) :=
    Algebra.FormallySmooth.liftOfSurjective_apply γ includeRight hsurj _ h
  obtain ⟨g, hg⟩ := exists_sub_mem_map_of_isNilpotent hφ hφ₁ hker f fun h ↦ by
    rw [← Algebra.TensorProduct.ker_includeRight_of_surjective hS, RingHom.mem_ker, map_sub,
      sub_eq_zero]
    refine (AlgebraTensorModule.distribBaseChange R S K K).injective
      ((TauCeti.Coalgebra.baseChange_comul_tmul S 1 (f h)).symm.trans ?_)
    rw [hf, ← CoalgHomClass.map_comp_comul_apply, TauCeti.Coalgebra.baseChange_comul_tmul]
    induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y => simp [← hf]
  refine ⟨g, coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))⟩
  have h₁ := hg h
  rw [← hK, RingHom.mem_ker, map_sub, sub_eq_zero] at h₁
  simpa [hf] using h₁

end BialgHom
