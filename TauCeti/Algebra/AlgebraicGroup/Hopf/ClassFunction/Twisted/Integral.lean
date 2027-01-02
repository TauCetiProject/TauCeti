/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Character
import TauCeti.Algebra.Group.Hom.TwistedNorm.Commute
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Units

/-!
# Integrality of the restriction of twisted class functions to a torus

Let `σ` be an endomorphism of an affine group `G = Spec H` over a domain `k`, and let `T = D(X)` be
a diagonalizable group with a homomorphism to `G`, on which `σ` acts through an endomorphism `f` of
`X`. Restriction to `T` maps the algebra of twisted class functions of `G` to `k[X ^ f]`. This file
shows that `k[X ^ f]` is integral over the image, if `G` has a representation `V`, free of finite
rank, whose weights for `T` generate `X`, and an endomorphism `F` of `V` of finite order with
`F g = σ(g) F` for all points `g` of `G`.

The proof does not use the Weyl group or highest weights. Let `F ^ n = 1`, and let `t` be the
universal point of `T`. The coefficients of the characteristic polynomial of `t F` are restrictions
of twisted class functions. By the Cayley–Hamilton theorem `t F` is integral over these
restrictions, and so is `(t F) ^ n`, which is the action of the twisted norm
`t σ(t) ⋯ σ ^ (n - 1)(t)`. This element of `T` acts on the weight space of `x` by the character
`x f(x) ⋯ f ^ (n - 1)(x)`, which is `x ^ n` if `f` fixes `x`. The determinant of `t F` is a unit, so
the same holds for the inverses of these characters.

If `k` is an algebraically closed field and the restriction map is injective, it follows that every
character of the algebra of twisted class functions is the evaluation at a point of `T`.

## Main results

* `BialgHom.isIntegral_twistedClassFunctionsRestrictFixed`: `k[X ^ f]` is integral over the
  restrictions of the twisted class functions.
* `BialgHom.exists_mapDomain_comp_val_eq`: every character of the algebra of twisted class functions
  is the evaluation at a point of `T`.

## References

* A. Borel, *Automorphic L-functions*, §6.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open Module Polynomial TensorProduct WithConv TauCeti TauCeti.Comodule TauCeti.DiagonalizableGroup

namespace BialgHom

section Norm

variable {k H X A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommGroup X] {f : X →* X}
  [CommRing A] [Algebra k A] {π : H →ₐc[k] MonoidAlgebra k X} {σ : H →ₐc[k] H}

/-- The character `x` takes the twisted norm of a point `t` of `D(X)` to the value at `t` of the
twisted norm of `x`. -/
private theorem twistedNorm_pointsMap_ofConv_single (n : ℕ)
    (t : WithConv (MonoidAlgebra k X →ₐ[k] A)) (x : X) :
    ((pointsMap f).twistedNorm n t).ofConv (.single x 1) =
      t.ofConv (.single (f.twistedNorm n x) 1) := by
  induction n generalizing x with
  | zero => simp [← MonoidAlgebra.one_def]
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ, MonoidAlgebra.convMul_algHom_single_one, pointsMap_apply,
      MonoidHom.twistedNorm_succ, ← one_mul (1 : k), ← MonoidAlgebra.single_mul_single, map_mul,
      one_mul]
    simp [ih, MonoidHom.map_twistedNorm f (τ := f) (τ' := f) fun _ ↦ rfl]

/-- The homomorphism `D(X) → G` is compatible with twisted norms. -/
private theorem twistedNorm_mapDomain
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) (n : ℕ)
    (t : WithConv (MonoidAlgebra k X →ₐ[k] A)) :
    σ.mapDomain.twistedNorm n (π.mapDomain t) = π.mapDomain ((pointsMap f).twistedNorm n t) := by
  refine (π.mapDomain.map_twistedNorm (τ' := σ.mapDomain) (fun t ↦ ?_) n t).symm
  have h : pointsMap f t = (MonoidAlgebra.mapDomainBialgHom k f).mapDomain t := by
    rw [pointsMap_apply, mapDomain_apply]
  rw [h, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← mapDomain_comp, ← mapDomain_comp, hσ]

end Norm

section Integral

variable {k H V X : Type*} [CommGroup X] [CommRing k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] {σ : H →ₐc[k] H} {F : Module.End k V} {f : X →* X}
  {π : H →ₐc[k] MonoidAlgebra k X}

section Eigenvector

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra A (MonoidAlgebra k X)]
  [IsScalarTower k A (MonoidAlgebra k X)] [IsDomain k] [Module.IsTorsionFree k V]
  {T : Module.End (MonoidAlgebra k X) (MonoidAlgebra k X ⊗[k] V)} {v : V}

/-- If an endomorphism `T` of `k[X] ⊗ V` is integral over `A` and `T (1 ⊗ v) = e • (1 ⊗ v)` for some
`v ≠ 0`, then `e` is integral over `A`. -/
private theorem isIntegral_of_apply_one_tmul (hT : IsIntegral A T) (hv : v ≠ 0)
    {e : MonoidAlgebra k X} (h : T (1 ⊗ₜ v) = e • 1 ⊗ₜ v) : IsIntegral A e := by
  obtain ⟨p, hp, h0⟩ := hT
  refine ⟨p, hp, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap (MonoidAlgebra k X)] at h0
  have h1 := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p.map (algebraMap A _)) h
  rw [h0, LinearMap.zero_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    eval_map] at h1
  -- The coefficient functionals of `k[X]` detect that `b ⊗ v = 0` only for `b = 0`.
  ext x
  let c : MonoidAlgebra k X →ₗ[k] k :=
    FunLike.evalLinearMap k (X →₀ k) x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  simpa [c, hv] using congrArg (TensorProduct.lid k V) (congrArg (c.rTensor V) h1.symm)

/-- Let a monic polynomial over `A` with invertible constant term annihilate the automorphism
`u`, and suppose that `u ^ n` acts on `1 ⊗ v`, for some `v ≠ 0`, by the character `y`. Then `y` and
its inverse are integral over `A`. -/
private theorem isIntegral_single_of_pow_apply_one_tmul
    {u : (Module.End (MonoidAlgebra k X) (MonoidAlgebra k X ⊗[k] V))ˣ} {p : A[X]} (hp : p.Monic)
    (hp0 : IsUnit (p.coeff 0)) (hu : Polynomial.aeval u.val p = 0) (hv : v ≠ 0) {n : ℕ} {y : X}
    (h : (u.val ^ n) (1 ⊗ₜ v) = (.single y 1 : MonoidAlgebra k X) • (1 ⊗ₜ v)) :
    IsIntegral A (.single y 1 : MonoidAlgebra k X) ∧
      IsIntegral A (.single y⁻¹ 1 : MonoidAlgebra k X) := by
  have hint : IsIntegral A u.val := ⟨p, hp, by rwa [← aeval_def]⟩
  refine ⟨isIntegral_of_apply_one_tmul (hint.pow n) hv h, ?_⟩
  refine isIntegral_of_apply_one_tmul ((u.isIntegral_inv_of_aeval_eq_zero hu hp0).pow n) hv ?_
  have h1 : (u⁻¹.val ^ n) ((u.val ^ n) (1 ⊗ₜ v)) = 1 ⊗ₜ v := by
    rw [← mul_apply_eq_comp, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.inv_mul, one_apply_eq_self]
  rw [h, map_smul] at h1
  nth_rw 2 [← h1]
  rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
    ← MonoidAlgebra.one_def, one_smul]

end Eigenvector

variable (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
    corestrictCoact (M := V) σ.toCoalgHom ∘ₗ F) {n : ℕ} (hn : n ≠ 0) (hFn : F ^ n = 1)

include hF hFn

include hn in
/-- The product `g F` is invertible, because its `n`-th power is the action of a point. -/
private theorem isUnit_endOfPoint_comp_baseChange {A : Type*} [CommRing A] [Algebra k A]
    (g : WithConv (H →ₐ[k] A)) : IsUnit (endOfPoint V g.ofConv ∘ₗ F.baseChange A) := by
  refine (isUnit_pow_iff hn).mp ?_
  rw [endOfPoint_comp_baseChange_pow hF, hFn, Module.End.one_eq_id, LinearMap.baseChange_id,
    LinearMap.comp_id, ← pointsRepresentation_apply]
  exact (Group.isUnit _).map (pointsRepresentation V)

/-- The `n`-th power of `t F`, for the universal point `t` of `D(X)`, acts on a weight vector for
the weight `x` by the twisted norm of `x`. -/
private theorem endOfPoint_comp_baseChange_pow_one_tmul
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) :
    ((endOfPoint V (π : H →ₐ[k] MonoidAlgebra k X) ∘ₗ F.baseChange (MonoidAlgebra k X)) ^ n)
      (1 ⊗ₜ v) = (.single (f.twistedNorm n x) 1 : MonoidAlgebra k X) • (1 ⊗ₜ[k] v) := by
  have h := endOfPoint_comp_baseChange_pow hF
    (π.mapDomain (toConv (AlgHom.id k (MonoidAlgebra k X)))) n
  rw [hFn, Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.comp_id,
    twistedNorm_mapDomain hσ, mapDomain_apply, mapDomain_apply, ofConv_toConv, ofConv_toConv,
    ofConv_toConv, AlgHom.id_comp] at h
  rw [h, DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V π _ _ hv,
    twistedNorm_pointsMap_ofConv_single, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    ofConv_toConv, AlgHom.id_apply]

variable [Module.Free k V] [Module.Finite k V]

include hn

/-- The twisted characteristic polynomial has coefficients in the algebra of twisted class
functions, and its constant term is a unit there. -/
private theorem exists_monic_map_eq_twistedCharpoly : ∃ Q : (twistedClassFunctions σ)[X],
    Q.Monic ∧ IsUnit (Q.coeff 0) ∧
      Q.map (algebraMap (twistedClassFunctions σ) H) = twistedCharpoly k H V F := by
  have hlift : twistedCharpoly k H V F ∈ lifts (algebraMap (twistedClassFunctions σ) H) :=
    (lifts_iff_coeff_lifts _).mpr fun i ↦
      ⟨⟨_, coeff_twistedCharpoly_mem_twistedClassFunctions hF i⟩, rfl⟩
  obtain ⟨Q, hQ, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic hlift F.monic_twistedCharpoly
  refine ⟨Q, hmonic, isUnit_twistedClassFunctions_iff.mpr ?_, hQ⟩
  have h0 : (Q.coeff 0 : H) = (twistedCharpoly k H V F).coeff 0 := by
    rw [← hQ, coeff_map, Subalgebra.algebraMap_apply]
  have hdet := LinearMap.isUnit_det _
    (isUnit_endOfPoint_comp_baseChange hF hn hFn (toConv (AlgHom.id k H)))
  rw [LinearMap.det_eq_sign_charpoly_coeff, ofConv_toConv, ← F.twistedCharpoly_def] at hdet
  exact h0 ▸ isUnit_of_mul_isUnit_right hdet

variable (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)

include hσ

/-- The twisted norm of a weight `x` of `V` and its inverse are integral over the restrictions of
the twisted class functions. -/
private theorem isIntegralElem_single_twistedNorm_of_weightSpace_ne_bot [IsDomain k] {x : X}
    (hx : weightSpace V π.toCoalgHom x ≠ ⊥) :
    ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).IsIntegralElem
        (.single (f.twistedNorm n x) 1) ∧
      ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).IsIntegralElem
        (.single (f.twistedNorm n x)⁻¹ 1) := by
  let φ : twistedClassFunctions σ →ₐ[k] MonoidAlgebra k X :=
    (π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val
  let _ : Algebra (twistedClassFunctions σ) (MonoidAlgebra k X) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (twistedClassFunctions σ) (MonoidAlgebra k X) :=
    .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hx
  obtain ⟨Q, hQ, hQ0, hQF⟩ := exists_monic_map_eq_twistedCharpoly hF hn hFn
  -- The product `t F`, for the universal point `t` of `D(X)`, satisfies the polynomial `Q`.
  obtain ⟨u, hu⟩ := isUnit_endOfPoint_comp_baseChange hF hn hFn
    (toConv (π : H →ₐ[k] MonoidAlgebra k X))
  rw [ofConv_toConv] at hu
  refine isIntegral_single_of_pow_apply_one_tmul (u := u) hQ hQ0 ?_ hv0
    (hu ▸ endOfPoint_comp_baseChange_pow_one_tmul hF hFn hσ hv)
  have h := LinearMap.aeval_self_charpoly
    (endOfPoint V (π : H →ₐ[k] MonoidAlgebra k X) ∘ₗ F.baseChange (MonoidAlgebra k X))
  rw [← map_twistedCharpoly, ← hQF, Polynomial.map_map] at h
  rwa [hu, ← aeval_map_algebraMap (MonoidAlgebra k X)]

/-- If the weights of `V` generate `X`, then the twisted norms of all characters are integral over
the restrictions of the twisted class functions. -/
private theorem isIntegralElem_single_twistedNorm [IsDomain k]
    (hgen : Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} = ⊤) (x : X) :
    ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).IsIntegralElem
      (.single (f.twistedNorm n x) 1) := by
  have hx : x ∈ Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} := hgen ▸ Subgroup.mem_top x
  let φ := ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).toRingHom
  suffices h : φ.IsIntegralElem (.single (f.twistedNorm n x) 1) ∧
      φ.IsIntegralElem (.single (f.twistedNorm n x)⁻¹ 1) from h.1
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact isIntegralElem_single_twistedNorm_of_weightSpace_ne_bot hF hn hFn hσ hx
  | one => simpa [← MonoidAlgebra.one_def] using φ.isIntegralElem_one
  | mul x y _ _ hx hy =>
    rw [f.twistedNorm_mul_of_commute fun _ _ _ _ ↦ .all _ _, mul_inv, ← one_mul (1 : k),
      ← MonoidAlgebra.single_mul_single, ← MonoidAlgebra.single_mul_single]
    exact ⟨hx.1.mul φ hy.1, hx.2.mul φ hy.2⟩
  | inv x _ hx =>
    rw [f.twistedNorm_inv_of_commute fun _ _ _ _ ↦ .all _ _, inv_inv]
    exact hx.symm

variable (π) in
/-- **Integrality of the restriction of twisted class functions.** Let `T = D(X)` be a
diagonalizable group with a homomorphism to `G`, on which `σ` acts through `f`. Let `V` be a
representation of `G`, free of finite rank, whose weights for `T` generate `X`, and let `F` be an
endomorphism of `V` of finite order with `F g = σ(g) F` for all points `g`. Then `k[X ^ f]` is
integral over the restrictions of the twisted class functions of `G`. -/
theorem isIntegral_twistedClassFunctionsRestrictFixed [IsDomain k]
    (hgen : Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} = ⊤) :
    (twistedClassFunctionsRestrictFixed π hσ).toRingHom.IsIntegral := by
  let _ : Algebra (twistedClassFunctions σ) (MonoidAlgebra k X) :=
    ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).toRingHom.toAlgebra
  let ψ := twistedClassFunctionsRestrictFixed π hσ
  let _ : Algebra (twistedClassFunctions σ) (MonoidAlgebra k (fixedSubgroup f)) :=
    ψ.toRingHom.toAlgebra
  have : IsScalarTower k (twistedClassFunctions σ) (MonoidAlgebra k (fixedSubgroup f)) :=
    .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let ι : MonoidAlgebra k (fixedSubgroup f) →ₐ[twistedClassFunctions σ] MonoidAlgebra k X :=
    { toRingHom := (MonoidAlgebra.mapDomainAlgHom k k (fixedSubgroup f).subtype).toRingHom
      commutes' := mapDomain_twistedClassFunctionsRestrictFixed π hσ }
  have hι : Function.Injective ι := MonoidAlgebra.mapDomain_injective Subtype.val_injective
  intro q
  refine (show IsIntegral (twistedClassFunctions σ) q from ?_)
  induction q using MonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add p q hp hq => exact hp.add hq
  | single x c =>
    -- On `X ^ f` the twisted norm is the `n`-th power.
    have h := isIntegralElem_single_twistedNorm hF hn hFn hσ hgen x
    rw [f.twistedNorm_eq_pow_of_apply_eq_self (mem_fixedSubgroup.mp x.property)] at h
    have hx : IsIntegral (twistedClassFunctions σ)
        (.single x 1 : MonoidAlgebra k (fixedSubgroup f)) := by
      refine (isIntegral_algHom_iff ι hι).mp (.of_pow (Nat.pos_of_ne_zero hn) ?_)
      have hιx : ι (.single x 1) = .single (x : X) 1 := MonoidAlgebra.mapDomain_single
      rwa [hιx, MonoidAlgebra.single_pow, one_pow]
    have h := hx.smul c
    rwa [MonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h

end Integral

/-- **Characters of the algebra of twisted class functions come from points of the torus.** Let `k`
be an algebraically closed field. If `k[X ^ f]` is an integral extension of the algebra of twisted
class functions by restriction to `D(X)`, then each character of this algebra is the evaluation at a
`k`-point of `D(X)`. -/
theorem exists_mapDomain_comp_val_eq {k H X : Type*} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [CommGroup X] {f : X →* X} {σ : H →ₐc[k] H} {π : H →ₐc[k] MonoidAlgebra k X}
    {hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π}
    (hint : (twistedClassFunctionsRestrictFixed π hσ).toRingHom.IsIntegral)
    (hinj : Function.Injective (twistedClassFunctionsRestrictFixed π hσ))
    (θ : twistedClassFunctions σ →ₐ[k] k) : ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (π.mapDomain t).ofConv.comp (twistedClassFunctions σ).val = θ := by
  obtain ⟨η, hη⟩ := AlgHom.exists_algHom_comp_eq_of_isIntegral _ θ hint
    (((RingHom.injective_iff_ker_eq_bot _).mp hinj).trans_le bot_le)
  -- The characters of `X ^ f` extend to `X`, because `kˣ` is divisible.
  obtain ⟨χ, hχ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective (pointsMulEquiv (toConv η))
  refine ⟨toConv (point χ), AlgHom.ext fun p ↦ ?_⟩
  rw [AlgHom.comp_apply, Subalgebra.val_apply, ← point_twistedClassFunctionsRestrictFixed π hσ, hχ,
    ← hη, AlgHom.comp_apply, ← ofConv_toConv (point _), ← pointsMulEquiv_symm_apply,
    MulEquiv.symm_apply_apply, ofConv_toConv]

end BialgHom
