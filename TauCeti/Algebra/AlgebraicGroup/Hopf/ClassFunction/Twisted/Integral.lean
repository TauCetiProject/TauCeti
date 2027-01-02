/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Character
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Twisted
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
rank, whose weights for `T` generate a group that contains `X ^ f`, and an endomorphism `F` of `V`
of finite order with `F g = σ(g) F` for all points `g` of `G`.

The proof does not use the Weyl group or highest weights. Let `F ^ n = 1`, and let `t` be the
universal point of `T`. The coefficients of the characteristic polynomial of `t F` are restrictions
of twisted class functions. By the Cayley–Hamilton theorem `t F` is integral over these
restrictions, and so is `(t F) ^ n`, which is the action of the twisted norm
`t σ(t) ⋯ σ ^ (n - 1)(t)`. This element of `T` acts on the weight space of `x` by the character
`x f(x) ⋯ f ^ (n - 1)(x)`, which is `x ^ n` if `f` fixes `x`. The determinant of `t F` is a unit, so
the same holds for the inverses of these characters.

It follows that every character of the algebra of twisted class functions with values in an
algebraically closed field is the evaluation at a point of `T`, if it is zero on the kernel of the
restriction map.

## Main results

* `BialgHom.isIntegral_twistedClassFunctionsRestrictFixed`: `k[X ^ f]` is integral over the
  restrictions of the twisted class functions.
* `BialgHom.exists_mapDomain_comp_val_eq`: a character of the algebra of twisted class functions
  that is zero on the kernel of the restriction map is the evaluation at a point of `T`.

## References

* A. Borel, *Automorphic L-functions*, §6.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open Module Polynomial TensorProduct WithConv TauCeti TauCeti.Comodule TauCeti.DiagonalizableGroup

namespace BialgHom

section Integral

variable {k H V X : Type*} [CommGroup X] [CommRing k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] {σ : H →ₐc[k] H} {F : Module.End k V} {f : X →* X}
  {π : H →ₐc[k] MonoidAlgebra k X}

variable (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
    corestrictCoact (M := V) σ.toCoalgHom ∘ₗ F) {n : ℕ} (hn : n ≠ 0) (hFn : F ^ n = 1)

include hF hFn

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
    ← π.mapDomain.map_twistedNorm (mapDomain_pointsMap hσ), mapDomain_apply,
    mapDomain_apply, ofConv_toConv, ofConv_toConv, ofConv_toConv, AlgHom.id_comp] at h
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
  rw [h0, F.isUnit_coeff_zero_twistedCharpoly_iff]
  exact isUnit_endOfPoint_comp_baseChange (.of_pow_eq_one hFn hn) (toConv (AlgHom.id k H))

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
  -- This is the definition of the local algebra.
  have hφ : algebraMap (twistedClassFunctions σ) (MonoidAlgebra k X) =
      ((π : H →ₐ[k] MonoidAlgebra k X) : H →+* MonoidAlgebra k X).comp
        (algebraMap (twistedClassFunctions σ) H) := rfl
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hx
  obtain ⟨Q, hQ, hQ0, hQF⟩ := exists_monic_map_eq_twistedCharpoly hF hn hFn
  -- The product `t F`, for the universal point `t` of `D(X)`, satisfies the polynomial `Q`.
  obtain ⟨u, hu⟩ := isUnit_endOfPoint_comp_baseChange (.of_pow_eq_one hFn hn)
    (toConv (π : H →ₐ[k] MonoidAlgebra k X))
  rw [ofConv_toConv] at hu
  have h := LinearMap.aeval_self_charpoly
    (endOfPoint V (π : H →ₐ[k] MonoidAlgebra k X) ∘ₗ F.baseChange (MonoidAlgebra k X))
  rw [← AlgHom.map_twistedCharpoly, ← hQF, Polynomial.map_map, ← hφ,
    aeval_map_algebraMap] at h
  -- Only `0` annihilates `1 ⊗ v`, because `k[X]` is flat and `V` is torsion-free over `k`.
  have hinj :
      Function.Injective fun c : MonoidAlgebra k X ↦ c • (1 : MonoidAlgebra k X) ⊗ₜ[k] v := by
    convert (Module.Flat.lTensor_preserves_injective_linearMap (M := MonoidAlgebra k X)
      (LinearMap.toSpanSingleton k V v) (smul_left_injective k hv0)).comp
        (TensorProduct.rid k (MonoidAlgebra k X)).symm.injective using 2 with c
    simp [TensorProduct.smul_tmul']
  let y := (MonoidAlgebra.of k X).toHomUnits
  have hy (z : X) : (y z : MonoidAlgebra k X) = .single z 1 := by
    rw [MonoidHom.coe_toHomUnits, MonoidAlgebra.of_apply]
  have hint := u.isIntegral_and_isIntegral_inv_of_pow_apply_eq_smul (y := y (f.twistedNorm n x))
    hQ hQ0 (by rwa [hu])
    (by rw [hu, hy, endOfPoint_comp_baseChange_pow_one_tmul hF hFn hσ hv]) hinj
  rw [← map_inv, hy, hy] at hint
  -- `IsIntegral` is by definition `IsIntegralElem` for the algebra map, here `φ`.
  exact hint

/-- The twisted norms of the characters in the group generated by the weights of `V` are integral
over the restrictions of the twisted class functions. -/
private theorem isIntegralElem_single_twistedNorm [IsDomain k] {x : X}
    (hx : x ∈ Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥}) :
    ((π : H →ₐ[k] MonoidAlgebra k X).comp (twistedClassFunctions σ).val).IsIntegralElem
      (.single (f.twistedNorm n x) 1) := by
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
/-- **Integrality of the restriction of twisted class functions.** Let `k` be a domain, and let
`T = D(X)` be a
diagonalizable group with a homomorphism to `G`, on which `σ` acts through `f`. Let `V` be a
representation of `G`, free of finite rank, whose weights for `T` generate a group that contains
`X ^ f`, and let `F` be an endomorphism of `V` of finite order with `F g = σ(g) F` for all points
`g`. Then `k[X ^ f]` is integral over the restrictions of the twisted class functions of `G`. -/
theorem isIntegral_twistedClassFunctionsRestrictFixed [IsDomain k]
    (hgen : fixedSubgroup f ≤ Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥}) :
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
      -- Both algebra maps are by definition the homomorphisms that define the local algebras.
      commutes' := mapDomain_twistedClassFunctionsRestrictFixed π hσ }
  -- On elements `ι` is by definition `MonoidAlgebra.mapDomain`.
  have hιapply (q : MonoidAlgebra k (fixedSubgroup f)) :
      ι q = MonoidAlgebra.mapDomain Subtype.val q := rfl
  have hι : Function.Injective ι := fun p q h ↦
    MonoidAlgebra.mapDomain_injective Subtype.val_injective (by rwa [← hιapply, ← hιapply])
  rw [← RingHom.algebraMap_toAlgebra ψ.toRingHom, algebraMap_isIntegral_iff, Algebra.isIntegral_def]
  intro q
  induction q using MonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add p q hp hq => exact hp.add hq
  | single x c =>
    -- On `X ^ f` the twisted norm is the `n`-th power.
    -- `IsIntegral` is by definition `IsIntegralElem` for the local algebra map.
    have h : IsIntegral (twistedClassFunctions σ)
        (.single (f.twistedNorm n x) 1 : MonoidAlgebra k X) :=
      isIntegralElem_single_twistedNorm hF hn hFn hσ (hgen x.property)
    rw [f.twistedNorm_eq_pow_of_apply_eq_self (mem_fixedSubgroup.mp x.property)] at h
    have hx : IsIntegral (twistedClassFunctions σ)
        (.single x 1 : MonoidAlgebra k (fixedSubgroup f)) := by
      refine (isIntegral_algHom_iff ι hι).mp (.of_pow (Nat.pos_of_ne_zero hn) ?_)
      rwa [hιapply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_pow, one_pow]
    have h := hx.smul c
    rwa [MonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h

end Integral

/-- **Characters of the algebra of twisted class functions come from points of the torus.** Let `L`
be an algebraically closed field over `k`. If `k[X ^ f]` is integral over the restrictions to `D(X)`
of the twisted class functions, then each character of the algebra of twisted class functions with
values in `L` that is zero on the kernel of the restriction is the evaluation at an `L`-point
of `D(X)`. -/
theorem exists_mapDomain_comp_val_eq {k H X L : Type*} [CommRing k] [Field L] [IsAlgClosed L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [CommGroup X] {f : X →* X} {σ : H →ₐc[k] H}
    {π : H →ₐc[k] MonoidAlgebra k X}
    {hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π}
    (hint : (twistedClassFunctionsRestrictFixed π hσ).toRingHom.IsIntegral)
    (θ : twistedClassFunctions σ →ₐ[k] L)
    (hker : RingHom.ker (twistedClassFunctionsRestrictFixed π hσ).toRingHom ≤
      RingHom.ker θ.toRingHom) :
    ∃ t : WithConv (MonoidAlgebra k X →ₐ[k] L),
      (π.mapDomain t).ofConv.comp (twistedClassFunctions σ).val = θ := by
  obtain ⟨η, hη⟩ := AlgHom.exists_algHom_comp_eq_of_isIntegral _ θ hint hker
  -- The characters of `X ^ f` extend to `X`, because `Lˣ` is divisible.
  obtain ⟨χ, hχ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (fixedSubgroup f).subtype_injective (pointsMulEquiv (toConv η))
  refine ⟨toConv (point χ), AlgHom.ext fun p ↦ ?_⟩
  rw [AlgHom.comp_apply, Subalgebra.val_apply, ← point_twistedClassFunctionsRestrictFixed π hσ, hχ,
    ← hη, AlgHom.comp_apply, ← ofConv_toConv (point _), ← pointsMulEquiv_symm_apply,
    MulEquiv.symm_apply_apply, ofConv_toConv]

end BialgHom
