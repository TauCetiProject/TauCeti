/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.LaurentPolynomial
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Flat
public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.LinearAlgebra.OrbitSpan
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Finite-orbit Laurent-polynomial models of q-difference modules

Over any field `𝕜`, the Laurent polynomial ring `𝕜[T;T⁻¹]` is a principal ideal domain, so every
finite projective difference module over `𝕜[T;T⁻¹]` is free, and the determinant of any system
matrix in a finite basis has the form `c * T^d` with `c ∈ 𝕜ˣ`. For a nontrivially normed field `𝕜`
and any basepoint `a : 𝕜`, scalar extension along `ofLaurentPolynomial a : 𝕜[T;T⁻¹] →ₐ[𝕜]
meromorphicGerms 𝕜 a` is injective on every flat `𝕜[T;T⁻¹]`-module.

For a unit `q : 𝕜ˣ`, `r : ℕ`, `a : ℤ`, and a local `q`-difference module `M` over
`meromorphicGerms 𝕜 0`, the intrinsic *finite-orbit submodule* `finiteOrbitSubmodule M r a`
consists of all vectors `v ∈ M` whose forward orbit under `orbitOp M r a = z^(-a) Φ^r` spans a
finite-dimensional `𝕜`-vector space (equivalently, is annihilated by a nonzero polynomial in
`𝕜[X]`). This submodule is invariant under `𝕜[T;T⁻¹]`, `Φ`, and `Φ⁻¹`, and defines a functor
`finiteOrbitFunctor` with a natural comparison morphism `finiteOrbitComparison` from its scalar
extension to `M`.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), Definition 1.8.
-/

public noncomputable section

open CategoryTheory TensorProduct
open scoped LaurentPolynomial Polynomial Matrix ChangeOfRings

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.meromorphicGerms

universe u

section Orbit

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {q : 𝕜ˣ}

local notation "K" => meromorphicGerms 𝕜 0

/-- Iterating `Φ` is `rescale (q ^ k)`-semilinear. -/
theorem frobenius_iterate_smul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (k : ℕ) (f : K) (v : M.carrier) :
    M.frobenius^[k] (f • v) = rescale (q ^ k) f • M.frobenius^[k] v := by
  rw [TauCeti.iterate_map_smulₛₗ, map_pow, AlgEquiv.coe_pow]
  rfl

/-- The `𝕜`-linear orbit operator `v ↦ z^(-a) Φ^r v` on a local `q`-difference module. -/
def orbitOp (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    Module.End 𝕜 (RestrictScalars 𝕜 K M.carrier) where
  toFun v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm
    (coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (RestrictScalars.addEquiv 𝕜 K M.carrier v))
  map_add' v w := by rw [map_add, iterate_map_add, smul_add, map_add]
  map_smul' c v := by
    rw [RestrictScalars.addEquiv_map_smul, frobenius_iterate_smul, AlgEquiv.commutes,
      smul_comm, RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply]

/-- Evaluation formula for the orbit operator `z^(-a) Φ^r`. -/
@[simp]
theorem orbitOp_apply (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v) =
      coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (RestrictScalars.addEquiv 𝕜 K M.carrier v) :=
  (rfl)

/-- Multiplying by `z^m` multiplies `orbitOp M r a` by the constant `q^(r * m)`. -/
theorem orbitOp_smul_coordinate_zpow (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a m : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    orbitOp M r a (RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) v) =
      (q : 𝕜) ^ ((r : ℤ) * m) •
        RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) (orbitOp M r a v) := by
  apply (RestrictScalars.addEquiv 𝕜 K M.carrier).injective
  simp only [orbitOp_apply, RestrictScalars.lsmul_apply_apply, RestrictScalars.addEquiv_map_smul,
    AddEquiv.apply_symm_apply, frobenius_iterate_smul, map_zpow₀, rescale_coordinate, mul_zpow,
    smul_smul]
  congr 1; rw [Units.val_pow_eq_pow_val, map_pow, ← zpow_natCast, ← zpow_mul]; ring

/-- `orbitOp M r a` semilinearly commutes with `Φ` up to the constant `q^a`. -/
theorem orbitOp_frobenius (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier
        (orbitOp M r a ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm
          (M.frobenius (RestrictScalars.addEquiv 𝕜 K M.carrier v)))) =
      algebraMap 𝕜 K ((q : 𝕜) ^ a) •
        M.frobenius (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v)) := by
  simp only [orbitOp_apply, AddEquiv.apply_symm_apply,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [M.frobenius.map_smulₛₗ, smul_smul]
  congr 1
  change coordinate (0 : 𝕜) ^ (-a) =
    algebraMap 𝕜 K ((q : 𝕜) ^ a) * rescale q (coordinate (0 : 𝕜) ^ (-a))
  rw [map_zpow₀ (rescale q), rescale_coordinate, mul_zpow, ← map_zpow₀, ← mul_assoc, ← map_mul,
    ← zpow_add₀ (Units.ne_zero q), add_neg_cancel, zpow_zero, map_one, one_mul]

private theorem rescale_toRingEquiv_algebraMap (q : 𝕜ˣ) (c : 𝕜) :
    ((rescale q).toRingEquiv : K →+* K) (algebraMap 𝕜 K c) = algebraMap 𝕜 K c :=
  (rescale q).commutes c

/-- `orbitOp M r a` semilinearly commutes with `Φ⁻¹` up to the constant `q^(-a)`. -/
theorem orbitOp_frobeniusEquiv_symm (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier
        (orbitOp M r a ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm
          (M.frobeniusEquiv.symm (RestrictScalars.addEquiv 𝕜 K M.carrier v)))) =
      algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) •
        M.frobeniusEquiv.symm (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v)) := by
  apply M.frobenius_bijective.injective
  have h := orbitOp_frobenius M r a ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm
    (M.frobeniusEquiv.symm (RestrictScalars.addEquiv 𝕜 K M.carrier v)))
  rw [AddEquiv.apply_symm_apply, FrobeniusModuleCat.frobenius_frobeniusEquiv_symm,
    AddEquiv.symm_apply_apply] at h
  rw [M.frobenius.map_smulₛₗ, FrobeniusModuleCat.frobenius_frobeniusEquiv_symm, h,
    rescale_toRingEquiv_algebraMap,
    smul_smul, ← map_mul, ← zpow_add₀ (Units.ne_zero q), neg_add_cancel, zpow_zero,
    map_one, one_smul]

/-- Horizontal maps commute with the intrinsic orbit operator. -/
theorem map_orbitOp {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)}
    (φ : M ⟶ N) (r : ℕ) (a : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    φ.hom.f (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v)) =
      RestrictScalars.addEquiv 𝕜 K N.carrier
        (orbitOp N r a ((RestrictScalars.addEquiv 𝕜 K N.carrier).symm
          (φ.hom.f (RestrictScalars.addEquiv 𝕜 K M.carrier v)))) := by
  have hiter : Function.Semiconj φ.hom.f M.frobenius N.frobenius :=
    fun w ↦ FrobeniusModuleCat.map_frobenius φ w
  rw [orbitOp_apply, orbitOp_apply, AddEquiv.apply_symm_apply, map_smul, hiter.iterate_right r _]

/-- The intrinsic *finite-orbit submodule* of a local `q`-difference module for slope `a / r`:
the `𝕜[T;T⁻¹]`-submodule of vectors whose orbit under `z^(-a) Φ^r` spans a finite-dimensional
`𝕜`-vector space. -/
def finiteOrbitSubmodule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    Submodule 𝕜[T;T⁻¹] ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj
      M.carrier) where
  carrier := {v | Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
    (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v)))}
  zero_mem' := by
    have h0 : (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (0 : RestrictScalars 𝕜 K M.carrier)) ⊆
        {0} := by
      rintro _ ⟨n, rfl⟩
      exact iterate_map_zero (orbitOp M r a) n
    exact Module.Finite.span_of_finite 𝕜 ((Set.finite_singleton _).subset h0)
  add_mem' {v w} hv hw := by
    let e := RestrictScalars.addEquiv 𝕜 K M.carrier
    have heq : e.symm (v + w) = e.symm v + e.symm w := map_add e.symm (v : M.carrier) w
    change Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
      (orbitOp M r a)^[n] (e.symm _)))
    rw [heq]; exact add_mem_finite_orbit (orbitOp M r a) hv hw
  smul_mem' p v hv := by
    let e := RestrictScalars.addEquiv 𝕜 K M.carrier
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have heq : e.symm ((p₁ + p₂) • v) = e.symm (p₁ • v) + e.symm (p₂ • v) := by
        rw [add_smul]; exact map_add e.symm _ _
      change Module.Finite 𝕜
        (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (e.symm _)))
      rw [heq]; exact add_mem_finite_orbit (orbitOp M r a) hp₁ hp₂
    | C_mul_T m c =>
      let g := RestrictScalars.lsmul 𝕜 K M.carrier (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
      have hg (w : RestrictScalars 𝕜 K M.carrier) :
          orbitOp M r a (g w) = (q : 𝕜) ^ ((r : ℤ) * m) • g (orbitOp M r a w) := by
        have hgeq : g = c • RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) := by
          ext x; apply e.injective
          change (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m) • e x =
            algebraMap 𝕜 K c • (coordinate (0 : 𝕜) ^ m • e x)
          rw [mul_smul]
        rw [hgeq, LinearMap.smul_apply, map_smul, orbitOp_smul_coordinate_zpow, smul_comm,
          LinearMap.smul_apply]
      have heq : e.symm ((LaurentPolynomial.C c * LaurentPolynomial.T m : 𝕜[T;T⁻¹]) • v) =
          g (e.symm v) := e.injective <| by
        change ofLaurentPolynomial 0 (LaurentPolynomial.C c * LaurentPolynomial.T m) •
            (v : M.carrier) = (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m) • (v : M.carrier)
        rw [map_mul, AlgHom.apply_laurentPolynomial_C, ofLaurentPolynomial_T]
      change Module.Finite 𝕜
        (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (e.symm _)))
      rw [heq]; exact finite_orbit_of_semiconj (T := orbitOp M r a) g hg hv

/-- Membership in `finiteOrbitSubmodule` is finiteness of the `𝕜`-span of the orbit. -/
@[simp]
theorem mem_finiteOrbitSubmodule_iff (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ finiteOrbitSubmodule M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v))) := Iff.rfl

/-- Membership in `finiteOrbitSubmodule` is equivalent to annihilation by a nonzero polynomial
in `orbitOp M r a`. -/
theorem mem_finiteOrbitSubmodule_iff_exists_aeval_eq_zero
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ finiteOrbitSubmodule M r a ↔
      ∃ P : 𝕜[X], P ≠ 0 ∧
        Polynomial.aeval (orbitOp M r a) P ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) = 0 :=
  finite_orbit_iff_exists_aeval_eq_zero (orbitOp M r a)
    ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v)

private def restrictLinear {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (f : F) (hf : ∀ (c : 𝕜) x, f (algebraMap 𝕜 K c • x) = algebraMap 𝕜 K c • f x) :
    RestrictScalars 𝕜 K V →ₗ[𝕜] RestrictScalars 𝕜 K W where
  toFun w := (RestrictScalars.addEquiv 𝕜 K W).symm (f (RestrictScalars.addEquiv 𝕜 K V w))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' c w := by
    rw [RestrictScalars.addEquiv_map_smul, hf,
      RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply]

/-- `finiteOrbitSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobenius v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g := restrictLinear M.frobenius fun c w ↦ by
    rw [map_smulₛₗ, rescale_toRingEquiv_algebraMap]
  exact finite_orbit_of_semiconj (T := orbitOp M r a) g (c := (q : 𝕜) ^ a)
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      exact orbitOp_frobenius M r a w) hv

/-- `finiteOrbitSubmodule M r a` is stable under `Φ⁻¹`. -/
theorem frobeniusEquiv_symm_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobeniusEquiv.symm v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g := restrictLinear M.frobeniusEquiv.symm fun c w ↦ M.frobenius_bijective.injective <| by
    rw [FrobeniusModuleCat.frobenius_frobeniusEquiv_symm, M.frobenius.map_smulₛₗ,
      FrobeniusModuleCat.frobenius_frobeniusEquiv_symm, rescale_toRingEquiv_algebraMap]
  exact finite_orbit_of_semiconj (T := orbitOp M r a) g (c := (q : 𝕜) ^ (-a))
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      exact orbitOp_frobeniusEquiv_symm M r a w) hv

/-- Horizontal maps preserve `finiteOrbitSubmodule`. -/
theorem map_mem_finiteOrbitSubmodule
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    φ.hom.f v ∈ finiteOrbitSubmodule N r a := by
  let eN := RestrictScalars.addEquiv 𝕜 K N.carrier
  let g := restrictLinear φ.hom.f.hom fun _ _ ↦ map_smul _ _ _
  exact finite_orbit_of_semiconj (T := orbitOp M r a) g (c := 1) (fun w ↦ eN.injective <| by
    rw [one_smul]
    simp only [g, restrictLinear, LinearMap.coe_mk, AddHom.coe_mk]
    exact (map_orbitOp φ r a w).symm) hv

/-- The `𝕜[T;T⁻¹]`-difference module obtained by restricting `Φ` to `finiteOrbitSubmodule`. -/
-- Exposed so the carrier is definitionally `ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)`.
@[expose]
def finiteOrbitModule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) : FrobeniusModuleCat (LaurentPolynomial.rescale 𝕜 q).toRingHom :=
  let eR : 𝕜[T;T⁻¹] ≃+* 𝕜[T;T⁻¹] := (AlgEquiv.ofAlgHom (LaurentPolynomial.rescale 𝕜 q)
    (LaurentPolynomial.rescale 𝕜 q⁻¹)
    (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp)).toRingEquiv
  let heR : (eR : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]) = (LaurentPolynomial.rescale 𝕜 q).toRingHom :=
    RingHom.ext fun _ ↦ rfl
  let F : finiteOrbitSubmodule M r a →ₛₗ[(LaurentPolynomial.rescale 𝕜 q).toRingHom]
      finiteOrbitSubmodule M r a :=
    { toFun := fun v ↦ ⟨M.frobenius v.val, frobenius_mem_finiteOrbitSubmodule M r a v.property⟩
      map_add' := fun v w ↦ Subtype.ext (map_add M.frobenius v.val w.val)
      map_smul' := fun p v ↦ Subtype.ext <|
        (M.frobenius.map_smulₛₗ (ofLaurentPolynomial 0 p) v.val).trans
          (congrArg (· • M.frobenius v.val) (rescale_ofLaurentPolynomial q p)) }
  let Fe : finiteOrbitSubmodule M r a ≃ₛₗ[(eR : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹])]
      finiteOrbitSubmodule M r a :=
    { toFun := F
      invFun := fun v ↦ ⟨M.frobeniusEquiv.symm v.val,
        frobeniusEquiv_symm_mem_finiteOrbitSubmodule M r a v.property⟩
      left_inv := fun v ↦ Subtype.ext (M.frobeniusEquiv_symm_frobenius v.val)
      right_inv := fun v ↦ Subtype.ext (M.frobenius_frobeniusEquiv_symm v.val)
      map_add' := F.map_add'
      map_smul' := F.map_smul' }
  have : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap
      (LaurentPolynomial.rescale 𝕜 q).toRingHom
      (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))
      (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))).symm F) := by
    let aux : ∀ {σ : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]}, (eR : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]) = σ →
        ∀ (f : finiteOrbitSubmodule M r a →ₛₗ[σ] _), (∀ x, f x = Fe x) →
        IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ
          (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))
          (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))).symm f) := by
      intro σ hσ f hf; subst hσ
      rw [show f = Fe.toLinearMap from LinearMap.ext hf]
      exact ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap eR
        (M := ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))
        (N := ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)) Fe
    exact aux heR F fun _ ↦ rfl
  FrobeniusModuleCat.ofFrobenius (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)) F

/-- Action of the Frobenius operator on `finiteOrbitModule M r a`. -/
@[simp]
theorem finiteOrbitModule_frobenius_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : (finiteOrbitModule M r a).carrier) :
    ((finiteOrbitModule M r a).frobenius v).val = M.frobenius v.val := by
  dsimp only [finiteOrbitModule]; rw [FrobeniusModuleCat.frobenius_ofFrobenius]; rfl

/-- The functor sending a local `q`-difference module to its intrinsic finite-orbit
`𝕜[T;T⁻¹]`-module for slope `a / r`. -/
-- The public map equation and comparison use the object as a subtype of the carrier.
@[expose]
def finiteOrbitFunctor (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) ⥤
      FrobeniusModuleCat (LaurentPolynomial.rescale 𝕜 q).toRingHom where
  obj M := finiteOrbitModule M r a
  map {M N} φ :=
    FrobeniusModuleCat.homMkOfFrobenius
      (ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
        (Y := (finiteOrbitModule N r a).carrier)
        { toFun := fun v ↦ ⟨((ModuleCat.restrictScalars
              (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map φ.hom.f) v.val,
            map_mem_finiteOrbitSubmodule φ r a v.property⟩
          map_add' := fun v w ↦ Subtype.ext (map_add _ v.val w.val)
          map_smul' := fun p v ↦ Subtype.ext (map_smul _ p v.val) })
      (fun v ↦ Subtype.ext <|
        (congrArg φ.hom.f (finiteOrbitModule_frobenius_val M r a v)).trans
          ((FrobeniusModuleCat.map_frobenius φ v.val).trans
            (finiteOrbitModule_frobenius_val N r a ⟨φ.hom.f v.val,
              map_mem_finiteOrbitSubmodule φ r a v.property⟩).symm))
  map_id M := FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _).trans
      ((ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl).trans
        (FrobeniusModuleCat.id_hom_f (finiteOrbitModule M r a)).symm)
  map_comp _ _ := FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _).trans <|
      Eq.symm <| (FrobeniusModuleCat.comp_hom_f _ _).trans <|
        (congrArg₂ (· ≫ ·) (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _)
          (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _)).trans <|
          ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp]
theorem finiteOrbitFunctor_obj (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (finiteOrbitFunctor q r a).obj M = finiteOrbitModule M r a := (rfl)

@[simp] theorem finiteOrbitFunctor_map_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (finiteOrbitModule M r a).carrier) :
    (((finiteOrbitFunctor q r a).map φ).hom.f v).val = φ.hom.f v.val :=
  congrArg (fun g : (finiteOrbitModule M r a).carrier ⟶ (finiteOrbitModule N r a).carrier ↦
      (g v).val)
    (FrobeniusModuleCat.homMkOfFrobenius_hom_f
      (M := finiteOrbitModule M r a) (N := finiteOrbitModule N r a) _ _)

/-- The canonical comparison morphism from the scalar extension of `finiteOrbitModule M r a`
to `M`, sending `g ⊗ v` to `g • v`. -/
def finiteOrbitComparison (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    (FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).obj (finiteOrbitModule M r a) ⟶ M :=
  let incl : (finiteOrbitModule M r a).carrier ⟶
      (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier :=
    ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
      (Y := (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier)
      (finiteOrbitSubmodule M r a).subtype
  let fK : ((FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).obj (finiteOrbitModule M r a)).carrier ⟶ M.carrier :=
    ((ModuleCat.extendRestrictScalarsAdj (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).homEquiv
      _ _).symm incl
  FrobeniusModuleCat.homMkOfFrobenius fK fun x ↦
    FrobeniusModuleCat.map_extendScalars_frobenius (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q) fK (fun v ↦ by
        have hv := ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
          (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom incl
        exact (hv ((finiteOrbitModule M r a).frobenius v)).trans
          ((finiteOrbitModule_frobenius_val M r a v).trans (congrArg M.frobenius (hv v).symm))) x

/-- Action of `finiteOrbitComparison` on pure tensors. -/
@[simp↓]
theorem finiteOrbitComparison_tmul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (g : K) (v : (finiteOrbitModule M r a).carrier) :
    (finiteOrbitComparison M r a).hom.f
      (g ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v) = g • v.val := by
  let incl : (finiteOrbitModule M r a).carrier ⟶
      (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier :=
    ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
      (Y := (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier)
      (finiteOrbitSubmodule M r a).subtype
  have h1 : (finiteOrbitComparison M r a).hom.f =
      ((ModuleCat.extendRestrictScalarsAdj (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).homEquiv
        _ _).symm incl := by
    rw [finiteOrbitComparison]; exact FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _
  rw [h1]
  exact (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul
    (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom g v).symm).trans
    ((map_smul _ g _).trans (congrArg (g • ·)
      (ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
        (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom incl v)))

/-- Naturality of `finiteOrbitComparison`. -/
theorem finiteOrbitComparison_naturality (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    (FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).map ((finiteOrbitFunctor q r a).map φ) ≫
      finiteOrbitComparison N r a = finiteOrbitComparison M r a ≫ φ := by
  apply FrobeniusModuleCat.hom_ext
  erw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.extendScalars_map_hom_f,
    FrobeniusModuleCat.comp_hom_f]
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  erw [ModuleCat.comp_apply (finiteOrbitComparison M r a).hom.f φ.hom.f,
    ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    finiteOrbitComparison_tmul, finiteOrbitComparison_tmul, one_smul, one_smul,
    finiteOrbitFunctor_map_val]

/-- Extension of the finite-orbit module maps naturally to the original local module. -/
def finiteOrbitComparisonNatTrans (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    finiteOrbitFunctor q r a ⋙ FrobeniusModuleCat.extendScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom (ofLaurentPolynomial_comp_rescale q) ⟶ 𝟭 _ where
  app M := finiteOrbitComparison M r a
  naturality _ _ φ := finiteOrbitComparison_naturality r a φ

end Orbit

end TauCeti.meromorphicGerms
