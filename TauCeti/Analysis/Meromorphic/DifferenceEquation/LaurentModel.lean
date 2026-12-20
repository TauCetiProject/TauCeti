/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Algebra.RestrictScalars
public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.LinearAlgebra.End.OrbitSpan
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Finite-orbit Laurent-polynomial models of q-difference modules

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

/-- The orbit operator commutes with Laurent monomials up to the rescaling factor. -/
private theorem orbitOp_lsmul_C_mul_zpow
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a m : ℤ)
    (c : 𝕜) (w : RestrictScalars 𝕜 K M.carrier) :
    let g := RestrictScalars.lsmul 𝕜 K M.carrier (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
    orbitOp M r a (g w) = (q : 𝕜) ^ ((r : ℤ) * m) • g (orbitOp M r a w) := by
  intro g
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  have hgeq : g = c • RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) := by
    ext x; apply e.injective
    change (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m) • e x =
      algebraMap 𝕜 K c • (coordinate (0 : 𝕜) ^ m • e x)
    rw [mul_smul]
  rw [hgeq, LinearMap.smul_apply, map_smul, orbitOp_smul_coordinate_zpow, smul_comm,
    LinearMap.smul_apply]

private def orbitAddSubmonoid
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    AddSubmonoid M.carrier :=
  let T := orbitOp M r a
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let F := (Submodule.torsion 𝕜[X] (Module.AEval' T)).toAddSubmonoid.comap
    ((Module.AEval'.of T).toLinearMap.toAddMonoidHom.comp e.symm.toAddMonoidHom)
  F.copy {v | Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] (e.symm v)))}
    (Set.ext fun v ↦ Module.End.finite_span_range_iterate_iff_mem_torsion T (e.symm v))

private theorem restrict_laurent_smul
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (p : 𝕜[T;T⁻¹]) (v : (ModuleCat.restrictScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier) :
    (RestrictScalars.addEquiv 𝕜 K M.carrier).symm (p • v) =
      RestrictScalars.lsmul 𝕜 K M.carrier (ofLaurentPolynomial 0 p)
        ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) := (rfl)
/-- The intrinsic *finite-orbit submodule* of a local `q`-difference module for slope `a / r`:
the `𝕜[T;T⁻¹]`-submodule of vectors whose orbit under `z^(-a) Φ^r` spans a finite-dimensional
`𝕜`-vector space. -/
def finiteOrbitSubmodule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    Submodule 𝕜[T;T⁻¹] ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj
      M.carrier) where
  toAddSubmonoid := orbitAddSubmonoid M r a
  smul_mem' p v hv := by
    let e := RestrictScalars.addEquiv 𝕜 K M.carrier
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_smul]
      exact (orbitAddSubmonoid M r a).add_mem hp₁ hp₂
    | C_mul_T m c =>
      let g := RestrictScalars.lsmul 𝕜 K M.carrier (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
      change Module.Finite 𝕜
        (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (e.symm _)))
      rw [restrict_laurent_smul, map_mul, AlgHom.apply_laurentPolynomial_C, ofLaurentPolynomial_T]
      exact Module.End.finite_span_range_iterate_of_map_apply_eq_smul
        (T := orbitOp M r a) g (orbitOp_lsmul_C_mul_zpow M r a m c) hv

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
  Module.End.finite_span_range_iterate_iff_exists_aeval_eq_zero (orbitOp M r a)
    ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v)

/-- `finiteOrbitSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobenius v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g := RestrictScalars.linearMap (𝕜 := 𝕜) M.frobenius fun c w ↦ by
    rw [map_smulₛₗ, rescale_toRingEquiv_algebraMap]
  rw [mem_finiteOrbitSubmodule_iff M]
  have h := Module.End.finite_span_range_iterate_of_map_apply_eq_smul
      (T := orbitOp M r a) (U := orbitOp M r a)
      (v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) g (c := (q : 𝕜) ^ a)
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      simp only [g, e, RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply]
      exact orbitOp_frobenius M r a w) hv
  unfold g at h
  rw [RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply] at h
  exact h

/-- `finiteOrbitSubmodule M r a` is stable under `Φ⁻¹`. -/
theorem frobeniusEquiv_symm_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobeniusEquiv.symm v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g := RestrictScalars.linearMap (𝕜 := 𝕜) M.frobeniusEquiv.symm fun c w ↦
      M.frobenius_bijective.injective <| by
    rw [FrobeniusModuleCat.frobenius_frobeniusEquiv_symm, M.frobenius.map_smulₛₗ,
      FrobeniusModuleCat.frobenius_frobeniusEquiv_symm, rescale_toRingEquiv_algebraMap]
  rw [mem_finiteOrbitSubmodule_iff M]
  have h := Module.End.finite_span_range_iterate_of_map_apply_eq_smul
      (T := orbitOp M r a) (U := orbitOp M r a)
      (v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) g (c := (q : 𝕜) ^ (-a))
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      simp only [g, e, RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply]
      exact orbitOp_frobeniusEquiv_symm M r a w) hv
  unfold g at h
  rw [RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply] at h
  exact h

/-- Horizontal maps preserve `finiteOrbitSubmodule`. -/
theorem map_mem_finiteOrbitSubmodule
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    φ.hom.f v ∈ finiteOrbitSubmodule N r a := by
  let eN := RestrictScalars.addEquiv 𝕜 K N.carrier
  let g := RestrictScalars.linearMap (𝕜 := 𝕜) φ.hom.f.hom fun _ _ ↦ map_smul _ _ _
  rw [mem_finiteOrbitSubmodule_iff N]
  have h := Module.End.finite_span_range_iterate_of_map_apply_eq_smul
      (T := orbitOp M r a) (U := orbitOp N r a)
      (v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) g (c := 1) (fun w ↦ eN.injective <| by
    rw [one_smul]
    simp only [g, eN, RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply]
    exact (map_orbitOp φ r a w).symm) hv
  unfold g at h
  rw [RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply] at h
  exact h

/-- The `𝕜[T;T⁻¹]`-difference module obtained by restricting `Φ` to `finiteOrbitSubmodule`. -/
-- Exposed so the carrier is definitionally `ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)`.
@[expose]
def finiteOrbitModule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) : FrobeniusModuleCat (LaurentPolynomial.rescale 𝕜 q).toRingHom :=
  let eR : 𝕜[T;T⁻¹] ≃+* 𝕜[T;T⁻¹] := (AlgEquiv.ofAlgHom (LaurentPolynomial.rescale 𝕜 q)
    (LaurentPolynomial.rescale 𝕜 q⁻¹)
    (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp)).toRingEquiv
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
    exact (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff eR
      (M := ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a))
      (N := ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)) Fe.toLinearMap).mpr Fe.bijective
  FrobeniusModuleCat.ofFrobenius (ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)) F

theorem finiteOrbitModule_carrier
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (finiteOrbitModule M r a).carrier =
      ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a) := (rfl)
/-- Action of the Frobenius operator on `finiteOrbitModule M r a`. -/
@[simp]
theorem finiteOrbitModule_frobenius_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : (finiteOrbitModule M r a).carrier) :
    ((finiteOrbitModule M r a).frobenius v).val = M.frobenius v.val := by
  dsimp only [finiteOrbitModule]; rw [FrobeniusModuleCat.frobenius_ofFrobenius]; rfl

/-- The functor sending a local `q`-difference module to its intrinsic finite-orbit
`𝕜[T;T⁻¹]`-module for slope `a / r`. -/
-- The public map equation takes an element of finiteOrbitModule as its argument.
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

/-- The finite-orbit submodule included in the restriction of the original carrier. -/
def finiteOrbitInclusion (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) : (finiteOrbitModule M r a).carrier ⟶
      (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier :=
    ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
      (Y := (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier)
      (finiteOrbitSubmodule M r a).subtype

@[simp↓] theorem finiteOrbitInclusion_apply
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (finiteOrbitModule M r a).carrier) : finiteOrbitInclusion M r a v = v.val := (rfl)
/-- The canonical comparison morphism from the scalar extension of `finiteOrbitModule M r a`
to `M`, sending `g ⊗ v` to `g • v`. -/
def finiteOrbitComparison (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    (FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).obj (finiteOrbitModule M r a) ⟶ M :=
  let incl := finiteOrbitInclusion M r a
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

private theorem finiteOrbitComparison_hom_f
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (finiteOrbitComparison M r a).hom.f =
      ((ModuleCat.extendRestrictScalarsAdj (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).homEquiv
        _ _).symm (finiteOrbitInclusion M r a) := by
    rw [finiteOrbitComparison]; exact FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

/-- Action of `finiteOrbitComparison` on pure tensors. -/
@[simp↓]
theorem finiteOrbitComparison_tmul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (g : K) (v : (finiteOrbitModule M r a).carrier) :
    (finiteOrbitComparison M r a).hom.f
      (g ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v) = g • v.val := by
  let incl := finiteOrbitInclusion M r a
  rw [finiteOrbitComparison_hom_f]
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

@[simp] theorem finiteOrbitComparisonNatTrans_app (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (finiteOrbitComparisonNatTrans q r a).app M = finiteOrbitComparison M r a := (rfl)

end Orbit

end TauCeti.meromorphicGerms
