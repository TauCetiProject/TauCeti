/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.LinearMap.Iterate
public import TauCeti.Algebra.Category.FrobeniusModuleCat.InvariantLattice
public import Mathlib.Algebra.Algebra.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.LinearAlgebra.End.OrbitSpan
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Locally finite Laurent-polynomial models of q-difference modules

For a unit `q : 𝕜ˣ`, `r : ℕ`, `a : ℤ`, and a local `q`-difference module `M` over
`meromorphicGerms 𝕜 0`, the intrinsic *locally finite submodule* `laurentModelSubmodule M r a`
consists of all vectors `v ∈ M` whose forward orbit under `orbitOp M r a = z^(-a) Φ^r` spans a
finite-dimensional `𝕜`-vector space (equivalently, is annihilated by a nonzero polynomial in
`𝕜[X]`). This submodule is invariant under `𝕜[T;T⁻¹]`, `Φ`, and `Φ⁻¹`, and defines a functor
`laurentModelFunctor` with a natural comparison morphism `laurentModelComparison` from its scalar
extension to `M`. For a pure module of slope `a / r`, this is the candidate Laurent-polynomial
model. Proving that the comparison is an isomorphism in that case is a separate step.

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

private theorem coe_rescale_toRingEquiv (q : 𝕜ˣ) :
    (⇑((rescale q).toRingEquiv : K →+* K)) = rescale q :=
  (congrArg (fun f : K →+* K ↦ (f : K → K)) (RingEquiv.toRingHom_eq_coe _).symm).trans
    ((RingEquiv.coe_toRingHom _).trans (AlgEquiv.coe_toRingEquiv _))

/-- Iterating `Φ` is `rescale (q ^ k)`-semilinear. -/
theorem frobenius_iterate_smul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (k : ℕ) (f : K) (v : M.carrier) :
    M.frobenius^[k] (f • v) = rescale (q ^ k) f • M.frobenius^[k] v := by
  rw [TauCeti.iterate_map_smulₛₗ, coe_rescale_toRingEquiv,
    map_pow, AlgEquiv.coe_pow]

-- Both restrictions keep the additive group of M and act through the same algebra map.
private def restrictScalarsCarrierEquiv (M : ModuleCat K) :
    RestrictScalars 𝕜 K M ≃ₗ[𝕜] (ModuleCat.restrictScalars (algebraMap 𝕜 K)).obj M :=
  { RestrictScalars.addEquiv 𝕜 K M with
    map_smul' := fun c v ↦
      (RestrictScalars.addEquiv_map_smul 𝕜 K M c v).trans
        (ModuleCat.restrictScalars.smul_def (algebraMap 𝕜 K) c
          (RestrictScalars.addEquiv 𝕜 K M v)).symm }

private def restrictOrbitScalars {σ : K →+* K} {M N : ModuleCat K} (f : M →ₛₗ[σ] N)
    (hf : ∀ c, σ (algebraMap 𝕜 K c) = algebraMap 𝕜 K c) :
    RestrictScalars 𝕜 K M →ₗ[𝕜] RestrictScalars 𝕜 K N :=
  (restrictScalarsCarrierEquiv N).symm.toLinearMap ∘ₗ
    ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K) f hf ∘ₗ
    (restrictScalarsCarrierEquiv M).toLinearMap

private theorem restrictOrbitScalars_apply {σ : K →+* K}
    {M N : ModuleCat K} (f : M →ₛₗ[σ] N)
    (hf : ∀ c, σ (algebraMap 𝕜 K c) = algebraMap 𝕜 K c)
    (v : RestrictScalars 𝕜 K M) :
    RestrictScalars.addEquiv 𝕜 K N (restrictOrbitScalars f hf v) =
      f (RestrictScalars.addEquiv 𝕜 K M v) := by
  exact ((restrictScalarsCarrierEquiv N).apply_symm_apply _).trans
    (ModuleCat.restrictScalarsLinearMap_apply _ _ f hf (restrictScalarsCarrierEquiv M v))

/-- The `𝕜`-linear orbit operator `v ↦ z^(-a) Φ^r v` on a local `q`-difference module. -/
def orbitOp (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    Module.End 𝕜 (RestrictScalars 𝕜 K M.carrier) :=
  let φ := M.frobenius.semilinearIterate (n := r)
    (τ := (rescale (q ^ r)).toRingEquiv.toRingHom)
    (by rw [map_pow]; exact (AlgEquiv.coe_pow _ _).symm)
  restrictOrbitScalars (coordinate (0 : 𝕜) ^ (-a) • φ) (rescale (q ^ r)).commutes

/-- Evaluation formula for the orbit operator `z^(-a) Φ^r`. -/
@[simp]
theorem orbitOp_apply (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v) =
      coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (RestrictScalars.addEquiv 𝕜 K M.carrier v) := by
  unfold orbitOp
  dsimp only
  exact (restrictOrbitScalars_apply (M := M.carrier) (N := M.carrier) _ _ v).trans
    (by rw [LinearMap.smul_apply, LinearMap.semilinearIterate_apply])

/-- `orbitOp M r a` commutes with multiplication by `z^m` up to the constant `q^(r * m)`. -/
theorem orbitOp_smul_coordinate_zpow (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a m : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    orbitOp M r a (RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) v) =
      (q : 𝕜) ^ ((r : ℤ) * m) •
        RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) (orbitOp M r a v) := by
  apply (RestrictScalars.addEquiv 𝕜 K M.carrier).injective
  have hq : algebraMap 𝕜 K ((q : 𝕜) ^ ((r : ℤ) * m)) =
      (algebraMap 𝕜 K ((q ^ r : 𝕜ˣ) : 𝕜)) ^ m := by
    simp only [map_zpow₀, Units.val_pow_eq_pow_val, map_pow, zpow_mul, zpow_natCast]
  simp only [orbitOp_apply, RestrictScalars.lsmul_apply_apply, RestrictScalars.addEquiv_map_smul,
    AddEquiv.apply_symm_apply, frobenius_iterate_smul, map_zpow₀, rescale_coordinate, mul_zpow,
    smul_smul]
  congr 1
  simp only [← hq, mul_left_comm, mul_comm, mul_assoc]
  rw [map_zpow₀]

private theorem algebraMap_zpow_cancel (q : 𝕜ˣ) (a : ℤ) :
    algebraMap 𝕜 K ((q : 𝕜) ^ a) * algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) = 1 := by
  rw [← map_mul, ← zpow_add₀ (Units.ne_zero q), add_neg_cancel, zpow_zero, map_one]

/-- `orbitOp M r a` semilinearly commutes with `Φ` up to the constant `q^a`. -/
theorem orbitOp_frobenius (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier
        (orbitOp M r a ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm
          (M.frobenius (RestrictScalars.addEquiv 𝕜 K M.carrier v)))) =
      algebraMap 𝕜 K ((q : 𝕜) ^ a) •
        M.frobenius (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v)) := by
  have hrescale : rescale q (coordinate (0 : 𝕜) ^ (-a)) =
      algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) * coordinate (0 : 𝕜) ^ (-a) := by
    simp only [map_zpow₀, rescale_coordinate, mul_zpow]
  simp only [orbitOp_apply, AddEquiv.apply_symm_apply,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply', M.frobenius.map_smulₛₗ,
    coe_rescale_toRingEquiv, hrescale, smul_smul, ← mul_assoc, algebraMap_zpow_cancel, one_mul]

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
    coe_rescale_toRingEquiv, AlgEquiv.commutes, smul_smul, mul_comm,
    algebraMap_zpow_cancel, one_smul]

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
  have hgeq : g = c • RestrictScalars.lsmul 𝕜 K M.carrier (coordinate (0 : 𝕜) ^ m) := by
    unfold g
    rw [← Algebra.smul_def, map_smul]
  rw [hgeq, LinearMap.smul_apply, map_smul, orbitOp_smul_coordinate_zpow, smul_comm,
    LinearMap.smul_apply]

private def orbitAddSubmonoid
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    AddSubmonoid M.carrier :=
  let T := orbitOp M r a
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  T.locallyFiniteSubmodule.toAddSubmonoid.comap e.symm.toAddMonoidHom

private theorem mem_orbitAddSubmonoid_iff
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ orbitAddSubmonoid M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v))) :=
  Module.End.mem_locallyFiniteSubmodule (orbitOp M r a) _

-- Both scalar actions are induced by evaluation of the same Laurent polynomial.
private theorem restrict_laurent_smul
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (p : 𝕜[T;T⁻¹]) (v : (ModuleCat.restrictScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier) :
    (RestrictScalars.addEquiv 𝕜 K M.carrier).symm (p • v) =
      RestrictScalars.lsmul 𝕜 K M.carrier (ofLaurentPolynomial 0 p)
        ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let f := (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
  have hsmul := (ModuleCat.restrictScalars.smul_def f p v).trans
    (congrArg (fun w : M.carrier ↦ f p • w) (e.apply_symm_apply v).symm)
  exact (congrArg e.symm hsmul).trans (RestrictScalars.lsmul_apply_apply _ _ _ _ _).symm

/-- The intrinsic *locally finite submodule* of a local `q`-difference module for slope `a / r`:
the `𝕜[T;T⁻¹]`-submodule of vectors whose orbit under `z^(-a) Φ^r` spans a finite-dimensional
`𝕜`-vector space. -/
def laurentModelSubmodule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    Submodule 𝕜[T;T⁻¹] ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj
      M.carrier) where
  toAddSubmonoid := orbitAddSubmonoid M r a
  smul_mem' p v hv := by
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_smul]
      exact (orbitAddSubmonoid M r a).add_mem hp₁ hp₂
    | C_mul_T m c =>
      let g := RestrictScalars.lsmul 𝕜 K M.carrier (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
      apply (mem_orbitAddSubmonoid_iff M r a _).mpr
      rw [restrict_laurent_smul, map_mul, AlgHom.apply_laurentPolynomial_C, ofLaurentPolynomial_T]
      exact LinearMap.finite_span_range_iterate_of_map_apply_eq_smul
        (T := orbitOp M r a) g (orbitOp_lsmul_C_mul_zpow M r a m c)
        ((mem_orbitAddSubmonoid_iff M r a v).mp hv)

/-- Membership in `laurentModelSubmodule` is finiteness of the `𝕜`-span of the orbit. -/
@[simp]
theorem mem_laurentModelSubmodule_iff (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ laurentModelSubmodule M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v))) :=
  mem_orbitAddSubmonoid_iff M r a v

/-- Membership in `laurentModelSubmodule` is equivalent to annihilation by a nonzero polynomial
in `orbitOp M r a`. -/
theorem mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ laurentModelSubmodule M r a ↔
      ∃ P : 𝕜[X], P ≠ 0 ∧
        Polynomial.aeval (orbitOp M r a) P ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) = 0 :=
  (mem_laurentModelSubmodule_iff M r a v).trans <|
  Module.End.finite_span_range_iterate_iff_exists_aeval_apply_eq_zero (orbitOp M r a)
    ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v)

/-- A semilinear map fixing the base field preserves finite-dimensional orbit spans when it
intertwines the two operators up to multiplication by a scalar from the base field. -/
theorem mem_laurentModelSubmodule_of_intertwining {q' : 𝕜ˣ}
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (N : FrobeniusModuleCat ((rescale q').toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (r' : ℕ) (a' : ℤ)
    {σ : K →+* K} (f : M.carrier →ₛₗ[σ] N.carrier)
    (hf : ∀ c, σ (algebraMap 𝕜 K c) = algebraMap 𝕜 K c)
    (b : 𝕜) (hinter : ∀ w, RestrictScalars.addEquiv 𝕜 K N.carrier
      (orbitOp N r' a' ((RestrictScalars.addEquiv 𝕜 K N.carrier).symm
        (f (RestrictScalars.addEquiv 𝕜 K M.carrier w)))) =
      algebraMap 𝕜 K b • f (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a w)))
    {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    f v ∈ laurentModelSubmodule N r' a' := by
  let e := RestrictScalars.addEquiv 𝕜 K N.carrier
  let g := restrictOrbitScalars (M := M.carrier) (N := N.carrier) f hf
  have hg (x : RestrictScalars 𝕜 K M.carrier) :
      g x = e.symm (f (RestrictScalars.addEquiv 𝕜 K M.carrier x)) :=
    e.eq_symm_apply.mpr (restrictOrbitScalars_apply f hf x)
  rw [mem_laurentModelSubmodule_iff N]
  have h := LinearMap.finite_span_range_iterate_of_map_apply_eq_smul
      (T := orbitOp M r a) (U := orbitOp N r' a')
      (v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) g (c := b)
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      rw [hg, hg, AddEquiv.apply_symm_apply]
      exact hinter w) ((mem_laurentModelSubmodule_iff M r a v).mp hv)
  rw [hg, AddEquiv.apply_symm_apply] at h
  exact h

/-- `laurentModelSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_laurentModelSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    M.frobenius v ∈ laurentModelSubmodule M r a :=
  mem_laurentModelSubmodule_of_intertwining M M r a r a M.frobenius
    (fun c ↦ by
      rw [coe_rescale_toRingEquiv, AlgEquiv.commutes])
    ((q : 𝕜) ^ a) (orbitOp_frobenius M r a) hv

/-- `laurentModelSubmodule M r a` is stable under `Φ⁻¹`. -/
theorem frobeniusEquiv_symm_mem_laurentModelSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    M.frobeniusEquiv.symm v ∈ laurentModelSubmodule M r a :=
  mem_laurentModelSubmodule_of_intertwining M M r a r a M.frobeniusEquiv.symm.toLinearMap
    ((rescale q).symm.commutes)
    ((q : 𝕜) ^ (-a)) (orbitOp_frobeniusEquiv_symm M r a) hv

/-- Horizontal maps preserve `laurentModelSubmodule`. -/
theorem map_mem_laurentModelSubmodule
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    φ.hom.f v ∈ laurentModelSubmodule N r a :=
  mem_laurentModelSubmodule_of_intertwining M N r a r a φ.hom.f.hom
    (fun _ ↦ rfl) 1 (fun w ↦ by
      rw [map_one, one_smul]
      exact (map_orbitOp φ r a w).symm) hv

/-- The `𝕜[T;T⁻¹]`-difference module obtained by restricting `Φ` to `laurentModelSubmodule`. -/
-- Exposed so the carrier is definitionally `ModuleCat.of 𝕜[T;T⁻¹] (laurentModelSubmodule M r a)`.
@[expose]
def laurentModelModule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) :=
  letI : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  let e := (LaurentPolynomial.rescaleEquiv q).toRingEquiv
  let N := ModuleCat.of 𝕜[T;T⁻¹] (laurentModelSubmodule M r a)
  let F : N ≃ₛₗ[(e : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹])] N := M.restrictFrobeniusEquiv (ρ := e)
    (DFunLike.congr_fun (ofLaurentPolynomial_comp_rescale q)) (laurentModelSubmodule M r a)
    (fun _ hv ↦ frobenius_mem_laurentModelSubmodule M r a hv)
    (fun _ hv ↦ frobeniusEquiv_symm_mem_laurentModelSubmodule M r a hv)
  have := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap e
    (M := N) (N := N) F
  FrobeniusModuleCat.ofFrobenius N F.toLinearMap

theorem laurentModelModule_carrier
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (laurentModelModule M r a).carrier =
      ModuleCat.of 𝕜[T;T⁻¹] (laurentModelSubmodule M r a) := (rfl)

/-- The Laurent action is the restriction of the scalar action on the ambient module. -/
@[simp] theorem laurentModelModule_smul_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (p : 𝕜[T;T⁻¹]) (v : (laurentModelModule M r a).carrier) :
    (p • v).val = ofLaurentPolynomial 0 p • v.val := by
  -- The carrier is the submodule, whose scalar action is inherited from the restricted module.
  exact ModuleCat.restrictScalars.smul_def (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom p v.val

/-- Action of the Frobenius operator on `laurentModelModule M r a`. -/
@[simp]
theorem laurentModelModule_frobenius_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : (laurentModelModule M r a).carrier) :
    ((laurentModelModule M r a).frobenius v).val = M.frobenius v.val := by
  let : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  dsimp only [laurentModelModule]
  rw [FrobeniusModuleCat.frobenius_ofFrobenius]
  exact FrobeniusModuleCat.coe_restrictFrobeniusEquiv_apply _ _ _ _ _ _

/-- The inverse Frobenius restricts to the locally finite module. -/
@[simp] theorem laurentModelModule_frobeniusEquiv_symm_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : (laurentModelModule M r a).carrier) :
    ((laurentModelModule M r a).frobeniusEquiv.symm v).val = M.frobeniusEquiv.symm v.val := by
  let : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  dsimp only [laurentModelModule]
  refine (congrArg (fun F ↦ (F.symm v).val)
    (FrobeniusModuleCat.frobeniusEquiv_ofFrobenius _ _)).trans ?_
  exact FrobeniusModuleCat.coe_restrictFrobeniusEquiv_symm_apply _ _ _ _ _ _

/-- Restrict a morphism to the two locally finite Laurent submodules. -/
def laurentModelMap (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    (laurentModelModule M r a).carrier ⟶ (laurentModelModule N r a).carrier :=
  ModuleCat.ofHom (LinearMap.restrict
    ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map φ.hom.f).hom
    (p := laurentModelSubmodule M r a) (q := laurentModelSubmodule N r a)
    (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv))

@[simp] theorem laurentModelMap_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (laurentModelModule M r a).carrier) :
    (laurentModelMap r a φ v).val = φ.hom.f v.val := by
  exact (LinearMap.coe_restrict_apply
    (f := ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map φ.hom.f).hom)
    (p := laurentModelSubmodule M r a) (q := laurentModelSubmodule N r a)
    (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv) v).trans
      (ModuleCat.restrictScalars.map_apply (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom φ.hom.f v.val)

/-- The functor sending a local `q`-difference module to its intrinsic locally finite
`𝕜[T;T⁻¹]`-module for slope `a / r`. -/
-- The public map equation takes an element of laurentModelModule as its argument.
@[expose]
def laurentModelFunctor (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) ⥤
      FrobeniusModuleCat ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) :=
  { obj M := laurentModelModule M r a
    map {M N} φ := FrobeniusModuleCat.homMkOfFrobenius
      (laurentModelMap r a φ) fun v ↦ by
      apply Subtype.ext
      rw [laurentModelMap_val, laurentModelModule_frobenius_val, laurentModelModule_frobenius_val,
        laurentModelMap_val]
      exact FrobeniusModuleCat.map_frobenius φ v.val
    map_id M := by
      apply FrobeniusModuleCat.hom_ext
      rw [FrobeniusModuleCat.homMkOfFrobenius_hom_f]
      ext v
      apply Subtype.ext
      simp only [laurentModelMap_val, FrobeniusModuleCat.id_hom_f, ModuleCat.id_apply]
      exact ModuleCat.id_apply M.carrier v.val
    map_comp {X Y Z} φ ψ := by
      apply FrobeniusModuleCat.hom_ext
      simp only [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.homMkOfFrobenius_hom_f]
      ext v
      apply Subtype.ext
      simp only [ModuleCat.comp_apply, laurentModelMap_val, FrobeniusModuleCat.comp_hom_f]
      exact ModuleCat.comp_apply φ.hom.f ψ.hom.f v.val }

@[simp]
theorem laurentModelFunctor_obj (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (laurentModelFunctor q r a).obj M = laurentModelModule M r a := (rfl)

/-- The carrier map of the Laurent model functor is restriction to the locally finite submodule. -/
theorem laurentModelFunctor_map_hom_f (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    ((laurentModelFunctor q r a).map φ).hom.f = laurentModelMap r a φ :=
  FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

@[simp] theorem laurentModelFunctor_map_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (laurentModelModule M r a).carrier) :
    (((laurentModelFunctor q r a).map φ).hom.f v).val = φ.hom.f v.val := by
  exact (congrArg (fun g ↦ (ConcreteCategory.hom g v).val)
    (laurentModelFunctor_map_hom_f r a φ)).trans (laurentModelMap_val r a φ v)

instance (q : 𝕜ˣ) (r : ℕ) (a : ℤ) : (laurentModelFunctor q r a).Additive where
  map_add := by
    intro M N f g
    apply FrobeniusModuleCat.hom_ext
    rw [FrobeniusModuleCat.add_hom_f]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LinearMap.add_apply]
    let x : laurentModelSubmodule N r a := ((laurentModelFunctor q r a).map f).hom.f v
    let y : laurentModelSubmodule N r a := ((laurentModelFunctor q r a).map g).hom.f v
    have hx : x.val = f.hom.f v.val := laurentModelFunctor_map_val r a f v
    have hy : y.val = g.hom.f v.val := laurentModelFunctor_map_val r a g v
    have hadd : (f + g).hom.f v.val = f.hom.f v.val + g.hom.f v.val :=
      (congrArg (fun k : M.carrier ⟶ N.carrier ↦ k v.val)
        (FrobeniusModuleCat.add_hom_f f g)).trans <|
        (LinearMap.congr_fun (ModuleCat.hom_add f.hom.f g.hom.f) v.val).trans
          (LinearMap.add_apply _ _ _)
    exact (laurentModelFunctor_map_val r a (f + g) v).trans <| hadd.trans <|
      (congrArg₂ (fun m n : N.carrier ↦ m + n) hx.symm hy.symm).trans
        (Submodule.coe_add x y).symm

/-- The locally finite submodule included in the restriction of the original carrier. -/
private def laurentModelInclusion (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) : (laurentModelModule M r a).carrier ⟶
      (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier :=
    ModuleCat.ofHom (X := (laurentModelModule M r a).carrier)
      (Y := (ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier)
      (laurentModelSubmodule M r a).subtype

private theorem laurentModelInclusion_apply
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (laurentModelModule M r a).carrier) : laurentModelInclusion M r a v = v.val := (rfl)

open FrobeniusModuleCat in
private def laurentModelLift
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    laurentModelModule M r a ⟶ (restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
      (ofLaurentPolynomial_comp_rescale q)).obj M :=
  let f := (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
  let h := ofLaurentPolynomial_comp_rescale q
  let e := (restrictScalarsCompForgetIso f h).inv.app M
  have he (v : (laurentModelModule M r a).carrier) :
      (laurentModelInclusion M r a ≫ e) v = e v.val :=
    (ModuleCat.comp_apply (laurentModelInclusion M r a) e v).trans
      (congrArg e (laurentModelInclusion_apply M r a v))
  homMkOfFrobenius (laurentModelInclusion M r a ≫ e) fun v ↦
    (he ((laurentModelModule M r a).frobenius v)).trans <|
      (congrArg e (laurentModelModule_frobenius_val M r a v)).trans <|
      (restrictScalarsCompForgetIso_inv_app_frobenius f h M v.val).symm.trans <|
      congrArg ((restrictScalars f h).obj M).frobenius (he v).symm

private theorem laurentModelLift_hom_f
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (laurentModelLift M r a).hom.f = laurentModelInclusion M r a ≫
      (FrobeniusModuleCat.restrictScalarsCompForgetIso
        (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
        (ofLaurentPolynomial_comp_rescale q)).inv.app M :=
  FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

@[simp] private theorem laurentModelLift_hom_f_apply
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (laurentModelModule M r a).carrier) :
    (laurentModelLift M r a).hom.f v =
      (FrobeniusModuleCat.restrictScalarsCompForgetIso
        (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
        (ofLaurentPolynomial_comp_rescale q)).inv.app M v.val := by
  let f := (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
  let h := ofLaurentPolynomial_comp_rescale q
  let e := (FrobeniusModuleCat.restrictScalarsCompForgetIso f h).inv.app M
  let L := ((FrobeniusModuleCat.restrictScalars f h).obj M).carrier
  exact (congrArg (fun g : (laurentModelModule M r a).carrier ⟶ L ↦ g v)
    (laurentModelLift_hom_f M r a)).trans
    ((ModuleCat.comp_apply (laurentModelInclusion M r a) e v).trans
      (congrArg e (laurentModelInclusion_apply M r a v)))

/-- The canonical comparison morphism from the scalar extension of `laurentModelModule M r a`
to `M`, sending `g ⊗ v` to `g • v`. -/
def laurentModelComparison (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    (FrobeniusModuleCat.extendScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
      (ofLaurentPolynomial_comp_rescale q)).obj (laurentModelModule M r a) ⟶ M :=
  ((FrobeniusModuleCat.extendRestrictScalarsAdj (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
    (ofLaurentPolynomial_comp_rescale q)).homEquiv _ M).symm (laurentModelLift M r a)

/-- Action of `laurentModelComparison` on pure tensors. -/
@[simp]
theorem laurentModelComparison_tmul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (g : K) (v : (laurentModelModule M r a).carrier) :
    (laurentModelComparison M r a).hom.f
      (g ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)] v) = g • v.val := by
  let f := (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
  let h := ofLaurentPolynomial_comp_rescale q
  let e := (FrobeniusModuleCat.restrictScalarsCompForgetIso f h).app M
  have hv := FrobeniusModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
    f h _ M (laurentModelLift M r a) v
  -- The tensor is given the scalar extension's carrier type so that `g • tensor` uses its
  -- bundled K-action. The isomorphism `e` returns the restriction of `M.carrier`.
  let E := ((FrobeniusModuleCat.extendScalars f h).obj (laurentModelModule M r a)).carrier
  let tensor : E := (1 : K) ⊗ₜ[𝕜[T;T⁻¹], f] v
  have hone : (laurentModelComparison M r a).hom.f tensor = v.val :=
    hv.trans ((congrArg e.hom (laurentModelLift_hom_f_apply M r a v)).trans
      (e.inv_hom_id_apply _))
  exact (congrArg (fun x : E ↦ (laurentModelComparison M r a).hom.f x)
    (ModuleCat.ExtendScalars.smul_one_tmul f g v).symm).trans <|
    (map_smul (laurentModelComparison M r a).hom.f.hom g tensor).trans
      (congrArg (fun x : M.carrier ↦ g • x) hone)

/-- Naturality of `laurentModelComparison`. -/
theorem laurentModelComparison_naturality (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    (FrobeniusModuleCat.extendScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
      (ofLaurentPolynomial_comp_rescale q)).map ((laurentModelFunctor q r a).map φ) ≫
      laurentModelComparison N r a = laurentModelComparison M r a ≫ φ := by
  let f := (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
  let h := ofLaurentPolynomial_comp_rescale q
  apply ((FrobeniusModuleCat.extendRestrictScalarsAdj f h).homEquiv_naturality_right_square_iff
    _ (laurentModelLift N r a) (laurentModelLift M r a) φ).mpr
  apply FrobeniusModuleCat.hom_ext
  let e := FrobeniusModuleCat.restrictScalarsCompForgetIso f h
  let F : laurentModelModule M r a ⟶ laurentModelModule N r a :=
    (laurentModelFunctor q r a).map φ
  let G := (FrobeniusModuleCat.restrictScalars f h).map φ
  let Rₘ := (ModuleCat.restrictScalars f).obj M.carrier
  let Rₙ := (ModuleCat.restrictScalars f).obj N.carrier
  let iM : (laurentModelModule M r a).carrier ⟶ Rₘ := laurentModelInclusion M r a
  let iN : (laurentModelModule N r a).carrier ⟶ Rₙ := laurentModelInclusion N r a
  let eM : Rₘ ⟶ ((FrobeniusModuleCat.restrictScalars f h).obj M).carrier := e.inv.app M
  let eN : Rₙ ⟶ ((FrobeniusModuleCat.restrictScalars f h).obj N).carrier := e.inv.app N
  let φr := (ModuleCat.restrictScalars f).map φ.hom.f
  have hnat : φr ≫ eN = eM ≫ G.hom.f := e.inv.naturality φ
  have hinc : F.hom.f ≫ iN = iM ≫ φr := by
    apply ConcreteCategory.ext_apply
    intro v
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    have hiN := laurentModelInclusion_apply N r a (F.hom.f v)
    have hiM := laurentModelInclusion_apply M r a v
    exact hiN.trans ((laurentModelFunctor_map_val r a φ v).trans
      (((ModuleCat.restrictScalars.map_apply f φ.hom.f _).trans
        (congrArg φ.hom.f hiM)).symm))
  have hlM : (laurentModelLift M r a).hom.f = iM ≫ eM := laurentModelLift_hom_f M r a
  have hlN : (laurentModelLift N r a).hom.f = iN ≫ eN := laurentModelLift_hom_f N r a
  change (F ≫ laurentModelLift N r a).hom.f = (laurentModelLift M r a ≫ G).hom.f
  rw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.comp_hom_f, hlM, hlN,
    reassoc_of% hinc, hnat, Category.assoc]

/-- The natural transformation from `laurentModelFunctor q r a` followed by scalar extension
to the identity functor on local `q`-difference modules. Its component at `M` is
`laurentModelComparison M r a`. -/
def laurentModelComparisonNatTrans (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    laurentModelFunctor q r a ⋙ FrobeniusModuleCat.extendScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)
      (ofLaurentPolynomial_comp_rescale q) ⟶ 𝟭 _ where
  app M := laurentModelComparison M r a
  naturality _ _ φ := laurentModelComparison_naturality r a φ

@[simp] theorem laurentModelComparisonNatTrans_app (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (laurentModelComparisonNatTrans q r a).app M = laurentModelComparison M r a := (rfl)

end Orbit

end TauCeti.meromorphicGerms
