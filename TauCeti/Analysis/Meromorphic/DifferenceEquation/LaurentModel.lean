/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.InvariantLattice
public import TauCeti.Algebra.Algebra.RestrictScalars
public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.LinearAlgebra.End.OrbitSpan
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Span.FiniteRange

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
  -- The ring hom of the ring equivalence and the algebra equivalence iterate the same function.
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
  by simp only [orbitOp, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply]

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
  simp only [orbitOp_apply, AddEquiv.apply_symm_apply,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [M.frobenius.map_smulₛₗ, smul_smul]
  congr 1
  -- The semilinear map uses the ring-hom coercion of the rescaling automorphism.
  change coordinate (0 : 𝕜) ^ (-a) =
    algebraMap 𝕜 K ((q : 𝕜) ^ a) * rescale q (coordinate (0 : 𝕜) ^ (-a))
  rw [map_zpow₀ (rescale q), rescale_coordinate, mul_zpow, ← map_zpow₀, ← mul_assoc,
    algebraMap_zpow_cancel, one_mul]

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
    rescale_toRingEquiv_algebraMap, smul_smul, mul_comm, algebraMap_zpow_cancel, one_smul]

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

-- Construct the additive group from the field action before specializing to restricted scalars.
-- This keeps the underlying additive monoid used by the orbit operator.
private def orbitAddSubmonoidOfEquiv {V W : Type*} [AddCommMonoid V] [Module 𝕜 V]
    [AddCommGroup W] (T : Module.End 𝕜 V) (e : V ≃+ W) : AddSubmonoid W :=
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup 𝕜
  let F := (TauCeti.finiteSpanRangeSubmodule (fun n : ℕ ↦ T ^ n)).toAddSubmonoid.comap
    e.symm.toAddMonoidHom
  F.copy {v | Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] (e.symm v)))}
    (Set.ext fun v ↦ by
      unfold F
      rw [SetLike.mem_coe, AddSubmonoid.mem_comap, Submodule.mem_toAddSubmonoid,
        TauCeti.mem_finiteSpanRangeSubmodule]
      have h (n : ℕ) : (T ^ n) (e.symm.toAddMonoidHom v) = T^[n] (e.symm.toAddMonoidHom v) := by
        rw [pow_apply_eq_iterate]
      rw [funext h]
      -- The group supplied by the module retains the original additive monoid on V.
      rfl)

private def orbitAddSubmonoid
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    AddSubmonoid M.carrier :=
  let T := orbitOp M r a
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  orbitAddSubmonoidOfEquiv T e

private theorem mem_orbitAddSubmonoid_iff
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ orbitAddSubmonoid M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v))) := Iff.rfl

-- Both scalar actions are induced by evaluation of the same Laurent polynomial.
private theorem restrict_laurent_smul
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (p : 𝕜[T;T⁻¹]) (v : (ModuleCat.restrictScalars
      (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).obj M.carrier) :
    (RestrictScalars.addEquiv 𝕜 K M.carrier).symm (p • v) =
      RestrictScalars.lsmul 𝕜 K M.carrier (ofLaurentPolynomial 0 p)
        ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) := by
  -- The two restrictions use ModuleCat objects and RestrictScalars on the same carrier.
  erw [ModuleCat.restrictScalars.smul_def, RestrictScalars.lsmul_apply_apply,
    AddEquiv.apply_symm_apply (RestrictScalars.addEquiv 𝕜 K M.carrier)]

/-- The intrinsic *finite-orbit submodule* of a local `q`-difference module for slope `a / r`:
the `𝕜[T;T⁻¹]`-submodule of vectors whose orbit under `z^(-a) Φ^r` spans a finite-dimensional
`𝕜`-vector space. -/
def finiteOrbitSubmodule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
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
      exact Module.End.finite_span_range_iterate_of_map_apply_eq_smul
        (T := orbitOp M r a) g (orbitOp_lsmul_C_mul_zpow M r a m c) hv

/-- Membership in `finiteOrbitSubmodule` is finiteness of the `𝕜`-span of the orbit. -/
@[simp]
theorem mem_finiteOrbitSubmodule_iff (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ finiteOrbitSubmodule M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v))) :=
  mem_orbitAddSubmonoid_iff M r a v

/-- Membership in `finiteOrbitSubmodule` is equivalent to annihilation by a nonzero polynomial
in `orbitOp M r a`. -/
theorem mem_finiteOrbitSubmodule_iff_exists_aeval_eq_zero
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ finiteOrbitSubmodule M r a ↔
      ∃ P : 𝕜[X], P ≠ 0 ∧
        Polynomial.aeval (orbitOp M r a) P ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) = 0 :=
  Module.End.finite_span_range_iterate_iff_exists_aeval_eq_zero (orbitOp M r a)
    ((RestrictScalars.addEquiv 𝕜 K M.carrier).symm v)

private theorem mem_finiteOrbitSubmodule_of_intertwining
    (M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    {F : Type*} [FunLike F M.carrier N.carrier] [AddMonoidHomClass F M.carrier N.carrier]
    (f : F) (hf : ∀ (c : 𝕜) w, f (algebraMap 𝕜 K c • w) = algebraMap 𝕜 K c • f w)
    (b : 𝕜) (hinter : ∀ w, RestrictScalars.addEquiv 𝕜 K N.carrier
      (orbitOp N r a ((RestrictScalars.addEquiv 𝕜 K N.carrier).symm
        (f (RestrictScalars.addEquiv 𝕜 K M.carrier w)))) =
      algebraMap 𝕜 K b • f (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a w)))
    {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    f v ∈ finiteOrbitSubmodule N r a := by
  let e := RestrictScalars.addEquiv 𝕜 K N.carrier
  let g := RestrictScalars.linearMap (𝕜 := 𝕜) f hf
  rw [mem_finiteOrbitSubmodule_iff N]
  have h := Module.End.finite_span_range_iterate_of_map_apply_eq_smul
      (T := orbitOp M r a) (U := orbitOp N r a)
      (v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm v) g (c := b)
    (fun w ↦ e.injective <| by
      rw [RestrictScalars.addEquiv_map_smul]
      simp only [g, e, RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply]
      exact hinter w) hv
  unfold g at h
  rw [RestrictScalars.linearMap_apply, AddEquiv.apply_symm_apply] at h
  exact h

/-- `finiteOrbitSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobenius v ∈ finiteOrbitSubmodule M r a :=
  mem_finiteOrbitSubmodule_of_intertwining M M r a M.frobenius
    (fun c w ↦ by rw [map_smulₛₗ, rescale_toRingEquiv_algebraMap])
    ((q : 𝕜) ^ a) (orbitOp_frobenius M r a) hv

/-- `finiteOrbitSubmodule M r a` is stable under `Φ⁻¹`. -/
theorem frobeniusEquiv_symm_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobeniusEquiv.symm v ∈ finiteOrbitSubmodule M r a :=
  mem_finiteOrbitSubmodule_of_intertwining M M r a M.frobeniusEquiv.symm
    (fun c w ↦ (M.frobeniusEquiv.symm.map_smulₛₗ _ w).trans
      (congrArg (· • M.frobeniusEquiv.symm w) ((rescale q).symm.commutes c)))
    ((q : 𝕜) ^ (-a)) (orbitOp_frobeniusEquiv_symm M r a) hv

/-- Horizontal maps preserve `finiteOrbitSubmodule`. -/
theorem map_mem_finiteOrbitSubmodule
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    φ.hom.f v ∈ finiteOrbitSubmodule N r a :=
  mem_finiteOrbitSubmodule_of_intertwining M N r a φ.hom.f.hom
    (fun _ _ ↦ map_smul _ _ _) 1 (fun w ↦ by
      rw [map_one, one_smul]
      exact (map_orbitOp φ r a w).symm) hv

/-- The `𝕜[T;T⁻¹]`-difference module obtained by restricting `Φ` to `finiteOrbitSubmodule`. -/
-- Exposed so the carrier is definitionally `ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)`.
@[expose]
def finiteOrbitModule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) :=
  letI : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  let e := (LaurentPolynomial.rescaleEquiv q).toRingEquiv
  let N := ModuleCat.of 𝕜[T;T⁻¹] (finiteOrbitSubmodule M r a)
  let F : N ≃ₛₗ[(e : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹])] N := M.restrictFrobeniusEquiv (ρ := e)
    (DFunLike.congr_fun (ofLaurentPolynomial_comp_rescale q)) (finiteOrbitSubmodule M r a)
    (fun _ hv ↦ frobenius_mem_finiteOrbitSubmodule M r a hv)
    (fun _ hv ↦ frobeniusEquiv_symm_mem_finiteOrbitSubmodule M r a hv)
  have := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap e
    (M := N) (N := N) F
  FrobeniusModuleCat.ofFrobenius N F.toLinearMap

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
  let : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  dsimp only [finiteOrbitModule]
  rw [FrobeniusModuleCat.frobenius_ofFrobenius]
  exact FrobeniusModuleCat.coe_restrictFrobeniusEquiv_apply _ _ _ _ _ _

/-- The inverse Frobenius restricts to the finite-orbit module. -/
@[simp] theorem finiteOrbitModule_frobeniusEquiv_symm_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : (finiteOrbitModule M r a).carrier) :
    ((finiteOrbitModule M r a).frobeniusEquiv.symm v).val = M.frobeniusEquiv.symm v.val := by
  let : Algebra 𝕜[T;T⁻¹] K := (ofLaurentPolynomial 0).toRingHom.toAlgebra
  dsimp only [finiteOrbitModule]
  -- The Laurent action on the subtype is the one induced by the local algebra instance.
  erw [FrobeniusModuleCat.frobeniusEquiv_ofFrobenius]
  exact FrobeniusModuleCat.coe_restrictFrobeniusEquiv_symm_apply _ _ _ _ _ _

private theorem restrictMap_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (finiteOrbitModule M r a).carrier) :
    ((ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
        (Y := (finiteOrbitModule N r a).carrier)
        (LinearMap.restrict
          ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map φ.hom.f).hom
          (p := finiteOrbitSubmodule M r a) (q := finiteOrbitSubmodule N r a)
          (fun _ hv ↦ map_mem_finiteOrbitSubmodule φ r a hv))) v).val = φ.hom.f v.val := by
  -- The module objects here reduce to the two finite-orbit subtypes.
  erw [ModuleCat.ofHom_apply, LinearMap.coe_restrict_apply]
  exact ModuleCat.restrictScalars.map_apply (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
    φ.hom.f v.val

/-- The functor sending a local `q`-difference module to its intrinsic finite-orbit
`𝕜[T;T⁻¹]`-module for slope `a / r`. -/
-- The public map equation takes an element of finiteOrbitModule as its argument.
@[expose]
def finiteOrbitFunctor (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) ⥤
      FrobeniusModuleCat ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) :=
  let map {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
      (finiteOrbitModule M r a).carrier ⟶ (finiteOrbitModule N r a).carrier :=
      (ModuleCat.ofHom (X := (finiteOrbitModule M r a).carrier)
        (Y := (finiteOrbitModule N r a).carrier)
        (LinearMap.restrict
          ((ModuleCat.restrictScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map φ.hom.f).hom
          (p := finiteOrbitSubmodule M r a) (q := finiteOrbitSubmodule N r a)
          (fun _ hv ↦ map_mem_finiteOrbitSubmodule φ r a hv)))
  have hmap {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
      (v : (finiteOrbitModule M r a).carrier) : (map φ v).val = φ.hom.f v.val := by
    exact restrictMap_val r a φ v
  { obj M := finiteOrbitModule M r a
    map {M N} φ := FrobeniusModuleCat.homMkOfFrobenius (map φ) fun v ↦ by
      apply Subtype.ext
      rw [hmap, finiteOrbitModule_frobenius_val, finiteOrbitModule_frobenius_val, hmap]
      exact FrobeniusModuleCat.map_frobenius φ v.val
    map_id M := by
      apply FrobeniusModuleCat.hom_ext
      rw [FrobeniusModuleCat.homMkOfFrobenius_hom_f, FrobeniusModuleCat.id_hom_f]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun v ↦ Subtype.ext (by rw [hmap, FrobeniusModuleCat.id_hom_f]; rfl)
    map_comp {X Y Z} φ ψ := by
      apply FrobeniusModuleCat.hom_ext
      simp only [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.homMkOfFrobenius_hom_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hmap, FrobeniusModuleCat.comp_hom_f]
      -- ModuleCat evaluates its homs through the underlying linear maps.
      rfl }

@[simp]
theorem finiteOrbitFunctor_obj (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (finiteOrbitFunctor q r a).obj M = finiteOrbitModule M r a := (rfl)

@[simp] theorem finiteOrbitFunctor_map_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (finiteOrbitModule M r a).carrier) :
    (((finiteOrbitFunctor q r a).map φ).hom.f v).val = φ.hom.f v.val :=
  by
    unfold finiteOrbitFunctor
    dsimp only
    -- The functor object reduces to the finite-orbit carrier in the hom equation.
    erw [FrobeniusModuleCat.homMkOfFrobenius_hom_f]
    exact restrictMap_val r a φ v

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

private theorem semilinearInclusion_apply
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (finiteOrbitModule M r a).carrier) :
    (ModuleCat.semilinearMapAddEquiv (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (finiteOrbitModule M r a).carrier M.carrier).symm (finiteOrbitInclusion M r a) v =
        v.val :=
  finiteOrbitInclusion_apply M r a v

/-- The canonical comparison morphism from the scalar extension of `finiteOrbitModule M r a`
to `M`, sending `g ⊗ v` to `g • v`. -/
def finiteOrbitComparison (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    (FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).obj (finiteOrbitModule M r a) ⟶ M :=
  let incl := (ModuleCat.semilinearMapAddEquiv (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
    (finiteOrbitModule M r a).carrier M.carrier).symm (finiteOrbitInclusion M r a)
  let fK : ((FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).obj (finiteOrbitModule M r a)).carrier ⟶ M.carrier :=
    (ModuleCat.extendScalarsHomEquivSemilinearMap (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      _ _).symm incl
  FrobeniusModuleCat.homMkOfFrobenius fK fun x ↦
    FrobeniusModuleCat.map_extendScalars_frobenius (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q) fK (fun v ↦ by
        have hv (w : (finiteOrbitModule M r a).carrier) :=
          (ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_one_tmul
            (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom incl w).trans
              (semilinearInclusion_apply M r a w)
        exact (hv ((finiteOrbitModule M r a).frobenius v)).trans
          ((finiteOrbitModule_frobenius_val M r a v).trans (congrArg M.frobenius (hv v).symm))) x

theorem finiteOrbitComparison_hom_f
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (finiteOrbitComparison M r a).hom.f =
      (ModuleCat.extendScalarsHomEquivSemilinearMap
      (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom _ M.carrier).symm
        ((ModuleCat.semilinearMapAddEquiv (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
          (finiteOrbitModule M r a).carrier M.carrier).symm (finiteOrbitInclusion M r a)) := by
  unfold finiteOrbitComparison
  dsimp only
  -- The domain is presented as an extended Frobenius module rather than its underlying module.
  erw [FrobeniusModuleCat.homMkOfFrobenius_hom_f]

/-- Action of `finiteOrbitComparison` on pure tensors. -/
@[simp↓]
theorem finiteOrbitComparison_tmul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (g : K) (v : (finiteOrbitModule M r a).carrier) :
    (finiteOrbitComparison M r a).hom.f
      (g ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v) = g • v.val := by
  rw [finiteOrbitComparison_hom_f]
  -- The tensor product here uses the Laurent ring hom defining the scalar extension.
  erw [ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul,
    semilinearInclusion_apply]
  -- The restricted and ambient carriers have the same underlying vectors.
  rfl

/-- Naturality of `finiteOrbitComparison`. -/
theorem finiteOrbitComparison_naturality (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    (FrobeniusModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom
      (ofLaurentPolynomial_comp_rescale q)).map ((finiteOrbitFunctor q r a).map φ) ≫
      finiteOrbitComparison N r a = finiteOrbitComparison M r a ≫ φ := by
  apply FrobeniusModuleCat.hom_ext
  -- Pass from Frobenius module compositions to the underlying ModuleCat morphisms.
  erw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.extendScalars_map_hom_f,
    FrobeniusModuleCat.comp_hom_f]
  -- The extended objects reduce to extension of scalars on their carriers.
  erw [finiteOrbitComparison_hom_f, finiteOrbitComparison_hom_f,
    ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff]
  intro v
  -- The restricted carriers and finite-orbit subtypes have the same underlying vectors.
  erw [semilinearInclusion_apply, semilinearInclusion_apply, finiteOrbitFunctor_map_val]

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
