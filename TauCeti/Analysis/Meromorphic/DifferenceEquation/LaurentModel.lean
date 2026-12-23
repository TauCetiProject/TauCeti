/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.LinearMap.Iterate
public import TauCeti.Algebra.Category.FrobeniusModuleCat.StableSubmodule
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.LinearAlgebra.End.OrbitSpan
import TauCeti.LinearAlgebra.Basis.RangeSpan
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.Analysis.Meromorphic.DifferenceEquation.Basic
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
model.

For a finite basis in which the normalized iterate has a constant matrix, each Laurent
coefficient on a finite orbit span intertwines two operators up to a power of the
dilation. When the iterated dilation has infinite order, the finite spectrum of the
induced operator on linear maps leaves only finitely many possible degrees. For an
eigenbasis with constant eigenvalues the scalar version also works in infinite rank.

In both cases the basis gives a Laurent-polynomial basis of the model
(`laurentModelBasis`), and scalar extension recovers the module
(`isIso_laurentModelComparison_of_orbitOp_matrix` and
`isIso_laurentModelComparison_of_orbitOp_basis`).

When the comparison is an isomorphism on the source, restriction to the model identifies
all horizontal maps into any target with maps of models (`laurentModelHomEquiv`).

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
local notation "laurentScalarMap" => (ofLaurentPolynomial (𝕜 := 𝕜) 0 : 𝕜[T;T⁻¹] →+* K)

local notation "restrictBase" => ModuleCat.restrictScalars (algebraMap 𝕜 K)

open scoped ModuleCat.RestrictedAction

private def orbitSemilinear (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    M.carrier →ₛₗ[(rescale (q ^ r)).toRingEquiv.toRingHom] M.carrier :=
  coordinate (0 : 𝕜) ^ (-a) • M.frobenius.semilinearIterate (n := r)
    (τ := (rescale (q ^ r)).toRingEquiv.toRingHom)
    (by rw [map_pow]; exact (AlgEquiv.coe_pow _ _).symm)

/-- The `𝕜`-linear orbit operator `v ↦ z^(-a) Φ^r v` on a local `q`-difference module. -/
def orbitOp (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    Module.End 𝕜 ((restrictBase).obj M.carrier) :=
  have hσ (c : 𝕜) :
      (rescale (q ^ r)).toRingEquiv.toRingHom (algebraMap 𝕜 K c) = algebraMap 𝕜 K c :=
    (rescale (q ^ r)).commutes c
  ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K)
    (M₁ := M.carrier) (M₂ := M.carrier) (orbitSemilinear M r a) hσ

/-- Evaluation formula for the orbit operator `z^(-a) Φ^r`. -/
@[simp]
theorem orbitOp_apply (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : M.carrier) :
    orbitOp M r a v = coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] v := by
  unfold orbitOp orbitSemilinear
  dsimp only
  -- The restricted map has the same underlying carrier. The rewrite also compares the
  -- rescaling ring homomorphism with the algebra equivalence used in its scalar proof.
  erw [ModuleCat.restrictScalarsLinearMap_apply, LinearMap.smul_apply,
    LinearMap.semilinearIterate_apply]

/-- `orbitOp M r a` commutes with multiplication by `z^m` up to the constant `q^(r * m)`. -/
theorem orbitOp_coordinate_zpow_smul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a m : ℤ) (v : (restrictBase).obj M.carrier) :
    orbitOp M r a (coordinate (0 : 𝕜) ^ m • v) =
      (q : 𝕜) ^ ((r : ℤ) * m) • (coordinate (0 : 𝕜) ^ m • orbitOp M r a v) := by
  have hq : algebraMap 𝕜 K ((q : 𝕜) ^ ((r : ℤ) * m)) =
      (algebraMap 𝕜 K ((q ^ r : 𝕜ˣ) : 𝕜)) ^ m := by
    simp only [map_zpow₀, Units.val_pow_eq_pow_val, map_pow, zpow_mul, zpow_natCast]
  rw [orbitOp_apply M r a (coordinate (0 : 𝕜) ^ m • v),
    ModuleCat.restrictScalars.smul_def, orbitOp_apply M r a v]
  -- Use the original carrier so that the scalar products are all over the germ field.
  let w : M.carrier := v
  change coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (coordinate (0 : 𝕜) ^ m • w) =
    algebraMap 𝕜 K ((q : 𝕜) ^ ((r : ℤ) * m)) •
      (coordinate (0 : 𝕜) ^ m • (coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] w))
  rw [TauCeti.iterate_map_smulₛₗ, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    ← AlgEquiv.coe_pow, ← map_pow]
  simp only [map_zpow₀, rescale_coordinate, mul_zpow, smul_smul]
  congr 1
  simp only [map_zpow₀] at hq
  rw [hq]
  ring

private theorem algebraMap_zpow_cancel (q : 𝕜ˣ) (a : ℤ) :
    algebraMap 𝕜 K ((q : 𝕜) ^ a) * algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) = 1 := by
  rw [← map_mul, ← zpow_add₀ (Units.ne_zero q), add_neg_cancel, zpow_zero, map_one]

/-- `orbitOp M r a` semilinearly commutes with `Φ` up to the constant `q^a`. -/
theorem orbitOp_frobenius (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    (orbitOp M r a (M.frobenius v) : M.carrier) =
      algebraMap 𝕜 K ((q : 𝕜) ^ a) • M.frobenius (orbitOp M r a v) := by
  have hrescale : rescale q (coordinate (0 : 𝕜) ^ (-a)) =
      algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) * coordinate (0 : 𝕜) ^ (-a) := by
    simp only [map_zpow₀, rescale_coordinate, mul_zpow]
  have hiter : M.frobenius^[r] (M.frobenius v) = M.frobenius (M.frobenius^[r] v) :=
    Function.Commute.iterate_self M.frobenius r v
  rw [orbitOp_apply M r a (M.frobenius v), orbitOp_apply M r a v, hiter]
  simp only [M.frobenius.map_smulₛₗ, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, hrescale]
  -- Use the original germ-field action when multiplying the scalar factors.
  have hscalar (w : M.carrier) :
      coordinate (0 : 𝕜) ^ (-a) • w =
        algebraMap 𝕜 K ((q : 𝕜) ^ a) •
          ((algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) * coordinate (0 : 𝕜) ^ (-a)) • w) := by
    rw [smul_smul, ← mul_assoc, algebraMap_zpow_cancel, one_mul]
  exact hscalar _

/-- `orbitOp M r a` semilinearly commutes with `Φ⁻¹` up to the constant `q^(-a)`. -/
theorem orbitOp_frobeniusEquiv_symm (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    orbitOp M r a (M.frobeniusEquiv.symm v) =
      algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) • M.frobeniusEquiv.symm (orbitOp M r a v) := by
  apply M.frobenius_bijective.injective
  have h := orbitOp_frobenius M r a (M.frobeniusEquiv.symm v)
  rw [FrobeniusModuleCat.frobenius_frobeniusEquiv_symm] at h
  -- Restricting scalars leaves the underlying carrier of `M` unchanged.
  have hinv := M.frobenius_frobeniusEquiv_symm (show M.carrier from orbitOp M r a v)
  rw [M.frobenius.map_smulₛₗ, hinv, h,
    RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, smul_smul,
    mul_comm (algebraMap 𝕜 K ((q : 𝕜) ^ (-a))) (algebraMap 𝕜 K ((q : 𝕜) ^ a)),
    algebraMap_zpow_cancel, one_smul]

/-- Horizontal maps commute with the intrinsic orbit operator. -/
theorem map_orbitOp {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)}
    (φ : M ⟶ N) (r : ℕ) (a : ℤ) (v : M.carrier) :
    φ.hom.f (orbitOp M r a v) = orbitOp N r a (φ.hom.f v) := by
  have hiter : Function.Semiconj φ.hom.f M.frobenius N.frobenius :=
    fun w ↦ FrobeniusModuleCat.map_frobenius φ w
  rw [orbitOp_apply M r a v, orbitOp_apply N r a (φ.hom.f v), map_smul,
    hiter.iterate_right r v]

/-- The orbit operator commutes with Laurent monomials up to the rescaling factor. -/
private theorem orbitOp_lsmul_C_mul_zpow
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a m : ℤ)
    (c : 𝕜) (w : (restrictBase).obj M.carrier) :
    let g := Algebra.lsmul 𝕜 𝕜 ((restrictBase).obj M.carrier)
      (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
    orbitOp M r a (g w) = (q : 𝕜) ^ ((r : ℤ) * m) • g (orbitOp M r a w) := by
  intro g
  have hgeq : g =
      c • Algebra.lsmul 𝕜 𝕜 ((restrictBase).obj M.carrier) (coordinate (0 : 𝕜) ^ m) := by
    unfold g
    rw [← Algebra.smul_def, map_smul]
  rw [hgeq, LinearMap.smul_apply, map_smul, Algebra.lsmul_apply, orbitOp_coordinate_zpow_smul,
    smul_comm, LinearMap.smul_apply, Algebra.lsmul_apply]

-- Both scalar actions are induced by evaluation of the same Laurent polynomial.
private theorem restrict_laurent_smul
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (p : 𝕜[T;T⁻¹]) (v : (ModuleCat.restrictScalars laurentScalarMap).obj M.carrier) :
    p • v = Algebra.lsmul 𝕜 𝕜 ((restrictBase).obj M.carrier) (ofLaurentPolynomial 0 p) v := by
  exact (ModuleCat.restrictScalars.smul_def laurentScalarMap p v).trans
    (Algebra.lsmul_apply 𝕜 𝕜 ((restrictBase).obj M.carrier) (ofLaurentPolynomial 0 p) v).symm

/-- The intrinsic *locally finite submodule* of a local `q`-difference module for slope `a / r`:
the `𝕜[T;T⁻¹]`-submodule of vectors whose orbit under `z^(-a) Φ^r` spans a finite-dimensional
`𝕜`-vector space. -/
def laurentModelSubmodule (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    Submodule 𝕜[T;T⁻¹] ((ModuleCat.restrictScalars laurentScalarMap).obj M.carrier) where
  toAddSubmonoid := (orbitOp M r a).locallyFiniteSubmodule.toAddSubmonoid
  smul_mem' p v hv := by
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_smul]
      exact Submodule.add_mem _ hp₁ hp₂
    | C_mul_T m c =>
      let g := Algebra.lsmul 𝕜 𝕜 ((restrictBase).obj M.carrier)
        (algebraMap 𝕜 K c * coordinate (0 : 𝕜) ^ m)
      apply (Module.End.mem_locallyFiniteSubmodule (orbitOp M r a) _).mpr
      rw [restrict_laurent_smul, map_mul, AlgHom.apply_laurentPolynomial_C, ofLaurentPolynomial_T]
      exact LinearMap.finite_span_range_iterate_of_map_apply_eq_smul
        (T := orbitOp M r a) g (orbitOp_lsmul_C_mul_zpow M r a m c)
        ((Module.End.mem_locallyFiniteSubmodule (orbitOp M r a) v).mp hv)

/-- Membership in `laurentModelSubmodule` is finiteness of the `𝕜`-span of the orbit. -/
@[simp]
theorem mem_laurentModelSubmodule_iff (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ laurentModelSubmodule M r a ↔
      Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
        (orbitOp M r a)^[n] (show (restrictBase).obj M.carrier from v))) :=
  Module.End.mem_locallyFiniteSubmodule (orbitOp M r a) v

/-- Membership in `laurentModelSubmodule` is equivalent to annihilation by a nonzero polynomial
in `orbitOp M r a`. -/
theorem mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) (v : M.carrier) :
    v ∈ laurentModelSubmodule M r a ↔
      ∃ P : 𝕜[X], P ≠ 0 ∧ Polynomial.aeval (orbitOp M r a) P v = 0 :=
  (mem_laurentModelSubmodule_iff M r a v).trans <|
    Module.End.finite_span_range_iterate_iff_exists_aeval_apply_eq_zero (orbitOp M r a) v

/-- A semilinear map fixing the base field preserves finite-dimensional orbit spans when it
intertwines the two operators up to multiplication by a scalar from the base field. -/
theorem mem_laurentModelSubmodule_of_intertwining {q' : 𝕜ˣ}
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (N : FrobeniusModuleCat ((rescale q').toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (r' : ℕ) (a' : ℤ)
    {σ : K →+* K} (f : M.carrier →ₛₗ[σ] N.carrier)
    (hf : ∀ c, σ (algebraMap 𝕜 K c) = algebraMap 𝕜 K c)
    (b : 𝕜) (hinter : ∀ w : (restrictBase).obj M.carrier, orbitOp N r' a' (f w) =
      algebraMap 𝕜 K b • f (orbitOp M r a w))
    {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    f v ∈ laurentModelSubmodule N r' a' := by
  let g := ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K)
    (M₁ := M.carrier) (M₂ := N.carrier) f hf
  have hg (x : (restrictBase).obj M.carrier) : g x = f x :=
    ModuleCat.restrictScalarsLinearMap_apply (algebraMap 𝕜 K) (algebraMap 𝕜 K) f hf x
  rw [mem_laurentModelSubmodule_iff N]
  have h := LinearMap.finite_span_range_iterate_of_map_apply_eq_smul
    (T := orbitOp M r a) (U := orbitOp N r' a') (v := v) g (c := b)
    (fun w ↦ by
      rw [hg, ModuleCat.restrictScalars.smul_def, hg]
      exact hinter w) ((mem_laurentModelSubmodule_iff M r a v).mp hv)
  rw [hg v] at h
  exact h

/-- `laurentModelSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_laurentModelSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ laurentModelSubmodule M r a) :
    M.frobenius v ∈ laurentModelSubmodule M r a :=
  mem_laurentModelSubmodule_of_intertwining M M r a r a M.frobenius
    (fun c ↦ by
      rw [RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes])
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
  M.restrictToSubmodule laurentScalarMap (ofLaurentPolynomial_comp_rescale q)
    (laurentModelSubmodule M r a)
    (fun _ hv ↦ frobenius_mem_laurentModelSubmodule M r a hv)
    (fun _ hv ↦ frobeniusEquiv_symm_mem_laurentModelSubmodule M r a hv)

theorem laurentModelModule_carrier
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    (laurentModelModule M r a).carrier =
      ModuleCat.of 𝕜[T;T⁻¹] (laurentModelSubmodule M r a) :=
  FrobeniusModuleCat.restrictToSubmodule_carrier M _ _ _ _ _

/-- The Laurent action is the restriction of the scalar action on the ambient module. -/
@[simp] theorem laurentModelModule_smul_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (p : 𝕜[T;T⁻¹]) (v : (laurentModelModule M r a).carrier) :
    (p • v).val = ofLaurentPolynomial 0 p • v.val := by
  -- The carrier is the submodule, whose scalar action is inherited from the restricted module.
  exact ModuleCat.restrictScalars.smul_def laurentScalarMap p v.val

/-- The Laurent model's Frobenius is the restriction of the ambient Frobenius. -/
@[simp↓] theorem laurentModelModule_frobenius_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (laurentModelModule M r a).carrier) :
    ((laurentModelModule M r a).frobenius v).val = (M.frobenius v.val : M.carrier) :=
  FrobeniusModuleCat.restrictToSubmodule_frobenius_val M _ _ _ _ _ v

/-- The Laurent model's inverse Frobenius is the restriction of the ambient inverse. -/
@[simp↓] theorem laurentModelModule_frobeniusEquiv_symm_val
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : (laurentModelModule M r a).carrier) :
    ((laurentModelModule M r a).frobeniusEquiv.symm v).val =
      (M.frobeniusEquiv.symm v.val : M.carrier) :=
  FrobeniusModuleCat.restrictToSubmodule_frobeniusEquiv_symm_val M _ _ _ _ _ v

/-- The functor sending a local `q`-difference module to its intrinsic locally finite
`𝕜[T;T⁻¹]`-module for slope `a / r`. -/
-- The public map equation takes an element of laurentModelModule as its argument.
@[expose]
def laurentModelFunctor (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) ⥤
      FrobeniusModuleCat ((LaurentPolynomial.rescaleEquiv q).toRingEquiv : 𝕜[T;T⁻¹] →+* _) :=
  { obj M := laurentModelModule M r a
    map {M N} φ := FrobeniusModuleCat.restrictToSubmoduleMap laurentScalarMap
      (ofLaurentPolynomial_comp_rescale q) (L := laurentModelSubmodule M r a)
      (L' := laurentModelSubmodule N r a) φ (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv)
    map_id M := by
      exact FrobeniusModuleCat.restrictToSubmoduleMap_id laurentScalarMap
        (ofLaurentPolynomial_comp_rescale q)
    map_comp {X Y Z} φ ψ := by
      symm
      exact FrobeniusModuleCat.restrictToSubmoduleMap_comp laurentScalarMap
        (ofLaurentPolynomial_comp_rescale q) φ ψ
        (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv)
        (fun _ hv ↦ map_mem_laurentModelSubmodule ψ r a hv) }

@[simp]
theorem laurentModelFunctor_obj (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (laurentModelFunctor q r a).obj M = laurentModelModule M r a := (rfl)

@[simp] theorem laurentModelFunctor_map_val (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (v : (laurentModelModule M r a).carrier) :
    (((laurentModelFunctor q r a).map φ).hom.f v).val = φ.hom.f v.val :=
  FrobeniusModuleCat.restrictToSubmoduleMap_val laurentScalarMap
    (ofLaurentPolynomial_comp_rescale q) φ (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv) v

instance (q : 𝕜ˣ) (r : ℕ) (a : ℤ) : (laurentModelFunctor q r a).Additive where
  map_add := by
    intro M N f g
    apply FrobeniusModuleCat.hom_ext
    simp only [FrobeniusModuleCat.add_hom_f]
    apply ConcreteCategory.ext_apply
    intro v
    apply Subtype.ext
    refine (laurentModelFunctor_map_val r a (f + g) v).trans ?_
    rw [FrobeniusModuleCat.add_hom_f]
    exact (LinearMap.add_apply f.hom.f.hom g.hom.f.hom v.val).trans
      (congrArg₂ (· + ·) (laurentModelFunctor_map_val r a f v).symm
        (laurentModelFunctor_map_val r a g v).symm)

/-- The canonical comparison morphism from the scalar extension of `laurentModelModule M r a`
to `M`, sending `g ⊗ v` to `g • v`. -/
def laurentModelComparison (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) :
    (FrobeniusModuleCat.extendScalars laurentScalarMap (ofLaurentPolynomial_comp_rescale q)).obj
      (laurentModelModule M r a) ⟶ M :=
  M.restrictToSubmoduleComparison laurentScalarMap (ofLaurentPolynomial_comp_rescale q)
    (laurentModelSubmodule M r a)
    (fun _ hv ↦ frobenius_mem_laurentModelSubmodule M r a hv)
    (fun _ hv ↦ frobeniusEquiv_symm_mem_laurentModelSubmodule M r a hv)

/-- Action of `laurentModelComparison` on pure tensors. -/
@[simp]
theorem laurentModelComparison_tmul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) (g : K) (v : (laurentModelModule M r a).carrier) :
    (laurentModelComparison M r a).hom.f
      (g ⊗ₜ[𝕜[T;T⁻¹], laurentScalarMap] v) = g • v.val :=
  M.restrictToSubmoduleComparison_tmul laurentScalarMap (ofLaurentPolynomial_comp_rescale q)
    (laurentModelSubmodule M r a) _ _ g v

/-- Naturality of `laurentModelComparison`. -/
@[reassoc]
theorem laurentModelComparison_naturality (r : ℕ) (a : ℤ)
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N) :
    (FrobeniusModuleCat.extendScalars laurentScalarMap (ofLaurentPolynomial_comp_rescale q)).map
        ((laurentModelFunctor q r a).map φ) ≫ laurentModelComparison N r a =
      laurentModelComparison M r a ≫ φ := by
  exact FrobeniusModuleCat.restrictToSubmoduleComparison_naturality laurentScalarMap
    (ofLaurentPolynomial_comp_rescale q) φ (fun _ hv ↦ map_mem_laurentModelSubmodule φ r a hv)

/-- The natural transformation from `laurentModelFunctor q r a` followed by scalar extension
to the identity functor on local `q`-difference modules. Its component at `M` is
`laurentModelComparison M r a`. -/
def laurentModelComparisonNatTrans (q : 𝕜ˣ) (r : ℕ) (a : ℤ) :
    laurentModelFunctor q r a ⋙ FrobeniusModuleCat.extendScalars laurentScalarMap
      (ofLaurentPolynomial_comp_rescale q) ⟶ 𝟭 _ where
  app M := laurentModelComparison M r a
  naturality _ _ φ := laurentModelComparison_naturality r a φ

@[simp] theorem laurentModelComparisonNatTrans_app (q : 𝕜ˣ) (r : ℕ) (a : ℤ)
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) :
    (laurentModelComparisonNatTrans q r a).app M = laurentModelComparison M r a := (rfl)

section Eigenbasis

open Module Polynomial

variable (M : FrobeniusModuleCat ((rescale q).toRingEquiv :
    meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0)) (r : ℕ) (a : ℤ)
    {ι : Type*} (b : Basis ι (meromorphicGerms 𝕜 0) M.carrier) (c : ι → 𝕜ˣ)

private def laurentCoeffVector (n : ℤ) :
    ((restrictBase).obj M.carrier) →ₗ[𝕜] (ι → 𝕜) :=
  (vectorLaurentCoeff n).comp (LinearMap.pi fun i ↦
    ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K) (M₁ := M.carrier)
      (M₂ := ModuleCat.of K K) (b.coord i) (fun _ ↦ rfl))

private theorem laurentCoeffVector_apply (n : ℤ) (x : M.carrier) (i : ι) :
    laurentCoeffVector M b n x i = (laurentSeries 0 (b.repr x i)).coeff n := by
  -- Restricting scalars leaves the carriers of both M and the germ field unchanged.
  erw [laurentCoeffVector, LinearMap.comp_apply, vectorLaurentCoeff_apply, LinearMap.pi_apply,
    ModuleCat.restrictScalarsLinearMap_apply, Basis.coord_apply]

private def laurentCoeffCoord (i : ι) (n : ℤ) : ((restrictBase).obj M.carrier) →ₗ[𝕜] 𝕜 :=
  (LinearMap.proj i).comp (laurentCoeffVector M b n)

@[simp] private theorem laurentCoeffCoord_apply (i : ι) (n : ℤ) (x : M.carrier) :
    laurentCoeffCoord M b i n x = (laurentSeries 0 (b.repr x i)).coeff n :=
  laurentCoeffVector_apply M b n x i

private theorem orbitOp_eq_semilinear (x : M.carrier) :
    (orbitOp M r a x : M.carrier) = orbitSemilinear M r a x := by
  exact ModuleCat.restrictScalarsLinearMap_apply ..

/-- The normalized iterate is semilinear for the iterated dilation. -/
theorem orbitOp_smul (f : K) (v : M.carrier) :
    (orbitOp M r a (f • v) : M.carrier) = rescale (q ^ r) f • (orbitOp M r a v : M.carrier) :=
  by
    -- Restriction along the constant field retains the original germ action.
    rw [orbitOp_eq_semilinear, orbitOp_eq_semilinear, map_smulₛₗ]
    -- The ring hom underlying the ring equivalence of rescale acts by rescale itself.
    rfl

/-- Expand a normalized iterate on the finite support of the input coordinates. -/
theorem orbitOp_eq_sum (x : M.carrier) :
    (orbitOp M r a x : M.carrier) =
      ∑ j ∈ (b.repr x).support, rescale (q ^ r) (b.repr x j) •
        (orbitOp M r a (b j) : M.carrier) := by
  simp_rw [← orbitOp_smul]
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [orbitOp_eq_semilinear]
  exact map_sum (orbitSemilinear M r a) (fun j ↦ (b.repr x j • b j : M.carrier)) _

/-- In a basis of eigenvectors with constant eigenvalues the normalized orbit operator
rescales each coordinate and multiplies it by its eigenvalue. -/
theorem repr_orbitOp_apply
    (hc : ∀ i, orbitOp M r a (b i) = algebraMap 𝕜 K (c i) • b i)
    (x : M.carrier) (i : ι) :
    b.repr (orbitOp M r a x) i = algebraMap 𝕜 K (c i) * rescale (q ^ r) (b.repr x i) := by
  rw [orbitOp_eq_sum M r a b x]
  have hh (j : ι) : (orbitOp M r a (b j) : M.carrier) = algebraMap 𝕜 K (c j) • b j := hc j
  have hmul (j : ι) : rescale (q ^ r) (b.repr x j) • (orbitOp M r a (b j) : M.carrier) =
      (rescale (q ^ r) (b.repr x j) * algebraMap 𝕜 K (c j)) • b j := by
    rw [hh]; exact smul_smul _ _ _
  simp_rw [hmul]
  refine (b.repr_finsetSum_smul_self_apply (b.repr x).support
    (fun j ↦ rescale (q ^ r) (b.repr x j) * algebraMap 𝕜 K (c j)) ?_).trans (mul_comm _ _)
  intro hi
  rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul]

/-- Each coordinate of a locally finite vector in an orbit eigenbasis is a Laurent
polynomial if the iterated dilation has infinite order. -/
theorem repr_mem_range_ofLaurentPolynomial_of_mem_laurentModelSubmodule
    (hc : ∀ i, orbitOp M r a (b i) = algebraMap 𝕜 K (c i) • b i)
    (hq : ¬ IsOfFinOrder (q ^ r)) (x : M.carrier) (hx : x ∈ laurentModelSubmodule M r a)
    (i : ι) : b.repr x i ∈ Set.range (ofLaurentPolynomial 0) := by
  rw [mem_range_ofLaurentPolynomial_iff]
  obtain ⟨P,hp,hx⟩ := (mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero M r a x).mp hx
  let u := fun n : ℤ ↦ (c i : 𝕜) * ↑((q ^ r)^n)
  have hu : Function.Injective u := fun n m h ↦
    injective_zpow_iff_not_isOfFinOrder.mpr hq <|
      Units.ext (mul_left_cancel₀ (c i).ne_zero h)
  have he : (laurentSeries 0 (b.repr x i)).support =
      {n | laurentCoeffCoord M b i n x ≠ 0} := by
    ext n
    simp [HahnSeries.mem_support]
  rw [he]
  refine Module.End.finite_setOf_apply_ne_zero_of_aeval_apply_eq_zero (orbitOp M r a)
    (laurentCoeffCoord M b i) u hu ?_ hp hx
  intro n v
  -- Restriction preserves the vector, so we can evaluate both coordinates in M.
  refine (laurentCoeffCoord_apply M b i n (orbitOp M r a v : M.carrier)).trans ?_
  refine Eq.trans ?_ (congrArg (u n * ·) (laurentCoeffCoord_apply M b i n v).symm)
  rw [repr_orbitOp_apply M r a b c hc v i, ← Algebra.smul_def, coeff_laurentSeries_smul,
    laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale]
  exact (mul_assoc _ _ _).symm

/-- A constant eigenvalue gives a finite-dimensional orbit span. -/
theorem mem_laurentModelSubmodule_of_orbitOp_eq_smul (v : M.carrier) (d : 𝕜)
    (hv : orbitOp M r a v = algebraMap 𝕜 K d • v) : v ∈ laurentModelSubmodule M r a := by
  rw [mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero]
  refine ⟨X - C d, X_sub_C_ne_zero _, ?_⟩
  -- The restricted carrier has the same elements, with scalars acting via algebraMap.
  have he : orbitOp M r a v = d • (show (restrictBase).obj M.carrier from v) := by
    rw [ModuleCat.restrictScalars.smul_def]
    exact hv
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul he]
  simp only [eval_sub, eval_X, eval_C, sub_self]
  -- Use the same vector with the restricted scalar action.
  exact zero_smul 𝕜 (show (restrictBase).obj M.carrier from v)

/-- A basis vector with constant eigenvalue has a finite-dimensional orbit span. -/
theorem basis_mem_laurentModelSubmodule
    (hc : ∀ i, orbitOp M r a (b i) = algebraMap 𝕜 K (c i) • b i)
    (i : ι) : b i ∈ laurentModelSubmodule M r a :=
  mem_laurentModelSubmodule_of_orbitOp_eq_smul M r a (b i) (c i) (hc i)

/-- The original basis vectors viewed in the module restricted to Laurent polynomials. -/
abbrev laurentRestrictedFamily : ι → (ModuleCat.restrictScalars laurentScalarMap).obj M.carrier :=
  fun i ↦ b i

section Restricted

/-- Laurent polynomials act through their inclusion into the germ field. -/
local instance : Algebra 𝕜[T;T⁻¹] K := (laurentScalarMap).toAlgebra
/-- Restrict the germ-module action along the same Laurent polynomial inclusion. -/
local instance : Module 𝕜[T;T⁻¹] M.carrier := Module.compHom M.carrier laurentScalarMap
local instance : IsScalarTower 𝕜[T;T⁻¹] K M.carrier := .of_algebraMap_smul fun _ _ ↦ rfl
local instance : Module.IsTorsionFree 𝕜[T;T⁻¹] K :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (ofLaurentPolynomial_injective 0)

/-- A meromorphic basis spans the Laurent model if its vectors belong to the model
and each vector of the model has Laurent polynomial coordinates. -/
theorem laurentModelSubmodule_eq_span_of_repr
    (hb : ∀ i, b i ∈ laurentModelSubmodule M r a)
    (h : ∀ x : M.carrier, x ∈ laurentModelSubmodule M r a →
      ∀ i, b.repr x i ∈ Set.range (ofLaurentPolynomial 0)) :
    laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.forall_mem_range.mpr hb))
  intro x hx
  exact (b.mem_span_range_iff_forall_repr_mem (A := 𝕜[T;T⁻¹]) x).mpr (h x hx)

/-- In a spanning basis the Laurent model consists exactly of vectors with
Laurent-polynomial coordinates. -/
theorem mem_laurentModelSubmodule_iff_forall_repr_mem
    (h : laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b))) (x : M.carrier) :
    x ∈ laurentModelSubmodule M r a ↔ ∀ i, b.repr x i ∈ Set.range (ofLaurentPolynomial 0) := by
  rw [h]
  exact b.mem_span_range_iff_forall_repr_mem (A := 𝕜[T;T⁻¹]) x

/-- A spanning meromorphic basis as a basis of the Laurent-polynomial model. -/
def laurentModelBasis
    (h : laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b))) :
    Basis ι 𝕜[T;T⁻¹] (laurentModelModule M r a).carrier :=
  (b.restrictScalars 𝕜[T;T⁻¹]).map (LinearEquiv.ofEq _ _ h.symm)

/-- A Laurent model basis vector is the original meromorphic basis vector. -/
@[simp] theorem laurentModelBasis_val
    (h : laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b))) (i : ι) :
    (laurentModelBasis M r a b h i).val = (b i : M.carrier) := by
  let f : Submodule.span 𝕜[T;T⁻¹] (Set.range ⇑b) ≃ₗ[𝕜[T;T⁻¹]] laurentModelSubmodule M r a :=
    LinearEquiv.ofEq _ _ h.symm
  have he := (b.restrictScalars 𝕜[T;T⁻¹]).map_apply f i
  -- LinearEquiv.ofEq changes only the proof of span membership.
  exact (congrArg Subtype.val he).trans (b.restrictScalars_apply 𝕜[T;T⁻¹] i)

/-- The coordinates in the Laurent model become the original coordinates after
applying the inclusion of Laurent polynomials into meromorphic germs. -/
@[simp] theorem ofLaurentPolynomial_laurentModelBasis_repr
    (h : laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b)))
    (x : (laurentModelModule M r a).carrier) (i : ι) :
    ofLaurentPolynomial 0 ((laurentModelBasis M r a b h).repr x i) = b.repr x.val i := by
  let f : Submodule.span 𝕜[T;T⁻¹] (Set.range ⇑b) ≃ₗ[𝕜[T;T⁻¹]] laurentModelSubmodule M r a :=
    LinearEquiv.ofEq _ _ h.symm
  -- The equivalence along equality of spans leaves the underlying vector unchanged.
  exact b.restrictScalars_repr_apply 𝕜[T;T⁻¹] (f.symm x) i

/-- Scalar extension of the locally finite Laurent model recovers the difference module
when a meromorphic basis spans the Laurent model. -/
theorem isIso_laurentModelComparison_of_span
    (h : laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b))) :
    IsIso (laurentModelComparison M r a) := by
  let L : Submodule 𝕜[T;T⁻¹] M.carrier := laurentModelSubmodule M r a
  have he : L = Submodule.span 𝕜[T;T⁻¹] (Set.range ⇑b) := h
  have hb : IsBaseChange K L.subtype := by rw [he]; exact b.isBaseChange_span
  -- The underlying map of the comparison is the adjoint of the inclusion of L.
  let f : K ⊗[𝕜[T;T⁻¹]] L →ₗ[K] M.carrier := (laurentModelComparison M r a).hom.f.hom
  have hf : f = hb.equiv.toLinearMap := by
    ext x
    exact (laurentModelComparison_tmul M r a 1 x).trans (hb.equiv_tmul 1 x).symm
  have : IsIso ((FrobeniusModuleCat.forget _).map (laurentModelComparison M r a)) := by
    rw [FrobeniusModuleCat.forget_map]
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    -- A ModuleCat morphism acts by its underlying linear map, here the map f above.
    change Function.Bijective f
    rw [hf]
    exact hb.equiv.bijective
  exact isIso_of_reflects_iso _ (FrobeniusModuleCat.forget _)

end Restricted

/-- The intrinsic Laurent model is the Laurent-polynomial span of any orbit eigenbasis
with constant eigenvalues when the iterated dilation has infinite order. -/
theorem laurentModelSubmodule_eq_span
    (hc : ∀ i, orbitOp M r a (b i) = algebraMap 𝕜 K (c i) • b i)
    (hq : ¬ IsOfFinOrder (q ^ r)) :
    laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b)) :=
  laurentModelSubmodule_eq_span_of_repr M r a b (basis_mem_laurentModelSubmodule M r a b c hc)
    (repr_mem_range_ofLaurentPolynomial_of_mem_laurentModelSubmodule M r a b c hc hq)

/-- The comparison is an isomorphism for a constant orbit eigenbasis of any cardinality
when the iterated dilation has infinite order. -/
theorem isIso_laurentModelComparison_of_orbitOp_basis
    (hc : ∀ i, orbitOp M r a (b i) = algebraMap 𝕜 K (c i) • b i)
    (hq : ¬ IsOfFinOrder (q ^ r)) :
    IsIso (laurentModelComparison M r a) :=
  isIso_laurentModelComparison_of_span M r a b (laurentModelSubmodule_eq_span M r a b c hc hq)

/-- The normalized iterate of Frobenius is injective. -/
theorem orbitOp_injective : Function.Injective (orbitOp M r a) := by
  intro x y he
  -- Restricting scalars leaves the underlying carrier and equality of its elements unchanged.
  have hh := (orbitOp_apply M r a x).symm.trans (he.trans (orbitOp_apply M r a y))
  exact M.frobenius_bijective.injective.iterate r
    (smul_right_injective _ (zpow_ne_zero _ (coordinate_ne_zero (0 : 𝕜))) hh)

variable (A : Matrix ι ι 𝕜)

/-- In a basis with constant orbit matrix, apply the iterated rescaling before the matrix. -/
theorem repr_orbitOp_apply_of_matrix [Fintype ι]
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (x : M.carrier) (i : ι) :
    b.repr (orbitOp M r a x) i =
      ∑ j, (A i j) • rescale (q ^ r) (b.repr x j) := by
  rw [orbitOp_eq_semilinear, LinearMap.repr_apply_eq_sum_toMatrix]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.toMatrix_apply, Function.comp_apply, ← orbitOp_eq_semilinear, hc, Algebra.smul_def]
  simp

private theorem laurentCoeffVector_orbitOp [Fintype ι]
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (n : ℤ) (v : M.carrier) :
    laurentCoeffVector M b n (orbitOp M r a v) =
      (↑((q ^ r) ^ n) : 𝕜) • A.mulVec (laurentCoeffVector M b n v) := by
  funext i
  refine (laurentCoeffVector_apply M b n (orbitOp M r a v : M.carrier) i).trans ?_
  rw [repr_orbitOp_apply_of_matrix M r a b A hc, map_sum, HahnSeries.coeff_sum,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_laurentSeries_smul, laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale,
    laurentCoeffVector_apply]
  exact mul_left_comm _ _ _

variable [Finite ι]

/-- If `q ^ r` has infinite order, every coordinate of a locally finite vector in a
finite basis with constant orbit matrix is a Laurent polynomial. -/
theorem repr_mem_range_ofLaurentPolynomial_of_orbitOp_matrix
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (hq : ¬ IsOfFinOrder (q ^ r)) (x : M.carrier) (hx : x ∈ laurentModelSubmodule M r a)
    (i : ι) : b.repr x i ∈ Set.range (ofLaurentPolynomial 0) := by
  let : Fintype ι := Fintype.ofFinite ι
  let L := laurentCoeffVector M b
  let u := fun n : ℤ ↦ (↑(((q ^ r)^n)⁻¹) : 𝕜)
  have hu : Function.Injective u := fun _ _ h ↦
    injective_zpow_iff_not_isOfFinOrder.mpr hq (inv_injective (Units.ext h))
  have he (n : ℤ) (v : M.carrier) : A.mulVecLin (L n v) = u n • L n (orbitOp M r a v) := by
    unfold L
    rw [Matrix.mulVecLin_apply, laurentCoeffVector_orbitOp M r a b A hc, smul_smul,
      show u n * ↑((q ^ r) ^ n) = (1 : 𝕜) from Units.inv_mul _, one_smul]
  have hv := (Module.End.mem_locallyFiniteSubmodule (orbitOp M r a) x).mpr
    ((mem_laurentModelSubmodule_iff M r a x).mp hx)
  have hf := Module.End.finite_setOf_apply_ne_zero_of_intertwining _
    (orbitOp_injective M r a) A.mulVecLin L u hu he hv
  rw [mem_range_ofLaurentPolynomial_iff]
  apply hf.subset
  intro n hn hh
  apply hn
  exact (laurentCoeffVector_apply M b n x i).symm.trans (congrFun hh i)

/-- The constant span of the basis is finite dimensional and invariant under the orbit
operator, so each basis vector belongs to the Laurent model. -/
theorem basis_mem_laurentModelSubmodule_of_orbitOp_matrix
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (i : ι) : b i ∈ laurentModelSubmodule M r a := by
  let : Fintype ι := Fintype.ofFinite ι
  let f : ι → (restrictBase).obj M.carrier := fun j ↦ b j
  let W := Submodule.span 𝕜 (Set.range f)
  have he (j : ι) : orbitOp M r a (f j) ∈ W := by
    have hh : orbitOp M r a (f j) = ∑ k, A k j • f k := by
      -- Apply sum_repr in the original carrier before restricting scalars.
      have hh := b.sum_repr (show M.carrier from orbitOp M r a (b j))
      simp_rw [hc] at hh
      simp_rw [ModuleCat.restrictScalars.smul_def]
      exact hh.symm
    rw [hh]
    exact Submodule.sum_mem _ (fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k)))
  have ht : Set.MapsTo (orbitOp M r a) W W :=
    fun _ hv ↦ (show W ≤ W.comap (orbitOp M r a) from
      Submodule.span_le.mpr (Set.forall_mem_range.mpr he)) hv
  rw [mem_laurentModelSubmodule_iff]
  have hw : Module.Finite 𝕜 W := Module.Finite.span_of_finite 𝕜 (Set.finite_range f)
  refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact ht.iterate n (Submodule.subset_span (Set.mem_range_self i))

/-- If `q ^ r` has infinite order, the Laurent model is the Laurent-polynomial span
of any finite basis with constant orbit matrix, including nontrivial Jordan blocks. -/
theorem laurentModelSubmodule_eq_span_of_orbitOp_matrix
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (hq : ¬ IsOfFinOrder (q ^ r)) :
    laurentModelSubmodule M r a =
      Submodule.span 𝕜[T;T⁻¹] (Set.range (laurentRestrictedFamily M b)) :=
  laurentModelSubmodule_eq_span_of_repr M r a b
    (basis_mem_laurentModelSubmodule_of_orbitOp_matrix M r a b A hc)
    (repr_mem_range_ofLaurentPolynomial_of_orbitOp_matrix M r a b A hc hq)

/-- Scalar extension recovers a difference module with constant normalized orbit matrix
when the iterated dilation has infinite order. -/
theorem isIso_laurentModelComparison_of_orbitOp_matrix
    (hc : ∀ i j, b.repr (orbitOp M r a (b j)) i = algebraMap 𝕜 K (A i j))
    (hq : ¬ IsOfFinOrder (q ^ r)) :
    IsIso (laurentModelComparison M r a) :=
  isIso_laurentModelComparison_of_span M r a b
    (laurentModelSubmodule_eq_span_of_orbitOp_matrix M r a b A hc hq)

end Eigenbasis

section Maps

variable (r : ℕ) (a : ℤ)
    (M N : FrobeniusModuleCat ((rescale q).toRingEquiv :
      meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0))

/-- An epimorphic comparison on the source makes restriction to the model faithful. -/
theorem laurentModelHom_ext [Epi (laurentModelComparison M r a)] {f g : M ⟶ N}
    (h : (laurentModelFunctor q r a).map f = (laurentModelFunctor q r a).map g) :
    f = g := by
  apply (cancel_epi (laurentModelComparison M r a)).mp
  rw [← laurentModelComparison_naturality,← laurentModelComparison_naturality,h]

/-- A map on models is the restriction of a given horizontal map exactly when the
comparison square commutes. -/
theorem laurentModelFunctor_map_eq_iff (g : M ⟶ N)
    (f : laurentModelModule M r a ⟶ laurentModelModule N r a) :
    (laurentModelFunctor q r a).map g = f ↔
      (FrobeniusModuleCat.extendScalars laurentScalarMap
        (ofLaurentPolynomial_comp_rescale q)).map f ≫
        laurentModelComparison N r a = laurentModelComparison M r a ≫ g := by
  constructor
  · rintro rfl
    exact laurentModelComparison_naturality r a g
  intro hg
  apply FrobeniusModuleCat.injective_extendScalars_map_comp_restrictToSubmoduleComparison
    laurentScalarMap
    (ofLaurentPolynomial_comp_rescale q) (laurentModelSubmodule N r a)
    (fun _ hv ↦ frobenius_mem_laurentModelSubmodule N r a hv)
    (fun _ hv ↦ frobeniusEquiv_symm_mem_laurentModelSubmodule N r a hv)
  exact (laurentModelComparison_naturality r a g).trans hg.symm

/-- When the source is recovered by scalar extension, restriction identifies all
horizontal maps into an arbitrary target with maps of the Laurent models. -/
def laurentModelHomEquiv [IsIso (laurentModelComparison M r a)] :
    (M ⟶ N) ≃+ (laurentModelModule M r a ⟶ laurentModelModule N r a) where
  toFun := (laurentModelFunctor q r a).map
  map_add' _ _ := (laurentModelFunctor q r a).map_add
  invFun f := inv (laurentModelComparison M r a) ≫
    (FrobeniusModuleCat.extendScalars laurentScalarMap (ofLaurentPolynomial_comp_rescale q)).map f ≫
      laurentModelComparison N r a
  left_inv f := (IsIso.inv_comp_eq (laurentModelComparison M r a)).mpr
    (laurentModelComparison_naturality r a f)
  right_inv f := (laurentModelFunctor_map_eq_iff r a M N _ f).mpr
    (IsIso.hom_inv_id_assoc (laurentModelComparison M r a) _).symm

@[simp] theorem laurentModelHomEquiv_apply [IsIso (laurentModelComparison M r a)] (f : M ⟶ N) :
    laurentModelHomEquiv r a M N f = (laurentModelFunctor q r a).map f := by rfl

theorem laurentModelHomEquiv_symm_apply [IsIso (laurentModelComparison M r a)]
    (f : laurentModelModule M r a ⟶ laurentModelModule N r a) :
    (laurentModelHomEquiv r a M N).symm f = inv (laurentModelComparison M r a) ≫
      (FrobeniusModuleCat.extendScalars laurentScalarMap
        (ofLaurentPolynomial_comp_rescale q)).map f ≫
        laurentModelComparison N r a := (rfl)

@[simp] theorem laurentModelHomEquiv_symm_val [IsIso (laurentModelComparison M r a)]
    (f : laurentModelModule M r a ⟶ laurentModelModule N r a)
    (v : (laurentModelModule M r a).carrier) :
    ((laurentModelHomEquiv r a M N).symm f).hom.f v.val = (f.hom.f v).val := by
  have he : (laurentModelFunctor q r a).map ((laurentModelHomEquiv r a M N).symm f) = f :=
    (laurentModelHomEquiv r a M N).apply_symm_apply f
  exact (laurentModelFunctor_map_val r a _ v).symm.trans
    (congrArg (fun g : laurentModelModule M r a ⟶ laurentModelModule N r a ↦
      (g.hom.f v).val) he)

end Maps

end Orbit

end TauCeti.meromorphicGerms
