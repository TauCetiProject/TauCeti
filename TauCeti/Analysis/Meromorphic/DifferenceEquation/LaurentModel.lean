/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing
public import TauCeti.Algebra.Polynomial.Laurent.Units
public import TauCeti.Analysis.Meromorphic.RatFunc
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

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

section PID

variable {𝕜 : Type u}

/-- Every finite projective difference module over `𝕜[T;T⁻¹]` is free, since `𝕜[T;T⁻¹]` is a
principal ideal domain. -/
theorem laurentModel_free [Field 𝕜] {σ : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]}
    (N : (FrobeniusModuleCat.isFiniteProjective σ).FullSubcategory) :
    Module.Free 𝕜[T;T⁻¹] N.obj.carrier := by
  have : Module.Finite 𝕜[T;T⁻¹] N.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp N.property).1
  have : Module.Projective 𝕜[T;T⁻¹] N.obj.carrier :=
    (FrobeniusModuleCat.isFiniteProjective_iff.mp N.property).2
  exact Module.free_of_finite_type_torsion_free'

/-- Scalar extension from `𝕜[T;T⁻¹]` to `meromorphicGerms 𝕜 a` is injective on every flat
module. -/
theorem one_tmul_injective [NontriviallyNormedField 𝕜] (a : 𝕜)
    (M : ModuleCat.{u} 𝕜[T;T⁻¹]) [Module.Flat 𝕜[T;T⁻¹] M] :
    Function.Injective fun m : M ↦
      (1 : meromorphicGerms 𝕜 a) ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) a).toRingHom] m := by
  let : Algebra 𝕜[T;T⁻¹] (meromorphicGerms 𝕜 a) :=
    (ofLaurentPolynomial (𝕜 := 𝕜) a).toRingHom.toAlgebra
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap 𝕜[T;T⁻¹] (meromorphicGerms 𝕜 a)) (ofLaurentPolynomial_injective a)
  intro m₁ m₂ h
  exact (TensorProduct.lid 𝕜[T;T⁻¹] M).symm.injective <| hinj <| by
    simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_symm_apply, Algebra.linearMap_apply,
      map_one] using h

/-- Every system matrix of a difference module over `𝕜[T;T⁻¹]` in a finite basis has
determinant of the form `c * T^d` with `c ∈ 𝕜ˣ` and `d : ℤ`. -/
theorem exists_det_systemMatrix_eq_C_mul_T [Field 𝕜] {σ : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]} {n : ℕ}
    (N : FrobeniusModuleCat σ) (b : Module.Basis (Fin n) 𝕜[T;T⁻¹] N.carrier) :
    ∃ (c : 𝕜ˣ) (d : ℤ),
      (N.systemMatrix b).val.det = LaurentPolynomial.C (c : 𝕜) * LaurentPolynomial.T d := by
  have hu := (Matrix.GeneralLinearGroup.det (N.systemMatrix b)).isUnit
  obtain ⟨c, hc, d, hd⟩ := LaurentPolynomial.isUnit_iff.mp hu
  exact ⟨hc.unit, d, hd.symm⟩

end PID

section Orbit

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {q : 𝕜ˣ}

local notation "K" => meromorphicGerms 𝕜 0

private theorem finite_of_le_finite {V : Type*} [AddCommMonoid V] [Module 𝕜 V]
    {U W : Submodule 𝕜 V} (hle : U ≤ W) [Module.Finite 𝕜 W] : Module.Finite 𝕜 U := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup 𝕜
  have : IsNoetherian 𝕜 W := isNoetherian_of_isNoetherianRing_of_finite 𝕜 W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem frobenius_iterate_add
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (k : ℕ) (v w : M.carrier) :
    M.frobenius^[k] (v + w) = M.frobenius^[k] v + M.frobenius^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

/-- Iterating `Φ` is `rescale (q ^ k)`-semilinear. -/
theorem frobenius_iterate_smul (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (k : ℕ) (f : K) (v : M.carrier) :
    M.frobenius^[k] (f • v) = rescale (q ^ k) f • M.frobenius^[k] v := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smulₛₗ, pow_succ', map_mul]; rfl

/-- The `𝕜`-linear orbit operator `v ↦ z^(-a) Φ^r v` on a local `q`-difference module. -/
-- Exposed so `orbitOp_apply` holds by reflexivity.
@[expose]
def orbitOp (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ) :
    Module.End 𝕜 (RestrictScalars 𝕜 K M.carrier) where
  toFun v := (RestrictScalars.addEquiv 𝕜 K M.carrier).symm
    (coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (RestrictScalars.addEquiv 𝕜 K M.carrier v))
  map_add' v w := by rw [map_add, frobenius_iterate_add, smul_add, map_add]
  map_smul' c v := by
    rw [RestrictScalars.addEquiv_map_smul, frobenius_iterate_smul, AlgEquiv.commutes,
      smul_comm, RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply]

/-- Evaluation formula for the orbit operator `z^(-a) Φ^r`. -/
@[simp]
theorem orbitOp_apply (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    (v : RestrictScalars 𝕜 K M.carrier) :
    RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v) =
      coordinate (0 : 𝕜) ^ (-a) • M.frobenius^[r] (RestrictScalars.addEquiv 𝕜 K M.carrier v) := rfl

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
    show ((rescale q).toRingEquiv : K →+* K) (algebraMap 𝕜 K ((q : 𝕜) ^ (-a))) =
      algebraMap 𝕜 K ((q : 𝕜) ^ (-a)) from (rescale q).commutes _,
    smul_smul, ← map_mul, ← zpow_add₀ (Units.ne_zero q), neg_add_cancel, zpow_zero,
    map_one, one_smul]

/-- Horizontal maps commute with the intrinsic orbit operator. -/
theorem map_orbitOp {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)}
    (φ : M ⟶ N) (r : ℕ) (a : ℤ) (v : RestrictScalars 𝕜 K M.carrier) :
    φ.hom.f (RestrictScalars.addEquiv 𝕜 K M.carrier (orbitOp M r a v)) =
      RestrictScalars.addEquiv 𝕜 K N.carrier
        (orbitOp N r a ((RestrictScalars.addEquiv 𝕜 K N.carrier).symm
          (φ.hom.f (RestrictScalars.addEquiv 𝕜 K M.carrier v)))) := by
  have hiter (k : ℕ) (w : M.carrier) :
      φ.hom.f (M.frobenius^[k] w) = N.frobenius^[k] (φ.hom.f w) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        FrobeniusModuleCat.map_frobenius, ih]
  rw [orbitOp_apply, orbitOp_apply, AddEquiv.apply_symm_apply, map_smul, hiter]

private theorem finite_orbit_of_semiconj
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} {r : ℕ} {a : ℤ}
    (g : RestrictScalars 𝕜 K M.carrier →ₗ[𝕜] RestrictScalars 𝕜 K N.carrier) {c : 𝕜}
    (hg : ∀ v, orbitOp N r a (g v) = c • g (orbitOp M r a v))
    {v : RestrictScalars 𝕜 K M.carrier}
    (hv : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v))) :
    Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp N r a)^[n] (g v))) := by
  have hiter (n : ℕ) : (orbitOp N r a)^[n] (g v) = c ^ n • g ((orbitOp M r a)^[n] v) := by
    induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, hg,
        Function.iterate_succ_apply', pow_succ', mul_smul, smul_comm]
  have hle : Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp N r a)^[n] (g v)) ≤
      Submodule.map g (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v)) :=
    Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ by
      dsimp only at hn; rw [← hn, hiter]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, rfl⟩))
  have : Module.Finite 𝕜
      (Submodule.map g (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v))) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hv).map g)
  exact finite_of_le_finite hle

private theorem mapsTo_orbit_span {V : Type*} [AddCommMonoid V] [Module 𝕜 V]
    (T : Module.End 𝕜 V) (v₀ : V) :
    ∀ w ∈ Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] v₀),
      T w ∈ Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] v₀) :=
  fun _ hw ↦ Submodule.span_induction
    (fun _ ⟨n, hn⟩ ↦ hn ▸ Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' _ n v₀⟩)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hw

private theorem finite_orbit_iff_exists_aeval_eq_zero {V : Type*} [AddCommMonoid V] [Module 𝕜 V]
    (T : Module.End 𝕜 V) (v₀ : V) :
    Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] v₀)) ↔
      ∃ P : 𝕜[X], P ≠ 0 ∧ Polynomial.aeval T P v₀ = 0 := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup 𝕜
  constructor
  · intro hv
    let W := Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] v₀)
    have : Module.Finite 𝕜 W := hv
    let TW : Module.End 𝕜 W := T.restrict (mapsTo_orbit_span T v₀)
    have hmem : v₀ ∈ W := Submodule.subset_span ⟨0, rfl⟩
    refine ⟨TW.charpoly, (LinearMap.charpoly_monic TW).ne_zero, ?_⟩
    have hpow (k : ℕ) : ((TW ^ k) ⟨v₀, hmem⟩ : V) = (T ^ k) v₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg T ih
    have haeval (p : 𝕜[X]) : (Polynomial.aeval TW p ⟨v₀, hmem⟩ : V) = Polynomial.aeval T p v₀ := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n c => simp [Polynomial.aeval_monomial, hpow]
    simpa [haeval] using
      congrArg Subtype.val (LinearMap.congr_fun (LinearMap.aeval_self_charpoly TW) ⟨v₀, hmem⟩)
  · rintro ⟨P, hP, hPv⟩
    let φ : 𝕜[X] →ₗ[𝕜] V := LinearMap.applyₗ v₀ ∘ₗ (Polynomial.aeval T).toLinearMap
    let U := (Polynomial.degreeLT 𝕜 P.natDegree).map φ
    have hle : Submodule.span 𝕜 (Set.range fun n : ℕ ↦ T^[n] v₀) ≤ U :=
      Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ by
        dsimp only at hn; rw [← hn]
        refine ⟨Polynomial.X ^ n % P, Polynomial.mem_degreeLT.mpr
          ((Polynomial.degree_mod_lt _ hP).trans_le Polynomial.degree_le_natDegree), ?_⟩
        have hk : Polynomial.aeval T (Polynomial.X ^ n : 𝕜[X]) v₀ =
            Polynomial.aeval T (Polynomial.X ^ n % P) v₀ +
              Polynomial.aeval T (Polynomial.X ^ n / P) (Polynomial.aeval T P v₀) := by
          rw [← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add, mul_comm,
            EuclideanDomain.mod_add_div]
        simpa [φ, hPv, Polynomial.aeval_X_pow, pow_apply_eq_iterate] using hk.symm
    have hdeg : Module.Finite 𝕜 (Polynomial.degreeLT 𝕜 P.natDegree) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv 𝕜 P.natDegree).symm
    have : Module.Finite 𝕜 U := Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hdeg).map φ)
    exact finite_of_le_finite hle

private theorem add_mem_finite_orbit
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)) (r : ℕ) (a : ℤ)
    {v w : RestrictScalars 𝕜 K M.carrier}
    (hv : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v)))
    (hw : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] w))) :
    Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (v + w))) := by
  have hadd (n : ℕ) : (orbitOp M r a)^[n] (v + w) =
      (orbitOp M r a)^[n] v + (orbitOp M r a)^[n] w := by
    induction n with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hle : Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (v + w)) ≤
      Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v) ⊔
        Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] w) :=
    Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ by
      dsimp only at hn; rw [← hn, hadd]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨n, rfl⟩) (Submodule.subset_span ⟨n, rfl⟩)
  have : Module.Finite 𝕜
      ↥(Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] v) ⊔
        Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] w)) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hv).sup (Module.Finite.iff_fg.mp hw))
  exact finite_of_le_finite hle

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
      rintro _ ⟨n, rfl⟩; induction n with
      | zero => rfl
      | succ k ih =>
        dsimp only at ih ⊢; rw [Set.mem_singleton_iff] at ih ⊢
        rw [Function.iterate_succ_apply', ih, map_zero]
    have : Module.Finite 𝕜 (Submodule.span 𝕜 ({0} : Set (RestrictScalars 𝕜 K M.carrier))) :=
      Module.Finite.span_of_finite 𝕜 (Set.finite_singleton 0)
    exact finite_of_le_finite (Submodule.span_mono h0)
  add_mem' {v w} hv hw := by
    let e := RestrictScalars.addEquiv 𝕜 K M.carrier
    have heq : e.symm (v + w) = e.symm v + e.symm w := map_add e.symm (v : M.carrier) w
    change Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
      (orbitOp M r a)^[n] (e.symm _)))
    rw [heq]; exact add_mem_finite_orbit M r a hv hw
  smul_mem' p v hv := by
    let e := RestrictScalars.addEquiv 𝕜 K M.carrier
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have heq : e.symm ((p₁ + p₂) • v) = e.symm (p₁ • v) + e.symm (p₂ • v) := by
        rw [add_smul]; exact map_add e.symm _ _
      change Module.Finite 𝕜
        (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (orbitOp M r a)^[n] (e.symm _)))
      rw [heq]; exact add_mem_finite_orbit M r a hp₁ hp₂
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
      rw [heq]; exact finite_orbit_of_semiconj g hg hv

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

/-- `finiteOrbitSubmodule M r a` is stable under `Φ`. -/
theorem frobenius_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobenius v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g : RestrictScalars 𝕜 K M.carrier →ₗ[𝕜] RestrictScalars 𝕜 K M.carrier :=
    { toFun := fun w ↦ e.symm (M.frobenius (e w))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c w ↦ by
        rw [RestrictScalars.addEquiv_map_smul, map_smulₛₗ,
          show ((rescale q).toRingEquiv : K →+* K) (algebraMap 𝕜 K c) = algebraMap 𝕜 K c from
            (rescale q).commutes c,
          RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply] }
  exact finite_orbit_of_semiconj g (c := (q : 𝕜) ^ a) (fun w ↦ e.injective <| by
    rw [RestrictScalars.addEquiv_map_smul]; exact orbitOp_frobenius M r a w) hv

/-- `finiteOrbitSubmodule M r a` is stable under `Φ⁻¹`. -/
theorem frobeniusEquiv_symm_mem_finiteOrbitSubmodule
    (M : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K))
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    M.frobeniusEquiv.symm v ∈ finiteOrbitSubmodule M r a := by
  let e := RestrictScalars.addEquiv 𝕜 K M.carrier
  let g : RestrictScalars 𝕜 K M.carrier →ₗ[𝕜] RestrictScalars 𝕜 K M.carrier :=
    { toFun := fun w ↦ e.symm (M.frobeniusEquiv.symm (e w))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c w ↦ e.injective (M.frobenius_bijective.injective <| by
        rw [AddEquiv.apply_symm_apply, FrobeniusModuleCat.frobenius_frobeniusEquiv_symm,
          RestrictScalars.addEquiv_map_smul, RingHom.id_apply, RestrictScalars.addEquiv_map_smul,
          AddEquiv.apply_symm_apply, M.frobenius.map_smulₛₗ,
          FrobeniusModuleCat.frobenius_frobeniusEquiv_symm,
          show ((rescale q).toRingEquiv : K →+* K) (algebraMap 𝕜 K c) = algebraMap 𝕜 K c from
            (rescale q).commutes c]) }
  exact finite_orbit_of_semiconj g (c := (q : 𝕜) ^ (-a)) (fun w ↦ e.injective <| by
    rw [RestrictScalars.addEquiv_map_smul]; exact orbitOp_frobeniusEquiv_symm M r a w) hv

/-- Horizontal maps preserve `finiteOrbitSubmodule`. -/
theorem map_mem_finiteOrbitSubmodule
    {M N : FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K)} (φ : M ⟶ N)
    (r : ℕ) (a : ℤ) {v : M.carrier} (hv : v ∈ finiteOrbitSubmodule M r a) :
    φ.hom.f v ∈ finiteOrbitSubmodule N r a := by
  let eM := RestrictScalars.addEquiv 𝕜 K M.carrier
  let eN := RestrictScalars.addEquiv 𝕜 K N.carrier
  let g : RestrictScalars 𝕜 K M.carrier →ₗ[𝕜] RestrictScalars 𝕜 K N.carrier :=
    { toFun := fun w ↦ eN.symm (φ.hom.f (eM w))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c w ↦ by
        rw [RestrictScalars.addEquiv_map_smul, map_smul,
          RestrictScalars.addEquiv_symm_map_algebraMap_smul, RingHom.id_apply] }
  exact finite_orbit_of_semiconj g (c := 1) (fun w ↦ eN.injective <| by
    rw [one_smul]; simp only [g, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply]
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
-- Exposed so `(finiteOrbitFunctor q r a).obj M` reduces to `finiteOrbitModule M r a`.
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
    (finiteOrbitFunctor q r a).obj M = finiteOrbitModule M r a := rfl

theorem finiteOrbitFunctor_map_val (r : ℕ) (a : ℤ)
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
  dsimp only [finiteOrbitFunctor]
  rw [FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.extendScalars_map_hom_f]
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  change (finiteOrbitComparison N r a).hom.f
      (((ModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map
        ((finiteOrbitFunctor q r a).map φ).hom.f)
        ((1 : K) ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v)) =
    φ.hom.f ((finiteOrbitComparison M r a).hom.f
      ((1 : K) ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v))
  rw [show ((ModuleCat.extendScalars (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom).map
        ((finiteOrbitFunctor q r a).map φ).hom.f)
        ((1 : K) ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom] v) =
      (1 : K) ⊗ₜ[𝕜[T;T⁻¹], (ofLaurentPolynomial (𝕜 := 𝕜) 0).toRingHom]
        ((finiteOrbitFunctor q r a).map φ).hom.f v from
    ModuleCat.ExtendScalars.map_tmul _ _ 1 v]
  rw [finiteOrbitComparison_tmul, one_smul]
  exact (finiteOrbitComparison_tmul N r a 1
      (((finiteOrbitFunctor q r a).map φ).hom.f v)).trans
    ((one_smul _ _).trans (finiteOrbitFunctor_map_val r a φ v))

end Orbit

end TauCeti.meromorphicGerms
