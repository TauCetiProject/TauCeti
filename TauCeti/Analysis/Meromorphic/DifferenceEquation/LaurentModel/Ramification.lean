/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification.ModuleCat
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.LaurentModel
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Laurent models under ramification

After `z = w^d`, `p^d = q`, the normalized operator becomes `w^(-d * a) Φ^r`.
Over a complete field, membership is equivalent to membership of all power-basis
coefficients downstairs. With enough `d`th roots of unity the Galois-fixed part
consists of the images `1 ⊗ x` of unique vectors of the original model.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*,
  Ann. Fac. Sci. Toulouse Math. (6) **16** (2007), Definition 1.8.
-/

public section

open CategoryTheory Module TensorProduct
open scoped ModuleCat.RestrictedAction LaurentPolynomial ChangeOfRings
namespace TauCeti.meromorphicGerms
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q p : 𝕜ˣ}
local notation "K" => meromorphicGerms 𝕜 0
local notation "R" => ModuleCat.restrictScalars (algebraMap 𝕜 K)

variable (d : ℕ+) (M : FrobeniusModuleCat ((rescale q).toRingEquiv :
    meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0))
    (N : FrobeniusModuleCat ((rescale p).toRingEquiv :
    meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0))
    (r : ℕ) (a : ℤ)
local notation "πd" => (pullbackPow (𝕜 := 𝕜) d : K →+* K)

/-- Power substitution changes the parameters from `(r, a)` to `(r, d * a)` under a
compatible semilinear map. For `r > 0` this multiplies the slope by `d`. -/
theorem orbitOp_map_pullbackPow
    (f : M.carrier →ₛₗ[πd] N.carrier) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (x : M.carrier) : orbitOp N r (d * a) (f x) = f (orbitOp M r a x) := by
  have hc : (pullbackPow (𝕜 := 𝕜) d).toRingHom (coordinate 0 ^ (-a)) =
      coordinate 0 ^ (-(d * a : ℤ)) := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zpow₀,
      pullbackPow_coordinate, ← zpow_natCast, ← zpow_mul, mul_neg]
  -- The orbit operators act on carriers restricted to constants, with unchanged vectors.
  erw [orbitOp_apply, orbitOp_apply, map_smulₛₗ, hc,
    (show Function.Semiconj f M.frobenius N.frobenius from hf).iterate_right r x]

private noncomputable def overConstants (f : M.carrier →ₛₗ[πd] N.carrier) :=
  ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K)
    (M₁ := M.carrier) (M₂ := N.carrier) f (pullbackPow (𝕜 := 𝕜) d).commutes

private theorem overConstants_apply (f : M.carrier →ₛₗ[πd] N.carrier) (x : (R).obj M.carrier) :
    overConstants d M N f x = f x :=
  ModuleCat.restrictScalarsLinearMap_apply _ _ f (pullbackPow (𝕜 := 𝕜) d).commutes x

private theorem orbit_comp (f : M.carrier →ₛₗ[πd] N.carrier)
    (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x)) :
    (orbitOp N r (d * a)).comp (overConstants d M N f) =
      (overConstants d M N f).comp (orbitOp M r a) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, overConstants_apply, overConstants_apply]
  exact orbitOp_map_pullbackPow d M N r a f hf x

/-- An injective horizontal map over a power substitution detects membership
in the Laurent model. -/
theorem map_mem_laurentModelSubmodule_pullbackPow_iff
    (f : M.carrier →ₛₗ[πd] N.carrier)
    (hi : Function.Injective f) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (v : M.carrier) :
    f v ∈ laurentModelSubmodule N r (d * a) ↔ v ∈ laurentModelSubmodule M r a := by
  have hi' : Function.Injective (overConstants d M N f) := by
    intro x y he
    rw [overConstants_apply, overConstants_apply] at he
    exact hi he
  have H := LinearMap.map_mem_locallyFiniteSubmodule_iff _ hi' (orbit_comp d M N r a f hf) v
  -- Here v is given in M.carrier, before restricting the action to the constants.
  erw [overConstants_apply] at H
  exact (mem_laurentModelSubmodule_iff N r (d * a) (f v)).trans <|
    (Module.End.mem_locallyFiniteSubmodule _ _).symm.trans <| H.trans <|
    (Module.End.mem_locallyFiniteSubmodule _ _).trans (mem_laurentModelSubmodule_iff M r a v).symm

open FrobeniusModuleCat

/-- Membership of an original vector can be checked after ramification,
even over an incomplete field. -/
theorem oneTmul_mem_laurentModelSubmodule_pullbackPow_iff (hp : p ^ (d : ℕ) = q) (v : M.carrier) :
    ModuleCat.ExtendScalars.oneTmul (pullbackPow (𝕜 := 𝕜) d).toRingHom M.carrier v ∈
      laurentModelSubmodule ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M) r (d * a) ↔
      v ∈ laurentModelSubmodule M r a := by
  refine map_mem_laurentModelSubmodule_pullbackPow_iff d M
    ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M) r a
    (ModuleCat.ExtendScalars.oneTmul _ M.carrier) ?_ ?_ v
  · let : Algebra K K := (pullbackPow (𝕜 := 𝕜) d).toRingHom.toAlgebra
    exact ModuleCat.ExtendScalars.oneTmul_injective (S := K) M.carrier
  · exact fun x ↦ (extendScalars_frobenius_oneTmul _ (pullbackPow_comp_rescale d p hp) M x).symm

/-- If the sum map `x ↦ ∑ i, w^i • f (x i)` of a horizontal semilinear map is injective,
its value lies in the ramified model iff every coefficient lies in the original model. -/
theorem sum_mem_laurentModelSubmodule_pullbackPow_iff
    (f : M.carrier →ₛₗ[πd] N.carrier)
    (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (hi : Function.Injective fun x : Fin d → M.carrier =>
      ∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i)) (x : Fin d → M.carrier) :
    (∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i) : N.carrier) ∈
      laurentModelSubmodule N r (d * a) ↔ ∀ i, x i ∈ laurentModelSubmodule M r a := by
  let g := overConstants d M N f
  let e (i : Fin d) := (Algebra.lsmul 𝕜 𝕜 ((R).obj N.carrier)
    (coordinate (0 : 𝕜) ^ i.val)).comp g
  let u (i : Fin d) := p ^ ((r : ℤ) * i.val)
  have he' (i : Fin d) : (orbitOp N r (d * a)).comp (e i) =
      (e i).comp (u i • orbitOp M r a) := by
    refine LinearMap.ext fun v ↦ ?_
    have heq : orbitOp N r (d * a) (g v) = g (orbitOp M r a v) :=
      LinearMap.congr_fun (orbit_comp d M N r a f hf) v
    unfold e u
    simp only [LinearMap.comp_apply, Algebra.lsmul_apply, LinearMap.smul_apply, Units.smul_def,
      Units.val_zpow_eq_zpow_val, map_smul g]
    have hi := orbitOp_coordinate_zpow_smul N r (d * a) i.val (g v)
    rw [zpow_natCast, heq] at hi
    rw [hi, smul_comm]
  have hs (y : Fin d → M.carrier) : (∑ i, e i (y i)) =
      (∑ i, coordinate (0 : 𝕜) ^ i.val • f (y i) : N.carrier) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold e g
    -- The sum uses the germ action on the module restricted to constants.
    erw [LinearMap.comp_apply, Algebra.lsmul_apply, overConstants_apply]
    rfl
  have hinj : Function.Injective fun y : Fin d → (R).obj M.carrier ↦ ∑ i, e i (y i) :=
    fun {y z} hy ↦ hi ((hs y).symm.trans (hy.trans (hs z)))
  have h := Module.End.sum_mem_locallyFiniteSubmodule_iff
    (fun i ↦ u i • orbitOp M r a) (orbitOp N r (d * a)) e he' hinj x
  simp only [Module.End.locallyFiniteSubmodule_unit_smul] at h
  -- The sum in h is in the constant-field restriction of N.
  erw [hs x] at h
  simp only [mem_laurentModelSubmodule_iff]
  exact (Module.End.mem_locallyFiniteSubmodule _ _).symm.trans <|
    h.trans (forall_congr' fun i ↦ Module.End.mem_locallyFiniteSubmodule _ _)

open ModuleCat.ExtendScalars

variable [CompleteSpace 𝕜]

/-- The ramified Laurent model consists exactly of vectors whose coefficients
in the power basis are in the original Laurent model. -/
theorem mem_laurentModelSubmodule_pullbackPow_iff (hp : p ^ (d : ℕ) = q)
    (y : (ModuleCat.extendScalars πd).obj M.carrier) :
    y ∈ laurentModelSubmodule
      ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M) r (d * a) ↔
      ∀ i, basisCoordinates πd M.carrier (pullbackPowBasis d) y i ∈
        laurentModelSubmodule M r a := by
  let f := oneTmul πd M.carrier
  let D := basisCoordinates πd M.carrier (pullbackPowBasis d)
  let N := (extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M
  have hf (x : M.carrier) : f (M.frobenius x) = N.frobenius (f x) :=
    (extendScalars_frobenius_oneTmul _ (pullbackPow_comp_rescale d p hp) M x).symm
  have hi : Function.Injective fun x : Fin d → M.carrier =>
      ∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i) := by
    intro x z he
    exact D.symm.injective ((basisCoordinates_pullbackPowBasis_symm_apply d M.carrier x).trans
      (he.trans (basisCoordinates_pullbackPowBasis_symm_apply d M.carrier z).symm))
  have h := sum_mem_laurentModelSubmodule_pullbackPow_iff d M N r a f hf hi (D y)
  have he : (∑ i, coordinate (0 : 𝕜) ^ i.val • f (D y i)) = y :=
    (basisCoordinates_pullbackPowBasis_symm_apply d M.carrier (D y)).symm.trans
      (D.symm_apply_apply y)
  -- The carrier of the extended Frobenius module is the scalar extension of M.carrier.
  erw [he] at h
  exact h

variable [HasEnoughRootsOfUnity 𝕜 (d : ℕ)]

/-- The Galois-fixed part of the ramified model is the image of the original
model, with unique preimages. -/
theorem mem_galoisFixed_and_mem_laurentModelSubmodule_pullbackPow_iff (hp : p ^ (d : ℕ) = q)
    (y : (ModuleCat.extendScalars πd).obj M.carrier) :
    (y ∈ galoisFixed πd M.carrier ∧
      y ∈ laurentModelSubmodule ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M)
        r (d * a)) ↔
      ∃! x : M.carrier, x ∈ laurentModelSubmodule M r a ∧ oneTmul πd M.carrier x = y := by
  exact mem_galoisFixed_and_iff_existsUnique_oneTmul_eq πd M.carrier
    (Ramified.ringEquivGerm 𝕜 d) (Ramified.ringEquivGerm_algebraMap 𝕜 d)
    (fun x ↦ x ∈ laurentModelSubmodule M r a)
    (fun z ↦ z ∈ laurentModelSubmodule ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M)
      r (d * a)) (oneTmul_mem_laurentModelSubmodule_pullbackPow_iff d M r a hp) y

end TauCeti.meromorphicGerms
