/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Coordinates
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MulSemiringAction
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.LaurentModel
public import TauCeti.Analysis.Meromorphic.Ramification
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Laurent models under ramification

For a compatible change of variable `z = w^d`, `p^d = q`, the normalized operator
`z^(-a) Φ^r` becomes `w^(-d * a) Φ^r`. Membership in the Laurent model can thus
be tested after scalar extension. Over a complete field, every vector upstairs
has a unique expansion in the powers of `w` of degree less than `d`. Its orbit
spans a finite-dimensional subspace over the constants exactly when that holds
for every coefficient downstairs. This argument needs neither roots of unity
nor a separability hypothesis.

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
local notation "πd" => AlgHom.toRingHom (pullbackPow (𝕜 := 𝕜) d)

/-- Power substitution sends the normalized operator of slope `a/r` to that of
slope `d * a/r` under any compatible semilinear map. -/
theorem orbitOp_map_pullbackPow
    (f : M.carrier →ₛₗ[πd] N.carrier) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (x : M.carrier) : orbitOp N r (d * a) (f x) = f (orbitOp M r a x) := by
  have hc : (pullbackPow (𝕜 := 𝕜) d).toRingHom (coordinate 0 ^ (-a)) =
      coordinate 0 ^ (-(d * a : ℤ)) := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zpow₀,
      pullbackPow_coordinate, ← zpow_natCast, ← zpow_mul, mul_neg]
  erw [orbitOp_apply, orbitOp_apply, map_smulₛₗ, hc,
    (show Function.Semiconj f M.frobenius N.frobenius from hf).iterate_right r x]

/-- An injective horizontal map over a power substitution detects membership
in the Laurent model. -/
theorem map_mem_laurentModelSubmodule_pullbackPow_iff
    (f : M.carrier →ₛₗ[πd] N.carrier)
    (hi : Function.Injective f) (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (v : M.carrier) :
    f v ∈ laurentModelSubmodule N r (d * a) ↔ v ∈ laurentModelSubmodule M r a := by
  let g := ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K)
    (M₁ := M.carrier) (M₂ := N.carrier) f (pullbackPow (𝕜 := 𝕜) d).commutes
  have hg (x : (R).obj M.carrier) : g x = f x :=
    ModuleCat.restrictScalarsLinearMap_apply (algebraMap 𝕜 K) (algebraMap 𝕜 K) f
      (pullbackPow (𝕜 := 𝕜) d).commutes x
  have he : (orbitOp N r (d * a)).comp g = g.comp (orbitOp M r a) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hg]
    exact orbitOp_map_pullbackPow d M N r a f hf x
  rw [mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero,
    mem_laurentModelSubmodule_iff_exists_aeval_apply_eq_zero]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  have h := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq he P) v
  erw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hg] at h
  erw [h]
  exact hi.eq_iff' (map_zero f)

open FrobeniusModuleCat

/-- The dilation commutes with power substitution when the multipliers are compatible. -/
theorem pullbackPow_comp_rescale (p : 𝕜ˣ) (hp : p ^ (d : ℕ) = q) :
    (pullbackPow (𝕜 := 𝕜) d).toRingHom.comp (rescale q).toRingEquiv.toRingHom =
      (rescale p).toRingEquiv.toRingHom.comp (pullbackPow d).toRingHom := by
  subst q
  exact RingHom.ext fun x ↦ (rescale_pullbackPow p d x).symm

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
  · intro x
    erw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
    exact (extendScalars_frobenius_one_tmul _ (pullbackPow_comp_rescale d p hp) M x).symm

/-- A direct family of powers of the coordinate permits componentwise detection of
finite orbits. -/
theorem sum_mem_laurentModelSubmodule_pullbackPow_iff
    (f : M.carrier →ₛₗ[πd] N.carrier)
    (hf : ∀ x, f (M.frobenius x) = N.frobenius (f x))
    (hi : Function.Injective fun x : Fin d → M.carrier =>
      ∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i)) (x : Fin d → M.carrier) :
    (∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i) : N.carrier) ∈
      laurentModelSubmodule N r (d * a) ↔ ∀ i, x i ∈ laurentModelSubmodule M r a := by
  let g := ModuleCat.restrictScalarsLinearMap (algebraMap 𝕜 K) (algebraMap 𝕜 K)
    (M₁ := M.carrier) (M₂ := N.carrier) f (pullbackPow (𝕜 := 𝕜) d).commutes
  have hg (x : (R).obj M.carrier) : g x = f x :=
    ModuleCat.restrictScalarsLinearMap_apply (algebraMap 𝕜 K) (algebraMap 𝕜 K) f
      (pullbackPow (𝕜 := 𝕜) d).commutes x
  let e (i : Fin d) := (Algebra.lsmul 𝕜 𝕜 ((R).obj N.carrier)
    (coordinate (0 : 𝕜) ^ i.val)).comp g
  let u (i : Fin d) := p ^ ((r : ℤ) * i.val)
  have he' (i : Fin d) : (orbitOp N r (d * a)).comp (e i) =
      (e i).comp (u i • orbitOp M r a) := by
    refine LinearMap.ext fun v ↦ ?_
    have heq : orbitOp N r (d * a) (g v) = g (orbitOp M r a v) := by
      rw [hg, hg]
      exact orbitOp_map_pullbackPow d M N r a f hf v
    unfold e u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Algebra.lsmul_apply, Algebra.lsmul_apply, LinearMap.smul_apply, Units.smul_def,
      Units.val_zpow_eq_zpow_val, map_smul g]
    have hi := orbitOp_coordinate_zpow_smul N r (d * a) i.val (g v)
    rw [zpow_natCast, heq] at hi
    rw [hi, smul_comm]
  have hs (y : Fin d → M.carrier) : (∑ i, e i (y i)) =
      (∑ i, coordinate (0 : 𝕜) ^ i.val • f (y i) : N.carrier) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold e
    erw [LinearMap.comp_apply, Algebra.lsmul_apply, hg]
    -- Restriction along the constant field leaves the germ action unchanged.
    rfl
  have hinj : Function.Injective fun y : Fin d → (R).obj M.carrier ↦ ∑ i, e i (y i) :=
    fun {y z} hy ↦ hi ((hs y).symm.trans (hy.trans (hs z)))
  have h := Module.End.sum_mem_locallyFiniteSubmodule_iff
    (fun i ↦ u i • orbitOp M r a) (orbitOp N r (d * a)) e he' hinj x
  simp only [Module.End.locallyFiniteSubmodule_unit_smul] at h
  erw [hs x] at h
  have hm {t : 𝕜ˣ} (X : FrobeniusModuleCat ((rescale t).toRingEquiv : K →+* K))
      (b : ℤ) (y : X.carrier) : y ∈ laurentModelSubmodule X r b ↔
        y ∈ (orbitOp X r b).locallyFiniteSubmodule :=
    (mem_laurentModelSubmodule_iff X r b y).trans
      (Module.End.mem_locallyFiniteSubmodule (orbitOp X r b) y).symm
  exact (hm N (d * a) _).trans (h.trans (forall_congr' fun i ↦ (hm M a (x i)).symm))

/-- The ramified field as the module obtained by restricting scalars along substitution. -/
noncomputable def ramifiedLinearEquivRestrictScalars :
    Ramified 𝕜 d ≃ₗ[K] ((ModuleCat.restrictScalars πd).obj (ModuleCat.of K K)) :=
  { (Ramified.ringEquivGerm 𝕜 d).toAddEquiv with
    map_smul' := by
      intro c y
      change Ramified.ringEquivGerm 𝕜 d (c • y) =
        pullbackPow d c * Ramified.ringEquivGerm 𝕜 d y
      rw [Algebra.smul_def, map_mul, Ramified.ringEquivGerm_algebraMap] }

variable [CompleteSpace 𝕜]

/-- Powers of the coordinate form a basis over the germ field in its `d`th power. -/
noncomputable def pullbackPowBasis :
    Basis (Fin d) K ((ModuleCat.restrictScalars πd).obj (ModuleCat.of K K)) :=
  (Ramified.basis 𝕜 d).map (ramifiedLinearEquivRestrictScalars d)

/-- The basis element indexed by `i` is the corresponding power of the coordinate. -/
theorem pullbackPowBasis_apply (i : Fin d) : (pullbackPowBasis (𝕜 := 𝕜) d i : K) =
    coordinate 0 ^ i.val := by
  rw [pullbackPowBasis, Basis.map_apply, Ramified.basis_apply]
  exact (map_pow (Ramified.ringEquivGerm 𝕜 d) _ _).trans
    (congrArg (· ^ i.val) (Ramified.ringEquivGerm_parameter 𝕜 d))

open ModuleCat.ExtendScalars

/-- The inverse coordinate map sums the monomials with the given coefficients. -/
theorem basisCoordinates_pullbackPowBasis_symm_apply (x : Fin d → M.carrier) :
    (basisCoordinates πd M.carrier (pullbackPowBasis d)).symm x =
      ∑ i, coordinate (0 : 𝕜) ^ i.val •
        oneTmul πd M.carrier (x i) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [basisCoordinates_symm_single, oneTmul_apply, ModuleCat.ExtendScalars.smul_one_tmul]
  exact congrArg (fun z : K ↦ z ⊗ₜ[K, πd] x i) (pullbackPowBasis_apply d i)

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
  have hf (x : M.carrier) : f (M.frobenius x) = N.frobenius (f x) := by
    unfold f
    erw [oneTmul_apply, oneTmul_apply]
    exact (extendScalars_frobenius_one_tmul _ (pullbackPow_comp_rescale d p hp) M x).symm
  have hi : Function.Injective fun x : Fin d → M.carrier =>
      ∑ i, coordinate (0 : 𝕜) ^ i.val • f (x i) := by
    intro x z he
    exact D.symm.injective ((basisCoordinates_pullbackPowBasis_symm_apply d M x).trans
      (he.trans (basisCoordinates_pullbackPowBasis_symm_apply d M z).symm))
  have h := sum_mem_laurentModelSubmodule_pullbackPow_iff d M N r a f hf hi (D y)
  have he : (∑ i, coordinate (0 : 𝕜) ^ i.val • f (D y i)) = y :=
    (basisCoordinates_pullbackPowBasis_symm_apply d M (D y)).symm.trans (D.symm_apply_apply y)
  erw [he] at h
  exact h

variable [HasEnoughRootsOfUnity 𝕜 (d : ℕ)]

/-- A vector invariant under the deck transformations comes from a unique vector
before ramification. -/
theorem isGaloisFixed_pullbackPow_iff (y : (ModuleCat.extendScalars πd).obj M.carrier) :
    IsGaloisFixed πd M.carrier y ↔ ∃! x : M.carrier, oneTmul πd M.carrier x = y :=
  isGaloisFixed_iff_existsUnique_oneTmul_eq _ _
    (Ramified.ringEquivGerm 𝕜 d) (Ramified.ringEquivGerm_algebraMap 𝕜 d) y

/-- The Galois-fixed part of the ramified model is the image of the original
model, with unique preimages. -/
theorem isGaloisFixed_and_mem_laurentModelSubmodule_pullbackPow_iff (hp : p ^ (d : ℕ) = q)
    (y : (ModuleCat.extendScalars πd).obj M.carrier) :
    (IsGaloisFixed πd M.carrier y ∧
      y ∈ laurentModelSubmodule ((extendScalars _ (pullbackPow_comp_rescale d p hp)).obj M)
        r (d * a)) ↔
      ∃! x : M.carrier, x ∈ laurentModelSubmodule M r a ∧ oneTmul πd M.carrier x = y := by
  rw [isGaloisFixed_pullbackPow_iff]
  constructor
  · rintro ⟨⟨x, rfl, hu⟩, hx⟩
    exact ⟨x, ⟨(oneTmul_mem_laurentModelSubmodule_pullbackPow_iff d M r a hp x).mp hx, rfl⟩,
      fun z hz ↦ hu z hz.2⟩
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    have hi : Function.Injective (oneTmul πd M.carrier) := by
      let : Algebra K K := (πd).toAlgebra
      exact oneTmul_injective (S := K) M.carrier
    exact ⟨⟨x, rfl, fun _ hz ↦ hi hz⟩,
      (oneTmul_mem_laurentModelSubmodule_pullbackPow_iff d M r a hp x).mpr hx⟩

end TauCeti.meromorphicGerms
