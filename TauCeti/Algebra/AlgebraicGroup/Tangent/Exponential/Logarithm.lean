/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Basic
public import TauCeti.RingTheory.Derivation.UnipotentLog

/-!
# Logarithms of locally unipotent points

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, which
is also a `ℚ`-algebra. Call a point `g : H →ₐ[R] R` of `G` *locally unipotent* when its right
translation `ρ_g`, an algebra automorphism of `H`, is locally unipotent: every function is killed
by some power of `ρ_g - 1`.

The logarithm `log ρ_g` of the translation is then a locally nilpotent derivation of `H`. It
commutes with left translations, because `ρ_g` does, so it is the left-invariant vector field of
its value at the identity, the tangent vector

```text
log g = ε ∘ log ρ_g.
```

This is `TauCeti.HopfAlgebra.logPoint`. It is defined from the group alone, with no faithful
representation, and it is inverse to the exponential `TauCeti.Bialgebra.expPoint` of tangent
vectors with locally nilpotent invariant vector field: `exp (log g) = g` and `log (exp d) = d`.
Every homomorphism of affine groups preserves locally unipotent points and commutes with
logarithms through its differential.

## Main declarations

* `TauCeti.HopfAlgebra.logPoint`: the logarithm of a locally unipotent point, a tangent vector at
  the identity.
* `TauCeti.HopfAlgebra.leftInvariantDerivation_logPoint`: its left-invariant vector field is the
  logarithm of right translation by the point.
* `TauCeti.HopfAlgebra.expPoint_logPoint` and `TauCeti.HopfAlgebra.logPoint_expPoint`: the
  exponential and the logarithm are inverse to each other.
* `TauCeti.HopfAlgebra.rightTranslationAlgHom_toConv_expPoint`: right translation by an
  exponential point is the Taylor exponential of the invariant vector field.
* `TauCeti.HopfAlgebra.expPointEquiv`: the bijection between tangent vectors with locally
  nilpotent invariant vector field and locally unipotent points.
* `BialgHom.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero`: a homomorphism of
  affine groups carries locally unipotent points to locally unipotent points.
* `BialgHom.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective`: a point of a
  closed subgroup which is locally unipotent in the ambient group is locally unipotent in the
  subgroup.
* `BialgHom.derivationComp_logPoint`: the differential of a homomorphism carries the logarithm
  of a point to the logarithm of its image.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
-/

public section

open TensorProduct WithConv

namespace TauCeti.HopfAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [Algebra ℚ H]

section Log

variable (g : WithConv (H →ₐ[R] R))
  (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)

/-- **The logarithm of a locally unipotent point** `g` of an affine group: the tangent vector
`ε ∘ log ρ_g` at the identity, where `log ρ_g` is the logarithm of right translation by `g`. -/
noncomputable def logPoint : Derivation R H (Bialgebra.CounitAlgebra R H R) :=
  (Algebra.linearMap H (Bialgebra.CounitAlgebra R H R)).compDer
    ((rightTranslationAlgHom g).locallyUnipotentLog hg)

/-- The logarithm of a locally unipotent point is the value at the identity of the logarithm of
right translation by the point. -/
theorem algEquivSelf_logPoint_apply (x : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H R (logPoint g hg x) =
      Coalgebra.counit (R := R) ((rightTranslationAlgHom g).locallyUnipotentLog hg x) := by
  rw [logPoint, LinearMap.compDer_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    Bialgebra.CounitAlgebra.algEquivSelf_smul, map_one, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- **The invariant vector field of the logarithm of a point** is the logarithm of right
translation by the point. -/
theorem leftInvariantDerivation_logPoint :
    Bialgebra.leftInvariantDerivation (logPoint g hg) =
      (rightTranslationAlgHom g).locallyUnipotentLog hg := by
  refine (Bialgebra.eq_leftInvariantDerivation _ _
    (fun x ↦ (algEquivSelf_logPoint_apply g hg x).symm) fun x ↦ ?_).symm
  have h := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero H hg
  rw [AlgHom.locallyUnipotentLog_apply, AlgHom.toLinearMap_locallyUnipotentLog,
    ← LinearMap.locallyUnipotentLog_lTensor H _ hg h]
  exact Module.End.map_locallyUnipotentLog _ hg h (Coalgebra.comul (R := R))
    (comul_rightTranslationAlgHom g) x

/-- **The invariant vector field of the logarithm of a point is locally nilpotent.** -/
theorem exists_iterate_leftInvariantDerivation_logPoint_eq_zero (x : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation (logPoint g hg))^[n] x = 0 := by
  rw [leftInvariantDerivation_logPoint]
  exact AlgHom.exists_iterate_locallyUnipotentLog_eq_zero _ hg x

/-- **The exponential of the logarithm.** The exponential of the logarithm of a locally unipotent
point `g` is `g`. -/
theorem expPoint_logPoint
    (h : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (logPoint g hg))^[n] x = 0) :
    Bialgebra.expPoint (logPoint g hg) h = g.ofConv := by
  rw [Bialgebra.expPoint_def, Derivation.taylorExp_congr _ h
      (AlgHom.exists_iterate_locallyUnipotentLog_eq_zero _ hg)
      (leftInvariantDerivation_logPoint g hg),
    AlgHom.taylorExp_locallyUnipotentLog, counitAlgHom_comp_rightTranslationAlgHom]

end Log

section Exp

variable (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0)

/-- **Right translation by an exponential point** is the Taylor exponential of the invariant
vector field. -/
theorem rightTranslationAlgHom_toConv_expPoint :
    rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd)) =
      (Bialgebra.leftInvariantDerivation d).taylorExp hd :=
  AlgHom.ext fun x ↦ by
    rw [rightTranslationAlgHom_apply_eq_tensorComponent, ofConv_toConv,
      Bialgebra.taylorExp_leftInvariantDerivation_apply]

/-- **Exponential points are locally unipotent.** -/
theorem exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd))).toLinearMap - 1) ^ n)
      x = 0 := by
  rw [rightTranslationAlgHom_toConv_expPoint]
  exact Derivation.exists_pow_taylorExp_sub_one_apply_eq_zero _ hd x

/-- **The logarithm of the exponential.** The logarithm of the exponential of a tangent vector `d`
with locally nilpotent invariant vector field is `d`. -/
theorem logPoint_expPoint
    (h : ∀ x, ∃ n : ℕ,
      (((rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd))).toLinearMap - 1) ^ n) x = 0) :
    logPoint (toConv (Bialgebra.expPoint d hd)) h = d := by
  apply Bialgebra.leftInvariantDerivation_injective
  rw [leftInvariantDerivation_logPoint, AlgHom.locallyUnipotentLog_congr _ h
      (Derivation.exists_pow_taylorExp_sub_one_apply_eq_zero _ hd)
      (rightTranslationAlgHom_toConv_expPoint d hd),
    Derivation.locallyUnipotentLog_taylorExp]

end Exp

/-- **The exponential bijection.** The exponential is a bijection from the tangent vectors whose
left-invariant vector field is locally nilpotent to the locally unipotent points; its inverse is
the logarithm. -/
noncomputable def expPointEquiv :
    {d : Derivation R H (Bialgebra.CounitAlgebra R H R) //
        ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0} ≃
      {g : WithConv (H →ₐ[R] R) //
        ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0} where
  toFun d := ⟨toConv (Bialgebra.expPoint d.val d.property),
    exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero d.val d.property⟩
  invFun g := ⟨logPoint g.val g.property,
    exists_iterate_leftInvariantDerivation_logPoint_eq_zero g.val g.property⟩
  left_inv d := Subtype.ext (logPoint_expPoint d.val d.property _)
  right_inv g := Subtype.ext (congrArg toConv (expPoint_logPoint g.val g.property _))

/-- The exponential bijection sends a tangent vector to its exponential point. -/
@[simp]
theorem coe_expPointEquiv_apply
    (d : {d : Derivation R H (Bialgebra.CounitAlgebra R H R) //
      ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0}) :
    (expPointEquiv d : WithConv (H →ₐ[R] R)) = toConv (Bialgebra.expPoint d.val d.property) :=
  (rfl)

/-- The inverse of the exponential bijection sends a locally unipotent point to its logarithm. -/
@[simp]
theorem coe_expPointEquiv_symm_apply
    (g : {g : WithConv (H →ₐ[R] R) //
      ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0}) :
    (expPointEquiv.symm g : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      logPoint g.val g.property :=
  (rfl)

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [HopfAlgebra R H]
  [HopfAlgebra R K] (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R))

/-- **Homomorphisms preserve locally unipotent points.** If right translation by a point `g` is
locally unipotent, so is right translation by the image of `g` under a homomorphism of affine
groups, here a bialgebra homomorphism `f` of coordinate rings in the opposite direction. -/
theorem exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero
    (hg : ∀ y, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) y = 0) (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom (mapDomain f g)).toLinearMap - 1) ^ n) x = 0 := by
  -- The coaction `j = (id ⊗ f) ∘ Δ` of the source group on the target embeds `H` in `H ⊗ K` and
  -- intertwines translation by the image of `g` with `id ⊗ ρ_g`.
  let j : H →ₗ[R] H ⊗[R] K := f.toLinearMap.lTensor H ∘ₗ Coalgebra.comul
  have hj : Function.Semiconj j (rightTranslationAlgHom (mapDomain f g)).toLinearMap
      ((rightTranslationAlgHom g).toLinearMap.lTensor H) := fun y ↦ by
    have hf : f.toLinearMap ∘ₗ (rightTranslationAlgHom (mapDomain f g)).toLinearMap =
        (rightTranslationAlgHom g).toLinearMap ∘ₗ f.toLinearMap :=
      LinearMap.ext fun a ↦ AlgHom.congr_fun (f.comp_rightTranslationAlgHom g) a
    simp only [j, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [comul_rightTranslationAlgHom, ← LinearMap.lTensor_comp_apply, hf,
      LinearMap.lTensor_comp_apply]
  have hinj (y : H) (hy : j y = 0) : y = 0 := by
    have h := congrArg
      ((TensorProduct.rid R H).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).lTensor H) hy
    simp only [j, LinearMap.comp_apply] at h
    rwa [← LinearMap.lTensor_comp_apply, f.counit_comp, Coalgebra.lTensor_counit_comul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul, map_zero, map_zero] at h
  obtain ⟨n, hn⟩ := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero H hg (j x)
  exact ⟨n, hinj _ (by rw [Module.End.map_pow_sub_one_apply j hj, hn])⟩

/-- **Locally unipotent points of a closed subgroup.** Let `f` be a surjective bialgebra
homomorphism, the inclusion of a closed subgroup. A point of the subgroup whose image is locally
unipotent in the ambient group is locally unipotent in the subgroup. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective
    (hf : Function.Surjective f)
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (mapDomain f g)).toLinearMap - 1) ^ n) x = 0)
    (y : K) : ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) y = 0 := by
  obtain ⟨x, rfl⟩ := hf y
  have hsemi : Function.Semiconj f (rightTranslationAlgHom (mapDomain f g)).toLinearMap
      (rightTranslationAlgHom g).toLinearMap :=
    fun a ↦ AlgHom.congr_fun (f.comp_rightTranslationAlgHom g) a
  exact (hg x).imp fun n hn ↦ by
    rw [← Module.End.map_pow_sub_one_apply f hsemi, hn, map_zero]

variable [Algebra ℚ H] [Algebra ℚ K]

/-- **Naturality of the logarithm.** The differential of a homomorphism of affine groups carries
the logarithm of a locally unipotent point to the logarithm of its image: `df ∘ log = log ∘ f`. -/
theorem derivationComp_logPoint
    (hg : ∀ y, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) y = 0)
    (hgf : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (mapDomain f g)).toLinearMap - 1) ^ n) x = 0) :
    derivationComp f (logPoint g hg) = logPoint (mapDomain f g) hgf := by
  ext x
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
  rw [algEquivSelf_derivationComp_apply, algEquivSelf_logPoint_apply, algEquivSelf_logPoint_apply,
    BialgHom.coe_toAlgHom, ← AlgHom.map_locallyUnipotentLog _ hgf _ hg f
      (fun a ↦ AlgHom.congr_fun (f.comp_rightTranslationAlgHom g) a) x,
    CoalgHomClass.counit_comp_apply]

end BialgHom
