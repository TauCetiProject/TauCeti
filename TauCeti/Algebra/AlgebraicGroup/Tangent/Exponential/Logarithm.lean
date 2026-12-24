/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter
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
Every homomorphism of affine groups preserves locally unipotent points
(`BialgHom.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero`) and commutes with
logarithms through its differential.

## Main declarations

* `TauCeti.HopfAlgebra.logPoint`: the logarithm of a locally unipotent point, a tangent vector at
  the identity.
* `TauCeti.HopfAlgebra.leftInvariantDerivation_logPoint`: its left-invariant vector field is the
  logarithm of right translation by the point.
* `TauCeti.HopfAlgebra.expPoint_logPoint` and `TauCeti.HopfAlgebra.logPoint_expPoint`: the
  exponential and the logarithm are inverse to each other.
* `TauCeti.HopfAlgebra.logPoint_pow` and `TauCeti.HopfAlgebra.logPoint_inv`: the logarithms of
  powers and of the inverse.
* `TauCeti.HopfAlgebra.expPointEquiv`: the bijection between tangent vectors with locally
  nilpotent invariant vector field and locally unipotent points.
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
@[simp]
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
@[simp]
theorem expPoint_logPoint
    (h : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation (logPoint g hg))^[n] x = 0) :
    Bialgebra.expPoint (logPoint g hg) h = g.ofConv := by
  rw [Bialgebra.expPoint_def, Derivation.taylorExp_congr _ h
      (AlgHom.exists_iterate_locallyUnipotentLog_eq_zero _ hg)
      (leftInvariantDerivation_logPoint g hg),
    AlgHom.taylorExp_locallyUnipotentLog, counitAlgHom_comp_rightTranslationAlgHom]

/-- **The logarithm of the identity point is zero.** -/
@[simp]
theorem logPoint_one
    (h : ∀ x, ∃ n : ℕ,
      (((rightTranslationAlgHom (1 : WithConv (H →ₐ[R] R))).toLinearMap - 1) ^ n) x = 0) :
    logPoint 1 h = 0 := by
  rw [logPoint, AlgHom.locallyUnipotentLog_congr _ h (σ' := AlgHom.id R H)
    (fun _ ↦ ⟨1, by simp⟩) (map_one rightTranslationAlgHom), AlgHom.locallyUnipotentLog_id,
    map_zero]

end Log

section Exp

variable (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
  (hd : ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0)

/-- **The logarithm of the exponential.** The logarithm of the exponential of a tangent vector `d`
with locally nilpotent invariant vector field is `d`. -/
@[simp]
theorem logPoint_expPoint
    (h : ∀ x, ∃ n : ℕ,
      (((rightTranslationAlgHom (toConv (Bialgebra.expPoint d hd))).toLinearMap - 1) ^ n) x = 0) :
    logPoint (toConv (Bialgebra.expPoint d hd)) h = d := by
  apply Bialgebra.leftInvariantDerivation_injective
  rw [leftInvariantDerivation_logPoint, AlgHom.locallyUnipotentLog_congr _ h
      (Derivation.exists_pow_taylorExp_sub_one_apply_eq_zero _ hd)
      (rightTranslationAlgHom_toConv_expPoint d hd),
    Derivation.locallyUnipotentLog_taylorExp]

include hd in
/-- **A logarithm is determined by its exponential**: if `exp d = g`, then `log g = d`. -/
theorem logPoint_eq_of_toConv_expPoint_eq {g : WithConv (H →ₐ[R] R)}
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)
    (h : toConv (Bialgebra.expPoint d hd) = g) : logPoint g hg = d := by
  subst h
  exact logPoint_expPoint d hd hg

/-- **The exponential of a negated tangent vector** is the inverse point: `exp (-d) = (exp d)⁻¹`. -/
theorem toConv_expPoint_neg (hn : ∀ h, ∃ n, (Bialgebra.leftInvariantDerivation (-d))^[n] h = 0) :
    toConv (Bialgebra.expPoint (-d) hn) = (toConv (Bialgebra.expPoint d hd))⁻¹ := by
  have hneg : (-1 : R) • d = -d := neg_one_smul R d
  have h := Bialgebra.expPointAt_eq_toConv_expPoint d hd (-1)
  simp only [hneg] at h
  rw [eq_inv_iff_mul_eq_one, ← h, ← Bialgebra.expPointAt_one, ← Bialgebra.expPointAt_add,
    neg_add_cancel, Bialgebra.expPointAt_zero]

end Exp

section Power

variable (g : WithConv (H →ₐ[R] R))
  (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)

/-- **The logarithm of a power** of a locally unipotent point: `log (g ^ n) = n • log g`. -/
theorem logPoint_pow (n : ℕ)
    (h : ∀ x, ∃ m : ℕ, (((rightTranslationAlgHom (g ^ n)).toLinearMap - 1) ^ m) x = 0) :
    logPoint (g ^ n) h = n • logPoint g hg := by
  have hd := exists_iterate_leftInvariantDerivation_logPoint_eq_zero g hg
  have hn : ∀ x, ∃ m, (Bialgebra.leftInvariantDerivation (n • logPoint g hg))^[m] x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R]
    exact Bialgebra.exists_iterate_leftInvariantDerivation_smul_eq_zero hd (n : R)
  refine logPoint_eq_of_toConv_expPoint_eq _ hn h ?_
  rw [Bialgebra.toConv_expPoint_nsmul _ hd, expPoint_logPoint, toConv_ofConv]

/-- **The logarithm of the inverse** of a locally unipotent point: `log g⁻¹ = -log g`. -/
theorem logPoint_inv
    (h : ∀ x, ∃ m : ℕ, (((rightTranslationAlgHom g⁻¹).toLinearMap - 1) ^ m) x = 0) :
    logPoint g⁻¹ h = -logPoint g hg := by
  have hd := exists_iterate_leftInvariantDerivation_logPoint_eq_zero g hg
  have hn : ∀ x, ∃ m, (Bialgebra.leftInvariantDerivation (-logPoint g hg))^[m] x = 0 := by
    rw [← neg_one_smul R]
    exact Bialgebra.exists_iterate_leftInvariantDerivation_smul_eq_zero hd (-1)
  refine logPoint_eq_of_toConv_expPoint_eq _ hn h ?_
  rw [toConv_expPoint_neg _ hd, expPoint_logPoint, toConv_ofConv]

end Power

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
  [HopfAlgebra R K] [Algebra ℚ H] [Algebra ℚ K] (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R))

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
      (f.semiconj_rightTranslationAlgHom_mapDomain g) x,
    CoalgHomClass.counit_comp_apply]

end BialgHom
