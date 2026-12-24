/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory

/-!
# Checks for linearized Frobenius modules

These examples test the conventions of `TauCeti.FrobeniusModuleCat` on small rings. A linearized
Frobenius module over `(S, σ)` is an `S`-module `M` with an isomorphism
`L : S ⊗_{S,σ} M ≅ M`, and its Frobenius is `F m = L (1 ⊗ m)`.

* The linearization and the Frobenius are different maps. The balancing relation
  `s σ(a) ⊗ m = s ⊗ a m` gives `L (s σ(a) ⊗ m) = L (s ⊗ a m)` and the semilinearity
  `F (a m) = σ(a) F m`. On the unit module over `𝔽₃[U]` with `σ(U) = U ^ 3`, this gives
  `L (1 ⊗ U) = U ^ 3`, while `L (U ⊗ 1) = U`.
* For `σ = id` on a field `K`, a linearized Frobenius module on a `K`-vector space `V` is the
  same datum as a `K`-linear automorphism of `V`: the Frobenius is `K`-linear and bijective, every
  such automorphism arises, and the module is recovered from its Frobenius. The tensor unit is `K`
  with the identity.
* Over `𝔽_p[U]` with `σ(U) = U ^ p`, the unit module `S` with Frobenius `σ` has an invertible
  linearization although `σ` is not surjective: `U` is not a `p`-th power.
* The zero semilinear map on a nonzero module does not have an invertible linearization, because
  the image of a Frobenius spans the module. On the zero module it does, and a linearized
  Frobenius module on the zero module is finite projective of rank zero.
* For the extension of degree `p` of `𝔽_p`, with the `p`-power map on the extension, the trace of
  `1` is `0`. The adjunction `restrictScalars ⊣ extendScalars` along the trace exists although the
  composite `M → L ⊗ M → M` with the unit of the opposite adjunction is zero, as it is for every
  separable extension whose degree is divisible by the characteristic.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

open CategoryTheory MonoidalCategory TensorProduct Polynomial
open TauCeti TauCeti.FrobeniusModuleCat

universe u

section Balancing

variable {S : Type u} [CommRing S] {σ : S →+* S} (M : FrobeniusModuleCat σ)

-- The balancing relation `s σ(a) ⊗ m = s ⊗ a m`, seen through the linearization.
example (s a : S) (m : M.carrier) :
    M.linearization.hom ((s * σ a) ⊗ₜ m) = M.linearization.hom (s ⊗ₜ (a • m)) := by
  rw [linearization_hom_tmul, linearization_hom_tmul, map_smulₛₗ, mul_smul]

-- Hence the Frobenius is `σ`-semilinear: `F (a m) = σ(a) F m`.
example (a : S) (m : M.carrier) : M.frobenius (a • m) = σ a • M.frobenius m :=
  map_smulₛₗ M.frobenius a m

end Balancing

section Cubing

-- On the unit module over `(𝔽₃[U], U ↦ U ^ 3)`, `L (1 ⊗ U) = F U = U ^ 3`.
-- The tensor is written with `𝔽₃[U]` in place of its restriction of scalars along `σ`, so
-- `linearization_hom_tmul` is applied by unification rather than rewritten.
example : (𝟙_ (FrobeniusModuleCat (frobenius (ZMod 3)[X] 3))).linearization.hom
    ((1 : (ZMod 3)[X]) ⊗ₜ (X : (ZMod 3)[X])) = (X ^ 3 : (ZMod 3)[X]) :=
  (linearization_hom_tmul _ _ _).trans <| by
    rw [one_smul, tensorUnit_frobenius_apply, frobenius_def]

-- On the same module, `L (U ⊗ 1) = U • F 1 = U`: the linearization is not the Frobenius.
example : (𝟙_ (FrobeniusModuleCat (frobenius (ZMod 3)[X] 3))).linearization.hom
    ((X : (ZMod 3)[X]) ⊗ₜ (1 : (ZMod 3)[X])) = (X : (ZMod 3)[X]) :=
  (linearization_hom_tmul _ _ _).trans <| by
    rw [tensorUnit_frobenius_apply, map_one]
    exact mul_one X

end Cubing

section Identity

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type u} [Field K]

-- For `σ = id`, the Frobenius is `K`-linear ...
example (M : FrobeniusModuleCat (RingEquiv.refl K : K →+* K)) (a : K) (m : M.carrier) :
    M.frobenius (a • m) = a • M.frobenius m := by
  rw [map_smulₛₗ, RingHom.coe_coe, RingEquiv.refl_apply]

-- ... and bijective, so it is a linear automorphism.
example (M : FrobeniusModuleCat (RingEquiv.refl K : K →+* K)) : Function.Bijective M.frobenius :=
  M.frobenius_bijective

-- Every semilinear automorphism over the identity, that is every linear automorphism, is the
-- Frobenius of a linearized Frobenius module ...
example (V : ModuleCat.{u} K) (F : V ≃ₛₗ[(RingEquiv.refl K : K →+* K)] V) :
    (ofFrobenius V F.toLinearMap).frobeniusEquiv = F :=
  frobeniusEquiv_ofFrobenius V F

-- ... and a linearized Frobenius module is recovered from its Frobenius.
example (M : FrobeniusModuleCat (RingEquiv.refl K : K →+* K)) :
    ofFrobenius M.carrier M.frobenius = M :=
  ofFrobenius_frobenius M

-- The tensor unit is `K` with the identity operator.
example (r : K) : (𝟙_ (FrobeniusModuleCat (RingEquiv.refl K : K →+* K))).frobenius r = r :=
  tensorUnit_frobenius_apply r

end Identity

section Polynomial

variable (p : ℕ) [Fact p.Prime]

-- The unit module over `(𝔽_p[U], U ↦ U ^ p)` has invertible linearization ...
example : IsIso (𝟙_ (FrobeniusModuleCat (frobenius (ZMod p)[X] p))).linearization.hom :=
  inferInstance

-- ... but its Frobenius is not surjective: `U` is not in its image.
example (f : (ZMod p)[X]) :
    (𝟙_ (FrobeniusModuleCat (frobenius (ZMod p)[X] p))).frobenius f ≠ (X : (ZMod p)[X]) := by
  rw [tensorUnit_frobenius_apply, frobenius_def]
  intro hf
  have h := congrArg natDegree hf
  rw [natDegree_pow, natDegree_X] at h
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)

end Polynomial

section Zero

variable {S : Type u} [CommRing S] (σ : S →+* S)

-- The zero semilinear map on a nonzero module does not have an invertible linearization.
example (V : ModuleCat.{u} S) [Nontrivial V] :
    ¬ IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ V V).symm 0) := by
  intro _
  exact not_subsingleton V <| (frobenius_eq_zero_iff (ofFrobenius V (0 : V →ₛₗ[σ] V))).mp
    (frobenius_ofFrobenius V 0)

-- On the zero module, the zero semilinear map does have an invertible linearization.
example : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (ModuleCat.of S PUnit.{u + 1})
    (ModuleCat.of S PUnit.{u + 1})).symm 0) := by
  -- The extension of scalars of the zero module is the tensor product `S ⊗ 0`.
  have : Subsingleton ((ModuleCat.extendScalars σ).obj (ModuleCat.of S PUnit.{u + 1})) :=
    inferInstanceAs (Subsingleton (TensorProduct S _ PUnit))
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

-- A linearized Frobenius module on the zero module is finite projective of rank zero.
example [Nontrivial S] (M : FrobeniusModuleCat σ) [Subsingleton M.carrier] :
    isFiniteProjective σ M ∧ Module.finrank S M.carrier = 0 :=
  ⟨isFiniteProjective_iff.2 ⟨inferInstance, inferInstance⟩,
    Module.finrank_zero_of_subsingleton⟩

end Zero

section TraceZero

variable (p : ℕ) [Fact p.Prime]

-- The identity of `𝔽_p` is compatible with the `p`-power map of its extension of degree `p`.
example : (algebraMap (ZMod p) (GaloisField p p)).comp (RingEquiv.refl (ZMod p)) =
    (frobeniusEquiv (GaloisField p p) p : GaloisField p p →+* GaloisField p p).comp
      (algebraMap (ZMod p) (GaloisField p p)) :=
  Subsingleton.elim _ _

-- The trace of `1` is the degree `p`, which is `0` in `𝔽_p` ...
example : Algebra.trace (ZMod p) (GaloisField p p) 1 = 0 := by
  rw [← map_one (algebraMap (ZMod p) _), Algebra.trace_algebraMap,
    GaloisField.finrank p (Fact.out : p.Prime).ne_zero, nsmul_one, CharP.cast_eq_zero]

-- ... and the adjunction along the trace exists nevertheless.
noncomputable example (h : (algebraMap (ZMod p) (GaloisField p p)).comp (RingEquiv.refl (ZMod p)) =
    (frobeniusEquiv (GaloisField p p) p : GaloisField p p →+* GaloisField p p).comp
      (algebraMap (ZMod p) (GaloisField p p))) : restrictScalars _ h ⊣ extendScalars _ h :=
  restrictExtendScalarsTraceAdj h

-- When the characteristic divides the degree, `M → L ⊗ M → M` is zero.
example {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {σ : K ≃+* K} {τ : L ≃+* L}
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    [CharP K p] (hp : p ∣ Module.finrank K L) (M : FrobeniusModuleCat (σ : K →+* K)) :
    (extendRestrictScalarsAdj _ h).unit.app M ≫ (restrictExtendScalarsTraceAdj h).counit.app M =
      0 := by
  rw [extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsTraceAdj_counit_app]
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
  rw [nsmul_hom_f, zero_hom_f, ModuleCat.hom_nsmul, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul K, (CharP.cast_eq_zero_iff K p _).mpr hp, zero_smul]
  -- The zero morphism acts as zero by definition.
  rfl

end TraceZero
