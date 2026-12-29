/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.SignComponent

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.FiniteWeights
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TorusEigenvalues

/-!
# Classification of finite-dimensional modules with diagonalizable torus

Let `U = QuantizedEnvelopingAlgebra D q` with `q` generic, and let `M` be a finite-dimensional
`U`-module on which every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ`. We prove that `M` is
semisimple, and that it is a finite direct sum of sign twists `k_σ ⊗ V(λ)` of the modules `V(λ)`,
with `λ` dominant and `σ` a character of `Y` with values in `{±1}`. The sign twist `k_σ ⊗ V(λ)` is
`SignTwist D q σ (IrreducibleIntegrable D q λ)`, see `signTwistTensorEquiv`. The sum of the summands
with sign `σ` is the sign component `M^σ`.

The modules `k_σ ⊗ V(λ)` and `k_τ ⊗ V(μ)` are isomorphic if and only if `λ = μ` and `σ` and `τ` have
the same values in the field. In characteristic different from two this means `σ = τ`. In
characteristic two all signs act as `1`, so the `V(λ)` alone are a complete list.

The Cartan datum is of any symmetrizable type, and the set of simple roots can be infinite. In
finite type every `V(λ)` is finite-dimensional (`finite_irreducibleIntegrable`), so every
`k_σ ⊗ V(λ)` with `λ` dominant occurs. In other types a finite-dimensional `M` involves only those
`λ` for which `V(λ)` is finite-dimensional.

For the proof, `M` is the sum of its sign components. The twist by `σ` makes `M^σ` a
finite-dimensional type-1 weight module. It has finitely many weights, so it lies in `O_int` and the
positive half acts locally finitely, and complete reducibility applies.

## Main definitions

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `signTwistCongr`, `signTwistSignTwistEquiv`, `signTwistOneEquiv`, `signTwistEquivOfCastEq`: the
  sign twist of an isomorphism, `k_σ ⊗ (k_σ ⊗ M) ≃ M`, `k_1 ⊗ M ≃ M`, and `k_σ ⊗ M ≃ k_τ ⊗ M` if
  `σ` and `τ` have the same values in the field.

## Main results

* `isSimpleModule_signTwist_iff`, `isSemisimpleModule_signTwist_iff`: the sign twist preserves
  simple and semisimple modules.
* `isSemisimpleModule_of_iSup_eigenspace_k_eq_top`: `M` is semisimple.
* `isSemisimpleModule_of_closure_simpleTorus_eq_top`: if the `dᵢhᵢ` generate `Y` and the
  characteristic is not two, then every finite-dimensional module is semisimple.
* `exists_linearEquiv_directSum_signTwist`: `M` is a finite direct sum of modules `k_σ ⊗ V(λ)`.
* `nonempty_signTwist_linearEquiv_signTwist_iff`: when two modules `k_σ ⊗ V(λ)` are isomorphic.
* `existsUnique_nonempty_signTwist_linearEquiv`: in characteristic different from two, if `M` is
  simple, then `M ≃ k_σ ⊗ V(λ)` for exactly one pair `(σ, λ)` with `λ` dominant.
* `existsUnique_nonempty_linearEquiv_of_two_eq_zero`: in characteristic two, if `M` is simple, then
  `M ≃ V(λ)` for exactly one dominant `λ`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Theorem 1.1 and Remark 2.2.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 5.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]

/-! ### Sign twists -/

section Twist

variable (σ : Multiplicative Y →* ℤˣ)

/-- The identity map from the sign twist of `M` to `M`, as a map that is semilinear for `τ_σ`. -/
private noncomputable def ofSignTwist :
    SignTwist D q σ M →ₛₗ[(signTwist D q σ).toRingEquiv.toRingHom] M where
  toFun := (toSignTwist D q σ M).symm
  map_add' := map_add _
  map_smul' u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    rw [smul_toSignTwist, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl

private theorem bijective_ofSignTwist :
    Function.Bijective (ofSignTwist (D := D) (q := q) (M := M) σ) :=
  (toSignTwist D q σ M).symm.bijective

/-- The sign twist of a module is simple if and only if the module is. -/
@[simp]
theorem isSimpleModule_signTwist_iff :
    IsSimpleModule (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) ↔
      IsSimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  have : RingHomSurjective (signTwist D q σ).toRingEquiv.toRingHom :=
    ⟨(signTwist D q σ).surjective⟩
  LinearMap.isSimpleModule_iff_of_bijective _ (bijective_ofSignTwist σ)

/-- The sign twist of a module is semisimple if and only if the module is. -/
@[simp]
theorem isSemisimpleModule_signTwist_iff :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) ↔
      IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  have : RingHomSurjective (signTwist D q σ).toRingEquiv.toRingHom :=
    ⟨(signTwist D q σ).surjective⟩
  LinearMap.isSemisimpleModule_iff_of_bijective _ (bijective_ofSignTwist σ)

instance [Module.Finite K M] : Module.Finite K (SignTwist D q σ M) :=
  .equiv (toSignTwist D q σ M)

/-- The sign twist of an isomorphism of modules. -/
noncomputable def signTwistCongr (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) :
    SignTwist D q σ M ≃ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q σ N where
  __ := ((toSignTwist D q σ M).symm.toAddEquiv.trans g.toAddEquiv).trans
    (toSignTwist D q σ N).toAddEquiv
  map_smul' u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    simp [smul_toSignTwist]

@[simp]
theorem signTwistCongr_toSignTwist (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    signTwistCongr σ g (toSignTwist D q σ M m) = toSignTwist D q σ N (g m) := by
  simp [signTwistCongr]

variable (D q M) in
/-- The sign twist is an involution: `k_σ ⊗ (k_σ ⊗ M) ≃ M`. -/
noncomputable def signTwistSignTwistEquiv :
    SignTwist D q σ (SignTwist D q σ M) ≃ₗ[QuantizedEnvelopingAlgebra D q] M where
  __ := ((toSignTwist D q σ (SignTwist D q σ M)).symm.trans (toSignTwist D q σ M).symm).toAddEquiv
  map_smul' u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ _).surjective m
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    simp [smul_toSignTwist]

@[simp]
theorem signTwistSignTwistEquiv_toSignTwist (m : M) :
    signTwistSignTwistEquiv D q M σ (toSignTwist D q σ _ (toSignTwist D q σ M m)) = m := by
  simp [signTwistSignTwistEquiv]

variable (D q M) in
/-- The twist by the trivial character is `M`. -/
noncomputable def signTwistOneEquiv :
    SignTwist D q 1 M ≃ₗ[QuantizedEnvelopingAlgebra D q] M where
  __ := (toSignTwist D q 1 M).symm.toAddEquiv
  map_smul' u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q 1 M).surjective m
    simp [smul_toSignTwist]

@[simp]
theorem signTwistOneEquiv_toSignTwist (m : M) :
    signTwistOneEquiv D q M (toSignTwist D q 1 M m) = m := by
  simp [signTwistOneEquiv]

variable {σ} {τ : Multiplicative Y →* ℤˣ}

variable (M) in
/-- The twists of `M` by two characters with the same values in the field are isomorphic. In
characteristic two this applies to all pairs of characters. -/
noncomputable def signTwistEquivOfCastEq
    (h : ∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) :
    SignTwist D q σ M ≃ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q τ M where
  __ := ((toSignTwist D q σ M).symm.trans (toSignTwist D q τ M)).toAddEquiv
  map_smul' u m := by
    have hστ : signTwist D q σ = signTwist D q τ :=
      AlgEquiv.coe_toAlgHom_injective <| hom_ext (by simp [h]) (by simp) (by simp [h])
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    simp [smul_toSignTwist, hστ]

@[simp]
theorem signTwistEquivOfCastEq_toSignTwist
    (h : ∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) (m : M) :
    signTwistEquivOfCastEq M h (toSignTwist D q σ M m) = toSignTwist D q τ M m := by
  simp [signTwistEquivOfCastEq]

end Twist

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-! ### The condition on the torus -/

/-- On a signed module every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ`. -/
theorem IsSignedWeightModule.iSup_eigenspace_k_eq_top {σ : Multiplicative Y →* ℤˣ}
    (hM : IsSignedWeightModule D q M σ) (y : Y) :
    ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤ :=
  top_le_iff.mp <| (isSignedWeightModule_iff.mp hM).ge.trans <| iSup_le fun lam _ hm =>
    Submodule.mem_iSup_of_mem (σ (.ofAdd y)) <| Submodule.mem_iSup_of_mem (D.pairing lam y) <|
      End.mem_eigenspace_iff.mpr (mem_signedWeightSpace.mp hm y)

/-- If `K_y` acts diagonalizably on `M` with eigenvalues in `±q^ℤ`, then also on every quotient of
`M`. -/
theorem iSup_eigenspace_k_eq_top_of_surjective {g : M →ₗ[QuantizedEnvelopingAlgebra D q] N}
    (hg : Function.Surjective g) {y : Y}
    (h : ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K N (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤ := by
  have hle : ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) ≤
        (⨆ (ε : ℤˣ) (n : ℤ), End.eigenspace (DistribSMul.toLinearMap K N (k D q y))
          (((ε : ℤ) : K) * q ^ n)).comap (g.restrictScalars K) :=
    iSup₂_le fun ε n m hm => Submodule.mem_iSup_of_mem ε <| Submodule.mem_iSup_of_mem n <|
      End.mem_eigenspace_iff.mpr <| by
        simpa using congrArg (g.restrictScalars K) (End.mem_eigenspace_iff.mp hm)
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨m, rfl⟩ := hg x
  exact hle (h ▸ Submodule.mem_top : m ∈ _)

/-! ### Complete reducibility -/

/-- A finite-dimensional signed module is semisimple, for `q` generic. -/
theorem IsSignedWeightModule.isSemisimpleModule_of_finite [Module.Finite K M]
    (hq : IsGenericQuantumParameter q) {σ : Multiplicative Y →* ℤˣ}
    (hM : IsSignedWeightModule D q M σ) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M := by
  have hσ := (isTypeOneWeightModule_signTwist_iff D q).mpr hM
  rw [← isSemisimpleModule_signTwist_iff σ]
  -- The twist has finitely many weights, so the positive half acts locally finitely.
  refine (hσ.inOint_of_finite_of_isGenericQuantumParameter
    hq).isIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite hq
      (hσ.isPositiveLocallyFinite fun mu => ?_)
  exact (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)).preimage
    ((add_right_injective mu).comp D.degreeWeight_injective).injOn

section Finite

variable [Module.Finite K M]

/-- **Complete reducibility of finite-dimensional modules**: for `q` generic, a finite-dimensional
module on which every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ` is semisimple. The Cartan
datum is of any symmetrizable type and the field of any characteristic. -/
theorem isSemisimpleModule_of_iSup_eigenspace_k_eq_top (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := signComponent D q M)
    (fun σ => ?_) ?_
  · have : Module.Finite K (signComponent D q M σ) :=
      inferInstanceAs (Module.Finite K ((signComponent D q M σ).restrictScalars K))
    exact isSignedWeightModule_signComponent.isSemisimpleModule_of_finite hq
  · rw [← Submodule.restrictScalars_eq_top_iff K, Submodule.restrictScalars_iSup]
    simpa only [restrictScalars_signComponent] using iSup_signedWeightSpace_eq_top hq h

/-- **If the `dᵢhᵢ` generate `Y`, every finite-dimensional module is semisimple**, for `q` generic
in characteristic different from two. This includes the simply connected data for which all `dᵢ`
are `1`. -/
theorem isSemisimpleModule_of_closure_simpleTorus_eq_top [NeZero (2 : K)]
    (hq : IsGenericQuantumParameter q)
    (hY : AddSubgroup.closure (Set.range D.simpleTorus) = ⊤) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  isSemisimpleModule_of_iSup_eigenspace_k_eq_top hq fun y =>
    iSup_eigenspace_k_eq_top_of_mem_closure_simpleTorus hq (hY ▸ AddSubgroup.mem_top y)

/-! ### The simple modules -/

/-- For generic `q`, a simple finite-dimensional module on which every `K_y` acts diagonalizably
with eigenvalues in `±q^ℤ` is isomorphic to `k_σ ⊗ V(λ)` for some `σ` and some dominant `λ`. -/
theorem exists_nonempty_signTwist_linearEquiv
    [IsSimpleModule (QuantizedEnvelopingAlgebra D q) M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ∃ (σ : Multiplicative Y →* ℤˣ) (lam : X), D.IsDominant lam ∧
      Nonempty (SignTwist D q σ (IrreducibleIntegrable D q lam)
        ≃ₗ[QuantizedEnvelopingAlgebra D q] M) := by
  have : Nontrivial M := IsSimpleModule.nontrivial (QuantizedEnvelopingAlgebra D q) M
  -- Some sign component is nonzero, so it is `M`.
  obtain ⟨σ, hσ⟩ : ∃ σ, signComponent D q M σ ≠ ⊥ := by
    by_contra! hbot
    refine bot_ne_top (α := Submodule K M) ?_
    rw [← iSup_signedWeightSpace_eq_top hq h]
    simp [← restrictScalars_signComponent, hbot]
  have hM := (isTypeOneWeightModule_signTwist_iff D q).mpr
    (signComponent_eq_top_iff.mp ((eq_bot_or_eq_top _).resolve_left hσ))
  have : IsSimpleModule (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) :=
    (isSimpleModule_signTwist_iff σ).mpr inferInstance
  obtain ⟨lam, ⟨hlam, ⟨g⟩⟩, -⟩ := (hM.inOint_of_finite_of_isGenericQuantumParameter
    hq).existsUnique_nonempty_linearEquiv_of_isSimpleModule hq
  exact ⟨σ, lam, hlam, ⟨(signTwistCongr σ g).trans (signTwistSignTwistEquiv D q M σ)⟩⟩

end Finite

/-- **When two modules `k_σ ⊗ V(λ)` are isomorphic**, for generic `q` and `λ` dominant: `k_σ ⊗ V(λ)`
and `k_τ ⊗ V(μ)` are isomorphic if and only if `λ = μ` and `σ` and `τ` have the same values in the
field. In characteristic two the condition on the signs always holds. -/
theorem nonempty_signTwist_linearEquiv_signTwist_iff (hq : IsGenericQuantumParameter q)
    {σ τ : Multiplicative Y →* ℤˣ} {lam mu : X} (hlam : D.IsDominant lam) :
    Nonempty (SignTwist D q σ (IrreducibleIntegrable D q lam) ≃ₗ[QuantizedEnvelopingAlgebra D q]
      SignTwist D q τ (IrreducibleIntegrable D q mu)) ↔
        (∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) ∧ lam = mu := by
  refine ⟨fun ⟨g⟩ => ?_, by rintro ⟨h, rfl⟩; exact ⟨signTwistEquivOfCastEq _ h⟩⟩
  -- The image `m` of the highest vector of `V(λ)` is killed by every `Eᵢ`.
  obtain ⟨m, hm⟩ := (toSignTwist D q τ (IrreducibleIntegrable D q mu)).surjective
    (g (toSignTwist D q σ _ (highestVector D q lam)))
  have hm0 : m ≠ 0 := by
    rintro rfl
    refine highestVector_ne_zero (D := D) hq.ne_zero hlam ?_
    simpa using hm.symm
  have he (i : ι) : e D q i • m = 0 := by
    have h := congrArg (e D q i • ·) hm
    simp only [e_smul_toSignTwist, ← map_smul, e_smul_highestVector, smul_zero, map_zero] at h
    simpa [Int.cast_units_ne_zero] using h
  -- So `m` has weight `μ` in `V(μ)`; compare the actions of `K_y`.
  have hmmu : m ∈ weightSpace D q (IrreducibleIntegrable D q mu) mu :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr highestVector_mem_weightSpace
      ((IrreducibleIntegrable.forall_e_smul_eq_zero_iff hq).mp he)
  have hk (y : Y) : ((τ (.ofAdd y) : ℤ) : K) * q ^ D.pairing mu y =
      ((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y := by
    refine smul_left_injective K ((toSignTwist D q τ _).map_ne_zero_iff.mpr hm0) ?_
    calc _ = k D q y • toSignTwist D q τ _ m := by
          simp [mem_weightSpace.mp hmmu y, smul_smul]
      _ = _ := by
          rw [hm, ← g.map_smul, k_smul_toSignTwist, k_smul_highestVector, smul_smul, map_smul]
          exact (g.restrictScalars K).map_smul _ _
  have hlm : lam - mu = 0 := (zpow_pairing_eq_units_iff (D := D) hq).mp fun y =>
    ⟨σ (.ofAdd y) * τ (.ofAdd y), by
      rw [map_sub, LinearMap.sub_apply, zpow_sub₀ hq.ne_zero,
        div_eq_iff (zpow_ne_zero _ hq.ne_zero),
        Units.val_mul, Int.cast_mul, mul_assoc, hk, ← mul_assoc, Int.cast_units_mul_self, one_mul]⟩
  obtain rfl := sub_eq_zero.mp hlm
  exact ⟨fun y => (mul_right_cancel₀ (zpow_ne_zero _ hq.ne_zero) (hk y)).symm, rfl⟩

section Finite

variable [Module.Finite K M]

/-- **The simple modules in characteristic different from two**: for generic `q`, a simple
finite-dimensional module on which every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ` is
isomorphic to `k_σ ⊗ V(λ)` for exactly one pair `(σ, λ)` with `λ` dominant. -/
theorem existsUnique_nonempty_signTwist_linearEquiv [NeZero (2 : K)]
    [IsSimpleModule (QuantizedEnvelopingAlgebra D q) M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ∃! p : (Multiplicative Y →* ℤˣ) × X, D.IsDominant p.2 ∧
      Nonempty (SignTwist D q p.1 (IrreducibleIntegrable D q p.2)
        ≃ₗ[QuantizedEnvelopingAlgebra D q] M) := by
  obtain ⟨σ, lam, hlam, ⟨g⟩⟩ := exists_nonempty_signTwist_linearEquiv hq h
  refine ⟨(σ, lam), ⟨hlam, ⟨g⟩⟩, fun ⟨τ, mu⟩ ⟨hmu, ⟨g'⟩⟩ => ?_⟩
  obtain ⟨hs, rfl⟩ := (nonempty_signTwist_linearEquiv_signTwist_iff hq hmu).mp ⟨g'.trans g.symm⟩
  refine Prod.ext (MonoidHom.ext fun y => ?_) rfl
  exact (hq.units_mul_zpow_inj (m := 0) (n := 0).mp (by simpa using hs y.toAdd)).1

/-- **The simple modules in characteristic two**: for generic `q`, a simple finite-dimensional
module on which every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ = q^ℤ` is isomorphic to
`V(λ)` for exactly one dominant `λ`. -/
theorem existsUnique_nonempty_linearEquiv_of_two_eq_zero (h2 : (2 : K) = 0)
    [IsSimpleModule (QuantizedEnvelopingAlgebra D q) M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ∃! lam : X, D.IsDominant lam ∧
      Nonempty (IrreducibleIntegrable D q lam ≃ₗ[QuantizedEnvelopingAlgebra D q] M) := by
  have hcast (ε : ℤˣ) : ((ε : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simpa [neg_eq_iff_add_eq_zero, one_add_one_eq_two] using h2
  obtain ⟨σ, lam, hlam, ⟨g⟩⟩ := exists_nonempty_signTwist_linearEquiv hq h
  have g₀ := ((signTwistOneEquiv D q _).symm.trans (signTwistEquivOfCastEq
    (IrreducibleIntegrable D q lam) (σ := 1) (τ := σ) fun y => by simp [hcast])).trans g
  exact ⟨lam, ⟨hlam, ⟨g₀⟩⟩, fun mu ⟨hmu, ⟨g'⟩⟩ =>
    (IrreducibleIntegrable.nonempty_linearEquiv_iff hq hmu).mp ⟨g'.trans g₀.symm⟩⟩

/-- **Classification of finite-dimensional modules with diagonalizable torus**: for generic `q`, a
finite-dimensional module on which every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ` is a
finite direct sum of modules `k_σ ⊗ V(λ)` with `λ` dominant. -/
theorem exists_linearEquiv_directSum_signTwist (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ∃ (n : ℕ) (σ : Fin n → Multiplicative Y →* ℤˣ) (wt : Fin n → X), (∀ j, D.IsDominant (wt j)) ∧
      Nonempty (M ≃ₗ[QuantizedEnvelopingAlgebra D q]
        ⨁ j, SignTwist D q (σ j) (IrreducibleIntegrable D q (wt j))) := by
  have := isSemisimpleModule_of_iSup_eigenspace_k_eq_top hq h
  have : Module.Finite (QuantizedEnvelopingAlgebra D q) M := .of_restrictScalars_finite K _ M
  obtain ⟨n, S, g, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (QuantizedEnvelopingAlgebra D q) M
  have hex (j : Fin n) := by
    have : Module.Finite K (S j) :=
      inferInstanceAs (Module.Finite K ((S j).restrictScalars K))
    -- `S j` is a quotient of `M`.
    have hg : Function.Surjective (DFinsupp.lapply (R := QuantizedEnvelopingAlgebra D q) j ∘ₗ
        g.toLinearMap) := fun x => ⟨g.symm (DFinsupp.single j x), by simp⟩
    exact exists_nonempty_signTwist_linearEquiv (M := S j) hq fun y =>
      iSup_eigenspace_k_eq_top_of_surjective hg (h y)
  choose σ wt hwt e using hex
  exact ⟨n, σ, wt, hwt, ⟨g.trans (DFinsupp.mapRange.linearEquiv fun j => (e j).some.symm)⟩⟩

end Finite

end TauCeti.QuantizedEnvelopingAlgebra
