/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.SignComponent

import TauCeti.Algebra.CharP.Two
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
`SignTwist D q σ (IrreducibleIntegrable D q λ)`, see `signTwistTensorEquiv`. In characteristic
different from two, the sum of the summands with sign `σ` is the sign component `M^σ`.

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

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`, and `q` is generic.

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
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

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
  exact ⟨σ, lam, hlam, ⟨(signTwistCongr σ g).trans (signTwistSignTwistEquiv D q σ M)⟩⟩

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
  have hlm : lam - mu = 0 := (zpow_pairing_eq_units_iff (D := D) hq).mp fun y => by
    have hsub : q ^ D.pairing (lam - mu) y = q ^ D.pairing lam y / q ^ D.pairing mu y := by
      rw [map_sub, LinearMap.sub_apply, zpow_sub₀ hq.ne_zero]
    refine ⟨σ (.ofAdd y) * τ (.ofAdd y), ?_⟩
    rw [hsub, div_eq_iff (zpow_ne_zero _ hq.ne_zero)]
    simpa [← mul_assoc, Int.cast_units_mul_self] using
      (congrArg (((σ (.ofAdd y) : ℤ) : K) * ·) (hk y)).symm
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
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  obtain ⟨σ, lam, hlam, ⟨g⟩⟩ := exists_nonempty_signTwist_linearEquiv hq h
  have g₀ := ((signTwistOneEquiv D q _).symm.trans (signTwistEquivOfCastEq
    (IrreducibleIntegrable D q lam) (σ := 1) (τ := σ) fun y => by simp)).trans g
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
