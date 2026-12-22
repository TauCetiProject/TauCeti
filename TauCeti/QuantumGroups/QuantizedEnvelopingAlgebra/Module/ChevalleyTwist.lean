/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.Algebra.Algebra.Tower

/-!
# The Chevalley twist of a module

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`. Its Chevalley twist is the same
vector space with `u ∈ U` acting as `ω(u)`, where `ω` is the Chevalley involution
(`chevalleyInvolution`), which exchanges `Eᵢ` with `Fᵢ` and `K_y` with `K_(-y)`. Twisting negates
weights and preserves integrability, so it turns a statement about the `Eᵢ` on all integrable
modules into the corresponding one about the `Fᵢ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.ChevalleyTwist D q M`: the twisted module.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist D q M`: the identity map from `M` to its twist.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwistMap`: the twist of a homomorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwistTwistEquiv`: twisting twice gives back `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.smul_chevalleyTwist`: `u` acts on the twist as `ω(u)` on `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist_mem_weightSpace_iff`: the weight space of
  weight `μ` of the twist is `M_(-μ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_chevalleyTwist_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_chevalleyTwist_iff`: the twist is a type-1
  weight module, or integrable, exactly when `M` is.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.4.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

/-- The module `M` with `U` acting through the Chevalley involution, which exchanges `Eᵢ` with `Fᵢ`
and `K_y` with `K_(-y)`. -/
@[expose] def ChevalleyTwist {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y]
    (_ : CartanDatum ι X Y) (_ : K) (M : Type*) : Type _ := M

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)
  (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]

noncomputable instance : AddCommGroup (ChevalleyTwist D q M) := inferInstanceAs (AddCommGroup M)

noncomputable instance : Module K (ChevalleyTwist D q M) := inferInstanceAs (Module K M)

noncomputable instance : Module (QuantizedEnvelopingAlgebra D q) (ChevalleyTwist D q M) :=
  Module.compHom M (chevalleyInvolution D q).toAlgHom.toRingHom

/-- The identity map from `M` to its Chevalley twist. -/
def chevalleyTwist : M ≃ₗ[K] ChevalleyTwist D q M := LinearEquiv.refl K M

variable {D q M}

/-- An element `u` acts on the Chevalley twist as its image under the Chevalley involution acts
on `M`. -/
@[simp]
theorem smul_chevalleyTwist (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    u • chevalleyTwist D q M m = chevalleyTwist D q M (chevalleyInvolution D q u • m) := (rfl)

@[simp]
theorem chevalleyTwist_symm_smul (u : QuantizedEnvelopingAlgebra D q) (x : ChevalleyTwist D q M) :
    (chevalleyTwist D q M).symm (u • x) =
      chevalleyInvolution D q u • (chevalleyTwist D q M).symm x := (rfl)

variable (M) in
/-- **Twisting twice** gives back the module `M`. -/
noncomputable def chevalleyTwistTwistEquiv :
    M ≃ₗ[QuantizedEnvelopingAlgebra D q] ChevalleyTwist D q (ChevalleyTwist D q M) where
  __ := (chevalleyTwist D q M).toAddEquiv.trans (chevalleyTwist D q _).toAddEquiv
  map_smul' u m := by simp

@[simp]
theorem chevalleyTwistTwistEquiv_apply (m : M) :
    chevalleyTwistTwistEquiv M m = chevalleyTwist D q _ (chevalleyTwist D q M m) := (rfl)

section Map

variable {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]

/-- A homomorphism of `U`-modules is a homomorphism of the Chevalley twists. -/
noncomputable def chevalleyTwistMap (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) :
    ChevalleyTwist D q M →ₗ[QuantizedEnvelopingAlgebra D q] ChevalleyTwist D q N where
  toFun m := chevalleyTwist D q N (g ((chevalleyTwist D q M).symm m))
  map_add' m n := by simp only [map_add]
  map_smul' u m := by
    rw [chevalleyTwist_symm_smul, map_smul, RingHom.id_apply, smul_chevalleyTwist]

@[simp]
theorem chevalleyTwistMap_chevalleyTwist (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    chevalleyTwistMap g (chevalleyTwist D q M m) = chevalleyTwist D q N (g m) := (rfl)

end Map

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

instance : IsScalarTower K (QuantizedEnvelopingAlgebra D q) (ChevalleyTwist D q M) :=
  (chevalleyInvolution D q).toAlgHom.isScalarTower_compHom (M := M)

/-- A vector has weight `μ` in the Chevalley twist exactly when it has weight `-μ` in `M`. -/
theorem chevalleyTwist_mem_weightSpace_iff {mu : X} {m : M} :
    chevalleyTwist D q M m ∈ weightSpace D q (ChevalleyTwist D q M) mu ↔
      m ∈ weightSpace D q M (-mu) := by
  simp only [mem_weightSpace, smul_chevalleyTwist, chevalleyInvolution_k, ← LinearEquiv.map_smul,
    (chevalleyTwist D q M).injective.eq_iff]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · simpa using h (-y)
  · simpa using h (-y)

/-- The Chevalley twist of a type-1 weight module is a type-1 weight module. -/
theorem IsTypeOneWeightModule.chevalleyTwist (hM : IsTypeOneWeightModule D q M) :
    IsTypeOneWeightModule D q (ChevalleyTwist D q M) := by
  set t := QuantizedEnvelopingAlgebra.chevalleyTwist D q M
  rw [isTypeOneWeightModule_iff, eq_top_iff, ← t.range, ← Submodule.map_top,
    ← isTypeOneWeightModule_iff.mp hM, Submodule.map_iSup]
  refine iSup_le fun lam => ?_
  rintro _ ⟨m, hm, rfl⟩
  refine Submodule.mem_iSup_of_mem (-lam) (chevalleyTwist_mem_weightSpace_iff.mpr ?_)
  rwa [neg_neg]

/-- The Chevalley twist of `M` is a type-1 weight module exactly when `M` is. -/
@[simp]
theorem isTypeOneWeightModule_chevalleyTwist_iff :
    IsTypeOneWeightModule D q (ChevalleyTwist D q M) ↔ IsTypeOneWeightModule D q M :=
  ⟨fun h => h.chevalleyTwist.of_surjective (chevalleyTwistTwistEquiv M).symm.toLinearMap
    (chevalleyTwistTwistEquiv M).symm.surjective, .chevalleyTwist⟩

/-- The Chevalley twist of an integrable module is integrable. -/
theorem IsIntegrable.chevalleyTwist (hM : IsIntegrable D q M) :
    IsIntegrable D q (ChevalleyTwist D q M) := by
  set t := QuantizedEnvelopingAlgebra.chevalleyTwist D q M
  refine .mk hM.isTypeOneWeightModule.chevalleyTwist (fun i m => ?_) fun i m => ?_
  · obtain ⟨m, rfl⟩ := t.surjective m
    obtain ⟨n, hn⟩ := hM.exists_pow_f_smul_eq_zero i m
    exact ⟨n, by rw [smul_chevalleyTwist, map_pow, chevalleyInvolution_e, hn, map_zero]⟩
  · obtain ⟨m, rfl⟩ := t.surjective m
    obtain ⟨n, hn⟩ := hM.exists_pow_e_smul_eq_zero i m
    exact ⟨n, by rw [smul_chevalleyTwist, map_pow, chevalleyInvolution_f, hn, map_zero]⟩

/-- The Chevalley twist of `M` is integrable exactly when `M` is. -/
@[simp]
theorem isIntegrable_chevalleyTwist_iff :
    IsIntegrable D q (ChevalleyTwist D q M) ↔ IsIntegrable D q M :=
  ⟨fun h => h.chevalleyTwist.of_surjective (chevalleyTwistTwistEquiv M).symm.toLinearMap
    (chevalleyTwistTwistEquiv M).symm.surjective, .chevalleyTwist⟩

end TauCeti.QuantizedEnvelopingAlgebra
