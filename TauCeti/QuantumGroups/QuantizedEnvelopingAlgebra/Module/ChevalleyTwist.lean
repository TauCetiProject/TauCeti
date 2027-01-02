/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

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
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwistTwistEquiv`: twisting twice gives back `M`.
* `LinearMap.chevalleyTwistMap`: the twist of a homomorphism.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.smul_chevalleyTwist`: `u` acts on the twist as `ω(u)` on `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist_mem_weightSpace_iff`: the weight space of
  weight `μ` of the twist is `M_(-μ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.span_singleton_chevalleyTwist_eq_top_iff`: a vector generates
  the twist exactly when it generates `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_chevalleyTwist_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_chevalleyTwist_iff`: the twist is a type-1
  weight module, or integrable, exactly when `M` is.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrableAlong_chevalleyTwist_iff`: the twist is integrable
  along a set of nodes exactly when `M` is.
* `TauCeti.QuantizedEnvelopingAlgebra.inOint_chevalleyTwist_iff`: the twist lies in `O_int` exactly
  when `M` is integrable and every vector of `M` is killed by all words of some length in the `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_of_forall_f_smul_eq_zero`: an element of
  the negative half acts on a vector killed by every `Fᵢ` by its augmentation.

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
  (M : Type*) [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

noncomputable instance : AddCommGroup (ChevalleyTwist D q M) := inferInstanceAs (AddCommGroup M)

noncomputable instance : Module (QuantizedEnvelopingAlgebra D q) (ChevalleyTwist D q M) :=
  Module.compHom M (chevalleyInvolution D q).toAlgHom.toRingHom

variable {D q}

/-- **Twisting twice** gives back the module `M`. -/
noncomputable def chevalleyTwistTwistEquiv :
    M ≃ₗ[QuantizedEnvelopingAlgebra D q] ChevalleyTwist D q (ChevalleyTwist D q M) :=
  (ModuleCat.restrictScalarsComp'App (chevalleyInvolution D q).toAlgHom.toRingHom
    (chevalleyInvolution D q).toAlgHom.toRingHom (RingHom.id _)
    (RingHom.ext fun u => (chevalleyInvolution_chevalleyInvolution (D := D) (q := q) u).symm)
    (ModuleCat.of (QuantizedEnvelopingAlgebra D q) M)).toLinearEquiv

variable {M} {N : Type*} [AddCommGroup N] [Module (QuantizedEnvelopingAlgebra D q) N]

/-- A homomorphism of `U`-modules is a homomorphism of the Chevalley twists. -/
noncomputable def _root_.LinearMap.chevalleyTwistMap
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) :
    ChevalleyTwist D q M →ₗ[QuantizedEnvelopingAlgebra D q] ChevalleyTwist D q N :=
  ModuleCat.restrictScalarsLinearMap (M₁ := ModuleCat.of (QuantizedEnvelopingAlgebra D q) M)
    (M₂ := ModuleCat.of (QuantizedEnvelopingAlgebra D q) N)
    (chevalleyInvolution D q).toAlgHom.toRingHom (chevalleyInvolution D q).toAlgHom.toRingHom g
    fun _ => rfl

variable [Module K M] [Module K N]

noncomputable instance : Module K (ChevalleyTwist D q M) := inferInstanceAs (Module K M)

variable (D q M) in
/-- The identity map from `M` to its Chevalley twist. -/
def chevalleyTwist : M ≃ₗ[K] ChevalleyTwist D q M := LinearEquiv.refl K M

/-- An element `u` acts on the Chevalley twist as its image under the Chevalley involution acts
on `M`. -/
@[simp]
theorem smul_chevalleyTwist (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    u • chevalleyTwist D q M m = chevalleyTwist D q M (chevalleyInvolution D q u • m) := (rfl)

@[simp]
theorem chevalleyTwist_symm_smul (u : QuantizedEnvelopingAlgebra D q) (x : ChevalleyTwist D q M) :
    (chevalleyTwist D q M).symm (u • x) =
      chevalleyInvolution D q u • (chevalleyTwist D q M).symm x := by
  rw [LinearEquiv.symm_apply_eq, ← smul_chevalleyTwist, LinearEquiv.apply_symm_apply]

@[simp]
theorem chevalleyTwistTwistEquiv_apply (m : M) :
    chevalleyTwistTwistEquiv M m = chevalleyTwist D q _ (chevalleyTwist D q M m) :=
  (CategoryTheory.Iso.toLinearEquiv_apply _ _).trans
    (ModuleCat.restrictScalarsComp'App_hom_apply _ _ _ _ _ _)

@[simp]
theorem chevalleyTwistTwistEquiv_symm_apply (x : ChevalleyTwist D q (ChevalleyTwist D q M)) :
    (chevalleyTwistTwistEquiv M).symm x =
      (chevalleyTwist D q M).symm ((chevalleyTwist D q _).symm x) := by
  rw [LinearEquiv.symm_apply_eq, chevalleyTwistTwistEquiv_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

@[simp]
theorem _root_.LinearMap.chevalleyTwistMap_chevalleyTwist
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    g.chevalleyTwistMap (chevalleyTwist D q M m) = chevalleyTwist D q N (g m) :=
  ModuleCat.restrictScalarsLinearMap_apply _ _ _ _ _

/-- A vector generates the Chevalley twist of `M` exactly when it generates `M`. -/
@[simp]
theorem span_singleton_chevalleyTwist_eq_top_iff {m : M} :
    Submodule.span (QuantizedEnvelopingAlgebra D q) {chevalleyTwist D q M m} = ⊤ ↔
      Submodule.span (QuantizedEnvelopingAlgebra D q) {m} = ⊤ := by
  rw [Submodule.span_singleton_eq_top_iff, Submodule.span_singleton_eq_top_iff,
    (chevalleyTwist D q M).surjective.forall]
  refine forall_congr' fun n => ?_
  rw [(chevalleyInvolution D q).surjective.exists]
  simp

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

instance : IsScalarTower K (QuantizedEnvelopingAlgebra D q) (ChevalleyTwist D q M) :=
  (chevalleyInvolution D q).toAlgHom.isScalarTower_compHom (M := M)

/-- An element `z⁻` of the negative half acts on a vector killed by every `Fᵢ` by the scalar
`ε(z)`, the augmentation of `z`. -/
theorem negativeHalf_smul_of_forall_f_smul_eq_zero {m : M} (hm : ∀ i, f D q i • m = 0)
    (z : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    negativeHalf D q z • m = halfAugmentation _ _ z • m := by
  have h := positiveHalf_smul_of_forall_e_smul_eq_zero (m := chevalleyTwist D q M m)
    (fun i => by rw [smul_chevalleyTwist, chevalleyInvolution_e, hm, map_zero]) z
  rwa [smul_chevalleyTwist, chevalleyInvolution_positiveHalf, ← map_smul,
    (chevalleyTwist D q M).injective.eq_iff] at h

/-- A vector has weight `μ` in the Chevalley twist exactly when it has weight `-μ` in `M`. -/
@[simp high]
theorem chevalleyTwist_mem_weightSpace_iff {mu : X} {m : M} :
    chevalleyTwist D q M m ∈ weightSpace D q (ChevalleyTwist D q M) mu ↔
      m ∈ weightSpace D q M (-mu) := by
  simp only [mem_weightSpace, smul_chevalleyTwist, chevalleyInvolution_k, ← LinearEquiv.map_smul,
    (chevalleyTwist D q M).injective.eq_iff]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · simpa using h (-y)
  · simpa using h (-y)

/-- `μ` is not a weight of the Chevalley twist exactly when `-μ` is not a weight of `M`. -/
@[simp]
theorem weightSpace_chevalleyTwist_eq_bot_iff {mu : X} :
    weightSpace D q (ChevalleyTwist D q M) mu = ⊥ ↔ weightSpace D q M (-mu) = ⊥ := by
  simp only [Submodule.eq_bot_iff, (chevalleyTwist D q M).surjective.forall,
    chevalleyTwist_mem_weightSpace_iff, EmbeddingLike.map_eq_zero_iff]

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

/-- The Chevalley twist of a module integrable along `S` is integrable along `S`. -/
theorem IsIntegrableAlong.chevalleyTwist {S : Set ι} (hM : IsIntegrableAlong D q M S) :
    IsIntegrableAlong D q (ChevalleyTwist D q M) S := by
  set t := QuantizedEnvelopingAlgebra.chevalleyTwist D q M
  refine .mk hM.isTypeOneWeightModule.chevalleyTwist (fun i hi m => ?_) fun i hi m => ?_
  · obtain ⟨m, rfl⟩ := t.surjective m
    obtain ⟨n, hn⟩ := hM.exists_pow_f_smul_eq_zero hi m
    exact ⟨n, by rw [smul_chevalleyTwist, map_pow, chevalleyInvolution_e, hn, map_zero]⟩
  · obtain ⟨m, rfl⟩ := t.surjective m
    obtain ⟨n, hn⟩ := hM.exists_pow_e_smul_eq_zero hi m
    exact ⟨n, by rw [smul_chevalleyTwist, map_pow, chevalleyInvolution_f, hn, map_zero]⟩

/-- The Chevalley twist of `M` is integrable along `S` exactly when `M` is. -/
@[simp]
theorem isIntegrableAlong_chevalleyTwist_iff {S : Set ι} :
    IsIntegrableAlong D q (ChevalleyTwist D q M) S ↔ IsIntegrableAlong D q M S :=
  ⟨fun h => h.chevalleyTwist.of_surjective (chevalleyTwistTwistEquiv M).symm.toLinearMap
    (chevalleyTwistTwistEquiv M).symm.surjective, .chevalleyTwist⟩

/-- The Chevalley twist of an integrable module is integrable. -/
theorem IsIntegrable.chevalleyTwist (hM : IsIntegrable D q M) :
    IsIntegrable D q (ChevalleyTwist D q M) :=
  isIntegrableAlong_univ.mp (isIntegrableAlong_univ.mpr hM).chevalleyTwist

/-- The Chevalley twist of `M` is integrable exactly when `M` is. -/
@[simp]
theorem isIntegrable_chevalleyTwist_iff :
    IsIntegrable D q (ChevalleyTwist D q M) ↔ IsIntegrable D q M := by
  rw [← isIntegrableAlong_univ, isIntegrableAlong_chevalleyTwist_iff, isIntegrableAlong_univ]

/-- The Chevalley twist of `M` lies in `O_int` exactly when `M` is integrable and every vector of
`M` is killed by all words of some length in the `Fᵢ`. -/
theorem inOint_chevalleyTwist_iff :
    InOint D q (ChevalleyTwist D q M) ↔ IsIntegrable D q M ∧
      ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (f D q)).prod • m = 0 := by
  rw [inOint_iff, isIntegrable_chevalleyTwist_iff, (chevalleyTwist D q M).surjective.forall]
  simp only [smul_chevalleyTwist, map_list_prod, List.map_map, Function.comp_def,
    chevalleyInvolution_e, EmbeddingLike.map_eq_zero_iff]

end TauCeti.QuantizedEnvelopingAlgebra
