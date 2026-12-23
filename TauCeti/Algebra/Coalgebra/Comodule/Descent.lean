/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Descending a coaction through a coalgebra inclusion

A linear factorization of a coaction through a coalgebra map satisfies the counit law, and its
coassociativity equation holds after tensoring the coalgebra factors with that map. It is
therefore a coaction when the map is injective and the relevant tensor maps remain injective;
without injectivity, coassociativity can still be recovered at a later stage of a directed
colimit (see `TauCeti.Algebra.Coalgebra.Comodule.DirectLimit`).

Over a field, a comodule descends uniquely through a coalgebra inclusion exactly when its
coaction lands in the image of the smaller coefficient coalgebra. This gives the extension
criterion for rational representations whose coefficients lie in a coordinate subbialgebra.
Over an arbitrary commutative semiring, a comodule `M` whose coaction lands in the image of
`M ⊗ f`, for a coalgebra map `f` such that `M ⊗ f ⊗ f` is injective, descends along `f`
(`CoalgHom.exists_corestrict_eq_of_map_injective`).

The construction uses `LinearMap.codRestrictOfInjective` and the existing comodule
corestriction. See Sweedler, *Hopf Algebras*, Chapter 2, for coalgebra corestriction.
-/

public section

open scoped TensorProduct

open TauCeti TauCeti.Comodule

variable {R C D M : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [AddCommMonoid M] [Module R M] [Comodule R D M]

namespace CoalgHom

/-- For a linear factorization `ρ` of a coaction through a coalgebra map `f`, the two sides of
the coassociativity equation for `ρ` agree after tensoring the coalgebra factors with `f`. -/
theorem lTensor_map_comp_coassoc_of_factor (f : C →ₗc[R] D) (ρ : M →ₗ[R] M ⊗[R] C)
    (hρ : f.toLinearMap.lTensor M ∘ₗ ρ = coact (R := R) (C := D)) :
    (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
        (TensorProduct.assoc R M C C).toLinearMap ∘ₗ ρ.rTensor C ∘ₗ ρ =
      (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
        Coalgebra.comul.lTensor M ∘ₗ ρ := by
  ext m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hm : f.toLinearMap.lTensor M (ρ m) = coact (R := R) (C := D) m := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hρ m
  rw [LinearMap.lTensor_def, ← LinearMap.assoc_rTensor_lTensor_comp f.toLinearMap f.toLinearMap ρ,
    hρ, ← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply,
    f.map_comp_comul, LinearMap.lTensor_comp_apply, hm, coassoc_apply]

/-- A linear factorization of a coaction through a coalgebra map satisfies the counit law. -/
theorem lTensor_counit_comp_of_factor (f : C →ₗc[R] D) (ρ : M →ₗ[R] M ⊗[R] C)
    (hρ : f.toLinearMap.lTensor M ∘ₗ ρ = coact (R := R) (C := D)) :
    Coalgebra.counit.lTensor M ∘ₗ ρ = (TensorProduct.mk R M R).flip 1 := by
  have h := Comodule.lTensor_counit_comp_coact (R := R) (C := D) (M := M)
  rw [← hρ, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, f.counit_comp] at h
  exact h

/-- A linear factorization of a coaction through a coalgebra map is a coaction if
tensoring twice with that map is injective. -/
@[implicit_reducible]
def comoduleOfFactor (f : C →ₗc[R] D) (ρ : M →ₗ[R] M ⊗[R] C)
    (hi : Function.Injective
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (TensorProduct.map f.toLinearMap f.toLinearMap)))
    (hρ : f.toLinearMap.lTensor M ∘ₗ ρ = coact (R := R) (C := D)) :
    Comodule R C M where
  coact := ρ
  coassoc := by
    ext m
    exact hi (LinearMap.congr_fun (lTensor_map_comp_coassoc_of_factor f ρ hρ) m)
  lTensor_counit_comp_coact := lTensor_counit_comp_of_factor f ρ hρ

/-- The descended coaction is the specified linear factorization. -/
@[simp]
theorem comoduleOfFactor_coact (f : C →ₗc[R] D) (ρ : M →ₗ[R] M ⊗[R] C)
    (hi : Function.Injective
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (TensorProduct.map f.toLinearMap f.toLinearMap)))
    (hρ : f.toLinearMap.lTensor M ∘ₗ ρ = coact (R := R) (C := D)) :
    (comoduleOfFactor f ρ hi hρ).coact = ρ := (rfl)

/-- Over a flat module, a coaction descends through an injective coalgebra map in at most one
way. -/
theorem comoduleFactor_unique [Module.Flat R M] (f : C →ₗc[R] D) (hf : Function.Injective f)
    {σ τ : Comodule R C M}
    (hσ : f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := R) (C := D))
    (hτ : f.toLinearMap.lTensor M ∘ₗ τ.coact = coact (R := R) (C := D)) :
    σ = τ := by
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := M) f.toLinearMap hf
  apply Comodule.ext
  ext m
  apply hi
  exact (LinearMap.congr_fun hσ m).trans (LinearMap.congr_fun hτ m).symm

/-- A coaction factoring through a coalgebra map corestricts to the original
comodule structure. The tensor map in corestriction is `f.toLinearMap.lTensor M`. -/
theorem corestrict_eq_of_factor (f : C →ₗc[R] D) (σ : Comodule R C M)
    (hσ : f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := R) (C := D)) :
    (letI := σ; Corestrict f) = (inferInstance : Comodule R D M) := by
  apply Comodule.ext
  rw [corestrict_coact, corestrictCoact_eq_lTensor]
  exact hσ

/-- If `M ⊗ f ⊗ f` is injective for a coalgebra map `f`, then so is `M ⊗ f`. -/
theorem lTensor_injective_of_map_injective {M : Type*} [AddCommMonoid M] [Module R M]
    (f : C →ₗc[R] D) (hi : Function.Injective
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (TensorProduct.map f.toLinearMap f.toLinearMap))) :
    Function.Injective (f.toLinearMap.lTensor M) := by
  -- The comultiplication of `C` has a linear retraction, given by the counit.
  have hr : Function.LeftInverse
      ((TensorProduct.lid R C).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).rTensor C)
      (Coalgebra.comul (R := R) (A := C)) := fun c ↦ by simp
  have hc := (TensorProduct.leftInverse_map (f := (.id : M →ₗ[R] M)) (g := .id)
    (fun _ ↦ rfl) hr).injective
  have h : ⇑(TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (TensorProduct.map f.toLinearMap f.toLinearMap)) ∘
        TensorProduct.map (LinearMap.id : M →ₗ[R] M) (Coalgebra.comul (R := R) (A := C)) =
      TensorProduct.map (LinearMap.id : M →ₗ[R] M) (Coalgebra.comul (R := R) (A := D)) ∘
        f.toLinearMap.lTensor M := by
    rw [← LinearMap.coe_comp, ← LinearMap.coe_comp, ← TensorProduct.map_comp, f.map_comp_comul,
      LinearMap.lTensor_def, ← TensorProduct.map_comp]
  exact .of_comp (h ▸ hi.comp hc)

/-- Let `f : C → D` be a coalgebra map such that `M ⊗ f ⊗ f` is injective. A `D`-comodule `M` whose
coaction takes values in `M ⊗ f(C)` is the corestriction of a `C`-comodule. -/
theorem exists_corestrict_eq_of_map_injective (f : C →ₗc[R] D)
    (hi : Function.Injective (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
      (TensorProduct.map f.toLinearMap f.toLinearMap)))
    (h : ∀ m, coact (R := R) (C := D) m ∈ LinearMap.range (f.toLinearMap.lTensor M)) :
    ∃ σ : Comodule R C M, (letI := σ; Corestrict f) = (inferInstance : Comodule R D M) :=
  have hρ := LinearMap.codRestrictOfInjective_comp (coact (R := R) (C := D) (M := M))
    (f.toLinearMap.lTensor M) (f.lTensor_injective_of_map_injective hi) h
  ⟨comoduleOfFactor f _ hi hρ, corestrict_eq_of_factor f _ hρ⟩

/-- Over flat modules, a coaction descends uniquely through a coalgebra inclusion
exactly when it takes values in the tensor product with that coalgebra.
In particular, no finiteness assumptions are needed over a field. -/
theorem existsUnique_comoduleFactor_iff [Module.Flat R M] [Module.Flat R C]
    [Module.Flat R D] (f : C →ₗc[R] D) (hf : Function.Injective f) :
    (∃! σ : Comodule R C M,
      f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := R) (C := D)) ↔
      ∀ m, coact (R := R) (C := D) m ∈ LinearMap.range (f.toLinearMap.lTensor M) := by
  constructor
  · rintro ⟨σ, hσ, _⟩ m
    exact ⟨σ.coact m, LinearMap.congr_fun hσ m⟩
  · intro h
    have hi₂ := TensorProduct.map_injective_of_flat_flat _ _ hf hf
    obtain ⟨σ, hσ⟩ := f.exists_corestrict_eq_of_map_injective
      (Module.Flat.lTensor_preserves_injective_linearMap (M := M) _ hi₂) h
    have hρ : f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := R) (C := D) := by
      rw [← corestrictCoact_eq_lTensor, ← corestrict_coact, hσ]
    exact ⟨σ, hρ, fun τ hτ ↦ comoduleFactor_unique f hf hτ hρ⟩

end CoalgHom
