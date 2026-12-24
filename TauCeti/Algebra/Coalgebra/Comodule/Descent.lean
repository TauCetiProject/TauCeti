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

Descent passes to subobjects: over a field, a subcomodule of a comodule that descends through an
injective coalgebra map `f : C → D` descends too
(`CoalgHom.existsUnique_comoduleFactor_of_injective`), and a comodule embedded in the regular
comodule `D` descends exactly when its image lies in `f(C)`
(`CoalgHom.existsUnique_comoduleFactor_iff_forall_apply_mem_range`). For the coordinate rings of
an affine group scheme and of an affine monoid scheme in which it is dense, the second statement
says that a subrepresentation of the regular representation of the group extends to the monoid
exactly when it consists of functions that extend to the monoid.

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

/-- Let `f : C → D` be a coalgebra map and `φ : N → M` a morphism of `D`-comodules with a linear
retraction. If the coaction of `φ n` takes its value in `M ⊗ f(C)`, then the coaction of `n` takes
its value in `N ⊗ f(C)`. -/
theorem coact_mem_range_lTensor_of_leftInverse {N : Type*} [AddCommMonoid N] [Module R N]
    [Comodule R D N] (f : C →ₗc[R] D) (φ : Comodule.Hom R D N M) {r : M →ₗ[R] N}
    (hr : Function.LeftInverse r φ) {n : N}
    (h : coact (R := R) (C := D) (φ n) ∈ LinearMap.range (f.toLinearMap.lTensor M)) :
    coact (R := R) (C := D) n ∈ LinearMap.range (f.toLinearMap.lTensor N) := by
  obtain ⟨y, hy⟩ := h
  have hrφ : r ∘ₗ φ.toLinearMap = LinearMap.id := LinearMap.ext hr
  refine ⟨r.rTensor C y, ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, hy, ← φ.map_coact_apply, ← LinearMap.rTensor_def,
    ← LinearMap.rTensor_comp_apply, hrφ, LinearMap.rTensor_id_apply]

/-- The comultiplication of an element in the image of a coalgebra map `f : C → D` lies in
`D ⊗ f(C)`. -/
theorem comul_apply_mem_range_lTensor (f : C →ₗc[R] D) (c : C) :
    Coalgebra.comul (R := R) (f c) ∈ LinearMap.range (f.toLinearMap.lTensor D) :=
  ⟨f.toLinearMap.rTensor C (Coalgebra.comul c), by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
    exact LinearMap.congr_fun f.map_comp_comul c⟩

/-- Let `f : C → D` be a coalgebra map and `ψ : M → D` a morphism from a `D`-comodule to the
regular comodule. If the coaction of `m` takes its value in `M ⊗ f(C)`, then `ψ m` lies in
`f(C)`. -/
theorem apply_mem_range_of_coact_mem_range_lTensor (f : C →ₗc[R] D) (ψ : Comodule.Hom R D M D)
    {m : M} (h : coact (R := R) (C := D) m ∈ LinearMap.range (f.toLinearMap.lTensor M)) :
    ψ m ∈ LinearMap.range f.toLinearMap := by
  obtain ⟨y, hy⟩ := h
  -- Contract the first leg of the coaction of `m` with the counit of `D` after `ψ`.
  have hψ : ψ.toLinearMap.rTensor D (coact (R := R) (C := D) m) = Coalgebra.comul (ψ m) := by
    rw [LinearMap.rTensor_def, ψ.map_coact_apply, instSelf_coact]
  have hm : (Coalgebra.counit (R := R) ∘ₗ ψ.toLinearMap).rTensor D (coact (R := R) (C := D) m) =
      1 ⊗ₜ[R] ψ m := by
    rw [LinearMap.rTensor_comp_apply, hψ, Coalgebra.rTensor_counit_comul]
  refine ⟨TensorProduct.lid R C ((Coalgebra.counit (R := R) ∘ₗ ψ.toLinearMap).rTensor C y), ?_⟩
  rw [← hy, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply] at hm
  rw [← LinearMap.lid_lTensor_apply, hm, TensorProduct.lid_tmul, one_smul]

end CoalgHom

section Field

variable {k C D M N : Type*} [Field k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D]
  [AddCommGroup M] [Module k M] [Comodule k D M]
  [AddCommGroup N] [Module k N] [Comodule k D N]

/-- **Descent passes to subcomodules.** Over a field, let `f : C → D` be an injective coalgebra
map and `φ : N → M` an injective morphism of `D`-comodules. If the coaction of `M` descends to
`C`, then so does the coaction of `N`. -/
theorem CoalgHom.existsUnique_comoduleFactor_of_injective (f : C →ₗc[k] D)
    (hf : Function.Injective f) (φ : Comodule.Hom k D N M) (hφ : Function.Injective φ)
    (h : ∃! σ : Comodule k C M,
      f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := k) (C := D)) :
    ∃! σ : Comodule k C N, f.toLinearMap.lTensor N ∘ₗ σ.coact = coact (R := k) (C := D) := by
  rw [existsUnique_comoduleFactor_iff f hf] at h ⊢
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  exact fun n ↦ f.coact_mem_range_lTensor_of_leftInverse φ (LinearMap.congr_fun hr) (h (φ n))

/-- **Descent of a comodule embedded in the regular comodule.** Over a field, let `f : C → D` be
an injective coalgebra map and `ψ : M → D` an injective morphism from a `D`-comodule to the
regular comodule. The coaction of `M` descends to `C`, necessarily uniquely, exactly when the
image of `ψ` lies in `f(C)`. -/
theorem CoalgHom.existsUnique_comoduleFactor_iff_forall_apply_mem_range (f : C →ₗc[k] D)
    (hf : Function.Injective f) (ψ : Comodule.Hom k D M D) (hψ : Function.Injective ψ) :
    (∃! σ : Comodule k C M,
      f.toLinearMap.lTensor M ∘ₗ σ.coact = coact (R := k) (C := D)) ↔
      ∀ m, ψ m ∈ LinearMap.range f.toLinearMap := by
  rw [existsUnique_comoduleFactor_iff f hf]
  refine ⟨fun h m ↦ f.apply_mem_range_of_coact_mem_range_lTensor ψ (h m), fun h m ↦ ?_⟩
  obtain ⟨r, hr⟩ := ψ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hψ)
  obtain ⟨c, hc⟩ := h m
  refine f.coact_mem_range_lTensor_of_leftInverse ψ (LinearMap.congr_fun hr) ?_
  rw [instSelf_coact, ← hc]
  exact f.comul_apply_mem_range_lTensor c

end Field
