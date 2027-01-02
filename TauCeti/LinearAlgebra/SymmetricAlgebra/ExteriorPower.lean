/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.RingTheory.Flat.EquationalCriterion

/-!
# Functoriality of the tensor product of symmetric and exterior powers

A linear map `f : M → N` over a commutative ring induces a map `Sym M ⊗ ⋀ᵏ M → Sym N ⊗ ⋀ᵏ N`,
written `TensorProduct.map (SymmetricAlgebra.map R f).toLinearMap (exteriorPower.map k f)`. This
file proves that it is compatible with composition and describes its kernel when `f` is surjective.

## Main results

* `SymmetricAlgebra.tensorProduct_map_exteriorPower_map_comp_apply`: the map induced by a composite
  is the composite of the induced maps.
* `SymmetricAlgebra.ker_tensorProduct_map_exteriorPower_map_le_iff`: for `p` surjective, the kernel
  is the smallest submodule containing the `a ι(m) ⊗ w` with `p m = 0` and the `a ⊗ v₁ ∧ ⋯ ∧ vₖ`
  with `p vᵢ = 0` for some `i`.
* `SymmetricAlgebra.exists_comp_eq_and_tensorProduct_map_exteriorPower_map_eq_zero`: for a
  surjection `p` from a projective module onto a flat module, each element of the kernel is killed
  by the map induced by some endomorphism `h` with `p ∘ h = p`.
-/

public section

open scoped TensorProduct

namespace SymmetricAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The map `Sym M ⊗ ⋀ᵏ M → Sym P ⊗ ⋀ᵏ P` induced by a composite `g ∘ f` is the composite of the
maps induced by `f` and `g`. -/
theorem tensorProduct_map_exteriorPower_map_comp_apply {P : Type*} [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (k : ℕ) (x : SymmetricAlgebra R M ⊗[R] ⋀[R]^k M) :
    TensorProduct.map (map R (g ∘ₗ f)).toLinearMap (exteriorPower.map k (g ∘ₗ f)) x =
      TensorProduct.map (map R g).toLinearMap (exteriorPower.map k g)
        (TensorProduct.map (map R f).toLinearMap (exteriorPower.map k f) x) := by
  rw [TensorProduct.map_map, ← AlgHom.comp_toLinearMap, map_comp_map, exteriorPower.map_comp]

/-- **The kernel of the map of `Sym ⊗ ⋀ᵏ` induced by a surjection.** For a surjection `p : M → N`,
a submodule contains the kernel of `Sym M ⊗ ⋀ᵏ M → Sym N ⊗ ⋀ᵏ N` if and only if it contains the
`a ι(m) ⊗ w` with `p m = 0` and the `a ⊗ v₁ ∧ ⋯ ∧ vₖ` with `p vᵢ = 0` for some `i`. -/
theorem ker_tensorProduct_map_exteriorPower_map_le_iff {p : M →ₗ[R] N}
    (hp : Function.Surjective p) {k : ℕ} {Z : Submodule R (SymmetricAlgebra R M ⊗[R] ⋀[R]^k M)} :
    LinearMap.ker (TensorProduct.map (map R p).toLinearMap (exteriorPower.map k p)) ≤ Z ↔
      (∀ m, p m = 0 → ∀ a w, (a * ι R M m) ⊗ₜ w ∈ Z) ∧
        ∀ (v : Fin k → M) i, p (v i) = 0 → ∀ a, a ⊗ₜ exteriorPower.ιMulti R k v ∈ Z := by
  refine ⟨fun h ↦ ⟨fun m hm a w ↦ h (by simp [hm]), fun v i hi a ↦ h ?_⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rw [LinearMap.mem_ker, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti,
      AlternatingMap.map_coord_zero _ i hi, TensorProduct.tmul_zero]
  have hS : Function.Surjective (map R p).toLinearMap := by
    simpa using (map_surjective_iff R p).mpr hp
  rw [TensorProduct.map_ker (LinearMap.exact_subtype_ker_map _) hS
    (LinearMap.exact_subtype_ker_map _) (exteriorPower.map_surjective hp)]
  simp only [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.range_map_eq_span_tmul,
    sup_le_iff, Submodule.span_le]
  constructor
  · rintro _ ⟨a, ⟨w, hw⟩, rfl⟩
    rw [LinearMap.id_apply, Submodule.subtype_apply, SetLike.mem_coe]
    rw [TauCeti.exteriorPower.ker_map_of_surjective hp] at hw
    refine (Submodule.exteriorPowerFiltration_le_iff (P := Z.comap (TensorProduct.mk R _ _ a))).2
      (fun v t ht hv ↦ ?_) hw
    obtain ⟨i, hi⟩ := Finset.card_pos.1 ht
    rw [Submodule.mem_comap, TensorProduct.mk_apply]
    exact hr v i (LinearMap.mem_ker.1 (hv i hi)) a
  · rintro _ ⟨⟨s, hs⟩, w, rfl⟩
    simp only [LinearMap.id_apply, Submodule.subtype_apply, SetLike.mem_coe]
    replace hs : s ∈ Ideal.span (ι R M '' LinearMap.ker p) := by
      simpa [← ker_map_of_surjective p hp] using hs
    induction hs using Submodule.closure_induction with
    | zero => simp
    | add s t _ _ hs ht => simpa only [TensorProduct.add_tmul] using add_mem hs ht
    | smul_mem a _ h =>
      obtain ⟨m, hm, rfl⟩ := h
      simpa only [smul_eq_mul] using hl m (LinearMap.mem_ker.1 hm) a w

/-- **An equational criterion for `Sym ⊗ ⋀ᵏ`.** For a surjection `p : M → N` from a projective
module onto a flat module, each element of the kernel of `Sym M ⊗ ⋀ᵏ M → Sym N ⊗ ⋀ᵏ N` is killed by
the map induced by some endomorphism `h` of `M` with `p ∘ h = p`. For elements of `M` itself this is
`Module.Flat.exists_comp_eq_and_apply_eq_zero`. -/
theorem exists_comp_eq_and_tensorProduct_map_exteriorPower_map_eq_zero [Module.Projective R M]
    [Module.Flat R N] {p : M →ₗ[R] N} (hp : Function.Surjective p) {k : ℕ}
    {x : SymmetricAlgebra R M ⊗[R] ⋀[R]^k M}
    (hx : TensorProduct.map (map R p).toLinearMap (exteriorPower.map k p) x = 0) :
    ∃ h : M →ₗ[R] M, p ∘ₗ h = p ∧
      TensorProduct.map (map R h).toLinearMap (exteriorPower.map k h) x = 0 := by
  let T (h : M →ₗ[R] M) := TensorProduct.map (map R h).toLinearMap (exteriorPower.map k h)
  have hT (h g : M →ₗ[R] M) (y) : T (h ∘ₗ g) y = T h (T g y) :=
    tensorProduct_map_exteriorPower_map_comp_apply h g k y
  -- The elements that can still be killed after any endomorphism over `N` form a submodule: to kill
  -- a sum, first kill one term, then the image of the other.
  let Z : Submodule R (SymmetricAlgebra R M ⊗[R] ⋀[R]^k M) :=
    { carrier := {y | ∀ g, p ∘ₗ g = p → ∃ h, p ∘ₗ h = p ∧ T h (T g y) = 0}
      zero_mem' := fun g hg ↦ ⟨g, hg, by simp only [map_zero]⟩
      add_mem' := fun {y y'} hy hy' g hg ↦ by
        obtain ⟨h, hh, hy⟩ := hy g hg
        obtain ⟨h', hh', hy'⟩ := hy' (h ∘ₗ g) (by rw [← LinearMap.comp_assoc, hh, hg])
        refine ⟨h' ∘ₗ h, by rw [← LinearMap.comp_assoc, hh', hh], ?_⟩
        simpa only [map_add, hT, hy, map_zero, zero_add] using hy'
      smul_mem' := fun r y hy g hg ↦ (hy g hg).imp fun h hh ↦
        ⟨hh.1, by simp only [map_smul, hh.2, smul_zero]⟩ }
  have hZ (y) : y ∈ Z ↔ ∀ g, p ∘ₗ g = p → ∃ h, p ∘ₗ h = p ∧ T h (T g y) = 0 := Iff.rfl
  have hxZ : x ∈ Z := by
    refine (ker_tensorProduct_map_exteriorPower_map_le_iff hp).2
      ⟨fun m hm a w ↦ (hZ _).2 fun g hg ↦ ?_, fun v i hi a ↦ (hZ _).2 fun g hg ↦ ?_⟩
      (LinearMap.mem_ker.2 hx)
    · obtain ⟨h, hh, hm⟩ :=
        Module.Flat.exists_comp_eq_and_apply_eq_zero hp ((LinearMap.congr_fun hg m).trans hm)
      exact ⟨h, hh, by simp [T, hm]⟩
    · obtain ⟨h, hh, hi⟩ :=
        Module.Flat.exists_comp_eq_and_apply_eq_zero hp ((LinearMap.congr_fun hg (v i)).trans hi)
      refine ⟨h, hh, ?_⟩
      simp only [T, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
      rw [AlternatingMap.map_coord_zero _ i hi, TensorProduct.tmul_zero]
  obtain ⟨h, hh, hx⟩ := (hZ x).1 hxZ LinearMap.id (LinearMap.comp_id p)
  exact ⟨h, hh, by simpa [T] using hx⟩

end SymmetricAlgebra
