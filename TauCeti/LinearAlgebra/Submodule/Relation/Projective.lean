/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Submodule.Relation.Image
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Lifting through a relational image

When the parameter module is projective, a linear family of outputs in a
relational image admits a linear choice of inputs in the given submodule.
-/

public section

namespace Submodule

open LinearMap

variable {R P M N : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable [Module.Projective R P]

/-- A linear family of outputs in a relational image, indexed by a projective
module, has a linear family of witnesses in the input submodule. -/
theorem exists_linearMap_of_mem_relImage (C : Submodule R (M × N)) {U : Submodule R M}
    (f : P →ₗ[R] N) (hf : ∀ x, f x ∈ C.relImage U) :
    ∃ g : P →ₗ[R] M, ∀ x, g x ∈ U ∧ (g x, f x) ∈ C := by
  let D := C ⊓ U.comap (LinearMap.fst R M N)
  let p := (LinearMap.snd R M N).domRestrict D
  have hp : f.range ≤ p.range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, h⟩ := mem_relImage.mp (hf x)
    exact ⟨⟨(y, f x), h, hy⟩, rfl⟩
  obtain ⟨l, hl⟩ := TauCeti.exists_comp_eq_of_range_le hp
  refine ⟨(LinearMap.fst R M N).domRestrict D ∘ₗ l, fun x ↦ ?_⟩
  have e : (l x).val.2 = f x := by
    simpa only [p, LinearMap.comp_apply, LinearMap.domRestrict_apply, LinearMap.snd_apply] using
      LinearMap.congr_fun hl x
  rw [← e, LinearMap.comp_apply, LinearMap.domRestrict_apply, LinearMap.fst_apply]
  obtain ⟨hc, hu⟩ := Submodule.mem_inf.mp (l x).property
  refine ⟨?_, ?_⟩
  · simpa only [LinearMap.fst_apply] using Submodule.mem_comap.mp hu
  · rw [Prod.mk.eta]
    exact hc

end Submodule
