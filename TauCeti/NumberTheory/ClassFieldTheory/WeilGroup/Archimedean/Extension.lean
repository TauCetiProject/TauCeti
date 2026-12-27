/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# The archimedean Weil groups as extensions of Galois groups

For `F = ℝ` or `ℂ` the Weil group `W_F` is an extension `1 → ℂˣ → W_F → Gal(ℂ/F) → 1`. We give it as
a `GroupExtension`. For `F = ℂ` the Galois group is trivial and `W_ℂ = ℂˣ`.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.extension`: the Weil group of `ℝ` as an extension.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.extension`: the Weil group of `ℂ` as an extension.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2.
-/

public section

namespace TauCeti.ClassFieldTheory

namespace WeilGroupReal

/-- The Weil group of `ℝ` as an extension `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
noncomputable def extension : GroupExtension ℂˣ WeilGroupReal (ℂ ≃ₐ[ℝ] ℂ) where
  inl := includeComplex
  rightHom := toGalois.toMonoidHom
  inl_injective := includeComplex_injective
  range_inl_eq_ker_rightHom := ker_toGalois.symm
  rightHom_surjective := toGalois_surjective

@[simp]
theorem extension_inl (z : ℂˣ) : extension.inl z = includeComplex z :=
  (rfl)

@[simp]
theorem extension_rightHom (w : WeilGroupReal) : extension.rightHom w = toGalois w :=
  (rfl)

end WeilGroupReal

namespace WeilGroupComplex

/-- The Weil group of `ℂ` as an extension `1 → ℂˣ → W_ℂ → Gal(ℂ/ℂ) → 1`. -/
noncomputable def extension : GroupExtension ℂˣ WeilGroupComplex (ℂ ≃ₐ[ℂ] ℂ) where
  inl := MonoidHom.id _
  rightHom := 1
  inl_injective := Function.injective_id
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.ker_one]
    exact MonoidHom.range_eq_top.mpr Function.surjective_id
  rightHom_surjective _ := ⟨1, Subsingleton.elim _ _⟩

@[simp]
theorem extension_inl (z : ℂˣ) : extension.inl z = z :=
  (rfl)

@[simp]
theorem extension_rightHom (w : WeilGroupComplex) : extension.rightHom w = 1 :=
  (rfl)

end WeilGroupComplex

end TauCeti.ClassFieldTheory
