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
a `GroupExtension`. On `ℂˣ` the group `W_F` acts by conjugation as the Galois group does. For
`F = ℂ` the Galois group is trivial and `W_ℂ = ℂˣ`.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.extension`: the Weil group of `ℝ` as an extension.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.extension`: the Weil group of `ℂ` as an extension.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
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

/-- `W_ℝ` acts on `ℂˣ` by conjugation as `Gal(ℂ/ℝ)` does. -/
theorem extension_mul_inl_mul_inv (w : WeilGroupReal) (z : ℂˣ) :
    w * extension.inl z * w⁻¹ = extension.inl (extension.rightHom w • z) := by
  rw [extension_inl, extension_inl, extension_rightHom, mul_includeComplex_mul_inv]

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

/-- `W_ℂ` acts on `ℂˣ` by conjugation as `Gal(ℂ/ℂ)` does, that is, trivially. -/
theorem extension_mul_inl_mul_inv (w : WeilGroupComplex) (z : ℂˣ) :
    w * extension.inl z * w⁻¹ = extension.inl (extension.rightHom w • z) := by
  rw [mul_inv_cancel_comm, extension_rightHom, one_smul]

end WeilGroupComplex

end TauCeti.ClassFieldTheory
