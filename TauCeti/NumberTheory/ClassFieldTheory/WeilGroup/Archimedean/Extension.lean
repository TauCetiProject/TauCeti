/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# The archimedean Weil groups as group extensions

Let `F` be `ℝ` or `ℂ`. The Weil group `W_F` is an extension `1 → ℂˣ → W_F → Gal(ℂ/F) → 1`. On `ℂˣ`
the group `W_F` acts by conjugation as the Galois group does.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.groupExtension`: the extension for `F = ℝ`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.groupExtension`: the extension for `F = ℂ`, with
  trivial quotient.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

namespace TauCeti.ClassFieldTheory

namespace WeilGroupReal

/-- The Weil group of `ℝ` as an extension `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
noncomputable def groupExtension : GroupExtension ℂˣ WeilGroupReal Gal(ℂ/ℝ) where
  inl := includeComplex
  rightHom := toGalois
  inl_injective := includeComplex_injective
  range_inl_eq_ker_rightHom := ker_toGalois.symm
  rightHom_surjective := toGalois_surjective

@[simp]
theorem groupExtension_inl : groupExtension.inl = includeComplex :=
  (rfl)

@[simp]
theorem groupExtension_rightHom_apply (w : WeilGroupReal) :
    groupExtension.rightHom w = toGalois w :=
  (rfl)

/-- `W_ℝ` acts on `ℂˣ` by conjugation as `Gal(ℂ/ℝ)` does. -/
theorem groupExtension_mul_inl_mul_inv (w : WeilGroupReal) (z : ℂˣ) :
    w * groupExtension.inl z * w⁻¹ = groupExtension.inl (groupExtension.rightHom w • z) := by
  rw [groupExtension_inl, groupExtension_rightHom_apply, mul_includeComplex_mul_inv]

end WeilGroupReal

namespace WeilGroupComplex

/-- The Weil group of `ℂ` as an extension `1 → ℂˣ → W_ℂ → Gal(ℂ/ℂ) → 1`, with `W_ℂ = ℂˣ` and
trivial Galois group. -/
def groupExtension : GroupExtension ℂˣ WeilGroupComplex Gal(ℂ/ℂ) where
  inl := .id _
  rightHom := 1
  inl_injective := Function.injective_id
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.ker_one, MonoidHom.range_eq_top_of_surjective _ Function.surjective_id]
  rightHom_surjective := Function.surjective_to_subsingleton _

@[simp]
theorem groupExtension_inl : groupExtension.inl = .id ℂˣ :=
  (rfl)

@[simp]
theorem groupExtension_rightHom : groupExtension.rightHom = 1 :=
  (rfl)

/-- `W_ℂ` acts on `ℂˣ` by conjugation as `Gal(ℂ/ℂ)` does, that is, trivially. -/
theorem groupExtension_mul_inl_mul_inv (w : WeilGroupComplex) (z : ℂˣ) :
    w * groupExtension.inl z * w⁻¹ = groupExtension.inl (groupExtension.rightHom w • z) := by
  rw [mul_inv_cancel_comm, groupExtension_rightHom, one_apply, one_smul]

end WeilGroupComplex

end TauCeti.ClassFieldTheory
