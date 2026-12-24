/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.ToralForm

/-!
# The Weyl group preserves the toral forms of a Cartan datum

A toral form of a Cartan datum is a symmetric integer form `B` on the coweight lattice `Y` with
`B(dᵢhᵢ, y) = N⟨αᵢ, y⟩` (`TauCeti.CartanDatum.ToralForm`). This file proves that `B` is invariant
under the simple reflections of `Y`, and so under the Weyl group. The Cartan matrix is arbitrary,
and there may be infinitely many simple roots.

## Main results

* `TauCeti.CartanDatum.ToralForm.form_coreflection`: `B(sᵢ y, sᵢ z) = B(y, z)`.
* `TauCeti.CartanDatum.ToralForm.form_coreflection_left`: `B(sᵢ y, z) = B(y, sᵢ z)`.
* `TauCeti.CartanDatum.ToralForm.form_weylGroup`: `B(w y, w z) = B(y, z)` for `w` in the Weyl group.
-/

public section

namespace TauCeti.CartanDatum.ToralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  (T : D.ToralForm)

/-- A simple reflection `sᵢ` of the coweight lattice preserves every toral form. -/
@[simp]
theorem form_coreflection (i : ι) (y z : Y) :
    T.form (D.coreflection i y) (D.coreflection i z) = T.form y z := by
  have hd : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  have hr (y : Y) : T.form y (D.coroot i) = T.form (D.coroot i) y := T.isSymm.eq _ _
  refine mul_left_cancel₀ hd ?_
  simp only [coreflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hr y]
  linear_combination (-D.pairing (D.root i) y) * T.symmetrizer_mul_form_coroot i z -
    D.pairing (D.root i) z * T.symmetrizer_mul_form_coroot i y +
    D.pairing (D.root i) y * D.pairing (D.root i) z * T.symmetrizer_mul_form_coroot_self i

/-- The simple reflections of the coweight lattice are self-adjoint for every toral form. -/
theorem form_coreflection_left (i : ι) (y z : Y) :
    T.form (D.coreflection i y) z = T.form y (D.coreflection i z) := by
  rw [← T.form_coreflection i y, D.coreflection_coreflection]

/-- **The Weyl group preserves every toral form.** -/
@[simp]
theorem form_weylGroup (w : D.weylGroup) (y z : Y) :
    T.form ((w : Y ≃ₗ[ℤ] Y) y) ((w : Y ≃ₗ[ℤ] Y) z) = T.form y z := by
  classical
  induction w using D.weylCoxeterSystem.simple_induction generalizing y z with
  | simple i => rw [coe_weylCoxeterSystem_simple, T.form_coreflection]
  | one => simp
  | mul u v hu hv => simp only [Subgroup.coe_mul, mul_apply_eq_comp, hu, hv]

end TauCeti.CartanDatum.ToralForm
