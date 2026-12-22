/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Bilinear
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
import TauCeti.LinearAlgebra.BilinearForm.OfPartial
import TauCeti.LinearAlgebra.Dual.LinearIndependent

/-!
# Invariant forms on the weight lattice of a Cartan datum

For a Cartan datum with simple roots `αᵢ`, coroots `hᵢ` and symmetrizer `dᵢ`, the braiding and the
twist of the representations of the quantized enveloping algebra depend on a symmetric rational form
`(-, -)` on the weight lattice `X` with `(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. If `N > 0` is an integer such that
`N(-, -)` takes integer values, and `s` is a unit with `s^N = q`, the braiding uses the bicharacter
`q^(x, y) := s^(N(x, y))`.

A `CartanDatum.WeightForm` records the integer form `N(-, -)` and the scale `N > 0`. It is the
analogue on `X` of `CartanDatum.ToralForm`, which is a form on the coweight lattice. The values on
`ℤΦ × X` are determined by the scale, and in particular `(αᵢ, αⱼ) = dᵢaᵢⱼ`. If `X/ℤΦ` is torsion,
these determine the form. Otherwise the other values involve a choice; for `GLₙ` one can take the
trace form.

## Main definitions

* `TauCeti.CartanDatum.WeightForm`: a symmetric integer form on `X` with
  `(αᵢ, x) ↦ N dᵢ⟨x, hᵢ⟩`.
* `TauCeti.CartanDatum.WeightForm.bichar`: the bicharacter `(x, y) ↦ s^(N(x, y))`.

## Main results

* `TauCeti.CartanDatum.WeightForm.form_root_root`: `(αᵢ, αⱼ) = dᵢaᵢⱼ`.
* `TauCeti.CartanDatum.WeightForm.form_weightAction`: the form is invariant under the Weyl group.
* `TauCeti.CartanDatum.WeightForm.bichar_root_left`,
  `TauCeti.CartanDatum.WeightForm.bichar_root_right`: the bicharacter takes the value
  `q^(dᵢ⟨x, hᵢ⟩)` at `(αᵢ, x)` and `(x, αᵢ)` when `s^N = q`.
* `TauCeti.CartanDatum.instNonemptyWeightForm`: every datum with finitely many simple roots has a
  weight form. The Cartan matrix may be singular, and `X` need not have finite rank.

Finiteness of the set of simple roots cannot be dropped. If `X` is the direct sum of the weight
lattices of `Aₙ` for all `n ≥ 1`, and `Y` is the product of the coroot lattices, then the first
fundamental weight `ω` of `Aₙ` has `B(ω, ω) = N n/(n + 1)`, which is not an integer for every `n`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §32.1.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A **weight form** of a Cartan datum: a symmetric integer form `B` on the weight lattice and a
positive scale `N` with `B(αᵢ, x) = N dᵢ⟨x, hᵢ⟩`. Equivalently, `B` is `N` times a symmetric
rational form with `(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. -/
structure WeightForm where
  /-- The integer form `B = N(-, -)`. -/
  form : LinearMap.BilinForm ℤ X
  /-- The positive scale `N`. -/
  scale : ℕ
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- On the simple roots the form is `N` times the pairing with `dᵢhᵢ`. -/
  form_root (i : ι) (x : X) : form (D.root i) x = scale * D.pairing x (D.simpleTorus i)

namespace WeightForm

attribute [simp] form_root

variable {D} (B : D.WeightForm)

/-- The form in the second argument at a simple root. -/
@[simp]
theorem form_root_right (i : ι) (x : X) :
    B.form x (D.root i) = B.scale * D.pairing x (D.simpleTorus i) := by
  rw [← B.isSymm.eq, B.form_root]

/-- On the simple roots, `(αᵢ, αⱼ) = dᵢaᵢⱼ` for the rational form `(-, -) = N⁻¹B`. The priority
makes `simp` use this lemma before `form_root` and `form_root_right`. -/
@[simp high]
theorem form_root_root (i j : ι) :
    B.form (D.root i) (D.root j) = B.scale * (D.symmetrizer i * D.cartan i j) := by
  rw [B.form_root, D.pairing_root_simpleTorus_comm j i, D.pairing_root_simpleTorus]

/-- A weight form is invariant under the simple reflections. -/
@[simp]
theorem form_reflection (i : ι) (x y : X) :
    B.form (D.reflection i x) (D.reflection i y) = B.form x y := by
  have h (z : X) : D.pairing z (D.simpleTorus i) = D.symmetrizer i * D.pairing z (D.coroot i) := by
    rw [simpleTorus_def, map_nsmul, nsmul_eq_mul]
  simp only [reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, form_root, form_root_right, h, D.pairing_root_coroot_self]
  ring

/-- **A weight form is invariant under the Weyl group.** -/
@[simp]
theorem form_weightAction [DecidableEq ι] (w : D.weylGroup) (x y : X) :
    B.form (D.weightAction w x) (D.weightAction w y) = B.form x y := by
  induction w using D.weylCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, D.weightAction_weylCoxeterSystem_simple, mul_apply_eq_comp,
      mul_apply_eq_comp, form_reflection, ih]

variable {M : Type*} [CommMonoid M]

/-- The bicharacter `(x, y) ↦ s^B(x, y)` of a weight form, for a unit `s`. When `s^N = q` it is
`q^(x, y)` for the rational form `(-, -) = N⁻¹B`. -/
def bichar (s : Mˣ) : AddChar X (AddChar X M) :=
  AddChar.zpowBichar (LinearMap.toAddMonoidHom'.comp B.form.toAddMonoidHom) s

/-- The bicharacter is `s` raised to the form. -/
@[simp]
theorem bichar_apply (s : Mˣ) (x y : X) : B.bichar s x y = ↑(s ^ B.form x y) := by
  simp [bichar]

/-- The bicharacter is symmetric. -/
theorem bichar_comm (s : Mˣ) (x y : X) : B.bichar s x y = B.bichar s y x :=
  AddChar.zpowBichar_comm s (fun _ _ => B.isSymm.eq _ _) x y

/-- The value at `(αᵢ, x)` is `q^(dᵢ⟨x, hᵢ⟩)` when `s^N = q`. -/
theorem bichar_root_left {s q : Mˣ} (hs : s ^ B.scale = q) (i : ι) (x : X) :
    B.bichar s (D.root i) x = ↑(q ^ D.pairing x (D.simpleTorus i)) := by
  rw [bichar_apply, B.form_root, zpow_mul, zpow_natCast, hs]

/-- The value at `(x, αᵢ)` is `q^(dᵢ⟨x, hᵢ⟩)` when `s^N = q`. -/
theorem bichar_root_right {s q : Mˣ} (hs : s ^ B.scale = q) (i : ι) (x : X) :
    B.bichar s x (D.root i) = ↑(q ^ D.pairing x (D.simpleTorus i)) := by
  rw [bichar_comm, B.bichar_root_left hs]

/-- The value at `(αᵢ, αⱼ)` is `q^(dᵢaᵢⱼ)` when `s^N = q`. -/
theorem bichar_root_root {s q : Mˣ} (hs : s ^ B.scale = q) (i j : ι) :
    B.bichar s (D.root i) (D.root j) = ↑(q ^ (D.symmetrizer i * D.cartan i j : ℤ)) := by
  rw [B.bichar_root_left hs, D.pairing_root_simpleTorus_comm j i, D.pairing_root_simpleTorus]

/-- The bicharacter is invariant under the Weyl group. -/
theorem bichar_weightAction [DecidableEq ι] (s : Mˣ) (w : D.weylGroup) (x y : X) :
    B.bichar s (D.weightAction w x) (D.weightAction w y) = B.bichar s x y := by
  simp

end WeightForm

/-- **Existence of weight forms.** A Cartan datum with finitely many simple roots has a weight
form. The Cartan matrix may be singular, and the lattices need not be free or of finite rank. -/
instance instNonemptyWeightForm [Finite ι] : Nonempty D.WeightForm := by
  classical
  have hf : LinearIndependent ℤ (D.pairing ∘ D.root) :=
    D.linearIndependent_root.map' D.pairing
      (LinearMap.ker_eq_bot.2 (LinearMap.IsPerfPair.bijective_left D.pairing).injective)
  obtain ⟨a, ha, y, hy⟩ := hf.exists_forall_apply_eq_ite
  obtain ⟨B, hB, h⟩ := LinearMap.BilinForm.exists_isSymm_forall_apply_eq (a := D.root)
    (r := fun i => D.pairing.flip (D.simpleTorus i)) (ψ := fun i => D.pairing.flip (y i)) (c := a)
    (fun i j => by simpa using D.pairing_root_simpleTorus_comm j i)
    (fun i j => by simpa using hy i j)
  refine ⟨⟨B, a.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 ha) 2, hB, fun i x => ?_⟩⟩
  rw [h, LinearMap.flip_apply, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

end CartanDatum

end TauCeti
