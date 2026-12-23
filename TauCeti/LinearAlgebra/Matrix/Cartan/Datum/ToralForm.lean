/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Bilinear
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Dual.LinearIndependent
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# Toral forms and the toral bicharacter of a Cartan datum

For a Cartan datum with simple roots `αᵢ`, coroots `hᵢ` and symmetrizer `dᵢ`, the pairing of the
two Borel halves of the quantized enveloping algebra pairs the toral generators by a bicharacter
`β` on the coweight lattice `Y` with `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩` in both orders. For the pairing
`TauCeti.QuantizedEnvelopingAlgebra.borelSkewHopfPairing` the unit is `u = q⁻¹`; the opposite
convention for the pairing has `u = q`. The bicharacter comes from a symmetric rational form `b` on
`Y` with `b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`: after clearing denominators by `N > 0` and adjoining `t` with
`tᴺ = u`, `β(y, z) = t^(N b(y, z))`.

A `CartanDatum.ToralForm` records the integer form `B = N b` and a positive scale `N > 0`: a
symmetric `ℤ`-bilinear form on `Y` with `B(dᵢhᵢ, y) = N⟨αᵢ, y⟩`. Such a form is consistent on the
span of the `dᵢhᵢ` because `⟨αᵢ, dⱼhⱼ⟩ = dⱼaⱼᵢ = dᵢaᵢⱼ = ⟨αⱼ, dᵢhᵢ⟩`; away from that span it is a
choice, and it may be degenerate. For a unit `t` of a commutative monoid, `ToralForm.bichar` is
the bicharacter `β(y, z) = t^B(y, z)` (`AddChar.zpowBichar`). It is symmetric, takes the values
`u^⟨αᵢ, y⟩` at `(dᵢhᵢ, y)` and at `(y, dᵢhᵢ)` when `tᴺ = u`, and, when `t` has infinite order,
`β(y, ·)` is trivial exactly when `y` lies in the radical of `B`.

## Main definitions

* `TauCeti.CartanDatum.ToralForm`: a symmetric integer form on `Y` extending `N` times
  `(dᵢhᵢ, y) ↦ ⟨αᵢ, y⟩`.
* `TauCeti.CartanDatum.ToralForm.bichar`: the bicharacter `β(y, z) = t^B(y, z)`.

## Main results

* `TauCeti.CartanDatum.bichar_degreeTorus_left`, `TauCeti.CartanDatum.bichar_degreeTorus_right`:
  the values `u^⟨αᵢ, y⟩` of any bicharacter at the `dᵢhᵢ` determine its values at
  `κ(ν) = Σ νᵢ dᵢhᵢ`.
* `TauCeti.CartanDatum.ToralForm.symmetrizer_mul_form_coroot`,
  `TauCeti.CartanDatum.ToralForm.symmetrizer_mul_form_coroot_right`:
  `dᵢ B(hᵢ, y) = dᵢ B(y, hᵢ) = N⟨αᵢ, y⟩`.
* `TauCeti.CartanDatum.ToralForm.form_coreflection_left`: the simple coreflections are self-adjoint
  for `B`.
* `TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_left`,
  `TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_right`: `β(dᵢhᵢ, y) = β(y, dᵢhᵢ) = u^⟨αᵢ, y⟩`.
* `TauCeti.CartanDatum.ToralForm.bichar_degreeTorus_left`: the same on `κ(ν) = Σ νᵢ dᵢhᵢ`.
* `TauCeti.CartanDatum.ToralForm.forall_bichar_eq_one_iff`: the radical of the bicharacter is the
  radical of `B`.
* `TauCeti.CartanDatum.instNonemptyToralForm`: every datum with finitely many simple roots has a
  toral form.

## Existence

For finite `ι` a toral form exists, with no condition on `X` and `Y` beyond the perfect pairing:
they need not be free or of finite rank. Since the `dᵢhᵢ` are linearly independent and `X`
separates the points of `Y`, the functionals `⟨·, dⱼhⱼ⟩` on `X` are linearly independent, so there
are `xᵢ ∈ X` and `a ≠ 0` with `⟨xᵢ, dⱼhⱼ⟩ = a δᵢⱼ` (`LinearIndependent.exists_forall_apply_eq_ite`).
With `ψᵢ = ⟨xᵢ, ·⟩`, `a⁻¹ψ` is a rational coordinate system on the span of the `dᵢhᵢ`. The form
is Kac's standard invariant form vanishing on the complement `⋂ ker ψᵢ`, the construction
`TauCeti.CartanRealization.InvariantForm.ofCompl` over a field, written in these coordinates and
cleared of denominators:
`B(y, z) = a Σᵢ (ψᵢ(y)⟨αᵢ, z⟩ + ψᵢ(z)⟨αᵢ, y⟩) - Σᵢⱼ ψᵢ(y) dᵢaᵢⱼ ψⱼ(z)` with scale `a²`. Its
correction term is the form of the symmetrized Cartan matrix `(dᵢaᵢⱼ)` pulled back along `ψ`, so
it is symmetric.

Finiteness of `ι` cannot be dropped: for `ι = ℕ`, `Y = ℤ^ℕ`, `X = ℤ^(ℕ)` with the standard pairing
(perfect by Specker's theorem), `αᵢ = 2eᵢ`, `hᵢ = eᵢ` and `dᵢ` the `i`-th prime, a toral form has
`dᵢ B(eᵢ, eᵢ) = 2N`, so every prime would divide `2N`.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-! ### Bicharacters on the degree torus -/

section DegreeTorus

variable {D} {M : Type*} [CommMonoid M] {u : Mˣ}

/-- A character of `Y` with values `u^⟨αᵢ, y⟩` at the `dᵢhᵢ` has the value `u^⟨Σ νᵢ αᵢ, y⟩` at
`κ(ν) = Σ νᵢ dᵢhᵢ`. -/
theorem addChar_degreeTorus {χ : AddChar Y M} {y : Y}
    (hχ : ∀ i, χ (D.simpleTorus i) = ↑(u ^ D.pairing (D.root i) y)) (ν : ι →₀ ℕ) :
    χ (D.degreeTorus ν) = ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    rw [D.degreeTorus_add, AddChar.map_add_eq_mul, hμ, hν, map_add, map_add, map_add,
      LinearMap.add_apply, zpow_add, Units.val_mul]
  | single i n =>
    rw [D.degreeTorus_single, AddChar.map_nsmul_eq_pow, hχ, ← Units.val_pow_eq_pow_val]
    simp [Finsupp.linearCombination_single, ← zpow_natCast, ← zpow_mul, mul_comm]

variable {β : AddChar Y (AddChar Y M)}

/-- If `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩` for every `i`, then `β(κ(ν), y) = u^⟨Σ νᵢ αᵢ, y⟩`. -/
theorem bichar_degreeTorus_left {y : Y}
    (hβ : ∀ i, β (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y)) (ν : ι →₀ ℕ) :
    β (D.degreeTorus ν) y = ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) := by
  -- `ev χ = χ y`, so `ev ∘ β` is the character `x ↦ β(x, y)`.
  let ev : AddChar Y M →* M := ⟨⟨fun χ => χ y, one_apply y⟩, fun χ χ' =>
    mul_apply χ χ' y⟩
  have hev (x : Y) : ev.compAddChar β x = β x y := congrFun (MonoidHom.coe_compAddChar ev β) x
  rw [← hev]
  exact addChar_degreeTorus (fun i => (hev _).trans (hβ i)) ν

/-- If `β(y, dᵢhᵢ) = u^⟨αᵢ, y⟩` for every `i`, then `β(y, κ(ν)) = u^⟨Σ νᵢ αᵢ, y⟩`. -/
theorem bichar_degreeTorus_right {y : Y}
    (hβ : ∀ i, β y (D.simpleTorus i) = ↑(u ^ D.pairing (D.root i) y)) (ν : ι →₀ ℕ) :
    β y (D.degreeTorus ν) = ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) :=
  addChar_degreeTorus hβ ν

end DegreeTorus

/-! ### Toral forms -/

/-- A **toral form** of a Cartan datum: a symmetric integer form `B` on the coweight lattice and a
positive scale `N > 0` with `B(dᵢhᵢ, y) = N⟨αᵢ, y⟩`. Equivalently, `B` is `N` times a symmetric
rational form `b` with `b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`. -/
structure ToralForm where
  /-- The integer form `B = N b`. -/
  form : LinearMap.BilinForm ℤ Y
  /-- The positive scale `N` clearing the denominators of `b`. -/
  scale : ℕ
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- On the simple toral directions the form is `N` times the root pairing. -/
  form_simpleTorus (i : ι) (y : Y) : form (D.simpleTorus i) y = scale * D.pairing (D.root i) y

namespace ToralForm

attribute [simp] form_simpleTorus

variable {D} (T : D.ToralForm)

/-- The form in the second argument at a simple toral direction. -/
@[simp]
theorem form_simpleTorus_right (i : ι) (y : Y) :
    T.form y (D.simpleTorus i) = T.scale * D.pairing (D.root i) y := by
  rw [← T.isSymm.eq, T.form_simpleTorus]

/-- Division-free form of the defining identity at a simple coroot: `dᵢ B(hᵢ, y) = N⟨αᵢ, y⟩`. -/
theorem symmetrizer_mul_form_coroot (i : ι) (y : Y) :
    (D.symmetrizer i : ℤ) * T.form (D.coroot i) y = T.scale * D.pairing (D.root i) y := by
  simpa [simpleTorus_def] using T.form_simpleTorus i y

/-- The same identity in the second argument: `dᵢ B(y, hᵢ) = N⟨αᵢ, y⟩`. -/
theorem symmetrizer_mul_form_coroot_right (i : ι) (y : Y) :
    (D.symmetrizer i : ℤ) * T.form y (D.coroot i) = T.scale * D.pairing (D.root i) y := by
  rw [← T.isSymm.eq, T.symmetrizer_mul_form_coroot]

/-- The simple coreflections are self-adjoint for a toral form: `B(sᵢ y, z) = B(y, sᵢ z)`. -/
theorem form_coreflection_left (i : ι) (y z : Y) :
    T.form (D.coreflection i y) z = T.form y (D.coreflection i z) := by
  have hd : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  simp only [coreflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  linear_combination D.pairing (D.root i) z * T.symmetrizer_mul_form_coroot_right i y -
    D.pairing (D.root i) y * T.symmetrizer_mul_form_coroot i z

/-- The form at `κ(ν) = Σ νᵢ dᵢhᵢ` is `N` times the pairing with `Σ νᵢ αᵢ`. -/
theorem form_degreeTorus (ν : ι →₀ ℕ) (y : Y) :
    T.form (D.degreeTorus ν) y =
      T.scale * D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    simp only [D.degreeTorus_add, map_add, LinearMap.add_apply, hμ, hν, mul_add]
  | single i n =>
    rw [D.degreeTorus_single, map_nsmul, LinearMap.smul_apply, T.form_simpleTorus]
    simp [Finsupp.linearCombination_single, mul_left_comm]

variable {M : Type*} [CommMonoid M]

/-- The **toral bicharacter** `β(y, z) = t^B(y, z)` of a toral form, for a unit `t`: the
bicharacter `AddChar.zpowBichar` of the form. -/
def bichar (t : Mˣ) : AddChar Y (AddChar Y M) :=
  AddChar.zpowBichar (LinearMap.toAddMonoidHom'.comp T.form.toAddMonoidHom) t

/-- The toral bicharacter is `t` raised to the form. -/
@[simp]
theorem bichar_apply (t : Mˣ) (y z : Y) : T.bichar t y z = ↑(t ^ T.form y z) := by
  simp [bichar]

/-- The toral bicharacter is symmetric. -/
theorem bichar_comm (t : Mˣ) (y z : Y) : T.bichar t y z = T.bichar t z y :=
  AddChar.zpowBichar_comm t (fun _ _ => T.isSymm.eq _ _) y z

/-- `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_simpleTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_apply, T.form_simpleTorus, zpow_mul, zpow_natCast, ht]

/-- `β(y, dᵢhᵢ) = u^⟨αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_simpleTorus_right {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t y (D.simpleTorus i) = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_comm, T.bichar_simpleTorus_left ht]

/-- `β(κ(ν), y) = u^⟨Σ νᵢ αᵢ, y⟩` when `tᴺ = u`. -/
theorem bichar_degreeTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (ν : ι →₀ ℕ) (y : Y) :
    T.bichar t (D.degreeTorus ν) y =
      ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) :=
  CartanDatum.bichar_degreeTorus_left (fun i => T.bichar_simpleTorus_left ht i y) ν

/-- **The radical of the toral bicharacter.** For `t` of infinite order, `β(y, z) = 1` for every
`z` exactly when `y` lies in the radical of the form. -/
theorem forall_bichar_eq_one_iff {t : Mˣ} (ht : ¬IsOfFinOrder t) (y : Y) :
    (∀ z, T.bichar t y z = 1) ↔ y ∈ LinearMap.ker T.form := by
  rw [bichar, AddChar.forall_zpowBichar_eq_one_iff _ ht, LinearMap.mem_ker]
  simp [AddMonoidHom.ext_iff, LinearMap.ext_iff]

end ToralForm

/-! ### Existence -/

/-- **Existence of toral forms.** A Cartan datum with finitely many simple roots has a toral form;
the lattices `X` and `Y` need not be free or of finite rank. -/
instance instNonemptyToralForm [Finite ι] : Nonempty D.ToralForm := by
  classical
  cases nonempty_fintype ι
  have hf : LinearIndependent ℤ (D.pairing.flip ∘ D.simpleTorus) :=
    D.linearIndependent_simpleTorus.map' D.pairing.flip
      (LinearMap.ker_eq_bot.2 (LinearMap.IsPerfPair.bijective_right D.pairing).injective)
  obtain ⟨a, ha, x, hx⟩ := hf.exists_forall_apply_eq_ite
  let ψ (i : ι) : Y →ₗ[ℤ] ℤ := D.pairing (x i)
  let r (i : ι) : Y →ₗ[ℤ] ℤ := D.pairing (D.root i)
  let M := D.toSymmetrizableDatum.symmetrizedMatrix.toBilin'
  let P : Y →ₗ[ℤ] ι → ℤ := LinearMap.pi ψ
  let B : LinearMap.BilinForm ℤ Y :=
    a • ∑ i, (LinearMap.BilinForm.linMulLin (ψ i) (r i) + .linMulLin (r i) (ψ i)) - M.comp P P
  have hB (y z : Y) :
      B y z = a * ∑ i, (ψ i y * r i z + r i y * ψ i z) - M (P y) (P z) := by
    simp [B, LinearMap.BilinForm.linMulLin_apply, LinearMap.sum_apply]
  have hM (y z : Y) : M (P y) (P z) =
      ∑ i, ∑ j, ψ i y * D.pairing (D.root i) (D.simpleTorus j) * ψ j z := by
    simp [M, P, Matrix.toBilin'_apply, pairing_root_simpleTorus]
  refine ⟨⟨B, a.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 ha) 2, ?_, fun k z => ?_⟩⟩
  · refine ⟨fun y z => ?_⟩
    rw [hB, hB, (Matrix.isSymm_toBilin'_iff_isSymm.2
      D.toSymmetrizableDatum.isSymm_symmetrizedMatrix).eq (P y) (P z)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hψ (i : ι) : ψ i (D.simpleTorus k) = if i = k then a else 0 := by simpa using hx i k
    simp only [hB, hM, hψ, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    simp only [r]
    simp_rw [D.pairing_root_simpleTorus_comm _ k]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [mul_add, Finset.mul_sum]
    ring_nf

end CartanDatum

end TauCeti
