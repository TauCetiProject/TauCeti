/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.EvenSublattice
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection

/-!
# The odd plane

The odd plane `W` is the lattice `⟨1⟩ ⊕ ⟨-1⟩`, realised on the ambient space `ℚ²` of the hyperbolic
plane `U` with the same form `x₀y₁ + x₁y₀`, and spanned by `(1, 1/2)` and `(1, -1/2)`. In the
coordinates `a = x₀` and `b = 2x₁`, both are lattices of integral pairs `(a, b)`: `U` is cut out by
`b` even and `W` by `a + b` even. It is an odd unimodular lattice of signature `(1, 0, 1)`.

Sharing one form makes the comparison of `U ⊕ Y` and `W ⊕ Y` explicit: for an even lattice `Y`, the
even sublattice of `W ⊕ Y` lies in `U ⊕ Y`.

## Main definitions

* `TauCeti.IntegralLattice.oddPlane`: the odd plane `W`.
* `TauCeti.IntegralLattice.oddPlaneEquivRankOneOrthogonalSum`: the explicit isometry between the
  odd plane and `⟨1⟩ ⊕ ⟨-1⟩`.
* `TauCeti.IntegralLattice.oddPlaneSwap`: the reflection of the odd plane in `(1, -1/2)`, which
  exchanges the coordinates `a` and `b`.

## Main results

* `TauCeti.IntegralLattice.isUnimodular_oddPlane`, `TauCeti.IntegralLattice.not_isEven_oddPlane`,
  `TauCeti.IntegralLattice.oddPlane_signature`: the odd plane is unimodular, odd, and of signature
  `(1, 0, 1)`.
* `TauCeti.IntegralLattice.evenSublattice_carrier_le_hyperbolicPlane_orthogonalSum`: for `Y` even,
  the even sublattice of `W ⊕ Y` lies in `U ⊕ Y`.
-/

public section

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The odd plane `W = ⟨1⟩ ⊕ ⟨-1⟩`, realised on the ambient space `ℚ²` of the hyperbolic plane
with the same form `x₀y₁ + x₁y₀`: it is spanned by `(1, 1/2)` and `(1, -1/2)`, of norms `1` and
`-1`. -/
noncomputable def oddPlane : IntegralLattice (Fin 2 → ℚ) :=
  ofBasis (basisOfLinearIndependentOfCardEqFinrank (b := ![![1, 1 / 2], ![1, -1 / 2]])
      (LinearIndependent.pair_iff.mpr fun s t h ↦ by
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        constructor <;> linarith)
      (by simp))
    hyperbolicPlane.form hyperbolicPlane.isSymm fun i j ↦ Submodule.mem_one.mpr <| by
      fin_cases i <;> fin_cases j
      exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩]

/-- The odd plane carries the form of the hyperbolic plane. -/
@[simp]
theorem oddPlane_form : oddPlane.form = hyperbolicPlane.form :=
  ofBasis_form _ _ _ _

/-- The norm on the odd plane is twice the product of its coordinates. -/
@[simp]
theorem oddPlane_norm_apply (x : Fin 2 → ℚ) : oddPlane.norm x = 2 * x 0 * x 1 := by
  rw [norm_apply, oddPlane_form, ← norm_apply, hyperbolicPlane_norm_apply]

/-- In the coordinates `a = x₀` and `b = 2x₁`, the odd plane is the set of integral `(a, b)` with
`a + b` even. -/
@[simp]
theorem mem_oddPlane_carrier_iff (x : Fin 2 → ℚ) :
    x ∈ oddPlane.carrier ↔ ∃ a b : ℤ, x 0 = a ∧ 2 * x 1 = b ∧ Even (a + b) := by
  rw [oddPlane, ofBasis_carrier, Submodule.mem_span_range_iff_exists_fun,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0 + c 1, c 0 - c 1, ?_, ?_, ⟨c 0, by ring⟩⟩
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
      ring
  · rintro ⟨a, b, ha, hb, k, hk⟩
    refine ⟨![k, a - k], funext fun i ↦ ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_two, ha]
    · simp [Fin.sum_univ_two]
      have : (b : ℚ) = k + k - a := by exact_mod_cast (by omega : b = k + k - a)
      linarith

/-- The odd plane is isometric to `⟨1⟩ ⊕ ⟨-1⟩`: the isometry sends its basis vectors `(1, 1/2)`
and `(1, -1/2)` to `(1, 0)` and `(0, 1)`. -/
noncomputable def oddPlaneEquivRankOneOrthogonalSum :
    Isometry oddPlane ((rankOne 1).orthogonalSum (rankOne (-1))) where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := fun x ↦ (x 0 / 2 + x 1, x 0 / 2 - x 1)
          invFun := fun p ↦ ![p.1 + p.2, (p.1 - p.2) / 2]
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun p ↦ by ext <;> simp <;> ring
          map_add' := fun x y ↦ by ext <;> simp <;> ring
          map_smul' := fun c x ↦ by ext <;> simp <;> ring }
      map_app' := fun x y ↦ by simp; ring }
  map_carrier := by
    ext p
    rw [Submodule.mem_map_equiv]
    -- The inverse of the scalar-restricted equivalence is `invFun` by definition.
    change ![p.1 + p.2, (p.1 - p.2) / 2] ∈ oddPlane.carrier ↔
      p ∈ ((rankOne 1).orthogonalSum (rankOne (-1))).carrier
    rw [mem_oddPlane_carrier_iff, orthogonalSum_carrier, Submodule.mem_prod,
      mem_rankOne_carrier_iff, mem_rankOne_carrier_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨a, b, ha, hb, k, hk⟩
      have hk' : (a : ℚ) + b = k + k := by exact_mod_cast hk
      exact ⟨⟨k, by linarith⟩, ⟨k - b, by push_cast; linarith⟩⟩
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      exact ⟨s + t, s - t, by push_cast; linarith, by push_cast; linarith, ⟨s, by ring⟩⟩

/-- The isometry `W ≅ ⟨1⟩ ⊕ ⟨-1⟩`, evaluated: `(x₀, x₁) ↦ (x₀/2 + x₁, x₀/2 - x₁)`. -/
@[simp]
theorem oddPlaneEquivRankOneOrthogonalSum_apply (x : Fin 2 → ℚ) :
    oddPlaneEquivRankOneOrthogonalSum x = (x 0 / 2 + x 1, x 0 / 2 - x 1) :=
  (rfl)

/-- The inverse isometry `⟨1⟩ ⊕ ⟨-1⟩ ≅ W`, evaluated: `(s, t) ↦ (s + t, (s - t)/2)`. -/
@[simp]
theorem oddPlaneEquivRankOneOrthogonalSum_symm_apply (p : ℚ × ℚ) :
    oddPlaneEquivRankOneOrthogonalSum.symm p = ![p.1 + p.2, (p.1 - p.2) / 2] := by
  rw [Isometry.coe_symm]
  rfl

/-- The odd plane is unimodular. -/
theorem isUnimodular_oddPlane : oddPlane.IsUnimodular :=
  oddPlaneEquivRankOneOrthogonalSum.isUnimodular_iff.mpr <|
    (isUnimodular_orthogonalSum_iff _ _).mpr
      ⟨(isUnimodular_rankOne_iff 1).mpr isUnit_one,
        (isUnimodular_rankOne_iff (-1)).mpr isUnit_one.neg⟩

/-- The odd plane has discriminant one. -/
@[simp]
theorem oddPlane_discriminant : oddPlane.discriminant = 1 :=
  oddPlane.isUnimodular_iff_discriminant_eq_one.mp isUnimodular_oddPlane

/-- The odd plane is nondegenerate. -/
instance instIsNondegenerateOddPlane : oddPlane.IsNondegenerate :=
  ⟨isUnimodular_oddPlane.nondegenerate⟩

/-- The basis vector `(1, -1/2)` lies in the odd plane. -/
private theorem mem_oddPlane_carrier_negBasisVector :
    (![1, -1 / 2] : Fin 2 → ℚ) ∈ oddPlane.carrier :=
  (mem_oddPlane_carrier_iff _).mpr ⟨1, -1, by simp, by norm_num, by decide⟩

/-- The basis vector `(1, -1/2)` of the odd plane has norm `-1`. -/
private theorem integralNorm_oddPlane_negBasisVector :
    oddPlane.integralNorm ⟨_, mem_oddPlane_carrier_negBasisVector⟩ = -1 := by
  apply Int.cast_injective (α := ℚ)
  rw [integralNorm_cast, oddPlane_norm_apply]
  norm_num

/-- The odd plane is odd: `(1, -1/2)` has norm `-1`. -/
theorem not_isEven_oddPlane : ¬oddPlane.IsEven :=
  not_isEven_of_odd_integralNorm _ (x := ⟨_, mem_oddPlane_carrier_negBasisVector⟩)
    (by rw [integralNorm_oddPlane_negBasisVector]; decide)

/-- The odd plane has signature `(1, 0, 1)`. -/
@[simp]
theorem oddPlane_signature : oddPlane.signature = (1, 0, 1) :=
  (signature_eq_of_equivalent (L := oddPlane) (M := hyperbolicPlane)
    (by rw [oddPlane_form]; exact ⟨.refl _⟩)).trans hyperbolicPlane_signature

/-- The signed determinant of the odd plane is `-1`. -/
@[simp]
theorem oddPlane_determinant : oddPlane.determinant = -1 := by
  rw [oddPlaneEquivRankOneOrthogonalSum.determinant_eq, determinant_orthogonalSum,
    rankOne_determinant, rankOne_determinant, one_mul]

/-- For `y` in an even lattice `Y` and `h` with integral coordinates `a = h₀` and `b = 2h₁`, if
`(h, y)` has even norm for the form of `W ⊕ Y`, with `W` the odd plane, then `ab` is even. -/
theorem even_mul_of_norm_oddPlane_orthogonalSum_eq_two_mul {Y : IntegralLattice V}
    (hY : Y.IsEven) {h : Fin 2 → ℚ} {y : V} (hy : y ∈ Y.carrier) {a b z : ℤ} (ha : h 0 = a)
    (hb : 2 * h 1 = b) (hz : (oddPlane.orthogonalSum Y).norm (h, y) = 2 * z) : Even (a * b) := by
  obtain ⟨w, hw⟩ := hY.exists_norm_eq_two_mul ⟨y, hy⟩
  rw [norm_orthogonalSum, oddPlane_norm_apply] at hz
  simp only at hz hw
  refine ⟨z - w, ?_⟩
  have : (a : ℚ) * b = z - w + (z - w) := by rw [← ha, ← hb]; linarith
  exact_mod_cast this

/-- For `Y` even, the even sublattice of `W ⊕ Y` lies in `U ⊕ Y`, with `W` the odd plane and `U`
the hyperbolic plane. -/
theorem evenSublattice_carrier_le_hyperbolicPlane_orthogonalSum {Y : IntegralLattice V}
    (hY : Y.IsEven) :
    (oddPlane.orthogonalSum Y).evenSublattice.carrier ≤
      (hyperbolicPlane.orthogonalSum Y).carrier := by
  intro x hxe
  have hx := evenSublattice_carrier_le _ hxe
  obtain ⟨z, hz⟩ := (even_integralNorm_iff _ ⟨x, hx⟩).mp
    ((mem_evenSublattice_carrier_iff _ ⟨x, hx⟩).mp hxe)
  rw [orthogonalSum_carrier, Submodule.mem_prod] at hx
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨a, b, ha, hb, hab⟩ := (mem_oddPlane_carrier_iff _).mp hx₁
  have hb' : Even b := by
    have := Int.even_add.mp hab
    rcases Int.even_mul.mp
      (even_mul_of_norm_oddPlane_orthogonalSum_eq_two_mul hY hx₂ ha hb hz) with h | h <;> tauto
  obtain ⟨k, rfl⟩ := hb'
  rw [orthogonalSum_carrier]
  refine Submodule.mem_prod.mpr ⟨(mem_hyperbolicPlane_carrier_iff _).mpr fun i ↦ ?_, hx₂⟩
  fin_cases i
  · exact ⟨a, ha.symm⟩
  · exact ⟨k, by push_cast at hb; simp; linarith⟩

/-- The swap `(a, b) ↦ (b, a)` of the coordinates `a = x₀` and `b = 2x₁` of the odd plane: the
reflection in its basis vector `(1, -1/2)` of norm `-1`. -/
noncomputable def oddPlaneSwap : Isometry oddPlane oddPlane :=
  -- The reflection in a vector of norm `-2` of the odd plane scaled by `2`.
  (negRootReflection (L := (2 : ℤ) • oddPlane) ⟨_, mem_oddPlane_carrier_negBasisVector⟩
    (by rw [integralNorm_smul_apply, integralNorm_oddPlane_negBasisVector]; norm_num)).ofSmul
    two_ne_zero

/-- The swap of the odd plane, evaluated: `(x₀, x₁) ↦ (2x₁, x₀/2)`. -/
@[simp]
theorem oddPlaneSwap_apply (x : Fin 2 → ℚ) : oddPlaneSwap x = ![2 * x 1, x 0 / 2] := by
  rw [oddPlaneSwap, Isometry.ofSmul_apply, negRootReflection_apply, smul_form]
  ext i
  fin_cases i <;> simp [oddPlane_form, hyperbolicPlane_form_apply] <;> ring

/-- The swap of the odd plane is an involution in its isometry group. -/
@[simp]
theorem oddPlaneSwap_mul_self : oddPlaneSwap * oddPlaneSwap = 1 := by
  ext x i
  fin_cases i <;> simp [mul_div_cancel₀]

/-- The swap of the odd plane is its own inverse. -/
@[simp]
theorem oddPlaneSwap_symm : oddPlaneSwap.symm = oddPlaneSwap :=
  (Isometry.inv_def _).symm.trans (inv_eq_of_mul_eq_one_right oddPlaneSwap_mul_self)

end TauCeti.IntegralLattice
