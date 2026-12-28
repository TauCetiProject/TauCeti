/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Full

/-!
# Examples: integral lattices and full lattices

The range of an integral lattice is a full lattice
(`TauCeti.Toric.isFullLattice_range_of_isIntegralLattice`), and likewise the inclusion of a full
lattice is an integral lattice (`TauCeti.Toric.isIntegralLattice_subtype_of_isFullLattice`).

* The standard coordinatewise inclusion `ℤ^d → ℝ^d` is an integral lattice, so its range is a
  full lattice (`TauCeti.Examples.ToricLattice.isFullLattice_range_intCast`).
* Injectivity of `i` is not enough: the additive map `ℤ² → ℝ`, `(a, b) ↦ a + b * √2`, is
  injective but not an integral lattice
  (`TauCeti.Examples.ToricLattice.exists_injective_not_isIntegralLattice`).

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2.
-/

public section

open TauCeti.Toric

namespace TauCeti.Examples.ToricLattice

/-- The standard coordinatewise inclusion `ℤ^d → ℝ^d` is an integral lattice, hence its range
is a full lattice. -/
theorem isFullLattice_range_intCast (d : ℕ) :
    (LinearMap.range ((Int.castAddHom ℝ).compLeft (Fin d)).toIntLinearMap).IsFullLattice ℝ :=
  isFullLattice_range_of_isIntegralLattice (isIntegralLattice_intCast d)

/-- The additive map `ℤ² → ℝ`, `(a, b) ↦ a + b * √2`. -/
private noncomputable def sqrtTwoAddHom : ℤ × ℤ →+ ℝ where
  toFun p := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- The additive map `(a, b) ↦ a + b * √2` is injective, because `√2` is irrational. -/
private theorem sqrtTwoAddHom_injective : Function.Injective sqrtTwoAddHom := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [sqrtTwoAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hb : b = d := by
    by_contra hbd
    have hb' : ((b - d : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hbd
    have hsqrt : Real.sqrt 2 = ((c - a : ℤ) : ℝ) / ((b - d : ℤ) : ℝ) := by
      field_simp [hb']
      push_cast
      linarith
    exact irrational_sqrt_two.ne_rational (c - a) (b - d) hsqrt
  subst hb
  have ha : a = c := by
    have h' : ((a - c : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp h')
  subst ha
  rfl

/-- The set `{1, √2}` is linearly independent over `ℤ` and lies in the range of the additive map
`(a, b) ↦ a + b * √2`. -/
private theorem linearIndepOn_int_range_sqrtTwoAddHom :
    ({1, Real.sqrt 2} : Set ℝ) ⊆
      (LinearMap.range sqrtTwoAddHom.toIntLinearMap : Submodule ℤ ℝ) ∧
    LinearIndepOn ℤ id ({1, Real.sqrt 2} : Set ℝ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨(1, 0), by simp [sqrtTwoAddHom]⟩
    · exact ⟨(0, 1), by simp [sqrtTwoAddHom]⟩
  · refine (LinearIndepOn.id_insert' (s := ({Real.sqrt 2} : Set ℝ)) (x := (1 : ℝ))
      (.singleton irrational_sqrt_two.ne_zero) ?_)
    intro r hr
    by_contra hr0
    rw [show r • (1 : ℝ) = (r : ℝ) by simp,
      Submodule.mem_span_singleton] at hr
    obtain ⟨n, hn⟩ := hr
    have hn : (n : ℝ) * Real.sqrt 2 = (r : ℝ) := by simpa [zsmul_eq_mul] using hn
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      simp only [Int.cast_zero, zero_mul] at hn
      exact hr0 (Int.cast_eq_zero.mp hn.symm)
    have hn' : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hsqrt : Real.sqrt 2 = ((r : ℤ) : ℝ) / ((n : ℤ) : ℝ) := by
      rw [eq_div_iff hn']
      linarith
    exact irrational_sqrt_two.ne_rational r n hsqrt

/-- `{1, √2}` is linearly dependent over `ℝ`: its elements span one another. -/
private theorem not_linearIndepOn_real_sqrtTwo :
    ¬ LinearIndepOn ℝ id ({1, Real.sqrt 2} : Set ℝ) := by
  intro hli
  have h₁₂ : (1 : ℝ) ∉ ({Real.sqrt 2} : Set ℝ) := by
    intro h
    exact irrational_sqrt_two.ne_one (Set.mem_singleton_iff.mp h).symm
  have hspan : (1 : ℝ) ∈ Submodule.span ℝ ({Real.sqrt 2} : Set ℝ) := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(Real.sqrt 2)⁻¹, ?_⟩
    rw [smul_eq_mul, inv_mul_cancel₀ irrational_sqrt_two.ne_zero]
  have hpair : LinearIndepOn ℝ id (insert (1 : ℝ) ({Real.sqrt 2} : Set ℝ)) := hli
  exact ((linearIndepOn_id_insert h₁₂).mp hpair).2 hspan

/-- The range of `(a, b) ↦ a + b * √2` is not a full lattice: it contains the `ℤ`-linearly
independent pair `1`, `√2`, which is not linearly independent over `ℝ`. -/
private theorem not_isFullLattice_range_sqrtTwoAddHom :
    ¬ (LinearMap.range sqrtTwoAddHom.toIntLinearMap).IsFullLattice ℝ := by
  intro hfull
  obtain ⟨hsub, hliZ⟩ := linearIndepOn_int_range_sqrtTwoAddHom
  exact not_linearIndepOn_real_sqrtTwo (hfull.linearIndepOn _ hsub hliZ)

/-- **Injectivity is not enough for an integral lattice.** The additive map `ℤ² → ℝ`,
`(a, b) ↦ a + b * √2`, is injective but is not an integral lattice. -/
theorem exists_injective_not_isIntegralLattice :
    ∃ i : ℤ × ℤ →+ ℝ, Function.Injective i ∧ ¬ IsIntegralLattice i :=
  ⟨sqrtTwoAddHom, sqrtTwoAddHom_injective,
    fun h ↦ not_isFullLattice_range_sqrtTwoAddHom (isFullLattice_range_of_isIntegralLattice h)⟩

end TauCeti.Examples.ToricLattice
