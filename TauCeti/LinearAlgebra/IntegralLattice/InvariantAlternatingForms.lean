/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
import TauCeti.LinearAlgebra.Alternating.RowOperation
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Proper

/-!
# Invariant alternating forms of an integral lattice

Let `L` be an integral lattice in a rational vector space `V`. The isometry group `O(L)` acts on
the alternating `g`-forms on `V`, and the forms it fixes make up a rational subspace
`L.invariantAlternatingForms g`. For positive definite `L` they govern the theta series with
alternating coefficients `∑ ω(x₁, …, x_g) q^(Gram x)` over `L ^ g`, which depend on `ω` only through
its average over the finite group `O(L)`.

The main result is that **a lattice whose roots span has no nonzero invariant alternating form in
positive degree**. The reflection `s` in a root `x` is an isometry of `L` with `s x = -x`, and
`s y - y` is a multiple of `x` for every `y`. Replacing `(x, y₂, …, y_g)` by its image under `s`
therefore negates the first entry and adds multiples of it to the others, so it changes the sign of
`ω`; as `ω` is invariant, it vanishes on every tuple containing a root.

The remaining degrees that are determined by general principles are recorded as well. In degree zero
every form is invariant; in odd degree only zero is, because `-1` is an isometry; and in the top
degree `g = rank L` an isometry scales every form by its determinant, so the invariant forms are a
line when `O(L) = SO(L)` and vanish otherwise.

## Main definitions

* `TauCeti.IntegralLattice.invariantAlternatingForms`: the alternating `g`-forms on the ambient
  space invariant under every isometry of the lattice.
* `TauCeti.IntegralLattice.Isometry.invariantAlternatingFormsEquiv`: an isometry of lattices
  identifies their invariant alternating forms.

## Main results

* `TauCeti.IntegralLattice.invariantAlternatingForms_apply_eq_zero_of_mem_span_roots`: an
  invariant alternating form vanishes on every family with a member in the rational span of the
  roots.
* `TauCeti.IntegralLattice.invariantAlternatingForms_eq_bot_of_roots_span`: if the roots span, there
  are no nonzero invariant alternating forms in positive degree.
* `TauCeti.IntegralLattice.finrank_invariantAlternatingForms_zero`,
  `TauCeti.IntegralLattice.invariantAlternatingForms_eq_bot_of_odd`,
  `TauCeti.IntegralLattice.invariantAlternatingForms_eq_bot_of_finrank_lt`: the degree zero, odd
  degrees, and degrees above the rank.
* `TauCeti.IntegralLattice.invariantAlternatingForms_eq_top_iff`,
  `TauCeti.IntegralLattice.invariantAlternatingForms_eq_bot_iff`,
  `TauCeti.IntegralLattice.finrank_invariantAlternatingForms_eq_one_of_forall_det_eq_one`: the top
  degree.

## References

* G. Chenevier and O. Taïbi, *Siegel modular forms of weight 13 and the Leech lattice*,
  Proposition 4.1.
-/

public section

open Module

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W} {g : ℕ}

/-- The alternating `g`-forms `ω` on the ambient rational space of an integral lattice `L` with
`ω (e v₁, …, e v_g) = ω (v₁, …, v_g)` for every isometry `e` of `L`. -/
def invariantAlternatingForms (L : IntegralLattice V) (g : ℕ) :
    Submodule ℚ (V [⋀^Fin g]→ₗ[ℚ] ℚ) where
  carrier := {ω | ∀ (e : Isometry L L) (v : Fin g → V), ω (fun i ↦ e (v i)) = ω v}
  add_mem' h₁ h₂ e v := by simp [h₁ e v, h₂ e v]
  zero_mem' e v := by simp
  smul_mem' c ω h e v := by simp [h e v]

/-- A form is invariant when every isometry of the lattice preserves its values. -/
@[simp]
theorem mem_invariantAlternatingForms {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ} :
    ω ∈ L.invariantAlternatingForms g ↔
      ∀ (e : Isometry L L) (v : Fin g → V), ω (fun i ↦ e (v i)) = ω v :=
  Iff.rfl

/-- A form is invariant when every isometry of the lattice pulls it back to itself. -/
theorem mem_invariantAlternatingForms_iff_compLinearMap {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ} :
    ω ∈ L.invariantAlternatingForms g ↔
      ∀ e : Isometry L L, ω.compLinearMap (e : V ≃ₗ[ℚ] V).toLinearMap = ω := by
  simp [AlternatingMap.ext_iff]

/-! ### Transport along isometries -/

namespace Isometry

/-- Pulling an invariant form of `L` back along the inverse of an isometry `e : L ≃ M` gives an
invariant form of `M`. -/
theorem compLinearMap_symm_mem_invariantAlternatingForms (e : Isometry L M)
    {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ} (hω : ω ∈ L.invariantAlternatingForms g) :
    ω.compLinearMap (e.symm : W ≃ₗ[ℚ] V).toLinearMap ∈ M.invariantAlternatingForms g := by
  intro f v
  -- Conjugate the isometry `f` of `M` to the isometry `e⁻¹ f e` of `L`.
  simpa using hω (e.trans (f.trans e.symm)) fun i ↦ e.symm (v i)

/-- **An isometry of lattices identifies their invariant alternating forms**, by pulling back along
its inverse. -/
def invariantAlternatingFormsEquiv (e : Isometry L M) (g : ℕ) :
    L.invariantAlternatingForms g ≃ₗ[ℚ] M.invariantAlternatingForms g where
  toFun ω := ⟨_, e.compLinearMap_symm_mem_invariantAlternatingForms ω.property⟩
  invFun ω := ⟨_, e.symm.compLinearMap_symm_mem_invariantAlternatingForms ω.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := by ext v; simp
  right_inv ω := by ext v; simp

/-- The transported form evaluates the original form on the preimages of its arguments. -/
@[simp]
theorem invariantAlternatingFormsEquiv_apply (e : Isometry L M)
    (ω : L.invariantAlternatingForms g) (w : Fin g → W) :
    (e.invariantAlternatingFormsEquiv g ω : W [⋀^Fin g]→ₗ[ℚ] ℚ) w =
      (ω : V [⋀^Fin g]→ₗ[ℚ] ℚ) fun i ↦ e.symm (w i) :=
  (rfl)

/-- The inverse transport is the transport along the inverse isometry. -/
@[simp]
theorem invariantAlternatingFormsEquiv_symm (e : Isometry L M) (g : ℕ) :
    (e.invariantAlternatingFormsEquiv g).symm = e.symm.invariantAlternatingFormsEquiv g := by
  ext ω v
  obtain ⟨ω, rfl⟩ := (e.invariantAlternatingFormsEquiv g).surjective ω
  simp

/-- Isometric lattices have invariant alternating forms of the same dimension. -/
theorem finrank_invariantAlternatingForms_eq (e : Isometry L M) (g : ℕ) :
    finrank ℚ (L.invariantAlternatingForms g) = finrank ℚ (M.invariantAlternatingForms g) :=
  (e.invariantAlternatingFormsEquiv g).finrank_eq

end Isometry

/-! ### Reflections and roots -/

/-- **An invariant alternating form vanishes on every family containing a vector `x` reflected by an
isometry of the lattice**, that is, a vector `x` with `e x = -x` for an isometry `e` that moves
every vector by a multiple of `x`. -/
theorem invariantAlternatingForms_apply_eq_zero_of_isometry_apply_eq_neg {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ}
    (hω : ω ∈ L.invariantAlternatingForms g) (e : Isometry L L) {x : V} (hx : e x = -x)
    (he : ∀ y, ∃ c : ℚ, e y = y + c • x) {v : Fin g → V} {i : Fin g} (hi : v i = x) :
    ω v = 0 := by
  choose c hc using he
  -- Up to adding multiples of its `i`-th entry `-x` to the others, the image of `v` under `e` is
  -- `v` with the `i`-th entry negated.
  have h : ω (fun j ↦ e (v j)) = ω (Function.update v i (-x)) := by
    refine ω.map_eq_of_forall_eq_add_smul (Function.update (fun j ↦ -c (v j)) i 0) i
      (Function.update_self ..) fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hi, hx]
    · simp [hj, hc]
  rw [hω e v, ← hi, ω.map_update_neg, Function.update_eq_self] at h
  exact self_eq_neg.mp h

/-- An invariant alternating form vanishes on every family containing a root. -/
theorem invariantAlternatingForms_apply_eq_zero_of_integralNorm_eq_two {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ}
    (hω : ω ∈ L.invariantAlternatingForms g) {x : L} (hx : L.integralNorm x = 2)
    {v : Fin g → V} {i : Fin g} (hi : v i = x) : ω v = 0 :=
  invariantAlternatingForms_apply_eq_zero_of_isometry_apply_eq_neg hω (rootReflection x hx)
    (rootReflection_apply_self x hx) (fun y ↦ ⟨-L.form x y, by
      rw [rootReflection_apply, neg_smul, sub_eq_add_neg]⟩) hi

/-- An invariant alternating form vanishes on every family with a member in the rational span of the
roots. -/
theorem invariantAlternatingForms_apply_eq_zero_of_mem_span_roots {ω : V [⋀^Fin g]→ₗ[ℚ] ℚ}
    (hω : ω ∈ L.invariantAlternatingForms g) {v : Fin g → V} {i : Fin g}
    (hi : v i ∈ Submodule.span ℚ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2)) : ω v = 0 := by
  have hle : Submodule.span ℚ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2) ≤
      LinearMap.ker (ω.toMultilinearMap.toLinearMap v i) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact invariantAlternatingForms_apply_eq_zero_of_integralNorm_eq_two hω
      (L.mem_vectorsOfNorm_intCast.mp (mod_cast hx)) (Function.update_self i (x : V) v)
  simpa using hle hi

/-- **A lattice whose roots span the ambient space has no nonzero invariant alternating form of
positive degree.** (Chenevier–Taïbi, *Siegel modular forms of weight 13 and the Leech lattice*,
Proposition 4.1.) -/
theorem invariantAlternatingForms_eq_bot_of_roots_span (L : IntegralLattice V)
    (hspan : Submodule.span ℚ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2) = ⊤) (hg : 0 < g) :
    L.invariantAlternatingForms g = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hω ↦ AlternatingMap.ext fun _ ↦
    invariantAlternatingForms_apply_eq_zero_of_mem_span_roots hω (i := ⟨0, hg⟩)
      (hspan ▸ Submodule.mem_top)

/-! ### Degree zero, odd degrees, and degrees above the rank -/

/-- Every form of degree zero is invariant. -/
@[simp]
theorem invariantAlternatingForms_zero (L : IntegralLattice V) :
    L.invariantAlternatingForms 0 = ⊤ :=
  eq_top_iff.mpr fun ω _ _ _ ↦ congrArg ω (Subsingleton.elim _ _)

/-- The invariant forms of degree zero are the constants, a space of dimension one. -/
theorem finrank_invariantAlternatingForms_zero (L : IntegralLattice V) :
    finrank ℚ (L.invariantAlternatingForms 0) = 1 := by
  rw [invariantAlternatingForms_zero, finrank_top,
    ← (AlternatingMap.constLinearEquivOfIsEmpty (R' := ℚ) (M'' := V) (N'' := ℚ)
      (ι := Fin 0)).finrank_eq, finrank_self]

/-- There are no nonzero invariant alternating forms of odd degree, since negation is an isometry of
every lattice. -/
theorem invariantAlternatingForms_eq_bot_of_odd (L : IntegralLattice V) (hg : Odd g) :
    L.invariantAlternatingForms g = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ω hω ↦ AlternatingMap.ext fun v ↦ ?_
  have h := ω.map_smul_univ (fun _ ↦ -1) v
  simp only [neg_smul, one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hg.neg_one_pow] at h
  have hneg := hω (Isometry.neg L) v
  simp only [Isometry.neg_apply] at hneg
  exact self_eq_neg.mp (hneg.symm.trans h)

/-- There are no nonzero alternating forms, invariant or not, of degree above the rank. -/
theorem invariantAlternatingForms_eq_bot_of_finrank_lt (L : IntegralLattice V)
    (hg : finrank ℤ L < g) : L.invariantAlternatingForms g = ⊥ := by
  have := L.finiteDimensional
  refine (Submodule.eq_bot_iff _).mpr fun ω _ ↦ AlternatingMap.ext fun v ↦
    ω.map_linearDependent v fun hv ↦ ?_
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fin, ← L.finrank_carrier] at hle
  omega

/-! ### The top degree -/

/-- In top degree an isometry multiplies an alternating form by its determinant. -/
theorem Isometry.alternatingMap_apply_eq_det_mul (hg : finrank ℤ L = g) (e : Isometry L L)
    (ω : V [⋀^Fin g]→ₗ[ℚ] ℚ) (v : Fin g → V) :
    ω (fun i ↦ e (v i)) = ((Isometry.det L e : ℤ) : ℚ) * ω v := by
  have := L.finiteDimensional
  have h := congr($(ω.compLinearMap_eq_det_smul
    (finBasisOfFinrankEq ℚ V (L.finrank_carrier.symm.trans hg))
    (e : V ≃ₗ[ℚ] V).toLinearMap) v)
  rw [← LinearEquiv.coe_det, Isometry.coe_det_toLinearEquiv] at h
  simpa using h

/-- Every form of top degree is invariant exactly when every isometry has determinant one. -/
theorem invariantAlternatingForms_eq_top_iff (hg : finrank ℤ L = g) :
    L.invariantAlternatingForms g = ⊤ ↔ ∀ e : Isometry L L, Isometry.det L e = 1 := by
  have := L.finiteDimensional
  refine ⟨fun h e ↦ ?_, fun h ↦ eq_top_iff.mpr fun ω _ e v ↦ ?_⟩
  · let b := finBasisOfFinrankEq ℚ V (L.finrank_carrier.symm.trans hg)
    have hb : b.det ∈ L.invariantAlternatingForms g := h ▸ Submodule.mem_top
    have he := hb e b
    rw [Isometry.alternatingMap_apply_eq_det_mul hg, b.det_self, mul_one, Int.cast_eq_one] at he
    exact Units.val_eq_one.mp he
  · rw [Isometry.alternatingMap_apply_eq_det_mul hg, h e, Units.val_one, Int.cast_one, one_mul]

/-- There is no nonzero invariant form of top degree exactly when some isometry has determinant
`-1`. -/
theorem invariantAlternatingForms_eq_bot_iff (hg : finrank ℤ L = g) :
    L.invariantAlternatingForms g = ⊥ ↔ ∃ e : Isometry L L, Isometry.det L e = -1 := by
  have := L.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ (Submodule.eq_bot_iff _).mpr fun ω hω ↦
    AlternatingMap.ext fun v ↦ ?_⟩
  · by_contra! hdet
    let b := finBasisOfFinrankEq ℚ V (L.finrank_carrier.symm.trans hg)
    have hb : b.det ∈ L.invariantAlternatingForms g :=
      (invariantAlternatingForms_eq_top_iff hg).mpr
        (fun e ↦ (Isometry.det_eq_one_or_neg_one e).resolve_right (hdet e)) ▸ Submodule.mem_top
    rw [h, Submodule.mem_bot] at hb
    simpa [hb] using b.det_self
  · have h := hω e v
    rw [Isometry.alternatingMap_apply_eq_det_mul hg, he] at h
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    exact self_eq_neg.mp h.symm

/-- If every isometry has determinant one, the invariant forms of top degree are a line, spanned by
the determinant. -/
theorem finrank_invariantAlternatingForms_eq_one_of_forall_det_eq_one (hg : finrank ℤ L = g)
    (h : ∀ e : Isometry L L, Isometry.det L e = 1) :
    finrank ℚ (L.invariantAlternatingForms g) = 1 := by
  have := L.finiteDimensional
  let b := finBasisOfFinrankEq ℚ V (L.finrank_carrier.symm.trans hg)
  rw [(invariantAlternatingForms_eq_top_iff hg).mpr h, finrank_top]
  exact finrank_eq_one b.det b.det_ne_zero fun ω ↦ ⟨ω b, (ω.eq_smul_basis_det b).symm⟩

end TauCeti.IntegralLattice
