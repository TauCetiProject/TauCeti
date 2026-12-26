/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic
import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basis

/-!
# Examples of balanced triples

In `V = K(T)`, the triple of rings `(K[T, T⁻¹], A₀, A_∞)` is balanced, with space of global sections
`K`. It stops being balanced when a lattice is multiplied by `T`: for `(K[T, T⁻¹], T A₀, A_∞)` there
are no nonzero global sections, and for `(K[T, T⁻¹], A₀, T A_∞)` the global sections contain both
`1` and `T`. These triples correspond to the line bundles `𝒪`, `𝒪(-1)` and `𝒪(1)` on `ℙ¹`. The
triple `(K[T, T⁻¹], T A₀, T⁻¹ A_∞)`, for `𝒪(-2)`, is not balanced either.
-/

public section

open scoped Pointwise

namespace TauCeti.Examples

open RationalSpecialization

variable (K : Type*) [Field K]

/-- The submodule `O` of `K(T)` is spanned by the basis `1`. -/
private theorem span_singleton_eq (O : Type*) [CommRing O] [Algebra O (RatFunc K)] :
    Submodule.span O (Set.range (Module.Basis.singleton Unit (RatFunc K))) = 1 := by
  rw [Submodule.one_eq_span]
  congr 1
  ext x
  simp

/-- The triple `(K[T, T⁻¹], A₀, A_∞)` in `K(T)` is balanced. -/
theorem isBalancedTriple_one :
    IsBalancedTriple (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      (1 : Submodule (regularSubring (0 : K)) (RatFunc K))
      (1 : Submodule (Place.infty K).integers (RatFunc K)) := by
  simpa only [span_singleton_eq] using
    isBalancedTriple_span_range (K := K) (Module.Basis.singleton Unit (RatFunc K))

/-- The global sections of the triple `(K[T, T⁻¹], A₀, A_∞)` are the constants. -/
theorem latticeSections_one :
    latticeSections (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      (1 : Submodule (regularSubring (0 : K)) (RatFunc K))
      (1 : Submodule (Place.infty K).integers (RatFunc K)) = 1 := by
  simpa only [span_singleton_eq] using
    latticeSections_span_range (K := K) (Module.Basis.singleton Unit (RatFunc K))

variable {K} in
/-- For `L ⊆ A_∞` the triple `(K[T, T⁻¹], T A₀, L)` in `K(T)` has no nonzero global sections. -/
theorem latticeSections_X_smul_one {L : Submodule (Place.infty K).integers (RatFunc K)}
    (hL : L ≤ 1) :
    latticeSections (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      ((RatFunc.X : RatFunc K) • (1 : Submodule (regularSubring (0 : K)) (RatFunc K)))
      L = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨hQ, h₀, h_inf⟩ := mem_latticeSections.1 hx
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h₀
  exact (bijective_latticeSectionsToZeroLattice_iff.1
    (isBalancedTriple_one K).bijective_latticeSectionsToZeroLattice).1 _
    (mem_latticeSections.2 ⟨hQ, Submodule.ratFunc_X_smul_mem_of_regularSubring_zero _ hw,
      hL h_inf⟩) w hw rfl

variable {K} in
/-- For `L ⊆ A_∞` the triple `(K[T, T⁻¹], T A₀, L)` in `K(T)` is not balanced. -/
theorem not_isBalancedTriple_X_smul_one
    {L : Submodule (Place.infty K).integers (RatFunc K)} (hL : L ≤ 1) :
    ¬ IsBalancedTriple (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      ((RatFunc.X : RatFunc K) • (1 : Submodule (regularSubring (0 : K)) (RatFunc K)))
      L := by
  intro h
  have hQ := h.span_latticeSections_eq_form
  rw [latticeSections_X_smul_one hL] at hQ
  simpa using Submodule.one_le.1 hQ.ge

/-- The triple `(K[T, T⁻¹], T A₀, T⁻¹ A_∞)` in `K(T)` is not balanced. -/
theorem not_isBalancedTriple_X_smul_one_X_inv_smul_one :
    ¬ IsBalancedTriple (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      ((RatFunc.X : RatFunc K) • (1 : Submodule (regularSubring (0 : K)) (RatFunc K)))
      ((RatFunc.X : RatFunc K)⁻¹ • (1 : Submodule (Place.infty K).integers (RatFunc K))) := by
  refine not_isBalancedTriple_X_smul_one fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact Submodule.ratFunc_X_inv_smul_mem_of_integers_infty _ hw

/-- The triple `(K[T, T⁻¹], A₀, T A_∞)` in `K(T)` is not balanced. -/
theorem not_isBalancedTriple_infty_X_smul_one :
    ¬ IsBalancedTriple (1 : Submodule (laurentToRatFunc K).range (RatFunc K))
      (1 : Submodule (regularSubring (0 : K)) (RatFunc K))
      ((RatFunc.X : RatFunc K) • (1 : Submodule (Place.infty K).integers (RatFunc K))) := by
  intro h
  -- The balanced triple of rings is contained in this one, so the two would be equal.
  have hle : (1 : Submodule (Place.infty K).integers (RatFunc K)) ≤ (RatFunc.X : RatFunc K) • 1 :=
    fun x hx => (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨_, Submodule.ratFunc_X_inv_smul_mem_of_integers_infty _ hx,
        smul_inv_smul₀ RatFunc.X_ne_zero x⟩
  have hX := Submodule.smul_mem_pointwise_smul 1 (RatFunc.X : RatFunc K)
    (1 : Submodule (Place.infty K).integers (RatFunc K)) (Submodule.one_le.1 le_rfl)
  rw [← ((isBalancedTriple_one K).eq_of_le h le_rfl le_rfl hle).2.2] at hX
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hX
  refine Place.X_notMem_integers_iff_eq_infty.mpr (rfl : Place.infty K = _) ?_
  rw [ValuationSubring.algebraMap_apply, smul_eq_mul, mul_one] at hr
  exact hr ▸ r.property

end TauCeti.Examples
