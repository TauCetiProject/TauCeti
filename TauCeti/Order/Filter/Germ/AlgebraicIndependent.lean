/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Algebra
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Detecting algebraic independence in an ultraproduct

If a family of functions satisfies no eventual polynomial relation along a filter, one can
refine the filter to an ultrafilter while preserving this property. For field-valued functions
this lets one test for relations in a field, even when the original ring of germs has zero
divisors.
-/

public section

namespace Filter

open MvPolynomial
open scoped Filter

/-- If each nonzero polynomial in a family of functions is frequently nonzero along `l`,
there is one ultrafilter refining `l` along which their germs are algebraically independent. -/
theorem exists_ultrafilter_le_algebraicIndependent {α ι R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] {l : Filter α} {x : α → ι → A}
    (h : ∀ P : MvPolynomial ι R, P ≠ 0 → ∃ᶠ a in l, aeval (x a) P ≠ 0) :
    ∃ u : Ultrafilter α, ↑u ≤ l ∧
      AlgebraicIndependent R (fun i ↦ (↑(fun a ↦ x a i) : Germ (u : Filter α) A)) := by
  -- Nonvanishing of the product implies both nonvanishing conditions.
  let F := fun P : {P : MvPolynomial ι R // P ≠ 0} ↦ l ⊓ 𝓟 {a | aeval (x a) P.val ≠ 0}
  have hd : Directed (· ≥ ·) F := by
    intro p q
    refine ⟨⟨p.val * q.val, mul_ne_zero p.property q.property⟩, ?_, ?_⟩
    · exact inf_le_inf_left _ (principal_mono.mpr fun a ha hp ↦
        ha (by rw [map_mul, hp, zero_mul]))
    · exact inf_le_inf_left _ (principal_mono.mpr fun a ha hq ↦
        ha (by rw [map_mul, hq, mul_zero]))
  let p₁ : {P : MvPolynomial ι R // P ≠ 0} := ⟨1, one_ne_zero⟩
  have := Nonempty.intro p₁
  have hF := iInf_neBot_of_directed' hd fun p ↦ (h p.val p.property).neBot'
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr hF
  have huF := fun p ↦ hu.trans (iInf_le F p)
  refine ⟨u, (huF p₁).trans inf_le_left, algebraicIndependent_iff.mpr fun P hP ↦ ?_⟩
  by_contra hp
  have hn : ∀ᶠ a in (u : Filter α), aeval (x a) P ≠ 0 :=
    le_principal_iff.mp ((huF ⟨P, hp⟩).trans inf_le_right)
  -- Evaluation commutes with passing to germs and with evaluation at a point.
  let y := fun i a ↦ x a i
  have he : Germ.coeAlgHom R (u : Filter α) (aeval y P) = 0 := by
    rw [comp_aeval_apply, Germ.coe_coeAlgHom]
    exact hP
  rw [Germ.coe_coeAlgHom, ← Germ.coe_zero, Germ.coe_eq] at he
  obtain ⟨a, ha, ha'⟩ := (he.and hn).exists
  apply ha'
  simpa only [Pi.evalAlgHom_apply, Pi.zero_apply, y] using
    (comp_aeval_apply (f := y) (Pi.evalAlgHom R (fun _ : α ↦ A) a) P).symm.trans ha

end Filter
