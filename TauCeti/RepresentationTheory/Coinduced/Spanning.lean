/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
import Mathlib.LinearAlgebra.Pi

/-!
# Spanning a coinduced character level by bounded forms

The values of a coinduced function at double-coset representatives can be prescribed exactly
when they satisfy the stabilizer relations. This permits extending a coefficient vector by zero
away from its own class. For finitely many classes, if the stabilizers act trivially and the
pointwise constraint contains zero at each representative and is preserved by the combined left
and right action, local spanning families of allowed values give a spanning family of constrained
forms. For short integral forms the constraint combines an integral lattice and a size bound, both
transported by the left and right covariance laws.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6, for the double-coset
  model.

This is the passage from vectors to short delta forms in `New.isShort_deltaForm` and
`New.span_isShort_eq_top` in `New/UpperBound/Size/ShortColumns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Set Submodule

namespace Representation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  {c : DoubleCoset.Quotient (φ.range : Set G) K → G}
  (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)

/-- The extension formula on one class does not depend on the factorization if the value
is fixed by the stabilizer at the base point. -/
theorem smul_apply_eq_of_mul_eq {x : G} {v : V}
    (hv : ∀ (h : H) (k : K), φ h * x * k = x → χ k • ρ h v = v)
    {a b : H} {u w : K} (he : φ a * x * u = φ b * x * w) : χ u • ρ a v = χ w • ρ b v := by
  have hstab : φ (b⁻¹ * a) * x * (u * w⁻¹ : K) = x := by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = (φ b)⁻¹ * (φ a * x * u) * (w : G)⁻¹ := by group
      _ = x := by rw [he]; group
  have hk : χ w * χ (u * w⁻¹) = χ u := by
    rw [mul_comm, ← map_mul, inv_mul_cancel_right]
  simpa only [map_smul, smul_smul, hk, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    using congrArg (fun z ↦ χ w • ρ b z) (hv (b⁻¹ * a) (u * w⁻¹) hstab)

include hc in
/-- An array of values at double-coset representatives comes from a form of character level
exactly when each value is fixed by the combined action of its left and right stabilizer. -/
theorem mem_range_weightSpaceCoindEval_iff
    {m : DoubleCoset.Quotient (φ.range : Set G) K → V} :
    m ∈ range (weightSpaceCoindEval ρ φ χ c) ↔
      ∀ q (h : H) (k : K), φ h * c q * k = c q → χ k • ρ h (m q) = m q := by
  constructor
  · rintro ⟨f, rfl⟩ q h k hstab
    have he := mem_weightSpace_coind_comp_subtype_iff.mp f.property k (φ h * c q)
    rw [hstab, (mem_coindV _ _ _).mp f.val.property] at he
    simpa only [weightSpaceCoindEval_apply] using he.symm
  · intro hm
    have exists_repr (g : G) :
        ∃ p : H × K, g = φ p.1 * c (DoubleCoset.mk φ.range K g) * p.2 := by
      obtain ⟨_, ⟨h, rfl⟩, k, hk, hg⟩ :=
        DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K g))
      exact ⟨(h, ⟨k, hk⟩), hg⟩
    let F (g : G) := χ (exists_repr g).choose.2 •
      ρ (exists_repr g).choose.1 (m (DoubleCoset.mk φ.range K g))
    -- Compare two factorizations by applying the stabilizer relation at their common class.
    have heval (q) (h : H) (k : K) : F (φ h * c q * k) = χ k • ρ h (m q) := by
      let g := φ h * c q * k
      have hclass : DoubleCoset.mk φ.range K (c q) = DoubleCoset.mk φ.range K g :=
        DoubleCoset.eq.mpr ⟨φ h, ⟨h, rfl⟩, k, k.property, rfl⟩
      have hg : DoubleCoset.mk φ.range K g = q := hclass.symm.trans (hc q)
      let p := (exists_repr g).choose
      have hp : g = φ p.1 * c q * p.2 := hg ▸ (exists_repr g).choose_spec
      calc
        F g = χ p.2 • ρ p.1 (m q) := by simp only [F, p, hg]
        _ = χ k • ρ h (m q) := smul_apply_eq_of_mul_eq ρ φ χ (hm q) hp.symm
    have hF : F ∈ coindV φ ρ := by
      rw [mem_coindV]
      intro h g
      obtain ⟨⟨a, k⟩, hg⟩ := exists_repr g
      let q := DoubleCoset.mk φ.range K g
      have hg' : g = φ a * c q * k := hg
      rw [hg', heval, map_smul]
      simpa only [map_mul, mul_assoc, mul_apply_eq_comp] using heval q (h * a) k
    refine ⟨⟨⟨F, hF⟩, mem_weightSpace_coind_comp_subtype_iff.mpr fun k g ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨a, u⟩, hg⟩ := exists_repr g
      let q := DoubleCoset.mk φ.range K g
      have hg' : g = φ a * c q * u := hg
      have hright : F (g * k) = χ k • F g := by
        rw [hg', heval]
        simpa only [Subgroup.coe_mul, mul_assoc, map_mul, mul_smul, mul_comm (χ u)] using
          heval q a (u * k)
      exact hright
    · funext q
      rw [weightSpaceCoindEval_apply]
      simpa only [map_one, one_mul, Subgroup.coe_one, mul_one, one_smul, one_apply_eq_self]
        using heval q 1 1

include hc in
/-- If the left and right stabilizer relations are trivial, and a pointwise constraint
containing zero is preserved under the combined left and right action, it suffices to find
spanning sets of allowed values at the individual representatives. In particular, size and
integrality can be imposed on the same vectors, before extending them by zero. -/
theorem span_weightSpaceCoind_eq_top_of_span_values_eq_top
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] (A : G → Set V)
    (hzero : ∀ q, 0 ∈ A (c q))
    (hcov : ∀ q (h : H) (k : K),
      MapsTo (fun v ↦ χ k • ρ h v) (A (c q)) (A (φ h * c q * k)))
    (hstab : ∀ q (h : H) (k : K), φ h * c q * k = c q → ∀ v : V, χ k • ρ h v = v)
    (hspan : ∀ q, span R (A (c q)) = ⊤) :
    span R {f : weightSpace ((coind φ ρ).comp K.subtype) χ | ∀ g, f.val.val g ∈ A g} = ⊤ := by
  classical
  let E := weightSpaceCoindEval ρ φ χ c
  have hsurj : Function.Surjective E := fun m ↦
    (mem_range_weightSpaceCoindEval_iff ρ φ χ hc).mpr (fun q h k he ↦ hstab q h k he (m q))
  let T := {f : weightSpace ((coind φ ρ).comp K.subtype) χ | ∀ g, f.val.val g ∈ A g}
  suffices h : (span R T).map E = ⊤ by
    exact (comap_map_eq_of_injective (weightSpaceCoindEval_injective ρ φ χ c hc)
      (span R T)).symm.trans (h ▸ comap_top E)
  rw [eq_top_iff,
    ← LinearMap.iSup_range_single R (fun _ : DoubleCoset.Quotient (φ.range : Set G) K ↦ V),
    iSup_le_iff, ← span_image]
  intro q
  rw [LinearMap.range_eq_map, ← hspan q, ← span_image]
  apply span_mono
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨f, hf⟩ := hsurj (Pi.single q v)
  refine ⟨f, fun g ↦ ?_, hf⟩
  let q' := DoubleCoset.mk φ.range K g
  obtain ⟨_, ⟨h, rfl⟩, k, hk, hg⟩ := DoubleCoset.eq.mp (hc q')
  have hg' : g = φ h * c q' * (⟨k, hk⟩ : K) := hg
  rw [hg', mem_weightSpace_coind_comp_subtype_iff.mp f.property ⟨k, hk⟩,
    (mem_coindV _ _ _).mp f.val.property]
  apply hcov q' h ⟨k, hk⟩
  rw [← weightSpaceCoindEval_apply ρ φ χ c f q', hf]
  by_cases he : q' = q
  · simpa only [he, Pi.single_eq_same] using hv
  · rw [Pi.single_eq_of_ne he]
    exact hzero _

end Representation
