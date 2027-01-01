/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.MvPolynomial.InnerProductSpace
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Vanishing of homogeneous polynomials on a set of directions

The theorem of Vostrecov and Kreines characterizes when the linear span of ridge functions
`x ↦ h ⟪a, x⟫` with continuous `h` and `a ∈ Ω` is dense on compact sets. This happens exactly
when no nonzero homogeneous polynomial vanishes on `Ω`.

## Main definitions

* `u.NoHomogeneousVanishingOn Ω`: no nonzero homogeneous polynomial in the coordinates of
  `u` vanishes on `Ω`.

## Main results

* `OrthonormalBasis.noHomogeneousVanishingOn_iff`: the defining property.
* `OrthonormalBasis.noHomogeneousVanishingOn_basis_indep`: independence of the basis.
* `OrthonormalBasis.noHomogeneousVanishingOn_iff_forall_eq_zero_of_eval_univ_smul`:
  the equivalent condition testing all polynomials on the union of the lines through the directions.

The line and union criteria follow Allan Pinkus, *Ridge Functions* (2015), pp. 37 and 64.
-/

public section

open MvPolynomial
open scoped RealInnerProductSpace

namespace OrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No nonzero homogeneous polynomial vanishes on `Ω`: a homogeneous polynomial `q` of any degree
in the coordinates `⟪u i, x⟫` of an orthonormal basis `u` that vanishes at every point of `Ω` is
zero. -/
def NoHomogeneousVanishingOn {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E)
    (Ω : Set E) : Prop :=
  ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
    (∀ a ∈ Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0

/-- Unfolding `NoHomogeneousVanishingOn`. -/
theorem noHomogeneousVanishingOn_iff {ι : Type*} [Fintype ι] {u : OrthonormalBasis ι ℝ E}
    {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
      (∀ a ∈ Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0 :=
  Iff.rfl

section Vanishing

open scoped Pointwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {u : OrthonormalBasis ι ℝ E}
  {Ω Ω' : Set E}

/-- Enlarging the set of directions preserves the vanishing condition. -/
@[gcongr]
theorem NoHomogeneousVanishingOn.mono (h : NoHomogeneousVanishingOn u Ω) (hs : Ω ⊆ Ω') :
    NoHomogeneousVanishingOn u Ω' :=
  fun m q hq hz => h m q hq fun a ha => hz a (hs ha)

/-- A set of directions on which no nonzero homogeneous polynomial vanishes is nonempty. -/
theorem NoHomogeneousVanishingOn.nonempty (h : NoHomogeneousVanishingOn u Ω) : Ω.Nonempty := by
  by_contra he
  exact one_ne_zero (h 0 1 (isHomogeneous_one ι ℝ) fun a ha => (he ⟨a, ha⟩).elim)

/-- A union satisfies the vanishing condition exactly when at least one summand does. -/
@[simp]
theorem noHomogeneousVanishingOn_union :
    NoHomogeneousVanishingOn u (Ω ∪ Ω') ↔
      NoHomogeneousVanishingOn u Ω ∨ NoHomogeneousVanishingOn u Ω' := by
  refine ⟨fun h => ?_, fun h => h.elim (·.mono Set.subset_union_left)
    (·.mono Set.subset_union_right)⟩
  by_contra! hn
  simp only [noHomogeneousVanishingOn_iff, not_forall] at hn
  obtain ⟨⟨m, p, hp, hpz, hp0⟩, n, q, hq, hqz, hq0⟩ := hn
  refine mul_ne_zero hp0 hq0 (h _ _ (hp.mul hq) fun a ha => ?_)
  rw [map_mul]
  exact ha.elim (fun ha => mul_eq_zero_of_left (hpz a ha) _)
    (fun ha => mul_eq_zero_of_right _ (hqz a ha))

/-- Taking all scalar multiples of the directions preserves the vanishing condition. -/
@[simp]
theorem noHomogeneousVanishingOn_univ_smul :
    NoHomogeneousVanishingOn u ((Set.univ : Set ℝ) • Ω) ↔ NoHomogeneousVanishingOn u Ω := by
  refine ⟨fun h m q hq hz => h m q hq ?_, fun h =>
    h.mono fun a ha => ⟨1, Set.mem_univ _, a, ha, one_smul ℝ a⟩⟩
  rintro _ ⟨t, -, a, ha, rfl⟩
  simpa [Pi.smul_def, smul_eq_mul, real_inner_smul_right, hz a ha] using
    hq.eval_smul t (fun i => ⟪u i, a⟫)

/-- On the union of the lines through the directions, one can test arbitrary polynomials. -/
theorem noHomogeneousVanishingOn_iff_forall_eq_zero_of_eval_univ_smul :
    NoHomogeneousVanishingOn u Ω ↔ ∀ q : MvPolynomial ι ℝ,
      (∀ a ∈ (Set.univ : Set ℝ) • Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0 := by
  refine ⟨fun h q hz => ?_, fun h => noHomogeneousVanishingOn_univ_smul.mp
    fun _ q _ => h q⟩
  rw [← sum_homogeneousComponent q]
  refine Finset.sum_eq_zero fun m _ => h m _ (homogeneousComponent_isHomogeneous m q) ?_
  intro a ha
  -- The degree-m component is the coefficient of t^m in the restriction to t • a.
  let x := fun i => ⟪u i, a⟫
  have he : aeval (fun i => Polynomial.C (x i) * Polynomial.X) q = 0 := by
    suffices ∀ t : ℝ, eval (0 + t • x) q = 0 by
      simpa only [Pi.zero_apply, map_zero, zero_add] using
        (aeval_C_add_C_mul_X_eq_zero_iff q 0 x).mpr this
    intro t
    simpa [x, Pi.smul_def, smul_eq_mul, real_inner_smul_right] using
      hz (t • a) ⟨t, Set.mem_univ _, a, ha, rfl⟩
  rw [← coeff_aeval_C_mul_X, he, Polynomial.coeff_zero]

/-- If no nonzero homogeneous polynomial in the coordinates of `u` vanishes on `Ω`, the same
holds in the coordinates of any other orthonormal basis `v` of `E`. -/
theorem NoHomogeneousVanishingOn.basis_change (h : NoHomogeneousVanishingOn u Ω)
    (v : OrthonormalBasis κ ℝ E) : NoHomogeneousVanishingOn v Ω := by
  intro m q hq hz
  refine hq.eq_zero_of_forall_eval_eq_zero fun y => ?_
  let a := ∑ i, y i • v i
  have ha := (u.pow_inner_mem_span_pow_inner_iff Ω a m).mpr fun p hp hpz => by
    rw [h m p hp hpz, map_zero]
  have hy : (fun j => ⟪v j, a⟫) = y := funext (v.orthonormal.inner_right_fintype y)
  simpa only [hy] using (v.pow_inner_mem_span_pow_inner_iff Ω a m).mp ha q hq hz

/-- The vanishing condition is independent of the orthonormal basis. -/
theorem noHomogeneousVanishingOn_basis_indep
    (u : OrthonormalBasis ι ℝ E)
    (v : OrthonormalBasis κ ℝ E) :
    NoHomogeneousVanishingOn u Ω ↔ NoHomogeneousVanishingOn v Ω :=
  ⟨(·.basis_change v), (·.basis_change u)⟩

end Vanishing

end OrthonormalBasis
