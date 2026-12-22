/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle.Basic
import TauCeti.Data.ZMod.Induction

/-!
# Abelian three-cocycles on cyclic groups

Abelian `3`-cocycles on a cyclic group are determined up to gauge by their quadratic maps, and
indeed by the self-braiding of any generator. This is the injectivity half of the
Eilenberg–Mac Lane classification of abelian `3`-cocycles by quadratic maps, for cyclic groups.

The proof transports the cocycles to `ZMod n`, where it is a direct construction. If the
self-braiding of `1` is trivial, a hexagon equation shows that the products of `ω i j 1` over a
finite cyclic group `j : ZMod n` are trivial, so the recursion `u i (j + 1) = u i j * ω i j 1` has a
solution on `ZMod n`. The resulting `2`-cochain trivializes `ω`, by induction on the last variable.
The braiding corrected by `u` is then a bicharacter, which is trivial because it is trivial at
`(1, 1)`.

## Main statements

* `TauCeti.GradedObject.AbelianThreeCocycle.nonempty_gauge_iff_braid_self_eq`: abelian
  `3`-cocycles on a cyclic group are gauge equivalent exactly when they have the same self-braiding
  at a generator.
* `TauCeti.GradedObject.AbelianThreeCocycle.nonempty_gauge_iff_q_eq`: abelian `3`-cocycles on
  a cyclic group are gauge equivalent exactly when they have the same quadratic map.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
* The construction of the trivializing `2`-cochain generalizes the argument for `Fin 4` in the Lean
  project `fusion-implies-pivotal`, file `FusionImpliesPivotal/CyclicGauge.lean`.
-/

public section

namespace TauCeti.GradedObject.AbelianThreeCocycle

variable {n : ℕ} {I R : Type*} [AddCommGroup I] [CommMonoid R]

/-- If the self-braiding of `1` is trivial, the associator scalars `ω i j 1` multiply to `1` around
a finite cyclic group. -/
private lemma prod_ω_one [NeZero n] (c : AbelianThreeCocycle (ZMod n) R)
    (h : c.braid 1 1 = 1) (i : ZMod n) : ∏ j, c.ω i j 1 = 1 := by
  have shift (f : ZMod n → Rˣ) : ∏ j, f (j + 1) = ∏ j, f j :=
    Equiv.prod_comp (Equiv.addRight 1) f
  have one : ∏ j, c.ω 1 j 1 = 1 := by
    have hj (j : ZMod n) : c.ω 1 j 1 * c.braid 1 (j + 1) = c.braid 1 j := by
      have := c.hexagon_forward 1 j 1
      rw [h, mul_one] at this
      exact mul_right_cancel this
    have := Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hj j
    rwa [Finset.prod_mul_distrib, shift (c.braid 1), mul_eq_right] at this
  refine ZMod.two_sided_induction_on (P := fun i ↦ ∏ j, c.ω i j 1 = 1) i (by simp) fun i ↦ ?_
  have := Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦ c.cocycle i 1 j 1
  simp only [Finset.prod_mul_distrib, add_comm (1 : ZMod n), one, one_mul] at this
  rw [shift (c.ω i 1), shift (fun j ↦ c.ω i j 1)] at this
  rw [mul_right_cancel this]

/-- A `2`-cochain on a cyclic group solving the recursion given by `ω i j 1` trivializes the
`3`-cocycle `ω`. -/
private lemma coherence_of_recursion (c : TwistingCocycle (ZMod n) R) {u : ZMod n → ZMod n → Rˣ}
    (u_zero : ∀ i, u i 0 = 1) (u_succ : ∀ i j, u i (j + 1) = u i j * c.ω i j 1) (i j k : ZMod n) :
    u i j * u (i + j) k * c.ω i j k = u j k * u i (j + k) := by
  refine ZMod.two_sided_induction_on
    (P := fun k ↦ u i j * u (i + j) k * c.ω i j k = u j k * u i (j + k))
    k (by simp [u_zero]) fun k ↦ ?_
  have hc : c.ω (i + j) k 1 * c.ω i j (k + 1) =
      c.ω i j k * (c.ω j k 1 * c.ω i (j + k) 1) := by rw [c.cocycle, mul_comm]
  have hl : u i j * u (i + j) (k + 1) * c.ω i j (k + 1) =
      u i j * u (i + j) k * c.ω i j k * (c.ω j k 1 * c.ω i (j + k) 1) := by
    rw [u_succ, ← mul_assoc, mul_assoc _ (c.ω _ _ _), hc, ← mul_assoc]
  have hr : u j (k + 1) * u i (j + (k + 1)) =
      u j k * u i (j + k) * (c.ω j k 1 * c.ω i (j + k) 1) := by
    rw [← add_assoc, u_succ, u_succ, mul_mul_mul_comm]
  rw [hl, hr, mul_left_inj]

/-- An abelian `3`-cocycle on a cyclic group whose generator has trivial self-braiding is gauge
equivalent to the trivial one. -/
private lemma nonempty_gauge_one (c : AbelianThreeCocycle (ZMod n) R) (h : c.braid 1 1 = 1) :
    Nonempty (Gauge c 1) := by
  have hu (i : ZMod n) : ∃ u : ZMod n → Rˣ, u 0 = 1 ∧ ∀ j, u (j + 1) = u j * c.ω i j 1 :=
    ZMod.exists_forall_add_one_eq_add (M := Additive Rˣ) (fun j ↦ .ofMul (c.ω i j 1))
      (fun [NeZero n] ↦ by
        simpa only [ofMul_prod, ofMul_one] using congrArg Additive.ofMul (c.prod_ω_one h i))
  choose u u_zero u_succ using hu
  have coherence := coherence_of_recursion c.toTwistingCocycle u_zero u_succ
  let b (i j : ZMod n) : Rˣ := u i j * c.braid i j / u j i
  have b_add_left (i j k : ZMod n) : b (i + j) k = b i k * b j k := by
    have h₁ := congrArg Additive.ofMul (c.hexagon_reverse i j k)
    have h₂ := congrArg Additive.ofMul (coherence i j k)
    have h₃ := congrArg Additive.ofMul (coherence i k j)
    have h₄ := congrArg Additive.ofMul (coherence k i j)
    rw [add_comm k j] at h₃
    rw [add_comm k i] at h₄
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at h₁ h₂ h₃ h₄
    simp only [b, ofMul_mul, ofMul_div]
    linear_combination (norm := abel) h₁ + h₂ - h₃ + h₄
  have b_add_right (i j k : ZMod n) : b i (j + k) = b i j * b i k := by
    have h₁ := congrArg Additive.ofMul (c.braid_mul_braid_add_left j k i)
    have h₂ := congrArg Additive.ofMul (b_add_left j k i)
    apply Additive.ofMul.injective
    simp only [b, ofMul_mul, ofMul_div] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ - h₂
  have b_one_one : b 1 1 = 1 := by simp [b, h]
  have b_one (i : ZMod n) : b i 1 = 1 :=
    ZMod.two_sided_induction_on (P := fun i ↦ b i 1 = 1) i (by simpa using b_add_left 0 0 1)
      fun i ↦ by rw [b_add_left, b_one_one, mul_one]
  have b_eq (i j : ZMod n) : b i j = 1 :=
    ZMod.two_sided_induction_on (P := fun j ↦ b i j = 1) j (by simpa using b_add_right i 0 0)
      fun j ↦ by rw [b_add_right, b_one, mul_one]
  exact ⟨{
    toGauge := TwistingCocycle.Gauge.ofCochain _ _ u (by simpa using coherence)
    braid_comm i j := by
      simpa [TwistingCocycle.Gauge.ofCochain_u, u_zero, b, div_eq_one] using b_eq i j }⟩

/-- Abelian `3`-cocycles on a cyclic group are gauge equivalent exactly when a generator has the
same self-braiding for both. -/
theorem nonempty_gauge_iff_braid_self_eq {c d : AbelianThreeCocycle I R} {g : I}
    (hg : ∀ x, x ∈ AddSubgroup.zmultiples g) :
    Nonempty (Gauge c d) ↔ c.braid g g = d.braid g g := by
  refine ⟨fun ⟨a⟩ ↦ a.braid_self_eq g, fun h ↦ ?_⟩
  let e : ZMod (Nat.card I) ≃+ I := zmodAddEquivOfGenerator hg rfl
  obtain ⟨a⟩ := nonempty_gauge_one (c.comap e.toAddMonoidHom / d.comap e.toAddMonoidHom)
    (by simp [e, h])
  have b := (Gauge.ofDiv a).comap e.symm.toAddMonoidHom
  simp only [comap_comap, AddEquiv.toAddMonoidHom_eq_coe,
    AddEquiv.toAddMonoidHom_comp_toAddMonoidHom_symm, comap_id] at b
  exact ⟨b⟩

/-- Abelian `3`-cocycles on a cyclic group are gauge equivalent exactly when they have the same
quadratic map. -/
theorem nonempty_gauge_iff_q_eq [IsAddCyclic I] {c d : AbelianThreeCocycle I R} :
    Nonempty (Gauge c d) ↔ c.q = d.q := by
  refine ⟨fun ⟨a⟩ ↦ a.q_eq, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := I)
  exact (nonempty_gauge_iff_braid_self_eq hg).2 (by simpa using DFunLike.congr_fun h g)

end TauCeti.GradedObject.AbelianThreeCocycle
