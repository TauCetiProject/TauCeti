/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.HomotopyEquiv
public import TauCeti.Algebra.Homology.Contraction.Perturbation

/-!
# Perturbations of a complex which contracts onto two adjacent degrees

Let `dM` be an endomorphism of a module `M` with a finite filtration `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = M`,
for instance the differential of a bounded complex, with `F q` the sum of the terms of degree less
than `q`. Suppose that `dM` contracts onto `dN` by a homotopy of degree at most one, and that the
image of the inclusion lies in `F 2`, the terms of degrees `0` and `1`. Then `dM` does not change,
up to homotopy equivalence, under any perturbation `δ` which lowers the degree by at least two:

* the operator `δ h` lowers the degree, so it is nilpotent and the basic perturbation lemma
  (`TauCeti.LinearSpecialContraction.perturb`) applies;
* `δ` vanishes on the image of the inclusion, so the perturbed differential of the retract is `dN`.

So both `dM + δ` and `dM` contract onto `dN`.

## Main results

* `TauCeti.LinearSpecialContraction.perturbedDifferential_eq_of_comp_incl_eq_zero`: a perturbation
  vanishing on the image of the inclusion does not change the differential of the retract.
* `TauCeti.LinearSpecialContraction.nonempty_linearHomotopyEquiv_add`: the homotopy equivalence
  between `dM + δ` and `dM`.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
* M. Crainic, *On the perturbation lemma, and deformations*, Section 2.
-/

public section

namespace TauCeti

namespace LinearSpecialContraction

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  {δ : Module.End R M}

/-- If the perturbation `δ` vanishes on the image of the inclusion, the perturbation lemma does not
change the differential of the retract. -/
theorem perturbedDifferential_eq_of_comp_incl_eq_zero (hU : IsUnit (1 + δ * c.homotopy))
    (h : δ ∘ₗ c.incl = 0) : c.perturbedDifferential δ = dN := by
  have hX := c.perturbationSeries_comp_homotopy_comp_assoc δ hU c.incl
  rw [h, LinearMap.comp_zero, LinearMap.comp_zero, zero_sub, zero_eq_neg] at hX
  rw [perturbedDifferential_def, hX, LinearMap.comp_zero, add_zero]

variable {F : ℕ → Submodule R M} {n : ℕ}

/-- If `δ` lowers a finite filtration by two steps and the homotopy raises it by at most one, then
`1 + δ h` is invertible. -/
theorem isUnit_one_add_mul_homotopy_of_map_le (hF₀ : F 0 = ⊥) (hFn : F n = ⊤)
    (hh : ∀ q, (F q).map c.homotopy ≤ F (q + 1)) (hδ : ∀ q, (F (q + 2)).map δ ≤ F q) :
    IsUnit (1 + δ * c.homotopy) := by
  have hmem (q : ℕ) : ∀ z ∈ F q, ((δ * c.homotopy) ^ q) z = 0 := by
    induction q with
    | zero => simp [hF₀]
    | succ q ih =>
      intro z hz
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (hδ q ⟨_, hh _ ⟨z, hz, rfl⟩, rfl⟩)
  exact Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ fun z ↦
    ⟨n, hmem n z (hFn ▸ Submodule.mem_top)⟩

/-- **Perturbing a complex which contracts onto two adjacent degrees.** Let `dM` contract onto `dN`,
and let `F 0 = 0 ≤ F 1 ≤ ⋯ ≤ F n = M` be a finite filtration such that the contracting homotopy
raises it by at most one step and the image of the inclusion lies in `F 2`. If `δ` lowers the
filtration by two steps and `dM + δ` has the same square as `dM`, then `dM + δ` and `dM` are
homotopy equivalent: both contract onto `dN`. -/
theorem nonempty_linearHomotopyEquiv_add (hF₀ : F 0 = ⊥) (hFn : F n = ⊤)
    (hh : ∀ q, (F q).map c.homotopy ≤ F (q + 1)) (hi : LinearMap.range c.incl ≤ F 2)
    (hδ : ∀ q, (F (q + 2)).map δ ≤ F q) (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    Nonempty (LinearHomotopyEquiv (dM + δ) dM) := by
  have hU := c.isUnit_one_add_mul_homotopy_of_map_le hF₀ hFn hh hδ
  have hδi : δ ∘ₗ c.incl = 0 := LinearMap.ext fun x ↦ by
    simpa [hF₀] using hδ 0 ⟨_, hi ⟨x, rfl⟩, rfl⟩
  have c' := c.perturb δ hsq hU
  rw [c.perturbedDifferential_eq_of_comp_incl_eq_zero hU hδi] at c'
  exact ⟨c'.toLinearContraction.toLinearHomotopyEquiv.symm.trans
    c.toLinearContraction.toLinearHomotopyEquiv⟩

end LinearSpecialContraction

end TauCeti
