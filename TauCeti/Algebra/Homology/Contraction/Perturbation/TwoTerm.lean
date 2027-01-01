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

Let `dM` be an endomorphism of a module `M` with an exhaustive filtration
`0 = F 0 ≤ F 1 ≤ F 2 ≤ ⋯`, for instance the differential of a bounded below complex, with `F q` the
sum of the terms of degree less than `q`. Suppose that `dM` contracts onto `dN` by a homotopy of
degree at most one, and that the image of the inclusion lies in `F 2`, the terms of degrees `0` and
`1`. Then `dM` does not change, up to homotopy equivalence, under any perturbation `δ` which lowers
the degree by at least two:

* the operator `δ h` lowers the degree, so `1 + δ h` is invertible and the basic perturbation lemma
  (`TauCeti.LinearSpecialContraction.perturb`) applies;
* `δ` vanishes on the image of the inclusion, so the perturbed differential of the retract is `dN`
  (`TauCeti.LinearSpecialContraction.perturbedDifferential_eq_of_comp_incl_eq_zero`).

So both `dM + δ` and `dM` contract onto `dN`.

## Main results

* `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_map_le`: the invertibility of
  `1 + δ h`.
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

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  {δ : Module.End R M} {F : ℕ → Submodule R M}

/-- If `δ` lowers an exhaustive filtration by two steps and the homotopy raises it by at most one,
then `1 + δ h` is invertible. -/
theorem isUnit_one_add_mul_homotopy_of_map_le (hF₀ : F 0 = ⊥) (hF : ∀ x, ∃ n, x ∈ F n)
    (hh : ∀ q, (F q).map c.homotopy ≤ F (q + 1)) (hδ : ∀ q, (F (q + 2)).map δ ≤ F q) :
    IsUnit (1 + δ * c.homotopy) :=
  (Module.End.isUnit_iff _).2 <| Module.End.bijective_of_sub_mem_filtration hF₀ hF fun q z hz ↦ by
    simpa using hδ q ⟨_, hh _ ⟨z, hz, rfl⟩, rfl⟩

end Semiring

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  {δ : Module.End R M} {F : ℕ → Submodule R M}

/-- **Perturbing a complex which contracts onto two adjacent degrees.** Let `dM` contract onto `dN`,
and let `F 0 = 0 ≤ F 1 ≤ F 2 ≤ ⋯` be an exhaustive filtration of `M` such that the contracting
homotopy raises it by at most one step and the image of the inclusion lies in `F 2`. If `δ` lowers
the filtration by two steps and `dM + δ` has the same square as `dM`, then `dM + δ` and `dM` are
homotopy equivalent: both contract onto `dN`. -/
theorem nonempty_linearHomotopyEquiv_add (hF₀ : F 0 = ⊥) (hF : ∀ x, ∃ n, x ∈ F n)
    (hh : ∀ q, (F q).map c.homotopy ≤ F (q + 1)) (hi : LinearMap.range c.incl ≤ F 2)
    (hδ : ∀ q, (F (q + 2)).map δ ≤ F q) (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    Nonempty (LinearHomotopyEquiv (dM + δ) dM) := by
  have hU := c.isUnit_one_add_mul_homotopy_of_map_le hF₀ hF hh hδ
  have hδi : δ ∘ₗ c.incl = 0 := LinearMap.ext fun x ↦ by
    simpa [hF₀] using hδ 0 ⟨_, hi ⟨x, rfl⟩, rfl⟩
  have c' := c.perturb δ hsq hU
  rw [c.perturbedDifferential_eq_of_comp_incl_eq_zero hδi] at c'
  exact ⟨c'.toLinearContraction.toLinearHomotopyEquiv.symm.trans
    c.toLinearContraction.toLinearHomotopyEquiv⟩

end Ring

end LinearSpecialContraction

end TauCeti
