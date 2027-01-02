/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation
import TauCeti.LinearAlgebra.Graded.Nilpotent

/-!
# The perturbation lemma for a double complex

Let `(i, p, h)` be a special contraction of `(M, d)` onto `(N, d')`, and let `δ` be a perturbation
of `d`. Suppose that `M` and `N` are graded by columns `ℳ a` and `𝒩 a`, that `i` has degree zero,
`δ` has degree `q` and `h` has degree `e`, in any additive monoid. The columns of `M` are submodules
over any semiring, which can differ from the one over which the maps are linear, and those of `N`
can be any subobjects. So the maps can be linear over an algebra and the columns only over its base.
Then `δ h` has degree `e + q` and `h δ` has degree `q + e`. If the columns span `M` and for every
`a` some column `ℳ (a + n (e + q))` vanishes, then `1 + δ h` is invertible, as the perturbation
lemma requires. If in addition a column that the terms of the series reach from the column `a`
vanishes, then on the column `a` each map of the perturbed contraction is a finite alternating sum.
The perturbed differential of `N` is

`d' + ∑ₗ (-1)ˡ p δ (h δ)ˡ i`.

The main example is the total module `M` of a double complex with anticommuting differentials `d`,
which preserves the columns, and `δ`, which lowers the column by one. Here `q = -1`, and `h`
preserves the columns, so `e = 0`. If the columns with `a < 0` vanish, then on the column `a` only
the terms with `l < a` contribute to the perturbed differential, and only those with `l ≤ a` to the
other three maps. If `p` preserves the columns as well, the term with index `l` of the differential
lowers the column by `l + 1` (`isHomogeneous_proj_comp_comp_pow_comp_incl`). When `N` is the
homology of the columns, `d'` is zero and the term with `l = 0` is the map `p δ i` that `δ` induces
on it.

If the columns are numbered in the opposite direction, so that `δ` raises the column by one and the
term with index `l` raises it by `l + 1`, take `q = 1` and `e = 0`. The column with index `a` in one
numbering has index `-a` in the other.

The signs depend on the convention `1 - i p = d h + h d` for contractions. With `h` replaced by `-h`
they all become `+`.

## Main results

* `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isHomogeneous`: `1 + δ h` is
  invertible if the columns span `M` and for every `a` some column `ℳ (a + n (e + q))` vanishes.
* `TauCeti.LinearSpecialContraction.perturbedDifferential_apply_eq_sum_of_mem_column`,
  `TauCeti.LinearSpecialContraction.perturb_incl_apply_eq_sum_of_mem_column`,
  `TauCeti.LinearSpecialContraction.perturb_proj_apply_eq_sum_of_mem_column` and
  `TauCeti.LinearSpecialContraction.perturb_homotopy_apply_eq_sum_of_mem_column`: if `1 + δ h` is
  invertible, the four maps of the perturbed contraction on the column `a` are finite sums over
  `l < k`, when the column of `M` that `δ (h δ)ᵏ i`, `(h δ)ᵏ i`, `(δ h)ᵏ` or `h (δ h)ᵏ` reaches from
  `a` vanishes.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Theorem (5.5.1) of Eisenbud and Schreyer and Corollary (5.5.2). The total differential
  there is `dᵥ ± dₕ`, and the sum is written without signs.
* M. Crainic, *On the perturbation lemma, and deformations*, arXiv:math/0403266v1, §§2.3(iii),
  2.4 and 3.2, with the opposite sign for the homotopy.
-/

public section

open Finset

namespace TauCeti.LinearSpecialContraction

variable {R S M N ι σN : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Semiring S] [Module S M] [SetLike σN N] [AddMonoid ι] {d δ : Module.End R M}
  {d' : Module.End R N} (c : LinearSpecialContraction d d') {ℳ : ι → Submodule S M} {𝒩 : ι → σN}
  {q e : ι}

-- `Module.End.mul_eq_comp` and `LinearMap.comp_apply` hold by definition. So `hh.comp hδ` gives the
-- degree of `h * δ` and `hδ.comp hh` that of `δ * h`, and a composite that vanishes at a vector can
-- be read as its factors applied one after the other.

/-- Suppose that `h` has degree `e` and `δ` has degree `q`, that the columns `ℳ a` span `M`, and
that for every `a` some column `ℳ (a + n (e + q))` vanishes. Then `1 + δ h` is invertible, as the
perturbation lemma requires. In a double complex `h` preserves the columns and `δ` lowers them by
one, so `(q, e) = (-1, 0)`, or `(1, 0)` for the opposite numbering of the columns. -/
theorem isUnit_one_add_mul_homotopy_of_isHomogeneous
    (hh : LinearMap.IsHomogeneous c.homotopy ℳ ℳ e) (hδ : LinearMap.IsHomogeneous δ ℳ ℳ q)
    (htop : ⨆ a, ℳ a = ⊤) (hbot : ∀ a, ∃ n : ℕ, ℳ (a + n • (e + q)) = ⊥) :
    IsUnit (1 + δ * c.homotopy) :=
  Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
    ((hδ.comp hh).exists_pow_apply_eq_zero htop hbot)

section Column

variable (hsq : (d + δ) ∘ₗ (d + δ) = d ∘ₗ d) (hU : IsUnit (1 + δ * c.homotopy))
  (hh : LinearMap.IsHomogeneous c.homotopy ℳ ℳ e) (hδ : LinearMap.IsHomogeneous δ ℳ ℳ q)
  {a : ι} {k : ℕ}
include hU hh hδ

/-- **The perturbed differential on a column.** Suppose that `i` has degree zero, `h` has degree `e`
and `δ` has degree `q`, and that `1 + δ h` is invertible, as in
`isUnit_one_add_mul_homotopy_of_isHomogeneous`. If the column `a + (k (q + e) + q)` of `M` vanishes,
then on the column `a` of `N` the perturbed differential is the finite sum
`d' + ∑ₗ (-1)ˡ p δ (h δ)ˡ i` over `l < k`. In a double complex `(q, e)` is `(-1, 0)` or `(1, 0)`,
and the column that has to vanish is `a - (k + 1)` or `a + (k + 1)`. -/
theorem perturbedDifferential_apply_eq_sum_of_mem_column (hbot : ℳ (a + (k • (q + e) + q)) = ⊥)
    (hi : LinearMap.IsHomogeneous c.incl 𝒩 ℳ 0) {y : N} (hy : y ∈ 𝒩 a) :
    c.perturbedDifferential δ y =
      d' y + ∑ l ∈ range k, (-1 : ℤ) ^ l • c.proj (δ (((c.homotopy * δ) ^ l) (c.incl y))) :=
  c.perturbedDifferential_apply_eq_sum δ hU
    ((hδ.comp (((hh.comp hδ).pow k).comp hi)).apply_eq_zero_of_eq_bot
      (by rwa [zero_add]) hy)

/-- Suppose that `i` has degree zero, `h` has degree `e` and `δ` has degree `q`, and that `1 + δ h`
is invertible. If the column `a + k (q + e)` of `M` vanishes, then on the column `a` of `N` the
perturbed inclusion is `∑ₗ (-1)ˡ (h δ)ˡ i`, where `l < k`. In a double complex `(q, e)` is `(-1, 0)`
or `(1, 0)`, and the column that has to vanish is `a - k` or `a + k`. -/
theorem perturb_incl_apply_eq_sum_of_mem_column (hbot : ℳ (a + k • (q + e)) = ⊥)
    (hi : LinearMap.IsHomogeneous c.incl 𝒩 ℳ 0) {y : N} (hy : y ∈ 𝒩 a) :
    (c.perturb δ hsq hU).incl y =
      ∑ l ∈ range k, (-1 : ℤ) ^ l • ((c.homotopy * δ) ^ l) (c.incl y) :=
  c.perturb_incl_apply_eq_sum δ hsq hU
    ((((hh.comp hδ).pow k).comp hi).apply_eq_zero_of_eq_bot (by rwa [zero_add]) hy)

/-- Suppose that `h` has degree `e` and `δ` has degree `q`, and that `1 + δ h` is invertible. If the
column `a + k (e + q)` vanishes, then on the column `a` the perturbed projection is
`∑ₗ (-1)ˡ p (δ h)ˡ`, where `l < k`. In a double complex `(q, e)` is `(-1, 0)` or `(1, 0)`, and the
column that has to vanish is `a - k` or `a + k`. -/
theorem perturb_proj_apply_eq_sum_of_mem_column (hbot : ℳ (a + k • (e + q)) = ⊥) {x : M}
    (hx : x ∈ ℳ a) :
    (c.perturb δ hsq hU).proj x =
      ∑ l ∈ range k, (-1 : ℤ) ^ l • c.proj (((δ * c.homotopy) ^ l) x) :=
  c.perturb_proj_apply_eq_sum δ hsq hU
    (((hδ.comp hh).pow k).apply_eq_zero_of_eq_bot hbot hx)

/-- Suppose that `h` has degree `e` and `δ` has degree `q`, and that `1 + δ h` is invertible. If the
column `a + (k (e + q) + e)` vanishes, then on the column `a` the perturbed homotopy is
`∑ₗ (-1)ˡ h (δ h)ˡ`, where `l < k`. In a double complex `(q, e)` is `(-1, 0)` or `(1, 0)`, and the
column that has to vanish is `a - k` or `a + k`. -/
theorem perturb_homotopy_apply_eq_sum_of_mem_column (hbot : ℳ (a + (k • (e + q) + e)) = ⊥) {x : M}
    (hx : x ∈ ℳ a) :
    (c.perturb δ hsq hU).homotopy x =
      ∑ l ∈ range k, (-1 : ℤ) ^ l • c.homotopy (((δ * c.homotopy) ^ l) x) :=
  c.perturb_homotopy_apply_eq_sum δ hsq hU
    ((hh.comp ((hδ.comp hh).pow k)).apply_eq_zero_of_eq_bot hbot hx)

end Column

end TauCeti.LinearSpecialContraction
