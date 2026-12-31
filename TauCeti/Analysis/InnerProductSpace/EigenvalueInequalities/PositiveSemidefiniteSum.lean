/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.PermutationOrbit
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic

import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.Positive.Superadditive

/-!
# Rotfel'd–Thompson majorization for positive semidefinite sums

`LinearMap.IsPositive.append_eigenvalues_mem_convexHull_eigenvalues_add` gives the
Rotfel'd–Thompson majorization for two positive semidefinite endomorphisms on a finite-dimensional
real or complex inner product space. As in `TauCeti.mem_convexHull_range_comp_perm_iff`, it
expresses majorization as membership in the convex hull of a permutation orbit.
-/

public section

open Module (finrank)
open TauCeti

namespace LinearMap.IsPositive

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {G H : E →ₗ[𝕜] E} {n : ℕ}

/-- **Rotfel'd–Thompson majorization.** For positive semidefinite `G` and `H`, their concatenated
eigenvalues lie in the convex hull of permutations of the eigenvalues of `G + H` padded with
zeros (Marshall–Olkin–Arnold, *Inequalities: Theory of Majorization and Its Applications*,
§9.G.1.b, p. 330). -/
theorem append_eigenvalues_mem_convexHull_eigenvalues_add (hG : G.IsPositive) (hH : H.IsPositive)
    (hn : finrank 𝕜 E = n) :
    Fin.append (hG.isSymmetric.eigenvalues hn) (hH.isSymmetric.eigenvalues hn) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (n + n)) ↦
        Fin.append ((hG.add hH).isSymmetric.eigenvalues hn) (0 : Fin n → ℝ) ∘ σ) := by
  have hpad := (IsWeaklyMajorizedBy.refl ((hG.add hH).isSymmetric.eigenvalues_antitone hn)
    ((hG.add hH).nonneg_eigenvalues hn)).append_zero n
  set x := Fin.append (hG.isSymmetric.eigenvalues hn) (hH.isSymmetric.eigenvalues hn)
  apply (mem_convexHull_range_comp_perm_iff hpad.antitone_right).2
  constructor
  · -- Superadditivity for the convex functions `x ↦ max (x - t) 0` controls the prefixes.
    intro k
    refine prefixSum_le_of_sum_max_sub_le hpad.antitone_right hpad.nonneg_right ?_ k
    intro t ht
    have hφ : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ max (x - t) 0) :=
      ((convexOn_id (convex_Ici (0 : ℝ))).add_const (-t)).sup
        (convexOn_const 0 (convex_Ici (0 : ℝ))) |>.congr
          (fun x _ ↦ by simp only [Pi.sup_apply, Pi.add_apply, id_eq, sub_eq_add_neg])
    have ht₀ : max (0 - t) 0 = 0 := max_eq_right (sub_nonpos.mpr ht)
    have hsum :=
      hG.sum_map_eigenvalues_add_sum_map_eigenvalues_le_sum_map_eigenvalues_add hH hn hφ ht₀.le
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sortDesc x) (fun i ↦ max (x i - t) 0)]
    simpa only [x, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, ht₀,
      Finset.sum_const_zero, add_zero] using hsum
  · simp only [x, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, ← IsSymmetric.re_trace_eq_sum_eigenvalues,
      map_add]

end LinearMap.IsPositive
