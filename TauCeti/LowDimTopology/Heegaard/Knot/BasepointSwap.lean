/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.Infinity

/-!
# Exchanging the two basepoints of the infinity knot complex

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram. The full infinity knot complex
(`TauCeti.LowDimTopology.Heegaard.Knot.Infinity`) has basis the cells `[x, i, j]`, and its
differential sends `[x, i, j]` to the sum of the cells `[y, i - n_w(D), j - n_z(D)]` over the
nonnegative domains `D` of Maslov index one from `x` to `y`. The domains counted do not depend on
the basepoints, so exchanging the roles of `w` and `z` exchanges the two indices:

* the knot coefficient of `(z, w)` is that of `(w, z)` with the variables `U` and `V` exchanged
  (`TauCeti.HeegaardRegionSystem.rename_swap_knotCoefficient`, in
  `TauCeti.LowDimTopology.Heegaard.Knot.Differential`);
* the exchange of indices `[x, i, j] ↦ [x, j, i]`
  (`TauCeti.HeegaardRegionSystem.knotInfinityIndexSwap`) intertwines the infinity knot differential
  of `(w, z)` with that of `(z, w)`
  (`TauCeti.HeegaardRegionSystem.knotInfinityDifferential_knotInfinityIndexSwap`), exchanges the
  shifts by `(a, b)` and `(b, a)`, and carries the chains over a set `S` of filtration levels to
  those over its reflection;
* it carries `CFK^∞` for an Alexander grading `A` of `(w, z)`, the chains on the cells with
  `j - i = A(x)`, onto `CFK^∞` for the Alexander grading `-A` of `(z, w)`
  (`TauCeti.HeegaardRegionSystem.knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff`,
  `TauCeti.HeegaardRegionSystem.map_knotInfinityIndexSwap_knotInfinityAlexanderSubmodule`); the
  condition `A(x) - A(y) = n_z(D) - n_w(D)` on domains becomes the same condition for `-A` with
  the basepoints exchanged.

So every statement about the first index `i`, which records the multiplicities at `w`, has a
counterpart for the second index `j`, which records those at `z`. For instance the subcomplex
`C{j ≤ 0}` of `CFK^∞` is carried onto the subcomplex `C{i ≤ 0}` of `CFK^∞` of the diagram with the
basepoints exchanged, which forgetting the second index identifies with `CF⁻` of the diagram
pointed at `z` alone (`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`). This is how the
horizontal maps of the knot surgery mapping cone are read
(`TauCeti.LowDimTopology.Heegaard.Knot.Surgery`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotInfinityIndexSwap`: the exchange of the two indices of the
  cells.

## Main results

* `TauCeti.HeegaardRegionSystem.knotInfinityDifferential_knotInfinityIndexSwap`: exchanging the
  indices intertwines the infinity knot differentials of `(w, z)` and `(z, w)`.
* `TauCeti.HeegaardRegionSystem.knotInfinityIndexSwap_mem_knotInfinityFiltration_iff`,
  `TauCeti.HeegaardRegionSystem.knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff` and
  `TauCeti.HeegaardRegionSystem.map_knotInfinityIndexSwap_knotInfinityAlexanderSubmodule`: it
  reflects the filtration levels and carries `CFK^∞` for `A` onto `CFK^∞` for `-A`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (the complex `CFK^∞` and the roles
  of the two basepoints).
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section Swap

variable (H) in
/-- The exchange of the two indices of the cells of the full infinity knot complex,
`[x, i, j] ↦ [x, j, i]`. It intertwines the infinity knot differential of the basepoints `(w, z)`
with that of `(z, w)`
(`TauCeti.HeegaardRegionSystem.knotInfinityDifferential_knotInfinityIndexSwap`). -/
noncomputable def knotInfinityIndexSwap :
    (H.Generator × ℤ × ℤ →₀ ZMod 2) ≃ₗ[ZMod 2] H.Generator × ℤ × ℤ →₀ ZMod 2 :=
  Finsupp.domLCongr ((Equiv.refl H.Generator).prodCongr (Equiv.prodComm ℤ ℤ))

/-- Exchanging the indices sends `a [x, i, j]` to `a [x, j, i]`. -/
@[simp]
theorem knotInfinityIndexSwap_single (x : H.Generator) (i j : ℤ) (a : ZMod 2) :
    H.knotInfinityIndexSwap (Finsupp.single (x, i, j) a) = Finsupp.single (x, j, i) a :=
  Finsupp.domLCongr_single _ _ _

/-- The coefficient of the exchange of a chain `c` at `[x, i, j]` is the coefficient of `c` at
`[x, j, i]`. -/
@[simp]
theorem knotInfinityIndexSwap_apply (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x : H.Generator)
    (i j : ℤ) :
    H.knotInfinityIndexSwap c (x, i, j) = c (x, j, i) := by
  simp [knotInfinityIndexSwap]

/-- Exchanging the indices twice is the identity. -/
@[simp]
theorem knotInfinityIndexSwap_knotInfinityIndexSwap (c : H.Generator × ℤ × ℤ →₀ ZMod 2) :
    H.knotInfinityIndexSwap (H.knotInfinityIndexSwap c) = c := by
  ext ⟨x, i, j⟩
  simp

/-- The exchange of the indices is its own inverse. -/
@[simp]
theorem knotInfinityIndexSwap_symm : H.knotInfinityIndexSwap.symm = H.knotInfinityIndexSwap :=
  LinearEquiv.ext fun c =>
    (LinearEquiv.symm_apply_eq _).mpr (knotInfinityIndexSwap_knotInfinityIndexSwap c).symm

/-- Exchanging the indices exchanges the shifts by `(a, b)` and by `(b, a)`. -/
@[simp]
theorem knotInfinityIndexSwap_knotInfinityShift (a b : ℤ) (c : H.Generator × ℤ × ℤ →₀ ZMod 2) :
    H.knotInfinityIndexSwap (H.knotInfinityShift a b c) =
      H.knotInfinityShift b a (H.knotInfinityIndexSwap c) := by
  ext ⟨x, i, j⟩
  simp

/-- Exchanging the indices of a chain placed at the level `(i, j)` places at the level `(j, i)` the
chain with the variables `U` and `V` exchanged. -/
theorem knotInfinityIndexSwap_knotInfinityLift (i j : ℤ)
    (c : H.Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    H.knotInfinityIndexSwap (H.knotInfinityLift i j c) =
      H.knotInfinityLift j i
        (Finsupp.mapRange (rename (Equiv.swap (0 : Fin 2) 1)) (map_zero _) c) := by
  refine LinearMap.congr_fun (f := H.knotInfinityIndexSwap.toLinearMap ∘ₗ H.knotInfinityLift i j)
    (g := H.knotInfinityLift j i ∘ₗ
      Finsupp.mapRange.linearMap (rename (Equiv.swap (0 : Fin 2) 1)).toLinearMap) ?_ c
  refine Finsupp.lhom_ext' fun y => linearMap_ext fun m => LinearMap.ext_ring ?_
  simp [rename_monomial]

/-- A chain with exchanged indices lies over a set `S` of filtration levels exactly when the chain
lies over the reflection of `S`. -/
theorem knotInfinityIndexSwap_mem_knotInfinityFiltration_iff {S : Set (ℤ × ℤ)}
    {c : H.Generator × ℤ × ℤ →₀ ZMod 2} :
    H.knotInfinityIndexSwap c ∈ H.knotInfinityFiltration S ↔
      c ∈ H.knotInfinityFiltration (Prod.swap ⁻¹' S) := by
  simp only [mem_knotInfinityFiltration_iff, Finsupp.mem_support_iff, Prod.forall,
    knotInfinityIndexSwap_apply, Set.mem_preimage, Prod.swap_prod_mk]
  exact ⟨fun h x i j hc => h x j i hc, fun h x i j hc => h x j i hc⟩

/-- **Exchanging the indices negates the Alexander grading.** A chain with exchanged indices lies
in `CFK^∞` for the Alexander grading `A` exactly when the chain lies in `CFK^∞` for `-A`. -/
@[simp]
theorem knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff {A : H.Generator → ℤ}
    {c : H.Generator × ℤ × ℤ →₀ ZMod 2} :
    H.knotInfinityIndexSwap c ∈ H.knotInfinityAlexanderSubmodule A ↔
      c ∈ H.knotInfinityAlexanderSubmodule (-A) := by
  simp only [mem_knotInfinityAlexanderSubmodule_iff, Finsupp.mem_support_iff, Prod.forall,
    knotInfinityIndexSwap_apply, Pi.neg_apply]
  refine ⟨fun h x i j hc => ?_, fun h x i j hc => ?_⟩
  · have := h x j i hc
    omega
  · have := h x j i hc
    omega

/-- Exchanging the indices carries `CFK^∞` for the Alexander grading `A` onto `CFK^∞` for `-A`. -/
theorem map_knotInfinityIndexSwap_knotInfinityAlexanderSubmodule (A : H.Generator → ℤ) :
    (H.knotInfinityAlexanderSubmodule A).map (H.knotInfinityIndexSwap : _ →ₗ[ZMod 2] _) =
      H.knotInfinityAlexanderSubmodule (-A) := by
  ext c
  rw [Submodule.mem_map_equiv, knotInfinityIndexSwap_symm,
    knotInfinityIndexSwap_mem_knotInfinityAlexanderSubmodule_iff]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **Exchanging the basepoints exchanges the indices.** The exchange of the indices
`[x, i, j] ↦ [x, j, i]` intertwines the infinity knot differential of the basepoints `(w, z)` with
that of `(z, w)`. -/
theorem knotInfinityDifferential_knotInfinityIndexSwap (c : H.Generator × ℤ × ℤ →₀ ZMod 2) :
    H.knotInfinityDifferential χ z w (H.knotInfinityIndexSwap c) =
      H.knotInfinityIndexSwap (H.knotInfinityDifferential χ w z c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single g a =>
    obtain ⟨x, i, j⟩ := g
    simp only [knotInfinityIndexSwap_single, knotInfinityDifferential_single, map_smul,
      knotInfinityIndexSwap_knotInfinityLift]
    congr 2
    ext y
    simp only [Finsupp.mapRange_apply, knotDifferential_single_apply, one_mul,
      rename_swap_knotCoefficient]

/-- **Exchanging the basepoints preserves `∂ ∘ ∂ = 0`.** The knot differential of the basepoints
`(z, w)` squares to zero exactly when that of `(w, z)` does. -/
theorem knotDifferential_comp_self_eq_zero_comm :
    H.knotDifferential χ z w ∘ₗ H.knotDifferential χ z w = 0 ↔
      H.knotDifferential χ w z ∘ₗ H.knotDifferential χ w z = 0 := by
  suffices key : ∀ a b : Basepoint, H.knotDifferential χ a b ∘ₗ H.knotDifferential χ a b = 0 →
      H.knotDifferential χ b a ∘ₗ H.knotDifferential χ b a = 0 from ⟨key z w, key w z⟩
  intro a b h
  rw [← knotInfinityDifferential_comp_self_eq_zero_iff] at h ⊢
  -- Every chain is the exchange of a chain, and the exchange intertwines the two differentials.
  refine LinearMap.ext fun c => ?_
  obtain ⟨c, rfl⟩ := H.knotInfinityIndexSwap.surjective c
  rw [LinearMap.comp_apply, knotInfinityDifferential_knotInfinityIndexSwap,
    knotInfinityDifferential_knotInfinityIndexSwap, ← LinearMap.comp_apply
      (H.knotInfinityDifferential χ a b), h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Swap

end HeegaardRegionSystem

end TauCeti
