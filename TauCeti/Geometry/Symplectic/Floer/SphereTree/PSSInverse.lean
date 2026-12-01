/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.MultipleCover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Logic.Relation

/-!
# Sphere trees at the endpoint of the PSS inverse identity

The Morse-side PSS inverse identity compares the composite of the two PSS maps with the identity
of the Morse complex of a Morse function `f` on a closed symplectic manifold `X` of real dimension
`2n`. At the end of its one-parameter family the Hamiltonian perturbation is switched off, and the
configurations are complete pseudoholomorphic spheres with two marked points, the first on the
unstable manifold `W^u(p)` and the second on the stable manifold `W^s(q)` of critical points `p`
and `q`. The rigid problem has `ind q - ind p = 2 c₁(A_end)` for the total sphere class `A_end`.
Away from the constant spheres, which give the identity, such configurations are trees of spheres,
and this file shows by a dimension count that their reduced strata have negative expected
dimension when the two marked values are distinct, on targets where `c₁` is nonnegative on the
classes of nonconstant spheres: positively monotone targets and spherically `c₁`-zero targets.

**Reduction to a chain.** The nonconstant components `v` of the tree have classes
`B v = m v • B' (ρ v)`, `m v`-fold covers of simple spheres `ρ v`, as for
`TauCeti.Floer.sphereTreeDimension`. Record which simple images pass through which points of `X`
by a relation `R`. The tree joins the two marked values through the simple images of its
components, so the two values are joined by a chain of steps through common simple images. This
chain can be reduced to one in which the simple images `s₁, …, s_r` are pairwise distinct and the
values `x₀, x₁, …, x_r` are pairwise distinct, `s_j` passing through `x_{j-1}` and `x_j`
(`Relation.reflTransGen_iff_exists_injective_chain`). In particular each retained image passes
through two distinct values of the chain, and `r ≥ 1` when the marked values are distinct.

**The dimension count.** The reduced stratum is cut out of the product of the moduli spaces of the
simple spheres `s_j`, each with two marked points, by the incidences of consecutive spheres at
`x₁, …, x_{r-1}` and the two Morse constraints at `x₀` and `x_r`. Its expected dimension is

`∑ⱼ (2n + 2 c₁(s_j) - 6) + 4r - 2n(r - 1) - (2n - ind p + ind q)`

(`TauCeti.Floer.pssInverseChainDimension`), which is
`2 (∑ⱼ c₁(s_j) - c₁(A_end)) - 2r` when `ind q - ind p = 2 c₁(A_end)`
(`TauCeti.Floer.pssInverseChainDimension_eq_of_sub_eq`). Each retained image is the image of a
component of the full tree, so if every component has nonnegative Chern number then
`∑ⱼ c₁(s_j) ≤ c₁(A_end)`, the off-chain components and the repeated images contributing
nonnegatively to `A_end = ∑ᵥ m v • B' (ρ v)`; hence the expected dimension is at most `-2r`
(`TauCeti.Floer.pssInverseChainDimension_le`). Together with the reduction this gives a reduced
chain of negative expected dimension for every tree joining distinct marked values
(`TauCeti.Floer.exists_injective_chain_pssInverseChainDimension_le`).

For instance on `ℂP¹`, where `n = 1`, a chain of one simple sphere of class `L` with `c₁(L) = 2`
and `A_end = L` has expected dimension `2 (2 - 2) - 2 = -2`.

These are statements about expected dimensions. That a stratum of negative expected dimension is
empty for generic data is the transversality of the evaluation maps of simple spheres, which is not
proved here. The case of coincident marked values is a separate argument through the closures of
the stable and unstable manifolds.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 6.1 (simple stable maps and the reduction of a stable
  map).
* S. Piunikhin, D. Salamon, M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

open Finset

namespace TauCeti.Floer

/-- The expected dimension of a reduced endpoint stratum of the PSS inverse identity, in a target
of real dimension `2n`: a chain of `r` simple spheres of Chern numbers `c j`, each with two marked
points, consecutive spheres meeting at a common marked value, the first value on the unstable
manifold of a critical point of Morse index `ip` and the last on the stable manifold of a critical
point of Morse index `iq`. It is the sum of the dimensions `2(n - 3) + 2 c j` of the
unparametrized spheres, plus two for each of the `2r` marked points, minus the codimension `2n` of
each of the `r - 1` incidences between consecutive spheres, minus the codimensions `2n - ip` and
`iq` of the two Morse constraints. -/
def pssInverseChainDimension (n : ℤ) {r : ℕ} (c : Fin r → ℤ) (ip iq : ℤ) : ℤ :=
  ∑ j, unmarkedVirtualDimension n 0 (c j) + 4 * r - 2 * n * (r - 1) - (2 * n - ip + iq)

theorem pssInverseChainDimension_def (n : ℤ) {r : ℕ} (c : Fin r → ℤ) (ip iq : ℤ) :
    pssInverseChainDimension n c ip iq =
      ∑ j, unmarkedVirtualDimension n 0 (c j) + 4 * r - 2 * n * (r - 1) - (2 * n - ip + iq) := by
  rw [pssInverseChainDimension]

/-- The expected dimension of a reduced endpoint stratum of the PSS inverse identity is twice the
total Chern number of its simple spheres, minus twice their number, minus the difference
`iq - ip` of the Morse indices. -/
theorem pssInverseChainDimension_eq (n : ℤ) {r : ℕ} (c : Fin r → ℤ) (ip iq : ℤ) :
    pssInverseChainDimension n c ip iq = 2 * ∑ j, c j - 2 * r - (iq - ip) := by
  simp_rw [pssInverseChainDimension, unmarkedVirtualDimension_def]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

/-- In the rigid problem, `iq - ip = 2 c₁(A_end)`, the expected dimension of a reduced endpoint
stratum of the PSS inverse identity is `2 (∑ⱼ c j - c₁(A_end)) - 2r`. -/
theorem pssInverseChainDimension_eq_of_sub_eq {n : ℤ} {r : ℕ} (c : Fin r → ℤ) {ip iq cEnd : ℤ}
    (hind : iq - ip = 2 * cEnd) :
    pssInverseChainDimension n c ip iq = 2 * (∑ j, c j - cEnd) - 2 * r := by
  rw [pssInverseChainDimension_eq, hind]
  ring

section Reduction

variable {G : Type*} [AddCommMonoid G] {ι κ : Type*} [Fintype ι]

/-- **The dimension count at the endpoint of the PSS inverse identity.** Let a tree of spheres of
total class `A_end = ∑ v, B v` consist of nonconstant components `v` of classes
`B v = m v • B' (ρ v)`, `m v`-fold covers of the simple spheres `ρ v`, each of nonnegative Chern
number. Let `s₁, …, s_r` be pairwise distinct simple images, each the image of some component.
If the Morse indices satisfy the rigid equation `iq - ip = 2 c₁(A_end)`, the reduced stratum of
the chain `s` has expected dimension at most `-2r`. -/
theorem pssInverseChainDimension_le {n : ℤ} (c : G →+ ℤ) {B : ι → G} {B' : κ → G} {m : ι → ℕ}
    {ρ : ι → κ} (hB : ∀ v, B v = m v • B' (ρ v)) (hm : ∀ v, 0 < m v)
    (hc : ∀ v, 0 ≤ c (B' (ρ v))) {r : ℕ} {s : Fin r → κ} (hs : Function.Injective s)
    (hsρ : ∀ j, ∃ v, ρ v = s j) {ip iq : ℤ} (hind : iq - ip = 2 * c (∑ v, B v)) :
    pssInverseChainDimension n (fun j ↦ c (B' (s j))) ip iq ≤ -2 * r := by
  classical
  choose u hu using hsρ
  have hu_inj : Function.Injective u := fun i j hij ↦ hs (by rw [← hu i, ← hu j, hij])
  -- The retained images contribute at most the whole tree to the total Chern number.
  have hsum : ∑ j, c (B' (s j)) ≤ c (∑ v, B v) := by
    calc ∑ j, c (B' (s j)) = ∑ v ∈ univ.image u, c (B' (ρ v)) := by
          rw [sum_image fun i _ j _ hij ↦ hu_inj hij]
          exact sum_congr rfl fun j _ ↦ by rw [hu]
      _ ≤ ∑ v ∈ univ.image u, (m v : ℤ) * c (B' (ρ v)) :=
          sum_le_sum fun v _ ↦ le_mul_of_one_le_left (hc v) (by exact_mod_cast hm v)
      _ ≤ ∑ v, (m v : ℤ) * c (B' (ρ v)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ ↦
            mul_nonneg (Int.natCast_nonneg _) (hc v)
      _ = c (∑ v, B v) := by simp [hB, map_sum, map_nsmul]
  rw [pssInverseChainDimension_eq_of_sub_eq _ hind]
  linarith

/-- **Reduced chains of negative expected dimension.** Let a tree of spheres of total class
`A_end = ∑ v, B v` consist of nonconstant components `v` of classes `B v = m v • B' (ρ v)`,
`m v`-fold covers of the simple spheres `ρ v`, each of nonnegative Chern number, and let `R w x`
say that the simple image `w` passes through the point `x`. If the tree joins two distinct marked
values `x₀ ≠ x₁` through its simple images and the Morse indices satisfy the rigid equation
`iq - ip = 2 c₁(A_end)`, then `x₀` and `x₁` are joined by a chain of `r ≥ 1` pairwise distinct
simple images through pairwise distinct values, whose reduced stratum has expected dimension at
most `-2r`, hence negative. -/
theorem exists_injective_chain_pssInverseChainDimension_le {X : Type*} {n : ℤ} (c : G →+ ℤ)
    {B : ι → G} {B' : κ → G} {m : ι → ℕ} {ρ : ι → κ} (hB : ∀ v, B v = m v • B' (ρ v))
    (hm : ∀ v, 0 < m v) (hρ : Function.Surjective ρ) (hc : ∀ v, 0 ≤ c (B' (ρ v)))
    (R : κ → X → Prop) {x₀ x₁ : X} (hx : x₀ ≠ x₁)
    (hR : Relation.ReflTransGen (fun x y ↦ ∃ w, R w x ∧ R w y) x₀ x₁) {ip iq : ℤ}
    (hind : iq - ip = 2 * c (∑ v, B v)) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X) (s : Fin r → κ), 0 < r ∧ Function.Injective x ∧
      Function.Injective s ∧ x 0 = x₀ ∧ x (Fin.last r) = x₁ ∧
        (∀ j : Fin r, R (s j) (x j.castSucc) ∧ R (s j) (x j.succ)) ∧
          pssInverseChainDimension n (fun j ↦ c (B' (s j))) ip iq ≤ -2 * r := by
  obtain ⟨r, x, s, hxinj, hsinj, hx0, hx1, hxs⟩ :=
    (Relation.reflTransGen_iff_exists_injective_chain R).1 hR
  refine ⟨r, x, s, Nat.pos_of_ne_zero fun hr ↦ hx ?_, hxinj, hsinj, hx0, hx1, hxs,
    pssInverseChainDimension_le c hB hm hc hsinj (fun j ↦ hρ (s j)) hind⟩
  subst hr
  rw [← hx0, ← hx1, Fin.last_zero]

end Reduction

end TauCeti.Floer
