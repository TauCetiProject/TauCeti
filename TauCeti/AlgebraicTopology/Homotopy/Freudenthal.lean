/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Suspension
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.JamesReducedProduct.Connectivity
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.NDRPair

/-!
# The Freudenthal suspension theorem

Let `W` be a Hausdorff CW complex with basepoint `w₀`, all of whose cells other than the basepoint
have dimension at least `c ≥ 1`; for instance the sphere `Sᶜ`. The **Freudenthal suspension
theorem** says that the suspension homomorphism

`E : π_q(W, w₀) → π_{q+1}(ΣW)`

(`HomotopyGroup.suspension`) is an isomorphism for `1 ≤ q ≤ 2c - 2` and is surjective for
`q = 2c - 1` (`HomotopyGroup.bijective_suspension_of_cwComplex`,
`HomotopyGroup.surjective_suspension_of_cwComplex`).

The suspension homomorphism is induced by the meridians `W → Ω(ΣW)`, `x ↦ (s ↦ [x, s])`, up to the
loop-space shift, so the theorem says that the map of meridians is `(2c - 1)`-connected
(`TauCeti.ReducedSuspension.isNConnected_meridian_of_cwComplex`). This is read off the James
reduced product: up to the normalization of Moore loops to the unit interval, the map of meridians
is the restriction of the James map `J W → Ωᴹ(ΣW)` to the words with at most one letter. The James
map is a weak homotopy equivalence, and `J W` is obtained from the one-letter words by attaching
cells of dimension at least `2c`.

The hypothesis is on the cells of `W`, not only on its homotopy groups: it makes `W`
`(c - 1)`-connected, but a `(c - 1)`-connected CW complex may have cells of dimension below `c`.

If the map of meridians of a pointed Hausdorff space `W` is `(d + 1)`-connected and `W` is
`(d - 1)`-connected, for some `d ≥ 1`, then `π_{d+1}(ΣW) ≅ π_d(W, w₀)`, and the homotopy groups of
`ΣW` in lower degrees are trivial. So the loop space of the Postnikov section of `ΣW` which keeps
the homotopy groups up to dimension `d + 1` is a `K(π_d(W, w₀), d)`
(`TauCeti.ReducedSuspension.isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups`).

## Main results

* `TauCeti.ReducedSuspension.isNConnected_meridian_of_cwComplex`: the map of meridians
  `W → Ω(ΣW)` is `(2c - 1)`-connected.
* `HomotopyGroup.bijective_suspension_of_cwComplex`,
  `HomotopyGroup.surjective_suspension_of_cwComplex`: **the Freudenthal suspension theorem**.
* `TauCeti.ReducedSuspension.isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups`: the loop space
  of a Postnikov section of `ΣW` as an Eilenberg--Mac Lane space.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Corollary 4.24, for the theorem, and Section 4.J, for its relation to the James construction.
* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Topology.Homotopy
open scoped unitInterval

universe u

/-! ### The connectivity of the map of meridians -/

namespace TauCeti.ReducedSuspension

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] {w₀ : W} {c : ℕ}

/-- **The meridians of a CW complex are highly connected.** Let `W` be a Hausdorff CW complex all
of whose cells other than the basepoint have dimension at least `c ≥ 1`. Then the map of meridians
`W → Ω(ΣW)`, the unit of the suspension–loop adjunction, is `(2c - 1)`-connected. -/
theorem isNConnected_meridian_of_cwComplex
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c) :
    (meridian : C(W, Path (basepoint : ReducedSuspension W w₀) basepoint)).IsNConnected
      (2 * c - 1) := by
  -- A function on `W` vanishing exactly at the basepoint gives the durations of the Moore loops.
  obtain ⟨v, hv⟩ := (hasHomotopyExtensionProperty_singleton_of_cwComplex
    w₀).exists_continuousMap_nnreal_eq_zero_iff isClosed_singleton
  simp only [mem_singleton_iff] at hv
  -- The one-letter words are a copy of `W`.
  let ℓ : C(W, JamesReducedProduct W w₀) := ⟨JamesReducedProduct.letter, by fun_prop⟩
  have hℓ : (ℓ.codRestrict (JamesReducedProduct.filtration W w₀ 1)
      JamesReducedProduct.letter_mem_filtration_one).IsWeakHomotopyEquivalence :=
    JamesReducedProduct.isEmbedding_letter.isWeakHomotopyEquivalence_codRestrict (f := ℓ)
      JamesReducedProduct.filtration_one.symm _
  -- On them, the James map followed by the normalization of Moore loops is the map of meridians.
  have h := (MooreLoopSpace.homotopyEquivPath _).isWeakHomotopyEquivalence.isNConnected_comp_iff.2
    (hℓ.isNConnected_comp_iff'.2
      (JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal v hv hc hc₁ 1))
  convert h using 1
  ext w : 1
  simp [ℓ, -JamesReducedProduct.jamesMap_letter, JamesReducedProduct.toPath_jamesMap_letter]

end TauCeti.ReducedSuspension

/-! ### The suspension homomorphism -/

namespace HomotopyGroup

open TauCeti

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] {w₀ : W}
  {c n : ℕ}

/-- **The Freudenthal suspension theorem**, surjectivity. Let `W` be a Hausdorff CW complex all of
whose cells other than the basepoint have dimension at least `c`. Then the suspension homomorphism
`π_{n+1}(W, w₀) → π_{n+2}(ΣW)` is surjective for `n + 1 ≤ 2c - 1`. -/
theorem surjective_suspension_of_cwComplex
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hn : n + 2 ≤ 2 * c) :
    Function.Surjective (suspension W w₀ n) :=
  surjective_suspension (ReducedSuspension.isNConnected_meridian_of_cwComplex hc (by omega))
    (by omega)

/-- **The Freudenthal suspension theorem**. Let `W` be a Hausdorff CW complex all of whose cells
other than the basepoint have dimension at least `c`. Then the suspension homomorphism
`π_{n+1}(W, w₀) → π_{n+2}(ΣW)` is bijective for `n + 1 ≤ 2c - 2`. -/
theorem bijective_suspension_of_cwComplex
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hn : n + 3 ≤ 2 * c) :
    Function.Bijective (suspension W w₀ n) :=
  ⟨injective_suspension (ReducedSuspension.isNConnected_meridian_of_cwComplex hc (by omega))
    (by omega), surjective_suspension_of_cwComplex hc (by omega)⟩

end HomotopyGroup

/-! ### The loop space of a Postnikov section of a suspension -/

/-- **The loop space of a Postnikov section of `ΣW` is a `K(π_d(W, w₀), d)`**, for `d = n + 1`. Let
`W` be a pointed Hausdorff space with `π_j(W, w₀)` trivial for `j < d`, whose map of meridians
`W → Ω(ΣW)` is `(d + 1)`-connected, and let `P` be the Postnikov section of `ΣW` which keeps the
homotopy groups up to dimension `d + 1`. Then the loop space `Ω P` is an Eilenberg--Mac Lane space
`K(π_d(W, w₀), d)`, since `π_{d+1}(ΣW) ≅ π_d(W, w₀)` by suspension. -/
theorem TauCeti.ReducedSuspension.isEilenbergMacLaneSpace_loopSpace_killHomotopyGroups
    {W : Type u} [TopologicalSpace W] {w₀ : W} [T2Space W] {n : ℕ}
    (h : (meridian : C(W, Path (basepoint : ReducedSuspension W w₀) basepoint)).IsNConnected
      (n + 2)) (hW : ∀ j < n + 1, Subsingleton (π_ j W w₀)) :
    IsEilenbergMacLaneSpace (π_ (n + 1) W w₀) (n + 1)
      (Ω (killHomotopyGroups (n + 3) (TopCat.of (ReducedSuspension W w₀)) basepoint)
        (killHomotopyGroupsIncl (n + 3) _ _ basepoint)) (Path.refl _) := by
  refine (isEilenbergMacLaneSpace_killHomotopyGroups (n + 2) (TopCat.of (ReducedSuspension W w₀))
    basepoint fun k hk₀ hk ↦ ?_).loopSpace.of_mulEquiv
      (MulEquiv.ofBijective (HomotopyGroup.suspension W w₀ n)
        ⟨HomotopyGroup.injective_suspension h (by omega),
          HomotopyGroup.surjective_suspension h (by omega)⟩).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  exact subsingleton_homotopyGroup_succ (h.mono (by omega)) (hW j (by omega))
