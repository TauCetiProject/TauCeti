/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Augmentation.SumZero

/-!
# Representatives with restricted support of sum-zero coinvariants

Let a group `G` act on a set `S` and on a `k`-module `Y`, and let `Y[S]₀` be the sum-zero
subrepresentation of `S →₀ Y`. Let `D` be a subset of `S` which meets every orbit, such that every
element of `G` fixes a point of `D`. Then every element of `Y[S]₀` is congruent, modulo the kernel
of the quotient to coinvariants, to an element of `Y[S]₀` supported on `D`.

Neither hypothesis on `D` can be dropped. For trivial `G`, a set `S` of two points and `D` one of
them, the coinvariants of `Y[S]₀` are `Y`, while `0` is the only element of `Y[S]₀` supported on
`D`. For `G` of order two exchanging the two points of `S`, with `D` one point and `Y = ℤ` trivial,
the coinvariants of `Y[S]₀` have order two, and again `0` is the only element supported on `D`.

## Main results

* `Representation.exists_support_subset_sub_mem_coinvariantsKer`: representatives supported on `D`
  modulo the kernel of the quotient to coinvariants.

## References

* T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
  representations*, Invent. Math. 213 (2018), 271–369, arXiv:1501.01667v4, Lemma 3.3.2.
-/

public section

open Finsupp

namespace Representation

variable {k G S Y : Type*} [CommRing k] [Group G] [MulAction G S] [AddCommGroup Y] [Module k Y]
  (ρ : Representation k G Y)

/-- Let `D` meet every orbit of `S`, and let every element of `G` fix a point of `D`. Then every
sum-zero element of `S →₀ Y` is congruent, modulo the kernel of the quotient of the sum-zero
subrepresentation to its coinvariants, to a sum-zero element supported on `D`. -/
theorem exists_support_subset_sub_mem_coinvariantsKer {D : Set S}
    (hD : ∀ w : S, ∃ g : G, ∃ d ∈ D, g • d = w) (hfix : ∀ g : G, ∃ v ∈ D, g • v = v)
    (x : (sumZeroSubrepresentation S ρ).toSubmodule) :
    ∃ y : (sumZeroSubrepresentation S ρ).toSubmodule, ((y : S →₀ Y).support : Set S) ⊆ D ∧
      x - y ∈ Coinvariants.ker (sumZeroSubrepresentation S ρ).toRepresentation := by
  let τ := sumZeroSubrepresentation S ρ
  -- The elements `single w y - single v y` generate the sum-zero subrepresentation.
  -- In the next definition, `show` states the goal as membership in `τ`, for `simp`.
  let e (w v : S) (y : Y) : τ.toSubmodule :=
    ⟨single w y - single v y, show _ ∈ τ by simp [τ, sum_sub_index]⟩
  let N : Submodule k τ.toSubmodule :=
    (supported Y k D).comap τ.toSubmodule.subtype ⊔ Coinvariants.ker τ.toRepresentation
  have hsupp (z : τ.toSubmodule) (hz : (z : S →₀ Y) ∈ supported Y k D) : z ∈ N :=
    Submodule.mem_sup_left hz
  have he (v w : S) (hv : v ∈ D) (hw : w ∈ D) (y : Y) : e v w y ∈ N :=
    hsupp _ (sub_mem (single_mem_supported k y hv) (single_mem_supported k y hw))
  obtain ⟨d₀, hd₀, -⟩ := hfix 1
  have hgen (w : S) (y : Y) : e w d₀ y ∈ N := by
    obtain ⟨g, d, hd, rfl⟩ := hD w
    obtain ⟨v, hv, hgv⟩ := hfix g
    have hgv' : g⁻¹ • v = v := inv_smul_eq_iff.2 hgv.symm
    -- In `hz`, `show` reads the action of `τ` on the underlying element of `S →₀ Y`.
    have hz : τ.toRepresentation g⁻¹ (e (g • d) v y) = e d v (ρ g⁻¹ y) :=
      Subtype.ext <| show permFinsupp S ρ g⁻¹ (single (g • d) y - single v y) = _ by
        rw [map_sub, permFinsupp_single, permFinsupp_single, inv_smul_smul, hgv']
    have hsplit : e (g • d) d₀ y =
        -(τ.toRepresentation g⁻¹ (e (g • d) v y) - e (g • d) v y) +
          e d v (ρ g⁻¹ y) + e v d₀ y := by
      rw [hz]
      exact Subtype.ext <| by
        simp only [e, Submodule.coe_add, Submodule.coe_neg, AddSubgroupClass.coe_sub]
        abel
    rw [hsplit]
    exact add_mem (add_mem (neg_mem (Submodule.mem_sup_right (Coinvariants.sub_mem_ker _ _)))
      (he d v hd hv _)) (he v d₀ hv hd₀ _)
  have hx : x ∈ N := by
    have hsum : x = ∑ w ∈ (x : S →₀ Y).support, e w d₀ ((x : S →₀ Y) w) := by
      have h0 : ∑ w ∈ (x : S →₀ Y).support, (x : S →₀ Y) w = 0 :=
        (mem_sumZeroSubrepresentation_iff ρ).1 x.property
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      simp only [e]
      rw [Finset.sum_sub_distrib, ← single_finsetSum, h0, single_zero, sub_zero]
      exact (sum_single (x : S →₀ Y)).symm
    rw [hsum]
    exact sum_mem fun w _ ↦ hgen w _
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1 hx
  refine ⟨y, (mem_supported k _).1 hy, ?_⟩
  rwa [← h, add_sub_cancel_left]

end Representation
