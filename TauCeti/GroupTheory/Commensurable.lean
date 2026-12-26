/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.GroupTheory.Index.Pi

/-!
# Commensurators: the whole group, intersections, products, and injective homomorphisms

The commensurator of a subgroup `H` of `G` is all of `G` exactly when every conjugate `g H g⁻¹`
meets `H` in a subgroup of finite index in `H`. Commensurability of `g H g⁻¹` with `H` also asks
that `H ∩ g H g⁻¹` have finite index in `g H g⁻¹`, but this second condition is the first one for
`g⁻¹`, conjugated by `g`, so only one direction has to be checked for each element.

This is the form in which the commensurator of `GL_n(ℤ_p)` in `GL_n(ℚ_p)` is computed: for each `g`
one exhibits a congruence subgroup of `GL_n(ℤ_p)` inside `g GL_n(ℤ_p) g⁻¹`.

An injective homomorphism `f : G →* G'` identifies the commensurator of `H` with the elements of
the range of `f` that commensurate `f(H)` in `G'`: conjugation by `f g` on `f(H)` is the image of
conjugation by `g` on `H`, and commensurability of images along an injective map is
commensurability of the subgroups. If `H` has finite index in its commensurator and the range of `f`
has finite index relative to the commensurator of `f(H)` (for instance, finite index in `G'`), then
`f(H)` has finite index in its commensurator. This is how the commensurator of a subgroup of
`PSL(2, ℝ)` is compared with the commensurator of its image in `PGL(2, ℝ)`, where the image of
`PSL(2, ℝ)` has index two.

Intersections of commensurable subgroups are commensurable: if `A, B` and `C, D` are
commensurable, so are `A ⊓ C` and `B ⊓ D`. Consequently an element commensurating both `L` and `H`
commensurates `L ⊓ H`, and since every subgroup lies in its own commensurator, `L` commensurates
`L ⊓ H` as soon as it commensurates `H`. This is how a level `L ⊓ U` cut out of a subgroup `L` by
a compact open subgroup `U` of a topological group is seen to be commensurated by `L`.

## Main results

* `Subgroup.Commensurable.commensurator_eq_top_iff`: `commensurator H = ⊤` if and only if
  `g H g⁻¹ ∩ H` has finite index in `H` for every `g`.
* `Subgroup.Commensurable.inf`: `A ⊓ C` and `B ⊓ D` are commensurable if `A, B` and `C, D` are.
* `Subgroup.conj_smul_prod`, `Subgroup.conj_smul_pi`: a conjugate of a product of subgroups is the
  product of the conjugates of the factors.
* `Subgroup.Commensurable.prod_iff`, `Subgroup.Commensurable.pi_iff`: products `H × H'` and
  `K × K'`, or finite products `∏ H i` and `∏ K i`, are commensurable exactly when their factors
  are.
* `Subgroup.Commensurable.commensurator_prod`, `Subgroup.Commensurable.commensurator_pi`: the
  commensurator of a product, or of a finite product, is the product of the commensurators.
* `Subgroup.Commensurable.isFiniteRelIndex_inf_left` and
  `Subgroup.Commensurable.isFiniteRelIndex_inf_right`: if `H` and `K` are commensurable, then
  `H ⊓ K` has finite index in both `H` and `K`.
* `Subgroup.le_commensurator`: `H ≤ commensurator H`.
* `Subgroup.commensurator_inf_commensurator_le_commensurator_inf`:
  `commensurator L ⊓ commensurator H ≤ commensurator (L ⊓ H)`.
* `Subgroup.Commensurable.comap_commensurator_map`: for injective `f`, the preimage of the
  commensurator of `f(H)` is the commensurator of `H`.
* `Subgroup.Commensurable.comap_commensurator_le`: for any `f : G →* G'`, the preimage of the
  commensurator of `H'` lies in the commensurator of the preimage of `H'`.
* `Subgroup.Commensurable.map_commensurator`: for injective `f`, the image of the commensurator of
  `H` is the part of the commensurator of `f(H)` lying in the range of `f`.
* `Subgroup.IsFiniteRelIndex.map_commensurator`: if `H` has finite index in its commensurator and
  `f` is injective with range of finite index relative to the commensurator of `f(H)`, then `f(H)`
  has finite index in its commensurator.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  it descends from https://github.com/lsernau/grh-lean): `Subgroup.Commensurable.inf` generalises
  the relative-index argument of the anonymous instance at the end of
  `src/Lib/Shimura/HeckeTower/Model.lean`, that `(levelGU n 𝔪).subgroupOf (levelGU n 𝔑)` has
  finite index, where each level is an intersection with `GU`.
-/

public section

open scoped Pointwise

namespace Subgroup

/-- **Conjugating a product of two subgroups** conjugates each factor by the corresponding
coordinate. -/
@[simp]
theorem conj_smul_prod {G G' : Type*} [Group G] [Group G'] (g : G × G') (H : Subgroup G)
    (H' : Subgroup G') :
    MulAut.conj g • H.prod H' = (MulAut.conj g.1 • H).prod (MulAut.conj g.2 • H') := by
  ext x
  simp [mem_pointwise_smul_iff_inv_smul_mem, mem_prod, MulAut.inv_def]

/-- **Conjugating a product of a family of subgroups** conjugates each factor by the corresponding
coordinate. The index type may be infinite, and only the coordinates in `I` are constrained. -/
@[simp]
theorem conj_smul_pi {ι : Type*} {X : ι → Type*} [∀ i, Group (X i)] (g : ∀ i, X i) (I : Set ι)
    (H : ∀ i, Subgroup (X i)) :
    MulAut.conj g • Subgroup.pi I H = Subgroup.pi I fun i ↦ MulAut.conj (g i) • H i := by
  ext x
  simp [mem_pointwise_smul_iff_inv_smul_mem, mem_pi, MulAut.inv_def]

end Subgroup

namespace Subgroup.Commensurable

variable {G : Type*} [Group G] {H : Subgroup G}

/-- **The commensurator of `H` is the whole group** exactly when, for every `g`, the conjugate
`g H g⁻¹` meets `H` in a subgroup of finite index in `H`. The other half of commensurability,
finite index in `g H g⁻¹`, follows by applying the condition to `g⁻¹`. -/
theorem commensurator_eq_top_iff :
    commensurator H = ⊤ ↔ ∀ g : G, (MulAut.conj g • H).IsFiniteRelIndex H := by
  refine ⟨fun h g ↦ ((commensurator_mem_iff H g).mp (h ▸ mem_top g)).1, fun h ↦ ?_⟩
  refine eq_top_iff.mpr fun g _ ↦ (commensurator_mem_iff H g).mpr ⟨h g, ?_⟩
  have hg := h g⁻¹
  rw [isFiniteRelIndex_iff_relIndex_ne_zero] at hg ⊢
  rwa [← relIndex_pointwise_smul (MulAut.conj g)⁻¹, inv_smul_smul, ← map_inv]

variable {G' : Type*} [Group G'] {f : G →* G'}

/-- Along an injective homomorphism `f`, an element `g` commensurates `H` exactly when `f g`
commensurates `f(H)`. -/
theorem comap_commensurator_map (hf : Function.Injective f) (H : Subgroup G) :
    (commensurator (H.map f)).comap f = commensurator H := by
  ext g
  have hconj : MulAut.conj (f g) • H.map f = (MulAut.conj g • H).map f := by
    ext x
    simp [pointwise_smul_def]
  rw [mem_comap, commensurator_mem_iff, commensurator_mem_iff, hconj, map_injective_iff hf]

/-- **Commensurating a preimage.** Along any homomorphism `f : G →* G'`, if `f g` commensurates a
subgroup `H'` of `G'`, then `g` commensurates its preimage `f⁻¹(H')`. -/
theorem comap_commensurator_le (f : G →* G') (H' : Subgroup G') :
    (commensurator H').comap f ≤ commensurator (H'.comap f) := by
  intro g hg
  have hconj : MulAut.conj g • H'.comap f = (MulAut.conj (f g) • H').comap f := by
    ext x
    simp [mem_pointwise_smul_iff_inv_smul_mem, MulAut.inv_def]
  rw [commensurator_mem_iff, hconj]
  exact ((commensurator_mem_iff H' (f g)).1 hg).comap f

/-- Along an injective homomorphism `f`, the image of the commensurator of `H` consists of the
elements of the range of `f` that commensurate `f(H)`. -/
theorem map_commensurator (hf : Function.Injective f) (H : Subgroup G) :
    (commensurator H).map f = f.range ⊓ commensurator (H.map f) := by
  rw [← map_comap_eq, comap_commensurator_map hf]

/-- **Intersections of commensurable subgroups are commensurable**: if `A` and `B` are
commensurable and `C` and `D` are commensurable, then so are `A ⊓ C` and `B ⊓ D`. -/
theorem inf {A B C D : Subgroup G} (hAB : Commensurable A B) (hCD : Commensurable C D) :
    Commensurable (A ⊓ C) (B ⊓ D) :=
  ⟨have := hAB.1; have := hCD.1
    .inf (isFiniteRelIndex_of_le_right A inf_le_left) (isFiniteRelIndex_of_le_right C inf_le_right),
  have := hAB.2; have := hCD.2
    .inf (isFiniteRelIndex_of_le_right B inf_le_left) (isFiniteRelIndex_of_le_right D inf_le_right)⟩

/-- **Commensurability of products**: `H × H'` and `K × K'` are commensurable exactly when `H, K`
and `H', K'` are. -/
@[simp]
theorem prod_iff {H K : Subgroup G} {H' K' : Subgroup G'} :
    Commensurable (H.prod H') (K.prod K') ↔ Commensurable H K ∧ Commensurable H' K' := by
  simp only [Commensurable, isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_prod, mul_ne_zero_iff]
  tauto

/-- **The commensurator of a product** `H × H'` is the product of the commensurators. -/
@[simp]
theorem commensurator_prod (H : Subgroup G) (H' : Subgroup G') :
    commensurator (H.prod H') = (commensurator H).prod (commensurator H') := by
  ext g
  rw [commensurator_mem_iff, conj_smul_prod, prod_iff, mem_prod, commensurator_mem_iff,
    commensurator_mem_iff]

section Pi

variable {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, Group (X i)]

/-- **Commensurability of finite products**: `∏ H i` and `∏ K i` are commensurable exactly when
`H i` and `K i` are for every `i`. -/
@[simp]
theorem pi_iff {H K : ∀ i, Subgroup (X i)} :
    Commensurable (Subgroup.pi Set.univ H) (Subgroup.pi Set.univ K) ↔
      ∀ i, Commensurable (H i) (K i) := by
  have := Fintype.ofFinite ι
  simp only [Commensurable, isFiniteRelIndex_iff_relIndex_ne_zero,
    TauCeti.subgroup_relIndex_pi_univ, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
    forall_and]

/-- **The commensurator of a finite product** `∏ H i` is the product of the commensurators. -/
@[simp]
theorem commensurator_pi (H : ∀ i, Subgroup (X i)) :
    commensurator (Subgroup.pi Set.univ H) = Subgroup.pi Set.univ fun i ↦ commensurator (H i) := by
  ext g
  rw [commensurator_mem_iff, conj_smul_pi, pi_iff, mem_pi]
  simp only [Set.mem_univ, true_implies, commensurator_mem_iff]

end Pi

/-- If `H` and `K` are commensurable, then `H ⊓ K` has finite index in `H`. -/
@[to_additive /-- If `H` and `K` are commensurable, then `H ⊓ K` has finite index in `H`. -/]
theorem isFiniteRelIndex_inf_left {K : Subgroup G} (h : Commensurable H K) :
    (H ⊓ K).IsFiniteRelIndex H :=
  ⟨by rw [inf_relIndex_left]; exact h.right.relIndex_ne_zero⟩

/-- If `H` and `K` are commensurable, then `H ⊓ K` has finite index in `K`. -/
@[to_additive /-- If `H` and `K` are commensurable, then `H ⊓ K` has finite index in `K`. -/]
theorem isFiniteRelIndex_inf_right {K : Subgroup G} (h : Commensurable H K) :
    (H ⊓ K).IsFiniteRelIndex K :=
  ⟨by rw [inf_relIndex_right]; exact h.left.relIndex_ne_zero⟩

end Subgroup.Commensurable

namespace Subgroup

open Subgroup.Commensurable

variable {G : Type*} [Group G]

/-- **A subgroup lies in its own commensurator**: conjugation by an element of `H` fixes `H`. -/
theorem le_commensurator (H : Subgroup G) : H ≤ commensurator H := fun g hg ↦
  (commensurator_mem_iff H g).mpr (by simpa only [conj_smul_eq_self_of_mem hg] using .refl H)

/-- **The commensurator of an intersection**: an element commensurating both `L` and `H` also
commensurates `L ⊓ H`. -/
theorem commensurator_inf_commensurator_le_commensurator_inf (L H : Subgroup G) :
    commensurator L ⊓ commensurator H ≤ commensurator (L ⊓ H) := fun g hg ↦ by
  rw [commensurator_mem_iff, smul_inf]
  exact ((commensurator_mem_iff L g).mp (mem_inf.mp hg).1).inf
    ((commensurator_mem_iff H g).mp (mem_inf.mp hg).2)

end Subgroup

namespace Subgroup.IsFiniteRelIndex

open Subgroup.Commensurable

variable {G G' : Type*} [Group G] [Group G'] {H : Subgroup G} {f : G →* G'}

/-- If `H` has finite index in its commensurator and `f` is injective with range of finite index
relative to the commensurator of `f(H)`, then `f(H)` has finite index in its commensurator. -/
theorem map_commensurator (hH : H.IsFiniteRelIndex (commensurator H))
    (hf : Function.Injective f) [hrange : f.range.IsFiniteRelIndex (commensurator (H.map f))] :
    (H.map f).IsFiniteRelIndex (commensurator (H.map f)) := by
  have hmap : (H.map f).IsFiniteRelIndex (f.range ⊓ commensurator (H.map f)) := by
    rw [← Commensurable.map_commensurator hf]
    exact hH.map f
  exact hmap.trans (hrange.inf inferInstance)

end Subgroup.IsFiniteRelIndex
