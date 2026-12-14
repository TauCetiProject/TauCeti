/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# Product equivalences for submodules

Mathlib's `Submodule.prodEquivOfIsCompl` identifies `p × q` with `E` when `q` is a complement of
`p`. This file records that it carries the horizontal subspace of `p × q`, the kernel of the second
projection, onto `p`, and that in finite dimension every subspace is carried onto the horizontal
subspace of a product `P × Q` of the complementary dimensions. Disjoint submodules also admit a
product equivalence onto their supremum.

## Main results

* `Submodule.prodEquivSupOfDisjoint`: addition identifies the product with the supremum.

* `Submodule.map_ker_snd_prodEquivOfIsCompl`: the splitting carries the kernel of the second
  projection onto `p`.
* `Submodule.exists_linearEquiv_map_eq_ker_snd`: a subspace of a finite-dimensional space is the
  preimage of the horizontal subspace `P × {0}` under a linear equivalence onto `P × Q`, as soon
  as `P` has its dimension and `P × Q` that of the space.
-/

public section

namespace Submodule

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The splitting of `E` along a complement of `p` carries the kernel of the second projection of
`p × q` onto `p`. -/
theorem map_ker_snd_prodEquivOfIsCompl (p q : Submodule R E) (h : IsCompl p q) :
    (LinearMap.ker (LinearMap.snd R p q)).map (prodEquivOfIsCompl p q h).toLinearMap = p := by
  ext v
  simp

/-- A subspace `p` of a finite-dimensional space `V` is carried onto the horizontal subspace
`P × {0}`, the kernel of the second projection, by some linear equivalence `V ≃ P × Q`, as soon as
`P` has the dimension of `p` and `P × Q` that of `V`. -/
theorem exists_linearEquiv_map_eq_ker_snd {K V P Q : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q] (p : Submodule K V)
    (hp : Module.finrank K p = Module.finrank K P)
    (hPQ : Module.finrank K P + Module.finrank K Q = Module.finrank K V) :
    ∃ L : V ≃ₗ[K] P × Q, p.map L.toLinearMap = LinearMap.ker (LinearMap.snd K P Q) := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  have hq' : Module.finrank K q = Module.finrank K Q := by
    have := Submodule.finrank_add_eq_of_isCompl hq
    omega
  let eP := LinearEquiv.ofFinrankEq p P hp
  let eQ := LinearEquiv.ofFinrankEq q Q hq'
  refine ⟨(prodEquivOfIsCompl p q hq).symm.trans (eP.prodCongr eQ), ?_⟩
  rw [LinearEquiv.coe_trans, Submodule.map_comp,
    (Submodule.map_symm_eq_iff _).2 (map_ker_snd_prodEquivOfIsCompl p q hq)]
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨x, y, rfl, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨eP.symm a, 0, rfl, by simp, by simp⟩

/-- Addition identifies the product of disjoint submodules with their supremum. -/
noncomputable def prodEquivSupOfDisjoint (p q : Submodule R E) (h : Disjoint p q) :
    (p × q) ≃ₗ[R] ↥(p ⊔ q) :=
  (LinearEquiv.ofInjective (p.subtype.coprod q.subtype)
    (by rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [h])).trans
      (LinearEquiv.ofEq _ _ (sup_eq_range p q).symm)

/-- The product-to-supremum equivalence acts by addition in the ambient module. -/
@[simp]
theorem coe_prodEquivSupOfDisjoint_apply (p q : Submodule R E) (h : Disjoint p q)
    (x : p × q) : (p.prodEquivSupOfDisjoint q h x : E) = (x.1 : E) + (x.2 : E) := by
  rfl

/-- In the ambient module, the product equivalence is the sum of the two inclusions. -/
@[simp]
theorem subtype_comp_prodEquivSupOfDisjoint (p q : Submodule R E) (h : Disjoint p q) :
    (p ⊔ q).subtype.comp (p.prodEquivSupOfDisjoint q h).toLinearMap =
      p.subtype.coprod q.subtype := by
  ext x <;> simp

/-- An element included from the left summand decomposes as that element and zero. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_left (p q : Submodule R E) (h : Disjoint p q)
    (x : p) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_left x) = (x, 0) := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff]
  simp

/-- An element included from the right summand decomposes as zero and that element. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_right (p q : Submodule R E) (h : Disjoint p q)
    (y : q) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_right y) = (0, y) := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff]
  simp

end Submodule
