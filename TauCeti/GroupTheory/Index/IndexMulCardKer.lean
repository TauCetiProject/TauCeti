/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Index.Comap

/-!
# The index of one map times the kernel order of another

For group homomorphisms `f : M →* N` and `g : D →* E` (or additive maps `M →+ N` and `D →+ E`) put

`Q(f, g) = #(N ⧸ f(M)) · #ker g`,

where the first factor is the number of cosets of the range, the order of the cokernel for abelian
groups.

For an isogeny `φ : A → B` of abelian varieties over a number field, `f` is the map of the
Mordell–Weil groups modulo torsion and `g` is the map of the divisible parts of the
Tate–Shafarevich groups. An infinite cokernel or kernel counts as `0`.

## Main results

* `MonoidHom.indexMulCardKer_ne_zero_iff`: `Q(f, g) ≠ 0` exactly when the range of `f` has
  finite index and the kernel of `g` is finite.
* `MonoidHom.indexMulCardKer_id`: `Q(id, id) = 1`.
* `MonoidHom.indexMulCardKer_comp`: `Q(f' ∘ f, g' ∘ g) = Q(f', g') · Q(f, g)` when
  `ker f' ≤ f(M)` and `ker g' ≤ g(D)`, for instance when `f'` is injective and `g` is surjective.
* `MonoidHom.indexMulCardKer_prodMap`: `Q(f × f', g × g') = Q(f, g) · Q(f', g')`.

## References

* Tim Dokchitser and Vladimir Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo
  squares*, Annals of Mathematics 172 (2010), 567–596, Definition 4.1 and Lemma 4.2 (1)–(3).
-/

public section

namespace MonoidHom

variable {M N P D E F : Type*} [Group M] [Group N] [Group P] [Group D] [Group E] [Group F]

/-- The product of the index of the range of `f : M →* N` and the order of the kernel of
`g : D →* E`. An infinite index or kernel counts as `0`. -/
@[to_additive indexMulCardKer
/-- The product of the index of the range of `f : M →+ N` and the order of the kernel
of `g : D →+ E`. An infinite index or kernel counts as `0`. -/]
noncomputable def indexMulCardKer (f : M →* N) (g : D →* E) : ℕ :=
  f.range.index * Nat.card g.ker

/-- `Q(f, g)` is the index of the range of `f` times the order of the kernel of `g`. -/
@[to_additive indexMulCardKer_def
/-- `Q(f, g)` is the index of the range of `f` times the order of the kernel of
`g`. -/]
theorem indexMulCardKer_def (f : M →* N) (g : D →* E) :
    f.indexMulCardKer g = f.range.index * Nat.card g.ker :=
  (rfl)

/-- `Q(f, g)` is nonzero exactly when the range of `f` has finite index and the kernel of `g` is
finite. -/
@[to_additive indexMulCardKer_ne_zero_iff
/-- `Q(f, g)` is nonzero exactly when the range of `f` has finite index and the kernel
of `g` is finite. -/]
theorem indexMulCardKer_ne_zero_iff (f : M →* N) (g : D →* E) :
    f.indexMulCardKer g ≠ 0 ↔ Finite (N ⧸ f.range) ∧ Finite g.ker := by
  rw [indexMulCardKer_def, mul_ne_zero_iff, Subgroup.index_ne_zero_iff_finite,
    Nat.card_ne_zero, and_iff_right (inferInstance : Nonempty g.ker)]

/-- `Q(id, id) = 1`. -/
@[to_additive (attr := simp) indexMulCardKer_id
/-- `Q(id, id) = 1`. -/]
theorem indexMulCardKer_id : (MonoidHom.id M).indexMulCardKer (MonoidHom.id D) = 1 := by
  unfold indexMulCardKer
  rw [range_eq_top_of_surjective _ Function.surjective_id, Subgroup.index_top, ker_id,
    Subgroup.card_bot, mul_one]

/-- **`Q` is multiplicative under composition** when the kernel of the outer map `f'` lies in the
range of `f` and the kernel of `g'` lies in the range of the inner map `g`. -/
@[to_additive indexMulCardKer_comp
/-- **`Q` is multiplicative under composition** when the kernel of the outer map `f'`
lies in the range of `f` and the kernel of `g'` lies in the range of the inner map `g`. -/]
theorem indexMulCardKer_comp (f : M →* N) {f' : N →* P} (g : D →* E) (g' : E →* F)
    (hf' : f'.ker ≤ f.range) (hg : g'.ker ≤ g.range) :
    (f'.comp f).indexMulCardKer (g'.comp g) = f'.indexMulCardKer g' * f.indexMulCardKer g := by
  unfold indexMulCardKer
  rw [range_comp, Subgroup.index_map, sup_eq_left.2 hf', ← comap_ker,
    Subgroup.natCard_comap_of_le_range g'.ker g hg]
  ac_rfl

/-- **`Q` is multiplicative under products.** -/
@[to_additive (attr := simp) indexMulCardKer_prodMap
/-- **`Q` is multiplicative under products.** -/]
theorem indexMulCardKer_prodMap {M' N' D' E' : Type*} [Group M'] [Group N'] [Group D'] [Group E']
    (f : M →* N) (f' : M' →* N') (g : D →* E) (g' : D' →* E') :
    (f.prodMap f').indexMulCardKer (g.prodMap g') =
      f.indexMulCardKer g * f'.indexMulCardKer g' := by
  unfold indexMulCardKer
  rw [range_prodMap, Subgroup.index_prod, ker_prodMap,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  ac_rfl

end MonoidHom
