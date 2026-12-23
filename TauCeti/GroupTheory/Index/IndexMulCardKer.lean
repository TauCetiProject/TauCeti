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

For additive maps `f : M →+ N` and `g : D →+ E` of abelian groups put

`Q(f, g) = #(N ⧸ f(M)) · #ker g`.

For an isogeny `φ : A → B` of abelian varieties over a number field, `f` is the map of the
Mordell–Weil groups modulo torsion and `g` is the map of the divisible parts of the
Tate–Shafarevich groups. An infinite cokernel or kernel counts as `0`.

## Main results

* `AddMonoidHom.indexMulCardKer_ne_zero_iff`: `Q(f, g) ≠ 0` exactly when the cokernel of `f` and
  the kernel of `g` are finite.
* `AddMonoidHom.indexMulCardKer_id`: `Q(id, id) = 1`.
* `AddMonoidHom.indexMulCardKer_comp`: `Q(f' ∘ f, g' ∘ g) = Q(f', g') · Q(f, g)` when
  `ker f' ≤ f(M)` and `ker g' ≤ g(D)`, for instance when `f'` is injective and `g` is surjective.
* `AddMonoidHom.indexMulCardKer_prodMap`: `Q(f × f', g × g') = Q(f, g) · Q(f', g')`.

## References

* Tim Dokchitser and Vladimir Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo
  squares*, Annals of Mathematics 172 (2010), 567–596, Definition 4.1 and Lemma 4.2 (1)–(3).
-/

public section

namespace AddMonoidHom

variable {M N P D E F : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

/-- The product `#(N ⧸ f(M)) · #ker g` for `f : M →+ N` and `g : D →+ E`. An infinite
cokernel or kernel counts as `0`. -/
noncomputable def indexMulCardKer (f : M →+ N) (g : D →+ E) : ℕ :=
  f.range.index * Nat.card g.ker

/-- `Q(f, g)` is the index of the range of `f` times the order of the kernel of `g`. -/
theorem indexMulCardKer_def (f : M →+ N) (g : D →+ E) :
    f.indexMulCardKer g = f.range.index * Nat.card g.ker :=
  (rfl)

/-- `Q(f, g)` is nonzero exactly when the cokernel of `f` and the kernel of `g` are finite. -/
theorem indexMulCardKer_ne_zero_iff (f : M →+ N) (g : D →+ E) :
    f.indexMulCardKer g ≠ 0 ↔ Finite (N ⧸ f.range) ∧ Finite g.ker := by
  rw [indexMulCardKer_def, mul_ne_zero_iff, AddSubgroup.index_ne_zero_iff_finite,
    Nat.card_ne_zero, and_iff_right (inferInstance : Nonempty g.ker)]

/-- `Q(id, id) = 1`. -/
@[simp]
theorem indexMulCardKer_id : (AddMonoidHom.id M).indexMulCardKer (AddMonoidHom.id D) = 1 := by
  unfold indexMulCardKer
  rw [range_eq_top_of_surjective _ Function.surjective_id, AddSubgroup.index_top, ker_id,
    AddSubgroup.card_bot, mul_one]

/-- **`Q` is multiplicative under composition** when the kernel of the outer map `f'` lies in the
range of `f` and the kernel of `g'` lies in the range of the inner map `g`. -/
theorem indexMulCardKer_comp (f : M →+ N) {f' : N →+ P} (g : D →+ E) (g' : E →+ F)
    (hf' : f'.ker ≤ f.range) (hg : g'.ker ≤ g.range) :
    (f'.comp f).indexMulCardKer (g'.comp g) = f'.indexMulCardKer g' * f.indexMulCardKer g := by
  unfold indexMulCardKer
  rw [range_comp, AddSubgroup.index_map, sup_eq_left.2 hf', ← comap_ker,
    AddSubgroup.natCard_comap_of_le_range g'.ker g hg]
  ac_rfl

/-- **`Q` is multiplicative under products.** -/
@[simp]
theorem indexMulCardKer_prodMap {M' N' D' E' : Type*} [AddCommGroup M'] [AddCommGroup N']
    [AddCommGroup D'] [AddCommGroup E'] (f : M →+ N) (f' : M' →+ N') (g : D →+ E)
    (g' : D' →+ E') :
    (f.prodMap f').indexMulCardKer (g.prodMap g') =
      f.indexMulCardKer g * f'.indexMulCardKer g' := by
  unfold indexMulCardKer
  rw [AddMonoidHom.range_prodMap, AddSubgroup.index_prod, ker_prodMap,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  ac_rfl

end AddMonoidHom
