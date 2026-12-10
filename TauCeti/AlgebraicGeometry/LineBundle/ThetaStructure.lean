/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Theta structures on sheaves of modules over a group scheme

Let `G` be a group scheme over a ring `R`, `L` a sheaf of modules on `G` and `X t`, `t ∈ H`,
global sections of `L` indexed by a finite abelian group `H` whose order is invertible in `R`.
A *theta structure* here, following grh-lean, is a coordinate form of the action of Mumford's
theta group on sections: the data of `R`-points `z s` of `G`, a subgroup `Lg` of `H` and
characters `c s` of `H` such that each map `y ↦ z s · y ^ (±1)` of `G` has an `R`-linear lift to
`L` sending the coordinate `X t` to `c s t • X (±(s + t))`, the coordinates indexed by `Lg` are
all equal to `X 0`, and the sum of `c s l ^ 2` over `l ∈ Lg` vanishes for `s ∉ Lg`.

The rigidity argument says that the coordinates are determined up to a common scalar by their
transformation law: if `T` sends some family `X' s`, constant on `Lg`, into the sections of `L`
so that `T (X' s) = U s (T (X' 0))`, where `U s` moves `X t` to `c s t • X (s + t)`, and the `X t`
span the sections of `L`, then `T (X' s) = a • X s` for one `a : R`. The proof applies the sum
of the `U (-l)`, `l ∈ Lg`, which projects every section onto the line through `X 0` and multiplies
`T (X' 0)` by the order of `Lg`. For a lift `T` of a morphism `f` this says that `f` matches the
coordinates: the isomorphism `f^* L' ≅ L` underlying `T` carries `f^* X' s` to `a • X s`.
The scalar `a` is not asserted to be a unit, and the rigidity results use neither the points `z`
nor the theta law, only the conditions on the characters `c`, on `Lg` and on the order of `H`.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsThetaStructure`: the coordinates `X : H → Γ(L, ⊤)` form a theta
  structure for the points `z`, the subgroup `Lg` and the characters `c`.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_eq_smul_of_intertwines`: a map that
  intertwines the shifts `U s` of the coordinates sends `X' s` to `a • X s` for one `a : R`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_pullback_iso_of_intertwines`: for a lift `T`
  of a morphism `f` with this property, the isomorphism `f^* L' ≅ L` underlying `T` carries the
  pull-back of every `X' s` to `a • X s`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §1, for the theta group of a line bundle and its action on sections.
* Compare `New.Variety.IsThetaStructure` and
  `New.Variety.IsThetaStructure.pull_eq_of_intertwines` (`Lib/Shimura/ThetaGroup`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  permalink
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaGroup.lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for theta structures and their rigidity.
-/

public section

open CategoryTheory MonoidalCategory Submodule

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G] {H : Type*}
  [AddCommGroup H]

/-- **Theta structures.** The global sections `X t`, `t ∈ H`, of a sheaf of modules `L` on a group
scheme `G` over `R`, indexed by a finite abelian group `H`, form a theta structure for the
`R`-points `z s` of `G`, the subgroup `Lg` of `H` and the characters `c s` of `H` when:
`c s (-t) = c t s`; for `m = ±1` the map `y ↦ z s · y ^ m` has an `R`-linear lift to `L` sending
`X t` to `c s t • X (m • (s + t))`; the coordinates indexed by `Lg` equal `X 0`; the order of `H`
is a unit of `R`; and for `s ∉ Lg` the sum of `c s l ^ 2` over `l ∈ Lg` vanishes. -/
structure IsThetaStructure [Finite H] (Lg : AddSubgroup H)
    (z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)) (L : G.left.Modules)
    (X : H → Γ(L, ⊤)) (c : H → AddChar H R) : Prop where
  /-- The symmetry `c s (-t) = c t s` of the characters. -/
  apply_neg_eq_swap (s t : H) : c s (-t) = c t s
  /-- The theta law: for `m = ±1` the map `y ↦ z s · y ^ m` has an `R`-linear lift to `L` that
  sends the coordinate `X t` to `c s t • X (m • (s + t))`. -/
  theta_law (m : ℤˣ) (s : H) : ∃ Φ : Γ(L, ⊤) →ₗ[R] Γ(L, ⊤),
    (((𝟙 G) ^ (m : ℤ)) ≫ (leftTranslation (z (.ofAdd s))).hom).left.IsSectionLift L L Φ ∧
      ∀ t : H, Φ (X t) = c s t • X ((m : ℤ) • (s + t))
  /-- The coordinates indexed by `Lg` all equal `X 0`. -/
  apply_eq_apply_zero (s : H) (hs : s ∈ Lg) : X s = X 0
  /-- The order of `H` is a unit of `R`. -/
  isUnit_card : IsUnit (Nat.card H : R)
  /-- For `s ∉ Lg` the sum of `c s l ^ 2` over `l ∈ Lg` vanishes. -/
  finsum_sq_eq_zero (s : H) (hs : s ∉ Lg) : ∑ᶠ l : Lg, c s l ^ 2 = 0

namespace IsThetaStructure

variable [Finite H] {Lg : AddSubgroup H} {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
  {L : G.left.Modules} {X : H → Γ(L, ⊤)} {c : H → AddChar H R}
  {U : H → Module.End R Γ(L, ⊤)}

/-- If `U t` sends `X l` to `c t l • X (t + l)`, then shifting a coordinate by `l ∈ Lg`
multiplies it by `c t (-l)`. -/
theorem apply_add_eq_smul_of_mem (h : IsThetaStructure Lg z L X c)
    (hU : ∀ s t : H, U s (X t) = c s t • X (s + t)) {l : H} (hl : l ∈ Lg) (t : H) :
    X (t + l) = c t (-l) • X t := by
  -- `U t` sends `X l = X 0` to `c t l • X (t + l)` and to `c t 0 • X t = X t`
  have h_Ut : c t (-l) • U t (X l) = c t (-l) • U t (X 0) := by
    rw [h.apply_eq_apply_zero l hl]
  rw [hU, hU, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one] at h_Ut
  simpa only [one_smul, add_zero] using h_Ut

/-- The sum of the `U (-l)`, `l ∈ Lg`, sends every coordinate into the line through `X 0`. -/
theorem sum_neg_apply_mem_span_singleton (h : IsThetaStructure Lg z L X c)
    (hU : ∀ s t : H, U s (X t) = c s t • X (s + t)) [Fintype Lg] (t : H) :
    (∑ l : Lg, U (-l)) (X t) ∈ R ∙ X 0 := by
  rw [LinearMap.sum_apply]
  by_cases ht : t ∈ Lg
  · -- every `X (-l + t)` is `X 0`
    refine sum_mem fun l _ ↦ ?_
    rw [hU, h.apply_eq_apply_zero _ (Lg.add_mem (Lg.neg_mem l.property) ht)]
    exact smul_mem _ _ (mem_span_singleton_self _)
  · -- the sum is `(∑ l, c t l ^ 2) • X t = 0`
    have h_term (l : Lg) : U (-l) (X t) = c t l ^ 2 • X t := by
      rw [hU, neg_add_eq_sub, sub_eq_add_neg, h.apply_add_eq_smul_of_mem hU (Lg.neg_mem l.property),
        neg_neg, smul_smul, ← h.apply_neg_eq_swap t (-l), neg_neg, sq]
    have h_sum := h.finsum_sq_eq_zero t ht
    rw [finsum_eq_sum_of_fintype] at h_sum
    rw [Finset.sum_congr rfl fun l _ ↦ h_term l, ← Finset.sum_smul, h_sum, zero_smul]
    exact zero_mem _

/-- **Rigidity of theta structures.** Let the coordinates `X t` of a theta structure span the
global sections of `L`, and let `U s` send `X t` to `c s t • X (s + t)`. If `X' : H → V` is
constant on `Lg` and `T : V → Γ(L, ⊤)` intertwines, `T (X' s) = U s (T (X' 0))` for all `s`, then
`T (X' s) = a • X s` for a single `a : R`. No property of `T` is needed, nor
the theta law: the projection
`∑ l ∈ Lg, U (-l)` onto the line through `X 0` multiplies `T (X' 0)` by the order of `Lg`. -/
theorem exists_eq_smul_of_intertwines (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤) {V : Type*} {X' : H → V}
    (hX' : ∀ s ∈ Lg, X' s = X' 0) {T : V → Γ(L, ⊤)}
    (hU : ∀ s t : H, U s (X t) = c s t • X (s + t))
    (h_intertwine : ∀ s : H, T (X' s) = U s (T (X' 0))) :
    ∃ a : R, ∀ s : H, T (X' s) = a • X s := by
  classical
  have : Fintype Lg := Fintype.ofFinite Lg
  set P : Module.End R Γ(L, ⊤) := ∑ l : Lg, U (-l) with hP_def
  -- the coordinates span, so the image of `P` lies in the line through `X 0`
  have h_le : span R (Set.range X) ≤ (R ∙ X 0).comap P :=
    span_le.mpr (Set.forall_mem_range.mpr (h.sum_neg_apply_mem_span_singleton hU))
  have hP : P (T (X' 0)) ∈ R ∙ X 0 := h_le (h_span.ge mem_top)
  -- `U (-l) (T (X' 0)) = T (X' (-l)) = T (X' 0)`, so `P` multiplies `T (X' 0)` by `|Lg|`
  have hPT : P (T (X' 0)) = (Nat.card Lg : R) • T (X' 0) := by
    simp [hP_def, LinearMap.sum_apply, ← h_intertwine, hX' _ (Lg.neg_mem _),
      Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have h_unit : IsUnit (Nat.card Lg : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast Lg.card_addSubgroup_dvd_card) h.isUnit_card
  obtain ⟨a, ha⟩ : ∃ a : R, a • X 0 = T (X' 0) := by
    rw [← mem_span_singleton, ← smul_mem_iff_of_isUnit _ h_unit, ← hPT]
    exact hP
  refine ⟨a, fun s ↦ ?_⟩
  rw [h_intertwine, ← ha, map_smul, hU, AddChar.map_zero_eq_one, one_smul, add_zero]

/-- **Rigidity of theta structures, for lifts.** Let the coordinates `X t` of a theta structure
on `L` span the global sections of `L`, and let `U s` send `X t` to `c s t • X (s + t)`. Let
`T` be a lift of a morphism `f : G ⟶ Y` from a sheaf of modules `L'` on `Y` to `L`, and let
`X' : H → Γ(L', ⊤)` be constant on `Lg` with `T (X' s) = U s (T (X' 0))`. Then `f` matches the
coordinates up to a common scalar: some isomorphism `f^* L' ≅ L` carries the pull-back of every
`X' s` to `a • X s`, for a single `a : R`. This is the form here of the statement that `f^* L'`
and `L` are equal as linear systems; `a` is not asserted to be a unit. -/
theorem exists_pullback_iso_of_intertwines (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤) {Y : Scheme.{u}} {L' : Y.Modules} {X' : H → Γ(L', ⊤)}
    (hX' : ∀ s ∈ Lg, X' s = X' 0) {f : G.left ⟶ Y} {T : Γ(L', ⊤) → Γ(L, ⊤)}
    (hT : f.IsSectionLift L' L T) (hU : ∀ s t : H, U s (X t) = c s t • X (s + t))
    (h_intertwine : ∀ s : H, T (X' s) = U s (T (X' 0))) :
    ∃ (e : (Scheme.Modules.pullback f).obj L' ≅ L) (a : R), ∀ s : H,
      e.hom.app ⊤ (f.pullbackSectionsLE L' ⊤ ⊤ f.preimage_top.ge (X' s)) = a • X s := by
  obtain ⟨e, he⟩ := Scheme.Hom.isSectionLift_iff.mp hT
  obtain ⟨a, ha⟩ := h.exists_eq_smul_of_intertwines h_span hX' hU h_intertwine
  exact ⟨e, a, fun s ↦ (he (X' s)).symm.trans (ha s)⟩

end IsThetaStructure

end TauCeti.AlgebraicGeometry
