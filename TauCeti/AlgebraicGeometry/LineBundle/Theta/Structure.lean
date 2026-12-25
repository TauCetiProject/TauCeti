/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Theta structures on line bundles over a group scheme

Let `G` be a group scheme over a ring `R`, `L` a line bundle on `G` and `X t`, `t ∈ H`, global
sections of `L` without common zero, indexed by a finite abelian group `H` whose order is
invertible in `R`.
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
`T (X' 0)` by the order of `Lg`. For a lift `T` of a morphism `f` from a line bundle `L'` this
says that `f` matches the coordinates: some isomorphism `f^* L' ≅ L` carries `f^* X' s` to
`a • X s`. When the `X' s` have no common zero, neither do their pull-backs, so `a`
is a unit on `G`. The rigidity results use the theta law only through the shift identity
`apply_add_eq_smul_of_mem` (the case `m = 1`), and use neither the points `z` directly nor any
property of `T`.

The trivial theta structure, the section `1` of the structure sheaf indexed by `Unit`, shows that
the conditions can be met.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsThetaStructure`: the coordinates `X : H → Γ(L.obj, ⊤)` form a theta
  structure for the points `z`, the subgroup `Lg` and the characters `c`.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.unit`: the section `1` of the structure sheaf is a
  theta structure for the trivial index group, so the predicate is satisfiable.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_add_left_eq_mul` and
  `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_zero_left_eq_one`: the characters of a theta
  structure form a bicharacter.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_neg_left_eq_apply_neg_right`: the symmetry
  `c (-s) t = c s (-t)` of the characters.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_eq_smul_of_intertwines`: a map that
  intertwines the shifts `U s` of the coordinates sends `X' s` to `a • X s` for one `a : R`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_pullback_iso_of_intertwines`: for a lift `T`
  of a morphism `f` with this property, some isomorphism `f^* L' ≅ L` carries the pull-back of
  every `X' s` to `a • X s`, where `a` is a unit on `G` if the `X' s` have no common zero.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §1, for the theta group of a line bundle and its action on sections.
* Compare `New.Variety.IsThetaStructure` and
  `New.Variety.IsThetaStructure.pull_eq_of_intertwines` (`Lib/Shimura/ThetaGroup`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  permalink
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaGroup.lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for theta structures and their rigidity.
  `IsThetaStructure.apply_add_left_eq_mul` and `IsThetaStructure.apply_zero_left_eq_one` are
  adapted from the same file, as part of the port of
  `New.Variety.IsThetaStructure.pull_eq_of_picClass_eq`.
-/

public section

open CategoryTheory MonoidalCategory Submodule

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G] {H : Type*}
  [AddCommGroup H]

/-- **Theta structures.** The global sections `X t`, `t ∈ H`, of a line bundle `L` on a group
scheme `G` over `R`, indexed by a finite abelian group `H`, form a theta structure for the
`R`-points `z s` of `G`, the subgroup `Lg` of `H` and the characters `c s` of `H` when:
`c s (-t) = c t s`; for `m = ±1` the map `y ↦ z s · y ^ m` has an `R`-linear lift to `L` sending
`X t` to `c s t • X (m • (s + t))`; the coordinates indexed by `Lg` equal `X 0`; the coordinates
have no common zero; the order of `H` is a unit of `R`; and for `s ∉ Lg` the sum of `c s l ^ 2`
over `l ∈ Lg` vanishes. -/
structure IsThetaStructure [Finite H] (Lg : AddSubgroup H)
    (z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)) (L : InvertibleSheaf G.left)
    (X : H → Γ(L.obj, ⊤)) (c : H → AddChar H R) : Prop where
  /-- The symmetry `c s (-t) = c t s` of the characters. -/
  apply_neg_eq_swap (s t : H) : c s (-t) = c t s
  /-- The theta law: for `m = ±1` the map `y ↦ z s · y ^ m` has an `R`-linear lift to `L` that
  sends the coordinate `X t` to `c s t • X (m • (s + t))`. -/
  theta_law (m : ℤˣ) (s : H) : ∃ Φ : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤),
    (((𝟙 G) ^ (m : ℤ)) ≫ (leftTranslation (z (.ofAdd s))).hom).left.IsSectionLift
      L.obj L.obj Φ ∧
      ∀ t : H, Φ (X t) = c s t • X ((m : ℤ) • (s + t))
  /-- The coordinates indexed by `Lg` all equal `X 0`. -/
  apply_eq_apply_zero (s : H) (hs : s ∈ Lg) : X s = X 0
  /-- The coordinates have no common zero: their nonvanishing loci cover `G`. -/
  iSup_nonvanishingLocus_eq_top : (⨆ t, L.obj.nonvanishingLocus (X t)) = ⊤
  /-- The order of `H` is a unit of `R`. -/
  isUnit_card : IsUnit (Nat.card H : R)
  /-- For `s ∉ Lg` the sum of `c s l ^ 2` over `l ∈ Lg` vanishes. -/
  finsum_sq_eq_zero (s : H) (hs : s ∉ Lg) : ∑ᶠ l : Lg, c s l ^ 2 = 0

namespace IsThetaStructure

/-- **The trivial theta structure.** The constant function `1`, a global section of the structure
sheaf of `G` regarded as a line bundle, is a theta structure for the trivial index group `Unit`,
the trivial points, `Lg = ⊤` and the trivial characters: pull-back of global functions is an
`R`-linear lift of every morphism of `G` over `Spec R`, and `1` vanishes nowhere. In particular
the predicate `IsThetaStructure` is satisfiable. -/
theorem unit : IsThetaStructure (H := Unit) ⊤ 1
    ⟨𝟙_ G.left.Modules, inferInstance⟩
    (fun _ ↦ (1 : Γ(G.left, ⊤))) (fun _ ↦ 1) where
  apply_neg_eq_swap _ _ := rfl
  theta_law m s := by
    set φ := (((𝟙 G) ^ (m : ℤ)) ≫
      (leftTranslation ((1 : Multiplicative Unit →* _) (.ofAdd s))).hom).left
    have hΦ := Scheme.Hom.isSectionLift_appTop φ
    refine ⟨hΦ.linearMap R, by rwa [hΦ.coe_linearMap], fun _ ↦ ?_⟩
    rw [hΦ.coe_linearMap]
    -- `𝟙_ G.left.Modules` is the structure sheaf regarded as a module over itself, whose sections
    -- are by definition the regular functions, so `Γ(𝟙_ G.left.Modules, ⊤) = Γ(G.left, ⊤)`
    -- definitionally (as in `Scheme.Modules.nonvanishingLocus_unit`) and `1` is a section of it.
    exact (map_one φ.appTop.hom).trans (one_smul R (_ : Γ(𝟙_ G.left.Modules, ⊤))).symm
  apply_eq_apply_zero _ _ := rfl
  iSup_nonvanishingLocus_eq_top := iSup_const.trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(G.left, ⊤))).trans G.left.basicOpen_one)
  isUnit_card := by simp
  finsum_sq_eq_zero _ hs := absurd (AddSubgroup.mem_top _) hs

variable [Finite H] {Lg : AddSubgroup H} {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)}
  {L : InvertibleSheaf G.left} {X : H → Γ(L.obj, ⊤)} {c : H → AddChar H R}
  {U : H → Module.End R Γ(L.obj, ⊤)}

/-- Shifting a coordinate of a theta structure by `l ∈ Lg` multiplies it by `c t (-l)`. -/
theorem apply_add_eq_smul_of_mem (h : IsThetaStructure Lg z L X c) {l : H} (hl : l ∈ Lg)
    (t : H) : X (t + l) = c t (-l) • X t := by
  -- the theta lift `Φ` for `t` sends `X l = X 0` to `c t l • X (t + l)` and to
  -- `c t 0 • X t = X t`
  obtain ⟨Φ, -, hΦ⟩ := h.theta_law 1 t
  have h_Φ : c t (-l) • Φ (X l) = c t (-l) • Φ (X 0) := by
    rw [h.apply_eq_apply_zero l hl]
  simp only [hΦ, Units.val_one, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_smul, add_zero] at h_Φ
  exact h_Φ

/-- The characters of a theta structure are multiplicative in the index as well:
`c (s + t) = c s * c t`. -/
theorem apply_add_left_eq_mul (h : IsThetaStructure Lg z L X c) (s t u : H) :
    c (s + t) u = c s u * c t u := by
  rw [← h.apply_neg_eq_swap u, neg_add, AddChar.map_add_eq_mul, h.apply_neg_eq_swap,
    h.apply_neg_eq_swap]

/-- The character of a theta structure indexed by `0` is trivial. -/
theorem apply_zero_left_eq_one (h : IsThetaStructure Lg z L X c) (t : H) : c 0 t = 1 := by
  rw [← neg_neg t, h.apply_neg_eq_swap, AddChar.map_zero_eq_one]

/-- The characters of a theta structure satisfy `c (-s) t = c s (-t)`. -/
theorem apply_neg_left_eq_apply_neg_right (h : IsThetaStructure Lg z L X c) (s t : H) :
    c (-s) t = c s (-t) := by
  calc c (-s) t = c (-s) (-(-t)) := by rw [neg_neg]
    _ = c (-t) (-s) := h.apply_neg_eq_swap _ _
    _ = c s (-t) := h.apply_neg_eq_swap _ _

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
      rw [hU, add_comm, h.apply_add_eq_smul_of_mem (Lg.neg_mem l.property)]
      simp [smul_smul, ← h.apply_neg_eq_swap t (-l), sq]
    have h_sum := h.finsum_sq_eq_zero t ht
    rw [finsum_eq_sum_of_fintype] at h_sum
    rw [Finset.sum_congr rfl fun l _ ↦ h_term l, ← Finset.sum_smul, h_sum, zero_smul]
    exact zero_mem _

/-- **Rigidity of theta structures.** Let the coordinates `X t` of a theta structure span the
global sections of `L`, and let `U s` send `X t` to `c s t • X (s + t)`. If `X' : H → V` is
constant on `Lg` and `T : V → Γ(L.obj, ⊤)` intertwines, `T (X' s) = U s (T (X' 0))` for all
`s`, then `T (X' s) = a • X s` for a single `a : R`. Here `T` is an arbitrary function. -/
theorem exists_eq_smul_of_intertwines (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤) {V : Type*} {X' : H → V}
    (hX' : ∀ s ∈ Lg, X' s = X' 0) {T : V → Γ(L.obj, ⊤)}
    (hU : ∀ s t : H, U s (X t) = c s t • X (s + t))
    (h_intertwine : ∀ s : H, T (X' s) = U s (T (X' 0))) :
    ∃ a : R, ∀ s : H, T (X' s) = a • X s := by
  -- No property of `T` is needed: the projection `∑ l ∈ Lg, U (-l)` onto the line through
  -- `X 0` multiplies `T (X' 0)` by the order of `Lg`.
  classical
  have : Fintype Lg := Fintype.ofFinite Lg
  set P : Module.End R Γ(L.obj, ⊤) := ∑ l : Lg, U (-l) with hP_def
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
  rw [h_intertwine, ← ha]
  rw [map_smul, hU]
  simp

/-- **Rigidity of theta structures, for lifts.** Let the coordinates `X t` of a theta structure
on `L` span the global sections of `L`, and let `U s` send `X t` to `c s t • X (s + t)`. Let
`T` be a lift of a morphism `f : G ⟶ Y` from a line bundle `L'` on `Y` to `L`, and let
`X' : H → Γ(L', ⊤)` be sections without common zero, constant on `Lg`, with
`T (X' s) = U s (T (X' 0))`. Then `f` matches the coordinates up to a unit: some isomorphism
`f^* L' ≅ L` carries the pull-back of every `X' s` to `a • X s`, for a single `a : R` whose image
in the global functions on `G` is a unit, since the pull-backs of the `X' s` have no common zero
on `G`. -/
theorem exists_pullback_iso_of_intertwines (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤) {Y : Scheme.{u}} {L' : InvertibleSheaf Y}
    {X' : H → Γ(L'.obj, ⊤)} (hX' : ∀ s ∈ Lg, X' s = X' 0)
    (hX'_top : (⨆ t, L'.obj.nonvanishingLocus (X' t)) = ⊤) {f : G.left ⟶ Y}
    {T : Γ(L'.obj, ⊤) → Γ(L.obj, ⊤)} (hT : f.IsSectionLift L'.obj L.obj T)
    (hU : ∀ s t : H, U s (X t) = c s t • X (s + t))
    (h_intertwine : ∀ s : H, T (X' s) = U s (T (X' 0))) :
    ∃ (e : (Scheme.Modules.pullback f).obj L'.obj ≅ L.obj) (a : R),
      IsUnit (Scheme.Modules.baseRingToGlobalSections R G.left a) ∧ ∀ s : H,
        e.hom.app ⊤ (f.pullbackSectionsLE L'.obj ⊤ ⊤ f.preimage_top.ge (X' s)) = a • X s := by
  obtain ⟨e, he⟩ := Scheme.Hom.isSectionLift_iff.mp hT
  obtain ⟨a, ha⟩ := h.exists_eq_smul_of_intertwines h_span hX' hU h_intertwine
  refine ⟨e, a, G.left.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x _ ↦ ?_,
    fun s ↦ (he (X' s)).symm.trans (ha s)⟩
  -- some `X' t` does not vanish at `f x`, so `a • X t` does not vanish at `x`
  obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp (hX'_top.ge (Set.mem_univ (f x)))
  have hx : x ∈ L.obj.nonvanishingLocus (a • X t) := by
    rw [← ha t, hT.nonvanishingLocus_apply]
    exact ht
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.nonvanishingLocus_smul] at hx
  exact (G.left.mem_basicOpen_top _ x).mp hx.1

end IsThetaStructure

end TauCeti.AlgebraicGeometry
