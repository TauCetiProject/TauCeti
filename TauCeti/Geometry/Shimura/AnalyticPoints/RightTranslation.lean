/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic

/-!
# Right translation on the analytic points of a Shimura variety

Let `(G, X)` be a pure Shimura datum, `g ∈ G(𝔸_f)`, and let `K` and `K'` be subgroups of `G(𝔸_f)`
with `g⁻¹ K g ≤ K'`. Since `a k g = a g (g⁻¹ k g)`, right multiplication by `g` on `G(𝔸_f)` induces
a map

`Sh_K(G, X) → Sh_{K'}(G, X)`, `[x, a]_K ↦ [x, a g]_{K'}`.

It is an open quotient map, and a homeomorphism when `K' = g⁻¹ K g`. For `g = 1` it is the
change-of-level map. Translation by `g` followed by translation by `h` is translation by `g h`, so
these maps give a right action of `G(𝔸_f)` on the tower of all levels.

The target level is allowed to be larger than `g⁻¹ K g`, so that the second leg
`Sh_{K ∩ g K g⁻¹} → Sh_K`, `[x, a] ↦ [x, a g]`, of a Hecke correspondence is one of these maps, and
so that the composition law needs no identification of `h⁻¹ (g⁻¹ K g) h` with `(g h)⁻¹ K (g h)`.

If `K` normalizes `K' ≤ K`, then `K` acts on `Sh_{K'}(G, X)` by right translations, and the fibres
of `Sh_{K'}(G, X) → Sh_K(G, X)` are the orbits of this action.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.rightTranslation`: the map `[x, a]_K ↦ [x, a g]_{K'}`.
* `TauCeti.Shimura.AnalyticPoints.rightTranslationHomeomorph`: right translation as a homeomorphism
  `Sh_K(G, X) ≃ₜ Sh_{K'}(G, X)` for `K' = g⁻¹ K g`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.rightTranslation_rightTranslation`: composition.
* `TauCeti.Shimura.AnalyticPoints.levelMap_rightTranslation`,
  `TauCeti.Shimura.AnalyticPoints.rightTranslation_levelMap`: right translation commutes with change
  of level.
* `TauCeti.Shimura.AnalyticPoints.isOpenQuotientMap_rightTranslation`: right translation is an open
  quotient map.
* `TauCeti.Shimura.AnalyticPoints.levelMap_eq_levelMap_iff`: the fibres of a change-of-level map
  `Sh_{K'}(G, X) → Sh_K(G, X)`, for `K` normalizing `K'`, are the orbits of `K`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 58–59.
-/

public section

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.AnalyticPoints

noncomputable section

variable {D : PureDatum} {K K' K'' : Subgroup D.FiniteAdelicPoints} {g h : D.FiniteAdelicPoints}

/-- **Right translation** by `g ∈ G(𝔸_f)`, for levels with `g⁻¹ K g ≤ K'`: the map
`Sh_K(G, X) → Sh_{K'}(G, X)`, `[x, a]_K ↦ [x, a g]_{K'}`. -/
def rightTranslation (g : D.FiniteAdelicPoints) (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') :
    AnalyticPoints D K → AnalyticPoints D K' :=
  lift (fun x a ↦ mk K' x (a * g)) fun q x a k hk ↦ by
    rw [← mk_smul_smul q x (a * g), ← mk_mul_of_mem _ (q • (a * g)) (hg k hk)]
    simp only [AdelicPoints.rational_smul_def, mul_assoc, mul_inv_cancel_left]

/-- Right translation by `g` sends `[x, a]_K` to `[x, a g]_{K'}`. -/
@[simp]
theorem rightTranslation_mk (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') (x : D.Point)
    (a : D.FiniteAdelicPoints) : rightTranslation g hg (mk K x a) = mk K' x (a * g) :=
  lift_mk _ _ x a

/-! ### The action laws -/

/-- Right translation by `1` is the change-of-level map. -/
@[simp]
theorem rightTranslation_one (h₁ : ∀ k ∈ K, 1⁻¹ * k * 1 ∈ K') :
    rightTranslation (D := D) 1 h₁ = levelMap fun k hk ↦ by simpa using h₁ k hk := by
  ext x a
  simp

/-- Right translation by `g` followed by right translation by `h` is right translation by `g h`. -/
@[simp]
theorem rightTranslation_rightTranslation (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (hh : ∀ k ∈ K', h⁻¹ * k * h ∈ K'') (s : AnalyticPoints D K) :
    rightTranslation h hh (rightTranslation g hg s) =
      rightTranslation (g * h) (fun k hk ↦ by simpa [mul_assoc] using hh _ (hg k hk)) s := by
  cases s
  simp [mul_assoc]

/-- Right translation followed by a change of level is right translation to the larger level. -/
@[simp]
theorem levelMap_rightTranslation (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') (hK : K' ≤ K'')
    (s : AnalyticPoints D K) :
    levelMap hK (rightTranslation g hg s) = rightTranslation g (fun k hk ↦ hK (hg k hk)) s := by
  cases s
  simp

/-- A change of level followed by right translation is right translation from the smaller level. -/
@[simp]
theorem rightTranslation_levelMap (hK : K'' ≤ K) (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (s : AnalyticPoints D K'') :
    rightTranslation g hg (levelMap hK s) = rightTranslation g (fun k hk ↦ hg k (hK hk)) s := by
  cases s
  simp

/-- Right translation by an element `g` of the target level is the change-of-level map. -/
theorem rightTranslation_of_mem (hg : g ∈ K') (hK : K ≤ K') :
    rightTranslation (D := D) g (fun _ hk ↦ mul_mem (mul_mem (inv_mem hg) (hK hk)) hg) =
      levelMap hK := by
  ext x a
  rw [rightTranslation_mk, levelMap_mk, mk_mul_of_mem x a hg]

/-! ### Topology -/

/-- Right translations are open quotient maps; in particular they are continuous and surjective. -/
theorem isOpenQuotientMap_rightTranslation (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') :
    IsOpenQuotientMap (rightTranslation (D := D) g hg) :=
  (isOpenQuotientMap_mk K).of_comp_iff.1 <| by
    simpa only [Function.comp_def, rightTranslation_mk, Homeomorph.coe_mulRight, Prod.map, id] using
      (isOpenQuotientMap_mk K').comp
        (IsOpenQuotientMap.id.prodMap (Homeomorph.mulRight g).isOpenQuotientMap)

/-- **Right translation is a homeomorphism.** If `K' = g⁻¹ K g`, then `[x, a]_K ↦ [x, a g]_{K'}` is
a homeomorphism `Sh_K(G, X) ≃ₜ Sh_{K'}(G, X)`, with inverse right translation by `g⁻¹`. -/
def rightTranslationHomeomorph (g : D.FiniteAdelicPoints) (hg : ∀ k, g⁻¹ * k * g ∈ K' ↔ k ∈ K) :
    AnalyticPoints D K ≃ₜ AnalyticPoints D K' where
  toFun := rightTranslation g fun k ↦ (hg k).2
  invFun := rightTranslation g⁻¹ fun k hk ↦ (hg _).1 <| by simpa [mul_assoc] using hk
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp
  continuous_toFun := (isOpenQuotientMap_rightTranslation _).continuous
  continuous_invFun := (isOpenQuotientMap_rightTranslation _).continuous

/-- The homeomorphism of right translation is right translation. -/
@[simp]
theorem coe_rightTranslationHomeomorph (hg : ∀ k, g⁻¹ * k * g ∈ K' ↔ k ∈ K) :
    ⇑(rightTranslationHomeomorph g hg) = rightTranslation (D := D) g fun k ↦ (hg k).2 :=
  (rfl)

/-- The inverse of right translation by `g` is right translation by `g⁻¹`. -/
@[simp]
theorem rightTranslationHomeomorph_symm (hg : ∀ k, g⁻¹ * k * g ∈ K' ↔ k ∈ K) :
    (rightTranslationHomeomorph (D := D) g hg).symm = rightTranslationHomeomorph g⁻¹ fun k ↦ by
      rw [← hg]; simp [mul_assoc] :=
  Homeomorph.ext fun s ↦ (Homeomorph.symm_apply_eq _).2 <| by cases s; simp

/-! ### The fibres of the change-of-level maps -/

/-- **The fibres of a normal change of level.** If `K` normalizes `K' ≤ K`, then two points of
`Sh_{K'}(G, X)` have the same image in `Sh_K(G, X)` exactly when one is the right translate of the
other by an element of `K`. -/
theorem levelMap_eq_levelMap_iff (hK : K' ≤ K) (hn : ∀ k ∈ K, ∀ k' ∈ K', k⁻¹ * k' * k ∈ K')
    {s t : AnalyticPoints D K'} :
    levelMap hK t = levelMap hK s ↔ ∃ k, ∃ hk : k ∈ K, rightTranslation k (hn k hk) s = t := by
  cases s
  simp [levelMap_eq_mk_iff]

end

end TauCeti.Shimura.AnalyticPoints
