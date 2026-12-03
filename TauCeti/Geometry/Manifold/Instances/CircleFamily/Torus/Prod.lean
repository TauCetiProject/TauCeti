/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus

/-!
# Products of families of tori

For finitely many positive period functions `p i : B → ℝ_{>0}`, the family
`TauCeti.TorusFamily p` has the torus `∀ i, AddCircle (p i b)` as its fiber over `b`. Given a
second family, of the period functions `q k : B' → ℝ_{>0}`, the product of the two families is
again a family of tori: over `B × B'`, with the factors indexed by `ι ⊕ κ` and the periods
`TauCeti.TorusFamily.prodPeriod p q`, which are `p i` read on the first base factor for `inl i` and
`q k` read on the second base factor for `inr k`. The torus over `(b, b')` is
`∀ j, AddCircle (prodPeriod p q j (b, b'))`, and splitting its factors into those indexed by `ι`
and by `κ` is a `C^n` diffeomorphism

`TorusFamily (prodPeriod p q) ≃ TorusFamily p × TorusFamily q`

(`TauCeti.TorusFamily.prodDiffeomorph`). Under it, the coordinate of the factor `inl i` is the
coordinate `i` of the first family read through the first projection of the base
(`TauCeti.TorusFamily.coord_fst_prodDiffeomorph`), and similarly for `inr k`. The fiberwise
rescalings are compatible with products: rescaling the product family from the periods
`prodPeriod p q` to `prodPeriod p' q'` is the product of the rescalings from `p` to `p'` and from
`q` to `q'` (`TauCeti.TorusFamily.prodDiffeomorph_rescale`).

## Main definitions

* `TauCeti.TorusFamily.prodPeriod p q`: the period functions of the product of the families of `p`
  and `q`, over `B × B'` and indexed by `ι ⊕ κ`.
* `TauCeti.TorusFamily.prodDiffeomorph p q IB IB' n`: the splitting
  `TorusFamily (prodPeriod p q) ≃ TorusFamily p × TorusFamily q`, a `C^n` diffeomorphism.

## Main results

* `TauCeti.TorusFamily.prodDiffeomorph_mk`, `TauCeti.TorusFamily.prodDiffeomorph_symm_mk`: the
  splitting on the torus over a base point.
* `TauCeti.TorusFamily.base_fst_prodDiffeomorph`, `TauCeti.TorusFamily.base_snd_prodDiffeomorph`:
  the base points of the factors of the splitting.
* `TauCeti.TorusFamily.coord_fst_prodDiffeomorph`,
  `TauCeti.TorusFamily.coord_snd_prodDiffeomorph`: coordinates of the factors.
* `TauCeti.TorusFamily.prodDiffeomorph_rescale`: the product law of the fiberwise rescalings.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B B' ι κ : Type*} (p : ι → B → PositivePeriod) (q : κ → B' → PositivePeriod)

/-- The period functions of the product of the families of `p` and `q`: over `B × B'`, indexed by
`ι ⊕ κ`, the period of the factor `inl i` is `p i` of the first base factor and that of `inr k` is
`q k` of the second. -/
@[expose] def prodPeriod : ι ⊕ κ → B × B' → PositivePeriod :=
  Sum.elim (fun i ↦ p i ∘ Prod.fst) (fun k ↦ q k ∘ Prod.snd)

/-- The periods of the factors `inl i` of the product family are those of the first family. -/
@[simp]
theorem prodPeriod_inl (i : ι) (b : B × B') : prodPeriod p q (.inl i) b = p i b.1 := (rfl)

/-- The periods of the factors `inr k` of the product family are those of the second family. -/
@[simp]
theorem prodPeriod_inr (k : κ) (b : B × B') : prodPeriod p q (.inr k) b = q k b.2 := (rfl)

/-- Split the torus over `(b, b')` of the product family into the tori over `b` and `b'` of the two
families, by the factors indexed by `ι` and by `κ`. -/
private def prodEquiv : TorusFamily (prodPeriod p q) ≃ TorusFamily p × TorusFamily q where
  toFun z := (⟨z.base.1, fun i ↦ z.point (.inl i)⟩, ⟨z.base.2, fun k ↦ z.point (.inr k)⟩)
  invFun w := ⟨(w.1.base, w.2.base),
    (Equiv.sumPiEquivProdPi fun j ↦ AddCircle (prodPeriod p q j (w.1.base, w.2.base) : ℝ)).symm
      (w.1.point, w.2.point)⟩
  left_inv z := by
    rcases z with ⟨b, x⟩
    exact congrArg (mk b) ((Equiv.sumPiEquivProdPi _).symm_apply_apply x)
  right_inv _ := (rfl)

section Manifold

variable [Fintype ι] [Fintype κ] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]
  {EB' HB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  (IB' : ModelWithCorners ℝ EB' HB') [TopologicalSpace B'] [ChartedSpace HB' B']

variable {n : ℕ∞ω}

/-- In normalized coordinates, the first factor of the splitting keeps the first base point and the
normalized angles of the factors indexed by `ι`. -/
private theorem normalization_fst_prodEquiv (z : TorusFamily (prodPeriod p q)) :
    normalization p IB n (prodEquiv p q z).1 =
      ((normalization _ (IB.prod IB') n z).1.1,
        fun i ↦ (normalization _ (IB.prod IB') n z).2 (.inl i)) := by
  refine Prod.ext ?_ ?_
  · rw [normalization_fst, normalization_fst]
    -- `prodEquiv` takes the base point of a factor to the matching projection of `z.base`.
    rfl
  · rw [normalization_snd, normalization_snd]
    -- `prodEquiv` keeps the angles of the matching factors, and `prodPeriod` on `.inl i` and
    -- `.inr k` reduces by `Sum.elim` to the periods of the factors (`prodPeriod_inl`,
    -- `prodPeriod_inr`), so both sides rescale the same angles by the same periods.
    rfl

/-- In normalized coordinates, the second factor of the splitting keeps the second base point and
the normalized angles of the factors indexed by `κ`. -/
private theorem normalization_snd_prodEquiv (z : TorusFamily (prodPeriod p q)) :
    normalization q IB' n (prodEquiv p q z).2 =
      ((normalization _ (IB.prod IB') n z).1.2,
        fun k ↦ (normalization _ (IB.prod IB') n z).2 (.inr k)) := by
  refine Prod.ext ?_ ?_
  · rw [normalization_fst, normalization_fst]
    -- `prodEquiv` takes the base point of a factor to the matching projection of `z.base`.
    rfl
  · rw [normalization_snd, normalization_snd]
    -- `prodEquiv` keeps the angles of the matching factors, and `prodPeriod` on `.inl i` and
    -- `.inr k` reduces by `Sum.elim` to the periods of the factors (`prodPeriod_inl`,
    -- `prodPeriod_inr`), so both sides rescale the same angles by the same periods.
    rfl

/-- In normalized coordinates, the inverse splitting joins the base points and the normalized
angles. -/
private theorem normalization_prodEquiv_symm (w : TorusFamily p × TorusFamily q) :
    normalization (prodPeriod p q) (IB.prod IB') n ((prodEquiv p q).symm w) =
      ((w.1.base, w.2.base),
        Sum.elim (normalization p IB n w.1).2 (normalization q IB' n w.2).2) := by
  refine Prod.ext (normalization_fst _ _ n _) ?_
  rw [normalization_snd, normalization_snd, normalization_snd]
  funext j
  -- On `.inl i` and `.inr k`, both the inverse of `prodEquiv` and `Sum.elim` reduce to the angle
  -- of the matching factor, and `prodPeriod` to its period (`prodPeriod_inl`, `prodPeriod_inr`).
  cases j <;> rfl

/-- The first factor of the splitting is `C^n`. -/
private theorem contMDiff_fst_prodEquiv :
    ContMDiff ((IB.prod IB').prod (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ 𝓘(ℝ)))
      (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) n fun z ↦ (prodEquiv p q z).1 := by
  have hN := (normalization (prodPeriod p q) (IB.prod IB') n).contMDiff
  have h : (fun z ↦ (prodEquiv p q z).1) = (normalization p IB n).symm ∘ fun z ↦
      ((normalization _ (IB.prod IB') n z).1.1,
        fun i ↦ (normalization _ (IB.prod IB') n z).2 (.inl i)) := by
    funext z
    rw [Function.comp_apply, ← normalization_fst_prodEquiv, Diffeomorph.symm_apply_apply]
  rw [h]
  exact (normalization p IB n).symm.contMDiff.comp
    ((contMDiff_fst.comp (contMDiff_fst.comp hN)).prodMk
      (contMDiff_pi_iff.2 fun i ↦ contMDiff_apply.comp (contMDiff_snd.comp hN)))

/-- The second factor of the splitting is `C^n`. -/
private theorem contMDiff_snd_prodEquiv :
    ContMDiff ((IB.prod IB').prod (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ 𝓘(ℝ)))
      (IB'.prod (ModelWithCorners.pi fun _ : κ ↦ 𝓘(ℝ))) n fun z ↦ (prodEquiv p q z).2 := by
  have hN := (normalization (prodPeriod p q) (IB.prod IB') n).contMDiff
  have h : (fun z ↦ (prodEquiv p q z).2) = (normalization q IB' n).symm ∘ fun z ↦
      ((normalization _ (IB.prod IB') n z).1.2,
        fun k ↦ (normalization _ (IB.prod IB') n z).2 (.inr k)) := by
    funext z
    rw [Function.comp_apply, ← normalization_snd_prodEquiv, Diffeomorph.symm_apply_apply]
  rw [h]
  exact (normalization q IB' n).symm.contMDiff.comp
    ((contMDiff_snd.comp (contMDiff_fst.comp hN)).prodMk
      (contMDiff_pi_iff.2 fun k ↦ contMDiff_apply.comp (contMDiff_snd.comp hN)))

/-- The inverse splitting is `C^n`. -/
private theorem contMDiff_prodEquiv_symm :
    ContMDiff ((IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))).prod
        (IB'.prod (ModelWithCorners.pi fun _ : κ ↦ 𝓘(ℝ))))
      ((IB.prod IB').prod (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ 𝓘(ℝ))) n (prodEquiv p q).symm := by
  have h : ⇑(prodEquiv p q).symm = (normalization (prodPeriod p q) (IB.prod IB') n).symm ∘
      fun w ↦ ((w.1.base, w.2.base),
        Sum.elim (normalization p IB n w.1).2 (normalization q IB' n w.2).2) := by
    funext w
    rw [Function.comp_apply, ← normalization_prodEquiv_symm, Diffeomorph.symm_apply_apply]
  rw [h]
  refine (normalization (prodPeriod p q) (IB.prod IB') n).symm.contMDiff.comp
    ((((contMDiff_base p IB n).comp contMDiff_fst).prodMk
      ((contMDiff_base q IB' n).comp contMDiff_snd)).prodMk (contMDiff_pi_iff.2 fun j ↦ ?_))
  cases j with
  | inl i =>
    exact contMDiff_apply.comp
      (contMDiff_snd.comp ((normalization p IB n).contMDiff.comp contMDiff_fst))
  | inr k =>
    exact contMDiff_apply.comp
      (contMDiff_snd.comp ((normalization q IB' n).contMDiff.comp contMDiff_snd))

/-- **Products of families of tori.** The splitting of the factors of the product family into
those indexed by `ι` and by `κ` is a `C^n` diffeomorphism
`TorusFamily (prodPeriod p q) ≃ TorusFamily p × TorusFamily q`. -/
def prodDiffeomorph (n : ℕ∞ω) :
    TorusFamily (prodPeriod p q) ≃ₘ^n⟮(IB.prod IB').prod (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ 𝓘(ℝ)),
      (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))).prod
        (IB'.prod (ModelWithCorners.pi fun _ : κ ↦ 𝓘(ℝ)))⟯
      TorusFamily p × TorusFamily q where
  toEquiv := prodEquiv p q
  contMDiff_toFun :=
    (contMDiff_fst_prodEquiv p q IB IB').prodMk (contMDiff_snd_prodEquiv p q IB IB')
  contMDiff_invFun := contMDiff_prodEquiv_symm p q IB IB'

/-- The splitting keeps the factors indexed by `ι` over the first base point and those indexed by
`κ` over the second. -/
@[simp]
theorem prodDiffeomorph_mk (b : B × B') (x : ∀ j, AddCircle (prodPeriod p q j b : ℝ)) :
    prodDiffeomorph p q IB IB' n (mk b x) =
      (mk b.1 fun i ↦ x (.inl i), mk b.2 fun k ↦ x (.inr k)) := (rfl)

/-- The first factor of the splitting lies over the first base point. -/
@[simp]
theorem base_fst_prodDiffeomorph (z : TorusFamily (prodPeriod p q)) :
    (prodDiffeomorph p q IB IB' n z).1.base = z.base.1 := (rfl)

/-- The second factor of the splitting lies over the second base point. -/
@[simp]
theorem base_snd_prodDiffeomorph (z : TorusFamily (prodPeriod p q)) :
    (prodDiffeomorph p q IB IB' n z).2.base = z.base.2 := (rfl)

/-- The inverse splitting lies over the pair of base points. -/
@[simp]
theorem base_prodDiffeomorph_symm (w : TorusFamily p × TorusFamily q) :
    ((prodDiffeomorph p q IB IB' n).symm w).base = (w.1.base, w.2.base) := (rfl)

/-- The inverse splitting of the tori over `b` and over `b'` is the torus over `(b, b')`. -/
@[simp]
theorem prodDiffeomorph_symm_mk (b : B) (b' : B') (x : ∀ i, AddCircle (p i b : ℝ))
    (y : ∀ k, AddCircle (q k b' : ℝ)) :
    (prodDiffeomorph p q IB IB' n).symm (mk b x, mk b' y) =
      mk (b, b') ((Equiv.sumPiEquivProdPi fun j ↦ AddCircle (prodPeriod p q j (b, b') : ℝ)).symm
        (x, y)) := (rfl)

/-- The coordinate `i` of the first factor of the splitting is the coordinate `inl i` of the product
family, read through the first projection of the base. -/
@[simp]
theorem coord_fst_prodDiffeomorph (i : ι) (z : TorusFamily (prodPeriod p q)) :
    coord p i (prodDiffeomorph p q IB IB' n z).1 =
      CircleFamily.Pullback.comap (p i) Prod.fst (coord (prodPeriod p q) (.inl i) z) := by
  rcases z with ⟨b, x⟩
  -- By `prodDiffeomorph_mk` and `coord_mk`, the left side is the circle over `b.1` with the angle
  -- `x (.inl i)`. These lemmas do not rewrite here, because they only match the angle's type
  -- `AddCircle (prodPeriod p q (.inl i) b)` up to `prodPeriod_inl`, so the step is by unfolding.
  exact (CircleFamily.Pullback.comap_mk (p i) Prod.fst b _).symm

/-- The coordinate `k` of the second factor of the splitting is the coordinate `inr k` of the
product family, read through the second projection of the base. -/
@[simp]
theorem coord_snd_prodDiffeomorph (k : κ) (z : TorusFamily (prodPeriod p q)) :
    coord q k (prodDiffeomorph p q IB IB' n z).2 =
      CircleFamily.Pullback.comap (q k) Prod.snd (coord (prodPeriod p q) (.inr k) z) := by
  rcases z with ⟨b, x⟩
  -- The left side is the circle over `b.2` with the angle `x (.inr k)`, by unfolding as in
  -- `coord_fst_prodDiffeomorph`.
  exact (CircleFamily.Pullback.comap_mk (q k) Prod.snd b _).symm

/-- **The product law of the fiberwise rescalings.** Rescaling the product family from the periods
`prodPeriod p q` to `prodPeriod p' q'` is, after splitting, the product of the rescalings from `p`
to `p'` and from `q` to `q'`. -/
theorem prodDiffeomorph_rescale (p' : ι → B → PositivePeriod) (q' : κ → B' → PositivePeriod)
    (z : TorusFamily (prodPeriod p q)) :
    prodDiffeomorph p' q' IB IB' n (rescale (prodPeriod p q) (IB.prod IB') (prodPeriod p' q') n z) =
      Prod.map (rescale p IB p' n) (rescale q IB' q' n) (prodDiffeomorph p q IB IB' n z) := by
  rcases z with ⟨b, x⟩
  rw [rescale_mk, prodDiffeomorph_mk, prodDiffeomorph_mk, Prod.map_apply]
  exact Prod.ext (rescale_mk p IB p' n b.1 _).symm (rescale_mk q IB' q' n b.2 _).symm

end Manifold

end TorusFamily

end TauCeti
