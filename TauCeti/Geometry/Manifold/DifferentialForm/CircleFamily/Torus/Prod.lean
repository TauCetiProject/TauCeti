/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Torus
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus.Prod

/-!
# The angle and time forms of products of families of tori

For finitely many positive period functions `p i : B → ℝ_{>0}`, the family
`TauCeti.TorusFamily p` carries for each factor `i` the angle form `β_i`
(`TauCeti.TorusFamily.angleForm`) and, for a smooth period function, the time form `η_i = p_i β_i`
(`TauCeti.TorusFamily.timeForm`). This file shows that these forms are compatible with products of
families.

For a second family, of periods `q k : B' → ℝ_{>0}`, the product family over `B × B'`, of the
periods `TauCeti.TorusFamily.prodPeriod p q` indexed by `ι ⊕ κ`, splits as the product of the two
families (`TauCeti.TorusFamily.prodDiffeomorph`). The first factor of the splitting pulls the angle
form `β_i` of `p` back to the angle form `β_(inl i)` of the product family, and the time form `η_i`
of `p` back to the time form `η_(inl i)`; the second factor does the same for `q` and the factors
`inr k`.

## Main results

* `TauCeti.TorusFamily.mpullback_fst_prodDiffeomorph_angleForm`,
  `TauCeti.TorusFamily.mpullback_snd_prodDiffeomorph_angleForm`: the angle forms of the factors.
* `TauCeti.TorusFamily.mpullback_fst_prodDiffeomorph_timeForm`,
  `TauCeti.TorusFamily.mpullback_snd_prodDiffeomorph_timeForm`: the time forms of the factors.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B ι : Type*} [Fintype ι] (p : ι → B → PositivePeriod) {EB HB : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-! ### Products -/

section Prod

variable {B' κ : Type*} [Fintype κ] (q : κ → B' → PositivePeriod) {EB' HB' : Type*}
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  (IB' : ModelWithCorners ℝ EB' HB') [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B']

/-- Pull a form on the family of circles of `p i` back through the coordinate `i` and the first
factor of the splitting, as the pullback through the coordinate `inl i` of the product family of its
base change along the first projection. -/
private theorem mpullback_fst_prodDiffeomorph_mpullback_coord (i : ι)
    (φ : SmoothForm (IB.prod 𝓘(ℝ)) (CircleFamily.Pullback (p i)) ℝ 1) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff)
        (SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i) φ) =
      SmoothForm.mpullback (coord (prodPeriod p q) (.inl i))
        (contMDiff_coord (prodPeriod p q) (IB.prod IB') ∞ (.inl i))
        (SmoothForm.mpullback (CircleFamily.Pullback.comap (p i) Prod.fst)
          (CircleFamily.Pullback.contMDiff_comap (p i) Prod.fst IB (contMDiff_fst (J := IB'))) φ) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (funext (coord_fst_prodDiffeomorph p q IB IB' i)) φ

/-- Pull a form on the family of circles of `q k` back through the coordinate `k` and the second
factor of the splitting, as the pullback through the coordinate `inr k` of the product family of its
base change along the second projection. -/
private theorem mpullback_snd_prodDiffeomorph_mpullback_coord (k : κ)
    (φ : SmoothForm (IB'.prod 𝓘(ℝ)) (CircleFamily.Pullback (q k)) ℝ 1) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff)
        (SmoothForm.mpullback (coord q k) (contMDiff_coord q IB' ∞ k) φ) =
      SmoothForm.mpullback (coord (prodPeriod p q) (.inr k))
        (contMDiff_coord (prodPeriod p q) (IB.prod IB') ∞ (.inr k))
        (SmoothForm.mpullback (CircleFamily.Pullback.comap (q k) Prod.snd)
          (CircleFamily.Pullback.contMDiff_comap (q k) Prod.snd IB' (contMDiff_snd (I := IB))) φ) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (funext (coord_snd_prodDiffeomorph p q IB IB' k)) φ

/-- The first factor of the splitting of the product family pulls the angle form `β_i` of the
family of `p` back to the angle form `β_(inl i)` of the product family. -/
@[simp]
theorem mpullback_fst_prodDiffeomorph_angleForm (i : ι) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (angleForm p IB i) =
      angleForm (prodPeriod p q) (IB.prod IB') (.inl i) := by
  rw [← mpullback_coord_angleForm p IB i, mpullback_fst_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_angleForm (p i) IB Prod.fst contMDiff_fst]
  -- The period of the factor `inl i` is `p i ∘ Prod.fst` by definition of `prodPeriod`.
  exact mpullback_coord_angleForm (prodPeriod p q) (IB.prod IB') (.inl i)

/-- The second factor of the splitting of the product family pulls the angle form `β_k` of the
family of `q` back to the angle form `β_(inr k)` of the product family. -/
@[simp]
theorem mpullback_snd_prodDiffeomorph_angleForm (k : κ) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (angleForm q IB' k) =
      angleForm (prodPeriod p q) (IB.prod IB') (.inr k) := by
  rw [← mpullback_coord_angleForm q IB' k, mpullback_snd_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_angleForm (q k) IB' Prod.snd contMDiff_snd]
  -- The period of the factor `inr k` is `q k ∘ Prod.snd` by definition of `prodPeriod`.
  exact mpullback_coord_angleForm (prodPeriod p q) (IB.prod IB') (.inr k)

/-- The first factor of the splitting of the product family pulls the time form `η_i` of the
family of `p` back to the time form `η_(inl i)` of the product family. -/
@[simp]
theorem mpullback_fst_prodDiffeomorph_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) :
    SmoothForm.mpullback (Prod.fst ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_fst.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (timeForm p IB i hp) =
      timeForm (prodPeriod p q) (IB.prod IB') (.inl i) (hp.comp contMDiff_fst) := by
  rw [← mpullback_coord_timeForm p IB i hp, mpullback_fst_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_timeForm (p i) IB Prod.fst hp contMDiff_fst]
  -- The period of the factor `inl i` is `p i ∘ Prod.fst` by definition of `prodPeriod`.
  exact mpullback_coord_timeForm (prodPeriod p q) (IB.prod IB') (.inl i) (hp.comp contMDiff_fst)

/-- The second factor of the splitting of the product family pulls the time form `η_k` of the
family of `q` back to the time form `η_(inr k)` of the product family. -/
@[simp]
theorem mpullback_snd_prodDiffeomorph_timeForm (k : κ) (hq : ContMDiff IB' 𝓘(ℝ) ∞ (q k)) :
    SmoothForm.mpullback (Prod.snd ∘ prodDiffeomorph p q IB IB' ∞)
        (contMDiff_snd.comp (prodDiffeomorph p q IB IB' ∞).contMDiff) (timeForm q IB' k hq) =
      timeForm (prodPeriod p q) (IB.prod IB') (.inr k) (hq.comp contMDiff_snd) := by
  rw [← mpullback_coord_timeForm q IB' k hq, mpullback_snd_prodDiffeomorph_mpullback_coord,
    CircleFamily.Pullback.mpullback_comap_timeForm (q k) IB' Prod.snd hq contMDiff_snd]
  -- The period of the factor `inr k` is `q k ∘ Prod.snd` by definition of `prodPeriod`.
  exact mpullback_coord_timeForm (prodPeriod p q) (IB.prod IB') (.inr k) (hq.comp contMDiff_snd)

end Prod

end TorusFamily

end TauCeti
