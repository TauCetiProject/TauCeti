/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Orientation.Cover.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Transport
import TauCeti.Geometry.Manifold.Morse.Stable.Orientation.Cover

/-!
# The orientation of the unstable manifold of a maximum

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
pseudo-gradient adapted to `f`, and `𝔬` orientation data (`TauCeti.MorseOrientation`). The unstable
manifold `W^u(p)` of a critical point `p` of index `n` is an open cell in `M`. The unstable frame at
a point `y` of this cell is an isomorphism onto `T_y M`, and carries the orientation of `𝔬` at `p`
to an orientation of `T_y M`, the **unstable orientation**
`TauCeti.IsAdaptedPseudoGradient.unstableOrientationAt`. At `y = p` it is
`TauCeti.IsAdaptedPseudoGradient.unstableOrientation`.

These orientations vary continuously with `y` (`continuous_mk_unstableOrientationAt`), so they
orient the cell `W^u(p)`, whether or not `M` is orientable. Therefore transport of orientations
along a path inside `W^u(p)` carries one to the other
(`orientationTransport_unstableOrientationAt`).

A map `φ : M → M'` between manifolds of the same dimension which sends a point `x` of `W^u(p)` into
the cell `W^u(r)` of a maximum on `M'` has a sign at `x`, that of `d_x φ` for the unstable
orientations of the two cells (`TauCeti.IsAdaptedPseudoGradient.unstableCellSign`). For oriented
manifolds it is the product of the fundamental signs of `p` and `r` and of the orientation sign of
`φ` at `x` (`unstableCellSign_eq_fundamentalSign_mul`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.unstableOrientationAt`: the orientation of `T_y M` given by the
  unstable manifold of a critical point of top index.
* `TauCeti.IsAdaptedPseudoGradient.unstableCellSign`: the sign of a map between two unstable cells
  of top dimension.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.continuous_mk_unstableOrientationAt`: the unstable orientations
  form a continuous section of the orientation double cover over `W^u(p)`.
* `TauCeti.IsAdaptedPseudoGradient.orientationTransport_unstableOrientationAt`: they are preserved
  by transport along paths in `W^u(p)`.
* `TauCeti.IsAdaptedPseudoGradient.unstableCellSign_eq_fundamentalSign_mul`: the sign of a map
  between unstable cells of oriented manifolds.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations).
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f) {p : criticalPoints 𝓘(ℝ, E) f}
  (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)

include hf hp in
/-- The unstable frame of a critical point of top index is bijective at every point of its unstable
manifold. -/
theorem bijective_unstableFrame_of_mem {y : M} (hy : y ∈ hX.flow.unstableSet p) :
    Bijective (hX.unstableFrame (𝔬.chart p) y) := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes (𝔬.coord_mfderiv_chart p) hf hy).exists
  exact bijective_unstableFrame (𝔬.coord_mfderiv_chart p) hp hT

/-- The **unstable orientation** at a point `y` of the unstable manifold of a critical point `p` of
Morse index `n = dim M`: the orientation `𝔬.orientation p` of the coordinates of negative weight,
carried by the unstable frame at `y` to an orientation of the tangent space `T_y M`. -/
noncomputable def unstableOrientationAt {y : M} (hy : y ∈ hX.flow.unstableSet p) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin (finrank ℝ E)) :=
  Orientation.map _ (LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart p) y).toLinearMap
    (bijective_unstableFrame_of_mem 𝔬 hf hp hy)) ((𝔬.orientation p).reindex ℝ _ (finCongr hp))

/-- The defining formula of the unstable orientation at a point of the unstable manifold. -/
theorem unstableOrientationAt_def {y : M} (hy : y ∈ hX.flow.unstableSet p) :
    unstableOrientationAt 𝔬 hf hp hy =
      Orientation.map _ (LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart p) y).toLinearMap
        (bijective_unstableFrame_of_mem 𝔬 hf hp hy))
          ((𝔬.orientation p).reindex ℝ _ (finCongr hp)) :=
  (rfl)

/-- At the critical point itself, the unstable orientation is `unstableOrientation`. -/
@[simp]
theorem unstableOrientationAt_self (hy : (p : M) ∈ hX.flow.unstableSet p) :
    unstableOrientationAt 𝔬 hf hp hy = hX.unstableOrientation 𝔬 hp :=
  (unstableOrientation_def 𝔬 hp).symm

/-- **The unstable orientation against an orientation of the manifold.** An orientation of `M`
agrees with the unstable orientation at a point of the unstable manifold of a critical point `p` of
top index exactly when it agrees with it at `p`. -/
theorem unstableOrientationAt_eq_orientationAt_iff
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) {y : M}
    (hy : y ∈ hX.flow.unstableSet p) :
    unstableOrientationAt 𝔬 hf hp hy = oM.orientationAt y ↔
      hX.unstableOrientation 𝔬 hp = oM.orientationAt p := by
  rw [unstableOrientationAt_def, unstableOrientation_def]
  exact map_unstableFrame_eq_orientationAt_iff hf (𝔬.coord_mfderiv_chart p)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) oM _ hy
    (bijective_unstableFrame_of_mem 𝔬 hf hp hy) (bijective_unstableFrame_self 𝔬 hp)

/-- **The unstable orientations are continuous**: they form a continuous section of the orientation
double cover of `M` over the unstable manifold of a critical point of top index. -/
theorem continuous_mk_unstableOrientationAt :
    Continuous fun y : hX.flow.unstableSet p ↦
      (⟨y, unstableOrientationAt 𝔬 hf hp y.property⟩ : Manifold.OrientationCover 𝓘(ℝ, E) M) := by
  have hφ := 𝔬.coord_mfderiv_chart p
  have hx := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property
  have hneg := ((𝔬.chart p).neg hx).finrank_negativeWeight_fun
  -- The index of `-f` at `p` vanishes, and the space of coordinates of positive weight is zero. The
  -- frame orientation for its standard orientation is then the unstable orientation.
  have hk : manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E) (-f) p = finrank ℝ E :=
    (add_comm _ _).trans hx.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  refine (continuous_mk_unstableFrameOrientation hφ hf hx (𝔬.orientation p)
    (finBasisOfFinrankEq ℝ _ hneg).orientation (finCongr hk)).congr fun y ↦ ?_
  congr 1
  rw [unstableFrameOrientation_def, unstableOrientationAt_def]
  -- The exact sequence is stated on `W^u(p)` through that of `-X`, so the lemma is used as a term.
  refine (Orientation.reindex_ofExact_of_right_eq_zero _ _ _ _ _ _ _ hk hp
    (LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart p) y).toLinearMap
      (bijective_unstableFrame_of_mem 𝔬 hf hp y.property)) fun _ ↦ rfl).trans ?_
  rw [Orientation.signBasis_orientation, map_one, one_smul]

/-- **Transport inside the unstable manifold of a critical point of top index preserves the unstable
orientation.** -/
theorem orientationTransport_unstableOrientationAt {a b : M} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ hX.flow.unstableSet p) (ha : a ∈ hX.flow.unstableSet p)
    (hb : b ∈ hX.flow.unstableSet p) :
    VectorBundleOrientationCover.orientationTransport (TangentSpace 𝓘(ℝ, E) : M → Type _)
        (Fintype.card_fin _) γ (unstableOrientationAt 𝔬 hf hp ha) =
      unstableOrientationAt 𝔬 hf hp hb :=
  VectorBundleOrientationCover.orientationTransport_eq_of_continuous
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type _)) (Fintype.card_fin _)
    (fun y ↦ unstableOrientationAt 𝔬 hf hp y.property)
    (continuous_mk_unstableOrientationAt 𝔬 hf hp) γ hγ ha hb

/-! ### The sign of a map between the unstable cells of two maxima -/

/-- The sign of a linear map for two orientations, from its sign for two others: each of the two
changes of orientation contributes the sign comparing the orientations. -/
private theorem linearMapSign_eq_ite_mul_ite_mul {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [Fintype ι]
    (hW : Fintype.card ι = finrank ℝ W) (hV : Fintype.card ι = finrank ℝ V)
    (o₁ o : Orientation ℝ V ι) (o₂ o' : Orientation ℝ W ι) (L : V →ₗ[ℝ] W) [Decidable (o₁ = o)]
    [Decidable (o₂ = o')] :
    Orientation.linearMapSign o₁ o₂ L =
      (if o₁ = o then 1 else -1) * (if o₂ = o' then 1 else -1) *
        Orientation.linearMapSign o o' L := by
  classical
  rcases o₁.eq_or_eq_neg o (Nat.card_eq_fintype_card.trans hV) with rfl | rfl <;>
    rcases o₂.eq_or_eq_neg o' (Nat.card_eq_fintype_card.trans hW) with rfl | rfl <;>
    simp [Orientation.linearMapSign_neg_left hW, Orientation.linearMapSign_neg_right hW,
      (Module.Ray.ne_neg_self _).symm]

section CellSign

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f' : M' → ℝ} {X' : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX' : IsAdaptedPseudoGradient f' X'}
  (𝔬' : MorseOrientation f' X') (hf' : IsMorse 𝓘(ℝ, E') f') {r : criticalPoints 𝓘(ℝ, E') f'}
  (hr : manifoldMorseIndex 𝓘(ℝ, E') f' r = finrank ℝ E') (hdim : finrank ℝ E = finrank ℝ E')
  (φ : M → M')

/-- **The sign of a map between unstable cells of top dimension.** Let `p` and `r` be critical
points of top index of Morse functions on manifolds `M` and `M'` of the same dimension, and let `x`
be a point of `W^u(p)` which `φ : M → M'` sends into `W^u(r)`. This is the sign of the derivative
of `φ` at `x` for the unstable orientations of the two cells, and `0` if the derivative is singular.
No orientation of `M` or `M'` is involved. -/
noncomputable def unstableCellSign {x : M} (hx : x ∈ hX.flow.unstableSet p)
    (hφx : φ x ∈ hX'.flow.unstableSet r) : ℤ :=
  Orientation.linearMapSign ((unstableOrientationAt 𝔬 hf hp hx).reindex ℝ _ (finCongr hdim))
    (unstableOrientationAt 𝔬' hf' hr hφx) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x).toLinearMap

/-- The defining formula of the sign of a map between unstable cells of top dimension. -/
theorem unstableCellSign_def {x : M} (hx : x ∈ hX.flow.unstableSet p)
    (hφx : φ x ∈ hX'.flow.unstableSet r) :
    unstableCellSign 𝔬 hf hp 𝔬' hf' hr hdim φ hx hφx =
      Orientation.linearMapSign ((unstableOrientationAt 𝔬 hf hp hx).reindex ℝ _ (finCongr hdim))
        (unstableOrientationAt 𝔬' hf' hr hφx) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x).toLinearMap :=
  (rfl)

/-- **The sign of a map between unstable cells of oriented manifolds.** For orientations `oM` and
`oM'` of `M` and `M'`, the sign of `d_x φ` for the unstable orientations of `W^u(p)` and `W^u(r)` is
the product of the fundamental signs of `p` and `r` and of the orientation sign of `φ` at `x`. -/
theorem unstableCellSign_eq_fundamentalSign_mul
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E'))) {x : M}
    (hx : x ∈ hX.flow.unstableSet p) (hφx : φ x ∈ hX'.flow.unstableSet r) :
    unstableCellSign 𝔬 hf hp 𝔬' hf' hr hdim φ hx hφx =
      hX.fundamentalSign 𝔬 oM p * hX'.fundamentalSign 𝔬' oM' r *
        (oM.reindex (finCongr hdim)).orientationSign oM' φ x := by
  rw [unstableCellSign_def, Manifold.Orientation.orientationSign_eq_linearMapSign,
    Manifold.Orientation.orientationAt_reindex, fundamentalSign_of_morseIndex_eq hp,
    fundamentalSign_of_morseIndex_eq hr, ← unstableOrientationAt_eq_orientationAt_iff 𝔬 hf hp oM hx,
    ← unstableOrientationAt_eq_orientationAt_iff 𝔬' hf' hr oM' hφx]
  classical
  refine (linearMapSign_eq_ite_mul_ite_mul (V := E) (W := E') (Fintype.card_fin _)
    ((Fintype.card_fin _).trans hdim.symm) _
    ((oM.orientationAt x).reindex ℝ _ (finCongr hdim)) _ (oM'.orientationAt (φ x)) _).trans ?_
  congr 2
  exact if_congr (Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) x) (finCongr hdim)).injective.eq_iff
    rfl rfl

end CellSign

end IsAdaptedPseudoGradient

end TauCeti
