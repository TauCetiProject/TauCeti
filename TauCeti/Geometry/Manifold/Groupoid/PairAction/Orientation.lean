/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.PairAction.Basic
public import TauCeti.Geometry.Manifold.Instances.MoebiusBand
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Submersion
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The Möbius band has no pair-groupoid action over the circle

A smooth action of the pair groupoid of `M` on `p : X → M` is a global trivialisation
`X ≅ M × p⁻¹(m₀)`. So if `M` and one fibre of `p` are orientable, then `X` is orientable
(`TauCeti.PairGroupoid.orientable_of_orientable_fiber`), and a nonorientable total space obstructs
such an action.

We apply this to the projection `[t, x] ↦ [t]` to the circle `ℝ / ℤ` of the mapping torus of a
diffeomorphism `φ` of a connected oriented manifold `F`: its fibres are diffeomorphic to `F`, and it
is not orientable when `φ` reverses the orientation. Hence the pair groupoid of the circle does not
act smoothly on it (`TauCeti.SmoothMappingTorus.not_exists_isLieGroupoidAction_proj`). For the
reflection `y ↦ -y` of `ℝ` this is the open Möbius band
(`TauCeti.MoebiusBand.not_exists_isLieGroupoidAction_proj`).

## Main results

* `TauCeti.PairGroupoid.orientable_of_orientable_fiber`: the total space of a smooth action of the
  pair groupoid is orientable when the base and one fibre are.
* `TauCeti.SmoothMappingTorus.not_exists_isLieGroupoidAction_proj`: the mapping torus of an
  orientation-reversing diffeomorphism has no smooth action of the pair groupoid of the circle.
* `TauCeti.MoebiusBand.not_exists_isLieGroupoidAction_proj`: neither has the open Möbius band.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

/-- **Orientability of the total space of a pair-groupoid action.** If the pair groupoid of an
orientable manifold `M` acts smoothly on `p : X → M` and the fibre of `p` over some `m₀` is
orientable, then `X` is orientable, since it is diffeomorphic to `M × p⁻¹(m₀)`. -/
theorem PairGroupoid.orientable_of_orientable_fiber {E H EX HX : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
    (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] [Orientable I M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
    (p : X → Codiscrete M) [GroupoidAction (Codiscrete M) p]
    [IsLieGroupoidAction I (I.prod I) K p] (m₀ : M)
    (h :
      letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
        (isRegularValue_anchor I K p (Codiscrete.mk m₀))
      Orientable 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
        {x : X // p x = Codiscrete.mk m₀}) :
    Orientable K X :=
  letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
    (isRegularValue_anchor I K p (Codiscrete.mk m₀))
  haveI := IsLieGroupoidAction.isManifold_fiber I (I.prod I)
    (isRegularValue_anchor I K p (Codiscrete.mk m₀))
  haveI : IsManifold 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ) 1
    {x : X // p x = Codiscrete.mk m₀} := .of_le (n := ∞) (by simp)
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  haveI : IsManifold K 1 X := .of_le (n := ∞) (by simp)
  haveI := h
  ((diffeomorphProdFiber I K p m₀).orientable_iff (by simp)).2 inferInstance

/-- **The mapping torus of an orientation-reversing diffeomorphism has no pair-groupoid action.**
Let `φ` be a diffeomorphism of a connected oriented manifold which reverses the orientation at some
point. Then the pair groupoid of the circle does not act smoothly on the projection of the mapping
torus of `φ` to the circle. -/
theorem SmoothMappingTorus.not_exists_isLieGroupoidAction_proj {E H F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] [LocallyCompactSpace F] [PreconnectedSpace F]
    (φ : F ≃ₘ⟮I, I⟯ F) {m : ℕ} (o : Manifold.Orientation I F (Fin m)) {x : F}
    (h : Manifold.Orientation.IsOrientationReversingAt o o φ x) :
    ¬ ∃ _ : GroupoidAction (Codiscrete UnitAddCircle)
        (fun z : SmoothMappingTorus φ ↦ Codiscrete.mk (proj φ z)),
      IsLieGroupoidAction 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I)
        (fun z : SmoothMappingTorus φ ↦ Codiscrete.mk (proj φ z)) := by
  rintro ⟨_, _⟩
  refine not_orientable_of_isOrientationReversingAt φ o h <|
    PairGroupoid.orientable_of_orientable_fiber 𝓘(ℝ) (𝓘(ℝ).prod I)
      (fun z : SmoothMappingTorus φ ↦ Codiscrete.mk (proj φ z)) ((0 : ℝ) : UnitAddCircle) ?_
  have hreg := PairGroupoid.isRegularValue_anchor 𝓘(ℝ) (𝓘(ℝ).prod I)
    (fun z : SmoothMappingTorus φ ↦ Codiscrete.mk (proj φ z))
    (Codiscrete.mk ((0 : ℝ) : UnitAddCircle))
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) hreg
  have := IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) hreg
  -- The fibre inclusion `y ↦ [0, y]` is a diffeomorphism from `F` onto the fibre over `[0]`.
  have hrange : Set.range (mk φ 0) =
      {z | Codiscrete.mk (proj φ z) = Codiscrete.mk ((0 : ℝ) : UnitAddCircle)} := by
    rw [range_mk]
    ext z
    simp
  obtain ⟨e, _⟩ := (isSmoothEmbedding_mk φ 0).exists_diffeomorph_of_range_eq
    (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) hreg)
    (hrange.trans Subtype.range_coe.symm)
  have : IsManifold I 1 F := .of_le (n := ∞) (by simp)
  exact (e.orientable_iff (by simp)).1
    ⟨⟨o.reindex (finCongr ((Fintype.card_fin m).symm.trans o.card_eq))⟩⟩

/-- **The open Möbius band has no pair-groupoid action over the circle**: the pair groupoid of
`ℝ / ℤ` does not act smoothly on the projection `[t, y] ↦ [t]`, since the Möbius band is not
orientable and hence not trivial. -/
theorem MoebiusBand.not_exists_isLieGroupoidAction_proj :
    ¬ ∃ _ : GroupoidAction (Codiscrete UnitAddCircle)
        (fun z : MoebiusBand ↦ Codiscrete.mk (SmoothMappingTorus.proj _ z)),
      IsLieGroupoidAction 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
        (fun z : MoebiusBand ↦ Codiscrete.mk (SmoothMappingTorus.proj _ z)) :=
  SmoothMappingTorus.not_exists_isLieGroupoidAction_proj _ Manifold.Orientation.real
    (x := 0) (Manifold.Orientation.isOrientationReversingAt_of_det_neg _ _ (by simp) 0)

end TauCeti
