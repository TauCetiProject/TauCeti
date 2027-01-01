/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Map

/-!
# Functoriality of the analytic points of a Shimura variety

Let `f : (G, X) ⟶ (G', X')` be a morphism of pure Shimura data, and let `K` and `L` be subgroups of
`G(𝔸_f)` and `G'(𝔸_f)` with `f(K) ⊆ L`. This file defines the induced map

`Sh_K(G, X) → Sh_L(G', X')`, `[x, a]_K ↦ [f x, f a]_L`,

and proves that it is continuous. It is compatible with composition of morphisms of data, with
change of level, and with right translation: translating by `g ∈ G(𝔸_f)` and then applying `f` is
applying `f` and then translating by `f g`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.map`: the map `[x, a]_K ↦ [f x, f a]_L`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.map_def`: the map is the one induced on locally symmetric spaces,
  so that the general results on `TauCeti.AdelicPoints.LocallySymmetricSpace.map` apply.
* `TauCeti.Shimura.AnalyticPoints.map_map`: composition.
* `TauCeti.Shimura.AnalyticPoints.levelMap_map`, `TauCeti.Shimura.AnalyticPoints.map_levelMap`:
  compatibility with change of level.
* `TauCeti.Shimura.AnalyticPoints.map_rightTranslation`: compatibility with right translation.
* `TauCeti.Shimura.AnalyticPoints.continuous_map`: continuity.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, p. 59.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

namespace PureDatum.Hom

variable {D E : PureDatum}

/-- The map on finite adelic points is equivariant for the map on rational points. -/
@[simp]
theorem mapFiniteAdelicPoints_smul (f : D ⟶ E) (q : D.RationalPoints)
    (a : D.FiniteAdelicPoints) :
    f.mapFiniteAdelicPoints (q • a) = f.mapRationalPoints q • f.mapFiniteAdelicPoints a := by
  simp only [AdelicPoints.rational_smul_def, map_mul, mapFiniteAdelicPoints_finiteDiagonal]

/-- The map on rational points carries the arithmetic group `Γ_a = G(ℚ) ∩ a K a⁻¹` into the
arithmetic group of the images of `a` and `K`. -/
theorem mapRationalPoints_mem_levelArithmetic (f : D ⟶ E) {K : Subgroup D.FiniteAdelicPoints}
    {a : D.FiniteAdelicPoints} {γ : D.RationalPoints}
    (hγ : γ ∈ AdelicPoints.levelArithmetic a K) :
    f.mapRationalPoints γ ∈ AdelicPoints.levelArithmetic (f.mapFiniteAdelicPoints a)
      (K.map (f.mapFiniteAdelicPoints : D.FiniteAdelicPoints →* E.FiniteAdelicPoints)) := by
  have h : (f.mapFiniteAdelicPoints : D.FiniteAdelicPoints →* E.FiniteAdelicPoints) =
      BialgHom.mapDomain f.comap.hom := MonoidHom.ext f.mapFiniteAdelicPoints_apply
  rw [mapRationalPoints_apply, mapFiniteAdelicPoints_apply, h]
  exact AdelicPoints.mapDomain_mem_levelArithmetic f.comap.hom hγ

end PureDatum.Hom

namespace AnalyticPoints

variable {D E F : PureDatum} {K K' : Subgroup D.FiniteAdelicPoints}
  {L L' : Subgroup E.FiniteAdelicPoints} {M : Subgroup F.FiniteAdelicPoints}

/-- **Functoriality of the analytic points.** A morphism `f : (G, X) ⟶ (G', X')` of pure Shimura
data with `f(K) ⊆ L` induces the map `Sh_K(G, X) → Sh_L(G', X')`, `[x, a]_K ↦ [f x, f a]_L`. -/
def map (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) :
    AnalyticPoints D K → AnalyticPoints E L :=
  LocallySymmetricSpace.map f.comap.hom f.mapPoint
    (fun q x ↦ by rw [PureDatum.Hom.mapPoint_smul, PureDatum.Hom.mapRationalPoints_apply])
    fun k hk ↦ by rw [← PureDatum.Hom.mapFiniteAdelicPoints_apply]; exact hf k hk

/-- The map induced by `f` is the map of locally symmetric spaces induced by the homomorphism
`G → G'` and the map `X → X'` of `f`. -/
theorem map_def (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) :
    map f hf = LocallySymmetricSpace.map f.comap.hom f.mapPoint
      (fun q x ↦ by rw [PureDatum.Hom.mapPoint_smul, PureDatum.Hom.mapRationalPoints_apply])
      (fun k hk ↦ by rw [← PureDatum.Hom.mapFiniteAdelicPoints_apply]; exact hf k hk) :=
  (rfl)

/-- The map induced by `f` sends `[x, a]_K` to `[f x, f a]_L`. -/
@[simp]
theorem map_mk (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    map f hf (LocallySymmetricSpace.mk K x a) =
      LocallySymmetricSpace.mk L (f.mapPoint x) (f.mapFiniteAdelicPoints a) := by
  rw [map_def, LocallySymmetricSpace.map_mk, PureDatum.Hom.mapFiniteAdelicPoints_apply]

/-- The identity morphism of a datum induces the change-of-level map. -/
@[simp]
theorem map_id (hf : ∀ k ∈ K, PureDatum.Hom.mapFiniteAdelicPoints (𝟙 D) k ∈ K') :
    map (𝟙 D) hf = LocallySymmetricSpace.levelMap fun k hk ↦ by simpa using hf k hk := by
  ext x a
  simp

/-- The map induced by `f` followed by the map induced by `g` is the map induced by `f ≫ g`. -/
@[simp]
theorem map_map (f : D ⟶ E) (g : E ⟶ F) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L)
    (hg : ∀ k ∈ L, g.mapFiniteAdelicPoints k ∈ M) (s : AnalyticPoints D K) :
    map g hg (map f hf s) = map (f ≫ g) (fun k hk ↦ by simpa using hg _ (hf k hk)) s := by
  cases s using LocallySymmetricSpace.ind
  simp

/-- The map induced by `f` followed by a change of level is the map induced by `f` to the larger
level. -/
@[simp]
theorem levelMap_map (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) (hL : L ≤ L')
    (s : AnalyticPoints D K) :
    LocallySymmetricSpace.levelMap hL (map f hf s) = map f (fun k hk ↦ hL (hf k hk)) s := by
  rw [map_def, map_def, LocallySymmetricSpace.levelMap_map]

/-- A change of level followed by the map induced by `f` is the map induced by `f` from the smaller
level. -/
@[simp]
theorem map_levelMap (f : D ⟶ E) (hK : K' ≤ K) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L)
    (s : AnalyticPoints D K') :
    map f hf (LocallySymmetricSpace.levelMap hK s) = map f (fun k hk ↦ hf k (hK hk)) s := by
  rw [map_def, map_def, LocallySymmetricSpace.map_levelMap]

/-- Right translation by `g` followed by the map induced by `f` is the map induced by `f` followed
by right translation by `f g`. -/
theorem map_rightTranslation (f : D ⟶ E) {g : D.FiniteAdelicPoints}
    (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L)
    (hf' : ∀ k ∈ K', f.mapFiniteAdelicPoints k ∈ L')
    (hg' : ∀ k ∈ L, (f.mapFiniteAdelicPoints g)⁻¹ * k * f.mapFiniteAdelicPoints g ∈ L')
    (s : AnalyticPoints D K) :
    map f hf' (LocallySymmetricSpace.rightTranslation g hg s) =
      LocallySymmetricSpace.rightTranslation (f.mapFiniteAdelicPoints g) hg' (map f hf s) := by
  cases s using LocallySymmetricSpace.ind
  simp

/-- The map of analytic points induced by a morphism of data is continuous. -/
@[fun_prop]
theorem continuous_map (f : D ⟶ E) (hf : ∀ k ∈ K, f.mapFiniteAdelicPoints k ∈ L) :
    Continuous (map f hf) :=
  map_def f hf ▸ LocallySymmetricSpace.continuous_map _ _ _ f.continuous_mapPoint

end AnalyticPoints

end

end TauCeti.Shimura
