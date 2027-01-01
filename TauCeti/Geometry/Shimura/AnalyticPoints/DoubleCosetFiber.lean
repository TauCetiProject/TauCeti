/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.BalancedProduct

/-!
# The decomposition of the analytic points by double cosets

Let `(G, X)` be a pure Shimura datum and `K` a subgroup of `G(𝔸_f)`. The class `[x, a]_K` in
`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)` determines the double coset of `a` in `G(ℚ)\G(𝔸_f)/K`. The part
of `Sh_K(G, X)` over the double coset of `a` is `Γ_a\X`, where `Γ_a = G(ℚ) ∩ a K a⁻¹` is the
arithmetic group `TauCeti.AdelicPoints.levelArithmetic a K`. If `K` is open and `a_c` represents the
double coset `c`, then

`Sh_K(G, X) ≃ ⊔_c Γ_{a_c}\X`,

a disjoint union of open and closed subspaces. The space `X`, and hence `Γ_a\X`, can be
disconnected, so these pieces need not be the connected components of `Sh_K(G, X)`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.DoubleCosets D K`: the double cosets `G(ℚ)\G(𝔸_f)/K`.
* `TauCeti.Shimura.AnalyticPoints.doubleCoset`: the projection `[x, a]_K ↦ G(ℚ) a K`.
* `TauCeti.Shimura.AnalyticPoints.fiberMap K a`: the map `Γ_a\X → Sh_K(G, X)`,
  `[x] ↦ [x, a]_K`.
* `TauCeti.Shimura.AnalyticPoints.sigmaFiberHomeomorph`: the decomposition for open `K`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.range_fiberMap`: the image of `Γ_a\X` is the fibre over the
  double coset of `a`.
* `TauCeti.Shimura.AnalyticPoints.isOpenEmbedding_fiberMap`: for open `K`, `Γ_a\X` is an open
  subspace of `Sh_K(G, X)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open MulAction Topology

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.AnalyticPoints

noncomputable section

variable {D : PureDatum} {K K' : Subgroup D.FiniteAdelicPoints}

/-! ### The projection to the double cosets -/

variable (D K) in
/-- The double cosets `G(ℚ)\G(𝔸_f)/K`, which index the pieces of `Sh_K(G, X)`. -/
abbrev DoubleCosets : Type :=
  AdelicPoints.ClassSet K

/-- The projection `Sh_K(G, X) → G(ℚ)\G(𝔸_f)/K`, `[x, a]_K ↦ G(ℚ) a K`. -/
def doubleCoset (s : AnalyticPoints D K) : DoubleCosets D K :=
  AdelicPoints.balancedProductToClassSet s

/-- The class `[x, a]_K` lies over the double coset of `a`. -/
@[simp]
theorem doubleCoset_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    doubleCoset (mk K x a) =
      DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a := by
  rw [doubleCoset, mk_def, AdelicPoints.balancedProductToClassSet_mk]

/-- Every double coset is attained, because `X` is nonempty. -/
theorem doubleCoset_surjective : Function.Surjective (doubleCoset (D := D) (K := K)) :=
  AdelicPoints.balancedProductToClassSet_surjective K

/-- When `X` is a single point, a class `[x, a]_K` is determined by the double coset of `a`. -/
theorem doubleCoset_injective [Subsingleton D.Point] :
    Function.Injective (doubleCoset (D := D) (K := K)) :=
  AdelicPoints.balancedProductToClassSet_injective K

/-- For an open level the projection to the double cosets is locally constant. -/
theorem isLocallyConstant_doubleCoset (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    IsLocallyConstant (doubleCoset (D := D) (K := K)) := by
  let _ : TopologicalSpace (DoubleCosets D K) := ⊥
  have : DiscreteTopology (DoubleCosets D K) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2
    ((continuous_iff_forall_continuous_mk hK).2 fun a ↦ ?_)
  simpa only [doubleCoset_mk] using continuous_const

/-- Change of level is compatible with the projections to the double cosets. -/
@[simp]
theorem doubleCoset_levelMap (h : K' ≤ K) (s : AnalyticPoints D K') :
    doubleCoset (levelMap h s) = DoubleCoset.quotientMapOfLERight _ h (doubleCoset s) := by
  cases s
  simp

/-! ### The fibres over the double cosets -/

variable (K) in
/-- The map `Γ_a\X → Sh_K(G, X)`, `[x] ↦ [x, a]_K`, for `Γ_a = G(ℚ) ∩ a K a⁻¹`. -/
def fiberMap (a : D.FiniteAdelicPoints) :
    orbitRel.Quotient (AdelicPoints.levelArithmetic a K) D.Point → AnalyticPoints D K :=
  AdelicPoints.levelFiberMap K a

/-- The map `Γ_a\X → Sh_K(G, X)` sends the orbit of `x` to `[x, a]_K`. -/
@[simp]
theorem fiberMap_mk (a : D.FiniteAdelicPoints) (x : D.Point) :
    fiberMap K a (Quotient.mk _ x) = mk K x a := by
  rw [fiberMap, AdelicPoints.levelFiberMap_mk, mk_def]

/-- The map `Γ_a\X → Sh_K(G, X)` is injective. -/
theorem fiberMap_injective (a : D.FiniteAdelicPoints) :
    Function.Injective (fiberMap K a) :=
  AdelicPoints.levelFiberMap_injective K a

/-- The image of `Γ_a\X` in `Sh_K(G, X)` is the fibre over the double coset of `a`. -/
theorem range_fiberMap (a : D.FiniteAdelicPoints) :
    Set.range (fiberMap K a) =
      doubleCoset ⁻¹'
        {DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K a} :=
  AdelicPoints.range_levelFiberMap K a

/-- For an open level `K`, the orbit space `Γ_a\X` is an open subspace of `Sh_K(G, X)`. -/
theorem isOpenEmbedding_fiberMap (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (a : D.FiniteAdelicPoints) : IsOpenEmbedding (fiberMap K a) :=
  AdelicPoints.isOpenEmbedding_levelFiberMap K hK a

/-- Let `K' ≤ K` and let `b = q a k` with `q ∈ G(ℚ)` and `k ∈ K`. The change-of-level map carries
the piece `Γ_{b,K'}\X` to the piece `Γ_{a,K}\X` by `[x] ↦ [q⁻¹ x]`. -/
theorem levelMap_fiberMap_smul_mul (h : K' ≤ K) (q : D.RationalPoints)
    (a : D.FiniteAdelicPoints) {k : D.FiniteAdelicPoints} (hk : k ∈ K) (x : D.Point) :
    levelMap h (fiberMap K' (q • a * k) (Quotient.mk _ x)) =
      fiberMap K a (Quotient.mk _ (q⁻¹ • x)) := by
  rw [levelMap_def, fiberMap, fiberMap, AdelicPoints.rational_smul_def,
    AdelicPoints.mapRight_levelFiberMap_mul h q a hk]

/-! ### The decomposition -/

/-- **The analytic points as a disjoint union of arithmetic quotients.** For an open level `K` and
representatives `rep c` of the double cosets `c ∈ G(ℚ)\G(𝔸_f)/K`, the map `[x] ↦ [x, rep c]_K` is a
homeomorphism from the disjoint union of the `Γ_{rep c}\X` onto `Sh_K(G, X)`. -/
def sigmaFiberHomeomorph (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (rep : DoubleCosets D K → D.FiniteAdelicPoints)
    (hrep : ∀ c, DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K (rep c) = c) :
    (Σ c, orbitRel.Quotient (AdelicPoints.levelArithmetic (rep c) K) D.Point) ≃ₜ
      AnalyticPoints D K :=
  AdelicPoints.sigmaLevelFiberHomeomorph hK rep <| by
    simpa only [hrep] using! Function.bijective_id

/-- On the piece of `c` the decomposition is the map `Γ_{rep c}\X → Sh_K(G, X)`. -/
theorem sigmaFiberHomeomorph_apply (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (rep : DoubleCosets D K → D.FiniteAdelicPoints)
    (hrep : ∀ c, DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K (rep c) = c)
    (c : DoubleCosets D K)
    (x : orbitRel.Quotient (AdelicPoints.levelArithmetic (rep c) K) D.Point) :
    sigmaFiberHomeomorph hK rep hrep ⟨c, x⟩ = fiberMap K (rep c) x := by
  rw [sigmaFiberHomeomorph, AdelicPoints.sigmaLevelFiberHomeomorph_apply, fiberMap]

/-- The decomposition sends the orbit of `x` in the piece of `c` to `[x, rep c]_K`. -/
@[simp]
theorem sigmaFiberHomeomorph_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (rep : DoubleCosets D K → D.FiniteAdelicPoints)
    (hrep : ∀ c, DoubleCoset.mk (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range K (rep c) = c)
    (c : DoubleCosets D K) (x : D.Point) :
    sigmaFiberHomeomorph hK rep hrep ⟨c, Quotient.mk _ x⟩ = mk K x (rep c) :=
  (sigmaFiberHomeomorph_apply hK rep hrep c _).trans (fiberMap_mk _ x)

end

end TauCeti.Shimura.AnalyticPoints
