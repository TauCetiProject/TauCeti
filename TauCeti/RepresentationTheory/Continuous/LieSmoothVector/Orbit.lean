/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Jet
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Seminorm

/-!
# Frame derivatives of orbit maps of smooth vectors

Let `π` be a continuous representation of a real Lie group `G` on a normed space `V`, and let
`X : ι → LeftInvariantDerivation I G` be a family of left-invariant derivations. For a smooth
vector `v`, the iterated derivatives of the orbit map `g ↦ π g v` along the left-invariant vector
fields of `X` (`TauCeti.frameDerivWord`) are the orbit maps of the derived actions
`dπ(X_w) v = ContRepresentation.wordAction I π X w v` of words.

The bundled orbit map has coordinate derivatives controlled on compact chart targets by the
word seminorms. Subtraction gives the corresponding distance estimate for two orbit maps.

## Main results

* `ContRepresentation.frameDerivWord_orbit`: `L_w (g ↦ π g v) = (g ↦ π g (dπ(X_w) v))`.
* `ContRepresentation.lieSmoothOrbitMap`: the orbit map bundled as a smooth map, injective by
  `ContRepresentation.lieSmoothOrbitMap_injective`, with range described by
  `ContRepresentation.mem_range_lieSmoothOrbitMap`.
* `ContRepresentation.iteratedFDerivWithin_orbit_sub_apply`: chart derivatives respect subtraction.
* `ContRepresentation.LieSmoothSpace.exists_norm_iteratedFDerivWithin_orbit_le` and
  `ContRepresentation.LieSmoothSpace.exists_dist_iteratedFDerivWithin_orbit_le`:
  the norm and distance bounds on compact chart targets, for any finite spanning family.
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V}
  {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Frame derivatives of orbit maps.** The iterated derivatives of the orbit map
`g ↦ π g v` of a smooth vector along the left-invariant vector fields of a family `X` of
left-invariant derivations are the orbit maps of the derived actions `dπ(X_w) v` of words. -/
theorem frameDerivWord_orbit [BoundarylessManifold I G]
    (X : ι → LeftInvariantDerivation I G) (w : List ι)
    (v : lieSmoothVectors I π) :
    frameDerivWord I (fun j ↦ mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X j))) w (fun g ↦ π g (v : V)) =
      fun g ↦ π g (wordAction I π X w v : V) := by
  induction w with
  | nil =>
    rw [frameDerivWord_nil, wordAction_nil, one_apply_eq_self]
  | cons j w ih =>
    rw [frameDerivWord_cons, ih]
    funext g
    rw [frameDeriv_apply,
      ← ((mem_lieSmoothVectors I π).1 (wordAction I π X w v).property).apply_lieDerivative,
      wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]

section Chart

variable [I.Boundaryless]

/-- The orbit map of a smooth vector, bundled as a smooth map to the representation space. -/
def lieSmoothOrbitMap (v : lieSmoothVectors I π) : C^∞⟮I, G; 𝓘(ℝ, V), V⟯ :=
  ⟨fun g ↦ π g (v : V),
    (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 v.property)⟩

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled smooth orbit map coerces to the original orbit function. -/
theorem coe_lieSmoothOrbitMap (v : lieSmoothVectors I π) :
    (lieSmoothOrbitMap v : G → V) = fun g ↦ π g (v : V) := by
  unfold lieSmoothOrbitMap
  exact ContMDiffMap.coeFn_mk _ _

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- Evaluation of the bundled smooth orbit map is the original action. -/
@[simp]
theorem lieSmoothOrbitMap_apply (v : lieSmoothVectors I π) (g : G) :
    lieSmoothOrbitMap v g = π g (v : V) :=
  congrFun (coe_lieSmoothOrbitMap v) g

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map of the zero vector is zero. -/
@[simp]
theorem lieSmoothOrbitMap_zero : lieSmoothOrbitMap (0 : lieSmoothVectors I π) = 0 := by
  ext g
  simp only [lieSmoothOrbitMap_apply, ZeroMemClass.coe_zero, map_zero, ContMDiffMap.coe_zero,
    Pi.zero_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map respects addition of smooth vectors. -/
@[simp]
theorem lieSmoothOrbitMap_add (v w : lieSmoothVectors I π) :
    lieSmoothOrbitMap (v + w) = lieSmoothOrbitMap v + lieSmoothOrbitMap w := by
  ext g
  simp only [lieSmoothOrbitMap_apply, Submodule.coe_add, map_add, ContMDiffMap.coe_add,
    Pi.add_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map respects negation of smooth vectors. -/
@[simp]
theorem lieSmoothOrbitMap_neg (v : lieSmoothVectors I π) :
    lieSmoothOrbitMap (-v) = -lieSmoothOrbitMap v := by
  ext g
  simp only [lieSmoothOrbitMap_apply, Submodule.coe_neg, map_neg, ContMDiffMap.coe_neg,
    Pi.neg_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map respects subtraction of smooth vectors. -/
@[simp]
theorem lieSmoothOrbitMap_sub (v w : lieSmoothVectors I π) :
    lieSmoothOrbitMap (v - w) = lieSmoothOrbitMap v - lieSmoothOrbitMap w := by
  ext g
  simp only [coe_lieSmoothOrbitMap, Submodule.coe_sub, map_sub, ContMDiffMap.coe_sub,
    Pi.sub_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map respects real scalar multiplication of smooth vectors. -/
@[simp]
theorem lieSmoothOrbitMap_smul [NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] (r : ℝ)
    (v : lieSmoothVectors I π) :
    lieSmoothOrbitMap (r • v) = r • lieSmoothOrbitMap v := by
  ext g
  simp only [lieSmoothOrbitMap_apply, Submodule.coe_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, ContMDiffMap.coe_smul, Pi.smul_apply]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- The bundled orbit map is injective: evaluation at the identity recovers the vector. -/
theorem lieSmoothOrbitMap_injective :
    Function.Injective (lieSmoothOrbitMap : lieSmoothVectors I π → C^∞⟮I, G; 𝓘(ℝ, V), V⟯) := by
  intro v w h
  have he := congrArg (fun f : C^∞⟮I, G; 𝓘(ℝ, V), V⟯ ↦ f 1) h
  simp only [lieSmoothOrbitMap_apply, map_one, one_apply_eq_self] at he
  exact Subtype.ext he

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless] in
/-- A smooth map is a bundled orbit map exactly when it is the orbit of its value at the
identity, `f g = π g (f 1)` for every `g`. -/
theorem mem_range_lieSmoothOrbitMap {f : C^∞⟮I, G; 𝓘(ℝ, V), V⟯} :
    f ∈ range (lieSmoothOrbitMap (I := I) (π := π)) ↔ ∀ g, f g = π g (f 1) := by
  refine ⟨fun ⟨v, hv⟩ g ↦ ?_, fun h ↦ ?_⟩
  · simp only [← hv, lieSmoothOrbitMap_apply, map_one, one_apply_eq_self]
  · have hf : (fun g ↦ π g (f 1)) = f := funext fun g ↦ (h g).symm
    refine ⟨⟨f 1, (mem_lieSmoothVectors I π).2 ((isLieSmoothVector_iff I π).2 ?_)⟩, ?_⟩
    · rw [hf]
      exact f.contMDiff
    · ext g
      rw [lieSmoothOrbitMap_apply]
      exact (h g).symm

omit [FiniteDimensional ℝ E] [T2Space G] [I.Boundaryless] in
/-- The coordinate derivative of the orbit of a difference is the difference of the
coordinate derivatives. -/
theorem iteratedFDerivWithin_orbit_sub_apply (v w : lieSmoothVectors I π)
    (x : G) (m : ℕ) {y : E} (hy : y ∈ (extChartAt I x).target) :
    iteratedFDerivWithin ℝ m ((fun g ↦ π g ((v - w : lieSmoothVectors I π) : V)) ∘
        (extChartAt I x).symm) (extChartAt I x).target y =
      iteratedFDerivWithin ℝ m ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y -
      iteratedFDerivWithin ℝ m ((fun g ↦ π g (w : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y := by
  have h := congrArg (fun f : C((extChartAt I x).target, E [×m]→L[ℝ] V) ↦ f ⟨y, hy⟩)
    (ContMDiffMap.chartIteratedFDeriv_sub (lieSmoothOrbitMap v) (lieSmoothOrbitMap w)
      x m (by simp))
  rw [← lieSmoothOrbitMap_sub] at h
  simpa only [ContinuousMap.sub_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    coe_lieSmoothOrbitMap] using h

end Chart

namespace LieSmoothSpace

/-- The norm bound `exists_norm_iteratedFDerivWithin_orbit_le` for the word seminorms of a
basis `b` of the Lie algebra. -/
private theorem exists_norm_iteratedFDerivWithin_orbit_le_of_basis [I.Boundaryless]
    [Fintype ι] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) (x : G) (m : ℕ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    ∃ Q, 0 ≤ Q ∧ ∀ v : lieSmoothVectors I π, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ m ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y‖ ≤ Q * wordSeminorm I π b m v := by
  -- The left-invariant vector fields of `b` are those of its image basis of `GroupLieAlgebra`.
  let b' := b.map (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint)
  obtain ⟨C, hC⟩ := IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le (F := V)
    (V := fun j ↦ mulInvariantVectorField (leftInvariantDerivationEquivGroupLieAlgebra
      (I := I) (G := G) BoundarylessManifold.isInteriorPoint (b j)))
    (isLocalFrameOn_mulInvariantVectorField b') isOpen_univ x m hK (by simpa using hKT)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨B, hB0, hB⟩ := exists_norm_apply_le_of_isCompact_of_baire hπ
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKT))
  refine ⟨max C 0 * B, mul_nonneg (le_max_right _ _) hB0, fun v y hy ↦ ?_⟩
  have hbound := hC (fun g ↦ π g (v : V))
    ((isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 v.property)).contMDiffOn
    (B * wordSeminorm I π b m v) (fun w hw z hz ↦ ?_) y hy
  · calc _ ≤ C * (B * wordSeminorm I π b m v) := hbound
      _ ≤ max C 0 * (B * wordSeminorm I π b m v) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB0 (apply_nonneg _ _))
      _ = max C 0 * B * wordSeminorm I π b m v := by ring
  · rw [frameDerivWord_orbit]
    exact (hB _ ⟨z, hz, rfl⟩ _).trans
      (mul_le_mul_of_nonneg_left (norm_wordAction_le_wordSeminorm b hw v) hB0)

/-- **Chart derivatives of orbit maps are bounded by word seminorms.** For a finite family `X`
spanning the Lie algebra, a chart `ψ = extChartAt I x`, an order `m` and a compact set `K` in the
chart target, there is `Q ≥ 0` with `‖D^m (g ↦ π g v) ∘ ψ⁻¹‖ ≤ Q * P_m(v)` on `K` for every
smooth vector `v`. So the orbit map is continuous from the word-seminorm topology to the topology
of compact convergence of all coordinate derivatives. -/
theorem exists_norm_iteratedFDerivWithin_orbit_le [I.Boundaryless] [Fintype ι]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {X : ι → LeftInvariantDerivation I G}
    (hX : Submodule.span ℝ (range X) = ⊤) (x : G) (m : ℕ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    ∃ Q, 0 ≤ Q ∧ ∀ v : lieSmoothVectors I π, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ m ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y‖ ≤ Q * wordSeminorm I π X m v := by
  classical
  obtain ⟨κ, a, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ X
  have : Finite κ := Finite.of_injective _ hinj
  let _ : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ ℝ (LeftInvariantDerivation I G) :=
    Module.Basis.mk hli (hspan.trans hX).ge
  have hb (j : κ) : b j = X (a j) := by simp [b]
  obtain ⟨Q, hQ, hbd⟩ := exists_norm_iteratedFDerivWithin_orbit_le_of_basis hπ b x m hK hKT
  let C : ℝ := Fintype.card (BoundedWord κ m)
  refine ⟨Q * C, mul_nonneg hQ (by positivity), fun v y hy ↦ (hbd v y hy).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (wordSeminorm_subfamily_le X b a hb m v) hQ

/-- On compact chart sets the distance between two orbit derivatives is bounded by a
word seminorm of the difference. Any finite spanning family can be used. -/
theorem exists_dist_iteratedFDerivWithin_orbit_le [I.Boundaryless] [Fintype ι]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {X : ι → LeftInvariantDerivation I G}
    (hX : Submodule.span ℝ (range X) = ⊤) (x : G) (m : ℕ) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    ∃ Q, 0 ≤ Q ∧ ∀ v w : lieSmoothVectors I π, ∀ y ∈ K,
      dist (iteratedFDerivWithin ℝ m ((fun g ↦ π g (v : V)) ∘ (extChartAt I x).symm)
          (extChartAt I x).target y)
        (iteratedFDerivWithin ℝ m ((fun g ↦ π g (w : V)) ∘ (extChartAt I x).symm)
          (extChartAt I x).target y) ≤ Q * wordSeminorm I π X m (v - w) := by
  obtain ⟨Q, hQ, hbd⟩ := exists_norm_iteratedFDerivWithin_orbit_le hπ hX x m hK hKT
  refine ⟨Q, hQ, fun v w y hy ↦ ?_⟩
  rw [dist_eq_norm, ← iteratedFDerivWithin_orbit_sub_apply v w x m (hKT hy)]
  exact hbd (v - w) y hy

end LieSmoothSpace

end ContRepresentation
