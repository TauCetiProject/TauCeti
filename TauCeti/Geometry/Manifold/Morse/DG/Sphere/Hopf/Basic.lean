/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Hopf
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.PathLoop
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn

/-!
# The Hopf fibration in DG Morse homology

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on `S²`, with its
maximum at the north pole `p = v`, of index `2`, and its minimum at the south pole `q = -v`, of
index `0`, and let `S` be a twisting chain system on its trajectory spaces, evaluated into the
Moore loops of `S²` at the pole `b` through a map `θ` sending both critical points to `b`. Take as
coefficients the DG local system `𝓕 = C_*(F')` of the Hopf map `S³ → S²`
(`TauCeti.fibrationLocalSystem`), where `F'` is the fibre over `b` of its Moore-path replacement.
The DG Morse complex `𝓕 ⊗ ⟨p, q⟩` is the twisted complex of the Barraud–Cornea cocycle, whose only
entry is a `1`-cycle `x'` of the loops, homologous to `a x` for a scalar `a`, where `x` is the
attaching cycle of the top cell of `S²` (`TauCeti.sphereAttachingChain`,
`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
When `a` is a unit, the DG Morse homology of `S²` with coefficients in `𝓕` is the homology of the
total space `S³`: `k` in degrees `0` and `-3`, and zero in every other degree. This is the
fibration theorem of Barraud, Damian, Humilière and Oancea on the Hopf fibration.

The proof is the Wang sequence of the two-cell complex. The cohomology of `𝓕` in degree `-j` is
`H_j(F')`, where `F'` is homotopy equivalent to the circle fibre of the Hopf map: `H₀(F') = k` on
the class of a point `x₀`, `H₁(F') = k` on the class of `x₀ · x`
(`TauCeti.exists_smul_point_add_eq_hopfSphere2`,
`TauCeti.exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2`), and `H_j(F') = 0`
for `j ≥ 2` (`TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`). Right
multiplication by the class of `x` is therefore an isomorphism `H₀(F') ≅ H₁(F')`. So:

* in every degree other than `0` and `-3`, right multiplication by `x'` is injective in cohomology
  in the degree of the coefficient of `p` and onto in the degree of the coefficient of `q`, and
  every cycle of the DG Morse complex is a boundary
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_hopfSphere2`, through
  `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq`);
* in degree `0` the cycles are the vectors `α ⊗ q` with `α` of degree `0`, and their classes are
  the multiples of the class of `x₀ ⊗ q`
  (`TauCeti.IsAdaptedPseudoGradient.exists_smul_single_add_twistedDifferential_eq_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.eq_zero_of_twistedDifferential_eq_smul_single_hopfSphere2`),
  the homology `H₀(S³)` of the total space;
* in degree `-3` there is a cycle `g` whose coefficient of `p` is `x₀ · x`
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2`),
  since `(x₀ · x) x'` is a cycle of degree `-2`, hence a boundary. The class of a cycle of degree
  `-3` is determined by the class of its coefficient of `p` in `H₁(F')`, so the classes of these
  cycles are the multiples of the class of `g`
  (`TauCeti.IsAdaptedPseudoGradient.exists_smul_add_twistedDifferential_eq_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.eq_zero_of_twistedDifferential_eq_smul_hopfSphere2`), the
  homology `H₃(S³)` of the total space.

The component at the maximum (`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) reads off
the class of the coefficient of `p`. In degree `-3` it is an isomorphism onto `H₁(F')`
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_hopfSphere2`), sending the class of
`g` to the class of `x₀ · x`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ_hopfSphere2`). Since `p` is the
only critical point of index `2`, every nonzero class of degree `-3` is therefore detected on the
top column `E^∞_{2,*}` of the index spectral sequence
(`TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_ne_zero_hopfSphere2`). This is the DG Morse
form of the statement that `[S³]` lives over `[S²]`, whose topological form is
`TauCeti.IsFundamentalClass.livesOverFundamentalClass_hopfHom`. For a Morse–Smale map whose
source function `-f₀` has a single critical point and a continuation chain system representing
fundamental classes, the component at the maximum detects the shriek map `i_!` of the inclusion of
a point, which therefore kills no nonzero class of degree `-3`; this is drawn in
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Umkehr`. The component at the maximum of the
generator is the class `[S¹]` of the fibre, but the value `i_![S³] = [S¹]` is not computed: `i_!`
is, up to sign, that component multiplied by the class of an entry of the continuation cocycle
between the minima.

A twisted complex in which the loops act trivially would instead have the homology
`H_*(S²) ⊗ H_*(S¹)` of the trivial fibration, with `k` in degrees `-1` and `-2` as well; here these
classes cancel through the action of the attaching cycle on the fibre.

Only the vanishing in the degrees `-1` and `-2` uses that `a` is a unit, as does the corresponding
statement for the path-loop fibration in `TauCeti.Geometry.Manifold.Morse.DG.Sphere.PathLoop`; the
descriptions in the degrees `0` and `-3`, and the component at the maximum, hold for every twisting
chain system.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_hopfSphere2`: when `a` is a unit,
  the DG Morse complex has no homology outside the degrees `0` and `-3`.
* `TauCeti.IsAdaptedPseudoGradient.exists_smul_single_add_twistedDifferential_eq_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.eq_zero_of_twistedDifferential_eq_smul_single_hopfSphere2`: its
  homology in degree `0` is free of rank one on the class of `x₀ ⊗ q`.
* `TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.exists_smul_add_twistedDifferential_eq_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.eq_zero_of_twistedDifferential_eq_smul_hopfSphere2`: its homology
  in degree `-3` is free of rank one on the class of a cycle whose coefficient of `p` is `x₀ · x`.
* `TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_hopfSphere2`,
  `TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ_hopfSphere2`: in degree `-3`
  the component at the maximum is an isomorphism onto `H₁(F')`, sending that class to the class of
  `x₀ · x`.
* `TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_ne_zero_hopfSphere2`: every nonzero class
  of degree `-3` is detected on the top column of the index spectral sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 (the fibration
  theorem).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §2.4 (Proposition 2.6).
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
-/

public section

noncomputable section

open Metric Module MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

/-- The unit sphere of `ℝ³` is a manifold modelled on `ℝ²`. -/
local instance morseDGSphereHopfFinrank : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace IsAdaptedPseudoGradient

variable {v : Sphere2} {p q : criticalPoints (𝓡 2) (sphereHeight v)} (hp : (p : Sphere2) = v)
  (hq : (q : Sphere2) = -v) {h : Fintype.card (Fin 3) = 0 + 3}
  {X : (x : Sphere2) → TangentSpace (𝓡 2) x} {hX : IsAdaptedPseudoGradient (sphereHeight v) X}
  {κ : Type} {c : κ → ℝ}
  {hc : ∀ i (x : criticalPoints (𝓡 2) (sphereHeight v)), c i ≠ sphereHeight v x}
  {hdense : ∀ x y : criticalPoints (𝓡 2) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c)}
  [Fintype (criticalPoints (𝓡 2) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(Sphere2, Sphere2)}
  {hθ : ∀ x : criticalPoints (𝓡 2) (sphereHeight v), θ x = spherePolePoint h}
  {S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 2) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 2) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 2) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k}
  {a : k} (ha : IsUnit a) {y : loopChainAlgebra Sphere2 (spherePolePoint h) k}
  (hS : TwistingCocycle.m (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S) p q =
    a • sphereAttachingChain h k +
      cubicalChainDifferential (MooreLoopSpace Sphere2 (spherePolePoint h)) k y)
  (x₀ : MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))

/-- The DG local system `C_*(F')` of the Hopf map at the pole. -/
local notation "𝓕" => fibrationLocalSystem k hopfSphere2 (spherePolePoint h)

/-- The Barraud–Cornea cocycle of the height function. -/
local notation "𝔪" => hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S

/-- The twisted differential of the DG Morse complex with coefficients in `C_*(F')`. -/
local notation "D" => twistedDifferential (TwistingCocycle.m 𝔪) (DGRightModuleCat.grading 𝓕)
  (DGRightModuleCat.differential 𝓕)

/-- The total grading of the DG Morse complex. -/
local notation "T" => twistedTotalGrading (DGRightModuleCat.grading 𝓕)
  (fun x : criticalPoints (𝓡 2) (sphereHeight v) ↦
    (manifoldMorseIndex (𝓡 2) (sphereHeight v) x : ℤ))

/-- The point `x₀`, as an element of degree `0` of `C_*(F')`. -/
local notation "α₀" => cubicalChainModuleLof
  (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h))
  (MooreLoopSpace Sphere2 (spherePolePoint h)) k 0
  (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))

/-- The attaching cycle acting on the point `x₀`, an element of degree `-1` of `C_*(F')`. -/
local notation "α₁" => op (sphereAttachingChain h k) • α₀

/-- The fibre `F'` of the Hopf map over the pole is nonempty, as the Hopf map is onto. -/
private theorem nonempty_fiber_hopfSphere2 (h : Fintype.card (Fin 3) = 0 + 3) :
    Nonempty (MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)) :=
  let ⟨e, he⟩ := hopfSphere2_surjective (spherePolePoint h)
  ⟨MooreLiftingFunction.fiberIncl hopfSphere2 (spherePolePoint h) ⟨e, he⟩⟩

/-! ### The two critical points -/

include hp hq

omit [Fintype (criticalPoints (𝓡 2) (sphereHeight v))] in
/-- The south pole has smaller index than the north pole. -/
private theorem manifoldMorseIndex_lt :
    (manifoldMorseIndex (𝓡 2) (sphereHeight v) q : ℤ) <
      manifoldMorseIndex (𝓡 2) (sphereHeight v) p := by
  rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp,
    manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq]
  omega

omit [Fintype (criticalPoints (𝓡 2) (sphereHeight v))] in
/-- The two poles are distinct critical points. -/
private theorem ne_of_coe_eq_of_coe_eq_neg : p ≠ q :=
  ne_of_apply_ne (fun z : criticalPoints (𝓡 2) (sphereHeight v) ↦
    (manifoldMorseIndex (𝓡 2) (sphereHeight v) z : ℤ)) (manifoldMorseIndex_lt hp hq).ne'

/-- The coefficient of `p` of the twisted differential. -/
private theorem twistedDifferential_apply_left (f : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕) :
    D f p = DGRightModuleCat.differential 𝓕 (f p) :=
  TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq 𝔪
    (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq) _ (manifoldMorseIndex_lt hp hq) f

/-- The coefficient of `q` of the twisted differential. -/
private theorem twistedDifferential_apply_right (f : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕) :
    D f q = DGRightModuleCat.differential 𝓕 (f q) +
      op (TwistingCocycle.m 𝔪 p q) •
        (InternalGrading.ofDecomposition (DGRightModuleCat.grading 𝓕)).koszulTwist 1 (f p) :=
  TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq 𝔪
    (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq) _ f

omit hp hq

/-! ### Right multiplication by the entry of the cocycle -/

include hS in
/-- On a cycle `α` of `C_*(F')`, the entry `x' = a x + d y` of the Barraud–Cornea cocycle acts as
`a x` up to the boundary of `y` acting on the Koszul twist of `α`. -/
private theorem op_m_smul_eq {α : 𝓕} (hdα : DGRightModuleCat.differential 𝓕 α = 0) :
    op (TwistingCocycle.m 𝔪 p q) • α =
      a • op (sphereAttachingChain h k) • α +
        DGRightModuleCat.differential 𝓕 (op y •
          (InternalGrading.ofDecomposition (DGRightModuleCat.grading 𝓕)).koszulTwist 1 α) := by
  rw [hS, op_add, add_smul, (DGRightModuleCat.isDGRightModule 𝓕).op_map_smul_eq_add y α]
  simp [hdα, smul_assoc]

/-- The attaching cycle acting on the point `x₀` is a cycle of degree `-1`. -/
private theorem α₁_mem : α₁ ∈ DGRightModuleCat.grading 𝓕 (-1) := by
  have := op_smul_mem_of_mem_graded (sphereAttachingChain_mem h k)
    (cubicalChainModuleLof_mem (G := MooreLoopSpace Sphere2 (spherePolePoint h))
      (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀)))
  simpa using this

private theorem differential_α₁ : DGRightModuleCat.differential 𝓕 α₁ = 0 :=
  (DGRightModuleCat.isDGRightModule 𝓕).map_op_smul_eq_zero_of_map_eq_zero
    (cubicalChainDifferential_sphereAttachingChain h k) (cubicalChainModuleDifferential_lof_zero _)

/-- A cycle of `C_*(F')` of degree `-j`, `j ≥ 2`, is a boundary. -/
private theorem mem_range_of_two_le {j : ℤ} (hj : j ≤ -2) {α : 𝓕}
    (hα : α ∈ DGRightModuleCat.grading 𝓕 j) (hdα : DGRightModuleCat.differential 𝓕 α = 0) :
    α ∈ LinearMap.range (DGRightModuleCat.differential 𝓕) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -(i : ℤ) := ⟨(-j).toNat, by omega⟩
  exact (DGRightModuleCat.isDGRightModule 𝓕).mem_range_of_cohomologyGrading_eq_bot
    (fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot k _ (by omega)) hα hdα

/-- `C_*(F')` vanishes in positive degrees. -/
private theorem eq_zero_of_pos {j : ℤ} (hj : 0 < j) {α : 𝓕}
    (hα : α ∈ DGRightModuleCat.grading 𝓕 j) : α = 0 :=
  eq_zero_of_mem_cubicalChainModuleGrading hα hj

include ha hS x₀ in
/-- **Right multiplication by the entry of the cocycle is injective in cohomology** in every
degree other than `-1`: a cycle `α` of `C_*(F')` whose product with `x'` is a boundary is a
boundary. In degree `0` this is the injectivity of `H₀(F') → H₁(F')`, `[x₀] ↦ [x₀ · x]`. -/
private theorem exists_differential_eq_of_op_m_smul {j : ℤ} (hj : j ≠ -1) {α : 𝓕}
    (hα : α ∈ DGRightModuleCat.grading 𝓕 j) (hdα : DGRightModuleCat.differential 𝓕 α = 0) {w : 𝓕}
    (hw : DGRightModuleCat.differential 𝓕 w = op (TwistingCocycle.m 𝔪 p q) • α) :
    ∃ γ, DGRightModuleCat.differential 𝓕 γ = α := by
  rcases lt_trichotomy j 0 with hneg | rfl | hpos
  · exact mem_range_of_two_le (by omega) hα hdα
  · set κ := (InternalGrading.ofDecomposition (DGRightModuleCat.grading 𝓕)).koszulTwist 1
    obtain ⟨r, e, rfl⟩ := exists_smul_point_add_eq_hopfSphere2 k x₀ hα
    -- `a r (x₀ · x) = d w - d (y κ α) - a d (x e)`, so `r (x₀ · x)` is a boundary and `r = 0`.
    have hr : r = 0 := by
      rw [op_m_smul_eq hS hdα, smul_add, smul_comm (op _) r,
        ← (DGRightModuleCat.isDGRightModule 𝓕).leibniz_of_map_eq_zero e
          (cubicalChainDifferential_sphereAttachingChain h k), smul_add] at hw
      refine eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2 k x₀
        ((Submodule.smul_mem_iff_of_isUnit _ ha).1
          ⟨w - op y • κ (r • α₀ + DGRightModuleCat.differential 𝓕 e) -
            a • op (sphereAttachingChain h k) • e, ?_⟩)
      rw [map_sub, map_sub, LinearMap.map_smul _ a, hw]
      abel
    exact ⟨e, by rw [hr, zero_smul, zero_add]⟩
  · exact ⟨0, by rw [map_zero, eq_zero_of_pos hpos hα]⟩

/-- A cycle `β` of `C_*(F')` of degree `-j`, `j ≥ 2`, is a boundary, hence `0 x' + d w`. -/
private theorem exists_op_m_smul_add_eq_of_le {j : ℤ} (hj : j ≤ -2) {β : 𝓕}
    (hβ : β ∈ DGRightModuleCat.grading 𝓕 j) (hdβ : DGRightModuleCat.differential 𝓕 β = 0) :
    ∃ α w, DGRightModuleCat.differential 𝓕 α = 0 ∧
      op (TwistingCocycle.m 𝔪 p q) • α + DGRightModuleCat.differential 𝓕 w = β := by
  obtain ⟨w, rfl⟩ := mem_range_of_two_le hj hβ hdβ
  exact ⟨0, w, map_zero _, by rw [smul_zero, zero_add]⟩

include ha hS x₀ in
/-- **Right multiplication by the entry of the cocycle is onto in cohomology** in every degree
other than `0`: every cycle `β` of `C_*(F')` is `α x' + d w` for a cycle `α`. In degree `-1` this
is the surjectivity of `H₀(F') → H₁(F')`, `[x₀] ↦ [x₀ · x]`. -/
private theorem exists_op_m_smul_add_eq {j : ℤ} (hj : j ≠ 0) {β : 𝓕}
    (hβ : β ∈ DGRightModuleCat.grading 𝓕 j) (hdβ : DGRightModuleCat.differential 𝓕 β = 0) :
    ∃ α w, DGRightModuleCat.differential 𝓕 α = 0 ∧
      op (TwistingCocycle.m 𝔪 p q) • α + DGRightModuleCat.differential 𝓕 w = β := by
  rcases lt_trichotomy j (-1) with hneg | rfl | hpos
  · exact exists_op_m_smul_add_eq_of_le (by omega) hβ hdβ
  · set κ := (InternalGrading.ofDecomposition (DGRightModuleCat.grading 𝓕)).koszulTwist 1
    obtain ⟨r, e, rfl⟩ :=
      exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2 k x₀ hβ hdβ
    -- `β = r (x₀ · x) + d e` is `(a⁻¹ r x₀) x' + d (e - y κ(a⁻¹ r x₀))`.
    have hdα : DGRightModuleCat.differential 𝓕 (((↑ha.unit⁻¹ : k) * r) • α₀) = 0 := by
      rw [map_smul, cubicalChainModuleDifferential_lof_zero, smul_zero]
    refine ⟨((↑ha.unit⁻¹ : k) * r) • α₀, e - op y • κ (((↑ha.unit⁻¹ : k) * r) • α₀), hdα, ?_⟩
    simp only [op_m_smul_eq hS hdα, map_sub, smul_comm (op _) _ α₀, smul_smul, ← mul_assoc,
      ha.mul_val_inv, one_mul]
    abel
  · exact ⟨0, 0, map_zero _, by
      rw [smul_zero, map_zero, add_zero, eq_zero_of_pos (by omega) hβ]⟩

/-! ### Degrees other than `0` and `-3` -/

include hp hq ha hS in
/-- **The DG Morse complex of `S²` with coefficients in the DG local system of the Hopf fibration
has no homology outside the degrees `0` and `-3`.** If the entry of the Barraud–Cornea cocycle of
the height function on `S²` is homologous to `a x` for a unit `a` and the attaching cycle `x` of the
top cell, then every cycle of the DG Morse complex with coefficients in `C_*(F')`, of total degree
`n ∉ {0, -3}`, is a boundary. Like the homology of the total space `S³`, the DG Morse homology
vanishes in these degrees. -/
theorem exists_twistedDifferential_eq_hopfSphere2 {n : ℤ} (hn₀ : n ≠ 0) (hn₃ : n ≠ -3)
    {u : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hu : u ∈ T n) (hDu : D u = 0) :
    ∃ w, D w = u := by
  -- A point of the fibre `F'`, over which `H₀(F')` and `H₁(F')` are free of rank one.
  obtain ⟨x₀⟩ := nonempty_fiber_hopfSphere2 h
  refine TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq 𝔪
    (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq) (manifoldMorseIndex_lt hp hq)
    (DGRightModuleCat.isDGRightModule 𝓕) (fun α hα hdα w hw ↦ ?_) (fun β hβ hdβ ↦ ?_) hu hDu
  · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp] at hα
    exact exists_differential_eq_of_op_m_smul ha hS x₀ (by omega) hα hdα hw
  · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq, Nat.cast_zero, add_zero] at hβ
    exact exists_op_m_smul_add_eq ha hS x₀ hn₀ hβ hdβ

/-! ### Degree `0` -/

section DegreeZero

variable [DecidableEq (criticalPoints (𝓡 2) (sphereHeight v))]

include hp hq in
/-- **The point at the south pole is a cycle of the DG Morse complex**: `x₀ ⊗ q` is a cycle of
degree `0`. -/
theorem twistedDifferential_single_hopfSphere2 : D (Pi.single q α₀) = 0 := by
  have hpq : p ≠ q := ne_of_coe_eq_of_coe_eq_neg hp hq
  funext z
  rcases eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq z with rfl | rfl
  · simp [twistedDifferential_apply_left hp hq, hpq]
  · simp [twistedDifferential_apply_right hp hq, hpq]

include hp hq in
/-- **The homology of the DG Morse complex in degree `0` is generated by the point at the south
pole**: every vector `u` of total degree `0` is a cycle, equal to `r (x₀ ⊗ q) + D w`. Its
coefficient of `p` has the positive degree `2`, so it vanishes, and its coefficient of `q` is
`r x₀ + d e`, since `H₀(F')` is generated by the class of a point. -/
theorem exists_smul_single_add_twistedDifferential_eq_hopfSphere2
    {u : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hu : u ∈ T 0) :
    ∃ (r : k) (w : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕),
      r • (Pi.single q α₀ : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕) + D w = u := by
  have hpq : p ≠ q := ne_of_coe_eq_of_coe_eq_neg hp hq
  have hup : u p = 0 := eq_zero_of_pos (j := 2) (by norm_num) <| by
    simpa [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp] using
      mem_twistedTotalGrading_iff.1 hu p
  obtain ⟨r, e, he⟩ := exists_smul_point_add_eq_hopfSphere2 k x₀ <| by
    simpa [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq] using
      mem_twistedTotalGrading_iff.1 hu q
  refine ⟨r, Pi.single q e, funext fun z ↦ ?_⟩
  rcases eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq z with rfl | rfl
  · simp [twistedDifferential_apply_left hp hq, hpq, hup]
  · simp [twistedDifferential_apply_right hp hq, hpq, he]

include hp hq in
/-- **No nonzero multiple of the point at the south pole is a boundary** of the DG Morse complex: if
`r (x₀ ⊗ q)` is the twisted differential of a vector of total degree `-1`, then `r = 0`. With
`TauCeti.IsAdaptedPseudoGradient.exists_smul_single_add_twistedDifferential_eq_hopfSphere2`, the DG
Morse homology in degree `0` is free of rank one, like the homology `H₀(S³)` of the total space. -/
theorem eq_zero_of_twistedDifferential_eq_smul_single_hopfSphere2 {r : k}
    {w : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hw : w ∈ T (-1))
    (hDw : D w = r • Pi.single q α₀) : r = 0 := by
  have hwp : w p = 0 := eq_zero_of_pos (j := 1) one_pos <| by
    simpa [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp] using
      mem_twistedTotalGrading_iff.1 hw p
  have := congrFun hDw q
  rw [twistedDifferential_apply_right hp hq, hwp, map_zero, smul_zero, add_zero, Pi.smul_apply,
    Pi.single_eq_same] at this
  exact eq_zero_of_smul_point_mem_range_hopfSphere2 k x₀ ⟨_, this⟩

end DegreeZero

/-! ### Degree `-3` -/

include hp hq in
/-- **A cycle of degree `-3` with the attaching cycle acting on a point at the north pole.** There
is a cycle `g` of the DG Morse complex of total degree `-3` whose coefficient of `p` is `x₀ · x`:
the product `(x₀ · x) x'` is a cycle of `C_*(F')` of degree `-2`, hence a boundary `d c`, and
`g = (x₀ · x) ⊗ p + c ⊗ q`. -/
theorem exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2 :
    ∃ g ∈ T (-3), D g = 0 ∧ g p = α₁ := by
  classical
  set κ := (InternalGrading.ofDecomposition (DGRightModuleCat.grading 𝓕)).koszulTwist 1
  have hpq : p ≠ q := ne_of_coe_eq_of_coe_eq_neg hp hq
  have hM := DGRightModuleCat.isDGRightModule 𝓕
  have hκ : κ α₁ ∈ DGRightModuleCat.grading 𝓕 (-1) :=
    InternalGrading.koszulTwist_mem_ofDecomposition _ (α₁_mem x₀) 1
  have hdκ : DGRightModuleCat.differential 𝓕 (κ α₁) = 0 :=
    hM.map_koszulTwist_eq_zero 1 (differential_α₁ x₀)
  -- The product `κ(x₀ · x) x'` is a cycle of degree `-2`, hence a boundary.
  have hmem := op_smul_mem_of_mem_graded (TwistingCocycle.mem_graded 𝔪 p q) hκ
  rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp,
    manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq] at hmem
  replace hmem : op (TwistingCocycle.m 𝔪 p q) • κ α₁ ∈ DGRightModuleCat.grading 𝓕 (-2) := by
    simpa using hmem
  -- It is the boundary of some `c'` of degree `-3`.
  obtain ⟨c', hc'mem, hdc'⟩ := hM.exists_mem_and_map_eq_of_mem_range hmem
    (mem_range_of_two_le le_rfl hmem
      (hM.map_op_smul_eq_zero_of_map_eq_zero (TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq 𝔪
        (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq)) hdκ))
  refine ⟨Pi.single p α₁ - Pi.single q c', ?_, funext fun z ↦ ?_, by simp [hpq]⟩
  · refine mem_twistedTotalGrading_iff.2 fun z ↦ ?_
    rcases eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq z with rfl | rfl
    · simpa [hpq, manifoldMorseIndex_sphereHeight_of_coe_eq_self hp] using α₁_mem x₀
    · simpa [hpq.symm, manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq] using
        neg_mem (show c' ∈ DGRightModuleCat.grading 𝓕 (-3) by simpa using hc'mem)
  · rcases eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq z with rfl | rfl
    · simp [twistedDifferential_apply_left hp hq, hpq, differential_α₁ x₀]
    · simp [twistedDifferential_apply_right hp hq, hpq, hpq.symm, hdc', κ]

include hp hq in
/-- **The homology of the DG Morse complex in degree `-3` is generated by one cycle.** Let `g` be a
cycle of total degree `-3` whose coefficient of `p` is `x₀ · x`, which exists by
`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2`.
Every cycle `u` of total degree `-3` is `r g + D w`: its coefficient of `p` is a `1`-cycle of `F'`,
so `r (x₀ · x) + d e`, and `u - r g` has a boundary as coefficient of `p`, while every `3`-cycle of
`F'` is a boundary. -/
theorem exists_smul_add_twistedDifferential_eq_hopfSphere2
    {g : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hg : g ∈ T (-3)) (hDg : D g = 0)
    (hgp : g p = α₁) {u : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hu : u ∈ T (-3))
    (hDu : D u = 0) :
    ∃ (r : k) (w : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕), r • g + D w = u := by
  -- The coefficient of `p` of `u` is a `1`-cycle, `r (x₀ · x) + d e`.
  have hup := mem_twistedTotalGrading_iff.1 hu p
  rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hp] at hup
  have hdup := congrFun hDu p
  rw [twistedDifferential_apply_left hp hq, Pi.zero_apply] at hdup
  obtain ⟨r, e, he⟩ :=
    exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2 k x₀ (by simpa using hup) hdup
  -- `u - r g` is a cycle of degree `-3` whose coefficient of `p` is the boundary `d e`, and every
  -- `3`-cycle of `F'` is a boundary.
  obtain ⟨w, hw⟩ := TwistingCocycle.exists_twistedDifferential_eq_of_map_eq_apply_left 𝔪
    (eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq) (manifoldMorseIndex_lt hp hq)
    (DGRightModuleCat.isDGRightModule 𝓕) (fun β hβ hdβ ↦ exists_op_m_smul_add_eq_of_le
      (j := -3) (by norm_num)
      (by simpa [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq] using hβ) hdβ)
    (sub_mem hu (Submodule.smul_mem _ r hg)) (u := u - r • g)
    (by rw [map_sub, map_smul, hDu, hDg, smul_zero, sub_zero]) (γ := e)
    (by rw [Pi.sub_apply, Pi.smul_apply, hgp, ← he, add_sub_cancel_left])
  exact ⟨r, w, by rw [hw, add_sub_cancel]⟩

include hp hq in
/-- **No nonzero multiple of the generator of degree `-3` is a boundary** of the DG Morse complex:
for a vector `g` whose coefficient of `p` is `x₀ · x`, if `r g` is a twisted differential, then
`r = 0`, since the coefficient of `p` of a twisted differential is a boundary of `C_*(F')` and
`r (x₀ · x)` is not one unless `r = 0`. With
`TauCeti.IsAdaptedPseudoGradient.exists_smul_add_twistedDifferential_eq_hopfSphere2`, the DG Morse
homology in degree `-3` is free of rank one, like the homology `H₃(S³)` of the total space. -/
theorem eq_zero_of_twistedDifferential_eq_smul_hopfSphere2
    {g : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hgp : g p = α₁) {r : k}
    {w : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕} (hDw : D w = r • g) : r = 0 := by
  have := congrFun hDw p
  rw [twistedDifferential_apply_left hp hq, Pi.smul_apply, hgp] at this
  exact eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2 k x₀ ⟨_, this⟩

/-! ### The component at the maximum -/

/-- The DG Morse complex with coefficients in `C_*(F')`. -/
local notation "𝒦" => hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓕

/-- The vector of coefficients of an element of degree `n` of the DG Morse complex. -/
local notation "𝒦e" => twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 𝔪)
  (TwistingCocycle.twisting 𝔪) (DGRightModuleCat.isDGRightModule 𝓕)

/-- The component at the maximum `p` in degree `-3`, with values in `H^{-1}(C_*(F')) = H₁(F')`.
The north pole has maximal index: its Morse index `2` is the dimension of `S²`. -/
local notation "μ" => hX.dgMorseMaxComponent (isMorse_sphereHeight v) hdense hθ hc S 𝓕
  (Eq.trans (manifoldMorseIndex_sphereHeight_of_coe_eq_self hp)
    (Eq.symm finrank_euclideanSpace_fin)) (-3)

include hp in
/-- **The component at the maximum of the generator of degree `-3` is the class of the fibre.** Let
`g` be a cycle of the DG Morse complex of total degree `-3` whose coefficient of `p` is `x₀ · x`,
as `TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2`
provides. The component at the maximum sends its class to the class of `x₀ · x` in
`H^{-1}(C_*(F')) = H₁(F')`, a generator of the homology of the circle fibre of the Hopf map
(`TauCeti.exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2`). So the component at
the maximum sends the generator to `[S¹]`. It is related to the shriek map `i_!` of the inclusion
of a point in `TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Umkehr` only up to an entry of the
continuation cocycle between the minima, and the value of `i_!` is not computed. -/
theorem coe_dgMorseMaxComponent_homologyπ_hopfSphere2 (g : (𝒦).X (-3))
    (hg : ((𝒦).d (-3) (-3 + 1)).hom g = 0) (hgp : (𝒦e (-3) g : _ → 𝓕) p = α₁) :
    (μ (((𝒦).homologyπ (-3)).hom ((𝒦).moduleCatCyclesMk g (-3 + 1) (by simp) hg)) :
        (DGRightModuleCat.isDGRightModule 𝓕).Cohomology) =
      Submodule.Quotient.mk ⟨α₁, (DGRightModuleCat.isDGRightModule 𝓕).mem_cycles.2
        ((DGRightModuleCat.isDGRightModule 𝓕).map_op_smul_eq_zero_of_map_eq_zero
          (cubicalChainDifferential_sphereAttachingChain h k)
          (cubicalChainModuleDifferential_lof_zero _))⟩ := by
  rw [coe_dgMorseMaxComponent_homologyπ]
  exact congrArg _ (Subtype.ext hgp)

include hp hq in
/-- The component at the maximum is injective in degree `-3`: a class `[u]` whose coefficient
`u p` is a boundary is `r [g] + D w` with `r (x₀ · x)` a boundary, so `r = 0` and `u` is a
boundary. -/
private theorem injective_dgMorseMaxComponent_hopfSphere2 : Function.Injective μ := by
  obtain ⟨x₀⟩ := nonempty_fiber_hopfSphere2 h
  obtain ⟨g, hgT, hDg, hgp⟩ := exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2
    (hX := hX) (hdense := hdense) (hθ := hθ) (S := S) hp hq x₀
  refine (injective_iff_map_eq_zero _).2 fun α hα ↦ ?_
  obtain ⟨z, hz, rfl⟩ := (𝒦).exists_homologyπ_moduleCatCyclesMk_eq (-3 + 1) (by simp) α
  rw [dgMorseMaxComponent_homologyπ_eq_zero_iff] at hα
  set u := (𝒦e (-3) z : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕)
  have hDu : D u = 0 := (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl _).1 hz
  obtain ⟨r, w, hw⟩ := exists_smul_add_twistedDifferential_eq_hopfSphere2 hp hq x₀ hgT hDg hgp
    (SetLike.coe_mem _) hDu
  obtain ⟨β, hβ⟩ := LinearMap.mem_range.1 hα
  have hr : r = 0 := by
    refine eq_zero_of_smul_op_sphereAttachingChain_smul_point_mem_range_hopfSphere2 k x₀
      ⟨β - w p, ?_⟩
    have hwp := congrFun hw p
    rw [Pi.add_apply, Pi.smul_apply, hgp, twistedDifferential_apply_left hp hq] at hwp
    rw [map_sub, hβ]
    exact (eq_sub_of_add_eq hwp).symm
  rw [hr, zero_smul, zero_add] at hw
  obtain ⟨y, hy⟩ := mem_range_twistedCochainComplex_d_of_twistedDifferential_eq _ _ _
    (by norm_num : (-4 : ℤ) + 1 = -3) _ hw
  refine ((𝒦).moduleCat_homologyπ_eq_zero_iff_exists_d_eq (by simp) _).2 ⟨y, ?_⟩
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact hy

include hp hq in
/-- The component at the maximum is onto in degree `-3`: a class of `H₁(F')` is `r [x₀ · x]`, the
component at the maximum of the class of `r g`. -/
private theorem surjective_dgMorseMaxComponent_hopfSphere2 : Function.Surjective μ := by
  obtain ⟨x₀⟩ := nonempty_fiber_hopfSphere2 h
  obtain ⟨g, hgT, hDg, hgp⟩ := exists_twistedDifferential_eq_zero_and_apply_eq_hopfSphere2
    (hX := hX) (hdense := hdense) (hθ := hθ) (S := S) hp hq x₀
  have hM := DGRightModuleCat.isDGRightModule 𝓕
  rintro ⟨γ, hγ⟩
  obtain ⟨β, hβmem, rfl⟩ := hM.mem_cohomologyGrading.1 hγ
  obtain ⟨r, e, he⟩ := exists_smul_op_sphereAttachingChain_smul_point_add_eq_hopfSphere2 k x₀
    (by simpa [finrank_euclideanSpace_fin] using hβmem) (hM.mem_cycles.1 β.property)
  -- The cycle `r g`, as an element of the DG Morse complex.
  set G : (𝒦).X (-3) := (𝒦e (-3)).symm ⟨r • g, Submodule.smul_mem _ r hgT⟩ with hG
  have hGe : (𝒦e (-3) G : criticalPoints (𝓡 2) (sphereHeight v) → 𝓕) = r • g := by
    rw [hG, LinearEquiv.apply_symm_apply]
  have hdG : ((𝒦).d (-3) (-3 + 1)).hom G = 0 :=
    (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl G).2 (by rw [hGe, map_smul, hDg, smul_zero])
  refine ⟨((𝒦).homologyπ (-3)).hom ((𝒦).moduleCatCyclesMk G (-3 + 1) (by simp) hdG),
    Subtype.ext ?_⟩
  rw [coe_dgMorseMaxComponent_homologyπ, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    hM.quotientMk_eq_zero_iff, hM.mem_boundaries]
  refine ⟨-e, ?_⟩
  rw [map_neg, Submodule.coe_sub, Submodule.coe_mk, hGe, Pi.smul_apply, hgp, ← he]
  abel

include hp hq in
/-- **The component at the maximum is an isomorphism in degree `-3`**: it maps the DG Morse
homology of `S²` with coefficients in the DG local system `C_*(F')` of the Hopf fibration,
in total degree `-3`, bijectively onto `H^{-1}(C_*(F')) = H₁(F')`. Both are free of rank one, on
the class of a cycle `g` whose coefficient of `p` is `x₀ · x` and on the class of `x₀ · x`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ_hopfSphere2`). In the
homological grading it is a map `H₃ → H₁(F')` from the DG Morse homology in the degree of the
fundamental class of the total space `S³`. The bijectivity holds for every twisting chain system:
unlike the vanishing in the degrees `-1` and `-2`, it does not need the Barraud–Cornea entry to be
a unit multiple of the attaching cycle. Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`, the
component at the maximum detects the shriek map of the inclusion of a point of `S²`
(`TauCeti.Geometry.Manifold.Morse.DG.Sphere.Hopf.Umkehr`). -/
theorem bijective_dgMorseMaxComponent_hopfSphere2 : Function.Bijective μ :=
  ⟨injective_dgMorseMaxComponent_hopfSphere2 hp hq,
    surjective_dgMorseMaxComponent_hopfSphere2 hp hq⟩

include hp hq in
/-- **Every nonzero class of degree `-3` is detected on the top column** `E^∞_{2,*}` of the index
spectral sequence of the DG Morse complex of `S²` with coefficients in the DG local system of the
Hopf fibration. Barraud, Damian, Humilière and Oancea characterize the classes living over the
fundamental class of the base as those detected on this top column (their Proposition 2.6), so this
is the DG Morse form of the statement that the class of `S³` lives over that of `S²`. The north
pole is the only critical point of maximal index, so the
top column detects exactly the classes with nonzero component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero`),
and in degree `-3` this component is injective
(`TauCeti.IsAdaptedPseudoGradient.bijective_dgMorseMaxComponent_hopfSphere2`). -/
theorem indexToTopColumnEInfty_ne_zero_hopfSphere2 {α : (𝒦).homology (-3)} (hα : α ≠ 0) :
    ((𝔪).indexToTopColumnEInfty (DGRightModuleCat.differential 𝓕)
        (DGRightModuleCat.isDGRightModule 𝓕)
        (fun z ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := sphereHeight v) z)
        (-3)).hom α ≠ 0 := by
  rw [Ne, hX.indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero
    (isMorse_sphereHeight v) hdense hθ hc S 𝓕
    ((manifoldMorseIndex_sphereHeight_of_coe_eq_self hp).trans finrank_euclideanSpace_fin.symm)
    (fun _ hz ↦ eq_of_manifoldMorseIndex_sphereHeight_eq hp two_ne_zero
      (hz.trans finrank_euclideanSpace_fin))]
  exact fun h0 ↦ hα ((bijective_dgMorseMaxComponent_hopfSphere2 hp hq).1
    (h0.trans (map_zero _).symm))

end IsAdaptedPseudoGradient

end TauCeti
