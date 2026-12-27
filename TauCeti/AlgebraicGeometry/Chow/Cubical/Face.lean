/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Restriction
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Specializing
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Face maps on cubical cycles

Let `X` be a scheme locally of finite type over a field. The cubical cycles of degree `n + 1` meet
every face of the cube `𝔸ⁿ⁺¹_X` in the expected dimension, so they can be pulled back to the faces
as cycles, with intersection multiplicities. The face in direction `i` on which the coordinate `x_i`
is `ε ∈ {0, 1}` is the zero locus of the function `x_i - ε`, and the pullback of a cycle `α` to it
is the intersection `(x_i - ε) · α` (`Chow.principalIntersection`), which is supported on the face,
regarded as a cycle on the smaller cube.

Admissibility is what makes this work twice. It keeps the dimension of the intersection with a face
as expected, and it passes to the faces, so the pullback is again a cubical cycle. For two different
directions it rules out common components of codimension one, so that the intersections with the two
equations commute (`Chow.principalIntersection_comm`). This gives the cubical identity
`∂_l^δ ∘ ∂_i^ε = ∂_{i'}^ε ∘ ∂_{l'}^δ` as an identity of cycles, not only of cycle classes. Here `l'`
is `i.succAbove l` and `i'` is `l.predAbove i`, the indexing of `TauCeti.CubicalModule`.

The face maps commute with flat pullback along a morphism of bases, and so with open restriction.
The square formed by the faces of the two cubes and the induced maps of cubes is cartesian, so this
follows from the compatibility of intersections with functions and flat pullback
(`Chow.pullback_principalIntersection`). They also commute with pushforward along proper morphisms
of bases, by the projection formula `Chow.map_principalIntersection_of_isProper`.

The parameter `ε` is `false` for the face at `0` and `true` for the face at `1`. In the coordinate
`t / (t - 1)` on `ℙ¹ \ {1}` these are the faces `t = 0` and `t = ∞`.

## Main declarations

* `Chow.cubicalFace`: the face maps `∂_i^ε` from cubical cycles of degree `n + 1` to degree `n`;
* `Chow.map_cubicalFace`: the pushforward of `∂_i^ε α` to the larger cube is `(x_i - ε) · α`;
* `Chow.cubicalFace_single_apply`: the coefficients of a face of an integral closed subscheme `W`
  are orders of vanishing of `x_i - ε` on `W`;
* `Chow.cubicalFace_comp_cubicalFace`: the cubical identity;
* `Chow.coe_cubicalFace_eq_pullback`: the faces of the pullback of a cycle along a flat map of
  cubes over `k`, of pure relative dimension, when the equation of a face pulls back to the equation
  of a face;
* `Chow.cubicalCyclesPullback_cubicalFace` and `Chow.cubicalCyclesRestrict_cubicalFace`: the face
  maps commute with flat pullback and with open restriction;
* `Chow.cubicalCyclesMap_cubicalFace`: the face maps commute with proper pushforward.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §2.1 and §2.2.
* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3 and Theorem 2.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {n : ℕ} [IsLocallyNoetherian X]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

include k in
private lemma principalRestriction_mem_cubicalCycles (i : Fin (n + 1)) (ε : Bool)
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin (n + 1)); X) ℤ} (hα : α ∈ cubicalCycles X j (n + 1)) :
    principalRestriction (cubeFace X i (if ε then 1 else 0))
      (cubeFaceEquation X i (if ε then 1 else 0)) α ∈ cubicalCycles X j n := by
  refine mem_cubicalCycles_iff.mpr fun y hy ↦ mem_admissibleCubePoints_iff.mpr <|
    mem_pointsOfDimension_and_closure_of_mem_support_principalRestriction k
      (fun _ _ hZ h ↦ ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 i ε).mono h) (fun x hx ↦ ?_) hy
  rw [add_assoc, ← Nat.cast_add_one]
  exact mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp hα hx)

/-- The face map `∂_i^ε` on cubical cycles: the pullback of a cycle to the face `x_i = ε` of the
cube, with intersection multiplicities. The face at `0` is `ε = false`, that at `1` is
`ε = true`. -/
def cubicalFace (j : ℤ) (i : Fin (n + 1)) (ε : Bool) :
    cubicalCycles X j (n + 1) →+ cubicalCycles X j n :=
  ((principalRestriction (cubeFace X i (if ε then 1 else 0))
    (cubeFaceEquation X i (if ε then 1 else 0))).comp
      (cubicalCycles X j (n + 1)).subtype).codRestrict _
    fun α ↦ principalRestriction_mem_cubicalCycles k i ε α.property

/-- Forgetting admissibility, a face map is the restriction of cycles to the face. -/
theorem coe_cubicalFace (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1)) :
    (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) =
      principalRestriction (cubeFace X i (if ε then 1 else 0))
        (cubeFaceEquation X i (if ε then 1 else 0)) α.val :=
  (rfl)

/-- The coefficient of `∂_i^ε α` at `y` is that of `(x_i - ε) · α` at the image of `y`. -/
theorem cubicalFace_apply (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1))
    (y : 𝔸(ULift.{u} (Fin n); X)) :
    (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) y =
      principalIntersection (cubeFaceEquation X i (if ε then 1 else 0)) (α : AlgebraicCycle _ ℤ)
        (cubeFace X i (if ε then 1 else 0) y) := by
  rw [coe_cubicalFace, principalRestriction_apply]

/-- **Faces as intersections.** The pushforward of `∂_i^ε α` along the inclusion of the face is the
intersection `(x_i - ε) · α`. -/
theorem map_cubicalFace (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1)) :
    AlgebraicCycle.map (cubeFace X i (if ε then 1 else 0)) height height
        (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) =
      principalIntersection (cubeFaceEquation X i (if ε then 1 else 0))
        (α : AlgebraicCycle _ ℤ) := by
  rw [coe_cubicalFace, map_principalRestriction (ker_cubeFace i _)]

/-- The coefficients of the faces of an integral closed subscheme `W` of the cube are the orders of
vanishing of `x_i - ε` on `W`. -/
theorem cubicalFace_single_apply [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); X)] (i : Fin (n + 1))
    (ε : Bool) {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    (f : W ⟶ 𝔸(ULift.{u} (Fin (n + 1)); X)) [IsClosedImmersion f]
    (hf : Function.locallyFinsuppWithin.single (f (genericPoint W)) 1 ∈ cubicalCycles X j (n + 1))
    {w : W} {y : 𝔸(ULift.{u} (Fin n); X)} (hwy : f w = cubeFace X i (if ε then 1 else 0) y) :
    (cubicalFace k j i ε ⟨_, hf⟩ : AlgebraicCycle _ ℤ) y =
      W.ord (W.germToFunctionField ⊤
        (f.appTop (cubeFaceEquation X i (if ε then 1 else 0)))) w := by
  rw [cubicalFace_apply, ← hwy, principalIntersection_single_apply]

/-- The face `∂_i^ε` of a cycle whose closure misses the face `x_i = ε` is zero. -/
theorem cubicalFace_eq_zero (i : Fin (n + 1)) (ε : Bool) {α : cubicalCycles X j (n + 1)}
    (h : ∀ v ∈ (α : AlgebraicCycle _ ℤ).support,
      Disjoint (closure {v}) (Set.range (cubeFace X i (if ε then 1 else 0)))) :
    cubicalFace k j i ε α = 0 := by
  ext y
  refine Function.notMem_support.mp fun hy ↦ ?_
  rw [Function.mem_support, cubicalFace_apply] at hy
  obtain ⟨v, hv, hvy, -⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection k
    (x := cubeFace X i (if ε then 1 else 0) y) hy
  exact Set.disjoint_left.mp (h v hv) (specializes_iff_mem_closure.mp hvy) ⟨_, rfl⟩

omit [IsLocallyNoetherian X] in
/-- The equations of two faces in different directions intersect a cubical cycle properly. -/
private lemma height_add_one_ne_of_mem_support {α : cubicalCycles X j (n + 2)} (i : Fin (n + 2))
    (l : Fin (n + 1)) (ε δ : Bool) {v x : 𝔸(ULift.{u} (Fin (n + 2)); X)}
    (hv : v ∈ (α : AlgebraicCycle _ ℤ).support) (hvx : v ⤳ x)
    (hi : x ∈ Set.range (cubeFace X i (if ε then 1 else 0)))
    (hl : x ∈ Set.range (cubeFace X (i.succAbove l) (if δ then 1 else 0))) :
    height x + 1 ≠ height v := by
  obtain ⟨y, rfl⟩ := hi
  obtain ⟨z, rfl⟩ : y ∈ Set.range (cubeFace X l (if δ then 1 else 0)) := by
    rw [mem_range_cubeFace_iff] at hl ⊢
    rwa [← cubeFace_appTop_cubeFaceEquation_succAbove i l (if ε then 1 else 0),
      ← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage]
  obtain ⟨hdim, hadm⟩ := mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp α.property hv)
  -- The double face of the closure of `v` has dimension at most `j + n`.
  have hadm' := (isAdmissibleCubeSupport_succ_iff.mp hadm).2 i ε
  obtain ⟨b, hb, hbj⟩ := ((isAdmissibleCubeSupport_succ_iff.mp hadm').2 l δ).exists_height_le
    (y := z) (specializes_iff_mem_closure.mp hvx)
  rw [Scheme.Hom.height_apply_eq_height, Scheme.Hom.height_apply_eq_height]
  exact (height_add_one_lt_height_of_mem_pointsOfDimension hdim hb (by push_cast; omega)).ne

/-- **The cubical identity for face maps on cycles**, with the indexing of
`TauCeti.CubicalModule`. -/
theorem cubicalFace_comp_cubicalFace (i : Fin (n + 2)) (l : Fin (n + 1)) (ε δ : Bool) :
    (cubicalFace k j l δ).comp (cubicalFace (X := X) k j i ε) =
      (cubicalFace k j (l.predAbove i) ε).comp (cubicalFace k j (i.succAbove l) δ) := by
  ext1 α
  apply Subtype.ext
  have hl := cubeFace_appTop_cubeFaceEquation_succAbove (S := X) i l (if ε then 1 else 0)
    (if δ then 1 else 0)
  have hi := cubeFace_appTop_cubeFaceEquation_succAbove (S := X) (i.succAbove l) (l.predAbove i)
    (if δ then 1 else 0) (if ε then 1 else 0)
  rw [Fin.succAbove_succAbove_predAbove] at hi
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, coe_cubicalFace, coe_cubicalFace,
    coe_cubicalFace, coe_cubicalFace, ← hl, ← hi]
  exact principalRestriction_principalRestriction_comm k (ker_cubeFace i _) (ker_cubeFace _ _)
    (cubeFace_cubeFace i l _ _) fun v hv x ↦ height_add_one_ne_of_mem_support i l ε δ hv

section Functoriality

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Faces of a pulled-back cycle.** Let `g` be a flat map of cubes over `k`, of pure relative
dimension `e`, that restricts to a map `g'` from a face of the source to a face of the target, and
suppose that the equation of the face of the target pulls back to the equation of the face of the
source. If a cubical cycle `β` is the pullback of `α` along `g`, then the face of `β` is the
pullback of the face of `α` along `g'`. -/
theorem coe_cubicalFace_eq_pullback {j' : ℤ} {m : ℕ} {i : Fin (n + 1)} {l : Fin (m + 1)}
    {ε : Bool} {g : 𝔸(ULift.{u} (Fin (m + 1)); Y) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); X)}
    {g' : 𝔸(ULift.{u} (Fin m); Y) ⟶ 𝔸(ULift.{u} (Fin n); X)} [Flat g]
    [g.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e g]
    (w : cubeFace Y l (if ε then 1 else 0) ≫ g = g' ≫ cubeFace X i (if ε then 1 else 0))
    (hg : g.appTop (cubeFaceEquation X i (if ε then 1 else 0)) =
      cubeFaceEquation Y l (if ε then 1 else 0))
    {α : cubicalCycles X j (n + 1)} {β : cubicalCycles Y j' (m + 1)}
    (hβ : (β : AlgebraicCycle _ ℤ) = AlgebraicCycle.pullback g (α : AlgebraicCycle _ ℤ)) :
    (cubicalFace k j' l ε β : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback g' (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) := by
  refine AlgebraicCycle.map_height_injective_of_isClosedImmersion
    (cubeFace Y l (if ε then 1 else 0)) ?_
  rw [map_cubicalFace, hβ, AlgebraicCycle.map_height_pullback_of_isClosedImmersion
      (isPullback_cubeFace_of_appTop_cubeFaceEquation w hg),
    map_cubicalFace, pullback_principalIntersection k g e, hg]

/-- **The face maps commute with flat pullback** of cubical cycles: for `f` flat of pure relative
dimension `e`, `∂_i^ε (f^* α) = f^* (∂_i^ε α)`. -/
theorem cubicalCyclesPullback_cubicalFace (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1)) :
    cubicalCyclesPullback k f e j n (cubicalFace k j i ε α) =
      cubicalFace k (j + e) i ε (cubicalCyclesPullback k f e j (n + 1) α) := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have he : f.appTop (if ε then 1 else 0) = (if ε then 1 else 0) := by cases ε <;> simp
  have w := map_cubeFace (n := n) i (if ε then 1 else 0) f
  rw [he] at w
  apply Subtype.ext
  rw [coe_cubicalCyclesPullback]
  exact (coe_cubicalFace_eq_pullback k e w.symm (by rw [map_appTop_cubeFaceEquation, he])
    (coe_cubicalCyclesPullback ..)).symm

/-- The face maps commute with restriction of cubical cycles to an open subscheme. -/
theorem cubicalCyclesRestrict_cubicalFace (f : Y ⟶ X) [IsOpenImmersion f] (i : Fin (n + 1))
    (ε : Bool) (α : cubicalCycles X j (n + 1)) :
    cubicalCyclesRestrict k f j n (cubicalFace k j i ε α) =
      cubicalFace k j i ε (cubicalCyclesRestrict k f j (n + 1) α) := by
  apply Subtype.ext
  ext y
  rw [cubicalCyclesRestrict_apply, cubicalFace_apply, cubicalFace_apply]
  -- Restriction is the flat pullback for the structure over `k` induced from `X`; the faces do not
  -- depend on the structure over `k`.
  refine f.induced_over (Spec (.of k)) ?_
  intro _ _ _
  have h := congr(($(cubicalCyclesPullback_cubicalFace k f 0 i ε α) : AlgebraicCycle _ ℤ) y)
  rwa [cubicalFace_apply, coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict,
    cubicalCyclesRestrict_apply, cubicalFace_apply,
    coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict] at h

/-- **The face maps commute with proper pushforward** of cubical cycles: for `f` proper,
`f_* (∂_i^ε α) = ∂_i^ε (f_* α)`. -/
theorem cubicalCyclesMap_cubicalFace (f : Y ⟶ X) [IsProper f] (i : Fin (n + 1)) (ε : Bool)
    (α : cubicalCycles Y j (n + 1)) :
    cubicalCyclesMap f j n (cubicalFace k j i ε α) =
      cubicalFace k j i ε (cubicalCyclesMap f j (n + 1) α) := by
  have he : f.appTop (if ε then 1 else 0) = (if ε then 1 else 0) := by cases ε <;> simp
  have hw := map_cubeFace (n := n) i (if ε then 1 else 0) f
  rw [he] at hw
  have hp (m : ℕ) : IsProper (AffineSpace.map (ULift.{u} (Fin m)) f) :=
    MorphismProperty.of_isPullback (isPullback_map f).flip inferInstance
  have hs {S T : Scheme.{u}} (g : S ⟶ T) [IsProper g] : SpecializingMap g :=
    g.isClosedMap.specializingMap
  apply Subtype.ext
  refine AlgebraicCycle.map_height_injective_of_isClosedImmersion
    (cubeFace X i (if ε then 1 else 0)) ?_
  rw [map_cubicalFace, coe_cubicalCyclesMap, coe_cubicalCyclesMap,
    ← AlgebraicCycle.map_height_comp_of_specializingMap _ _ (hs _) (hs _),
    ← map_principalIntersection_of_isProper _ k, map_appTop_cubeFaceEquation, he,
    ← map_cubicalFace k, ← AlgebraicCycle.map_height_comp_of_specializingMap _ _ (hs _) (hs _)]
  simp only [hw]

end Functoriality

end TauCeti.AlgebraicGeometry.Chow
