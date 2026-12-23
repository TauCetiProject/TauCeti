/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Basic
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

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

The parameter `ε` is `false` for the face at `0` and `true` for the face at `1`. In the coordinate
`t / (t - 1)` on `ℙ¹ \ {1}` these are the faces `t = 0` and `t = ∞`.

## Main declarations

* `Chow.cubicalFace`: the face maps `∂_i^ε` from cubical cycles of degree `n + 1` to degree `n`;
* `Chow.map_cubicalFace`: the pushforward of `∂_i^ε α` to the larger cube is `(x_i - ε) · α`;
* `Chow.cubicalFace_single_apply`: the coefficients of a face of an integral closed subscheme `W`
  are orders of vanishing of `x_i - ε` on `W`;
* `Chow.cubicalFace_comp_cubicalFace`: the cubical identity.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §2.1.
* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 2.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {n : ℕ} [IsLocallyNoetherian X]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The pullback of a cycle on the cube to the face `x_i = ε`, without admissibility conditions. -/
private def facePullback (i : Fin (n + 1)) (ε : Bool) :
    AlgebraicCycle 𝔸(ULift.{u} (Fin (n + 1)); X) ℤ →+ AlgebraicCycle 𝔸(ULift.{u} (Fin n); X) ℤ :=
  AddMonoidHom.mk' (fun α ↦ Function.locallyFinsupp.comap (cubeFace X i (if ε then 1 else 0))
      (cubeFace X i (if ε then 1 else 0)).continuous
      (cubeFace X i (if ε then 1 else 0)).isClosedEmbedding.injective
      (principalIntersection (cubeFaceEquation X i (if ε then 1 else 0)) α))
    fun α β ↦ by rw [map_add, Function.locallyFinsupp.comap_add]

private lemma facePullback_apply (i : Fin (n + 1)) (ε : Bool)
    (α : AlgebraicCycle 𝔸(ULift.{u} (Fin (n + 1)); X) ℤ) (y : 𝔸(ULift.{u} (Fin n); X)) :
    facePullback i ε α y = principalIntersection (cubeFaceEquation X i (if ε then 1 else 0)) α
      (cubeFace X i (if ε then 1 else 0) y) :=
  Function.locallyFinsupp.comap_apply _ _ _ _ y

include k in
private lemma facePullback_mem_cubicalCycles (i : Fin (n + 1)) (ε : Bool)
    {α : AlgebraicCycle 𝔸(ULift.{u} (Fin (n + 1)); X) ℤ} (hα : α ∈ cubicalCycles X j (n + 1)) :
    facePullback i ε α ∈ cubicalCycles X j n := by
  let F := cubeFace X i (if ε then 1 else 0)
  let : LocallyOfFiniteType (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X) ≫ X ↘ Spec (.of k)))
  refine mem_cubicalCycles_iff.mpr fun y hy ↦ ?_
  rw [Function.mem_support, facePullback_apply] at hy
  obtain ⟨v, hv, hvy, -, hh⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection k
    (x := F y) hy
  obtain ⟨hdim, hadm⟩ := mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp hα hv)
  refine mem_admissibleCubePoints_iff.mpr
    ⟨?_, ((isAdmissibleCubeSupport_succ_iff.mp hadm).2 i ε).mono ?_⟩
  · -- The dimension drops by one.
    obtain ⟨m, hm, hmj⟩ := mem_pointsOfDimension.mp hdim
    rw [hm, F.height_apply_eq_height] at hh
    have hne : height y ≠ ⊤ := fun h ↦ by simp [h] at hh
    lift height y to ℕ using hne with b hb
    have hb' : b + 1 = m := by exact_mod_cast hh
    exact mem_pointsOfDimension.mpr ⟨b, hb.symm, by push_cast at hmj; omega⟩
  · -- The closure of `y` lies in the face of the closure of `v`.
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hvy))
      (isClosed_closure.preimage F.continuous)

/-- The face map `∂_i^ε` on cubical cycles: the pullback of a cycle to the face `x_i = ε` of the
cube, with intersection multiplicities. The face at `0` is `ε = false`, that at `1` is
`ε = true`. -/
def cubicalFace (j : ℤ) (i : Fin (n + 1)) (ε : Bool) :
    cubicalCycles X j (n + 1) →+ cubicalCycles X j n :=
  ((facePullback i ε).comp (cubicalCycles X j (n + 1)).subtype).codRestrict _
    fun α ↦ facePullback_mem_cubicalCycles k i ε α.property

/-- The coefficient of `∂_i^ε α` at `y` is that of `(x_i - ε) · α` at the image of `y`. -/
theorem cubicalFace_apply (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1))
    (y : 𝔸(ULift.{u} (Fin n); X)) :
    (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) y =
      principalIntersection (cubeFaceEquation X i (if ε then 1 else 0)) (α : AlgebraicCycle _ ℤ)
        (cubeFace X i (if ε then 1 else 0) y) :=
  facePullback_apply i ε _ y

/-- **Faces as intersections.** The pushforward of `∂_i^ε α` along the inclusion of the face is the
intersection `(x_i - ε) · α`. -/
theorem map_cubicalFace (i : Fin (n + 1)) (ε : Bool) (α : cubicalCycles X j (n + 1)) :
    AlgebraicCycle.map (cubeFace X i (if ε then 1 else 0)) height height
        (cubicalFace k j i ε α : AlgebraicCycle _ ℤ) =
      principalIntersection (cubeFaceEquation X i (if ε then 1 else 0))
        (α : AlgebraicCycle _ ℤ) := by
  ext y
  by_cases hy : y ∈ Set.range (cubeFace X i (if ε then 1 else 0))
  · obtain ⟨x, rfl⟩ := hy
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, cubicalFace_apply]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy, eq_comm]
    exact Function.notMem_support.mp fun h ↦
      hy (mem_range_cubeFace_iff.mpr (support_principalIntersection_subset _ _ h))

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
  let : LocallyOfFiniteType (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X) ≫ X ↘ Spec (.of k)))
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
    (hi : x ∉ Scheme.basicOpen _ (cubeFaceEquation X i (if ε then 1 else 0)))
    (hl : x ∉ Scheme.basicOpen _ (cubeFaceEquation X (i.succAbove l) (if δ then 1 else 0))) :
    height x + 1 ≠ height v := by
  obtain ⟨y, rfl⟩ := mem_range_cubeFace_iff.mpr hi
  obtain ⟨z, rfl⟩ : y ∈ Set.range (cubeFace X l (if δ then 1 else 0)) := by
    rw [mem_range_cubeFace_iff,
      ← cubeFace_appTop_cubeFaceEquation_succAbove i l (if ε then 1 else 0),
      ← Scheme.preimage_basicOpen_top]
    exact hl
  obtain ⟨hdim, hadm⟩ := mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp α.property hv)
  -- The double face of the closure of `v` has dimension at most `j + n`.
  have hadm' := (isAdmissibleCubeSupport_succ_iff.mp hadm).2 i ε
  obtain ⟨b, hb, hbj⟩ := ((isAdmissibleCubeSupport_succ_iff.mp hadm').2 l δ).exists_height_le
    (y := z) (specializes_iff_mem_closure.mp hvx)
  obtain ⟨m, hm, hmj⟩ := mem_pointsOfDimension.mp hdim
  rw [Scheme.Hom.height_apply_eq_height, Scheme.Hom.height_apply_eq_height, hm]
  intro h
  have hbm : m ≤ b + 1 := by
    have : (m : ℕ∞) ≤ b + 1 := h.symm.le.trans (by gcongr)
    exact_mod_cast this
  push_cast at hmj
  omega

/-- The pushforward of an iterated face to the cube is an iterated intersection. -/
private lemma map_cubicalFace_cubicalFace (i : Fin (n + 2)) (l : Fin (n + 1)) (ε δ : Bool)
    (α : cubicalCycles X j (n + 2))
    {f : 𝔸(ULift.{u} (Fin n); X) ⟶ 𝔸(ULift.{u} (Fin (n + 2)); X)} [QuasiCompact f]
    (hf : f = cubeFace X l (if δ then 1 else 0) ≫ cubeFace X i (if ε then 1 else 0)) :
    AlgebraicCycle.map f height height
        (cubicalFace k j l δ (cubicalFace k j i ε α) : AlgebraicCycle _ ℤ) =
      principalIntersection (cubeFaceEquation X (i.succAbove l) (if δ then 1 else 0))
        (principalIntersection (cubeFaceEquation X i (if ε then 1 else 0))
          (α : AlgebraicCycle _ ℤ)) := by
  subst hf
  rw [AlgebraicCycle.map_height_comp_of_isClosedImmersion, map_cubicalFace,
    ← cubeFace_appTop_cubeFaceEquation_succAbove i l (if ε then 1 else 0),
    map_principalIntersection, map_cubicalFace]

/-- **The cubical identity for face maps on cycles**, with the indexing of
`TauCeti.CubicalModule`. -/
theorem cubicalFace_comp_cubicalFace (i : Fin (n + 2)) (l : Fin (n + 1)) (ε δ : Bool) :
    (cubicalFace k j l δ).comp (cubicalFace (X := X) k j i ε) =
      (cubicalFace k j (l.predAbove i) ε).comp (cubicalFace k j (i.succAbove l) δ) := by
  let : LocallyOfFiniteType (𝔸(ULift.{u} (Fin (n + 2)); X) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin (n + 2)); X) ↘ X) ≫ X ↘ Spec (.of k)))
  ext1 α
  refine Subtype.ext (AlgebraicCycle.map_height_injective_of_isClosedImmersion
    (cubeFace X l (if δ then 1 else 0) ≫ cubeFace X i (if ε then 1 else 0)) ?_)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    map_cubicalFace_cubicalFace k i l ε δ α rfl,
    map_cubicalFace_cubicalFace k (i.succAbove l) (l.predAbove i) δ ε α (cubeFace_cubeFace i l _ _),
    Fin.succAbove_succAbove_predAbove]
  exact principalIntersection_comm k _ _ fun v hv x hvx hl hi ↦
    height_add_one_ne_of_mem_support i l ε δ hv hvx hi hl

end TauCeti.AlgebraicGeometry.Chow
