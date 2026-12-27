/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Face
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-!
# Degeneracies of face-admissible cubical cycles

Let `X` be a locally Noetherian scheme. The projection of the cube `𝔸ⁿ⁺¹_X ⟶ 𝔸ⁿ_X` that forgets the
coordinate `i` is a relative affine line, so it pulls a cycle on the smaller cube back to a cycle on
the larger one, of dimension one more. This file shows that the pullback of a face-admissible cycle
is face-admissible, and so defines the degeneracy maps
`σ_i : cubicalCycles X j n →+ cubicalCycles X j (n + 1)` (`Chow.cubicalCyclesDegen`). Their images
generate the subgroups of degenerate cycles. With the differential given by the face maps
`Chow.cubicalFace`, the quotients by these subgroups form the normalized cubical cycle complex,
whose homology groups are the cubical higher Chow groups.

A face in a coordinate other than the dummy coordinate of a degeneracy commutes with it. Since the
degeneracy is a flat pullback along a coordinate projection, and the face is cartesian over the
corresponding face of the smaller cube, this follows from the compatibility of intersections with
functions and flat pullback (`Chow.pullback_principalIntersection`).

Admissibility holds because the faces of an inverse image `π_i⁻¹(Z)` are `Z` itself, for the two
faces in the coordinate `i`, and the inverse images of the faces of `Z` for the others. The fibres
of `π_i` are integral, so all multiplicities are one: the degeneracy of the integral closed
subscheme with generic point `π_i v` is the one with generic point `v`, for `v` the generic point of
a fibre of `π_i`.

## Main declarations

* `Chow.isAdmissibleCubeSupport_preimage_cubeForget_iff`: the inverse image of a support under a
  coordinate projection is admissible exactly when the support is.
* `Chow.mem_admissibleCubePoints_succ_iff_of_isFiberGenericPoint`: the integral generators in
  degree `n + 1` that are inverse images come from the integral generators in degree `n`.
* `Chow.cubicalCyclesDegen`: the degeneracy maps on cubical cycles.
* `Chow.cubicalCyclesDegen_single`: the degeneracy of an integral generator is an integral
  generator.
* `Chow.mem_range_cubicalCyclesDegen_iff`: the image of `σ_i` consists of the cycles whose points
  are generic in their fibres under the projection.
* `Chow.cubicalCyclesDegen_surjective_of_dim_le`: in the top dimension grading every cycle of
  positive cube degree is degenerate.
* `Chow.cubicalCyclesDegen_comp_cubicalCyclesDegen`: the cubical identity
  `σ_i σ_l = σ_{l'} σ_{i'}`, where `l'` is `i.succAbove l` and `i'` is `l.predAbove i`, in the
  indexing of `TauCeti.CubicalModule`.
* `Chow.cubicalFace_succAbove_cubicalCyclesDegen`: the identity `∂_{l'}^ε σ_l = σ_{i'} ∂_i^ε`, where
  `l'` is `l.succAbove i` and `i'` is `i.predAbove l`, for a face in another coordinate.
* `Chow.cubicalFace_comp_cubicalCyclesDegen_self`: the cubical identity `∂_i^ε σ_i = id`, as an
  identity of cycles.
* `Chow.cubicalCyclesPullback_cubicalCyclesDegen`,
  `Chow.cubicalCyclesRestrict_cubicalCyclesDegen` and `Chow.cubicalCyclesMap_cubicalCyclesDegen`:
  over a field, the degeneracies commute with pullback, open restriction and pushforward along
  universally closed morphisms locally of finite type.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §1.6 and §2.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X Y : Scheme.{u}} {j : ℤ} {n : ℕ}

/-- The inverse image of an admissible support under a coordinate projection of cubes is
admissible, in the same dimension grading. -/
lemma IsAdmissibleCubeSupport.preimage_cubeForget [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin n); X)} (hZ : IsAdmissibleCubeSupport X j n Z) (i : Fin (n + 1)) :
    IsAdmissibleCubeSupport X j (n + 1) (cubeForget X i ⁻¹' Z) := by
  have hdim (m : ℕ) (i : Fin (m + 1)) (W : Set 𝔸(ULift.{u} (Fin m); X))
      (hW : IsAdmissibleCubeSupport X j m W) (y) (hy : y ∈ cubeForget X i ⁻¹' W) :
      ∃ b : ℕ, height y ≤ b ∧ (b : ℤ) ≤ j + (m + 1 : ℕ) := by
    have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin (m + 1)); X) :=
      LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (m + 1)); X) ↘ X)
    obtain ⟨b, hb, hj⟩ := hW.exists_height_le hy
    refine ⟨b + 1, ?_, by push_cast; omega⟩
    exact (height_le_height_add_of_relativeDimensionLE (cubeForget X i) 1 y).trans (by
      push_cast; gcongr)
  -- The faces in the coordinate `i` recover `Z`.
  have hself (m : ℕ) (i : Fin (m + 1)) (a) (W : Set 𝔸(ULift.{u} (Fin m); X)) :
      cubeFace X i a ⁻¹' (cubeForget X i ⁻¹' W) = W := by
    ext y
    simp only [Set.mem_preimage, section_apply (cubeFace_cubeForget i a)]
  induction n with
  | zero =>
    refine isAdmissibleCubeSupport_succ_iff.mpr ⟨hdim _ i Z hZ, fun l ε ↦ ?_⟩
    obtain rfl : l = i := Subsingleton.elim (α := Fin 1) _ _
    rwa [hself]
  | succ n ih =>
    refine isAdmissibleCubeSupport_succ_iff.mpr ⟨hdim _ i Z hZ, fun l ε ↦ ?_⟩
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
    · rwa [hself]
    · convert ih ((isAdmissibleCubeSupport_succ_iff.mp hZ).2 l ε) (l.predAbove i) using 1
      exact Scheme.Hom.preimage_preimage_eq_of_comp_eq (cubeFace_cubeForget_succAbove i l _) Z

/-- The inverse image of a support under a coordinate projection of cubes is admissible exactly when
the support is. -/
@[simp]
lemma isAdmissibleCubeSupport_preimage_cubeForget_iff [IsLocallyNoetherian X]
    {Z : Set 𝔸(ULift.{u} (Fin n); X)} {i : Fin (n + 1)} :
    IsAdmissibleCubeSupport X j (n + 1) (cubeForget X i ⁻¹' Z) ↔
      IsAdmissibleCubeSupport X j n Z := by
  refine ⟨fun h ↦ ((isAdmissibleCubeSupport_succ_iff.mp h).2 i false).mono fun y hy ↦ ?_,
    fun h ↦ h.preimage_cubeForget i⟩
  rwa [Set.mem_preimage, Set.mem_preimage, section_apply (cubeFace_cubeForget i _)]

section Degen

variable [IsLocallyNoetherian X]

/-- Coordinate projections of cubes match the integral generators of the cubical cycle groups: the
generic point `y` of a fibre of the projection `π` is the generic point of an admissible integral
support in degree `n + 1` exactly when `π y` is one in degree `n`. -/
lemma mem_admissibleCubePoints_succ_iff_of_isFiberGenericPoint {i : Fin (n + 1)}
    {y : 𝔸(ULift.{u} (Fin (n + 1)); X)} (hy : (cubeForget X i).IsFiberGenericPoint y) :
    y ∈ admissibleCubePoints X j (n + 1) ↔ cubeForget X i y ∈ admissibleCubePoints X j n := by
  rw [mem_admissibleCubePoints_iff, mem_admissibleCubePoints_iff,
    hy.closure_singleton_eq_preimage (Flat.generalizingMap _),
    isAdmissibleCubeSupport_preimage_cubeForget_iff, mem_pointsOfDimension, mem_pointsOfDimension,
    height_eq_height_cubeForget_add_one i hy]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb, hj⟩
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    refine ⟨c, ?_, by push_cast at hj; omega⟩
    exact (WithTop.add_right_inj ENat.one_ne_top).mp (by exact_mod_cast hb)
  · rintro ⟨b, hb, hj⟩
    exact ⟨b + 1, by rw [hb]; norm_cast, by push_cast; omega⟩

/-- The degeneracy `σ_i` on cubical cycles over a locally Noetherian scheme: the pullback of a cycle
along the projection of the cube forgetting the coordinate `i`. -/
def cubicalCyclesDegen (j : ℤ) (i : Fin (n + 1)) :
    cubicalCycles X j n →+ cubicalCycles X j (n + 1) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X)
  ((AlgebraicCycle.pullback (cubeForget X i)).comp (cubicalCycles X j n).subtype).codRestrict _
    fun α ↦ pullback_mem_cubicalCycles _ (e := 1)
      (fun _ hy ↦ by exact_mod_cast height_eq_height_cubeForget_add_one i hy)
      (fun _ hW ↦ hW.preimage_cubeForget i) (by push_cast; ring) α.property

/-- The coefficient of a degenerate cycle at a point is the coefficient of the original cycle at its
projection, times the multiplicity of the fibre. The multiplicity is one at the generic points of
the fibres and zero elsewhere. -/
@[simp]
lemma cubicalCyclesDegen_apply (i : Fin (n + 1)) (α : cubicalCycles X j n)
    (y : 𝔸(ULift.{u} (Fin (n + 1)); X)) :
    (cubicalCyclesDegen j i α : AlgebraicCycle _ ℤ) y =
      (α : AlgebraicCycle _ ℤ) (cubeForget X i y) *
        AlgebraicCycle.pullbackMultiplicity (cubeForget X i) y :=
  letI := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X)
  AlgebraicCycle.pullback_apply (cubeForget X i) _ y

/-- Forgetting face admissibility, a degeneracy is the pullback of algebraic cycles along the
coordinate projection. -/
lemma coe_cubicalCyclesDegen [IsLocallyNoetherian 𝔸(ULift.{u} (Fin (n + 1)); X)] (i : Fin (n + 1))
    (α : cubicalCycles X j n) :
    (cubicalCyclesDegen j i α : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (cubeForget X i) α.val :=
  (rfl)

/-- At the generic point of a fibre of the coordinate projection, a degenerate cycle has the
coefficient of the original cycle at the projected point. -/
lemma cubicalCyclesDegen_apply_of_isFiberGenericPoint (i : Fin (n + 1)) (α : cubicalCycles X j n)
    {y : 𝔸(ULift.{u} (Fin (n + 1)); X)} (hy : (cubeForget X i).IsFiberGenericPoint y) :
    (cubicalCyclesDegen j i α : AlgebraicCycle _ ℤ) y =
      (α : AlgebraicCycle _ ℤ) (cubeForget X i y) := by
  rw [cubicalCyclesDegen_apply, AlgebraicCycle.pullbackMultiplicity_eq_one_of_isReduced_fiber _ hy,
    Nat.cast_one, mul_one]

/-- A degenerate cycle has coefficient zero at the points that are not generic in their fibre under
the coordinate projection. -/
lemma cubicalCyclesDegen_apply_of_not_isFiberGenericPoint (i : Fin (n + 1))
    (α : cubicalCycles X j n) {y : 𝔸(ULift.{u} (Fin (n + 1)); X)}
    (hy : ¬ (cubeForget X i).IsFiberGenericPoint y) :
    (cubicalCyclesDegen j i α : AlgebraicCycle _ ℤ) y = 0 := by
  rw [cubicalCyclesDegen_apply, AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint _ hy,
    Nat.cast_zero, mul_zero]

/-- The degeneracy of an integral generator is an integral generator: for `v` the generic point of
its fibre under the coordinate projection `π`, the degeneracy of `c [π v]` is `c [v]`. -/
lemma cubicalCyclesDegen_single [DecidableEq 𝔸(ULift.{u} (Fin n); X)]
    [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); X)] (i : Fin (n + 1))
    {v : 𝔸(ULift.{u} (Fin (n + 1)); X)} (hv : (cubeForget X i).IsFiberGenericPoint v) (c : ℤ)
    (h : Function.locallyFinsuppWithin.single (cubeForget X i v) c ∈ cubicalCycles X j n) :
    (cubicalCyclesDegen j i ⟨_, h⟩ : AlgebraicCycle _ ℤ) =
      Function.locallyFinsuppWithin.single v c := by
  have := LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X)
  rw [coe_cubicalCyclesDegen, AlgebraicCycle.pullback_single_of_isFiberGenericPoint _ hv]

/-- The degeneracies are injective. -/
lemma cubicalCyclesDegen_injective (i : Fin (n + 1)) :
    Function.Injective (cubicalCyclesDegen (X := X) j i) := by
  intro α β h
  ext x
  -- Compare the coefficients at the generic point of the fibre over `x`.
  have hv := (cubeForget X i).isFiberGenericPoint_fiberι_genericPoint x.val
  simpa only [cubicalCyclesDegen_apply_of_isFiberGenericPoint i _ hv,
    (cubeForget X i).apply_fiberι] using
    congr($(h).val ((cubeForget X i).fiberι x.val (genericPoint _)))

/-- **The image of a degeneracy.** A cubical cycle is degenerate in the direction `i` exactly when
its points are generic in their fibres under the projection forgetting the coordinate `i`. -/
theorem mem_range_cubicalCyclesDegen_iff {i : Fin (n + 1)} {α : cubicalCycles X j (n + 1)} :
    α ∈ (cubicalCyclesDegen j i).range ↔
      ∀ v ∈ (α : AlgebraicCycle _ ℤ).support, (cubeForget X i).IsFiberGenericPoint v := by
  let p := cubeForget X i
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨β, rfl⟩ v hv
    by_contra hvg
    exact hv (cubicalCyclesDegen_apply_of_not_isFiberGenericPoint i β hvg)
  -- Restrict `α` along the map `s` sending a point to the generic point of its fibre.
  let s (x : 𝔸(ULift.{u} (Fin n); X)) : 𝔸(ULift.{u} (Fin (n + 1)); X) := p.fiberι x (genericPoint _)
  have hs (x) : p.IsFiberGenericPoint (s x) := p.isFiberGenericPoint_fiberι_genericPoint x
  have hps (x) : p (s x) = x := p.apply_fiberι _ _
  have hsp {y} (hy : p.IsFiberGenericPoint y) : s (p y) = y :=
    (hy.eq_fiberι_genericPoint rfl).symm
  let β := Function.locallyFinsupp.comap s (p.continuous_fiberι_genericPoint p.isOpenMap)
    (Function.LeftInverse.injective hps) α.val
  have hβ : β ∈ cubicalCycles X j n := mem_cubicalCycles_iff.mpr fun x hx ↦ by
    have := (mem_admissibleCubePoints_succ_iff_of_isFiberGenericPoint (hs x)).mp
      (mem_cubicalCycles_iff.mp α.property (by simpa [β] using hx))
    rwa [hps] at this
  refine ⟨⟨β, hβ⟩, cubicalCycles_ext fun ⟨y, _⟩ ↦ ?_⟩
  by_cases hy : p.IsFiberGenericPoint y
  · rw [cubicalCyclesDegen_apply_of_isFiberGenericPoint i _ hy]
    exact (Function.locallyFinsupp.comap_apply _ _ _ _ _).trans (congrArg _ (hsp hy))
  · rw [cubicalCyclesDegen_apply_of_not_isFiberGenericPoint i _ hy, eq_comm]
    exact Function.notMem_support.mp fun hv ↦ hy (h y hv)

/-- If the base has dimension at most `d`, every cubical cycle of positive cube degree in the
dimension grading `d` is degenerate, in every direction. -/
theorem cubicalCyclesDegen_surjective_of_dim_le {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (i : Fin (n + 1)) : Function.Surjective (cubicalCyclesDegen (X := X) d i) := by
  refine fun α ↦ mem_range_cubicalCyclesDegen_iff.mpr fun v hv ↦
    ((cubeForget X i).isFiberGenericPoint_iff_forall_specializes v).mpr fun w _ hwv ↦ ?_
  -- The point `v` has the maximal dimension `d + n + 1`, so it has no proper generization.
  obtain ⟨b, hb, hbd⟩ := mem_pointsOfDimension.mp
    (mem_admissibleCubePoints_iff.mp (mem_cubicalCycles_iff.mp α.property hv)).1
  obtain ⟨c, hc, hcd⟩ := (isAdmissibleCubeSupport_univ_of_dim_le hX (n + 1)).exists_height_le
    (Set.mem_univ w)
  by_contra hne
  have hlt : v < w := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hwv) fun h ↦
    hne (hwv.antisymm (Scheme.le_iff_specializes.mp h)).eq
  have h := (height_strictMono hlt (hb ▸ ENat.natCast_lt_top b)).trans_le hc
  rw [hb, Nat.cast_lt] at h
  omega

/-- **The cubical identity for degeneracies.** Inserting dummy coordinates at `i` and
`i.succAbove l` in either order gives the same cycle. -/
theorem cubicalCyclesDegen_comp_cubicalCyclesDegen (i : Fin (n + 2)) (l : Fin (n + 1)) :
    (cubicalCyclesDegen (X := X) j i).comp (cubicalCyclesDegen j l) =
      (cubicalCyclesDegen j (i.succAbove l)).comp (cubicalCyclesDegen j (l.predAbove i)) := by
  have hN (m : ℕ) : IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); X) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); X) ↘ X)
  refine AddMonoidHom.ext fun α ↦ Subtype.ext ?_
  simp only [AddMonoidHom.comp_apply, coe_cubicalCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, cubeForget_cubeForget i l]

end Degen

/-- The degeneracies commute with restriction of cubical cycles to an open subscheme. -/
theorem cubicalCyclesRestrict_cubicalCyclesDegen (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsOpenImmersion f] (i : Fin (n + 1)) (α : cubicalCycles X j n) :
    cubicalCyclesRestrict k f j (n + 1) (cubicalCyclesDegen j i α) =
      cubicalCyclesDegen j i (cubicalCyclesRestrict k f j n α) := by
  have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin n)) f) :=
    MorphismProperty.of_isPullback (isPullback_map f).flip inferInstance
  ext y
  have hp := congr($(map_cubeForget i f) y)
  simp only [Scheme.Hom.comp_apply] at hp
  simp only [cubicalCyclesRestrict_apply, cubicalCyclesDegen_apply, hp,
    AlgebraicCycle.pullbackMultiplicity_of_isPullback (isPullback_map_cubeForget i f)]

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **The cubical identity for a face of a degenerate cycle in its dummy coordinate.** Both faces
in the direction `i` of a cycle pulled back along the projection forgetting the coordinate `i` are
the original cycle, with multiplicity one. -/
theorem cubicalFace_comp_cubicalCyclesDegen_self (i : Fin (n + 1)) (ε : Bool) :
    (cubicalFace k j i ε).comp (cubicalCyclesDegen j i) =
      AddMonoidHom.id (cubicalCycles X j n) := by
  have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin (n + 1)); X) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); X) ↘ X)
  ext α y
  rw [AddMonoidHom.comp_apply, cubicalFace_apply, coe_cubicalCyclesDegen,
    principalIntersection_pullback_eq_map_of_section (cubeFace_cubeForget i _) (ker_cubeFace i _)
      fun x hx ↦ ?_,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion, AddMonoidHom.id_apply]
  -- The generic points of the fibres do not lie on the face.
  by_contra h
  obtain ⟨z, rfl⟩ := mem_range_cubeFace_iff.mpr h
  exact not_isFiberGenericPoint_cubeFace i _ z hx

/-- Restricting a degenerate cycle to a face in its dummy coordinate recovers the cycle. -/
@[simp]
theorem cubicalFace_cubicalCyclesDegen_self (i : Fin (n + 1)) (ε : Bool)
    (α : cubicalCycles X j n) : cubicalFace k j i ε (cubicalCyclesDegen j i α) = α :=
  congr($(cubicalFace_comp_cubicalCyclesDegen_self k i ε) α)

/-- The degeneracies commute with pullback of cubical cycles, in particular with flat pullback. -/
theorem cubicalCyclesPullback_cubicalCyclesDegen (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (i : Fin (n + 1)) (α : cubicalCycles X j n) :
    cubicalCyclesPullback k f e j (n + 1) (cubicalCyclesDegen j i α) =
      cubicalCyclesDegen (j + e) i (cubicalCyclesPullback k f e j n α) := by
  have hN (S : Scheme.{u}) [IsLocallyNoetherian S] (m : ℕ) :
      IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); S) ↘ S)
  apply Subtype.ext
  rw [coe_cubicalCyclesPullback, coe_cubicalCyclesDegen, coe_cubicalCyclesDegen,
    coe_cubicalCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map_cubeForget i f) _

include k in
omit [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- The degeneracies commute with pushforward of cubical cycles along universally closed morphisms
locally of finite type to a scheme locally of finite type over a field `k`. -/
theorem cubicalCyclesMap_cubicalCyclesDegen (f : Y ⟶ X) [UniversallyClosed f]
    [LocallyOfFiniteType f] (i : Fin (n + 1)) (α : cubicalCycles Y j n) :
    cubicalCyclesMap f j (n + 1) (cubicalCyclesDegen j i α) =
      cubicalCyclesDegen j i (cubicalCyclesMap f j n α) := by
  have hN (S : Scheme.{u}) [IsLocallyNoetherian S] (m : ℕ) :
      IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); S) ↘ S)
  have hF (S : Scheme.{u}) [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
      (m : ℕ) : LocallyOfFiniteType (𝔸(ULift.{u} (Fin m); S) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((𝔸(ULift.{u} (Fin m); S) ↘ S) ≫ S ↘ Spec (.of k)))
  apply Subtype.ext
  rw [coe_cubicalCyclesMap, coe_cubicalCyclesDegen, coe_cubicalCyclesDegen, coe_cubicalCyclesMap]
  refine f.induced_over (Spec (.of k)) ?_
  intro _ _ _
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map_cubeForget i f) 1 _

/-- **Faces of degenerate cycles in the other coordinates.** A face in a coordinate other than the
dummy coordinate of a degeneracy commutes with the degeneracy, up to reindexing:
`∂_{l'}^ε ∘ σ_l = σ_{i'} ∘ ∂_i^ε`, where `l'` is `l.succAbove i` and `i'` is `i.predAbove l`, in the
indexing of `TauCeti.CubicalModule`. -/
theorem cubicalFace_succAbove_cubicalCyclesDegen (l : Fin (n + 2)) (i : Fin (n + 1)) (ε : Bool)
    (α : cubicalCycles X j (n + 1)) :
    cubicalFace k j (l.succAbove i) ε (cubicalCyclesDegen j l α) =
      cubicalCyclesDegen j (i.predAbove l) (cubicalFace k j i ε α) := by
  apply Subtype.ext
  refine AlgebraicCycle.map_height_injective_of_isClosedImmersion
    (cubeFace X (l.succAbove i) (if ε then 1 else 0)) ?_
  rw [map_cubicalFace, coe_cubicalCyclesDegen, coe_cubicalCyclesDegen,
    AlgebraicCycle.map_height_pullback_of_isClosedImmersion
      (isPullback_cubeFace_succAbove_cubeForget l i _),
    map_cubicalFace, pullback_principalIntersection k (cubeForget X l) 1,
    cubeForget_appTop_cubeFaceEquation]

end OverField

end TauCeti.AlgebraicGeometry.Chow
