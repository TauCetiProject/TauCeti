/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Algebra.PositiveDegrees.RestrictScalars
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Map
public import TauCeti.Analysis.Convex.Recession.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Group
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Directed affine walls

A directed wall couples a rational-normal polyhedral support to a supported degree ray
and an integral conormal. Its label lies in the completed BCH wall group of the ray and
normal, formed after restricting scalars from the coefficient ring to the rationals.

The degree and tangent lattices are independent. Incomingness is a recession condition
on the support in the positive projected degree direction. Consequently it is insensitive
to translating the wall, and a wall with zero projected degree is incoming.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Basic.lean` and
`DirectedWall/Hyperplane.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The direction and label conventions follow T. Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5),
Definition 2.2 and Remark 2.3.
-/

public section

noncomputable section

open Set
open scoped Pointwise

namespace TauCeti

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ)

/-- A directed affine wall with an integral conormal and a completed BCH label. -/
@[ext]
structure DirectedWall where
  /-- The integral conormal specifying the positive side of crossings. -/
  normal : Λ →+ ℤ
  /-- The conormal is nonzero. -/
  normal_ne_zero : normal ≠ 0
  /-- The supported primitive degree ray. -/
  ray : SupportedRay d
  /-- The projected degree is tangent to the wall. -/
  normal_direction : normal (ρ ray.generator) = 0
  /-- The polyhedral support as a subset of the ambient real vector space. -/
  support : Set V
  /-- The support is nonempty. -/
  support_nonempty : support.Nonempty
  /-- The support admits a presentation with rational normals and real offsets. -/
  rational_support : IsRationalNormalPolyhedron h support
  /-- The support spans a hyperplane with the specified conormal. -/
  direction_support : (affineSpan ℝ support).direction = (h.realCharacter normal).ker
  /-- The completed wall label. -/
  label : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)
  /-- The label lies in the completed group of the ray and normal. -/
  label_mem : label ∈ (H.restrictScalars ℚ).wallGroup d ray normal

namespace DirectedWall

variable {h H} (W : DirectedWall (d := d) h H)

/-- The support is a closed convex polyhedron. -/
theorem isConvexPolyhedron : IsConvexPolyhedron W.support :=
  W.rational_support.isConvexPolyhedron

/-- The extension of a wall's integral normal to the ambient vector space is nonzero. -/
theorem realCharacter_normal_ne_zero : h.realCharacter W.normal ≠ 0 := by
  intro he
  exact W.normal_ne_zero (h.realCharacter_injective (by simpa using he))

/-- The support has codimension one. -/
theorem finrank_direction_add_one :
    Module.finrank ℝ (affineSpan ℝ W.support).direction + 1 = Module.finrank ℝ V := by
  let := h.finiteDimensional
  rw [W.direction_support]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero W.realCharacter_normal_ne_zero

/-- The velocity of the wall is the negative of the projected primitive degree. -/
def direction : V := -i (ρ W.ray.generator)

/-- The signed velocity in terms of the primitive generator. -/
theorem direction_def : W.direction = -i (ρ W.ray.generator) := (rfl)

/-- A wall is incoming if its positive projected degree lies in the recession cone. -/
def Incoming : Prop := i (ρ W.ray.generator) ∈ recessionCone ℝ W.support

/-- A wall is outgoing if its positive projected degree is outside the recession cone. -/
def Outgoing : Prop := ¬ W.Incoming

/-- An incoming wall contains the positive ray from every point of the support. -/
theorem incoming_iff :
    W.Incoming ↔ ∀ x ∈ W.support, ∀ t : ℝ, 0 ≤ t → x + t • i (ρ W.ray.generator) ∈ W.support :=
  mem_recessionCone

/-- An outgoing wall has a support point that leaves the support along the positive ray. -/
theorem outgoing_iff :
    W.Outgoing ↔ ∃ x ∈ W.support, ∃ t : ℝ, 0 ≤ t ∧ x + t • i (ρ W.ray.generator) ∉ W.support := by
  simp only [Outgoing, incoming_iff, not_forall, exists_prop]

/-- The positive projected degree is tangent to the wall. -/
theorem geometricDirection_mem_direction_support :
    i (ρ W.ray.generator) ∈ (affineSpan ℝ W.support).direction := by
  simp [W.direction_support, h.realCharacter_apply, W.normal_direction]

/-- The velocity of the wall is tangent to its support. -/
theorem direction_mem : W.direction ∈ (affineSpan ℝ W.support).direction := by
  rw [W.direction_def]
  exact Submodule.neg_mem _ W.geometricDirection_mem_direction_support

/-- Incomingness can be tested using any actual degree on the supported ray. -/
theorem incoming_iff_of_mem_rayDegrees {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    W.Incoming ↔ i (ρ n) ∈ recessionCone ℝ W.support := by
  obtain ⟨a, ha, rfl⟩ := (SupportedRay.mem_rayDegrees.mp hn).2
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
    (recessionCone ℝ W.support).smul_mem_iff (by exact_mod_cast ha)]
  rfl

/-- A primitive degree killed by the projection gives an incoming wall. -/
theorem incoming_of_degreeDirection_eq_zero (hz : ρ W.ray.generator = 0) : W.Incoming := by
  rw [Incoming, hz, map_zero]
  exact (recessionCone ℝ W.support).zero_mem

/-- The extended normal takes a constant value along the support. -/
theorem normal_apply_eq {x y : V} (hx : x ∈ W.support) (hy : y ∈ W.support) :
    h.realCharacter W.normal x = h.realCharacter W.normal y :=
  (h.realCharacter W.normal).apply_eq_of_direction_le_ker W.direction_support.le hx hy

/-- The positive geometric direction of any actual degree on the ray is tangent to the wall. -/
theorem geometricDirection_mem_direction_support_of_mem_rayDegrees {n : Γ}
    (hn : n ∈ W.ray.rayDegrees) : i (ρ n) ∈ (affineSpan ℝ W.support).direction := by
  obtain ⟨a, _, rfl⟩ := (SupportedRay.mem_rayDegrees.mp hn).2
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ W.geometricDirection_mem_direction_support

/-- Outgoingness can be tested using the projected direction of any actual degree on the ray. -/
theorem outgoing_iff_notMem_recessionCone_of_mem_rayDegrees {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    W.Outgoing ↔ i (ρ n) ∉ recessionCone ℝ W.support :=
  not_congr (W.incoming_iff_of_mem_rayDegrees hn)

/-- At each cutoff, the logarithms of labels of parallel walls commute in the Lie algebra. -/
theorem lie_log_projection_eq_zero_of_direction_eq (B : DirectedWall (d := d) h H)
    (he : (affineSpan ℝ W.support).direction = (affineSpan ℝ B.support).direction) (k : ℕ) :
    ⁅BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
        (CompletedGroup.projection k W.label),
      BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
        (CompletedGroup.projection k B.label)⁆ = 0 := by
  have hn := B.geometricDirection_mem_direction_support
  have hn' := W.geometricDirection_mem_direction_support
  rw [← he, W.direction_support] at hn
  rw [he, B.direction_support] at hn'
  let Hk := (H.restrictScalars ℚ).truncated d k
  refine Hk.lie_eq_zero_of_mem_raySubmodule_of_apply_eq_zero ?_ ?_
    (DirectedWallSpaces.mem_wallGroup_iff.mp W.label_mem k)
    (DirectedWallSpaces.mem_wallGroup_iff.mp B.label_mem k)
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn'

/-- The order-`k` wall logarithm has no component outside the actual degrees on the ray. -/
theorem decompose_log_projection_eq_zero_of_notMem_rayDegrees (k : ℕ)
    {n : Γ} (hn : n ∉ W.ray.rayDegrees) :
    (DirectSum.decompose (d.truncatedGrading (fun n => (ℒ n).restrictScalars ℚ) k)
      (BCHGroup.log (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k)
        (CompletedGroup.projection k W.label)) n :
        d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) = 0 :=
  ((H.restrictScalars ℚ).truncated d k).decompose_eq_zero_of_notMem_rayDegrees
    (DirectedWallSpaces.mem_wallGroup_iff.mp W.label_mem k) hn

/-- Walls whose affine spans have the same direction have commuting labels. -/
theorem commute_label_of_direction_eq (W' : DirectedWall (d := d) h H)
    (he : (affineSpan ℝ W.support).direction = (affineSpan ℝ W'.support).direction) :
    Commute W.label W'.label := by
  have hn := W'.geometricDirection_mem_direction_support
  have hn' := W.geometricDirection_mem_direction_support
  rw [← he, W.direction_support] at hn
  rw [he, W'.direction_support] at hn'
  refine DirectedWallSpaces.commute_of_mem_wallGroup_of_apply_eq_zero ?_ ?_ W.label_mem W'.label_mem
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn'

/-- Translate a wall in the ambient space, carrying its coorientation and label along. -/
def translate (a : V) : DirectedWall (d := d) h H where
  normal := W.normal
  normal_ne_zero := W.normal_ne_zero
  ray := W.ray
  normal_direction := W.normal_direction
  support := a +ᵥ W.support
  support_nonempty := W.support_nonempty.image (a +ᵥ ·)
  rational_support := W.rational_support.image
    (⟨AffineEquiv.constVAdd ℝ V a, AddEquiv.refl Λ, fun _ => rfl⟩ : Toric.IntegralAffineEquiv h h)
  direction_support := by
    have hspan := AffineSubspace.map_span (AffineEquiv.constVAdd ℝ V a).toAffineMap W.support
    have himage : (AffineEquiv.constVAdd ℝ V a).toAffineMap '' W.support = a +ᵥ W.support :=
      rfl
    rw [← himage, ← hspan, AffineSubspace.map_direction]
    simpa using W.direction_support
  label := W.label
  label_mem := W.label_mem

/-- Translation moves the support by the given vector. -/
@[simp]
theorem translate_support (a : V) : (W.translate a).support = a +ᵥ W.support := (rfl)

/-- Translation preserves the integral conormal. -/
@[simp]
theorem translate_normal (a : V) : (W.translate a).normal = W.normal := (rfl)

/-- Translation preserves the degree ray. -/
@[simp]
theorem translate_ray (a : V) : (W.translate a).ray = W.ray := (rfl)

/-- Translation preserves the completed label. -/
@[simp]
theorem translate_label (a : V) : (W.translate a).label = W.label := (rfl)

/-- Incomingness is invariant under translation. -/
@[simp]
theorem incoming_translate_iff (a : V) : (W.translate a).Incoming ↔ W.Incoming := by
  simp [Incoming]

/-- Outgoingness is invariant under translation. -/
@[simp]
theorem outgoing_translate_iff (a : V) : (W.translate a).Outgoing ↔ W.Outgoing := by
  simp [Outgoing]

variable (h H) in
/-- The full hyperplane at the specified real offset, with a tangent degree and wall-group label. -/
def ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : (H.restrictScalars ℚ).wallGroup d w m) :
    DirectedWall (d := d) h H := by
  have hsurj : Function.Surjective (h.realCharacter m) :=
    LinearMap.surjective_iff_ne_zero.mpr
      (fun he => hm (h.realCharacter_injective (by simpa using he)))
  refine {
    normal := m
    normal_ne_zero := hm
    ray := w
    normal_direction := hw
    support := {x | h.realCharacter m x = c}
    support_nonempty := hsurj c
    rational_support := ?_
    direction_support := ?_
    label := g
    label_mem := g.property }
  · let := h.finiteDimensional
    let ℓ := (h.realCharacter m).toContinuousLinearMap
    have hℓ : Toric.IsRationalFunctional h ℓ.toLinearMap :=
      Toric.IsRationalFunctional.realCharacter h m.toIntLinearMap
    have he : {x | h.realCharacter m x = c} = {x | ℓ x ≤ c} ∩ {x | (-ℓ) x ≤ -c} := by
      ext x
      simp [ℓ, le_antisymm_iff]
    rw [he]
    exact (isRationalNormalPolyhedron_setOf_le ℓ hℓ c).inter
      (isRationalNormalPolyhedron_setOf_le (-ℓ) hℓ.neg (-c))
  · have hpre : {x | h.realCharacter m x = c} = (h.realCharacter m) ⁻¹' {c} := by
      ext x
      simp
    rw [hpre]
    simpa using (h.realCharacter m).direction_affineSpan_preimage hsurj (singleton_nonempty c)

variable {m : Λ →+ ℤ} {c : ℝ} {w : SupportedRay d}

/-- A full affine hyperplane wall has the specified real level set as support. -/
@[simp]
theorem ofAffineHyperplane_support (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).support = {x | h.realCharacter m x = c} := (rfl)

/-- A full affine hyperplane wall has the specified integral conormal. -/
@[simp]
theorem ofAffineHyperplane_normal (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).normal = m := (rfl)

/-- A full affine hyperplane wall has the specified supported ray. -/
@[simp]
theorem ofAffineHyperplane_ray (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).ray = w := (rfl)

/-- A full affine hyperplane wall carries the specified completed label. -/
@[simp]
theorem ofAffineHyperplane_label (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).label = g := (rfl)

/-- A full affine hyperplane with a tangent degree is incoming. -/
@[simp]
theorem incoming_ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).Incoming := by
  rw [incoming_iff]
  intro x hx t _
  simp only [ofAffineHyperplane_support, Set.mem_ofPred_eq] at hx ⊢
  simp [hx, hw]

end DirectedWall

end TauCeti
