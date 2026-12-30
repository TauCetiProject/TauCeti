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

variable {Γ Λ R V L : Type*}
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

/-- The direction of each degree on an outgoing wall's ray lies outside its recession cone. -/
theorem Outgoing.notMem_recessionCone {W : DirectedWall (d := d) h H}
    (hout : W.Outgoing) {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    i (ρ n) ∉ recessionCone ℝ W.support :=
  fun hmem => hout ((W.incoming_iff_of_mem_rayDegrees hn).mpr hmem)

/-- A primitive degree killed by the projection gives an incoming wall. -/
theorem incoming_of_degreeDirection_eq_zero (hz : ρ W.ray.generator = 0) : W.Incoming := by
  rw [Incoming, hz, map_zero]
  exact (recessionCone ℝ W.support).zero_mem

/-- Every wall with tangent lattice `ℤ` is incoming: its nonzero normal has trivial kernel. -/
theorem incoming_of_int {ρ : Γ →+ ℤ} {i : ℤ →+ V} {h : Toric.IsIntegralLattice i}
    {H : DirectedWallSpaces ρ ℒ} (W : DirectedWall (d := d) h H) : W.Incoming := by
  apply W.incoming_of_degreeDirection_eq_zero
  have he (n : ℤ) : W.normal n = n * W.normal 1 := by
    simpa only [smul_eq_mul, mul_one] using W.normal.map_zsmul n 1
  have hn : W.normal 1 ≠ 0 := fun h0 => W.normal_ne_zero (by
    ext
    exact h0)
  exact (mul_eq_zero.mp ((he _).symm.trans W.normal_direction)).resolve_right hn

/-- The extended normal takes a constant value along the support. -/
theorem normal_apply_eq {x y : V} (hx : x ∈ W.support) (hy : y ∈ W.support) :
    h.realCharacter W.normal x = h.realCharacter W.normal y :=
  (h.realCharacter W.normal).apply_eq_of_direction_le_ker W.direction_support.le hx hy

/-- The projected direction of any integral multiple of the ray generator is tangent to the wall. -/
theorem geometricDirection_mem_direction_support_of_eq_zsmul {n : Γ} {a : ℤ}
    (hn : n = a • W.ray.generator) : i (ρ n) ∈ (affineSpan ℝ W.support).direction := by
  rw [hn, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ W.geometricDirection_mem_direction_support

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

/-- A wall is a full hyperplane if its support is an entire level set of its real normal. -/
def IsFullHyperplane : Prop := ∃ b, W.support = {v | h.realCharacter W.normal v = b}

/-- A wall is a full hyperplane exactly when its support is an entire level set of its real
normal. -/
theorem isFullHyperplane_iff :
    W.IsFullHyperplane ↔ ∃ b, W.support = {v | h.realCharacter W.normal v = b} := (Iff.rfl)

variable {W} in
/-- Full hyperplanes are incoming, because the degree direction is tangent to them. -/
theorem IsFullHyperplane.incoming (hW : W.IsFullHyperplane) : W.Incoming := by
  obtain ⟨b, hb⟩ := hW
  rw [incoming_iff, hb]
  intro x hx t _
  simp only [Set.mem_ofPred_eq] at hx ⊢
  simp [hx, W.normal_direction]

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

/-- Translation preserves and reflects full hyperplanes. -/
@[simp]
theorem isFullHyperplane_translate_iff (a : V) :
    (W.translate a).IsFullHyperplane ↔ W.IsFullHyperplane := by
  simp only [isFullHyperplane_iff, translate_support, translate_normal]
  refine ⟨fun ⟨b, hb⟩ => ⟨b - h.realCharacter W.normal a, ?_⟩,
    fun ⟨b, hb⟩ => ⟨b + h.realCharacter W.normal a, ?_⟩⟩
  · ext v
    rw [← Set.vadd_mem_vadd_set_iff (a := a), hb]
    simp [eq_sub_iff_add_eq, add_comm]
  · ext v
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, hb]
    simp [add_comm, ← sub_eq_iff_eq_add, sub_eq_add_neg]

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
    have he : {x | h.realCharacter m x = c} = {x | ℓ x = c} := by ext; simp [ℓ]
    rw [he]
    exact isRationalNormalPolyhedron_setOf_eq_const ℓ hℓ c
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

/-- The wall supported on a full affine hyperplane is a full hyperplane. -/
@[simp]
theorem isFullHyperplane_ofAffineHyperplane (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).IsFullHyperplane := ⟨c, rfl⟩

/-- A full affine hyperplane with a tangent degree is incoming. -/
@[simp]
theorem incoming_ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).Incoming :=
  (isFullHyperplane_ofAffineHyperplane hm hw g).incoming

end DirectedWall

end TauCeti
