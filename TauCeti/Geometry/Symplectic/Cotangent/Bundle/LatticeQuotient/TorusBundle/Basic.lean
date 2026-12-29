/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import Mathlib.Algebra.Group.Subgroup.Finsupp

/-!
# The torus bundle of a lattice family in the cotangent bundle

Let `B` be a manifold modelled on a finite-dimensional space and let `Λ x ≤ T*_x B` be a family of
subgroups of its cotangent spaces. A **lattice frame** of `Λ` on a set `U`
(`TauCeti.CotangentBundle.IsLatticeFrameOn`) is a family of one-forms `α i` whose covectors form a
basis of `T*_x B` and span `Λ x` over `ℤ` at every point `x` of `U`. The family `Λ` is a **smooth
lattice family** (`TauCeti.CotangentBundle.IsSmoothLatticeFamily`) when every point has an open
neighbourhood carrying a lattice frame, and a **closed lattice family**
(`TauCeti.CotangentBundle.IsClosedLatticeFamily`) when these local frames can be chosen closed on
their domains. No global frame is assumed, so `Λ` may have nontrivial monodromy. The period lattice
of a regular Lagrangian torus fibration, spanned near every point by the differentials of action
coordinates, is the motivating example.

This file constructs the **torus bundle** `T*B/Λ` (`TauCeti.CotangentBundle.TorusBundle Λ hΛ`), the
quotient of `T*B` identifying two covectors over the same point that differ by an element of `Λ`.
When `Λ` has a global frame of one-forms, this situation is also modelled by
`TauCeti.CotangentBundle.LatticeQuotient`, an orbit space of a translation action of `ℤⁿ`, and the
two models are identified by a diffeomorphism
(`TauCeti.CotangentBundle.LatticeQuotient.diffeomorphTorusBundle`) respecting the symplectic forms.
In general there is no such group action, and the quotient is built here from local data.

* **Topology.** Near a point of the domain of a lattice frame `α`, two covectors have the same class
  exactly when they are related by the fibre translation by an integer combination of the `α i`.
  These translations are homeomorphisms of `T*B`, so the quotient map `T*B → T*B/Λ` is open
  (`TauCeti.CotangentBundle.TorusBundle.isOpenMap_mk`). Reading covectors in the coordinates of a
  frame, two covectors whose coordinates differ by less than `1 / 2` have distinct classes, so the
  quotient map is a local homeomorphism
  (`TauCeti.CotangentBundle.TorusBundle.isLocalHomeomorph_mk`). The integer vectors form a closed
  subset of `ℝⁿ`, which makes `T*B/Λ` Hausdorff when `B` is, and it is second countable when `B`
  is.
* **Smooth structure.** The charts of `T*B/Λ` are local inverses of the quotient map followed by
  charts of `T*B` (`IsLocalHomeomorph.chartedSpaceOfRightInverse`). The local translations by
  lattice vectors are smooth local deck transformations of the quotient map, so these charts form
  a smooth manifold and the quotient map is a local diffeomorphism
  (`TauCeti.CotangentBundle.TorusBundle.isLocalDiffeomorph_mk`). The bundle projection descends to
  a submersion `TauCeti.CotangentBundle.TorusBundle.proj : T*B/Λ → B`.
* **Symplectic structure.** Translating the fibres of `T*B` by a one-form `β` pulls the canonical
  symplectic form `ω = -dλ` back to `ω - π^* dβ`. So for a closed lattice family the local
  translations by lattice vectors preserve `ω`, which is therefore basic for the quotient map and
  descends to a symplectic form `TauCeti.CotangentBundle.TorusBundle.symplecticForm` on `T*B/Λ`,
  the unique two-form pulling back to `ω`.
* **The torus fibration.** Over the domain of a lattice frame, every class has a representative
  whose coordinates lie in the unit cube. So the fibres of `T*B/Λ → B` are images of cubes, hence
  connected, and the preimage of a compact set is covered by finitely many images of compact sets,
  so the projection is proper. Its fibres are Lagrangian because the quotient map is a symplectic
  local diffeomorphism and the fibres of `T*B → B` are Lagrangian. Hence `T*B/Λ → B` is a regular
  Lagrangian torus fibration
  (`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`): the model torus bundle
  of the lattice family `Λ`.

## Main definitions

* `TauCeti.CotangentBundle.IsLatticeFrameOn Λ α U`: the one-forms `α i` are a lattice frame of `Λ`
  on `U`.
* `TauCeti.CotangentBundle.IsSmoothLatticeFamily ι Λ`,
  `TauCeti.CotangentBundle.IsClosedLatticeFamily ι Λ`: `Λ` has local lattice frames, respectively
  local lattice frames of closed one-forms.
* `TauCeti.CotangentBundle.TorusBundle Λ hΛ`: the torus bundle `T*B/Λ`.
* `TauCeti.CotangentBundle.TorusBundle.mk`, `TauCeti.CotangentBundle.TorusBundle.proj`: the
  quotient map `T*B → T*B/Λ` and the projection `T*B/Λ → B`.
* `TauCeti.CotangentBundle.TorusBundle.symplecticForm`: the descended symplectic form of a closed
  lattice family.
* `TauCeti.CotangentBundle.LatticeQuotient.diffeomorphTorusBundle`: the diffeomorphism between the
  orbit space of a global frame and the torus bundle of the lattices it spans.

## Main results

* `TauCeti.CotangentBundle.TorusBundle.mk_eq_mk_iff`: two covectors have the same class exactly
  when they lie over the same point and differ by an element of `Λ`; over the domain of a lattice
  frame, exactly when they differ by a lattice translation
  (`TauCeti.CotangentBundle.TorusBundle.mk_eq_mk_iff_exists_latticeTranslate`), or when their
  coordinate difference is an integer vector
  (`TauCeti.CotangentBundle.TorusBundle.mk_eq_mk_iff_coord_sub_mem_range`).
* `TauCeti.CotangentBundle.TorusBundle.isLocalHomeomorph_mk`: the quotient map is a local
  homeomorphism; `T*B/Λ` is Hausdorff and second countable when `B` is.
* `TauCeti.CotangentBundle.TorusBundle.isLocalDiffeomorph_mk`: `T*B/Λ` is a smooth manifold and the
  quotient map is a local diffeomorphism. Hence a map descended to `T*B/Λ` is continuous or smooth
  exactly when the map on `T*B` is (`TauCeti.CotangentBundle.TorusBundle.continuous_lift_iff`,
  `TauCeti.CotangentBundle.TorusBundle.contMDiff_lift_iff`).
* `TauCeti.CotangentBundle.IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero`: a one-form with
  values in a closed lattice family is closed, being locally an integer combination of a lattice
  frame of closed one-forms. Thus every smooth subfamily is closed
  (`TauCeti.CotangentBundle.IsClosedLatticeFamily.of_le`).
* `TauCeti.CotangentBundle.TorusBundle.isSubmersionOfComplement_proj`,
  `TauCeti.CotangentBundle.TorusBundle.isProperMap_proj`,
  `TauCeti.CotangentBundle.TorusBundle.isCompact_proj_preimage_singleton`,
  `TauCeti.CotangentBundle.TorusBundle.isConnected_proj_preimage_singleton`: the projection is a
  proper submersion with compact connected fibres; over the domain of a lattice frame, each fibre is
  the image of the unit cube (`TauCeti.CotangentBundle.TorusBundle.proj_preimage_singleton`).
* `TauCeti.CotangentBundle.TorusBundle.mpullback_mk_symplecticForm`,
  `TauCeti.CotangentBundle.TorusBundle.eq_symplecticForm_iff`,
  `TauCeti.CotangentBundle.TorusBundle.isSymplectic_symplecticForm`: the descended form is the
  unique two-form pulling back to `ω`, and it is symplectic.
* `TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_of_same_lattice`: the quotient and its
  symplectic form are independent of the index type used for local lattice frames.
* `TauCeti.CotangentBundle.TorusBundle.isLagrangian_ker_mfderiv_proj`,
  `TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`: the fibres are Lagrangian,
  and `T*B/Λ → B` is a regular Lagrangian torus fibration.
* `TauCeti.CotangentBundle.TorusBundle.isLagrangianMap_mk_comp_section_iff`: the section defined by
  a one-form is Lagrangian exactly when the form is closed.
* `TauCeti.CotangentBundle.LatticeQuotient.mpullback_diffeomorphTorusBundle_symplecticForm`: the
  comparison diffeomorphism with the orbit space of a closed global frame is symplectic.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B` and the torus bundle `T*B/Λ`).
-/

public section

noncomputable section

open Bundle Set Filter Function Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {ι : Type*}

/-! ### Lattice families -/

/-- The one-forms `α i` are a **lattice frame** of the family of subgroups `Λ x ≤ T*_x B` on the
set `U`: their covectors form a basis of `T*_x B` at every point `x` of `U`, and they span `Λ x`
over `ℤ`. -/
structure IsLatticeFrameOn (Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ))
    (α : ι → SmoothForm I B ℝ 1) (U : Set B) : Prop where
  /-- The covectors of the `α i` form a smooth frame of `T*B` over `U`. -/
  isLocalFrameOn :
    IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U
  /-- At every point of `U`, the subgroup `Λ x` is spanned over `ℤ` by the covectors of the
  `α i`. -/
  eq_closure {x : B} (hx : x ∈ U) :
    Λ x = AddSubgroup.closure (range fun i ↦ SmoothForm.degreeOneEquiv (α i) x)

variable (ι) in
/-- **Smooth lattice families.** A family of subgroups `Λ x ≤ T*_x B` is a smooth lattice family,
with frames indexed by `ι`, when every point of `B` has an open neighbourhood on which `Λ` has a
lattice frame: there `Λ` is the integer span of a smooth coframe. -/
def IsSmoothLatticeFamily (Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)) : Prop :=
  ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ α : ι → SmoothForm I B ℝ 1, IsLatticeFrameOn Λ α U

variable (ι) in
/-- **Closed lattice families.** A family of subgroups `Λ x ≤ T*_x B` is a closed lattice family,
with frames indexed by `ι`, when every point of `B` has an open neighbourhood on which `Λ` has a
lattice frame of one-forms that are closed there. The period lattice of a regular Lagrangian torus
fibration, spanned near every point by the differentials of action coordinates, is the motivating
example. -/
def IsClosedLatticeFamily (Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)) : Prop :=
  ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ α : ι → SmoothForm I B ℝ 1,
    IsLatticeFrameOn Λ α U ∧ ∀ i, ∀ y ∈ U, (mextDerivₗ I 1 (α i)).val y = 0

variable {Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}

/-- A family of subgroups `Λ x ≤ T*_x B` is a smooth lattice family exactly when every point of
`B` has an open neighbourhood on which `Λ` has a lattice frame. -/
theorem isSmoothLatticeFamily_iff :
    IsSmoothLatticeFamily ι Λ ↔ ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
      ∃ α : ι → SmoothForm I B ℝ 1, IsLatticeFrameOn Λ α U :=
  Iff.rfl

/-- A family of subgroups `Λ x ≤ T*_x B` is a closed lattice family exactly when every point of
`B` has an open neighbourhood on which `Λ` has a lattice frame of one-forms that are closed
there. -/
theorem isClosedLatticeFamily_iff :
    IsClosedLatticeFamily ι Λ ↔ ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
      ∃ α : ι → SmoothForm I B ℝ 1,
        IsLatticeFrameOn Λ α U ∧ ∀ i, ∀ y ∈ U, (mextDerivₗ I 1 (α i)).val y = 0 :=
  Iff.rfl

/-- A closed lattice family is a smooth lattice family. -/
theorem IsClosedLatticeFamily.isSmoothLatticeFamily (h : IsClosedLatticeFamily ι Λ) :
    IsSmoothLatticeFamily ι Λ := fun x ↦ by
  obtain ⟨U, hU, hx, α, hα, -⟩ := h x
  exact ⟨U, hU, hx, α, hα⟩

/-- The index type of a smooth lattice family on a finite-dimensional manifold is finite as
soon as the base has a point. At that point a lattice frame gives a cotangent basis. -/
theorem IsSmoothLatticeFamily.finite [FiniteDimensional ℝ E] (h : IsSmoothLatticeFamily ι Λ)
    (x : B) : Finite ι := by
  obtain ⟨U, _, hx, _, hα⟩ := isSmoothLatticeFamily_iff.1 h x
  let := hα.isLocalFrameOn.fintypeOfFiniteDimensional hx
  infer_instance

section GlobalFrame

variable {α : ι → SmoothForm I B ℝ 1}
  (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)
include hα

/-- One-forms `α i` which form a frame of `T*B` at every point are a lattice frame, on all of `B`,
of the lattices they span over `ℤ`. -/
theorem isLatticeFrameOn_closure_range :
    IsLatticeFrameOn (fun x ↦ AddSubgroup.closure (range fun i ↦ SmoothForm.degreeOneEquiv (α i) x))
      α univ :=
  ⟨hα, fun _ ↦ rfl⟩

/-- **Lattices spanned by a global coframe.** One-forms `α i` which form a frame of `T*B` at every
point span a smooth lattice family over `ℤ`. This is the situation modelled by
`TauCeti.CotangentBundle.LatticeQuotient`, an orbit space of a translation action of `ℤ^ι`. -/
theorem isSmoothLatticeFamily_closure_range :
    IsSmoothLatticeFamily ι fun x ↦
      AddSubgroup.closure (range fun i ↦ SmoothForm.degreeOneEquiv (α i) x) := fun _ ↦
  ⟨univ, isOpen_univ, mem_univ _, α, isLatticeFrameOn_closure_range hα⟩

/-- **Lattices spanned by a global closed coframe.** One-forms `α i` which are closed and form a
frame of `T*B` at every point span a closed lattice family over `ℤ`. -/
theorem isClosedLatticeFamily_closure_range (hclosed : ∀ i, (α i).IsClosed) :
    IsClosedLatticeFamily ι fun x ↦
      AddSubgroup.closure (range fun i ↦ SmoothForm.degreeOneEquiv (α i) x) := fun _ ↦
  ⟨univ, isOpen_univ, mem_univ _, α, isLatticeFrameOn_closure_range hα, fun i y _ ↦ by
    simp [(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (hclosed i)]⟩

end GlobalFrame

/-! ### The quotient -/

variable (Λ) in
/-- The relation on `T*B` identifying two covectors over the same point which differ by an element
of `Λ` there. -/
def latticeSetoid : Setoid (CotangentBundle I B) where
  r z w := ∃ p ∈ Λ w.proj, z = ⟨w.proj, w.snd + p⟩
  iseqv := by
    refine ⟨fun z ↦ ⟨0, zero_mem _, by simp⟩, ?_, ?_⟩
    · rintro z w ⟨p, hp, rfl⟩
      exact ⟨-p, neg_mem hp, by simp⟩
    · rintro z y w ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨q + p, add_mem hq hp, by simp [add_assoc]⟩

variable (Λ) in
/-- **The torus bundle `T*B/Λ`** of a smooth lattice family `Λ`: the quotient of the cotangent
bundle identifying two covectors over the same point which differ by an element of `Λ`. -/
def TorusBundle (_hΛ : IsSmoothLatticeFamily ι Λ) : Type _ :=
  Quotient (latticeSetoid Λ)

namespace TorusBundle

variable (hΛ : IsSmoothLatticeFamily ι Λ)

instance : TopologicalSpace (TorusBundle Λ hΛ) :=
  inferInstanceAs (TopologicalSpace (Quotient (latticeSetoid Λ)))

/-- The class in `T*B/Λ` of a covector. -/
def mk (z : CotangentBundle I B) : TorusBundle Λ hΛ := Quotient.mk _ z

/-- Every point of `T*B/Λ` is the class of a covector. -/
theorem mk_surjective : Surjective (mk hΛ) := Quotient.mk_surjective

/-- A chosen covector in each class of `T*B/Λ`. -/
def out (y : TorusBundle Λ hΛ) : CotangentBundle I B := Quotient.out y

/-- The chosen covector of a point of `T*B/Λ` lies in that class. -/
@[simp]
theorem mk_out (y : TorusBundle Λ hΛ) : mk hΛ (out hΛ y) = y := Quotient.out_eq y

/-- The quotient map `T*B → T*B/Λ` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk hΛ) := isQuotientMap_quotient_mk'

/-- The quotient map `T*B → T*B/Λ` is continuous. -/
theorem continuous_mk : Continuous (mk hΛ) := continuous_quot_mk

/-- Two covectors have the same class in `T*B/Λ` exactly when they lie over the same point and
differ by an element of `Λ` there. -/
theorem mk_eq_mk_iff {z w : CotangentBundle I B} :
    mk hΛ z = mk hΛ w ↔ ∃ p ∈ Λ w.proj, z = ⟨w.proj, w.snd + p⟩ :=
  Quotient.eq

/-- Two covectors over the same point have the same class in `T*B/Λ` exactly when their
difference lies in `Λ`. -/
theorem mk_mk_eq_mk_mk_iff {x : B} {p q : TangentSpace I x →L[ℝ] ℝ} :
    mk hΛ ⟨x, p⟩ = mk hΛ ⟨x, q⟩ ↔ p - q ∈ Λ x := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [TotalSpace.mk_inj.mp h, add_sub_cancel_left]
    exact hr
  · intro h
    exact ⟨p - q, h, by rw [add_sub_cancel]⟩

/-- Two covectors with the same class lie over the same point. -/
theorem proj_eq_of_mk_eq_mk {z w : CotangentBundle I B} (h : mk hΛ z = mk hΛ w) :
    z.proj = w.proj := by
  obtain ⟨p, -, rfl⟩ := (mk_eq_mk_iff hΛ).mp h
  rfl

/-- **Induction principle for `T*B/Λ`**: a property of the points of `T*B/Λ` holds as soon as
it holds for the class of every covector. -/
@[elab_as_elim]
theorem ind {motive : TorusBundle Λ hΛ → Prop} (h : ∀ z, motive (mk hΛ z))
    (y : TorusBundle Λ hΛ) : motive y :=
  Quotient.ind h y

/-! ### Maps out of the quotient -/

section Lift

variable {X : Sort*} (f : CotangentBundle I B → X) (hf : ∀ z w, mk hΛ z = mk hΛ w → f z = f w)

/-- The map `T*B/Λ → X` descended from a map `f : T*B → X` taking equal values on covectors with
the same class. -/
def lift : TorusBundle Λ hΛ → X :=
  Quotient.lift f fun z w h ↦ hf z w (Quotient.sound h)

/-- The descended map sends the class of a covector to the value of `f` at that covector. -/
@[simp]
theorem lift_mk (z : CotangentBundle I B) : lift hΛ f hf (mk hΛ z) = f z := (rfl)

/-- The descended map lifts `f` through the quotient map. -/
theorem lift_comp_mk : lift hΛ f hf ∘ mk hΛ = f := (rfl)

/-- The descended map is the only map whose composite with the quotient map is `f`. -/
theorem lift_unique {g : TorusBundle Λ hΛ → X} (hg : g ∘ mk hΛ = f) : g = lift hΛ f hf :=
  funext fun y ↦ ind hΛ (motive := fun y ↦ g y = lift hΛ f hf y) (fun z ↦ congrFun hg z) y

end Lift

/-- A map descended to `T*B/Λ` is continuous exactly when the map on `T*B` is. -/
theorem continuous_lift_iff {X : Type*} [TopologicalSpace X] {f : CotangentBundle I B → X}
    {hf : ∀ z w, mk hΛ z = mk hΛ w → f z = f w} : Continuous (lift hΛ f hf) ↔ Continuous f :=
  (isQuotientMap_mk hΛ).continuous_iff

/-! ### The projection to the base -/

/-- The projection `T*B/Λ → B`, descended from the bundle projection `T*B → B`. -/
def proj : TorusBundle Λ hΛ → B :=
  lift hΛ TotalSpace.proj fun _ _ ↦ proj_eq_of_mk_eq_mk hΛ

/-- The projection of the class of a covector is its base point. -/
@[simp]
theorem proj_mk (z : CotangentBundle I B) : proj hΛ (mk hΛ z) = z.proj := (rfl)

/-- The projection `T*B/Λ → B` lifts the bundle projection of `T*B`. -/
theorem proj_comp_mk : proj hΛ ∘ mk hΛ = TotalSpace.proj := (rfl)

end TorusBundle

section Translate

variable [Fintype ι]

/-! ### Translations by lattice vectors -/

namespace IsLatticeFrameOn

variable {α : ι → SmoothForm I B ℝ 1} {U : Set B}

/-- At a point of the domain of a lattice frame, the elements of `Λ` are the integer combinations
of the frame. -/
theorem mem_iff (hα : IsLatticeFrameOn Λ α U) {x : B} (hx : x ∈ U)
    {p : TangentSpace I x →L[ℝ] ℝ} :
    p ∈ Λ x ↔ ∃ k : ι → ℤ, p = ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) x := by
  rw [hα.eq_closure hx, AddSubgroup.mem_closure_range_iff_of_fintype]
  simp only [Int.cast_smul_eq_zsmul]

end IsLatticeFrameOn

namespace TorusBundle

variable (hΛ : IsSmoothLatticeFamily ι Λ)

variable {α : ι → SmoothForm I B ℝ 1} {U : Set B}

/-- Over the domain of a lattice frame `α`, translating a covector by an integer combination of the
`α i` does not change its class in `T*B/Λ`. -/
theorem mk_latticeTranslate (hα : IsLatticeFrameOn Λ α U) {z : CotangentBundle I B}
    (hz : z.proj ∈ U) (k : ι → ℤ) : mk hΛ (latticeTranslate α k z) = mk hΛ z := by
  rw [latticeTranslate_apply, mk_eq_mk_iff]
  exact ⟨_, (hα.mem_iff hz).mpr ⟨k, rfl⟩, rfl⟩

/-- **The quotient relation in a lattice frame.** Over the domain of a lattice frame `α`, two
covectors have the same class in `T*B/Λ` exactly when one is the translate of the other by an
integer combination of the `α i`. -/
theorem mk_eq_mk_iff_exists_latticeTranslate (hα : IsLatticeFrameOn Λ α U)
    {z w : CotangentBundle I B} (hw : w.proj ∈ U) :
    mk hΛ z = mk hΛ w ↔ ∃ k : ι → ℤ, z = latticeTranslate α k w := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ mk_latticeTranslate hΛ hα hw k⟩
  obtain ⟨p, hp, rfl⟩ := (mk_eq_mk_iff hΛ).mp h
  obtain ⟨k, rfl⟩ := (hα.mem_iff hw).mp hp
  exact ⟨k, (latticeTranslate_apply α k w).symm⟩

/-- Near a covector over the open domain of a lattice frame `α`, the quotient map `T*B → T*B/Λ`
factors through the translation by an integer combination of the `α i`: these translations are
local deck transformations of the quotient map. -/
theorem mk_comp_latticeTranslate_eventuallyEq (hα : IsLatticeFrameOn Λ α U) (hU : IsOpen U)
    {z : CotangentBundle I B} (hz : z.proj ∈ U) (k : ι → ℤ) :
    mk hΛ ∘ latticeTranslate α k =ᶠ[𝓝 z] mk hΛ := by
  filter_upwards [(hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hz] with z' hz'
  exact mk_latticeTranslate hΛ hα hz' k

end TorusBundle

end Translate

section Finite

variable [Finite ι]

namespace TorusBundle

variable (hΛ : IsSmoothLatticeFamily ι Λ)

/-- **The quotient relation in coordinates.** Over the domain of a lattice frame, two covectors over
the same point have the same class in `T*B/Λ` exactly when their coordinate difference in the frame
is an integer vector. -/
theorem mk_eq_mk_iff_coord_sub_mem_range {α : ι → SmoothForm I B ℝ 1} {U : Set B}
    (hα : IsLatticeFrameOn Λ α U) {z w : CotangentBundle I B} (hz : z.proj = w.proj)
    (hw : w.proj ∈ U) :
    mk hΛ z = mk hΛ w ↔
      coord hα.isLocalFrameOn z - coord hα.isLocalFrameOn w ∈
        range fun k : ι → ℤ ↦ fun i ↦ (k i : ℝ) := by
  have := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := (mk_eq_mk_iff_exists_latticeTranslate hΛ hα hw).mp h
    exact ⟨k, by
      rw [latticeTranslate_apply, coord_add_sum hα.isLocalFrameOn hw,
        add_sub_cancel_left]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, u⟩ := z
    obtain ⟨y, v⟩ := w
    dsimp only at hz hw
    subst hz
    have hu : u = v + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) x := by
      refine eq_of_coord_eq hα.isLocalFrameOn hw ?_
      beta_reduce at hk
      rw [coord_add_sum hα.isLocalFrameOn hw, hk, add_sub_cancel]
    rw [mk_eq_mk_iff]
    exact ⟨_, (hα.mem_iff hw).mpr ⟨k, rfl⟩, by rw [hu]⟩

/-! ### The topology of `T*B/Λ` -/

/-- The quotient map `T*B → T*B/Λ` is open: the set of translates of an open set by lattice vectors
is open, since near every point the translations by the integer combinations of a lattice frame
are homeomorphisms. -/
theorem isOpenMap_mk : IsOpenMap (mk hΛ) := by
  have := Fintype.ofFinite ι
  intro V hV
  rw [← (isQuotientMap_mk hΛ).isOpen_preimage, isOpen_iff_forall_mem_open]
  rintro z ⟨w, hwV, hwz⟩
  obtain ⟨U, hU, hwU, α, hα⟩ := hΛ w.proj
  obtain ⟨k, rfl⟩ := (mk_eq_mk_iff_exists_latticeTranslate hΛ hα hwU).mp hwz.symm
  refine ⟨latticeTranslate α k '' (V ∩ TotalSpace.proj ⁻¹' U), ?_,
    (latticeTranslate α k).toHomeomorph.isOpenMap _
      (hV.inter (hU.preimage (FiberBundle.continuous_proj _ _))), mem_image_of_mem _ ⟨hwV, hwU⟩⟩
  rintro _ ⟨v, ⟨hvV, hvU⟩, rfl⟩
  exact ⟨v, hvV, (mk_latticeTranslate hΛ hα hvU k).symm⟩

/-- The quotient map `T*B → T*B/Λ` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk hΛ) :=
  ⟨mk_surjective hΛ, continuous_mk hΛ, isOpenMap_mk hΛ⟩

section Topology

variable [FiniteDimensional ℝ E]

/-- **The quotient map `T*B → T*B/Λ` is a local homeomorphism.** Near a covector over the domain of
a lattice frame, the covectors whose coordinates differ from its coordinates by less than `1 / 2`
have pairwise distinct classes. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (mk hΛ) := by
  have := Fintype.ofFinite ι
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z ↦ ?_
  obtain ⟨U, hU, hzU, α, hα⟩ := hΛ z.proj
  set S := TotalSpace.proj ⁻¹' U ∩
    coord hα.isLocalFrameOn ⁻¹' Metric.ball (coord hα.isLocalFrameOn z) (1 / 2)
  have hS : IsOpen S := (continuousOn_coord hα.isLocalFrameOn hU).isOpen_inter_preimage
    (hU.preimage (FiberBundle.continuous_proj _ _)) Metric.isOpen_ball
  refine ⟨S, hS.mem_nhds ⟨hzU, Metric.mem_ball_self (by norm_num)⟩,
    .of_continuous_injective_isOpenMap ((continuous_mk hΛ).comp continuous_subtypeVal) ?_
      ((isOpenMap_mk hΛ).domRestrict hS)⟩
  rintro ⟨a, haU, ha⟩ ⟨b, hbU, hb⟩ hab
  obtain ⟨k, rfl⟩ := (mk_eq_mk_iff_exists_latticeTranslate hΛ hα hbU).mp hab
  -- The integer vector `k` is the coordinate difference of two points of a ball of radius `1 / 2`.
  have hk (i : ι) : k i = 0 := by
    have hdist := (dist_triangle_right _ _ _).trans_lt (add_lt_add ha hb)
    rw [add_halves] at hdist
    have hi := (dist_le_pi_dist _ _ i).trans_lt hdist
    rw [latticeTranslate_apply, coord_add_sum hα.isLocalFrameOn hbU, Real.dist_eq,
      Pi.add_apply, add_sub_cancel_left] at hi
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
  obtain rfl : k = 0 := funext hk
  simp [latticeTranslate_apply]

/-- **`T*B/Λ` is Hausdorff.** Two covectors over distinct points are separated by the projection;
over a common point of the domain of a lattice frame, their classes are distinct exactly when their
coordinate difference avoids the closed set of integer vectors. -/
instance [T2Space B] : T2Space (TorusBundle Λ hΛ) := by
  have := Fintype.ofFinite ι
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk hΛ), ← isOpen_compl_iff,
    isOpen_iff_mem_nhds]
  rintro ⟨a, b⟩ hab
  simp only [mem_compl_iff, mem_ofPred_eq] at hab
  by_cases hp : a.proj = b.proj
  · obtain ⟨U, hU, hbU, α, hα⟩ := hΛ b.proj
    have hZ : IsClosed (range fun k : ι → ℤ ↦ fun i ↦ (k i : ℝ)) :=
      (IsClosedEmbedding.piMap fun _ ↦ Real.isClosedEmbedding_intCast).isClosed_range
    have hcont : ContinuousOn
        (fun q : CotangentBundle I B × CotangentBundle I B ↦
          coord hα.isLocalFrameOn q.1 - coord hα.isLocalFrameOn q.2)
        ((TotalSpace.proj ⁻¹' U) ×ˢ (TotalSpace.proj ⁻¹' U)) :=
      ((continuousOn_coord hα.isLocalFrameOn hU).comp continuousOn_fst mapsTo_fst_prod).sub
        ((continuousOn_coord hα.isLocalFrameOn hU).comp continuousOn_snd mapsTo_snd_prod)
    have hUo : IsOpen (TotalSpace.proj ⁻¹' U : Set (CotangentBundle I B)) :=
      hU.preimage (FiberBundle.continuous_proj _ _)
    filter_upwards [(hcont.isOpen_inter_preimage (hUo.prod hUo) hZ.isOpen_compl).mem_nhds
      ⟨⟨by rwa [mem_preimage, hp], hbU⟩,
        fun h ↦ hab ((mk_eq_mk_iff_coord_sub_mem_range hΛ hα hp hbU).mpr h)⟩]
    rintro ⟨a', b'⟩ ⟨⟨-, hb'U⟩, hne⟩ heq
    simp only [mem_ofPred_eq] at heq
    exact hne ((mk_eq_mk_iff_coord_sub_mem_range hΛ hα (proj_eq_of_mk_eq_mk hΛ heq) hb'U).mp heq)
  · obtain ⟨Oa, Ob, hOa, hOb, haO, hbO, hdisj⟩ := t2_separation hp
    filter_upwards [prod_mem_nhds ((hOa.preimage (FiberBundle.continuous_proj _ _)).mem_nhds haO)
      ((hOb.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hbO)]
    rintro ⟨a', b'⟩ ⟨ha', hb'⟩ heq
    simp only [mem_ofPred_eq] at heq
    exact hdisj.notMem_of_mem_left ha' (proj_eq_of_mk_eq_mk hΛ heq ▸ hb')

/-- `T*B/Λ` is second countable when `B` is. -/
instance [SecondCountableTopology B] : SecondCountableTopology (TorusBundle Λ hΛ) :=
  have : SecondCountableTopology (CotangentBundle I B) :=
    inferInstanceAs (SecondCountableTopology (TotalSpace (E →L[ℝ] ℝ) _))
  (isOpenQuotientMap_mk hΛ).secondCountableTopology

end Topology

/-! ### The manifold structure -/

section Manifold

variable [FiniteDimensional ℝ E]

/-- The charts of `T*B/Λ`: a local inverse of the quotient map `T*B → T*B/Λ`, followed by a chart
of `T*B`. -/
instance : ChartedSpace (ModelProd H (E →L[ℝ] ℝ)) (TorusBundle Λ hΛ) :=
  (isLocalHomeomorph_mk hΛ).chartedSpaceOfRightInverse (mk_out hΛ)

omit [FiniteDimensional ℝ E] in
/-- The quotient map `T*B → T*B/Λ` has smooth local deck transformations: two covectors with the
same class differ by an integer combination of a lattice frame near the first, and the translation
by that combination is smooth and commutes with the quotient map nearby. -/
private theorem contMDiffTransitions_mk :
    ContMDiffTransitions (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (mk hΛ) := by
  intro z w h
  have := Fintype.ofFinite ι
  obtain ⟨U, hU, hzU, α, hα⟩ := hΛ z.proj
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff_exists_latticeTranslate hΛ hα hzU).mp h.symm
  exact ⟨latticeTranslate α k, hk.symm, (latticeTranslate α k).contMDiff.contMDiffAt,
    mk_comp_latticeTranslate_eventuallyEq hΛ hα hU hzU k⟩

/-- **`T*B/Λ` is a smooth manifold**, modelled on the model of `T*B`. -/
instance : IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (TorusBundle Λ hΛ) :=
  (isLocalHomeomorph_mk hΛ).isManifold_of_rightInverse (mk_out hΛ) (contMDiffTransitions_mk hΛ)

/-- The quotient map `T*B → T*B/Λ` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (mk hΛ) :=
  (isLocalHomeomorph_mk hΛ).isLocalDiffeomorph_chartedSpaceOfRightInverse (mk_out hΛ)
    (contMDiffTransitions_mk hΛ)

/-- The quotient map `T*B → T*B/Λ` is smooth. -/
theorem contMDiff_mk :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (mk hΛ) :=
  (isLocalDiffeomorph_mk hΛ).contMDiff

/-- The projection `T*B/Λ → B` is smooth. -/
theorem contMDiff_proj : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (proj hΛ) :=
  ((isLocalDiffeomorph_mk hΛ).contMDiff_comp_iff (mk_surjective hΛ) le_rfl).mp
    (Bundle.contMDiff_proj (IB := I) (F := E →L[ℝ] ℝ) (fun x : B ↦ TangentSpace I x →L[ℝ] ℝ))

/-- A map descended to `T*B/Λ` is `C^n` exactly when the map on `T*B` is, since the quotient map is
a surjective local diffeomorphism. -/
theorem contMDiff_lift_iff {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {n : WithTop ℕ∞} (hn : n ≤ ∞) {f : CotangentBundle I B → M'}
    {hf : ∀ z w, mk hΛ z = mk hΛ w → f z = f w} :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I' n (lift hΛ f hf) ↔
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I' n f :=
  ((isLocalDiffeomorph_mk hΛ).contMDiff_comp_iff (mk_surjective hΛ) hn).symm

/-- The projection `T*B/Λ → B` is a submersion, with the cotangent fibre as complement. -/
theorem isSubmersionOfComplement_proj :
    Manifold.IsSubmersionOfComplement (E →L[ℝ] ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (proj hΛ) := by
  rw [← (isLocalDiffeomorph_mk hΛ).isSubmersionOfComplement_comp_iff (mk_surjective hΛ),
    proj_comp_mk]
  exact Bundle.isSubmersionOfComplement_proj (IB := I) (F := E →L[ℝ] ℝ)
    (V := fun x : B ↦ TangentSpace I x →L[ℝ] ℝ)

/-! ### The symplectic form -/

/-- The canonical symplectic form of `T*B` is basic for the quotient map `T*B → T*B/Λ` when the
lattice family is closed: two covectors with the same class differ by a translation by closed
one-forms near the first, which preserves the form there. -/
private theorem isBasic_symplecticForm (hc : IsClosedLatticeFamily ι Λ) :
    RoughForm.IsBasic (V := ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (mk hΛ)
      (CotangentBundle.symplecticForm I B).val := by
  have := Fintype.ofFinite ι
  refine RoughForm.isBasic_iff.mpr fun z w hzw v u hvu ↦ ?_
  obtain ⟨U, hU, hzU, α, hα, hcl⟩ := hc z.proj
  obtain ⟨k, rfl⟩ := (mk_eq_mk_iff_exists_latticeTranslate hΛ hα hzU).mp hzw.symm
  -- Near `z`, the quotient map factors through the translation.
  have hev := mk_comp_latticeTranslate_eventuallyEq hΛ hα hU hzU k
  -- Hence `u` is the image of `v` under the derivative of the translation.
  have hu : u = fun j ↦
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (latticeTranslate α k) z (v j) :=
    funext fun j ↦ ((isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp)
      (latticeTranslate α k z)).injective <| by
        rw [mfderiv_apply_mfderiv_of_eventuallyEq_comp hev
          ((contMDiff_mk hΛ).mdifferentiableAt (by simp))
          ((latticeTranslate α k).contMDiff.mdifferentiableAt (by simp)) (v j)]
        -- `tangentSpaceCast` is the identity map of the model space, so `hvu j` is the goal.
        exact (hvu j).symm
  rw [hu, ← mpullback_apply, ← SmoothForm.coe_mpullback _ (latticeTranslate α k).contMDiff,
    mpullback_latticeTranslate_symplecticForm_apply (fun i ↦ hcl i _ hzU) k]

/-- **The symplectic form of `T*B/Λ`.** For a closed lattice family, the canonical symplectic form
`ω = -dλ` of `T*B` is invariant under the local translations by lattice vectors, so it descends to
the torus bundle `T*B/Λ`: this is the unique two-form pulling back to `ω`
(`TauCeti.CotangentBundle.TorusBundle.eq_symplecticForm_iff`). -/
def symplecticForm (hc : IsClosedLatticeFamily ι Λ) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TorusBundle Λ hΛ) :=
  ⟨RoughForm.descendedForm (V := ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (mk hΛ)
      (CotangentBundle.symplecticForm I B).val,
    IsSmoothForm.mem_smoothBundleForms <|
      ((isLocalDiffeomorph_mk hΛ).isSmoothForm_mpullback_iff (mk_surjective hΛ) (by simp)).mp <| by
        rw [(isBasic_symplecticForm hΛ hc).mpullback_descendedForm fun z ↦
          .of_isInvertible ((isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp) z)]
        exact (CotangentBundle.symplecticForm I B).isSmoothForm⟩

/-- The symplectic form of `T*B/Λ` pulls back along the quotient map to the canonical symplectic
form of `T*B`. -/
theorem mpullback_mk_symplecticForm (hc : IsClosedLatticeFamily ι Λ) :
    SmoothForm.mpullback (mk hΛ) (contMDiff_mk hΛ) (symplecticForm hΛ hc) =
      CotangentBundle.symplecticForm I B :=
  Subtype.ext <| (SmoothForm.coe_mpullback _ _ _).trans <|
    (isBasic_symplecticForm hΛ hc).mpullback_descendedForm fun z ↦
      .of_isInvertible ((isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp) z)

/-- The symplectic form of `T*B/Λ` is the unique two-form pulling back along the quotient map to
the canonical symplectic form of `T*B`. -/
theorem eq_symplecticForm_iff (hc : IsClosedLatticeFamily ι Λ)
    {β : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TorusBundle Λ hΛ)} :
    β = symplecticForm hΛ hc ↔
      SmoothForm.mpullback (mk hΛ) (contMDiff_mk hΛ) β = CotangentBundle.symplecticForm I B := by
  refine ⟨fun h ↦ h ▸ mpullback_mk_symplecticForm hΛ hc, fun h ↦ ?_⟩
  refine Subtype.ext ((isLocalDiffeomorph_mk hΛ).mpullback_injective (by simp)
    (mk_surjective hΛ) ?_)
  rw [← SmoothForm.coe_mpullback _ (contMDiff_mk hΛ),
    ← SmoothForm.coe_mpullback _ (contMDiff_mk hΛ), h, mpullback_mk_symplecticForm]

/-- **`T*B/Λ` is a symplectic manifold.** The descended form of a closed lattice family is
symplectic. -/
theorem isSymplectic_symplecticForm (hc : IsClosedLatticeFamily ι Λ) :
    (symplecticForm hΛ hc).IsSymplectic := by
  rw [← (isLocalDiffeomorph_mk hΛ).isSymplectic_mpullback_iff (mk_surjective hΛ),
    mpullback_mk_symplecticForm]
  exact CotangentBundle.isSymplectic_symplecticForm

/-- For any order `n`, the identity on the quotient gives a fibrewise `C^n` symplectomorphism
between the torus bundles of one closed lattice family, even for different frame index types.
The quotient, charts and descended form depend only on the family. -/
theorem exists_diffeomorph_of_same_lattice {κ : Type*} [Finite κ]
    (hc : IsClosedLatticeFamily ι Λ) (hc' : IsClosedLatticeFamily κ Λ) (n : ℕ∞ω) :
    let hΛ := hc.isSmoothLatticeFamily
    let hΛ' := hc'.isSmoothLatticeFamily
    ∃ Ψ : TorusBundle Λ hΛ ≃ₘ^n⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ TorusBundle Λ hΛ',
      (∀ y, proj hΛ' (Ψ y) = proj hΛ y) ∧
        (symplecticForm hΛ hc).IsSymplectomorphism (symplecticForm hΛ' hc') Ψ :=
  ⟨Diffeomorph.refl _ _ _, fun _ ↦ rfl, SmoothTwoForm.isSymplectomorphism_refl _⟩

end Manifold

/-! ### The torus fibration -/

omit [Finite ι] in
/-- Over the domain of a lattice frame, every class is represented by a covector whose coordinates
in the frame lie in the unit cube: the fractional parts of the coordinates of any
representative. -/
theorem exists_mem_Icc_mk_eq [Fintype ι] {α : ι → SmoothForm I B ℝ 1} {U : Set B}
    (hα : IsLatticeFrameOn Λ α U) {z : CotangentBundle I B} (hz : z.proj ∈ U) :
    ∃ c ∈ Set.pi univ fun _ : ι ↦ Icc (0 : ℝ) 1,
      mk hΛ ⟨z.proj, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = mk hΛ z := by
  obtain ⟨c, hc, k, hk⟩ := exists_mem_Icc_eq_latticeTranslate hα.isLocalFrameOn hz
  exact ⟨c, hc,
    ((congrArg (mk hΛ) hk).trans (mk_latticeTranslate hΛ hα
      (z := ⟨z.proj, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) z.proj⟩) hz k)).symm⟩

omit [Finite ι] in
/-- The fibre of `T*B/Λ → B` over `x` is the image of the unit cube under
`c ↦ [x, ∑ i, c i • α i x]`, for a lattice frame `α` near `x`. -/
theorem proj_preimage_singleton [Fintype ι] {α : ι → SmoothForm I B ℝ 1} {U : Set B}
    (hα : IsLatticeFrameOn Λ α U) {x : B} (hx : x ∈ U) :
    proj hΛ ⁻¹' {x} =
      (fun c : ι → ℝ ↦ mk hΛ ⟨x, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) x⟩) ''
        Set.pi univ fun _ ↦ Icc 0 1 := by
  ext y
  obtain ⟨z, rfl⟩ := mk_surjective hΛ y
  simp only [mem_preimage, proj_mk, mem_singleton_iff, mem_image]
  constructor
  · rintro rfl
    exact exists_mem_Icc_mk_eq hΛ hα hx
  · rintro ⟨c, -, hc⟩
    exact (proj_eq_of_mk_eq_mk hΛ hc).symm

omit [Finite ι] in
private theorem continuous_mk_sum_smul [Fintype ι] (α : ι → SmoothForm I B ℝ 1) (x : B) :
    Continuous fun c : ι → ℝ ↦ mk hΛ ⟨x, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) x⟩ :=
  (continuous_mk hΛ).comp ((CotangentBundle.contMDiff_sum_smul (α := α)).continuous.comp
    (Continuous.prodMk_right x))

/-- The fibres of `T*B/Λ → B` are compact: each is the image of a cube. -/
theorem isCompact_proj_preimage_singleton (x : B) : IsCompact (proj hΛ ⁻¹' {x}) := by
  have := Fintype.ofFinite ι
  obtain ⟨U, -, hxU, α, hα⟩ := hΛ x
  rw [proj_preimage_singleton hΛ hα hxU]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_mk_sum_smul hΛ α x)

/-- The fibres of `T*B/Λ → B` are connected: each is the image of a cube. -/
theorem isConnected_proj_preimage_singleton (x : B) : IsConnected (proj hΛ ⁻¹' {x}) := by
  have := Fintype.ofFinite ι
  obtain ⟨U, -, hxU, α, hα⟩ := hΛ x
  rw [proj_preimage_singleton hΛ hα hxU]
  exact (isConnected_univ_pi.mpr fun _ ↦ isConnected_Icc zero_le_one).image _
    (continuous_mk_sum_smul hΛ α x).continuousOn

/-- **The projection `T*B/Λ → B` is proper.** A compact subset of `B` is covered by finitely many
compact sets inside domains of lattice frames, and over each of them the classes are represented by
covectors with coordinates in the unit cube. -/
theorem isProperMap_proj [FiniteDimensional ℝ E] [T2Space B] : IsProperMap (proj hΛ) := by
  have := Fintype.ofFinite ι
  have : LocallyCompactSpace B := Manifold.locallyCompact_of_finiteDimensional I
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(contMDiff_proj hΛ).continuous, fun K hK ↦ ?_⟩
  have hΛ' := hΛ
  choose U hU hxU α hα using hΛ'
  choose C hC hxC hCU using fun x ↦ exists_compact_subset (hU x) (hxU x)
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover C fun x _ ↦ mem_interior_iff_mem_nhds.mp (hxC x)
  -- Over `C x`, the classes are the images of `C x` times the unit cube.
  set g : B → B × (ι → ℝ) → TorusBundle Λ hΛ := fun x q ↦
    mk hΛ ⟨q.1, ∑ i, q.2 i • SmoothForm.degreeOneEquiv (α x i) q.1⟩
  have hg (x : B) : Continuous (g x) :=
    (continuous_mk hΛ).comp (CotangentBundle.contMDiff_sum_smul (α := α x)).continuous
  refine (t.isCompact_biUnion fun x _ ↦ ((hC x).prod (isCompact_univ_pi fun _ ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).image (hg x)).of_isClosed_subset
      (hK.isClosed.preimage (contMDiff_proj hΛ).continuous) ?_
  intro y hy
  obtain ⟨z, rfl⟩ := mk_surjective hΛ y
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (hKt hy)
  obtain ⟨c, hc, hcz⟩ := exists_mem_Icc_mk_eq hΛ (hα x) (hCU x hzx)
  exact mem_iUnion₂.mpr ⟨x, hxt, (z.proj, c), ⟨hzx, hc⟩, hcz⟩

section Manifold

variable [FiniteDimensional ℝ E]

/-- **The fibres of `T*B/Λ → B` are Lagrangian.** At every point the vertical tangent space, the
kernel of the differential of the projection, is a Lagrangian subspace for the descended symplectic
form. -/
theorem isLagrangian_ker_mfderiv_proj (hc : IsClosedLatticeFamily ι Λ) (y : TorusBundle Λ hΛ) :
    ((isSymplectic_symplecticForm hΛ hc).isNondegenerate.symplecticFormAt y).IsLagrangian
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (proj hΛ) y).ker := by
  obtain ⟨z, rfl⟩ := mk_surjective hΛ y
  exact isLagrangian_ker_mfderiv_of_isLocalDiffeomorph (isLocalDiffeomorph_mk hΛ)
    (isSymplectic_symplecticForm hΛ hc).isNondegenerate (mpullback_mk_symplecticForm hΛ hc)
    (contMDiff_proj hΛ) (proj_comp_mk hΛ) z

/-- **`T*B/Λ → B` is a regular Lagrangian torus fibration** for the descended symplectic form of a
closed lattice family: a proper submersion with connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_proj [T2Space B] (hc : IsClosedLatticeFamily ι Λ) :
    (isSymplectic_symplecticForm hΛ hc).isNondegenerate.IsLagrangianTorusFibration I
      (proj hΛ) where
  isSubmersion := (isSubmersionOfComplement_proj hΛ).isSubmersion
  isLagrangian_ker_mfderiv := isLagrangian_ker_mfderiv_proj hΛ hc
  isProperMap := isProperMap_proj hΛ
  isConnected_preimage_singleton := isConnected_proj_preimage_singleton hΛ

/-! ### Lagrangian sections -/

/-- **Lagrangian sections.** The section `x ↦ [β x]` of `T*B/Λ` defined by a one-form `β` is a
Lagrangian map exactly when `β` is closed. In particular the zero section of `T*B` descends to a
Lagrangian section of `T*B/Λ`. -/
theorem isLagrangianMap_mk_comp_section_iff (hc : IsClosedLatticeFamily ι Λ)
    (β : SmoothForm I B ℝ 1) :
    (isSymplectic_symplecticForm hΛ hc).isNondegenerate.IsLagrangianMap I
        (fun x ↦ mk hΛ (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x))) ↔
      β.IsClosed :=
  isLagrangianMap_comp_section_iff (contMDiff_mk hΛ) _ (mpullback_mk_symplecticForm hΛ hc)
    (contMDiff_proj hΛ) (proj_comp_mk hΛ) β

end Manifold

end TorusBundle

end Finite

/-! ### One-forms with values in a closed lattice family -/

section Closed

variable [FiniteDimensional ℝ E]

/-- **One-forms with values in a closed lattice family are closed.** If the covectors of a smooth
one-form `γ` lie in a closed lattice family `Λ` near `b`, then `γ` is closed near `b`: its
coordinates in a lattice frame of closed one-forms are continuous and integral, hence constant near
`b`, so that near `b` the form `γ` is an integer combination of closed one-forms. -/
theorem IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero (hΛ : IsClosedLatticeFamily ι Λ)
    {γ : SmoothForm I B ℝ 1} {b : B}
    (hγ : ∀ᶠ y in 𝓝 b, SmoothForm.degreeOneEquiv γ y ∈ Λ y) :
    ∀ᶠ y in 𝓝 b, (mextDerivₗ I 1 γ).val y = 0 := by
  obtain ⟨U, hU, hbU, α, hα, hαc⟩ := hΛ b
  let := hα.isLocalFrameOn.fintypeOfFiniteDimensional hbU
  -- The coordinates of `γ` in the frame `α` are continuous near `b`.
  set c : B → ι → ℝ := fun y ↦ coord hα.isLocalFrameOn ⟨y, SmoothForm.degreeOneEquiv γ y⟩
  have hcont : ContinuousAt c b :=
    ((continuousOn_coord hα.isLocalFrameOn hU).continuousAt
      ((hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hbU)).comp
      (SmoothForm.degreeOneEquiv γ).contMDiff.continuous.continuousAt
  -- Where `γ` takes values in `Λ`, it is an integer combination of the frame, with integer
  -- coordinates.
  have hint : ∀ᶠ y in 𝓝 b, ∃ k : ι → ℤ, SmoothForm.degreeOneEquiv γ y =
      SmoothForm.degreeOneEquiv (latticeForm α k) y ∧ c y = fun i ↦ (k i : ℝ) := by
    filter_upwards [hγ, hU.mem_nhds hbU] with y hy hyU
    obtain ⟨k, hk⟩ := (hα.mem_iff hyU).1 hy
    refine ⟨k, hk.trans (degreeOneEquiv_latticeForm_apply α k y).symm, ?_⟩
    have h0 : coord hα.isLocalFrameOn ⟨y, 0⟩ = 0 := funext fun i ↦ by simp
    have hk' := coord_add_sum hα.isLocalFrameOn hyU 0 k
    rw [zero_add, h0, zero_add] at hk'
    simp only [c, hk]
    exact hk'
  obtain ⟨k₀, -, hk₀⟩ := hint.self_of_nhds
  -- Near `b` the coordinates are integer vectors at distance less than one from `k₀`, so they are
  -- `k₀`, and `γ` is the integer combination `latticeForm α k₀` of the frame.
  have hloc : ∀ᶠ y in 𝓝 b,
      SmoothForm.degreeOneEquiv γ y = SmoothForm.degreeOneEquiv (latticeForm α k₀) y := by
    filter_upwards [hint, hcont (Metric.ball_mem_nhds _ one_pos)] with y ⟨k, hγk, hck⟩ hy
    suffices k = k₀ by rw [hγk, this]
    funext i
    have h1 := (dist_le_pi_dist (c y) (c b) i).trans_lt hy
    simp only [hck, hk₀, Real.dist_eq] at h1
    have h2 : |k i - k₀ i| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  -- An integer combination of one-forms closed on `U` is closed on `U`.
  filter_upwards [eventually_eventually_nhds.2 hloc, hU.mem_nhds hbU] with y hy hyU
  have hval := hy.mono fun _ hz ↦ SmoothForm.degreeOneEquiv_apply_inj.1 hz
  have hz' (i : ι) : mextDeriv (α i).val y = 0 := by simpa using hαc i y hyU
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hval]
  simpa [hz'] using congrArg (fun β : SmoothForm I B ℝ 2 ↦ β.val y) (mextDerivₗ_latticeForm α k₀)

/-- **A smooth subfamily of a closed lattice family is closed.** Its local frame forms take
values in the larger lattice, hence are closed on the open set where they form a lattice frame.
The two families may use different index types. -/
theorem IsClosedLatticeFamily.of_le (hΛ : IsClosedLatticeFamily ι Λ) {κ : Type*}
    {Λ' : ∀ b : B, AddSubgroup (TangentSpace I b →L[ℝ] ℝ)} (hΛ' : IsSmoothLatticeFamily κ Λ')
    (hle : Λ' ≤ Λ) : IsClosedLatticeFamily κ Λ' := by
  refine isClosedLatticeFamily_iff.2 fun b ↦ ?_
  obtain ⟨U, hU, hb, α, hα⟩ := isSmoothLatticeFamily_iff.1 hΛ' b
  refine ⟨U, hU, hb, α, hα, fun i y hy ↦ ?_⟩
  refine (hΛ.eventually_mextDerivₗ_eq_zero (γ := α i) (b := y) ?_).self_of_nhds
  filter_upwards [hU.mem_nhds hy] with z hz
  apply hle z
  rw [hα.eq_closure hz]
  exact AddSubgroup.subset_closure ⟨i, rfl⟩

end Closed

/-! ### Comparison with the quotient by a global frame -/

namespace LatticeQuotient

variable [Fintype ι] {α : ι → SmoothForm I B ℝ 1}
  (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)

/-- Two covectors have the same class in the orbit space `T*B/Λ` of a global frame `α` exactly
when they have the same class in the torus bundle of the lattices spanned by `α`. -/
theorem mk_eq_mk_iff_torusBundle_mk_eq_mk {z w : CotangentBundle I B} :
    mk hα z = mk hα w ↔
      TorusBundle.mk (isSmoothLatticeFamily_closure_range hα) z =
        TorusBundle.mk (isSmoothLatticeFamily_closure_range hα) w := by
  rw [mk_eq_mk_iff, TorusBundle.mk_eq_mk_iff_exists_latticeTranslate _
    (isLatticeFrameOn_closure_range hα) (mem_univ _)]
  simp only [latticeTranslate_apply]

/-- The orbit space `T*B/Λ` of the translation action of a global frame `α` is the torus bundle of
the lattices spanned by `α`: the bijection sending the class of a covector to its class. -/
def equivTorusBundle :
    LatticeQuotient α hα ≃ TorusBundle _ (isSmoothLatticeFamily_closure_range hα) where
  toFun := MulAction.orbitRelQuotientLift (G := Multiplicative (ι → ℤ))
    (fun z ↦ TorusBundle.mk _ ((LatticeCover.ofCotangent hα).symm z)) fun k z ↦ by
      obtain ⟨z, rfl⟩ := (LatticeCover.ofCotangent hα).surjective z
      rw [LatticeCover.smul_ofCotangent, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        ← latticeTranslate_apply]
      exact TorusBundle.mk_latticeTranslate _ (isLatticeFrameOn_closure_range hα) (mem_univ _) _
  invFun := TorusBundle.lift _ (mk hα) fun _ _ ↦ (mk_eq_mk_iff_torusBundle_mk_eq_mk hα).mpr
  left_inv y := by
    obtain ⟨z, rfl⟩ := mk_surjective hα y
    rw [mk_def, MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply, TorusBundle.lift_mk,
      mk_def]
  right_inv y := by
    obtain ⟨z, rfl⟩ := TorusBundle.mk_surjective _ y
    rw [TorusBundle.lift_mk, mk_def, MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply]

/-- The comparison bijection sends the class of a covector to its class in the torus bundle. -/
@[simp]
theorem equivTorusBundle_mk (z : CotangentBundle I B) :
    equivTorusBundle hα (mk hα z) = TorusBundle.mk _ z := by
  simp only [mk_def, equivTorusBundle, Equiv.coe_fn_mk, MulAction.orbitRelQuotientLift_mk,
    Equiv.symm_apply_apply]

/-- The comparison bijection lifts the identity of `T*B` through the two quotient maps. -/
theorem equivTorusBundle_comp_mk : equivTorusBundle hα ∘ mk hα = TorusBundle.mk _ :=
  funext (equivTorusBundle_mk hα)

/-- The inverse comparison bijection sends the class of a covector in the torus bundle to its
class in the orbit space. -/
@[simp]
theorem equivTorusBundle_symm_mk (z : CotangentBundle I B) :
    (equivTorusBundle hα).symm (TorusBundle.mk _ z) = mk hα z :=
  (equivTorusBundle hα).symm_apply_eq.mpr (equivTorusBundle_mk hα z).symm

/-- The comparison bijection commutes with the projections to `B`. -/
@[simp]
theorem proj_equivTorusBundle (y : LatticeQuotient α hα) :
    TorusBundle.proj _ (equivTorusBundle hα y) = proj hα y := by
  obtain ⟨z, rfl⟩ := mk_surjective hα y
  simp

/-- The inverse comparison bijection commutes with the projections to `B`. -/
@[simp]
theorem proj_equivTorusBundle_symm (y : TorusBundle _ (isSmoothLatticeFamily_closure_range hα)) :
    proj hα ((equivTorusBundle hα).symm y) = TorusBundle.proj _ y := by
  rw [← proj_equivTorusBundle, Equiv.apply_symm_apply]

variable [FiniteDimensional ℝ E] [T2Space B]

/-- **The orbit space of a global frame is the torus bundle of its lattices.** The comparison
bijection between `T*B/Λ` for a global frame `α` and the torus bundle of the lattices spanned by `α`
is a diffeomorphism, since both quotient maps are surjective local diffeomorphisms. -/
def diffeomorphTorusBundle :
    LatticeQuotient α hα ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
      TorusBundle _ (isSmoothLatticeFamily_closure_range hα) where
  toEquiv := equivTorusBundle hα
  contMDiff_toFun :=
    ((isLocalDiffeomorph_mk hα).contMDiff_comp_iff (mk_surjective hα) le_rfl).mp <| by
      rw [equivTorusBundle_comp_mk]
      exact TorusBundle.contMDiff_mk _
  contMDiff_invFun :=
    ((TorusBundle.isLocalDiffeomorph_mk _).contMDiff_comp_iff (TorusBundle.mk_surjective _)
      le_rfl).mp <| by
        rw [show (equivTorusBundle hα).symm ∘ TorusBundle.mk _ = mk hα from
          funext (equivTorusBundle_symm_mk hα)]
        exact contMDiff_mk hα

/-- The comparison diffeomorphism is the comparison bijection. -/
@[simp]
theorem coe_diffeomorphTorusBundle : ⇑(diffeomorphTorusBundle hα) = equivTorusBundle hα :=
  (rfl)

/-- The inverse comparison diffeomorphism is the inverse comparison bijection. -/
@[simp]
theorem coe_diffeomorphTorusBundle_symm :
    ⇑(diffeomorphTorusBundle hα).symm = (equivTorusBundle hα).symm :=
  (rfl)

/-- The comparison diffeomorphism pulls the symplectic form of the torus bundle back to the
symplectic form of the orbit space `T*B/Λ` of a closed global frame. -/
theorem mpullback_diffeomorphTorusBundle_symplecticForm (hclosed : ∀ i, (α i).IsClosed) :
    SmoothForm.mpullback (diffeomorphTorusBundle hα) (diffeomorphTorusBundle hα).contMDiff
        (TorusBundle.symplecticForm _ (isClosedLatticeFamily_closure_range hα hclosed)) =
      symplecticForm hα hclosed := by
  refine Subtype.ext ((isLocalDiffeomorph_mk hα).mpullback_injective (by simp)
    (mk_surjective hα) ?_)
  rw [← SmoothForm.coe_mpullback _ (contMDiff_mk hα),
    ← SmoothForm.coe_mpullback _ (contMDiff_mk hα), SmoothForm.mpullback_mpullback,
    mpullback_mk_symplecticForm]
  simp only [coe_diffeomorphTorusBundle, equivTorusBundle_comp_mk]
  exact congrArg Subtype.val (TorusBundle.mpullback_mk_symplecticForm _ _)

end LatticeQuotient

end CotangentBundle

end TauCeti
