/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.FixedLocus

/-!
# Cayley charts of almost complex structures with prescribed values on a set

Let `J₀` be a `Cⁿ` almost complex structure on a manifold `M` and `S` a subset of `M`. The Cayley
chart of `J₀` (`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`) sends a `J₀`-antilinear
section `η` of `End(TM)` to `(1 + η)⁻¹ J₀ (1 + η)`, with inverse the Cayley coordinate
`J ↦ (J₀ - J)(J₀ + J)⁻¹`. Pointwise the Cayley coordinate of `J` vanishes exactly where `J = J₀`
(`TauCeti.cayleyCoord_eq_zero_iff`), so the chart carries the sections vanishing on `S`
(`ContMDiffSection.vanishingOn`) onto the structures equal to `J₀` on `S`
(`TauCeti.ContMDiffAlmostComplexStructure.fixedOn`):

* `J₀.cayleyCoord J` vanishes on `S` exactly when `J ∈ fixedOn J₀ S`
  (`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_mem_vanishingOn_iff`);
* for antilinear `η`, `J₀.cayleyParam η ∈ fixedOn J₀ S` exactly when `η` vanishes on `S`
  (`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_mem_fixedOn_iff`).

So each Cayley chart restricts to a chart of the structures with prescribed values on `S`,
modelled on the antilinear sections vanishing on `S`
(`TauCeti.ContMDiffAlmostComplexStructure.restrictFixedOn`), and the restriction of a chart that
is a homeomorphism for the `Cⁿ` topologies is again one
(`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_restrictFixedOn`). Applied to the Cayley
chart and to its tame and compatible versions, for `J₀` compatible with a nondegenerate two-form
`σ`, this gives charts of the `Cⁿ` structures equal to `J₀` on `S`, of those that are moreover
tamed by `σ`, and of those that are moreover compatible with `σ`
(`TauCeti.ContMDiffAlmostComplexStructure.fixedOnCayleyEquiv`,
`TauCeti.ContMDiffAlmostComplexStructure.tameFixedOnCayleyEquiv`,
`TauCeti.ContMDiffAlmostComplexStructure.compatibleFixedOnCayleyEquiv`), all homeomorphisms. To
chart the structures equal on `S` to some other `J₁`, centre the chart at a compatible `J₀` with
`J₀ = J₁` on `S`: then `fixedOn J₁ S = fixedOn J₀ S`
(`TauCeti.ContMDiffAlmostComplexStructure.fixedOn_eq_of_mem`).

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.restrictFixedOn`: the restriction of a Cayley chart to
  the sections vanishing on `S` and the structures equal to `J₀` on `S`.
* `TauCeti.ContMDiffAlmostComplexStructure.fixedOnCayleyEquiv`,
  `TauCeti.ContMDiffAlmostComplexStructure.tameFixedOnCayleyEquiv`,
  `TauCeti.ContMDiffAlmostComplexStructure.compatibleFixedOnCayleyEquiv`: the Cayley charts of the
  structures equal to `J₀` on `S`, of the tame ones and of the compatible ones.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_mem_vanishingOn_iff`,
  `TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_mem_fixedOn_iff`: prescribed values on `S`
  read in the Cayley chart.
* `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_restrictFixedOn`,
  `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_fixedOnCayleyEquiv_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameFixedOnCayleyEquiv_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_compatibleFixedOnCayleyEquiv_frameTopology`:
  these charts are homeomorphisms for the `Cⁿ` topologies.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2 and
  Appendix B (the Banach manifolds of almost complex structures of finite regularity and their
  charts).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {J₀ J : ContMDiffAlmostComplexStructure I n M}
  {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
  {S : Set M}

/-! ### Prescribed values in the Cayley chart -/

/-- The Cayley coordinate of `J` relative to `J₀` vanishes on `S` exactly when `J = J₀` on `S`. -/
theorem cayleyCoord_mem_vanishingOn_iff
    (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) :
    J₀.cayleyCoord J hJ ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S ↔
      J ∈ fixedOn J₀ S := by
  simp only [ContMDiffSection.mem_vanishingOn, cayleyCoord_apply, mem_fixedOn]
  exact forall₂_congr fun x _ ↦ cayleyCoord_eq_zero_iff (hJ x)

/-- For a `J₀`-antilinear section `η`, the Cayley parametrization `(1 + η)⁻¹ J₀ (1 + η)` is equal to
`J₀` on `S` exactly when `η` vanishes on `S`. -/
theorem cayleyParam_mem_fixedOn_iff
    (hη' : ∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    J₀.cayleyParam η hη ∈ fixedOn J₀ S ↔
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S := by
  rw [← cayleyCoord_mem_vanishingOn_iff (isUnit_add_cayleyParam hη' hη),
    cayleyCoord_cayleyParam hη' hη]

/-! ### Restricting a Cayley chart -/

variable (J₀) in
/-- **The restriction of a Cayley chart to prescribed values on `S`.** Let `Φ` be an equivalence
between a set of `Cⁿ` sections of `End(TM)` and a set of `Cⁿ` almost complex structures `J` with
`J₀ + J` invertible everywhere, whose inverse is the Cayley coordinate relative to `J₀`, such as the
Cayley chart of `J₀` or its tame and compatible versions. It restricts to an equivalence between
those of its sections that vanish on `S` and those of its structures that are equal to `J₀` on
`S`. -/
def restrictFixedOn
    {P : ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) →
      Prop}
    {Q : ContMDiffAlmostComplexStructure I n M → Prop} (Φ : {η // P η} ≃ {J // Q J})
    (hQ : ∀ (J : {J // Q J}) x, IsUnit (J₀.toEndomorphism x + J.val.toEndomorphism x))
    (hΦsymm : ∀ J, (Φ.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J (hQ J))
    (S : Set M) :
    {η // P η ∧ η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S} ≃
    {J // Q J ∧ J ∈ fixedOn J₀ S} :=
  -- A section `η = Φ.symm (Φ η)` vanishes on `S` exactly when its image `Φ η` is `J₀` on `S`.
  have h : ∀ η : {η // P η}, η.val ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S ↔ (Φ η).val ∈ fixedOn J₀ S :=
    fun η ↦ by rw [← cayleyCoord_mem_vanishingOn_iff (hQ (Φ η)), ← hΦsymm, Φ.symm_apply_apply]
  { toFun η := ⟨Φ ⟨η.val, η.property.1⟩, (Φ _).property, (h _).1 η.property.2⟩
    invFun J := ⟨Φ.symm ⟨J.val, J.property.1⟩, (Φ.symm _).property,
      (h _).2 (by rw [Φ.apply_symm_apply]; exact J.property.2)⟩
    left_inv η := Subtype.ext (congrArg Subtype.val (Φ.symm_apply_apply ⟨η.val, η.property.1⟩) :)
    right_inv J :=
      Subtype.ext (congrArg Subtype.val (Φ.apply_symm_apply ⟨J.val, J.property.1⟩) :) }

/-- The restricted chart is the chart. -/
@[simp]
theorem coe_restrictFixedOn_apply
    {P : ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) →
      Prop}
    {Q : ContMDiffAlmostComplexStructure I n M → Prop} (Φ : {η // P η} ≃ {J // Q J})
    (hQ : ∀ (J : {J // Q J}) x, IsUnit (J₀.toEndomorphism x + J.val.toEndomorphism x))
    (hΦsymm : ∀ J, (Φ.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J (hQ J))
    (η : {η // P η ∧ η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S}) :
    (J₀.restrictFixedOn Φ hQ hΦsymm S η : ContMDiffAlmostComplexStructure I n M) =
      Φ ⟨η.val, η.property.1⟩ :=
  (rfl)

/-- The inverse of the restricted chart is the inverse of the chart. -/
@[simp]
theorem coe_restrictFixedOn_symm_apply
    {P : ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) →
      Prop}
    {Q : ContMDiffAlmostComplexStructure I n M → Prop} (Φ : {η // P η} ≃ {J // Q J})
    (hQ : ∀ (J : {J // Q J}) x, IsUnit (J₀.toEndomorphism x + J.val.toEndomorphism x))
    (hΦsymm : ∀ J, (Φ.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J (hQ J))
    (J : {J // Q J ∧ J ∈ fixedOn J₀ S}) :
    ((J₀.restrictFixedOn Φ hQ hΦsymm S).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = Φ.symm ⟨J.val, J.property.1⟩ :=
  (rfl)

variable (J₀ S) in
/-- **The Cayley chart of structures with prescribed values.** For a `Cⁿ` almost complex structure
`J₀`, the Cayley parametrization `η ↦ (1 + η)⁻¹ J₀ (1 + η)` is a bijection from the
`J₀`-antilinear `Cⁿ` sections `η` of `End(TM)` with `1 + η` invertible everywhere and vanishing on
`S` onto the `Cⁿ` almost complex structures `J` with `J₀ + J` invertible everywhere and equal to
`J₀` on `S`. -/
def fixedOnCayleyEquiv :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ((∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x)) ∧
        ∀ x, IsUnit (1 + η x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) ∧ J ∈ fixedOn J₀ S} :=
  J₀.restrictFixedOn J₀.cayleyEquiv (fun J ↦ J.property) coe_cayleyEquiv_symm_apply S

/-- The Cayley chart of structures with prescribed values is the Cayley parametrization. -/
@[simp]
theorem coe_fixedOnCayleyEquiv_apply
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ((∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x)) ∧
        ∀ x, IsUnit (1 + η x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S}) :
    (J₀.fixedOnCayleyEquiv S η : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam η η.property.1.2 :=
  coe_cayleyEquiv_apply ⟨η.val, η.property.1⟩

/-- The inverse of the Cayley chart of structures with prescribed values is the Cayley
coordinate. -/
@[simp]
theorem coe_fixedOnCayleyEquiv_symm_apply
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) ∧ J ∈ fixedOn J₀ S}) :
    ((J₀.fixedOnCayleyEquiv S).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J J.property.1 :=
  coe_cayleyEquiv_symm_apply ⟨J.val, J.property.1⟩

end Chart

section Form

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {J₀ : ContMDiffAlmostComplexStructure I n M} {S : Set M}
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

variable (J₀ S) in
/-- **The Cayley chart of tame structures with prescribed values.** Let `J₀` be a `Cⁿ` almost
complex structure compatible with a nondegenerate two-form `σ`. The Cayley parametrization is a
bijection from the `Cⁿ` sections `η` of `End(TM)` with values in the Cayley balls of `σ` at `J₀`
and vanishing on `S` onto the `Cⁿ` almost complex structures tamed by `σ` and equal to `J₀` on
`S`. -/
def tameFixedOnCayleyEquiv
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) ∧ J ∈ fixedOn J₀ S} :=
  J₀.restrictFixedOn (J₀.tameCayleyEquiv hσ h₀)
    (fun J x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x))
    (coe_tameCayleyEquiv_symm_apply hσ h₀) S

/-- The Cayley chart of tame structures with prescribed values is the Cayley parametrization. -/
@[simp]
theorem coe_tameFixedOnCayleyEquiv_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S}) :
    (J₀.tameFixedOnCayleyEquiv S hσ h₀ η : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property.1 x) :=
  coe_tameCayleyEquiv_apply hσ h₀ ⟨η.val, η.property.1⟩

/-- The inverse of the Cayley chart of tame structures with prescribed values is the Cayley
coordinate. -/
@[simp]
theorem coe_tameFixedOnCayleyEquiv_symm_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) ∧ J ∈ fixedOn J₀ S}) :
    ((J₀.tameFixedOnCayleyEquiv S hσ h₀).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) =
      J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property.1 x) :=
  coe_tameCayleyEquiv_symm_apply hσ h₀ ⟨J.val, J.property.1⟩

variable (J₀ S) in
/-- **The Cayley chart of compatible structures with prescribed values.** Let `J₀` be a `Cⁿ` almost
complex structure compatible with a nondegenerate two-form `σ`. The Cayley parametrization is a
bijection from the `Cⁿ` sections `η` of `End(TM)` with values in the compatible Cayley balls of `σ`
at `J₀` and vanishing on `S` onto the `Cⁿ` almost complex structures compatible with `σ` and equal
to `J₀` on `S`. -/
def compatibleFixedOnCayleyEquiv
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) ∧
        J ∈ fixedOn J₀ S} :=
  J₀.restrictFixedOn (J₀.compatibleCayleyEquiv hσ h₀)
    (fun J x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x).tames)
    (coe_compatibleCayleyEquiv_symm_apply hσ h₀) S

/-- The Cayley chart of compatible structures with prescribed values is the Cayley
parametrization. -/
@[simp]
theorem coe_compatibleFixedOnCayleyEquiv_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)) ∧
      η ∈ ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S}) :
    (J₀.compatibleFixedOnCayleyEquiv S hσ h₀ η : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property.1 x) :=
  coe_compatibleCayleyEquiv_apply hσ h₀ ⟨η.val, η.property.1⟩

/-- The inverse of the Cayley chart of compatible structures with prescribed values is the Cayley
coordinate. -/
@[simp]
theorem coe_compatibleFixedOnCayleyEquiv_symm_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) ∧
        J ∈ fixedOn J₀ S}) :
    ((J₀.compatibleFixedOnCayleyEquiv S hσ h₀).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) =
      J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property.1 x).tames :=
  coe_compatibleCayleyEquiv_symm_apply hσ h₀ ⟨J.val, J.property.1⟩

/-! ### The restricted Cayley charts are homeomorphisms -/

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **A restricted Cayley chart with prescribed values is a homeomorphism.** For a Cayley chart `Φ`
as in `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_frameTopology_of_coe_eq_cayley`, its
restriction to the sections vanishing on `S` and the structures equal to `J₀` on `S` is a
homeomorphism for the `Cⁿ` topologies of a covering frame system of `End(TM)`, on a manifold with
finite-dimensional model. -/
theorem isHomeomorph_restrictFixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    {P : ContMDiffSection I (E →L[ℝ] E) n (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) →
      Prop}
    {Q : ContMDiffAlmostComplexStructure I n M → Prop} (Φ : {η // P η} ≃ {J // Q J})
    (hP : ∀ (η : {η // P η}) x, IsUnit (1 + η.val x))
    (hQ : ∀ (J : {J // Q J}) x, IsUnit (J₀.toEndomorphism x + J.val.toEndomorphism x))
    (hΦ : ∀ η, (Φ η : ContMDiffAlmostComplexStructure I n M) = J₀.cayleyParam η (hP η))
    (hΦsymm : ∀ J, (Φ.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J (hQ J)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.restrictFixedOn Φ hQ hΦsymm S) :=
  isHomeomorph_frameTopology_of_coe_eq_cayley e U hU hcover J₀ _
    (fun η ↦ hP ⟨η.val, η.property.1⟩) (fun J ↦ hQ ⟨J.val, J.property.1⟩)
    (fun η ↦ hΦ ⟨η.val, η.property.1⟩) (fun J ↦ hΦsymm ⟨J.val, J.property.1⟩)

variable (J₀ S)

/-- **The Cayley chart of structures with prescribed values is a homeomorphism** for the `Cⁿ`
topologies of a covering frame system of `End(TM)`, on a manifold with finite-dimensional model. -/
theorem isHomeomorph_fixedOnCayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.fixedOnCayleyEquiv S) :=
  isHomeomorph_restrictFixedOn e U hU hcover J₀.cayleyEquiv (fun η ↦ η.property.2)
    (fun J ↦ J.property) coe_cayleyEquiv_apply coe_cayleyEquiv_symm_apply

/-- **The Cayley chart of tame structures with prescribed values is a homeomorphism** for the `Cⁿ`
topologies of a covering frame system of `End(TM)`, on a manifold with finite-dimensional model. -/
theorem isHomeomorph_tameFixedOnCayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.tameFixedOnCayleyEquiv S hσ h₀) :=
  isHomeomorph_restrictFixedOn e U hU hcover (J₀.tameCayleyEquiv hσ h₀)
    (fun η x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property x))
    (fun J x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x))
    (coe_tameCayleyEquiv_apply hσ h₀) (coe_tameCayleyEquiv_symm_apply hσ h₀)

/-- **The Cayley chart of compatible structures with prescribed values is a homeomorphism** for the
`Cⁿ` topologies of a covering frame system of `End(TM)`, on a manifold with finite-dimensional
model. -/
theorem isHomeomorph_compatibleFixedOnCayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.compatibleFixedOnCayleyEquiv S hσ h₀) :=
  isHomeomorph_restrictFixedOn e U hU hcover (J₀.compatibleCayleyEquiv hσ h₀)
    (fun η x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property x))
    (fun J x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x).tames)
    (coe_compatibleCayleyEquiv_apply hσ h₀) (coe_compatibleCayleyEquiv_symm_apply hσ h₀)

end Form

end ContMDiffAlmostComplexStructure

end TauCeti
