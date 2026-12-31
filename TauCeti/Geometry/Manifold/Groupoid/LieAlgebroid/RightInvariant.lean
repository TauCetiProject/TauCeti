/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.LieAlgebroid.Action
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Right-invariant vector fields on a Lie groupoid

Let `Γ ⇉ M` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`). Right translation by an arrow `g` is the map `h ↦ h · g` from the source
fibre `s⁻¹(t(g))` to `s⁻¹(s(g))`; in the order of composition of the category it sends `h` to
`g ≫ h`. A vector field `Y` on `Γ` is **right-invariant** (`TauCeti.IsLieGroupoid.IsRightInvariant`)
when it is source-vertical, `ds(Y) = 0`, and right translations carry it to itself. Since a right
translation is only defined on a source fibre, invariance makes sense for source-vertical fields.

A section `a` of the Lie algebroid `A(Γ) = u^*(ker ds)` extends to the right-invariant vector field
`a^R(g) = dR_g(a(t(g)))` (`TauCeti.IsLieGroupoid.rightInvariantField`). This is the infinitesimal
action of `a` for the action of `Γ` on its arrows by composition, whose orbit map at `g` is the
right translation `R_g`; so `a^R` is smooth when `a` is. It restricts to `a` along the units, and
every right-invariant field is the extension of its restriction. Hence `C^n` sections of `A(Γ)` and
`C^n` right-invariant vector fields on `Γ` are linearly equivalent, for `n ≤ ∞`
(`TauCeti.IsLieGroupoid.rightInvariantEquiv`). The target map relates `a^R` to the anchor of `a`:
`dt(a^R(g)) = ρ(a(t(g)))`.

## Main definitions

* `TauCeti.IsLieGroupoid.rightInvariantField`: the right-invariant extension `a^R` of a section `a`
  of the Lie algebroid.
* `TauCeti.IsLieGroupoid.IsRightInvariant`: right-invariant source-vertical vector fields.
* `TauCeti.IsLieGroupoid.restrictUnits`: the restriction of a source-vertical field to the units, a
  section of the Lie algebroid.
* `TauCeti.IsLieGroupoid.restrictSourceFiber`: the restriction of a source-vertical field to a
  source fibre, a vector field on this fibre.
* `TauCeti.IsLieGroupoid.rightInvariantSections`: the space of `C^n` right-invariant vector fields.
* `TauCeti.IsLieGroupoid.rightInvariantEquiv`: the linear equivalence of the `C^n` sections of
  `A(Γ)` with that space, for `n ≤ ∞`.

## Main results

* `ContMDiffAt.rightInvariantField`, `ContMDiff.rightInvariantField`: the extension of a smooth
  section is smooth, at a point and globally.
* `TauCeti.IsLieGroupoid.isRightInvariant_rightInvariantField`: `a^R` is right-invariant.
* `TauCeti.IsLieGroupoid.rightInvariantField_unit`: `a^R(1_x) = a(x)`.
* `TauCeti.IsLieGroupoid.IsRightInvariant.rightInvariantField_restrictUnits`: a right-invariant
  field is the extension of its restriction to the units.
* `TauCeti.IsLieGroupoid.contMDiffAt_restrictUnits`,
  `TauCeti.IsLieGroupoid.contMDiffAt_restrictSourceFiber`: the restrictions of a source-vertical
  field to the units and to the source fibres are `C^n` where the field is, for `n ≤ ∞`.
* `TauCeti.IsLieGroupoid.IsRightInvariant.mfderiv_rightMulDiffeomorph_restrictSourceFiber`: right
  translations relate the restrictions of a right-invariant field to the source fibres.
* `TauCeti.IsLieGroupoid.mfderiv_source_rightInvariantField`: `ds(a^R(g)) = 0`.
* `TauCeti.IsLieGroupoid.mfderiv_target_rightInvariantField`: `dt(a^R(g)) = ρ(a(t(g)))`.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 3.5.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107, Section 1.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]

/-! ### Restrictions of source-vertical vector fields -/

section SourceVertical

variable {I J} {Y : ∀ g : Quiver.Total C, TangentSpace J g}

/-- The restriction to the units of a source-vertical vector field `Y`, `ds(Y) = 0`: a section of
the Lie algebroid. -/
def restrictUnits
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0) (x : C) :
    lieAlgebroidFiber I J x :=
  ⟨Y ⟨x, x, 𝟙 x⟩, mem_lieAlgebroidFiber_iff.2 (hY _)⟩

@[simp]
theorem coe_restrictUnits_apply
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0) (x : C) :
    (restrictUnits hY x : TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) = Y ⟨x, x, 𝟙 x⟩ :=
  (rfl)

end SourceVertical

variable [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

section SourceVertical

variable {I J} {Y : ∀ g : Quiver.Total C, TangentSpace J g} {n : ℕ∞ω}

/-- If a source-vertical vector field is `C^n` at the unit `1_x`, for `n ≤ ∞`, then its restriction
to the units is `C^n` at `x`, as a section of the Lie algebroid. -/
theorem contMDiffAt_restrictUnits
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0)
    (hn : n ≤ ∞) {x : C}
    (h : ContMDiffAt J J.tangent n (fun g ↦ (⟨g, Y g⟩ : TangentBundle J (Quiver.Total C)))
      ⟨x, x, 𝟙 x⟩) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun x ↦ (⟨x, restrictUnits hY x⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ lieAlgebroidFiber I J x)) x :=
  (contMDiffAt_lieAlgebroidFiber_iff I J hn).2
    (h.comp x ((contMDiff_unit (I := I) (J := J) (C := C)).of_le hn x))

/-- The restriction of a `C^n` source-vertical vector field to the units, for `n ≤ ∞`, is a `C^n`
section of the Lie algebroid. -/
theorem contMDiff_restrictUnits
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0)
    (hn : n ≤ ∞)
    (h : ContMDiff J J.tangent n (fun g ↦ (⟨g, Y g⟩ : TangentBundle J (Quiver.Total C)))) :
    ContMDiff I (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun x ↦ (⟨x, restrictUnits hY x⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ lieAlgebroidFiber I J x)) :=
  fun x ↦ contMDiffAt_restrictUnits hY hn (h ⟨x, x, 𝟙 x⟩)

/-- The restriction of a source-vertical vector field `Y` to the source fibre `s⁻¹(x)`: the vector
field on the fibre that the inclusion relates to `Y`. -/
def restrictSourceFiber
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0) (x : C)
    (k : {a : Quiver.Total C // a.left = x}) :
    letI := sourceFiberChartedSpace I J x
    TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) k :=
  (sourceFiberTangentEquiv I J x k).symm ⟨Y k.val, hY k.val⟩

/-- The inclusion of a source fibre relates the restriction of a source-vertical vector field `Y` to
`Y`. -/
@[simp]
theorem mfderiv_coe_restrictSourceFiber
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0) (x : C)
    (k : {a : Quiver.Total C // a.left = x}) :
    letI := sourceFiberChartedSpace I J x
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val k
      (restrictSourceFiber hY x k) = Y k.val :=
  mfderiv_coe_sourceFiberTangentEquiv_symm I J x k _

/-- If a source-vertical vector field is `C^n` at an arrow `k` of the source fibre `s⁻¹(x)`, for
`n ≤ ∞`, then its restriction to this fibre is `C^n` at `k`. -/
theorem contMDiffAt_restrictSourceFiber
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0)
    (hn : n ≤ ∞) {x : C} {k : {a : Quiver.Total C // a.left = x}}
    (h : ContMDiffAt J J.tangent n (fun g ↦ (⟨g, Y g⟩ : TangentBundle J (Quiver.Total C))) k.val) :
    letI := sourceFiberChartedSpace I J x
    haveI := isManifold_sourceFiber I J x
    haveI : IsManifold 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) 1
      {a : Quiver.Total C // a.left = x} := .of_le (n := ∞) (by simp)
    ContMDiffAt 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ).tangent n
      (fun k : {a : Quiver.Total C // a.left = x} ↦
        (⟨k, restrictSourceFiber hY x k⟩ : TangentBundle _ _)) k := by
  let := sourceFiberChartedSpace I J x
  have := isManifold_sourceFiber I J x
  have : IsManifold 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) 1
    {a : Quiver.Total C // a.left = x} := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  have hval := isSmoothEmbedding_coe_sourceFiber I J x
  -- Regularity can be tested after the inclusion, which sends the restriction to `Y`.
  refine (hval.contMDiff k).sectionAlong_of_mfderiv contMDiffAt_id
    ((add_le_add_left hn 1).trans (by simp))
    (isDiffImmersionAt_iff.mp (hval.isImmersion.isDiffImmersionAt (by simp) k)) ?_
  exact (h.comp k (hval.contMDiff.of_le hn k)).congr_of_eventuallyEq <| .of_forall fun k ↦
    congrArg (TotalSpace.mk k.val) (mfderiv_coe_restrictSourceFiber hY x k)

/-- The restriction of a `C^n` source-vertical vector field to a source fibre is `C^n`, for
`n ≤ ∞`. -/
theorem contMDiff_restrictSourceFiber
    (hY : ∀ g, mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0)
    (hn : n ≤ ∞)
    (h : ContMDiff J J.tangent n (fun g ↦ (⟨g, Y g⟩ : TangentBundle J (Quiver.Total C)))) (x : C) :
    letI := sourceFiberChartedSpace I J x
    haveI := isManifold_sourceFiber I J x
    haveI : IsManifold 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) 1
      {a : Quiver.Total C // a.left = x} := .of_le (n := ∞) (by simp)
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ).tangent n
      (fun k : {a : Quiver.Total C // a.left = x} ↦
        (⟨k, restrictSourceFiber hY x k⟩ : TangentBundle _ _)) :=
  fun k ↦ contMDiffAt_restrictSourceFiber hY hn (h k.val)

end SourceVertical

/-! ### Right-invariant vector fields -/

/-- A vector field `Y` on the arrows of a Lie groupoid is **right-invariant** when it is
source-vertical, `ds(Y) = 0`, and invariant under right translations: for composable arrows `g` and
`h`, the differential at `h` of the right translation `k ↦ g ≫ k` (geometrically `k ↦ k · g`) on the
source fibre `s⁻¹(t(g))` sends `Y h`, read as a tangent vector `v` of the source fibre, to
`Y (g ≫ h)`. -/
structure IsRightInvariant (Y : ∀ g : Quiver.Total C, TangentSpace J g) : Prop where
  /-- A right-invariant vector field is tangent to the source fibres. -/
  mfderiv_source (g : Quiver.Total C) :
    mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (Y g) = 0
  /-- Right translations preserve a right-invariant vector field. -/
  mfderiv_comp (g h : Quiver.Total C) (hgh : h.left = g.right) :
    letI := sourceFiberChartedSpace I J g.right
    ∀ v : TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨h, hgh⟩ : {a : Quiver.Total C // a.left = g.right}),
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val ⟨h, hgh⟩ v = Y h →
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
        (fun k : {a : Quiver.Total C // a.left = g.right} ↦ g.comp k.val k.property.symm)
        ⟨h, hgh⟩ v = Y (g.comp h hgh.symm)

/-- Right translation by `g`, as a map into the arrows, is the diffeomorphism
`rightMulDiffeomorph I J g` of source fibres followed by the inclusion; so its tangent map is the
composite of theirs. -/
private theorem tangentMap_comp_const_left (g : Quiver.Total C) :
    letI := sourceFiberChartedSpace I J g.right
    letI := sourceFiberChartedSpace I J g.left
    tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
        (fun k : {a : Quiver.Total C // a.left = g.right} ↦ g.comp k.val k.property.symm) =
      tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
          (Subtype.val : {a : Quiver.Total C // a.left = g.left} → Quiver.Total C) ∘
        tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) (rightMulDiffeomorph I J g) := by
  let := sourceFiberChartedSpace I J g.right
  let := sourceFiberChartedSpace I J g.left
  rw [← tangentMap_comp
    ((isSmoothEmbedding_coe_sourceFiber I J g.left).contMDiff.mdifferentiable (by simp))
    ((rightMulDiffeomorph I J g).mdifferentiable (by simp))]
  exact congrArg (tangentMap _ J) (funext fun k ↦ (coe_rightMulDiffeomorph_apply I J g k).symm)

/-! ### The right-invariant extension of a section -/

variable {I J}

/-- **The right-invariant extension** of a section `a` of the Lie algebroid of a Lie groupoid: the
vector field `a^R(g) = dR_g(a(t(g)))`, where `R_g` is the right translation `h ↦ g ≫ h`
(geometrically `h ↦ h · g`) on the source fibre `s⁻¹(t(g))`. It is the infinitesimal action of `a`
for the action of the groupoid on its arrows by composition. -/
def rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x) (g : Quiver.Total C) :
    TangentSpace J g :=
  IsLieGroupoidAction.lieAlgebroidAction I J J (Quiver.Total.right : Quiver.Total C → C) g
    (a g.right)

theorem rightInvariantField_def (a : ∀ x : C, lieAlgebroidFiber I J x) (g : Quiver.Total C) :
    rightInvariantField a g =
      IsLieGroupoidAction.lieAlgebroidAction I J J (Quiver.Total.right : Quiver.Total C → C) g
        (a g.right) :=
  (rfl)

@[simp]
theorem rightInvariantField_add (a b : ∀ x : C, lieAlgebroidFiber I J x) :
    rightInvariantField (a + b) = rightInvariantField a + rightInvariantField b := by
  ext1 g
  simp only [rightInvariantField_def, Pi.add_apply, map_add]

@[simp]
theorem rightInvariantField_zero :
    rightInvariantField (0 : ∀ x : C, lieAlgebroidFiber I J x) = 0 := by
  ext1 g
  simp only [rightInvariantField_def, Pi.zero_apply, map_zero]

/-- The right-invariant extension is linear over functions on the objects, which act on fields on
the arrows through the target map: `(f • a)^R = (f ∘ t) • a^R`. -/
@[simp]
theorem rightInvariantField_smul (f : C → ℝ) (a : ∀ x : C, lieAlgebroidFiber I J x) :
    rightInvariantField (fun x ↦ f x • a x) = fun g ↦ f g.right • rightInvariantField a g := by
  ext1 g
  simp only [rightInvariantField_def, map_smul]

@[simp]
theorem rightInvariantField_const_smul (c : ℝ) (a : ∀ x : C, lieAlgebroidFiber I J x) :
    rightInvariantField (c • a) = c • rightInvariantField a :=
  rightInvariantField_smul (fun _ ↦ c) a

/-- The defining formula `a^R(g) = dR_g(a(t(g)))` in the tangent bundle, for an arrow `g` with
target `x`: the vector `a x` is the image of a tangent vector `v` of the source fibre `s⁻¹(x)` at
the unit, and `a^R(g)` is the image of `v` under the tangent map of the right translation. -/
theorem mk_rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x) (g : Quiver.Total C) {x : C}
    (hx : g.right = x) :
    letI := sourceFiberChartedSpace I J x
    (⟨g, rightInvariantField a g⟩ : TangentBundle J (Quiver.Total C)) =
      tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
        (fun k : {a : Quiver.Total C // a.left = x} ↦ g.comp k.val (hx.trans k.property.symm))
        ⟨⟨⟨x, x, 𝟙 x⟩, rfl⟩, (lieAlgebroidFiberEquiv I J x).symm (a x)⟩ := by
  subst hx
  let := sourceFiberChartedSpace I J g.right
  simpa only [rightInvariantField_def, GroupoidAction.act_totalRight] using
    IsLieGroupoidAction.mk_lieAlgebroidAction I J J
      (p := (Quiver.Total.right : Quiver.Total C → C)) g (a g.right)

/-- **The right-invariant extension restricts to the section along the units**: `a^R(1_x) = a(x)`.
-/
@[simp]
theorem rightInvariantField_unit (a : ∀ x : C, lieAlgebroidFiber I J x) (x : C) :
    rightInvariantField a (⟨x, x, 𝟙 x⟩ : Quiver.Total C) = a x := by
  let := sourceFiberChartedSpace I J x
  refine TotalSpace.mk_injective (F := E') _ ((mk_rightInvariantField a ⟨x, x, 𝟙 x⟩ rfl).trans ?_)
  rw [tangentMap_comp_const_left I J ⟨x, x, 𝟙 x⟩, rightMulDiffeomorph_unit, Diffeomorph.coe_refl,
    tangentMap_id]
  exact congrArg (TotalSpace.mk _) (mfderiv_coe_lieAlgebroidFiberEquiv_symm I J x (a x))

/-- **The target map relates `a^R` to the anchor of `a`**: `dt(a^R(g)) = ρ(a(t(g)))`. -/
@[simp]
theorem mfderiv_target_rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x)
    (g : Quiver.Total C) :
    mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g (rightInvariantField a g) =
      lieAlgebroidAnchor I J C g.right (a g.right) :=
  IsLieGroupoidAction.mfderiv_lieAlgebroidAction I J J g (a g.right)

/-- The right-invariant extension of a section is source-vertical: `ds(a^R(g)) = 0`. -/
@[simp]
theorem mfderiv_source_rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x)
    (g : Quiver.Total C) :
    mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g (rightInvariantField a g) = 0 := by
  let := sourceFiberChartedSpace I J g.right
  let := sourceFiberChartedSpace I J g.left
  -- Tangent vectors of a source fibre are source-vertical, and `a^R(g)` is one of them.
  have key : ∀ v ∈ Set.range (tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
      (Subtype.val : {a : Quiver.Total C // a.left = g.left} → Quiver.Total C)),
      mfderiv J I (Quiver.Total.left : Quiver.Total C → C) v.proj v.snd = 0 := by
    rintro _ ⟨w, rfl⟩
    exact (range_mfderiv_coe_sourceFiber I J g.left w.proj).le ⟨w.snd, rfl⟩
  have h := (mk_rightInvariantField a g rfl).trans (congrFun (tangentMap_comp_const_left I J g) _)
  exact key ⟨g, _⟩ ⟨_, h.symm⟩

/-- **The right-invariant extension of a section is right-invariant.** -/
theorem isRightInvariant_rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x) :
    IsRightInvariant I J (rightInvariantField a) where
  mfderiv_source := mfderiv_source_rightInvariantField a
  mfderiv_comp g h hgh := by
    obtain ⟨s, y, φ⟩ := h
    dsimp only at hgh
    subst hgh
    let h : Quiver.Total C := ⟨g.right, y, φ⟩
    let := sourceFiberChartedSpace I J g.right
    let := sourceFiberChartedSpace I J h.right
    intro v hv
    let w : TangentBundle 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        {a : Quiver.Total C // a.left = h.right} :=
      ⟨⟨⟨h.right, h.right, 𝟙 h.right⟩, rfl⟩, (lieAlgebroidFiberEquiv I J h.right).symm (a h.right)⟩
    -- The tangent vector `v` at `h` is the translate of the value of `a` at the unit.
    have hvw : tangentMap _ _ (rightMulDiffeomorph I J h) w = ⟨⟨h, rfl⟩, v⟩ :=
      (isSmoothEmbedding_coe_sourceFiber I J h.left).tangentMap_injective (by simp) <|
        (congrFun (tangentMap_comp_const_left I J h) w).symm.trans <|
          (mk_rightInvariantField a h rfl).symm.trans (congrArg (TotalSpace.mk h) hv.symm)
    refine TotalSpace.mk_injective (F := E') _ (Eq.trans ?_
      (mk_rightInvariantField a (g.comp h rfl) (Quiver.Total.comp_right _ _ _)).symm)
    refine (congrArg (tangentMap _ J
      (fun k : {a : Quiver.Total C // a.left = g.right} ↦ g.comp k.val k.property.symm))
        hvw).symm.trans ?_
    rw [← Function.comp_apply (f := tangentMap _ _ _),
      ← tangentMap_comp ((contMDiff_comp_const_left I J g).mdifferentiable (by simp))
        ((rightMulDiffeomorph I J h).mdifferentiable (by simp))]
    -- Translating by `h` and then by `g` is translating by `g ≫ h`.
    refine congrFun (congrArg (tangentMap _ J) (funext fun k ↦ ?_)) w
    simp only [Function.comp_apply, coe_rightMulDiffeomorph_apply]
    exact (Quiver.Total.comp_assoc _ _ _ _ _ _ _).symm

/-- **The right-invariant extension of a smooth section is smooth**, at a point: if the section `a`
of the Lie algebroid is `C^n` at the target `t(g)` of an arrow `g`, for `n ≤ ∞`, then the vector
field `a^R` is `C^n` at `g`. -/
theorem _root_.ContMDiffAt.rightInvariantField {n : ℕ∞ω} (hn : n ≤ ∞)
    {a : ∀ x : C, lieAlgebroidFiber I J x} {g : Quiver.Total C}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun x ↦ (⟨x, a x⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ lieAlgebroidFiber I J x)) g.right) :
    ContMDiffAt J J.tangent n
      (fun g ↦ (⟨g, IsLieGroupoid.rightInvariantField a g⟩ : TangentBundle J (Quiver.Total C))) g :=
  (contMDiffAt_id (I := J) (M := Quiver.Total C)).lieAlgebroidAction I J J hn
    (ha.comp g ((contMDiff_target I J C).of_le hn g))

/-- **The right-invariant extension of a smooth section is smooth.** If the section `a` of the Lie
algebroid is `C^n`, for `n ≤ ∞`, then so is the vector field `a^R`. -/
theorem _root_.ContMDiff.rightInvariantField {n : ℕ∞ω} (hn : n ≤ ∞)
    {a : ∀ x : C, lieAlgebroidFiber I J x}
    (ha : ContMDiff I (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun x ↦ (⟨x, a x⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ lieAlgebroidFiber I J x))) :
    ContMDiff J J.tangent n
      (fun g ↦ (⟨g, IsLieGroupoid.rightInvariantField a g⟩ : TangentBundle J (Quiver.Total C))) :=
  fun g ↦ (ha g.right).rightInvariantField hn

/-! ### Restrictions of right-invariant vector fields -/

/-- The restriction to the units of the right-invariant extension of a section is the section. -/
@[simp]
theorem restrictUnits_rightInvariantField (a : ∀ x : C, lieAlgebroidFiber I J x) :
    restrictUnits (mfderiv_source_rightInvariantField a) = a :=
  funext fun x ↦ Subtype.ext (rightInvariantField_unit a x)

namespace IsRightInvariant

variable {Y : ∀ g : Quiver.Total C, TangentSpace J g}

/-- **A right-invariant vector field is determined by its values at the units**: it is the
right-invariant extension of its restriction to the units. -/
@[simp]
theorem rightInvariantField_restrictUnits (hY : IsRightInvariant I J Y) :
    rightInvariantField (restrictUnits hY.mfderiv_source) = Y := by
  ext1 g
  let := sourceFiberChartedSpace I J g.right
  refine TotalSpace.mk_injective (F := E') _
    ((mk_rightInvariantField (restrictUnits hY.mfderiv_source) g rfl).trans ?_)
  have h := hY.mfderiv_comp g ⟨g.right, g.right, 𝟙 g.right⟩ rfl
    ((lieAlgebroidFiberEquiv I J g.right).symm (restrictUnits hY.mfderiv_source g.right))
    (mfderiv_coe_lieAlgebroidFiberEquiv_symm I J g.right _)
  exact (congrArg (TotalSpace.mk _) h).trans
    (congrArg (fun k ↦ (⟨k, Y k⟩ : TangentBundle J (Quiver.Total C))) g.comp_unit)

/-- **Right translations relate the restrictions of a right-invariant vector field to the source
fibres**: the differential of `rightMulDiffeomorph I J g`, from `s⁻¹(t(g))` to `s⁻¹(s(g))`, carries
the restriction to the first fibre to the restriction to the second. -/
@[simp]
theorem mfderiv_rightMulDiffeomorph_restrictSourceFiber (hY : IsRightInvariant I J Y)
    (g : Quiver.Total C) (k : {a : Quiver.Total C // a.left = g.right}) :
    letI := sourceFiberChartedSpace I J g.right
    letI := sourceFiberChartedSpace I J g.left
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (rightMulDiffeomorph I J g) k (restrictSourceFiber hY.mfderiv_source g.right k) =
      restrictSourceFiber hY.mfderiv_source g.left (rightMulDiffeomorph I J g k) := by
  let := sourceFiberChartedSpace I J g.right
  let := sourceFiberChartedSpace I J g.left
  -- Both sides have the same image `Y (g ≫ k)` in the arrows.
  refine TotalSpace.mk_injective (F := Fin (finrank ℝ E' - finrank ℝ E) → ℝ) _ <|
    (isSmoothEmbedding_coe_sourceFiber I J g.left).tangentMap_injective (by simp) <|
      (congrFun (tangentMap_comp_const_left I J g) ⟨k, _⟩).symm.trans ?_
  refine (congrArg (TotalSpace.mk _) (hY.mfderiv_comp g k.val k.property _
    (mfderiv_coe_restrictSourceFiber hY.mfderiv_source g.right k))).trans ?_
  refine Eq.trans ?_ (congrArg (TotalSpace.mk _)
    (mfderiv_coe_restrictSourceFiber hY.mfderiv_source g.left (rightMulDiffeomorph I J g k))).symm
  exact congrArg (fun b ↦ (⟨b, Y b⟩ : TangentBundle J (Quiver.Total C)))
    (coe_rightMulDiffeomorph_apply I J g k).symm

end IsRightInvariant

/-- The right-invariant vector fields are the right-invariant extensions of the sections of the Lie
algebroid. -/
theorem isRightInvariant_iff_exists {Y : ∀ g : Quiver.Total C, TangentSpace J g} :
    IsRightInvariant I J Y ↔
      ∃ a : ∀ x : C, lieAlgebroidFiber I J x, rightInvariantField a = Y :=
  ⟨fun hY ↦ ⟨restrictUnits hY.mfderiv_source, hY.rightInvariantField_restrictUnits⟩, by
    rintro ⟨a, rfl⟩
    exact isRightInvariant_rightInvariantField a⟩

/-! ### The equivalence with sections of the Lie algebroid -/

variable (I J C)

/-- The space of `C^n` right-invariant vector fields on a Lie groupoid. -/
def rightInvariantSections (n : ℕ∞ω) :
    Submodule ℝ Cₛ^n⟮J; E', (TangentSpace J : Quiver.Total C → Type _)⟯ where
  carrier := {Y | IsRightInvariant I J Y}
  zero_mem' := isRightInvariant_iff_exists.2 ⟨0, rightInvariantField_zero⟩
  add_mem' {Y Z} hY hZ := by
    obtain ⟨a, ha⟩ := isRightInvariant_iff_exists.1 hY
    obtain ⟨b, hb⟩ := isRightInvariant_iff_exists.1 hZ
    refine isRightInvariant_iff_exists.2 ⟨a + b, ?_⟩
    rw [rightInvariantField_add, ha, hb, ContMDiffSection.coe_add]
  smul_mem' c Y hY := by
    obtain ⟨a, ha⟩ := isRightInvariant_iff_exists.1 hY
    refine isRightInvariant_iff_exists.2 ⟨c • a, ?_⟩
    rw [rightInvariantField_const_smul, ha, ContMDiffSection.coe_smul]

variable {n : ℕ∞ω}

variable {I J C} in
@[simp]
theorem mem_rightInvariantSections_iff
    {Y : Cₛ^n⟮J; E', (TangentSpace J : Quiver.Total C → Type _)⟯} :
    Y ∈ rightInvariantSections I J C n ↔ IsRightInvariant I J Y :=
  Iff.rfl

/-- **Sections of the Lie algebroid are right-invariant vector fields.** For `n ≤ ∞`, the
right-invariant extension `a ↦ a^R` is a linear equivalence from the `C^n` sections of the Lie
algebroid of a Lie groupoid to the `C^n` right-invariant vector fields, with inverse the
restriction to the units. -/
def rightInvariantEquiv (hn : n ≤ ∞) :
    Cₛ^n⟮I; Fin (finrank ℝ E' - finrank ℝ E) → ℝ, fun x : C ↦ lieAlgebroidFiber I J x⟯ ≃ₗ[ℝ]
      rightInvariantSections I J C n where
  toFun a := ⟨⟨rightInvariantField a, a.contMDiff.rightInvariantField hn⟩,
    isRightInvariant_rightInvariantField a⟩
  map_add' a b := Subtype.ext <| ContMDiffSection.coe_injective <| rightInvariantField_add a b
  map_smul' c a := Subtype.ext <| ContMDiffSection.coe_injective <|
    rightInvariantField_const_smul c a
  invFun Y := ⟨restrictUnits (mem_rightInvariantSections_iff.1 Y.property).mfderiv_source,
    contMDiff_restrictUnits _ hn Y.val.contMDiff⟩
  left_inv a := ContMDiffSection.coe_injective <| restrictUnits_rightInvariantField a
  right_inv Y := Subtype.ext <| ContMDiffSection.coe_injective <|
    (mem_rightInvariantSections_iff.1 Y.property).rightInvariantField_restrictUnits

variable {C}

@[simp]
theorem coe_rightInvariantEquiv_apply (hn : n ≤ ∞)
    (a : Cₛ^n⟮I; Fin (finrank ℝ E' - finrank ℝ E) → ℝ, fun x : C ↦ lieAlgebroidFiber I J x⟯)
    (g : Quiver.Total C) :
    (rightInvariantEquiv I J C hn a : Cₛ^n⟮J; E', (TangentSpace J : Quiver.Total C → Type _)⟯) g =
      rightInvariantField a g :=
  (rfl)

@[simp]
theorem coe_rightInvariantEquiv_symm_apply (hn : n ≤ ∞) (Y : rightInvariantSections I J C n)
    (x : C) :
    ((rightInvariantEquiv I J C hn).symm Y x : TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) =
      (Y : Cₛ^n⟮J; E', (TangentSpace J : Quiver.Total C → Type _)⟯) ⟨x, x, 𝟙 x⟩ :=
  (rfl)

end IsLieGroupoid

end TauCeti
