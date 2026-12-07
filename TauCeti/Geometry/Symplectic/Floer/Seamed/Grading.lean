/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Seamed.ConleyZehnder

/-!
# The Conley–Zehnder index on the reference-cylinder cover of seamed paths

Let `φ` be a diffeomorphism of a manifold `M` preserving a nondegenerate two-form `σ`, and `C` the
path component of a reference `φ⁻¹`-seamed path `γ₀`. The generators of the Floer complex of `φ`
are the points of the **reference-cylinder cover** of `C`
(`TauCeti.Floer.ReferenceCylinderCover γ₀ Iω Ic`), the cover attached to the joint kernel of two
transgressions `Iω : H₂(Y_φ; ℤ) → ℝ` and `Ic : H₂(Y_φ; ℤ) → ℤ` on the tori swept out by loops of
seamed paths. Its fibres are torsors under the period group `Γ ⊆ ℝ × ℤ`, the image of the two
transgressions. This file grades those generators by the Conley–Zehnder index.

The index through a smooth reference cylinder `u` from `γ` to `γ₀`
(`TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex`) is already a function on the
universal cover of `C` (`IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex`), raised by
twice the Chern transgression `ψ_c` under each deck transformation. It descends to the fibre over
`γ` of the reference-cylinder cover
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex`): given one
reference cylinder `u`, a point `e` gets the index through `u` plus twice the second coordinate of
the class of `Γ` by which `e` differs from the point of `u`. At the point of `u` itself it is the
index through `u` (`referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover_self`).
Translating a point by a class `g` of `Γ` raises its index by `2 g.2`
(`IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_vadd`), with no hypothesis on
`Ic`.

When `Ic` reads the Chern transgression on the swept tori, that is `Ic` of the torus class of every
loop of seamed paths at `γ₀` is its Chern transgression, and the seam map is `D = dφ⁻¹`:

* the index at the point of every reference cylinder `u'` is the index through `u'`
  (`IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover`),
  so it does not depend on `u`
  (`referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex`);
* it is the descent of the index on the universal cover: at the image of a point of the universal
  cover it is the index there
  (`IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_fiberMk`). The second of
  these needs no hypothesis on `D`.

The hypothesis on `Ic` is a compatibility between two transgressions. The Chern transgression is
defined on loops of seamed paths, through the clutching number of the vertical tangent bundle on the
torus a loop sweeps out; that a homomorphism `Ic` on `H₂(Y_φ; ℤ)` with this property exists is the
statement that this number depends only on the homology class of the torus, which is not proved
here.

Two points of a fibre differ by a class `g ∈ Γ`; their actions differ by the area `g.1`
(`IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd`) and their indices by `2 g.2`. So
when `Iω` is the area transgression, a point of a fibre is determined by its action and its index
(`eq_iff_referenceCylinderCoverAction_eq_and_referenceCylinderCoverConleyZehnderIndex_eq`),
as the joint kernel defining the cover requires.

**The grading.** The grading of a point of the cover
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading`) is the nearest integer to its index,
which is the index itself at a nondegenerate seamed orbit
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq`). Translating by `g ∈ Γ` raises it by
`2 g.2`. So for a fixed reference cylinder `u` the grading on the fibre over `γ` is well defined
modulo the subgroup `2 I_c(Γ) ⊆ ℤ` of index shifts (`TauCeti.Floer.seamedIndexPeriodGroup`): its
residue in `ℤ ⧸ 2 I_c(Γ)` is the same at every point of the fibre
(`IsSmoothReferenceCylinder.mk_referenceCylinderCoverGrading_eq`). For an arbitrary `Ic` this
residue may depend on `u`. When `Ic` reads the Chern transgression on the swept tori and
`D = dφ⁻¹`, the grading does not depend on `u`
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading`), so the
residue is a residue grading of the generator `γ` itself, modulo the nonnegative generator of
`2 I_c(Γ)`. When `Ic` vanishes on `Γ` the subgroup is trivial
(`TauCeti.Floer.seamedIndexPeriodGroup_eq_bot_iff`), and for a fixed `u` the grading is an integer
grading, the same at every point of a fibre
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading_iff`).

## Main definitions

* `TauCeti.Floer.seamedIndexPeriodGroup`: the subgroup `2 I_c(Γ)` of index shifts.
* `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex`: the
  Conley–Zehnder index on a fibre of the reference-cylinder cover.
* `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverGrading`: the grading of a point
  of the reference-cylinder cover.

## Main results

* `IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_vadd`: the recapping law
  `CZ(g +ᵥ e) = CZ(e) + 2 g.2`.
* `IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover`:
  the index at the point of a reference cylinder is the index through it.
* `referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex`:
  the index does not depend on the reference cylinder used to define it.
* `IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_fiberMk`: it is the descent
  of the index on the universal cover.
* `eq_iff_referenceCylinderCoverAction_eq_and_referenceCylinderCoverConleyZehnderIndex_eq`:
  a point of a fibre is determined by its action and its index.
* `IsSmoothReferenceCylinder.exists_int_referenceCylinderCoverConleyZehnderIndex_eq`,
  `IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq`: at a nondegenerate seamed orbit the
  index is an integer, the grading.
* `IsSmoothReferenceCylinder.referenceCylinderCoverGrading_vadd`,
  `IsSmoothReferenceCylinder.mk_referenceCylinderCoverGrading_eq`: the recapping law of the grading
  and its residue modulo `2 I_c(Γ)` on a fibre, for a fixed reference cylinder.
* `IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading`: the
  grading does not depend on the reference cylinder used to define it.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. **3** (2005), 221–311, §3.1 (the covers of the space of sections of the
  mapping torus and their grading).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index and its change under
  recapping).
-/

public section

noncomputable section

open Set Function Module AlgebraicTopology TauCeti.UniversalCover TauCeti.SmoothTwoForm
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

/-! ### The index shifts of the period group -/

section IndexPeriodGroup

variable {F : Type} [TopologicalSpace F] {φ : F ≃ₜ F} (γ₀ : SeamedPath φ)
  (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℤ)

/-- **The index shifts of the period group**, the subgroup `2 I_c(Γ) ⊆ ℤ` of twice the second
coordinates of the classes of the period group `Γ` of the path component of `γ₀`. Translating a
point of the reference-cylinder cover by a class `g ∈ Γ` shifts its Conley–Zehnder index by `2 g.2`
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_vadd`), so on a
fibre the grading defined through one reference cylinder is well defined modulo this subgroup. -/
def seamedIndexPeriodGroup : AddSubgroup ℤ :=
  (seamedPeriodGroup γ₀ Iω Ic).map (2 • AddMonoidHom.snd ℝ ℤ)

variable {γ₀ Iω Ic} in
/-- An integer is an index shift of the period group exactly when it is twice the second
coordinate of a class of the period group. -/
theorem mem_seamedIndexPeriodGroup_iff {k : ℤ} :
    k ∈ seamedIndexPeriodGroup γ₀ Iω Ic ↔ ∃ g ∈ seamedPeriodGroup γ₀ Iω Ic, 2 * g.2 = k := by
  simp [seamedIndexPeriodGroup, two_mul]

/-- **The index shifts are trivial exactly when `Ic` vanishes on the period group**, the case of
an integer grading. -/
theorem seamedIndexPeriodGroup_eq_bot_iff :
    seamedIndexPeriodGroup γ₀ Iω Ic = ⊥ ↔ ∀ g ∈ seamedPeriodGroup γ₀ Iω Ic, g.2 = 0 := by
  simp only [AddSubgroup.eq_bot_iff_forall, mem_seamedIndexPeriodGroup_iff]
  refine ⟨fun h g hg ↦ ?_, ?_⟩
  · simpa using h _ ⟨g, hg, rfl⟩
  · rintro h k ⟨g, hg, rfl⟩
    rw [h g hg, mul_zero]

end IndexPeriodGroup

namespace IsSmoothReferenceCylinder

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The index on a fibre of the reference-cylinder cover -/

section Index

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

include h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ in
/-- **The Conley–Zehnder index on the fibre over `γ` of the reference-cylinder cover.** Given one
reference cylinder `u` from `γ` to `γ₀`, a point `e` of the fibre over `γ` gets the index of `Φ`
through `u` plus twice the second coordinate of the class of the period group by which `e` differs
from the point of `u`. When `Ic` reads the Chern transgression on the swept tori and `D = dφ⁻¹`,
it is the index of `Φ` through `u'` at the point of every reference cylinder `u'`
(`IsSmoothReferenceCylinder.referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover`),
and it does not depend on `u`. -/
def referenceCylinderCoverConleyZehnderIndex
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
    2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2

/-- The defining formula of the index on a fibre of the reference-cylinder cover. -/
theorem referenceCylinderCoverConleyZehnderIndex_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
        2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 :=
  (rfl)

/-- The index at the point of the reference cylinder `u` used to define it is the index of `Φ`
through `u`. -/
@[simp]
theorem referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover_self
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu.toReferenceCylinderCover Iω Ic) =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  rw [referenceCylinderCoverConleyZehnderIndex_def, vsub_self]
  simp

/-- **The recapping law on the reference-cylinder cover.** Translating a point of a fibre by a
class `g` of the period group raises its index by `2 g.2`, twice the second transgression of
`g`. -/
@[simp]
theorem referenceCylinderCoverConleyZehnderIndex_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic (g +ᵥ e) =
      hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e +
        2 * (g : ℝ × ℤ).2 := by
  rw [referenceCylinderCoverConleyZehnderIndex_def, referenceCylinderCoverConleyZehnderIndex_def,
    vadd_vsub_assoc, AddSubgroup.coe_add, Prod.snd_add]
  push_cast
  ring

/-- **Two points of a fibre differ by a class of the period group**: their indices differ by twice
its second coordinate. -/
theorem referenceCylinderCoverConleyZehnderIndex_sub_referenceCylinderCoverConleyZehnderIndex
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' -
        hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      2 * ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 := by
  conv_lhs => rw [← vsub_vadd e' e, referenceCylinderCoverConleyZehnderIndex_vadd]
  ring

/-- Two points of a fibre have the same index exactly when the class of the period group by which
they differ has second coordinate zero. -/
theorem referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex_iff
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    {e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}} :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' =
        hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e ↔
      ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 = 0 := by
  rw [← sub_eq_zero,
    referenceCylinderCoverConleyZehnderIndex_sub_referenceCylinderCoverConleyZehnderIndex]
  simp

/-- **The index on the reference-cylinder cover at a nondegenerate seamed orbit is an integer.**
If `Φ` starts at the identity and `Φ(1)` agrees with the seam map `D (γ 0)` on no nonzero vector,
as the linearized flow along a nondegenerate seamed orbit does, the index of every point of the
fibre over `γ` is an integer. -/
theorem exists_int_referenceCylinderCoverConleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    ∃ k : ℤ, hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e = k := by
  obtain ⟨k, hk⟩ := hu.exists_int_conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hΦ₀ hΦ₁
  exact ⟨k + 2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) :
    ℝ × ℤ).2, by rw [referenceCylinderCoverConleyZehnderIndex_def, hk]; push_cast; ring⟩

/-! ### The grading -/

/-- **The grading of a point of the reference-cylinder cover**: the nearest integer to its
Conley–Zehnder index, which is the index itself at a nondegenerate seamed orbit
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq`). -/
def referenceCylinderCoverGrading (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℤ :=
  round (hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e)

/-- The defining formula of the grading of a point of the reference-cylinder cover. -/
theorem referenceCylinderCoverGrading_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      round (hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e) :=
  (rfl)

/-- The grading at the point of the reference cylinder `u` used to define it is the nearest
integer to the index of `Φ` through `u`. -/
@[simp]
theorem referenceCylinderCoverGrading_toReferenceCylinderCover_self
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu.toReferenceCylinderCover Iω Ic) =
      round (hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ) := by
  rw [referenceCylinderCoverGrading_def,
    referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover_self]

/-- At a nondegenerate seamed orbit the grading of a point of the reference-cylinder cover is its
Conley–Zehnder index. -/
theorem referenceCylinderCoverGrading_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    (hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e : ℝ) =
      hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  obtain ⟨k, hk⟩ :=
    hu.exists_int_referenceCylinderCoverConleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic hΦ₀
      hΦ₁ e
  rw [referenceCylinderCoverGrading_def, hk, round_intCast]

/-- **The recapping law of the grading.** Translating a point of a fibre by a class `g` of the
period group raises its grading by `2 g.2`. -/
@[simp]
theorem referenceCylinderCoverGrading_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic (g +ᵥ e) =
      hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e + 2 * (g : ℝ × ℤ).2 := by
  rw [referenceCylinderCoverGrading_def, referenceCylinderCoverGrading_def,
    referenceCylinderCoverConleyZehnderIndex_vadd, ← round_add_intCast, Int.cast_mul,
    Int.cast_ofNat]

/-- **Two points of a fibre have the same grading exactly when the class of the period group by
which they differ has second coordinate zero.** In particular, when `Ic` vanishes on the period
group the grading is the same at every point of a fibre. -/
theorem referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading_iff
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    {e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}} :
    hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' =
        hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e ↔
      ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 = 0 := by
  conv_lhs => rw [← vsub_vadd e' e, referenceCylinderCoverGrading_vadd]
  omega

/-- **The residue grading on a fibre.** For a fixed reference cylinder `u`, the gradings of the
points of the fibre over `γ` of the reference-cylinder cover agree modulo the index shifts
`2 I_c(Γ)` of the period group, so they have a common residue in `ℤ ⧸ 2 I_c(Γ)`. That residue does
not depend on `u`, and so is a grading of the generator `γ` itself, when `Ic` reads the Chern
transgression on the swept tori and `D = dφ⁻¹`
(`IsSmoothReferenceCylinder.referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading`). -/
theorem mk_referenceCylinderCoverGrading_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    (hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' :
        ℤ ⧸ seamedIndexPeriodGroup γ₀ Iω Ic) =
      hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  rw [QuotientAddGroup.eq_iff_sub_mem, ← vsub_vadd e' e, referenceCylinderCoverGrading_vadd,
    add_sub_cancel_left, mem_seamedIndexPeriodGroup_iff]
  exact ⟨_, (e' -ᵥ e).property, rfl⟩

end Index

/-! ### The descent of the index from the universal cover -/

section Chern

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ}
  {Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  (hIc : ∀ a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀),
    Ic (seamedTorusClassHom γ₀ (Additive.ofMul a)) =
      seamedChernTransgression hσ h G γ₀
        (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup a)))

omit [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)] in
include hIc in
/-- When `Ic` reads the Chern transgression on the swept tori, the second coordinate of the period
class of a loop of seamed paths is its Chern transgression. -/
private theorem snd_seamedPeriodClass
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    ((seamedPeriodClass γ₀ Iω Ic
        (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)) : ℝ × ℤ)).2 =
      seamedChernTransgression hσ h G γ₀ (Additive.ofMul g) := by
  rw [coe_seamedPeriodClass, seamedPeriodHom_eq_comp]
  exact (hIc _).trans (by rw [MulEquiv.apply_symm_apply])

include hσ G hIc in
/-- **The index on the reference-cylinder cover at the point of a reference cylinder** is the index
of `Φ` through that cylinder, when `Ic` reads the Chern transgression on the swept tori and
`D = dφ⁻¹`. -/
theorem referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu'.toReferenceCylinderCover Iω Ic) =
      hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  rw [referenceCylinderCoverConleyZehnderIndex_def,
    toReferenceCylinderCover_vsub_toReferenceCylinderCover, snd_seamedPeriodClass hσ h G hIc,
    conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hDφ
      hu hu']

include hσ G hIc in
/-- **The index on the reference-cylinder cover does not depend on the reference cylinder** used to
define it, when `Ic` reads the Chern transgression on the swept tori and `D = dφ⁻¹`. -/
theorem referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic =
      hu'.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic := by
  funext e
  conv_lhs => rw [← vsub_vadd e (hu'.toReferenceCylinderCover Iω Ic),
    referenceCylinderCoverConleyZehnderIndex_vadd,
    referenceCylinderCoverConleyZehnderIndex_toReferenceCylinderCover hσ h G hD hDσ hφ₀ hφ₀₁ hΦ
      hΦσ hIc hDφ hu hu']
  rw [referenceCylinderCoverConleyZehnderIndex_def]

include hσ G hIc in
/-- **The grading of a point of the reference-cylinder cover does not depend on the reference
cylinder** used to define it, when `Ic` reads the Chern transgression on the swept tori and
`D = dφ⁻¹`. So neither does its residue modulo `2 I_c(Γ)`
(`IsSmoothReferenceCylinder.mk_referenceCylinderCoverGrading_eq`), a grading of the generator `γ`
itself. -/
theorem referenceCylinderCoverGrading_eq_referenceCylinderCoverGrading
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic =
      hu'.referenceCylinderCoverGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic := by
  funext e
  rw [referenceCylinderCoverGrading_def, referenceCylinderCoverGrading_def,
    referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex hσ h G hD
      hDσ hφ₀ hφ₀₁ hΦ hΦσ hIc hDφ hu hu']

include hIc in
/-- **The index on the reference-cylinder cover is the descent of the index on the universal
cover**: at the image of a point `e` of the fibre of the universal cover it is the index at `e`,
when `Ic` reads the Chern transgression on the swept tori. -/
theorem referenceCylinderCoverConleyZehnderIndex_fiberMk
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (ReferenceCylinderCover.fiberMk γ₀ Iω Ic e) =
      hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (proj_eq_iff_mem_orbit.mp
    ((Set.mem_singleton_iff.mp (Set.mem_preimage.mp e.property)).trans
      hu.proj_toUniversalCover.symm))
  rw [referenceCylinderCoverConleyZehnderIndex_def, universalCoverConleyZehnderIndex_def,
    toReferenceCylinderCover_eq_fiberMk,
    ReferenceCylinderCover.fiberMk_vsub_fiberMk_of_eq_smul γ₀
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)
      (by rw [MulEquiv.apply_symm_apply]; exact hg.symm),
    snd_seamedPeriodClass hσ h G hIc, ← hg, fiberShift_smul_self]

end Chern

/-! ### Separation of the points of a fibre by the action and the index -/

section Action

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed) (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **A point of a fibre of the reference-cylinder cover is determined by its action and its
Conley–Zehnder index.** For the area transgression and any `Ic`, two points of the fibre over `γ`
differ by a class `g` of the period group, which lowers the action by `g.1` and raises the index by
`2 g.2`; so they are equal exactly when they have the same action, for any Hamiltonian `Ham`, and
the same index. -/
theorem eq_iff_referenceCylinderCoverAction_eq_and_referenceCylinderCoverConleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    {e' e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}} :
    e' = e ↔ hu.referenceCylinderCoverAction hσ hσc Ic Ham e' =
        hu.referenceCylinderCoverAction hσ hσc Ic Ham e ∧
      hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
          (SmoothMappingTorus.areaTransgression hσ hσc) Ic e' =
        hu.referenceCylinderCoverConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
          (SmoothMappingTorus.areaTransgression hσ hσc) Ic e := by
  refine ⟨fun he ↦ he ▸ ⟨rfl, rfl⟩, fun ⟨hA, hCZ⟩ ↦ ?_⟩
  rw [referenceCylinderCoverConleyZehnderIndex_eq_referenceCylinderCoverConleyZehnderIndex_iff]
    at hCZ
  rw [← vsub_vadd e' e, referenceCylinderCoverAction_vadd, sub_eq_self] at hA
  rw [← vsub_eq_zero_iff_eq]
  exact Subtype.ext (Prod.ext hA hCZ)

end Action

end IsSmoothReferenceCylinder

end TauCeti.Floer
