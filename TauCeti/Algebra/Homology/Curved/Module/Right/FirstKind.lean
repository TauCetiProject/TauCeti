/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
public import TauCeti.Algebra.Homology.Curved.Module.Right.SecondKind
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso

/-!
# The triangulated derived category of the first kind

Let `(A, d)` be a DG algebra, regarded as a curved DG algebra of curvature zero. Its curved
homotopy category, the homotopy category of DG right `A`-modules, is triangulated. A module is
**acyclic** when its differential is exact, so that its ordinary cohomology vanishes. This file
shows that the acyclic modules form a thick triangulated subcategory of the homotopy category, and
that a closed morphism has acyclic cone exactly when it is a quasi-isomorphism. The Verdier quotient
by the acyclic modules is therefore the localization of the homotopy category at the
quasi-isomorphisms: the derived category `D(A)` of the first kind, with the triangulated structure
that Mathlib puts on a Verdier quotient.

Every totalization of a short exact sequence of modules is acyclic, so the absolutely acyclic
modules of the second kind are acyclic, and the localization functor to `D(A)` descends through
the absolute derived category `D_abs(A)`.

The category `TauCeti.DGRightModuleCat.DerivedCategory` is the localization of the category of DG
modules with closed degree-zero morphisms at the quasi-isomorphisms. The category of this file is
instead a localization of the homotopy category, which is what carries the triangulation; no
equivalence between the two is constructed here.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.acyclic`: the acyclic modules, as objects of the homotopy
  category of modules over a curved DG algebra of curvature zero.
* `TauCeti.CurvedDGRightModuleCat.DerivedCategory`: the Verdier quotient by the acyclic modules,
  with its localization functor `TauCeti.CurvedDGRightModuleCat.DerivedCategory.Q`.
* `TauCeti.CurvedDGRightModuleCat.AbsoluteDerivedCategory.toDerived`: the triangle functor from
  the absolute derived category.

## Main results

* `TauCeti.CurvedDGRightModuleCat.acyclic_iff_subsingleton_cohomology`: a module is acyclic
  exactly when its cohomology as a DG module vanishes.
* `TauCeti.CurvedDGRightModuleCat.acyclic_of_isZero`: contractible modules are acyclic.
* The instances `IsTriangulated` and `IsStableUnderRetracts` for
  `TauCeti.CurvedDGRightModuleCat.acyclic`; in particular acyclicity is invariant under homotopy
  equivalence.
* `TauCeti.CurvedDGRightModuleCat.acyclic_trW_dgClosedToHomotopy_map_iff`: a closed morphism
  lies in the class inverted by the Verdier quotient exactly when relative cycles are relative
  boundaries.
* `TauCeti.DGRightModuleCat.acyclic_trW_map_iff_isQuasiIso`: for a morphism of DG right modules,
  this is exactly the condition of being a quasi-isomorphism.
* `TauCeti.CurvedDGRightModuleCat.absolutelyAcyclic_le_acyclic`: absolutely acyclic modules are
  acyclic.
* `TauCeti.CurvedDGRightModuleCat.DerivedCategory.isZero_Q_obj_iff`: a module becomes zero in
  `D(A)` exactly when it is acyclic.
* `TauCeti.CurvedDGRightModuleCat.AbsoluteDerivedCategory.isZero_toDerived_obj_Q_obj_iff`: the
  comparison from `D_abs(A)` kills exactly the acyclic modules.

## References

* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) **27** (1994), 63–102,
  Sections 2–3.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.6 and Theorem 7.8(b).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The homotopy category keeps the original curved-module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsCurvedDGAlgebra 𝒜 d 0}

/-! ### Acyclic modules -/

variable (R h) in
/-- The **acyclic** modules over a curved DG algebra of curvature zero, as objects of its homotopy
category: those whose differential is exact, so that their ordinary cohomology vanishes. These
are the acyclic objects of the first kind. -/
def acyclic : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :=
  fun X ↦ Function.Exact (DGHomotopyCategory.underlying R X).differential
    (DGHomotopyCategory.underlying R X).differential

/-- A module is acyclic exactly when its differential is exact. -/
@[simp]
theorem acyclic_iff_exact (M : CurvedDGRightModuleCat.{u, u, u} h) :
    acyclic R h (DGHomotopyCategory.of R M) ↔
      Function.Exact M.differential M.differential :=
  Iff.rfl

/-- A module is acyclic exactly when every cycle is a boundary. -/
theorem acyclic_iff_forall_exists (M : CurvedDGRightModuleCat.{u, u, u} h) :
    acyclic R h (DGHomotopyCategory.of R M) ↔
      ∀ x : M, M.differential x = 0 → ∃ y, M.differential y = x := by
  rw [acyclic_iff_exact]
  refine ⟨fun hM x hx ↦ (hM x).1 hx, fun hM x ↦ ⟨hM x, ?_⟩⟩
  rintro ⟨y, rfl⟩
  exact M.toDG.isDGRightModule.sq_zero y

/-- In an acyclic module, a homogeneous cycle of degree `p` is the boundary of a homogeneous
element of degree `p - 1`. -/
theorem exists_mem_grading_differential_eq_of_acyclic {M : CurvedDGRightModuleCat.{u, u, u} h}
    (hM : acyclic R h (DGHomotopyCategory.of R M)) {p : ℤ} {x : M} (hx : x ∈ M.grading p)
    (hdx : M.differential x = 0) : ∃ y ∈ M.grading (p - 1), M.differential y = x := by
  obtain ⟨y, rfl⟩ := (acyclic_iff_forall_exists M).1 hM x hdx
  refine ⟨DirectSum.decompose M.grading y (p - 1), SetLike.coe_mem _, ?_⟩
  rw [M.isCurvedDGRightModule.map_decompose, sub_add_cancel, DirectSum.decompose_of_mem_same _ hx]

/-- A module is acyclic exactly when its cohomology, as a DG right module, vanishes. -/
theorem acyclic_iff_subsingleton_cohomology (M : CurvedDGRightModuleCat.{u, u, u} h) :
    acyclic R h (DGHomotopyCategory.of R M) ↔
      Subsingleton M.toDG.isDGRightModule.Cohomology :=
  M.toDG.isDGRightModule.subsingleton_cohomology_iff_exact.symm

/-- A contractible module is acyclic: a contraction `k` writes every cycle `x` as the boundary
`d (k x)`. -/
theorem acyclic_of_isZero {X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)}
    (hX : IsZero X) : acyclic R h X := by
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
  obtain ⟨k, hk⟩ := (isZero_homotopy_iff_exists_contraction M).mp hX
  refine (acyclic_iff_forall_exists M).mpr fun x hx ↦ ⟨k.val x, ?_⟩
  simpa only [hx, map_zero, add_zero] using hk x

/-- Acyclicity passes to homotopy retracts: if `r ∘ i` is homotopic to the identity of `N` and
`M` is acyclic, then so is `N`. -/
instance : (acyclic R h).IsStableUnderRetracts where
  of_retract {Y X} e hX := by
    obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R Y
    obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
    obtain ⟨i, hi⟩ := (dgClosedToHomotopy R).map_surjective e.i
    obtain ⟨r, hr⟩ := (dgClosedToHomotopy R).map_surjective e.r
    have hri : (dgClosedToHomotopy R).map (i ≫ r) = (dgClosedToHomotopy R).map
        (𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hi, hr]
      exact e.retract
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_exists_homotopy _ _).mp hri
    refine (acyclic_iff_forall_exists N).mpr fun y hy ↦ ?_
    -- The image `i y` is a cycle of `M`, hence a boundary `d x`.
    obtain ⟨x, hx⟩ := (acyclic_iff_forall_exists M).mp hX (closedHom i y) (by
      rw [differential_closedHom, hy, map_zero])
    -- Then `y = r (i y) - d (k y) = d (r x - k y)`.
    refine ⟨closedHom r x - k.val y, ?_⟩
    have hy' := hk y
    rw [closedHom_comp, closedHom_id, LinearMap.comp_apply, LinearMap.id_apply, hy, map_zero,
      add_zero, ← hx, ← differential_closedHom] at hy'
    rw [map_sub, ← hy']
    abel

/-- The shift of an acyclic module is acyclic: its differential differs by the sign `(-1)ⁿ`. -/
instance : (acyclic R h).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX ↦ by
    obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R X
    rw [ObjectProperty.prop_shift_iff, shift_of, acyclic_iff_forall_exists]
    intro x hx
    rw [shift_differential_apply, smul_eq_zero_iff_eq] at hx
    obtain ⟨y, hy⟩ := (acyclic_iff_forall_exists M).mp hX x hx
    refine ⟨n.negOnePow • y, ?_⟩
    rw [shift_differential_apply, map_zsmul_unit, smul_smul, Int.units_mul_self, one_smul, hy]⟩

/-- If a closed morphism has acyclic source and acyclic cone, then its target is acyclic. -/
private theorem acyclic_target_of_acyclic_cone {M N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    (hM : acyclic R h (DGHomotopyCategory.of R M))
    (hf : acyclic R h (DGHomotopyCategory.of R (cone f))) :
    acyclic R h (DGHomotopyCategory.of R N) := by
  refine (acyclic_iff_forall_exists N).mpr fun y hy ↦ ?_
  -- The element `(0, y)` is a cycle of the cone, so `y = f a + d b` with `d a = 0`.
  obtain ⟨⟨a, b⟩, hab⟩ := (acyclic_iff_forall_exists (cone f)).mp hf ((0 : M), y) (by
    rw [cone_differential_apply]
    exact Prod.ext (neg_eq_zero.mpr (map_zero _)) (by simp [hy]))
  rw [cone_differential_apply, Prod.mk.injEq, neg_eq_zero] at hab
  -- Then `a = d a'`, and `y = d (f a' + b)`.
  obtain ⟨a', ha'⟩ := (acyclic_iff_forall_exists M).mp hM a hab.1
  refine ⟨closedHom f a' + b, ?_⟩
  rw [map_add, differential_closedHom, ha', hab.2]

/-- The acyclic modules form a triangulated subcategory of the homotopy category. -/
instance : (acyclic R h).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, acyclic_of_isZero (isZero_zero _)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    obtain ⟨M, N, f, ⟨e⟩⟩ := (mem_distTriang_iff_nonempty_iso_coneTriangle T).mp hT
    exact (acyclic R h).prop_of_iso ((Triangle.π₂.mapIso e).symm)
      (acyclic_target_of_acyclic_cone f
        ((acyclic R h).prop_of_iso (Triangle.π₁.mapIso e) h₁)
        ((acyclic R h).prop_of_iso (Triangle.π₃.mapIso e) h₃))

/-! ### Quasi-isomorphisms -/

/-- **Weak equivalences of the first kind.** A closed morphism `f : M ⟶ N` lies in the class of
morphisms with acyclic cone, which the Verdier quotient by the acyclic modules inverts, exactly
when every relative cycle is a relative boundary: whenever `d x = 0` and `f x = d y`, there are
`u` and `v` with `d u = x` and `f u + d v = y`. -/
theorem acyclic_trW_dgClosedToHomotopy_map_iff {M N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) :
    (acyclic R h).trW ((dgClosedToHomotopy R).map f) ↔
      ∀ x y, M.differential x = 0 → closedHom f x = N.differential y →
        ∃ u v, M.differential u = x ∧ closedHom f u + N.differential v = y := by
  -- The cone differential is the linear mapping cone of `f`.
  have hd : (cone f).differential = LinearMap.mappingCone M.differential N.differential
      ((closedHom f).restrictScalars R) := LinearMap.ext fun x ↦ by
    rw [cone_differential_apply, LinearMap.mappingCone_apply, LinearMap.restrictScalars_apply]
  rw [trW_dgClosedToHomotopy_map_iff, acyclic_iff_forall_exists, hd]
  -- The left side unfolds `ker ≤ range`; `closedHom f` and its restriction of scalars agree.
  exact LinearMap.ker_le_range_mappingCone_iff_forall_exists _

variable (R h) in
/-- Totalizations of short exact sequences of modules are acyclic. -/
theorem totalizations_le_acyclic : totalizations R h ≤ acyclic R h :=
  (totalizations_le_iff _).mpr fun S hS ↦ totalization_differential_exact S hS

variable (R h) in
/-- **Absolutely acyclic modules are acyclic.** Totalizations of short exact sequences have
exact differential, and the absolutely acyclic class is the smallest thick triangulated
subcategory containing them. -/
theorem absolutelyAcyclic_le_acyclic : absolutelyAcyclic R h ≤ acyclic R h :=
  absolutelyAcyclic_le_iff.mpr (totalizations_le_acyclic R h)

/-! ### The derived category -/

variable (R h) in
/-- The **derived category** of a curved DG algebra of curvature zero, that is, of a DG algebra:
the Verdier quotient of the homotopy category of right modules by the acyclic modules. By
`TauCeti.DGRightModuleCat.acyclic_trW_map_iff_isQuasiIso` its weak equivalences are the
quasi-isomorphisms; `acyclic_trW_dgClosedToHomotopy_map_iff` describes them as the closed morphisms
whose relative cycles are relative boundaries. -/
abbrev DerivedCategory := (acyclic R h).trW.Localization

namespace DerivedCategory

variable (R h) in
/-- The localization functor from the homotopy category to the derived category. -/
noncomputable abbrev Q :
    DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h) ⥤ DerivedCategory R h :=
  (acyclic R h).trW.Q

/-- A module becomes zero in the derived category if and only if it is acyclic. -/
theorem isZero_Q_obj_iff (X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :
    IsZero ((Q R h).obj X) ↔ acyclic R h X :=
  ObjectProperty.TrWLocalization.isZero_obj_iff _ _ X

end DerivedCategory

namespace AbsoluteDerivedCategory

variable (R h)

/-- The comparison from the absolute derived category to the derived category of the first kind,
induced by the inclusion of the absolutely acyclic modules into the acyclic modules. -/
noncomputable def toDerived : AbsoluteDerivedCategory R h ⥤ DerivedCategory R h :=
  (ObjectProperty.trWLocalizerMorphismOfLE (absolutelyAcyclic_le_acyclic R h)).localizedFunctor
    (Q R h) (DerivedCategory.Q R h)

/-- The comparison to the derived category commutes coherently with all integral shifts. -/
noncomputable instance : (toDerived R h).CommShift ℤ :=
  inferInstanceAs (((ObjectProperty.trWLocalizerMorphismOfLE
    (absolutelyAcyclic_le_acyclic R h)).localizedFunctor (Q R h)
      (DerivedCategory.Q R h)).CommShift ℤ)

/-- The comparison to the derived category preserves distinguished triangles. -/
instance : (toDerived R h).IsTriangulated :=
  LocalizerMorphism.isTriangulated_localizedFunctor _ (Q R h) (DerivedCategory.Q R h)

/-- Localizing absolutely and then comparing with the derived category agrees naturally with
localizing directly at the acyclic modules. -/
noncomputable def toDerivedFactors : Q R h ⋙ toDerived R h ≅ DerivedCategory.Q R h :=
  ObjectProperty.trWLocalizerMorphismOfLEFac (absolutelyAcyclic_le_acyclic R h) (Q R h)
    (DerivedCategory.Q R h)

/-- The comparison functor to the derived category is an equivalence if and only if every
acyclic module is absolutely acyclic. -/
theorem isEquivalence_toDerived_iff :
    (toDerived R h).IsEquivalence ↔ absolutelyAcyclic R h = acyclic R h :=
  _root_.TauCeti.isEquivalence_localizedFunctor_trWLocalizerMorphismOfLE_iff
    (absolutelyAcyclic_le_acyclic R h) (Q R h) (DerivedCategory.Q R h)

variable {R h}

/-- On objects represented in the curved homotopy category, the kernel of the comparison to the
derived category consists exactly of the acyclic objects. -/
@[simp] theorem isZero_toDerived_obj_Q_obj_iff
    (X : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)) :
    IsZero ((toDerived R h).obj ((Q R h).obj X)) ↔ acyclic R h X :=
  ObjectProperty.isZero_localizedFunctor_trWLocalizerMorphismOfLE_obj_iff _ _ _ X

end AbsoluteDerivedCategory

end TauCeti.CurvedDGRightModuleCat

namespace TauCeti.DGRightModuleCat

universe u

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-- **Quasi-isomorphisms are the weak equivalences of the derived category.** A morphism of DG
right modules is a quasi-isomorphism exactly when its class in the homotopy category has acyclic
cone, that is, lies in the class of morphisms inverted by the Verdier quotient by the acyclic
modules. -/
theorem acyclic_trW_map_iff_isQuasiIso {M N : DGRightModuleCat.{u, u, u} h}
    (f : M ⟶ N) :
    (CurvedDGRightModuleCat.acyclic R h.isCurvedDGAlgebra_zero).trW
        ((dgClosedToHomotopy R).map (closedToCurvedFunctor.map f)) ↔ IsQuasiIso f := by
  rw [CurvedDGRightModuleCat.acyclic_trW_dgClosedToHomotopy_map_iff,
    closedHom_closedToCurvedFunctor_map, IsQuasiIso, DGRightModuleHom.isQuasiIso_iff_forall_exists]
  -- `M.toCurved` keeps the carrier and the differential of `M`, so both conditions are the same.
  rfl

end TauCeti.DGRightModuleCat
