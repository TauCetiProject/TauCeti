/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.RingTheory.IsTensorProduct.Pushout

/-!
# Graded rings of sections under base change

Let `f : Y ⟶ X` be a morphism of schemes and `A = ⨁ₙ Aₙ` a graded quasicoherent algebra on `X`,
with pullback `f^* A = ⨁ₙ f^* Aₙ` (`GradedQuasicoherentAlgebra.pullback`). For an open `U` of `X`
and an open `V ≤ f⁻¹ U` of `Y`, pulling back sections degree by degree and restricting them to `V`
is a homomorphism of graded rings

`⨁ n, Γ(Aₙ, U) → ⨁ n, Γ(f^* Aₙ, V)`

over `f.appLE U V : Γ(X, U) → Γ(Y, V)` (`GradedQuasicoherentAlgebra.pullbackGradedSections`),
compatible with restriction on both sides. When `U` and `V` are affine, it exhibits the graded
ring of sections of `f^* A` as the base change of that of `A`: the square of commutative rings

```
Γ(X, U) ──→ ⨁ n, Γ(Aₙ, U)
   │               │
   ↓               ↓
Γ(Y, V) ──→ ⨁ n, Γ(f^* Aₙ, V)
```

is a pushout (`GradedQuasicoherentAlgebra.isPushout_pullbackGradedSections`), even when `f⁻¹ U`
is not affine. In each degree this is base change of the sections of a quasicoherent module
(`Scheme.Hom.isBaseChange_pullbackSectionsLE`), and base change commutes with direct sums.
Multiplicativity comes from the compatibility of pullback of sections with the tensor comparison
of pullback (`Scheme.Hom.δ_app_pullbackSections_μ`).

So the affine graded charts of `A` are compatible with arbitrary base change, in the same way as
they are with restriction to smaller affine opens
(`CategoryTheory.CommMon.isPushout_restrictGradedSections`). Since `f⁻¹ U` is covered by affine
opens `V`, these squares are the charts of the base change of relative spectra and relative
`Proj` of graded quasicoherent algebras. As consequences, base change preserves finite generation
of the graded ring of sections over the ring of regular functions, and generation in degree one.

## Main statements

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackGradedSections`: pullback of
  sections to an open `V ≤ f⁻¹ U`, as a ring homomorphism between graded rings of sections, with
  `pullbackGradedSections_of`, `pullbackGradedSections_apply`,
  `pullbackGradedSections_algebraMap` and compatibility with restriction
  `restrictGradedSections_comp_pullbackGradedSections` and
  `pullbackGradedSections_comp_restrictGradedSections`, and naturality in the graded algebra
  `gradedSectionsMap_pullback_map_pullbackGradedSections`; its graded form is
  `pullbackGradedSectionsGradedHom`, compatible with the comparison of iterated pullbacks around
  a commutative square
  `gradedSectionsGradedHom_pullbackCompIsoOfCommSq_comp_pullbackGradedSectionsGradedHom`.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isPushout_pullbackGradedSections`: for
  affine `U` and `V`, the square above is a pushout of commutative rings.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isBaseChange_pullbackGradedSections`:
  the same statement as a base change of `Γ(X, U)`-modules, for the `Γ(X, U)`-algebra structure
  `algebraPullbackGradedSections` on `⨁ n, Γ(f^* Aₙ, V)`.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.finiteType_gradedSections_pullback` and
  `adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback`: finite generation and
  generation in degree one pass to `f^* A`.

## References

* [The Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9) (pullback of
  quasicoherent sheaves on affine schemes) and
  [Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NS).
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2.
-/

public section

open CategoryTheory MonoidalCategory DirectSum AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X)

/-- The identification of the degree-`n` component of `f^* A` with the pullback of the
degree-`n` component of `A`, as a morphism. -/
private abbrev pullbackComponentHom (n : ℕ) :
    (Scheme.Modules.pullback f).obj (A.obj.X n) ⟶ ((pullback f).obj A).obj.X n :=
  eqToHom (pullback_obj_obj_X f A n).symm

/-- The identifications of the components of `f^* A` cancel in pairs. -/
private lemma pullbackComponentHom_tensorHom_eqToHom (i j : ℕ) :
    (pullbackComponentHom f A i ⊗ₘ pullbackComponentHom f A j) ≫
        (eqToHom (pullback_obj_obj_X f A i) ⊗ₘ eqToHom (pullback_obj_obj_X f A j)) = 𝟙 _ := by
  rw [tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl,
    id_tensorHom_id]

variable (U : X.Opens)

/-- Pulling back sections of the degree-`n` component of `A` to sections of the degree-`n`
component of `f^* A`, semilinearly over `f^♯ : Γ(X, U) → Γ(Y, f⁻¹ U)`. -/
private def pullbackSectionsDegree (n : ℕ) :
    Γ(A.obj.X n, U) →ₛₗ[(f.app U).hom] Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U)).map (pullbackComponentHom f A n)).hom.comp
    (f.pullbackSections (A.obj.X n) U)

/-- Pullback of sections preserves the homogeneous multiplication. -/
private lemma pullbackSectionsDegree_gMul {i j : ℕ} (x : Γ(A.obj.X i, U))
    (y : Γ(A.obj.X j, U)) :
    pullbackSectionsDegree f A U (i + j)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(A.obj.X n, U)) x y) =
      GradedMonoid.GMul.mul (A := fun n ↦ Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U))
        (pullbackSectionsDegree f A U i x) (pullbackSectionsDegree f A U j y) := by
  set δ := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)
  set z := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y)
  set w := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U)) _ _
    (f.pullbackSections (A.obj.X i) U x ⊗ₜ f.pullbackSections (A.obj.X j) U y)
  -- The tensor comparison of pullback sends the pullback of `x ⊗ y` to `w`, so its inverse sends
  -- `w` back to the pullback of `x ⊗ y`.
  have hδ := congr($(IsIso.hom_inv_id δ).app (f ⁻¹ᵁ U)
    (f.pullbackSections (A.obj.X i ⊗ A.obj.X j) U z))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hδ
  -- The tensor map of sections commutes with the identifications of the components.
  have hn := congr($(Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U))
    (pullbackComponentHom f A i) (pullbackComponentHom f A j))
      (f.pullbackSections (A.obj.X i) U x ⊗ₜ f.pullbackSections (A.obj.X j) U y))
  simp only [ConcreteCategory.comp_apply] at hn
  have hid := congr($(pullbackComponentHom_tensorHom_eqToHom f A i j).app (f ⁻¹ᵁ U) w)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hid
  have hm := congr($(pullback_obj_mul f A i j).app (f ⁻¹ᵁ U)
    ((pullbackComponentHom f A i ⊗ₘ pullbackComponentHom f A j).app (f ⁻¹ᵁ U) w))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hm
  -- Chain the steps from the product of the pullbacks back to the pullback of the product; the
  -- degree maps are by definition the transported pullbacks of sections.
  let mul' := (((pullback f).obj A).obj.toMon.mul i j).app (f ⁻¹ᵁ U)
  let mulPull := ((Scheme.Modules.pullback f).map (A.obj.toMon.mul i j)).app (f ⁻¹ᵁ U)
  let e : Γ((Scheme.Modules.pullback f).obj (A.obj.X (i + j)), f ⁻¹ᵁ U) →
      Γ(((pullback f).obj A).obj.toMon.X (i + j), f ⁻¹ᵁ U) :=
    (pullbackComponentHom f A (i + j)).app (f ⁻¹ᵁ U)
  let δinv := (inv δ).app (f ⁻¹ᵁ U)
  rw [CommMon.sections_gMul_def, CommMon.sections_gMul_def]
  symm
  calc _ = mul' ((pullbackComponentHom f A i ⊗ₘ pullbackComponentHom f A j).app (f ⁻¹ᵁ U) w) :=
        congrArg mul' hn
    _ = e (mulPull (δinv w)) := hm.trans (congrArg (fun t ↦ e (mulPull (δinv t))) hid)
    _ = e (mulPull (δinv (δ.app (f ⁻¹ᵁ U)
          (f.pullbackSections (A.obj.X i ⊗ A.obj.X j) U z)))) := by
        rw [Scheme.Hom.δ_app_pullbackSections_μ]
    _ = e (mulPull (f.pullbackSections (A.obj.X i ⊗ A.obj.X j) U z)) :=
        congrArg (fun t ↦ e (mulPull t)) hδ
    _ = _ := congrArg e (f.pullbackSections_naturality _ U (A.obj.toMon.mul i j) z)

/-- Pullback of sections commutes with the structure maps `Γ(X, U) → Γ(A₀, U)` and
`Γ(Y, f⁻¹ U) → Γ(f^* A₀, f⁻¹ U)`. -/
private lemma pullbackSectionsDegree_toFun (r : Γ(X, U)) :
    pullbackSectionsDegree f A U 0
        (GAlgebra.toFun (R := Γ(X, U)) (A := fun n ↦ Γ(A.obj.X n, U)) r) =
      GAlgebra.toFun (R := Γ(Y, f ⁻¹ᵁ U))
        (A := fun n ↦ Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U)) (f.app U r) := by
  rw [CommMon.gAlgebraSections_toFun, CommMon.gAlgebraSections_toFun]
  set v := f.pullbackSections (𝟙_ X.Modules) U
    (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) r)
  -- The identification `f^* 𝒪_X ≅ 𝒪_Y` sends `v` to `f^♯ r`, so its inverse sends `f^♯ r` to `v`.
  have hu := congr($((Scheme.Modules.pullbackObjUnitIso f).hom_inv_id).app (f ⁻¹ᵁ U) v)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply] at hu
  have ho := congr($(pullback_obj_one f A).app (f ⁻¹ᵁ U)
    (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U)) (f.app U r)))
  simp only [Scheme.Modules.Hom.comp_app] at ho
  -- The degree-zero map is by definition the transported pullback of sections.
  let e : Γ((Scheme.Modules.pullback f).obj (A.obj.X 0), f ⁻¹ᵁ U) →
      Γ(((pullback f).obj A).obj.toMon.X 0, f ⁻¹ᵁ U) :=
    (pullbackComponentHom f A 0).app (f ⁻¹ᵁ U)
  let onePull := ((Scheme.Modules.pullback f).map A.obj.toMon.one).app (f ⁻¹ᵁ U)
  let unitInv := (Scheme.Modules.pullbackObjUnitIso f).inv.app (f ⁻¹ᵁ U)
  symm
  calc _ = e (onePull (unitInv
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U)) (f.app U r)))) := ho
    _ = e (onePull (unitInv ((Scheme.Modules.pullbackObjUnitIso f).hom.app (f ⁻¹ᵁ U) v))) := by
        rw [Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε]
    _ = e (onePull v) := congrArg (fun t ↦ e (onePull t)) hu
    _ = _ := congrArg e (f.pullbackSections_naturality (𝟙_ X.Modules) U A.obj.toMon.one _)

/-- Pullback of sections preserves the unit. -/
private lemma pullbackSectionsDegree_gOne :
    pullbackSectionsDegree f A U 0 (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.obj.X n, U))) =
      GradedMonoid.GOne.one (A := fun n ↦ Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U)) := by
  have h := pullbackSectionsDegree_toFun f A U 1
  rw [map_one (f.app U).hom, CommMon.gAlgebraSections_toFun, CommMon.gAlgebraSections_toFun] at h
  rw [CommMon.sections_gOne_def, CommMon.sections_gOne_def]
  exact h

/-- Pullback of sections to the full inverse image `f⁻¹ U`, as a ring homomorphism between the
graded rings of sections. -/
private def pullbackGradedSectionsPreimage :
    (⨁ n, Γ(A.obj.X n, U)) →+* ⨁ n, Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U) :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (fun n ↦ Γ(((pullback f).obj A).obj.X n, f ⁻¹ᵁ U)) n).comp
      (pullbackSectionsDegree f A U n).toAddMonoidHom)
    ((congrArg _ (pullbackSectionsDegree_gOne f A U)).trans (DirectSum.of_zero_one _))
    (fun x y ↦ (congrArg _ (pullbackSectionsDegree_gMul f A U x y)).trans
      (DirectSum.of_mul_of _ _).symm)

private lemma pullbackGradedSectionsPreimage_of (n : ℕ) (x : Γ(A.obj.X n, U)) :
    pullbackGradedSectionsPreimage f A U (DirectSum.of _ n x) =
      DirectSum.of _ n (pullbackSectionsDegree f A U n x) :=
  DirectSum.toSemiring_of _ _ _ _ _

private lemma pullbackGradedSectionsPreimage_apply (x : ⨁ n, Γ(A.obj.X n, U)) (n : ℕ) :
    pullbackGradedSectionsPreimage f A U x n = pullbackSectionsDegree f A U n (x n) := by
  have h : (pullbackGradedSectionsPreimage f A U).toAddMonoidHom =
      DirectSum.map fun n ↦ (pullbackSectionsDegree f A U n).toAddMonoidHom :=
    DirectSum.addHom_ext fun n y ↦ by
      simp [pullbackGradedSectionsPreimage_of]
  exact congrArg (· n) (DFunLike.congr_fun h x)

variable {U} {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U)

/-- Restricting a transported pullback of a section from `f⁻¹ U` to `V` is the transported pullback
of the section to `V`. -/
private lemma map_pullbackSectionsDegree (n : ℕ) (x : Γ(A.obj.X n, U)) :
    (((pullback f).obj A).obj.X n).presheaf.map (homOfLE hVU).op
        (pullbackSectionsDegree f A U n x) =
      (eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU x) := by
  have h := congr($((eqToHom (pullback_obj_obj_X f A n).symm).mapPresheaf.naturality
    (homOfLE hVU).op) (f.pullbackSections (A.obj.X n) U x))
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at h
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  exact h.symm

/-- **Pullback of graded sections.** For a morphism of schemes `f : Y ⟶ X`, a graded
quasicoherent algebra `A` on `X`, an open `U` of `X` and an open `V ≤ f⁻¹ U` of `Y`, pulling back
sections degree by degree and restricting them to `V` is a ring homomorphism from the graded ring
of sections of `A` over `U` to that of `f^* A` over `V`. It sends each homogeneous section to its
pullback, in the same degree (`pullbackGradedSections_of`), and lies over
`f.appLE U V hVU : Γ(X, U) → Γ(Y, V)` (`pullbackGradedSections_algebraMap`). -/
def pullbackGradedSections :
    (⨁ n, Γ(A.obj.X n, U)) →+* ⨁ n, Γ(((pullback f).obj A).obj.X n, V) :=
  (((pullback f).obj A).obj.restrictGradedSections (homOfLE hVU)).comp
    (pullbackGradedSectionsPreimage f A U)

/-- Pullback of graded sections sends a homogeneous section to its pullback to `V`, in the same
degree, transported along the identification of the components of `f^* A` with the pullbacks of
the components of `A`. -/
@[simp]
lemma pullbackGradedSections_of (n : ℕ) (x : Γ(A.obj.X n, U)) :
    pullbackGradedSections f A hVU (DirectSum.of _ n x) =
      DirectSum.of _ n ((eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU x)) := by
  rw [pullbackGradedSections, RingHom.comp_apply, pullbackGradedSectionsPreimage_of,
    CommMon.restrictGradedSections_of, map_pullbackSectionsDegree]

/-- Pullback of graded sections pulls back each homogeneous component to `V`, transported along
the identification of the components of `f^* A` with the pullbacks of the components of `A`. -/
@[simp]
lemma pullbackGradedSections_apply (x : ⨁ n, Γ(A.obj.X n, U)) (n : ℕ) :
    pullbackGradedSections f A hVU x n =
      (eqToHom (pullback_obj_obj_X f A n).symm).app V
        (f.pullbackSectionsLE (A.obj.X n) U V hVU (x n)) := by
  rw [pullbackGradedSections, RingHom.comp_apply, CommMon.restrictGradedSections_apply,
    pullbackGradedSectionsPreimage_apply, map_pullbackSectionsDegree]

/-- Pullback of graded sections lies over `f.appLE U V hVU : Γ(X, U) → Γ(Y, V)`. -/
@[simp]
lemma pullbackGradedSections_algebraMap (r : Γ(X, U)) :
    pullbackGradedSections f A hVU (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U)) r) =
      algebraMap Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) (f.appLE U V hVU r) := by
  rw [pullbackGradedSections, RingHom.comp_apply, DirectSum.algebraMap_apply,
    pullbackGradedSectionsPreimage_of, pullbackSectionsDegree_toFun, ← DirectSum.algebraMap_apply,
    CommMon.restrictGradedSections_algebraMap, Scheme.Hom.appLE, CommRingCat.comp_apply]

/-- Pulling back sections of `A` over `U` to `V` and restricting them to `V' ≤ V` is pulling them
back to `V'`. -/
@[simp]
theorem restrictGradedSections_comp_pullbackGradedSections {V' : Y.Opens} (i : V' ⟶ V) :
    (((pullback f).obj A).obj.restrictGradedSections i).comp (pullbackGradedSections f A hVU) =
      pullbackGradedSections f A ((leOfHom i).trans hVU) := by
  rw [pullbackGradedSections, pullbackGradedSections, ← RingHom.comp_assoc,
    ← CommMon.restrictGradedSections_comp]
  -- morphisms of opens are proofs of inclusions, so `i ≫ homOfLE hVU` is `homOfLE _`
  rfl

/-- Pulling back a section of `A` over `U` to `V` and restricting it to `V' ≤ V` is pulling it
back to `V'`. -/
@[simp]
theorem restrictGradedSections_pullbackGradedSections {V' : Y.Opens} (i : V' ⟶ V)
    (x : ⨁ n, Γ(A.obj.X n, U)) :
    ((pullback f).obj A).obj.restrictGradedSections i (pullbackGradedSections f A hVU x) =
      pullbackGradedSections f A ((leOfHom i).trans hVU) x :=
  DFunLike.congr_fun (restrictGradedSections_comp_pullbackGradedSections f A hVU i) x

/-- Restricting sections of `A` from `U` to `U' ≤ U` and pulling them back to `V ≤ f⁻¹ U'` is
pulling them back from `U`. -/
@[simp]
theorem pullbackGradedSections_comp_restrictGradedSections {U' : X.Opens} (j : U' ⟶ U)
    (hVU' : V ≤ f ⁻¹ᵁ U') :
    (pullbackGradedSections f A hVU').comp (A.obj.restrictGradedSections j) =
      pullbackGradedSections f A (hVU'.trans (f.preimage_mono (leOfHom j))) :=
  DirectSum.ringHom_ext fun n x ↦ by
    rw [RingHom.comp_apply, CommMon.restrictGradedSections_of, pullbackGradedSections_of,
      pullbackGradedSections_of, Scheme.Hom.pullbackSectionsLE_map]

/-- Restricting a section of `A` from `U` to `U' ≤ U` and pulling it back to `V ≤ f⁻¹ U'` is
pulling it back from `U`. -/
@[simp]
theorem pullbackGradedSections_restrictGradedSections {U' : X.Opens} (j : U' ⟶ U)
    (hVU' : V ≤ f ⁻¹ᵁ U') (x : ⨁ n, Γ(A.obj.X n, U)) :
    pullbackGradedSections f A hVU' (A.obj.restrictGradedSections j x) =
      pullbackGradedSections f A (hVU'.trans (f.preimage_mono (leOfHom j))) x :=
  DFunLike.congr_fun (pullbackGradedSections_comp_restrictGradedSections f A j hVU') x

/-- Pulling back a degree-`n` section to `V` is natural in the graded algebra: for a morphism
`φ : B ⟶ C` of graded quasicoherent algebras on `X`, applying `f^* φ` to the pullback of a section
of `Bₙ` is pulling back its image under `φ`. -/
theorem pullback_map_app_pullbackSectionsLE {B C : GradedQuasicoherentAlgebra X} (φ : B ⟶ C)
    (n : ℕ) (x : Γ(B.obj.X n, U)) :
    (((pullback f).map φ).hom.hom.hom n).app V
        ((eqToHom (pullback_obj_obj_X f B n).symm).app V
          (f.pullbackSectionsLE (B.obj.X n) U V hVU x)) =
      (eqToHom (pullback_obj_obj_X f C n).symm).app V
        (f.pullbackSectionsLE (C.obj.X n) U V hVU ((φ.hom.hom.hom n).app U x)) := by
  rw [pullback_map_hom_hom_hom]
  -- The components of `f^* B` agree with the pullbacks of those of `B` only up to the unfolding
  -- in `pullback_obj_obj_X`, so `rw [Scheme.Modules.Hom.comp_app]` rejects the motive and `simp`
  -- makes no progress; the transports are cancelled by a lemma that substitutes the equalities.
  exact (Scheme.Modules.eqToHom_comp_comp_eqToHom_app _ _ _ V _).trans
    (congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _))

/-- **Pullback of graded sections is natural in the graded algebra.** For a morphism `φ : B ⟶ C`
of graded quasicoherent algebras on `X`, pulling back graded sections of `B` to `V` and applying
`f^* φ` is applying `φ` and pulling back the graded sections of `C`. -/
@[simp]
theorem gradedSectionsMap_pullback_map_pullbackGradedSections {B C : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ C) (x : ⨁ n, Γ(B.obj.X n, U)) :
    CommMon.gradedSectionsMap ((pullback f).map φ).hom V (pullbackGradedSections f B hVU x) =
      pullbackGradedSections f C hVU (CommMon.gradedSectionsMap φ.hom U x) := by
  ext n
  rw [CommMon.gradedSectionsMap_apply, pullbackGradedSections_apply, pullbackGradedSections_apply,
    CommMon.gradedSectionsMap_apply]
  exact pullback_map_app_pullbackSectionsLE f hVU φ n (x n)

/-- Pullback of sections, as a graded ring homomorphism between the graded rings of sections.
Its underlying ring homomorphism is `pullbackGradedSections`
(`pullbackGradedSectionsGradedHom_toRingHom`). -/
def pullbackGradedSectionsGradedHom :
    A.obj.gradedSectionsGrading U →+*ᵍ ((pullback f).obj A).obj.gradedSectionsGrading V where
  __ := pullbackGradedSections f A hVU
  map_mem {n x} hx := by
    obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp hx
    simpa using ((pullback f).obj A).obj.of_mem_gradedSectionsGrading n _

/-- The underlying ring homomorphism of the graded pullback of sections is the pullback of
sections. -/
@[simp]
theorem pullbackGradedSectionsGradedHom_toRingHom :
    (pullbackGradedSectionsGradedHom f A hVU).toRingHom = pullbackGradedSections f A hVU :=
  (rfl)

/-- The graded pullback of sections is the pullback of sections. -/
@[simp]
theorem pullbackGradedSectionsGradedHom_apply (x : ⨁ n, Γ(A.obj.X n, U)) :
    pullbackGradedSectionsGradedHom f A hVU x = pullbackGradedSections f A hVU x :=
  (rfl)

/-- The graded pullback of sections is natural in the graded algebra: for a morphism `φ : B ⟶ C`
of graded quasicoherent algebras on `X`, pulling back graded sections of `B` to `V` and applying
`f^* φ` is applying `φ` and pulling back the graded sections of `C`. -/
@[simp]
theorem gradedSectionsGradedHom_pullback_map_comp_pullbackGradedSectionsGradedHom
    {B C : GradedQuasicoherentAlgebra X} (φ : B ⟶ C) :
    (CommMon.gradedSectionsGradedHom ((pullback f).map φ).hom V).comp
        (pullbackGradedSectionsGradedHom f B hVU) =
      (pullbackGradedSectionsGradedHom f C hVU).comp (CommMon.gradedSectionsGradedHom φ.hom U) :=
  GradedRingHom.ext fun x ↦ by
    simpa only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
      pullbackGradedSectionsGradedHom_apply] using
      gradedSectionsMap_pullback_map_pullbackGradedSections f hVU φ x

/-- The graded pullback of sections commutes with restriction of the target to smaller opens. -/
@[simp]
theorem restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom {V' : Y.Opens}
    (i : V' ⟶ V) :
    (((pullback f).obj A).obj.restrictGradedSectionsGradedHom i).comp
        (pullbackGradedSectionsGradedHom f A hVU) =
      pullbackGradedSectionsGradedHom f A ((leOfHom i).trans hVU) :=
  GradedRingHom.ext fun x ↦ by
    simpa only [GradedRingHom.comp_apply, RingHom.comp_apply,
      CommMon.restrictGradedSectionsGradedHom_apply,
      pullbackGradedSectionsGradedHom_apply] using
      DFunLike.congr_fun (restrictGradedSections_comp_pullbackGradedSections f A hVU i) x

/-- The graded pullback of sections commutes with restriction of the source to smaller opens. -/
@[simp]
theorem pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom {U' : X.Opens}
    (j : U' ⟶ U) (hVU' : V ≤ f ⁻¹ᵁ U') :
    (pullbackGradedSectionsGradedHom f A hVU').comp (A.obj.restrictGradedSectionsGradedHom j) =
      pullbackGradedSectionsGradedHom f A (hVU'.trans (f.preimage_mono (leOfHom j))) :=
  GradedRingHom.ext fun x ↦ by
    simpa only [GradedRingHom.comp_apply, RingHom.comp_apply,
      CommMon.restrictGradedSectionsGradedHom_apply,
      pullbackGradedSectionsGradedHom_apply] using
      DFunLike.congr_fun (pullbackGradedSections_comp_restrictGradedSections f A j hVU') x

/-- **Graded rings of sections under base change.** For a morphism of schemes `f : Y ⟶ X`, a
graded quasicoherent algebra `A` on `X`, an affine open `U` of `X` and an affine open `V ≤ f⁻¹ U`
of `Y`, pullback of sections exhibits `⨁ n, Γ(f^* Aₙ, V)` as the base change of
`⨁ n, Γ(Aₙ, U)` along `f.appLE U V hVU : Γ(X, U) → Γ(Y, V)`. The inverse image `f⁻¹ U` need not be
affine. -/
theorem isPushout_pullbackGradedSections (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (f.appLE U V hVU) (CommRingCat.ofHom (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U))))
      (CommRingCat.ofHom (algebraMap Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V))))
      (CommRingCat.ofHom (pullbackGradedSections f A hVU)) := by
  let := (f.appLE U V hVU).hom.toAlgebra
  -- Each `Γ(f^* Aₙ, V)` is a `Γ(X, U)`-module by restriction of scalars, and pullback of
  -- sections is a base change in each degree.
  let _ (n : ℕ) : Module Γ(X, U) Γ(((pullback f).obj A).obj.X n, V) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(Y, V))
  -- By definition of `Module.compHom`, `r` acts through `f.appLE U V hVU r`.
  have _ (n : ℕ) : IsScalarTower Γ(X, U) Γ(Y, V) Γ(((pullback f).obj A).obj.X n, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let ρ (n : ℕ) : Γ(A.obj.X n, U) →ₗ[Γ(X, U)] Γ(((pullback f).obj A).obj.X n, V) :=
    { toFun x := (pullbackComponentHom f A n).app V (f.pullbackSectionsLE (A.obj.X n) U V hVU x)
      map_add' := by simp
      map_smul' r x :=
        (congrArg _ ((f.pullbackSectionsLE (A.obj.X n) U V hVU).map_smulₛₗ r x)).trans
          (Scheme.Modules.Hom.app_smul _ (f.appLE U V hVU r) _) }
  have hρ (n : ℕ) : IsBaseChange Γ(Y, V) (ρ n) :=
    f.isBaseChange_app_pullbackSectionsLE_of_isIso (A.obj.X n) (pullbackComponentHom f A n) hU hV
      hVU (fun _ ↦ rfl) (ρ n) fun _ ↦ rfl
  -- The `Γ(X, U)`-algebra structure on `⨁ n, Γ(f^* Aₙ, V)` whose module structure is the
  -- direct sum of the restrictions of scalars.
  let : Algebra Γ(X, U) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) := Algebra.ofModule
    (fun r x y ↦ by
      rw [← algebraMap_smul Γ(Y, V) r, ← algebraMap_smul Γ(Y, V) r, smul_mul_assoc])
    (fun r x y ↦ by
      rw [← algebraMap_smul Γ(Y, V) r, ← algebraMap_smul Γ(Y, V) r, mul_smul_comm])
  let := (pullbackGradedSections f A hVU).toAlgebra
  have : IsScalarTower Γ(X, U) (⨁ n, Γ(A.obj.X n, U))
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
    .of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, pullbackGradedSections_algebraMap,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (algebraMap_smul Γ(Y, V) r (1 : ⨁ n, Γ(((pullback f).obj A).obj.X n, V))).symm
  have : Algebra.IsPushout Γ(X, U) Γ(Y, V) (⨁ n, Γ(A.obj.X n, U))
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) := by
    refine ⟨?_⟩
    convert IsBaseChange.directSum hρ using 1
    refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ ?_
    exact (pullbackGradedSections_of f A hVU n x).trans (DirectSum.lmap_lof ρ n x).symm
  exact CommRingCat.isPushout_iff_isPushout.mpr this

/-- The `Γ(X, U)`-algebra structure on the sections `⨁ n, Γ(f^* Aₙ, V)` of `f^* A` over an open
`V ≤ f⁻¹ U`, through the map of functions `f.appLE U V hVU : Γ(X, U) → Γ(Y, V)`. -/
abbrev algebraPullbackGradedSections :
    Algebra Γ(X, U) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
  ((algebraMap Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V))).comp
    (f.appLE U V hVU).hom).toAlgebra

/-- Pullback of sections is a homomorphism of `Γ(X, U)`-algebras. -/
theorem pullbackGradedSectionsGradedHom_algebraMap (r : Γ(X, U)) :
    let := algebraPullbackGradedSections f A hVU
    pullbackGradedSectionsGradedHom f A hVU (algebraMap Γ(X, U) (⨁ n, Γ(A.obj.X n, U)) r) =
      algebraMap Γ(X, U) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) r := by
  intro
  rw [pullbackGradedSectionsGradedHom_apply, pullbackGradedSections_algebraMap,
    RingHom.algebraMap_toAlgebra, RingHom.comp_apply]

/-- The algebra structures of `⨁ n, Γ(f^* Aₙ, V)` over `Γ(X, U)` and `Γ(Y, V)` form a scalar
tower over `f.appLE U V hVU`. -/
theorem isScalarTower_pullbackGradedSections :
    let := (f.appLE U V hVU).hom.toAlgebra
    let := algebraPullbackGradedSections f A hVU
    IsScalarTower Γ(X, U) Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) := by
  intro _ _
  -- `algebraPullbackGradedSections` is defined by this composite of algebra maps
  exact .of_algebraMap_eq' rfl

/-- **Affine base change of graded sections.** For affine opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`,
pulling back sections exhibits `⨁ n, Γ(f^* Aₙ, V)` as the base change
`Γ(Y, V) ⊗[Γ(X, U)] ⨁ n, Γ(Aₙ, U)` along `f.appLE U V hVU`. This is the linear-map form of
`isPushout_pullbackGradedSections`. -/
theorem isBaseChange_pullbackGradedSections (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let := (f.appLE U V hVU).hom.toAlgebra
    let := algebraPullbackGradedSections f A hVU
    have := isScalarTower_pullbackGradedSections f A hVU
    IsBaseChange Γ(Y, V)
      ({ toRingHom := (pullbackGradedSectionsGradedHom f A hVU).toRingHom
         commutes' := pullbackGradedSectionsGradedHom_algebraMap f A hVU } :
        (⨁ n, Γ(A.obj.X n, U)) →ₐ[Γ(X, U)]
          ⨁ n, Γ(((pullback f).obj A).obj.X n, V)).toLinearMap := by
  intro _ _ _
  let := (pullbackGradedSections f A hVU).toAlgebra
  have : IsScalarTower Γ(X, U) (⨁ n, Γ(A.obj.X n, U))
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
    .of_algebraMap_eq fun r ↦ (pullbackGradedSections_algebraMap f A hVU r).symm
  have h := CommRingCat.isPushout_iff_isPushout.mp
    (isPushout_pullbackGradedSections f A hVU hU hV)
  convert h.out using 1
  exact LinearMap.ext fun x ↦ pullbackGradedSectionsGradedHom_apply f A hVU x

include hVU in
/-- **Finite generation passes to the pullback.** If the graded ring of sections
`⨁ n, Γ(Aₙ, U)` over an affine open `U` is of finite type over `Γ(X, U)`, and `V ≤ f⁻¹ U` is
affine, then the graded ring of sections `⨁ n, Γ(f^* Aₙ, V)` is of finite type over `Γ(Y, V)`. -/
theorem finiteType_gradedSections_pullback (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Algebra.FiniteType Γ(X, U) (⨁ n, Γ(A.obj.X n, U))] :
    Algebra.FiniteType Γ(Y, V) (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) := by
  rw [← RingHom.finiteType_algebraMap]
  exact (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.finiteType_isStableUnderBaseChange).of_isPushout
      (isPushout_pullbackGradedSections f A hVU hU hV)
      (RingHom.finiteType_algebraMap.mpr inferInstance)

include hVU in
/-- **Generation in degree one passes to the pullback.** If the graded ring of sections
`⨁ n, Γ(Aₙ, U)` over an affine open `U` is generated by its homogeneous elements of degrees `0`
and `1`, and `V ≤ f⁻¹ U` is affine, then the graded ring of sections `⨁ n, Γ(f^* Aₙ, V)` is
generated by its homogeneous elements of degrees `0` and `1`. -/
theorem adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback (hU : IsAffineOpen U)
    (hV : IsAffineOpen V)
    (h : Algebra.adjoin Γ(X, U) ((A.obj.gradedSectionsGrading U 0 : Set (⨁ n, Γ(A.obj.X n, U))) ∪
      A.obj.gradedSectionsGrading U 1) = ⊤) :
    Algebra.adjoin Γ(Y, V)
      ((((pullback f).obj A).obj.gradedSectionsGrading V 0 :
          Set (⨁ n, Γ(((pullback f).obj A).obj.X n, V))) ∪
        ((pullback f).obj A).obj.gradedSectionsGrading V 1) = ⊤ := by
  let := (f.appLE U V hVU).hom.toAlgebra
  let := (pullbackGradedSections f A hVU).toAlgebra
  let := algebraPullbackGradedSections f A hVU
  have := isScalarTower_pullbackGradedSections f A hVU
  have : IsScalarTower Γ(X, U) (⨁ n, Γ(A.obj.X n, U))
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
    .of_algebraMap_eq fun r ↦ (pullbackGradedSections_algebraMap f A hVU r).symm
  have : Algebra.IsPushout Γ(X, U) (⨁ n, Γ(A.obj.X n, U)) Γ(Y, V)
      (⨁ n, Γ(((pullback f).obj A).obj.X n, V)) :=
    (CommRingCat.isPushout_iff_isPushout.mp (isPushout_pullbackGradedSections f A hVU hU hV)).symm
  exact Algebra.IsPushout.adjoin_zero_union_one_eq_top (pullbackGradedSectionsGradedHom f A hVU)
    (pullbackGradedSectionsGradedHom_apply f A hVU) h

end GradedQuasicoherentAlgebra

/-! ### Commutative squares -/

namespace GradedQuasicoherentAlgebra

variable {X Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}

/-- **Graded pullback of sections around a commutative square.** For a commutative square
`t ≫ r = l ≫ b` and a graded quasicoherent algebra `A` on `Z`, pulling back graded sections of `A`
along `r` and then `t` and applying the comparison `t^* r^* A ≅ l^* b^* A`
(`pullbackCompIsoOfCommSq`) is pulling them back along `b` and then `l`, for any opens
`U`, `V`, `V'`, `O` of the four corners with `V ≤ r⁻¹ U`, `V' ≤ b⁻¹ U` and `O` contained in both
`t⁻¹ V` and `l⁻¹ V'`. -/
theorem gradedSectionsGradedHom_pullbackCompIsoOfCommSq_comp_pullbackGradedSectionsGradedHom
    (sq : CommSq t l r b) (A : GradedQuasicoherentAlgebra Z) {U : Z.Opens} {V : Y.Opens}
    {V' : W.Opens} {O : X.Opens} (hV : V ≤ r ⁻¹ᵁ U) (hV' : V' ≤ b ⁻¹ᵁ U) (hO : O ≤ t ⁻¹ᵁ V)
    (hO' : O ≤ l ⁻¹ᵁ V') :
    (CommMon.gradedSectionsGradedHom
        (((pullbackCompIsoOfCommSq sq).hom.app A :
          (pullback t).obj ((pullback r).obj A) ⟶ (pullback l).obj ((pullback b).obj A)).hom)
        O).comp
        ((pullbackGradedSectionsGradedHom t ((pullback r).obj A) hO).comp
          (pullbackGradedSectionsGradedHom r A hV)) =
      (pullbackGradedSectionsGradedHom l ((pullback b).obj A) hO').comp
        (pullbackGradedSectionsGradedHom b A hV') := by
  refine GradedRingHom.ext fun x ↦ ?_
  simp only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    pullbackGradedSectionsGradedHom_apply]
  ext n
  rw [CommMon.gradedSectionsMap_apply, pullbackGradedSections_apply, pullbackGradedSections_apply,
    pullbackGradedSections_apply, pullbackGradedSections_apply]
  rw [Scheme.Modules.eqToHom_app_pullbackSectionsLE_eqToHom_app (pullback_obj_obj_X t _ n)
      (pullback_obj_obj_X r A n),
    Scheme.Modules.eqToHom_app_pullbackSectionsLE_eqToHom_app (pullback_obj_obj_X l _ n)
      (pullback_obj_obj_X b A n), pullbackCompIsoOfCommSq_hom_app_hom_hom_hom]
  exact (Scheme.Modules.eqToHom_comp_comp_eqToHom_app _ _ _ _ _).trans (congrArg _
    (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq _ _ _ hV _ hV' _ hO hO'
      _))

end GradedQuasicoherentAlgebra

end

end TauCeti.AlgebraicGeometry
