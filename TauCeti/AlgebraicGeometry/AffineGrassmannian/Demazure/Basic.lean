/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.Basic
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Demazure

import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# The Demazure resolution of the bounded pieces of the loop Grassmannian of `GL_n`

Let `R` be a commutative ring and `μ : Fin n → ℕ`. This file constructs the Demazure resolution
`D_μ` of the bounded piece `Gr_{≤μ}` of the loop Grassmannian of `GL_n` as a functor on commutative
`R`-algebras. A point of `D_μ` over `A` is a chain of finite projective `A⟦X⟧`-lattices in `A⸨X⸩ⁿ`

`A⟦X⟧ⁿ = L 0 ⊇ L 1 ⊇ ⋯`, with `X L i ⊆ L (i + 1)`,

whose quotients `L i ⧸ L (i + 1)` are finite projective over `A` of rank `#{j | i < μ j}`
(`TauCeti.ProjectiveLattice.DemazureSublattice`). The chain is constant from the largest part of `μ`
on, and the map `D_μ → Gr_{≤μ}` remembers its last member. The algebras `A` are arbitrary, in
particular possibly nonreduced.

The map is surjective on the points over a field, so `Gr_{≤μ}` is its image in the sense of points:
a lattice over `A` lies in `Gr_{≤μ}` exactly when it lifts to `D_μ` at every map from `A` to a
field. That `D_μ` is represented by a projective scheme is shown in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Demazure.Scheme`. The analogue for lattices over Witt
vectors is `TauCeti.AffineGrassmannian.wittDemazureResolution`.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureMap`: base change of chains.
* `TauCeti.AffineGrassmannian.demazureResolution R n μ`: the functor `D_μ`.
* `TauCeti.AffineGrassmannian.demazureResolutionToLattice R n μ`: the map to the lattice functor.
* `TauCeti.AffineGrassmannian.demazureResolutionToBounded R n μ`: the map to the lattices of pole
  order at most the largest part of `μ`.
* `TauCeti.AffineGrassmannian.demazureResolutionStep R n μ i`: the map to the lattice functor that
  sends a chain to its `i`-th member, and
  `TauCeti.AffineGrassmannian.demazureResolutionStepToBounded`: the same map to the lattices of
  bounded pole order.
* `TauCeti.AffineGrassmannian.demazureResolutionToSchubert R n μ`: the map to `Gr_{≤μ}`.

## Main results

* `TauCeti.AffineGrassmannian.stepLattice_demazureMap`,
  `TauCeti.AffineGrassmannian.step_demazureMap`: the lattices of the chain of a base change are the
  base changes of the lattices of the chain.
* `TauCeti.AffineGrassmannian.demazureMap_id`, `TauCeti.AffineGrassmannian.demazureMap_comp`: base
  change of chains is functorial.
* `TauCeti.AffineGrassmannian.demazureResolutionToSchubert_app_surjective`: the map to `Gr_{≤μ}` is
  surjective over fields.
* `TauCeti.AffineGrassmannian.mem_schubertLatticeSubfunctor_iff_forall_mem_range`: a lattice lies
  in `Gr_{≤μ}` exactly when it lifts to the resolution at every map to a field.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, for the resolution in mixed characteristic, whose construction is followed
  here with `A⟦X⟧` in place of the Witt vectors.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1–2.
-/

public section

open CategoryTheory
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {μ : Fin n → ℕ}

attribute [local instance] ProjectiveLattice.instAlgebraPowerSeries
  ProjectiveLattice.instAlgebraLaurentSeries
  ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- Base change of a lattice chain of type `μ` along a morphism of coefficient algebras. -/
noncomputable def demazureMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ
      (standard A⟦X⟧ A⸨X⸩ (Fin n))) :
    DemazureSublattice (Ideal.span {(PowerSeries.X : B⟦X⟧)}) μ (standard B⟦X⟧ B⸨X⸩ (Fin n)) :=
  letI := f.hom.toRingHom.toAlgebra
  x.baseChange (Submonoid.powers (PowerSeries.X : A⟦X⟧))
    (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩))
    (PowerSeries.map_algebraMap_span_X (R := A) (S := B))
    (PowerSeries.span_X_subtype_lTensor_injective (R := A) (S := B))
    (baseChange_standard _ (Fin n))

variable {A B : CommAlgCat.{u} R} (f : A ⟶ B)
  (x : DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n)))

/-- Base change of chains along `f` is `TauCeti.ProjectiveLattice.DemazureSublattice.baseChange` for
the coefficient algebra induced by `f`. -/
theorem demazureMap_eq_baseChange :
    letI := f.hom.toRingHom.toAlgebra
    ∀ (hI : (Ideal.span {(PowerSeries.X : A⟦X⟧)}).map (algebraMap A⟦X⟧ B⟦X⟧) =
        Ideal.span {(PowerSeries.X : B⟦X⟧)})
      (hinj : Function.Injective
        ((Ideal.span {(PowerSeries.X : A⟦X⟧)}).subtype.lTensor B⟦X⟧)),
      demazureMap f x = x.baseChange (Submonoid.powers (PowerSeries.X : A⟦X⟧))
        (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩)) hI hinj (baseChange_standard _ (Fin n)) :=
  fun _ _ ↦ (rfl)

/-- The lattice underlying a base change is the base change of the lattice. -/
@[simp]
theorem lattice_demazureMap : (demazureMap f x).lattice = latticeMap n f x.lattice := by
  let := f.hom.toRingHom.toAlgebra
  rw [latticeMap_eq_baseChange,
    demazureMap_eq_baseChange f x (PowerSeries.map_algebraMap_span_X (R := A) (S := B))
      (PowerSeries.span_X_subtype_lTensor_injective (R := A) (S := B)),
    DemazureSublattice.lattice_baseChange]

/-- The members of the chain of a base change are the base changes of the members of the chain. -/
@[simp]
theorem stepLattice_demazureMap (i : ℕ) :
    (demazureMap f x).stepLattice (PowerSeries.X_mem_nonZeroDivisors B) i =
      latticeMap n f (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i) := by
  let := f.hom.toRingHom.toAlgebra
  rw [latticeMap_eq_baseChange, ← toSubmodule_inj, toSubmodule_baseChange, ← coe_toSubmodule,
    DemazureSublattice.toSubmodule_stepLattice, DemazureSublattice.toSubmodule_stepLattice,
    demazureMap_eq_baseChange f x (PowerSeries.map_algebraMap_span_X (R := A) (S := B))
      (PowerSeries.span_X_subtype_lTensor_injective (R := A) (S := B)),
    DemazureSublattice.step_baseChange]

/-- The members of the chain of a base change, as submodules, are spanned by the coefficientwise
images of the members of the chain. -/
@[simp]
theorem step_demazureMap (i : ℕ) :
    (demazureMap f x).step i = Submodule.span B⟦X⟧
      ((fun v : Fin n → A⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom f.hom.toRingHom (v i)) ''
        x.step i) := by
  rw [← DemazureSublattice.toSubmodule_stepLattice (PowerSeries.X_mem_nonZeroDivisors B),
    stepLattice_demazureMap, toSubmodule_latticeMap, ← coe_toSubmodule,
    DemazureSublattice.toSubmodule_stepLattice]

/-- Base change of chains along the identity is the identity. -/
@[simp]
theorem demazureMap_id : demazureMap (𝟙 A) x = x :=
  DemazureSublattice.ext_stepLattice (PowerSeries.X_mem_nonZeroDivisors A) fun i ↦ by simp

/-- Base change of chains along a composite is the composite of the base changes. -/
@[simp]
theorem demazureMap_comp {C : CommAlgCat.{u} R} (g : B ⟶ C) :
    demazureMap (f ≫ g) x = demazureMap g (demazureMap f x) :=
  DemazureSublattice.ext_stepLattice (PowerSeries.X_mem_nonZeroDivisors C) fun i ↦ by simp

variable (R n μ) in
/-- **The Demazure resolution `D_μ` of the bounded piece `Gr_{≤μ}`**, as a functor. For
`μ : Fin n → ℕ`, a commutative `R`-algebra `A` goes to the lattices `Λ ⊆ A⟦X⟧ⁿ` equipped with a
Demazure filtration of type `μ` of `A⟦X⟧ⁿ ⧸ Λ` for the ideal `(X)`, and a morphism to base change.
An abbreviation so that the structure of its values is available. -/
noncomputable abbrev demazureResolution : CommAlgCat.{u} R ⥤ Type u where
  obj A := DemazureSublattice (Ideal.span {(PowerSeries.X : A⟦X⟧)}) μ (standard A⟦X⟧ A⸨X⸩ (Fin n))
  map f := ↾demazureMap f
  map_id _ := ConcreteCategory.hom_ext _ _ demazureMap_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ demazureMap_comp f x g

/-- A morphism of coefficient algebras acts on the points of the Demazure resolution by base
change. -/
theorem demazureResolution_map_apply : (demazureResolution R n μ).map f x = demazureMap f x :=
  (rfl)

variable (R n μ) in
/-- The natural map from the Demazure resolution to the functor of lattices, which forgets the
filtration. -/
noncomputable def demazureResolutionToLattice : demazureResolution R n μ ⟶ latticeFunctor R n where
  app _ := ↾DemazureSublattice.lattice
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    -- By definition both functors act on elements by base change along `f`.
    exact lattice_demazureMap f x

/-- The map to the lattice functor sends a point to its lattice. -/
@[simp]
theorem demazureResolutionToLattice_app_apply :
    dsimp% (demazureResolutionToLattice R n μ).app A x = x.lattice :=
  (rfl)

variable (R n μ) in
/-- The natural map from the Demazure resolution to the functor of lattices of pole order at most
the largest part of `μ`, which forgets the filtration. -/
noncomputable def demazureResolutionToBounded :
    demazureResolution R n μ ⟶ (boundedLatticeSubfunctor R n (Finset.univ.sup μ)).toFunctor :=
  Subfunctor.lift (demazureResolutionToLattice R n μ) <| by
    rintro A _ ⟨x, rfl⟩
    rw [demazureResolutionToLattice_app_apply]
    exact (mem_boundedLatticeSubfunctor R n).2
      (x.isBounded_lattice fun j ↦ Finset.le_sup (Finset.mem_univ j))

/-- The map to the bounded lattices sends a point to its lattice. -/
@[simp]
theorem coe_demazureResolutionToBounded_app_apply :
    dsimp% ((demazureResolutionToBounded R n μ).app A x).val = x.lattice :=
  demazureResolutionToLattice_app_apply x

variable (R n μ) in
/-- The map to the bounded lattices, followed by their inclusion into the lattice functor, is
`demazureResolutionToLattice`. -/
@[reassoc (attr := simp)]
theorem demazureResolutionToBounded_ι :
    demazureResolutionToBounded R n μ ≫ (boundedLatticeSubfunctor R n (Finset.univ.sup μ)).ι =
      demazureResolutionToLattice R n μ :=
  Subfunctor.lift_ι _ _

variable (R n μ) in
/-- The natural map from the Demazure resolution to the functor of lattices that sends a chain to
its `i`-th member. -/
noncomputable def demazureResolutionStep (i : ℕ) :
    demazureResolution R n μ ⟶ latticeFunctor R n where
  app A := ↾fun x ↦ x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    -- By definition both functors act on elements by base change along `f`.
    exact stepLattice_demazureMap f x i

/-- The `i`-th map to the lattice functor sends a point to the `i`-th member of its chain. -/
@[simp]
theorem demazureResolutionStep_app_apply (i : ℕ) :
    dsimp% (demazureResolutionStep R n μ i).app A x =
      x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i :=
  (rfl)

variable (R n μ) in
/-- The natural map from the Demazure resolution to the functor of lattices of pole order at most
`N` that sends a chain to its `i`-th member, for `N` such that `min i (μ j) ≤ N` for all `j`. -/
noncomputable def demazureResolutionStepToBounded {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    demazureResolution R n μ ⟶ (boundedLatticeSubfunctor R n N).toFunctor :=
  Subfunctor.lift (demazureResolutionStep R n μ i) <| by
    rintro A _ ⟨x, rfl⟩
    rw [demazureResolutionStep_app_apply]
    exact (mem_boundedLatticeSubfunctor R n).2 (x.isBounded_stepLattice i hN)

/-- The `i`-th map to the bounded lattices sends a point to the `i`-th member of its chain. -/
@[simp]
theorem coe_demazureResolutionStepToBounded_app_apply {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    dsimp% ((demazureResolutionStepToBounded R n μ hN).app A x).val =
      x.stepLattice (PowerSeries.X_mem_nonZeroDivisors A) i :=
  demazureResolutionStep_app_apply x i

variable (R n μ) in
/-- The `i`-th map to the bounded lattices, followed by their inclusion into the lattice functor, is
`demazureResolutionStep`. -/
@[reassoc (attr := simp)]
theorem demazureResolutionStepToBounded_ι {i N : ℕ} (hN : ∀ j, min i (μ j) ≤ N) :
    demazureResolutionStepToBounded R n μ hN ≫ (boundedLatticeSubfunctor R n N).ι =
      demazureResolutionStep R n μ i :=
  Subfunctor.lift_ι _ _

/-- Over a field `k`, the lattices in `Gr_{≤μ}` are the lattices of the points of the Demazure
resolution. -/
theorem mem_schubertLatticeSubfunctor_iff_exists_lattice_eq {k : Type u} [Field k] [Algebra R k]
    {Λ : (latticeFunctor R n).obj (.of R k)} :
    Λ ∈ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).obj (.of R k) ↔
      ∃ x : (demazureResolution R n μ).obj (.of R k), x.lattice = Λ := by
  rw [mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE,
    hasRelativePositionLE_standard_natCast_iff PowerSeries.irreducible_X,
    hasQuotientTypeLE_iff_nonempty_demazureFiltration, PowerSeries.maximalIdeal_eq_span_X]
  exact ⟨fun ⟨h, ⟨F⟩⟩ ↦ ⟨⟨Λ, h, F⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact ⟨x.lattice_le, ⟨x.filtration⟩⟩⟩

/-- The lattice of a point of the Demazure resolution lies in `Gr_{≤μ}`. -/
theorem lattice_mem_schubertLatticeSubfunctor :
    x.lattice ∈ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).obj A := by
  refine mem_schubertLatticeSubfunctor.2 fun K _ _ f ↦ ?_
  rw [← lattice_demazureMap, ← mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE]
  exact mem_schubertLatticeSubfunctor_iff_exists_lattice_eq.2 ⟨_, rfl⟩

variable (R n μ) in
/-- **The Demazure resolution of `Gr_{≤μ}`.** The natural map `D_μ → Gr_{≤μ}`, which forgets the
filtration. -/
noncomputable def demazureResolutionToSchubert :
    demazureResolution R n μ ⟶ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).toFunctor :=
  Subfunctor.lift (demazureResolutionToLattice R n μ) <| by
    rintro A _ ⟨x, rfl⟩
    rw [demazureResolutionToLattice_app_apply]
    exact lattice_mem_schubertLatticeSubfunctor x

variable (R n μ) in
/-- The map to `Gr_{≤μ}`, followed by its inclusion into the lattice functor, is
`demazureResolutionToLattice`. -/
@[reassoc (attr := simp)]
theorem demazureResolutionToSchubert_ι :
    demazureResolutionToSchubert R n μ ≫ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).ι =
      demazureResolutionToLattice R n μ :=
  Subfunctor.lift_ι _ _

/-- The map to `Gr_{≤μ}` sends a point to its lattice. -/
@[simp]
theorem coe_demazureResolutionToSchubert_app_apply :
    dsimp% ((demazureResolutionToSchubert R n μ).app A x).val = x.lattice :=
  (rfl)

/-- The map `D_μ → Gr_{≤μ}` is surjective on the points over a field. -/
theorem demazureResolutionToSchubert_app_surjective (k : Type u) [Field k] [Algebra R k] :
    Function.Surjective ((demazureResolutionToSchubert R n μ).app (.of R k)) := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨x, hx⟩ := mem_schubertLatticeSubfunctor_iff_exists_lattice_eq.1 hΛ
  exact ⟨x, Subtype.ext ((coe_demazureResolutionToSchubert_app_apply x).trans hx)⟩

/-- A lattice over `A` lies in `Gr_{≤μ}` exactly when, for every map from `A` to a field, its base
change lifts to the Demazure resolution. -/
theorem mem_schubertLatticeSubfunctor_iff_forall_mem_range {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (schubertLatticeSubfunctor R n fun j ↦ (μ j : ℤ)).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K),
        latticeMap n f Λ ∈
          (Subfunctor.range (demazureResolutionToLattice R n μ)).obj (.of R K) := by
  refine mem_schubertLatticeSubfunctor.trans (forall₄_congr fun K _ _ f ↦ ?_)
  rw [← mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE,
    mem_schubertLatticeSubfunctor_iff_exists_lattice_eq]
  -- Membership in the range is by definition the existence of a preimage.
  exact exists_congr fun x ↦ by rw [demazureResolutionToLattice_app_apply]

end TauCeti.AffineGrassmannian
