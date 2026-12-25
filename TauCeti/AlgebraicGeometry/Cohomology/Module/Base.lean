/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic

/-!
# Base-ring actions on the cohomology of a sheaf of modules on a scheme

For a scheme over a base commutative ring, restricting the global-functions actions of
`TauCeti.AlgebraicGeometry.Cohomology.Module.Basic` along the induced map on global functions gives
the corresponding actions of the base ring: the module structure on cohomology, the linearity
of the maps induced by morphisms of coefficient sheaves (and the linear equivalences induced by
isomorphisms), the compatibility of the two actions (`Scheme.Modules.isScalarTower_cohomology`), the
compatibility of the actions of two base rings `R → S` over which the scheme lies compatibly
(`Scheme.Modules.isScalarTower_cohomology_of_comp_eq`), and the degree-zero identification with
global sections.

The base-ring statements live in their own file, rather than alongside the global-functions
ones, to keep each file's kernel-checking time inside the CI per-file budget: every declaration
here re-checks the full `CategoryTheory.Sheaf.H` instance terms, which is expensive.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules Opposite

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
variable {M N : X.Modules}

/-- Cohomology of a scheme over a commutative ring is a module over the base ring. As for
`globalSectionsBaseModule`, the priority is below the default so that `cohomologyModule`, the
canonical action of `Γ(X, ⊤)`, is still the one found when the base ring is the ring of global
functions itself. -/
instance (priority := 900) _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule
    (M : X.Modules) (i : ℕ) : Module R (Cohomology M i) :=
  Module.compHom (Cohomology M i) (baseRingToGlobalSections R X)

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.base_smul_cohomology
    (M : X.Modules) (i : ℕ) (r : R) (x : Cohomology M i) :
    r • x = (baseRingToGlobalSections R X r) • x :=
  rfl

/-- The map on cohomology induced by a morphism of coefficient sheaves on a scheme over a
commutative ring is linear over the base ring. -/
def _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear
    (f : M ⟶ N) (i : ℕ) :
    Cohomology M i →ₗ[R] Cohomology N i where
  toFun := (cohomologyFunctor X i).map f
  map_add' := map_add _
  map_smul' r x := by
    simp only [base_smul_cohomology, RingHom.id_apply, ← cohomologyMapLinear_apply]
    exact (cohomologyMapLinear f i).map_smul (baseRingToGlobalSections R X r) x

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_apply
    (f : M ⟶ N) (i : ℕ) (x : Cohomology M i) :
    cohomologyMapBaseLinear R X f i x = (cohomologyFunctor X i).map f x :=
  by rfl

/-- Multiplication by a base scalar induces the same scalar multiple of the identity
on cohomology. -/
@[simp↓]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_globalSectionsSmul_base
    (M : X.Modules) (i : ℕ) (r : R) :
    cohomologyMapBaseLinear R X (M.globalSectionsSmul (baseRingToGlobalSections R X r)) i =
      r • LinearMap.id := by
  ext x
  rw [cohomologyMapBaseLinear_apply, LinearMap.smul_apply, LinearMap.id_apply,
    base_smul_cohomology, cohomology_smul]

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_id
    (M : X.Modules) (i : ℕ) :
    cohomologyMapBaseLinear R X (𝟙 M) i = LinearMap.id := by
  apply LinearMap.ext
  exact (cohomologyFunctor X i).map_id_apply M

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_comp
    {P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) :
    cohomologyMapBaseLinear R X (f ≫ g) i =
      (cohomologyMapBaseLinear R X g i).comp (cohomologyMapBaseLinear R X f i) := by
  apply LinearMap.ext
  exact (cohomologyFunctor X i).map_comp_apply f g

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_zero
    (M N : X.Modules) (i : ℕ) :
    cohomologyMapBaseLinear R X (0 : M ⟶ N) i = 0 := by
  apply LinearMap.ext
  intro x
  simp only [cohomologyMapBaseLinear_apply, LinearMap.zero_apply]
  rw [Functor.map_zero]
  rfl

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_add
    (f g : M ⟶ N) (i : ℕ) :
    cohomologyMapBaseLinear R X (f + g) i =
      cohomologyMapBaseLinear R X f i + cohomologyMapBaseLinear R X g i := by
  apply LinearMap.ext
  intro x
  simp only [cohomologyMapBaseLinear_apply, LinearMap.add_apply]
  rw [Functor.map_add]
  rfl

/-- The induced map on cohomology of a finite sum of morphisms of coefficient sheaves is the sum
of the induced maps. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_sum
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (i : ℕ) :
    cohomologyMapBaseLinear R X (∑ j ∈ s, f j) i = ∑ j ∈ s, cohomologyMapBaseLinear R X (f j) i :=
  map_sum (AddMonoidHom.mk' (cohomologyMapBaseLinear R X · i)
    fun g h ↦ cohomologyMapBaseLinear_add R X g h i) f s

variable {X} in
/-- An isomorphism of sheaves of modules on a scheme over a commutative ring induces a linear
equivalence over the base ring on cohomology. -/
def _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso
    (e : M ≅ N) (i : ℕ) :
    Cohomology M i ≃ₗ[R] Cohomology N i :=
  LinearEquiv.ofLinearMap (cohomologyMapBaseLinear R X e.hom i)
    (cohomologyMapBaseLinear R X e.inv i)
    (by rw [← cohomologyMapBaseLinear_comp, e.inv_hom_id, cohomologyMapBaseLinear_id])
    (by rw [← cohomologyMapBaseLinear_comp, e.hom_inv_id, cohomologyMapBaseLinear_id])

variable {X} in
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply
    (e : M ≅ N) (i : ℕ) (x : Cohomology M i) :
    cohomologyBaseLinearEquivOfIso R e i x = cohomologyMapBaseLinear R X e.hom i x := by
  rfl

variable {X} in
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso_symm_apply
    (e : M ≅ N) (i : ℕ) (x : Cohomology N i) :
    (cohomologyBaseLinearEquivOfIso R e i).symm x = cohomologyMapBaseLinear R X e.inv i x := by
  rfl

/-- Global functions act on cohomology compatibly with the base ring, where the base ring acts on
global functions through `Scheme.baseRingToStructurePresheaf`, as it does on local sections in
`Scheme.Modules.isScalarTower_sections`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.isScalarTower_cohomology (M : X.Modules) (i : ℕ) :
    letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    IsScalarTower R Γ(X, ⊤) (Cohomology M i) :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  .of_algebraMap_smul fun r x ↦ by
    rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
      CommRingCat.hom_ofHom, base_smul_cohomology]

section ScalarTower

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [X.Over (Spec (.of S))]

/-- If the structure morphism of `X` to `Spec R` factors through `Spec S`, then the action of `R`
on the cohomology of a sheaf of modules on `X` is the restriction of the action of `S`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.isScalarTower_cohomology_of_comp_eq
    (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      (X ↘ Spec (.of R))) (M : X.Modules) (i : ℕ) :
    IsScalarTower R S (Cohomology M i) :=
  .of_algebraMap_smul fun r x ↦ by
    -- On global functions, `R` acts through `S`.
    have hr := X.baseRingToStructurePresheaf_app_algebraMap h ⊤ r
    rw [Scheme.baseRingToStructurePresheaf_app_top,
      Scheme.baseRingToStructurePresheaf_app_top] at hr
    rw [base_smul_cohomology, base_smul_cohomology]
    exact congrArg (· • x) hr

end ScalarTower

/-- For a scheme over a commutative ring, the canonical identification of zeroth cohomology with
global sections is linear over the base ring. -/
def _root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv
    (M : X.Modules) :
    Cohomology M 0 ≃ₗ[R] Γ(M, ⊤) where
  __ := (cohomologyZeroLinearEquiv M).toAddEquiv
  map_smul' r x := by
    simp only [base_smul_cohomology, base_smul_globalSections, RingHom.id_apply]
    exact (cohomologyZeroLinearEquiv M).map_smul (baseRingToGlobalSections R X r) x

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply
    (M : X.Modules) (x : Cohomology M 0) :
    cohomologyZeroBaseLinearEquiv R X M x = cohomologyZeroEquiv M x := by
  exact cohomologyZeroLinearEquiv_apply M x

/-- The inverse base-linear comparison is the additive section-to-cohomology map. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv_symm_apply
    (M : X.Modules) (s : Γ(M, ⊤)) :
    (cohomologyZeroBaseLinearEquiv R X M).symm s = (cohomologyZeroEquiv M).symm s := by
  apply (cohomologyZeroBaseLinearEquiv R X M).injective
  rw [LinearEquiv.apply_symm_apply, cohomologyZeroBaseLinearEquiv_apply,
    AddEquiv.apply_symm_apply]

/-- The base-linear identification of degree-zero cohomology with global sections is natural in
the coefficient sheaf: it carries the degree-zero cohomology map of `f` to the global-sections
map of `f`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality
    (f : M ⟶ N) (x : Cohomology M 0) :
    cohomologyZeroBaseLinearEquiv R X N (cohomologyMapBaseLinear R X f 0 x) =
      f.app ⊤ (cohomologyZeroBaseLinearEquiv R X M x) := by
  rw [cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroBaseLinearEquiv_apply,
    cohomologyMapBaseLinear_apply]
  exact cohomologyZeroEquiv_naturality f x

/-- Positive rank of zeroth cohomology over the base gives a nonzero global section.
No properness or coherence assumption is needed in this direction. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_ne_zero_of_finrank_cohomology_zero_pos
    (R : Type u) [CommRing R] [Nontrivial R] {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (M : Y.Modules)
    (h : 0 < Module.finrank R (Cohomology M 0)) :
    ∃ s : Γ(M, ⊤), s ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos h
  obtain ⟨v, hv⟩ := exists_ne (0 : Cohomology M 0)
  exact ⟨cohomologyZeroEquiv M v, (AddEquiv.map_ne_zero_iff _).mpr hv⟩

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
