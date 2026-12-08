/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.Invertible

/-!
# Morphisms of continuation systems and cofinal reindexing

A continuation system over a preorder `ι` (`TauCeti.ContinuationSystem`) is the algebraic shape of
the Floer complexes of Hamiltonians of increasing slopes and their continuation maps; its direct
limit of cohomology is symplectic homology. This file sets up the maps between such direct limits.

A **morphism** `φ : S ⟶ S'` of continuation systems over `ι` is a continuation cocycle
`σ i : m i → m' i` at each `i` such that, for `i ≤ j`, the two composites `ν hij ≫ σ j` and
`σ i ≫ ν' hij` are joined by a parametrized cocycle. Composition is the matrix product of the
continuation cocycles, so continuation systems over `ι` form a category; the whiskering of
parametrized cocycles by continuation cocycles (`TauCeti.ParametrizedCocycle.compRight`,
`TauCeti.ParametrizedCocycle.compLeft`) makes the composite commute up to homotopy again. A
morphism induces, for every differential graded right module, a natural transformation between
the cohomology functors (`TauCeti.ContinuationSystem.homologyMap`), functorially, and hence a map
between the direct limits. Morphisms whose continuation cocycles are joined by parametrized
cocycles induce the same maps, so a morphism with an inverse up to such homotopies induces
isomorphisms. The identity morphism induces the identity
(`TauCeti.ContinuationSystem.homologyMap_id`), so by
`TauCeti.ContinuationSystem.homologyMap_eq_of_nonempty` so does any morphism joined to it by
parametrized cocycles. The Viterbo transfer of an exact embedding of Liouville domains is the
direct limit of such a morphism, from the system of the larger domain to a reindexing of that of
the smaller one.

A family of bijections `e i : S.P i ≃ S'.P i` of the generators carrying the gradings, the
twisting cocycles and the continuation cocycles of `S` to those of `S'` is a morphism by its
permutation matrices (`TauCeti.ContinuationSystem.homOfEquiv`), with the morphism of the inverse
bijections (`TauCeti.ContinuationSystem.homOfEquivSymm`) as its inverse, so it induces
isomorphisms of cohomology functors
(`TauCeti.ContinuationSystem.homologyIsoOfEquiv`).

A continuation system over `ι'` restricts along a monotone map `f : ι →o ι'`
(`TauCeti.ContinuationSystem.comap`), with cohomology functors the composites with `f`. When
`f` is **inflationary**, `i ≤ f i`, the continuation cocycles `ν (i ≤ f i)` form a morphism
`S ⟶ S.comap f` (`TauCeti.ContinuationSystem.toComap`). Followed by the comparison of direct
limits `TauCeti.ContinuationSystem.colimitPreComap`, Mathlib's `colimit.pre`, its direct limit is
the identity (`TauCeti.ContinuationSystem.colimMap_homologyMap_toComap_comp_colimitPreComap`). So
when the functor of `f` is moreover final (`CategoryTheory.Functor.Final`), for example when `ι` is
directed and the image of `f` is cofinal, the direct limit of `S` is computed by the subsystem
along `f` through the continuation maps
(`TauCeti.ContinuationSystem.isIso_colimMap_homologyMap_toComap`): symplectic homology may be
computed along any cofinal sequence of slopes.

## Main definitions

* `TauCeti.ContinuationSystem.Hom`: morphisms of continuation systems, and the category of
  continuation systems over `ι`.
* `TauCeti.ContinuationSystem.homologyMap`: the natural transformation of cohomology functors
  induced by a morphism.
* `TauCeti.ContinuationSystem.homOfEquiv`: the morphism of a family of bijections of the
  generators preserving all the data.
* `TauCeti.ContinuationSystem.homOfEquivSymm`: the morphism of the inverse bijections.
* `TauCeti.ContinuationSystem.homologyIsoOfEquiv`: the isomorphism of cohomology functors it
  induces.
* `TauCeti.ContinuationSystem.comap`: the restriction of a continuation system along a monotone
  map.
* `TauCeti.ContinuationSystem.colimitPreComap`: the comparison of the direct limit of a restriction
  with that of the system.
* `TauCeti.ContinuationSystem.toComap`: the morphism `S ⟶ S.comap f` of continuation cocycles, for
  an inflationary `f`.

## Main results

* `TauCeti.ContinuationSystem.homologyMap_id`, `TauCeti.ContinuationSystem.homologyMap_comp`:
  the induced maps are functorial.
* `TauCeti.ContinuationSystem.homologyMap_eq_of_nonempty`: morphisms joined by parametrized
  cocycles induce the same maps.
* `TauCeti.ContinuationSystem.isIso_homologyMap`: a morphism with an inverse up to parametrized
  cocycles induces isomorphisms.
* `TauCeti.ContinuationSystem.colimMap_homologyMap_toComap_comp_colimitPreComap`: the
  continuation maps to a reindexing along an inflationary map, followed by the comparison of
  direct limits, induce the identity of the direct limit.
* `TauCeti.ContinuationSystem.isIso_colimMap_homologyMap_toComap`: along an inflationary map whose
  functor is final they induce an isomorphism of direct limits.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, symplectic homology with DG
  coefficients as a direct limit over slopes, and Proposition 3.46.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3, the direct limit over slopes, and §7(7a), the Viterbo transfer.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w w' uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace ContinuationSystem

variable {h : IsDGAlgebra 𝒜 d} {ι : Type w} [Preorder ι]

/-! ### Morphisms -/

/-- A **morphism of continuation systems** `S → S'` over the same preorder `ι`: a continuation
cocycle `σ i : m i → m' i` at each `i`, such that for `i ≤ j` the composites of `ν hij` and `σ j`
and of `σ i` and `ν' hij` are joined by a parametrized cocycle. -/
structure Hom (S S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) where
  /-- The continuation cocycle at `i`. -/
  σ : ∀ i, ContinuationCocycle (S.m i) (S'.m i)
  /-- The continuation cocycles commute with those of the systems, up to parametrized
  cocycles. -/
  nonempty_comm : ∀ ⦃i j : ι⦄ (hij : i ≤ j),
    Nonempty (ParametrizedCocycle ((S.ν hij).comp h (σ j)) ((σ i).comp h (S'.ν hij)))

namespace Hom

variable {S S' S'' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}

@[ext]
theorem ext {φ ψ : Hom S S'} (hσ : ∀ i, φ.σ i = ψ.σ i) : φ = ψ := by
  obtain ⟨σ, _⟩ := φ
  obtain ⟨σ', _⟩ := ψ
  obtain rfl : σ = σ' := funext hσ
  rfl

variable (S) in
/-- The identity morphism of a continuation system: the Kronecker cocycles. -/
def id : Hom S S where
  σ i := ContinuationCocycle.refl h.map_one_eq_zero (S.m i)
  nonempty_comm _ _ _ := ⟨ParametrizedCocycle.ofEq (by
    rw [ContinuationCocycle.comp_refl, ContinuationCocycle.refl_comp])⟩

/-- The composite of morphisms of continuation systems: the composites of their continuation
cocycles. -/
def comp (φ : Hom S S') (ψ : Hom S' S'') : Hom S S'' where
  σ i := (φ.σ i).comp h (ψ.σ i)
  nonempty_comm i j hij := by
    obtain ⟨η₁⟩ := φ.nonempty_comm hij
    obtain ⟨η₂⟩ := ψ.nonempty_comm hij
    -- `ν ≫ (σ ≫ τ) = (ν ≫ σ) ≫ τ ~ (σ ≫ ν') ≫ τ = σ ≫ (ν' ≫ τ) ~ σ ≫ (τ ≫ ν'') = (σ ≫ τ) ≫ ν''`
    exact ⟨(ParametrizedCocycle.ofEq (ContinuationCocycle.comp_assoc h _ _ _).symm).trans <|
      (η₁.compRight h (ψ.σ j)).trans <|
        (ParametrizedCocycle.ofEq (ContinuationCocycle.comp_assoc h _ _ _)).trans <|
          (η₂.compLeft h (φ.σ i)).trans <|
            ParametrizedCocycle.ofEq (ContinuationCocycle.comp_assoc h _ _ _).symm⟩

@[simp]
theorem id_σ (i : ι) : (id S).σ i = ContinuationCocycle.refl h.map_one_eq_zero (S.m i) :=
  (rfl)

@[simp]
theorem comp_σ (φ : Hom S S') (ψ : Hom S' S'') (i : ι) :
    (φ.comp ψ).σ i = (φ.σ i).comp h (ψ.σ i) :=
  (rfl)

end Hom

instance : Category (ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext fun _ ↦ by rw [Hom.comp_σ, Hom.id_σ, ContinuationCocycle.refl_comp]
  comp_id _ := Hom.ext fun _ ↦ by rw [Hom.comp_σ, Hom.id_σ, ContinuationCocycle.comp_refl]
  assoc _ _ _ := Hom.ext fun _ ↦ by
    rw [Hom.comp_σ, Hom.comp_σ, Hom.comp_σ, Hom.comp_σ, ContinuationCocycle.comp_assoc]

variable {S S' S'' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι}

@[ext]
theorem hom_ext {φ ψ : S ⟶ S'} (hσ : ∀ i, φ.σ i = ψ.σ i) : φ = ψ :=
  Hom.ext hσ

@[simp]
theorem id_σ (i : ι) : Hom.σ (𝟙 S) i = ContinuationCocycle.refl h.map_one_eq_zero (S.m i) :=
  Hom.id_σ i

/-- **The squares of the identity morphism commute on the nose**: they are joined by a
parametrized cocycle with vanishing entries. -/
theorem exists_parametrizedCocycle_id_comm {i j : ι} (hij : i ≤ j) :
    ∃ η : ParametrizedCocycle ((S.ν hij).comp h ((𝟙 S : S ⟶ S).σ j))
      (((𝟙 S : S ⟶ S).σ i).comp h (S.ν hij)), η.h = 0 :=
  ⟨ParametrizedCocycle.ofEq (by
    rw [id_σ, id_σ, ContinuationCocycle.comp_refl, ContinuationCocycle.refl_comp]),
    ParametrizedCocycle.ofEq_h _⟩

@[simp]
theorem comp_σ (φ : S ⟶ S') (ψ : S' ⟶ S'') (i : ι) :
    Hom.σ (φ ≫ ψ) i = (φ.σ i).comp h (ψ.σ i) :=
  Hom.comp_σ φ ψ i

/-! ### The maps of cohomology functors -/

/-- **The maps of cohomology functors induced by a morphism of continuation systems**: the maps
induced on cohomology by its continuation cocycles, natural in `i` because the squares with the
continuation cocycles of the systems commute up to parametrized cocycles. -/
noncomputable def homologyMap (φ : S ⟶ S') (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    S.homologyFunctor hM n ⟶ S'.homologyFunctor hM n where
  app i := HomologicalComplex.homologyMap ((φ.σ i).continuationHom hM) n
  naturality _ _ g := by
    obtain ⟨η⟩ := φ.nonempty_comm (leOfHom g)
    have hη := (η.homotopy hM).homologyMap_eq n
    rw [ContinuationCocycle.continuationHom_comp, ContinuationCocycle.continuationHom_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hη
    rw [homologyFunctor_map, homologyFunctor_map]
    exact hη.symm

@[simp]
theorem homologyMap_app (φ : S ⟶ S') (hM : IsDGRightModule h ℳ dM) (n : ℤ) (i : ι) :
    (homologyMap φ hM n).app i = HomologicalComplex.homologyMap ((φ.σ i).continuationHom hM) n :=
  (rfl)

/-- The identity morphism induces the identity of cohomology functors. -/
@[simp]
theorem homologyMap_id (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    homologyMap (𝟙 S) hM n = 𝟙 _ := by
  ext i : 2
  rw [homologyMap_app, id_σ, ContinuationCocycle.continuationHom_refl,
    HomologicalComplex.homologyMap_id, NatTrans.id_app]
  -- The objects of the cohomology functor are the cohomology of the twisted complexes only up to
  -- unfolding `homologyFunctor`, so the two identities agree by definition.
  rfl

/-- The map induced by a composite of morphisms is the composite of the induced maps. -/
@[simp, reassoc]
theorem homologyMap_comp (φ : S ⟶ S') (ψ : S' ⟶ S'') (hM : IsDGRightModule h ℳ dM)
    (n : ℤ) :
    homologyMap (φ ≫ ψ) hM n = homologyMap φ hM n ≫ homologyMap ψ hM n := by
  ext i : 2
  rw [homologyMap_app, comp_σ, ContinuationCocycle.continuationHom_comp,
    HomologicalComplex.homologyMap_comp, NatTrans.comp_app]
  -- As in `homologyMap_id`, the composites agree by unfolding `homologyFunctor`.
  rfl

/-- **Homotopic morphisms induce the same maps**: morphisms whose continuation cocycles are joined
by parametrized cocycles at each `i` induce the same maps of cohomology functors. -/
theorem homologyMap_eq_of_nonempty {φ ψ : S ⟶ S'}
    (hφψ : ∀ i, Nonempty (ParametrizedCocycle (φ.σ i) (ψ.σ i))) (hM : IsDGRightModule h ℳ dM)
    (n : ℤ) :
    homologyMap φ hM n = homologyMap ψ hM n := by
  ext i : 2
  obtain ⟨η⟩ := hφψ i
  rw [homologyMap_app, homologyMap_app]
  exact ((η.homotopy hM).homologyMap_eq n).symm

/-- **A morphism with an inverse up to homotopy induces isomorphisms**: if the composites of
`φ : S ⟶ S'` and `ψ : S' ⟶ S` in both orders are joined by parametrized cocycles to the
identities, then `φ` induces an isomorphism of cohomology functors, so of their direct limits. -/
theorem isIso_homologyMap (φ : S ⟶ S') (ψ : S' ⟶ S)
    (hφψ : ∀ i, Nonempty (ParametrizedCocycle ((φ.σ i).comp h (ψ.σ i))
      (ContinuationCocycle.refl h.map_one_eq_zero (S.m i))))
    (hψφ : ∀ i, Nonempty (ParametrizedCocycle ((ψ.σ i).comp h (φ.σ i))
      (ContinuationCocycle.refl h.map_one_eq_zero (S'.m i))))
    (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    IsIso (homologyMap φ hM n) :=
  ⟨homologyMap ψ hM n, by
    rw [← homologyMap_comp, homologyMap_eq_of_nonempty (ψ := 𝟙 S) (by simpa using hφψ) hM,
      homologyMap_id], by
    rw [← homologyMap_comp, homologyMap_eq_of_nonempty (ψ := 𝟙 S') (by simpa using hψφ) hM,
      homologyMap_id]⟩

/-! ### Bijections of the generators -/

section Equiv

variable (e : ∀ i, S.P i ≃ S'.P i) (hind : ∀ i x, S'.ind i (e i x) = S.ind i x)
  (hm : ∀ i x y, (S'.m i).m (e i x) (e i y) = (S.m i).m x y)
  (hν : ∀ ⦃i j : ι⦄ (hij : i ≤ j) x y, (S'.ν hij).ν (e i x) (e j y) = (S.ν hij).ν x y)
include hν

/-- The permutation matrices of bijections `e i` and `e j` intertwine continuation cocycles whose
entries correspond under them. -/
private theorem comp_ofEquiv_eq {i j : ι} (hij : i ≤ j) :
    (S.ν hij).comp h (ContinuationCocycle.ofEquiv h.map_one_eq_zero (e j) (hind j) (hm j)) =
      (ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i)).comp h
        (S'.ν hij) := by
  ext x y
  obtain ⟨y, rfl⟩ := (e j).surjective y
  simp [Matrix.mul_apply, hν hij]

/-- The **morphism of continuation systems of a bijection of the generators**: if bijections
`e i : S.P i ≃ S'.P i` carry the gradings, the twisting cocycles and the continuation cocycles of
`S` to those of `S'`, their permutation matrices form a morphism `S ⟶ S'`. -/
def homOfEquiv : S ⟶ S' where
  σ i := ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i)
  nonempty_comm _ _ hij := ⟨ParametrizedCocycle.ofEq (comp_ofEquiv_eq e hind hm hν hij)⟩

@[simp]
theorem homOfEquiv_σ (i : ι) :
    (homOfEquiv e hind hm hν).σ i =
      ContinuationCocycle.ofEquiv h.map_one_eq_zero (e i) (hind i) (hm i) :=
  (rfl)

/-- The morphism `S' ⟶ S` of the inverse bijections `(e i).symm`, which also preserve the
gradings, the twisting cocycles and the continuation cocycles. -/
def homOfEquivSymm : S' ⟶ S :=
  homOfEquiv (fun i ↦ (e i).symm) (fun i y ↦ by rw [← hind, Equiv.apply_symm_apply])
    (fun i x y ↦ by rw [← hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    fun i j hij x y ↦ by rw [← hν, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The morphisms of bijections of the generators and of their inverses compose to the identity
of `S`: the permutation matrices are mutually inverse. -/
@[reassoc (attr := simp)]
theorem homOfEquiv_comp_homOfEquivSymm :
    homOfEquiv e hind hm hν ≫ homOfEquivSymm e hind hm hν = 𝟙 S :=
  hom_ext fun i ↦ by simp [homOfEquivSymm, comp_σ, id_σ]

/-- The morphisms of the inverses of bijections of the generators and of the bijections compose
to the identity of `S'`: the permutation matrices are mutually inverse. -/
@[reassoc (attr := simp)]
theorem homOfEquivSymm_comp_homOfEquiv :
    homOfEquivSymm e hind hm hν ≫ homOfEquiv e hind hm hν = 𝟙 S' :=
  hom_ext fun i ↦ by simp [homOfEquivSymm, comp_σ, id_σ]

/-- The **isomorphism of cohomology functors of a bijection of the generators** preserving the
gradings, the twisting cocycles and the continuation cocycles: the maps induced by the morphisms
of the bijections `e i` and of their inverses. -/
noncomputable def homologyIsoOfEquiv (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    S.homologyFunctor hM n ≅ S'.homologyFunctor hM n where
  hom := homologyMap (homOfEquiv e hind hm hν) hM n
  inv := homologyMap (homOfEquivSymm e hind hm hν) hM n
  hom_inv_id := by
    rw [← homologyMap_comp, homOfEquiv_comp_homOfEquivSymm, homologyMap_id]
  inv_hom_id := by
    rw [← homologyMap_comp, homOfEquivSymm_comp_homOfEquiv, homologyMap_id]

@[simp]
theorem homologyIsoOfEquiv_hom (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    (homologyIsoOfEquiv e hind hm hν hM n).hom = homologyMap (homOfEquiv e hind hm hν) hM n :=
  (rfl)

@[simp]
theorem homologyIsoOfEquiv_inv (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    (homologyIsoOfEquiv e hind hm hν hM n).inv = homologyMap (homOfEquivSymm e hind hm hν) hM n :=
  (rfl)

/-- A bijection of the generators preserving all the data induces isomorphisms of cohomology
functors. -/
theorem isIso_homologyMap_homOfEquiv (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    IsIso (homologyMap (homOfEquiv e hind hm hν) hM n) :=
  (homologyIsoOfEquiv e hind hm hν hM n).isIso_hom

end Equiv

/-! ### Reindexing -/

variable {ι' : Type w'} [Preorder ι']

/-- The **restriction of a continuation system along a monotone map** `f : ι →o ι'`: the twisting
cocycle `m (f i)` at `i` and the continuation cocycles `ν (f i ≤ f j)`. The body is exposed: its
generators and twisting cocycles are those of the system at `f i`. -/
@[expose]
def comap (S : ContinuationSystem.{w', uR, uA, uP} 𝒜 d h ι') (f : ι →o ι') :
    ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι where
  P i := S.P (f i)
  ind i := S.ind (f i)
  m i := S.m (f i)
  ν _ _ hij := S.ν (f.monotone hij)
  nonempty_refl i := S.nonempty_refl (f i)
  nonempty_comp _ _ _ hij hjk := S.nonempty_comp (f.monotone hij) (f.monotone hjk)

section Comap

variable (S : ContinuationSystem.{w', uR, uA, uP} 𝒜 d h ι') (f : ι →o ι')

@[simp]
theorem comap_P (i : ι) : (S.comap f).P i = S.P (f i) :=
  (rfl)

@[simp]
theorem comap_ind (i : ι) : (S.comap f).ind i = S.ind (f i) :=
  (rfl)

@[simp]
theorem comap_m (i : ι) : (S.comap f).m i = S.m (f i) :=
  (rfl)

@[simp]
theorem comap_ν {i j : ι} (hij : i ≤ j) : (S.comap f).ν hij = S.ν (f.monotone hij) :=
  (rfl)

/-- The cohomology functor of the restriction along `f` is the composite with `f`. -/
theorem homologyFunctor_comap (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    (S.comap f).homologyFunctor hM n = f.monotone.functor ⋙ S.homologyFunctor hM n :=
  (rfl)

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasColimitsOfShape ι' (ModuleCat.{max uP uM} R)]

/-- The **comparison of direct limits** of the restriction along `f` and of the system itself:
Mathlib's `colimit.pre`, through `homologyFunctor_comap`. -/
noncomputable def colimitPreComap (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    colimit ((S.comap f).homologyFunctor hM n) ⟶ colimit (S.homologyFunctor hM n) :=
  colimit.pre (S.homologyFunctor hM n) f.monotone.functor

@[reassoc (attr := simp)]
theorem ι_colimitPreComap (hM : IsDGRightModule h ℳ dM) (n : ℤ) (i : ι) :
    colimit.ι ((S.comap f).homologyFunctor hM n) i ≫ S.colimitPreComap f hM n =
      colimit.ι (S.homologyFunctor hM n) (f i) :=
  colimit.ι_pre (S.homologyFunctor hM n) f.monotone.functor i

/-- Along a monotone map whose functor is final (`Functor.Final`), for example when `ι` is
directed and the image of `f` is cofinal in `ι'`, the comparison of direct limits is an
isomorphism. -/
instance isIso_colimitPreComap [f.monotone.functor.Final] (hM : IsDGRightModule h ℳ dM)
    (n : ℤ) :
    IsIso (S.colimitPreComap f hM n) :=
  Functor.Final.colimit_pre_isIso f.monotone.functor

end Comap

/-- **Restriction along a monotone map keeps the actions non-increasing**: the actions
`act (f i)` on the restriction of `S` along `f` are not raised. -/
theorem IsActionNonincreasing.comap {Γ : Type*} [LinearOrder Γ]
    {S : ContinuationSystem.{w', uR, uA, uP} 𝒜 d h ι'} {act : ∀ i, S.P i → Γ}
    (hS : S.IsActionNonincreasing act) (f : ι →o ι') :
    (S.comap f).IsActionNonincreasing fun i ↦ act (f i) where
  m_eq_zero i := hS.m_eq_zero (f i)
  ν_eq_zero _ _ hij := hS.ν_eq_zero (f.monotone hij)
  exists_refl i := hS.exists_refl (f i)
  exists_comp _ _ _ hij hjk := hS.exists_comp (f.monotone hij) (f.monotone hjk)

section ToComap

variable (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (f : ι →o ι) (hf : ∀ i, i ≤ f i)

/-- For an inflationary monotone map `f`, `i ≤ f i`, the **continuation cocycles `ν (i ≤ f i)`
form a morphism** from a continuation system to its restriction along `f`. -/
def toComap : S ⟶ S.comap f where
  σ i := S.ν (hf i)
  nonempty_comm i j hij := by
    obtain ⟨η₁⟩ := S.nonempty_comp hij (hf j)
    obtain ⟨η₂⟩ := S.nonempty_comp (hf i) (f.monotone hij)
    exact ⟨η₁.trans η₂.symm⟩

@[simp]
theorem toComap_σ (i : ι) : (S.toComap f hf).σ i = S.ν (hf i) :=
  (rfl)

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- **Passing to a reindexed system along an inflationary map**: the direct limit of the
continuation maps `ν (i ≤ f i)`, followed by the comparison of the direct limit of the restriction
along `f` with that of the system, is the identity of the direct limit. -/
@[reassoc (attr := simp)]
theorem colimMap_homologyMap_toComap_comp_colimitPreComap (hM : IsDGRightModule h ℳ dM)
    (n : ℤ) :
    colimMap (homologyMap (S.toComap f hf) hM n) ≫ S.colimitPreComap f hM n = 𝟙 _ := by
  refine colimit.hom_ext fun i ↦ ?_
  rw [ι_colimMap_assoc, ι_colimitPreComap, homologyMap_app, toComap_σ]
  -- The map of `ν (i ≤ f i)` is the map of the cohomology functor along `i ≤ f i`
  -- (`homologyFunctor_map`), so this is the cocone condition of the colimit.
  exact (colimit.w (S.homologyFunctor hM n) (homOfLE (hf i))).trans (Category.comp_id _).symm

/-- **The direct limit along a cofinal sequence**: for an inflationary monotone map `f` whose
functor is final (`Functor.Final`), for example when `ι` is directed and the image of `f` is
cofinal, the continuation maps `ν (i ≤ f i)` induce an isomorphism from the direct limit
of a continuation system to the direct limit of its restriction along `f`. Its inverse is the
comparison of direct limits, by `colimMap_homologyMap_toComap_comp_colimitPreComap`. -/
theorem isIso_colimMap_homologyMap_toComap [f.monotone.functor.Final]
    (hM : IsDGRightModule h ℳ dM) (n : ℤ) :
    IsIso (colimMap (homologyMap (S.toComap f hf) hM n)) := by
  have : IsIso (colimMap (homologyMap (S.toComap f hf) hM n) ≫ S.colimitPreComap f hM n) := by
    rw [colimMap_homologyMap_toComap_comp_colimitPreComap]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (S.colimitPreComap f hM n)

end ToComap

end ContinuationSystem

end TauCeti
