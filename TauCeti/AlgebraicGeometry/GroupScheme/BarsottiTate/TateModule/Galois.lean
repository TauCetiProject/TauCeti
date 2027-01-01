/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.TateModule.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois

/-!
# The Galois action on the Tate module of a Barsotti–Tate group

Let `G` be a Barsotti–Tate group over `Spec K` and `L` a commutative `K`-algebra. The
automorphisms of `L` over `K` act on the group `G(L)` of `L`-valued points, and so on the Tate
module `T_p(G)` at `L`, by `ℤ_p`-linear maps. On the level `Gᵥ` this is the action on the
`L`-valued points of the scheme `Gᵥ`. Homomorphisms of Barsotti–Tate groups give equivariant maps,
and the action is natural in `L` and compatible with base change.
If `L/K` is an extension of fields, then the stabilisers of the points are open, since the levels
are finite over `K`, and the action on the Tate module is continuous. The extension need not be
algebraic.

For a separable closure `L` of `K` this is the Galois representation `T_p(G)`. For a Barsotti–Tate
group over another base `S` and a point `s : Spec K ⟶ S`, such as the generic point of the spectrum
of a domain, one applies this to the base change along `s`, whose Tate module is that of `G` by
`TauCeti.AlgebraicGeometry.BarsottiTate.tateModuleBaseChangeEquiv`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.galoisAction`: the action on the points.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateModuleGaloisRepresentation`: the representation on the
  Tate module.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.continuous_tateModuleGaloisRepresentation_apply`: the
  action on the Tate module is jointly continuous.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tateMap_tateModuleGaloisRepresentation`: homomorphisms of
  Barsotti–Tate groups give equivariant maps of Tate modules.
* `TauCeti.AlgebraicGeometry.BarsottiTate.tatePrecomp_tateModuleGaloisRepresentation` and
  `TauCeti.AlgebraicGeometry.BarsottiTate.tateModuleBaseChangeEquiv_tateModuleGaloisRepresentation`:
  the representation is natural in the algebra of values and compatible with base change.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.4.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {p h h' : ℕ}

section Action

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]

namespace Points

variable {G : BarsottiTate (Spec (.of K)) p h} {H : BarsottiTate (Spec (.of K)) p h'}

/-- An automorphism of a `K`-algebra `L` over `K` acts on the `L`-valued points of a Barsotti–Tate
group over `K` by composition with its spectrum. -/
noncomputable scoped instance galoisSMul :
    SMul (L ≃ₐ[K] L) (G.Points (Over.mk (Spec.algebraMap K L))) where
  smul σ := precomp (specOverMap σ.toAlgHom)

/-- The Galois action on the points of a Barsotti–Tate group is the map of points given by the
spectrum of the automorphism. -/
theorem smul_eq_precomp (σ : L ≃ₐ[K] L) (x : G.Points (Over.mk (Spec.algebraMap K L))) :
    σ • x = precomp (specOverMap σ.toAlgHom) x :=
  (rfl)

/-- **The Galois action on the points of a Barsotti–Tate group** over `K` with values in a
`K`-algebra `L` is an action by group automorphisms. -/
noncomputable scoped instance galoisAction :
    DistribMulAction (L ≃ₐ[K] L) (G.Points (Over.mk (Spec.algebraMap K L))) where
  one_smul x := by
    have h : (1 : L ≃ₐ[K] L).toAlgHom = AlgHom.id K L := by ext; simp
    rw [smul_eq_precomp, h, specOverMap_id, precomp_id, AddMonoidHom.id_apply]
  mul_smul σ τ x := by
    have h : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := by ext; simp
    simp only [smul_eq_precomp, h, specOverMap_comp, precomp_comp, AddMonoidHom.comp_apply]
  smul_zero _ := by rw [smul_eq_precomp, map_zero]
  smul_add _ _ _ := by simp only [smul_eq_precomp, map_add]

/-- **On a level, the Galois action is the action on the `L`-valued points** of the scheme `Gᵥ`. -/
@[simp]
theorem smul_ofLevel (σ : L ≃ₐ[K] L) {v : ℕ}
    (y : Additive (Over.mk (Spec.algebraMap K L) ⟶ (G.level v).toOver)) :
    σ • ofLevel v y = ofLevel v (.ofMul (σ • y.toMul)) := by
  rw [smul_eq_precomp, precomp_ofLevel]
  congr 2
  apply Over.OverMorphism.ext
  simp

/-- The map of points of a homomorphism of Barsotti–Tate groups is equivariant. -/
@[simp]
theorem map_smul (f : Hom G H) (σ : L ≃ₐ[K] L) (x : G.Points (Over.mk (Spec.algebraMap K L))) :
    map _ f (σ • x) = σ • map _ f x := by
  rw [smul_eq_precomp, smul_eq_precomp, map_precomp]

/-- **The Galois action is natural in the algebra of values**: if a homomorphism `φ : L → M` of
`K`-algebras intertwines the automorphisms `σ` of `L` and `τ` of `M`, then the map `G(L) → G(M)`
intertwines their actions. -/
theorem precomp_specOverMap_smul {M : Type u} [CommRing M] [Algebra K M] {φ : L →ₐ[K] M}
    {σ : L ≃ₐ[K] L} {τ : M ≃ₐ[K] M} (hφ : φ.comp σ.toAlgHom = τ.toAlgHom.comp φ)
    (x : G.Points (Over.mk (Spec.algebraMap K L))) :
    precomp (specOverMap φ) (σ • x) = τ • precomp (specOverMap φ) x := by
  simp only [smul_eq_precomp, ← AddMonoidHom.comp_apply, ← precomp_comp, ← specOverMap_comp, hφ]

end Points

open scoped TauCeti.TateModule Points

variable (G : BarsottiTate (Spec (.of K)) p h) [Fact p.Prime]

variable (L) in
/-- **The Galois representation on the Tate module of a Barsotti–Tate group** over `K`: the
automorphisms of a `K`-algebra `L` act `ℤ_p`-linearly on the Tate module at `L`. The classical
case is that `L` is a separable closure of the field `K`. -/
noncomputable def tateModuleGaloisRepresentation :
    Representation ℤ_[p] (L ≃ₐ[K] L) (G.tateModule (Over.mk (Spec.algebraMap K L))) :=
  .ofDistribMulAction _ _ _

variable {G}

/-- The Galois representation is the action on the Tate module that is induced by the action on the
points. -/
theorem tateModuleGaloisRepresentation_apply (σ : L ≃ₐ[K] L)
    (x : G.tateModule (Over.mk (Spec.algebraMap K L))) :
    G.tateModuleGaloisRepresentation L σ x = σ • x :=
  (rfl)

/-- The automorphism `σ` of `L` acts on the Tate module by the map that its spectrum induces. -/
theorem tateModuleGaloisRepresentation_eq_tatePrecomp (σ : L ≃ₐ[K] L) :
    G.tateModuleGaloisRepresentation L σ = tatePrecomp (specOverMap σ.toAlgHom) :=
  LinearMap.ext fun x ↦ by
    rw [tateModuleGaloisRepresentation_apply, tatePrecomp_apply, TateModule.smul_eq_map]
    exact congrArg (TateModule.map · x) (AddMonoidHom.ext (Points.smul_eq_precomp σ))

/-- On the level `Gᵥ`, the Galois representation is the action on the `L`-valued points of the
scheme `Gᵥ`. -/
@[simp]
theorem tateProj_tateModuleGaloisRepresentation (σ : L ≃ₐ[K] L) (v : ℕ)
    (x : G.tateModule (Over.mk (Spec.algebraMap K L))) :
    tateProj v (G.tateModuleGaloisRepresentation L σ x) = .ofMul (σ • (tateProj v x).toMul) := by
  refine Points.ofLevel_injective v ?_
  rw [ofLevel_tateProj, tateModuleGaloisRepresentation_apply, TateModule.coe_proj_smul,
    ← ofLevel_tateProj, Points.smul_ofLevel]

/-- **The map of Tate modules of a homomorphism of Barsotti–Tate groups is Galois-equivariant.** -/
@[simp]
theorem tateMap_tateModuleGaloisRepresentation {H : BarsottiTate (Spec (.of K)) p h'} (f : Hom G H)
    (σ : L ≃ₐ[K] L) (x : G.tateModule (Over.mk (Spec.algebraMap K L))) :
    tateMap _ f (G.tateModuleGaloisRepresentation L σ x) =
      H.tateModuleGaloisRepresentation L σ (tateMap _ f x) := by
  rw [tateMap_apply, tateMap_apply, tateModuleGaloisRepresentation_apply,
    tateModuleGaloisRepresentation_apply]
  exact TateModule.map_smul_of_equivariant (Points.map_smul f σ) x

/-- **The Galois representation is natural in the algebra of values**: if a homomorphism
`φ : L → M` of `K`-algebras intertwines the automorphisms `σ` of `L` and `τ` of `M`, then the map of
Tate modules from `L` to `M` intertwines their actions. -/
theorem tatePrecomp_tateModuleGaloisRepresentation {M : Type u} [CommRing M] [Algebra K M]
    {φ : L →ₐ[K] M} {σ : L ≃ₐ[K] L} {τ : M ≃ₐ[K] M} (hφ : φ.comp σ.toAlgHom = τ.toAlgHom.comp φ)
    (x : G.tateModule (Over.mk (Spec.algebraMap K L))) :
    tatePrecomp (specOverMap φ) (G.tateModuleGaloisRepresentation L σ x) =
      G.tateModuleGaloisRepresentation M τ (tatePrecomp (specOverMap φ) x) := by
  simp only [tateModuleGaloisRepresentation_eq_tatePrecomp, ← LinearMap.comp_apply,
    ← tatePrecomp_comp, ← specOverMap_comp, hφ]

/-- **The Galois representation is compatible with base change**: for `K → K' → L`, the
automorphisms of `L` over `K'` act on the Tate module of the base change of `G` to `K'` as they act,
by restriction of scalars to `K`, on the Tate module of `G`. -/
theorem tateModuleBaseChangeEquiv_tateModuleGaloisRepresentation {K' : Type u} [CommRing K']
    [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L] (σ : L ≃ₐ[K'] L)
    (x : (G.baseChange (Spec.algebraMap K K')).tateModule (Over.mk (Spec.algebraMap K' L))) :
    tatePrecomp (overMapObjOverMkIsoOverMk K K' L).inv (tateModuleBaseChangeEquiv G _ _
        ((G.baseChange (Spec.algebraMap K K')).tateModuleGaloisRepresentation L σ x)) =
      G.tateModuleGaloisRepresentation L (σ.restrictScalars K)
        (tatePrecomp (overMapObjOverMkIsoOverMk K K' L).inv
          (tateModuleBaseChangeEquiv G _ _ x)) := by
  have hσ : ((σ.restrictScalars K : L ≃ₐ[K] L) : L →+* L) = (σ : L →+* L) :=
    RingHom.ext fun a ↦ AlgEquiv.restrictScalars_apply K σ a
  ext v
  simp [hσ]

end Action

section Continuity

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : BarsottiTate (Spec (.of K)) p h)

open scoped TauCeti.TateModule Points

variable {G} in
/-- The orbit map `σ ↦ σ • x` of a point of a Barsotti–Tate group over a field, with values in an
extension of the field, is locally constant for the Krull topology. -/
theorem Points.isLocallyConstant_smul (x : G.Points (Over.mk (Spec.algebraMap K L))) :
    IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ σ • x := by
  obtain ⟨v, y, rfl⟩ := exists_ofLevel_eq x
  have : IsFinite (G.level v).toOver.hom := by simpa only [Over.mk_hom] using (G.level v).finite
  simp only [smul_ofLevel]
  exact (Over.isLocallyConstant_pointGaloisAction_of_locallyQuasiFinite _ y.toMul).comp
    fun z ↦ ofLevel v (.ofMul z)

/-- **The Galois action on the Tate module is continuous**: for a Barsotti–Tate group over a field
`K` and an extension `L` of `K`, which need not be algebraic, the action of the automorphisms of
`L` over `K` on the Tate module at `L` is jointly continuous for the Krull topology and the
inverse-limit topology. -/
theorem continuous_tateModuleGaloisRepresentation_apply [Fact p.Prime] :
    Continuous fun q : (L ≃ₐ[K] L) × G.tateModule (Over.mk (Spec.algebraMap K L)) ↦
      G.tateModuleGaloisRepresentation L q.1 q.2 :=
  (TateModule.continuous_map_apply (f := DistribSMul.toAddMonoidHom (G.Points _)) fun _ x ↦ by
    simpa only [DistribSMul.toAddMonoidHom_apply] using
      Points.isLocallyConstant_smul x.val).congr fun q ↦ by
    rw [tateModuleGaloisRepresentation_apply, TateModule.smul_eq_map]

end Continuity

end TauCeti.AlgebraicGeometry.BarsottiTate
