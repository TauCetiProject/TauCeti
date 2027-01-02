/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Points
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois

/-!
# The Galois action on the points of a Barsotti–Tate group

Let `G` be a Barsotti–Tate group over `Spec K` and `L` a commutative `K`-algebra. The
automorphisms of `L` over `K` act on the group `G(L)` of `L`-valued points. On the level `Gᵥ` this
is the action on the `L`-valued points of the scheme `Gᵥ`. Homomorphisms of Barsotti–Tate groups
give equivariant maps, and the action is natural in `L`. If `L/K` is an extension of fields, which
need not be algebraic, then the orbit map of every point is locally constant, since the levels are
finite over `K`.

The actions are scoped instances in the namespace `TauCeti.AlgebraicGeometry.BarsottiTate.Points`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.galoisAction`: the action on the points.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.smul_ofLevel`: the action on the points of a level.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.map_smul`: homomorphisms of Barsotti–Tate groups
  give equivariant maps of points.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.precomp_specOverMap_smul`: the action is natural in
  the algebra of values.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.isLocallyConstant_smul`: the orbit maps are locally
  constant for the Krull topology.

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

namespace TauCeti.AlgebraicGeometry.BarsottiTate.Points

variable {p h h' : ℕ}

section Action

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : BarsottiTate (Spec (.of K)) p h} {H : BarsottiTate (Spec (.of K)) p h'}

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

end Action

section Continuity

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {G : BarsottiTate (Spec (.of K)) p h}

/-- The orbit map `σ ↦ σ • x` of a point of a Barsotti–Tate group over a field, with values in an
extension of the field, is locally constant for the Krull topology. -/
theorem isLocallyConstant_smul (x : G.Points (Over.mk (Spec.algebraMap K L))) :
    IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ σ • x := by
  obtain ⟨v, y, rfl⟩ := exists_ofLevel_eq x
  have : IsFinite (G.level v).toOver.hom := by simpa only [Over.mk_hom] using (G.level v).finite
  simp only [smul_ofLevel]
  exact (Over.isLocallyConstant_pointGaloisAction_of_locallyQuasiFinite _ y.toMul).comp
    fun z ↦ ofLevel v (.ofMul z)

end Continuity

end TauCeti.AlgebraicGeometry.BarsottiTate.Points
