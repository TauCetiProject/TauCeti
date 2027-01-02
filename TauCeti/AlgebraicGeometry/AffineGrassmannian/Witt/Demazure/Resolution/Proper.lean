/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.SmoothProjective
import TauCeti.AlgebraicGeometry.Morphisms.Projective.Composition

/-!
# The Demazure resolution is relatively projective over the bounded piece

Let `p` be a prime, `μ : Fin n → ℕ`, and let `k` be a commutative ring. This file shows that the
Demazure resolution `D_μ → Gr_{≤μ}` in the Witt vector affine Grassmannian of `GL_n` is projective
and surjective, in the following relative sense. Let `Y` be a `k`-scheme with a map to `Gr_{≤μ}`,
that is, a natural family of lattices in `Gr_{≤μ}(A)` for the points of `Y` over perfect
`k`-algebras `A` of characteristic `p`. Then the base change `D_μ ×_{Gr_{≤μ}} Y` is the functor of
points on these algebras of a `k`-scheme `Z`, and `Z → Y` is projective. It is surjective if `p = 0`
in all residue fields of `Y`, for instance if `p` is nilpotent in `k`. In particular every such base
change has a proper model `Z → Y`, which induces it on points over perfect `k`-algebras. This does
not say that the perfection of `Z → Y` is proper, as it need not be of finite type. No
representability of `Gr_{≤μ}` is needed. If `Y` maps to the locus `Gr_μ` of exact type and `p = 0`
on `Y`, then the perfection of `Z → Y` is an isomorphism.

The proof uses a projective `k`-scheme `X` with the same points as `D_μ`, which is smooth over the
closed subscheme `Spec (k ⧸ p)` of `Spec k`. Equality of two lattices is a closed condition, so the
points of `X ×_k Y` whose two images in the Grassmannian agree form a closed subscheme `Z`, and
`Z → Y` factors as a closed immersion into `X ×_k Y` followed by the projection, which is a base
change of `X → Spec k`.

## Main results

* `TauCeti.AffineGrassmannian.exists_isProjective_isPullback_perfectAlgebraWittDemazureResolution`:
  for a scheme `Y` over the functor of all lattices, the base change of `D_μ` to `Y` is projective
  over `Y`.
* `exists_isProjective_surjective_isPullback_perfectAlgebraWittDemazureResolution`: for a scheme
  `Y` over `Gr_{≤μ}` with `p = 0` in its residue fields, the base change of `D_μ` to `Y` is
  projective and surjective over `Y`.
* `TauCeti.AffineGrassmannian.surjective_of_isPullback_perfectAlgebraWittDemazureResolution`: if
  `p = 0` in all residue fields of `Y`, every morphism of schemes `Z ⟶ Y` which represents the base
  change is surjective.
* `TauCeti.AffineGrassmannian.universallyClosed_of_isPullback_perfectAlgebraWittDemazureResolution`:
  if `p = 0` in all residue fields of `Z`, every such morphism `Z ⟶ Y` is universally closed.
* `isIso_perfection_perfectAlgebraWittDemazureResolution_of_mem_schubertCellWittLatticeSubfunctor`:
  if `Y` maps to `Gr_μ` and `p = 0` on `Y`, the perfection of every such morphism is an isomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Limits TauCeti.CommAlgCat TauCeti.ProjectiveLattice

universe u

namespace TauCeti.AffineGrassmannian

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
  {Y : Over (Spec (.of k))}

/-- The base change of a map from `D_μ` to a functor `F` with closed diagonal along a map from a
scheme `Y` to `F` is projective over `Y`. -/
private theorem exists_isProjective_isPullback {F : PerfectFpAlgCat.{u} p k ⥤ Type u}
    (hF : ∀ {S : PerfectFpAlgCat.{u} p k} (x x' : F.obj S), ∃ I : Ideal S.obj,
      ∀ {T : PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
        F.map φ x = F.map φ x' ↔ I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj))
    (π : perfectAlgebraWittDemazureResolution p n μ k ⟶ F)
    (y : (perfectPointsFunctor p k).obj Y ⟶ F) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f) π y := by
  -- `D_μ` has a smooth projective model over the closed subscheme `Spec (k ⧸ p)` of `Spec k`.
  obtain ⟨X, g, -, _, ⟨e⟩⟩ :=
    exists_smooth_isProjective_quotient_perfectAlgebraWittDemazureResolution_iso p μ k
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : k)})))
  have : IsClosedImmersion j := .spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨Z, q, f, hqf, h⟩ :=
    exists_isClosedImmersion_lift_isPullback (X := .mk (g ≫ j)) hF (e.inv ≫ π) y
  refine ⟨Z, f, (perfectPointsFunctor p k).map q ≫ e.inv, ?_,
    .of_iso h (.refl _) e.symm (.refl _) (.refl _) ?_ ?_ ?_ ?_⟩
  · have : TauCeti.AlgebraicGeometry.IsProjective (Over.mk (g ≫ j)).hom :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.IsProjective (g ≫ j))
    rw [← pullback.lift_snd q.left f.left ((Over.w q).trans (Over.w f).symm)]
    infer_instance
  all_goals simp

/-- **The Demazure resolution is relatively projective over the functor of lattices.** Let `y` be a
map from the points of a `k`-scheme `Y` to the functor of Witt vector lattices. Then there is a
projective morphism `f : Z ⟶ Y` such that the points of `Z` over perfect `k`-algebras are the points
of `Y` with a point of `D_μ` over the same lattice. -/
theorem exists_isProjective_isPullback_perfectAlgebraWittDemazureResolution (μ : Fin n → ℕ)
    (y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraWittLatticeFunctor p n k) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f)
          (perfectAlgebraWittDemazureResolutionToLattice p n μ k) y :=
  exists_isProjective_isPullback exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff _ y

section Schubert

variable {Z : Over (Spec (.of k))} {f : Z ⟶ Y}
  {x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k}
  {y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k}

/-- Every morphism of `k`-schemes `f : Z ⟶ Y` whose points are the base change of `D_μ → Gr_{≤μ}`
along a map `Y → Gr_{≤μ}` is surjective, if `p = 0` in all residue fields of `Y`. -/
theorem surjective_of_isPullback_perfectAlgebraWittDemazureResolution
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y) : Surjective f.left :=
  surjective_left_of_isPullback hY h fun K _ _ _ _ ↦
    (Field.toIsField K).perfectAlgebraWittDemazureResolutionToSchubert_app_surjective

/-- If `p = 0` in all residue fields of `Z`, every morphism of `k`-schemes `f : Z ⟶ Y` whose points
are the base change of `D_μ → Gr_{≤μ}` along a map `Y → Gr_{≤μ}` is universally closed, because one
such morphism is projective. -/
theorem universallyClosed_of_isPullback_perfectAlgebraWittDemazureResolution
    (hZ : ∀ t : Z.left, (p : Z.left.residueField t) = 0)
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y) : UniversallyClosed f.left := by
  obtain ⟨Z', f', x', _, h'⟩ := exists_isProjective_isPullback
    exists_ideal_perfectAlgebraSchubertWittLattice_map_eq_iff
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y
  exact f.universallyClosed_left_of_perfectPointsFunctor_iso hZ (h.isoIsPullback _ _ h')
    (h.isoIsPullback_hom_snd _ _ h')

/-- **The Demazure resolution `D_μ → Gr_{≤μ}` is relatively projective and surjective.** Let `Y` be
a `k`-scheme with `p = 0` in all its residue fields, for instance any `k`-scheme if `p` is nilpotent
in `k`, and let `y` be a map from the points of `Y` to `Gr_{≤μ}`. Then there is a projective
surjective morphism `f : Z ⟶ Y` such that the points of `Z` over perfect `k`-algebras are those of
`D_μ ×_{Gr_{≤μ}} Y`. -/
theorem exists_isProjective_surjective_isPullback_perfectAlgebraWittDemazureResolution
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    (y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧ Surjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f)
          (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y := by
  obtain ⟨Z, f, x, hf, h⟩ := exists_isProjective_isPullback
    exists_ideal_perfectAlgebraSchubertWittLattice_map_eq_iff
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y
  exact ⟨Z, f, x, hf, surjective_of_isPullback_perfectAlgebraWittDemazureResolution hY h, h⟩

end Schubert

end TauCeti.AffineGrassmannian

namespace CategoryTheory.IsPullback

open TauCeti.AffineGrassmannian

/-- **The Demazure resolution is an isomorphism over the exact type.** If `Y` maps to the locus
`Gr_μ` of exact type and `p = 0` on `Y`, then every morphism `f : Z ⟶ Y` of `k`-schemes whose points
are those of `D_μ ×_{Gr_{≤μ}} Y` becomes an isomorphism after perfection. -/
theorem
    isIso_perfection_perfectAlgebraWittDemazureResolution_of_mem_schubertCellWittLatticeSubfunctor
    {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
    {Z Y : Over (Spec (.of k))} {f : Z ⟶ Y}
    {x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k}
    {y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k}
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y)
    (hy : ∀ {S : PerfectFpAlgCat.{u} p k} (a : ((perfectPointsFunctor p k).obj Y).obj S),
      (y.app S a).val ∈ (schubertCellWittLatticeSubfunctor p n μ).obj _)
    (hY : (p : Γ(Y.left, ⊤)) = 0) :
    IsIso (f.left.perfection p (Scheme.natCast_eq_zero_of_hom f.left hY) hY) :=
  (f.isIso_perfectPointsFunctor_map_iff hY).1 <|
    h.isIso_snd_perfectAlgebraWittDemazureResolution_of_mem_schubertCellWittLatticeSubfunctor hy

end CategoryTheory.IsPullback
