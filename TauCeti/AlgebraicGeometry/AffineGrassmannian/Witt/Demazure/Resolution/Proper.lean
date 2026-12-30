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
import TauCeti.AlgebraicGeometry.Scheme.Characteristic

/-!
# The Demazure resolution is relatively projective over the bounded piece

Let `p` be a prime, `μ : Fin n → ℕ`, and let `k` be a commutative ring with `p = 0`. This file shows
that the Demazure resolution `D_μ → Gr_{≤μ}` in the Witt vector affine Grassmannian of `GL_n` is
projective and surjective, in the following relative sense. Let `Y` be a `k`-scheme with a map to
`Gr_{≤μ}`, that is, a natural family of lattices in `Gr_{≤μ}(A)` for the points of `Y` over perfect
`k`-algebras `A`. Then the base change `D_μ ×_{Gr_{≤μ}} Y` is the functor of points on perfect
`k`-algebras of a `k`-scheme `Z`, and `Z → Y` is projective and surjective. Projective morphisms are
proper, so `D_μ → Gr_{≤μ}` is proper after perfection. No representability of `Gr_{≤μ}` is needed.
If `Y` maps to the locus `Gr_μ` of exact type, then the perfection of `Z → Y` is an isomorphism.

The proof uses a smooth projective scheme `X` with the same points as `D_μ`. Equality of two
lattices is a closed condition, so the points of `X ×_k Y` whose two images in the Grassmannian
agree form a closed subscheme `Z`, and `Z → Y` factors as a closed immersion into `X ×_k Y`
followed by the projection, which is a base change of `X → Spec k`.

## Main results

* `TauCeti.AffineGrassmannian.exists_isProjective_isPullback_wittDemazureResolution`: for a scheme
  `Y` over the functor of all lattices, the base change of `D_μ` to `Y` is projective over `Y`.
* `TauCeti.AffineGrassmannian.exists_isProjective_surjective_isPullback_wittDemazureResolution`: for
  a scheme `Y` over `Gr_{≤μ}`, the base change of `D_μ` to `Y` is projective and surjective over
  `Y`.
* `TauCeti.AffineGrassmannian.surjective_of_isPullback_wittDemazureResolution`: every morphism of
  schemes `Z ⟶ Y` which represents the base change is surjective.
* `TauCeti.AffineGrassmannian.isIso_perfection_of_isPullback_wittDemazureResolution`: if `Y` maps to
  `Gr_μ`, the perfection of every such morphism is an isomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Limits TauCeti.CommAlgCat TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type u} [CommRing k]
  {Y : Over (Spec (.of k))}

/-- The base change of a map from `D_μ` to a functor `F` with closed diagonal along a map from a
scheme `Y` to `F` is projective over `Y`. -/
private theorem exists_isProjective_isPullback (hk : (p : k) = 0)
    {F : PerfectFpAlgCat.{u} p k ⥤ Type u}
    (hF : ∀ {S : PerfectFpAlgCat.{u} p k} (x x' : F.obj S), ∃ I : Ideal S.obj,
      ∀ {T : PerfectFpAlgCat.{u} p k} (φ : S ⟶ T),
        F.map φ x = F.map φ x' ↔ I ≤ RingHom.ker (φ.hom.hom : S.obj →+* T.obj))
    (π : perfectAlgebraWittDemazureResolution p n μ k ⟶ F)
    (y : (perfectPointsFunctor p k).obj Y ⟶ F) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f) π y := by
  obtain ⟨X, g, -, hg, ⟨e⟩⟩ :=
    exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso (n := n) μ hk
  obtain ⟨Z, q, f, hqf, h⟩ :=
    exists_isClosedImmersion_lift_isPullback (X := .mk g) hF (e.inv ≫ π) y
  refine ⟨Z, f, (perfectPointsFunctor p k).map q ≫ e.inv, ?_,
    .of_iso h (.refl _) e.symm (.refl _) (.refl _) ?_ ?_ ?_ ?_⟩
  · have : TauCeti.AlgebraicGeometry.IsProjective (Over.mk g).hom := hg
    rw [← pullback.lift_snd q.left f.left ((Over.w q).trans (Over.w f).symm)]
    infer_instance
  all_goals simp

/-- **The Demazure resolution is relatively projective over the functor of lattices.** Let `p = 0`
in `k`, and let `y` be a map from the points of a `k`-scheme `Y` to the functor of Witt vector
lattices. Then there is a projective morphism `f : Z ⟶ Y` such that the points of `Z` over perfect
`k`-algebras are the points of `Y` with a point of `D_μ` over the same lattice. -/
theorem exists_isProjective_isPullback_wittDemazureResolution (μ : Fin n → ℕ) (hk : (p : k) = 0)
    (y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraWittLatticeFunctor p n k) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f)
          (perfectAlgebraWittDemazureResolutionToLattice p n μ k) y :=
  exists_isProjective_isPullback hk exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_iff _ y

section Schubert

variable {Z : Over (Spec (.of k))} {f : Z ⟶ Y}
  {x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k}
  {y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k}

/-- Every morphism of `k`-schemes `f : Z ⟶ Y` whose points are the base change of `D_μ → Gr_{≤μ}`
along a map `Y → Gr_{≤μ}` is surjective, if `p = 0` on `Y`. -/
theorem surjective_of_isPullback_wittDemazureResolution (hY : (p : Γ(Y.left, ⊤)) = 0)
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y) : Surjective f.left :=
  surjective_left_of_isPullback hY h fun _ hK ↦
    perfectAlgebraWittDemazureResolutionToSchubert_app_surjective hK

/-- **The Demazure resolution `D_μ → Gr_{≤μ}` is relatively projective and surjective.** Let `p = 0`
in `k`, and let `y` be a map from the points of a `k`-scheme `Y` to `Gr_{≤μ}`. Then there is a
projective surjective morphism `f : Z ⟶ Y` such that the points of `Z` over perfect `k`-algebras are
those of `D_μ ×_{Gr_{≤μ}} Y`. -/
theorem exists_isProjective_surjective_isPullback_wittDemazureResolution (hk : (p : k) = 0)
    (y : (perfectPointsFunctor p k).obj Y ⟶ perfectAlgebraSchubertWittLattice p n μ k) :
    ∃ (Z : Over (Spec (.of k))) (f : Z ⟶ Y)
      (x : (perfectPointsFunctor p k).obj Z ⟶ perfectAlgebraWittDemazureResolution p n μ k),
      TauCeti.AlgebraicGeometry.IsProjective f.left ∧ Surjective f.left ∧
        IsPullback x ((perfectPointsFunctor p k).map f)
          (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y := by
  obtain ⟨Z, f, x, hf, h⟩ := exists_isProjective_isPullback hk
    exists_ideal_perfectAlgebraSchubertWittLattice_map_eq_iff
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y
  have hY : (p : Γ(Y.left, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom Y.hom <|
    ((TauCeti.AlgebraicGeometry.SchemeCharP.spec_iff_natCast_eq_zero (.of k)).2
      hk).natCast_eq_zero ⊤
  exact ⟨Z, f, x, hf, surjective_of_isPullback_wittDemazureResolution hY h, h⟩

/-- **The Demazure resolution is an isomorphism over the exact type, on points.** If `Y` maps to the
locus `Gr_μ` of exact type, then every morphism `f : Z ⟶ Y` whose points are those of
`D_μ ×_{Gr_{≤μ}} Y` is bijective on points over perfect `k`-algebras. -/
theorem isIso_map_of_isPullback_wittDemazureResolution
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y)
    (hy : ∀ {S : PerfectFpAlgCat.{u} p k} (a : ((perfectPointsFunctor p k).obj Y).obj S),
      (y.app S a).val ∈ (schubertCellWittLatticeSubfunctor p n μ).obj _) :
    IsIso ((perfectPointsFunctor p k).map f) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun S ↦ (isIso_iff_bijective _).2
    ⟨fun z z' hz ↦ Types.ext_of_isPullback (h.app S) ?_ hz, fun a ↦ ?_⟩
  · have hw (z) : DemazureSublattice.lattice (x.app S z) =
        (y.app S (((perfectPointsFunctor p k).map f).app S z)).val :=
      (coe_perfectAlgebraWittDemazureResolutionToSchubert_app_apply _).symm.trans
        congr(($(h.w).app S z).val)
    exact eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor
      ((hw z).trans <| congr((y.app S $hz).val).trans (hw z').symm) (hw z ▸ hy _)
  · have : PerfectRing ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj
        ((perfectForgetToRing p k).obj S)).obj p :=
      inferInstanceAs (PerfectRing S.obj p)
    obtain ⟨e, he, -⟩ := existsUnique_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor (hy a)
    obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (h.app S) e a <| Subtype.ext <|
      (coe_perfectAlgebraWittDemazureResolutionToSchubert_app_apply _).trans he
    exact ⟨z, hz⟩

/-- **The Demazure resolution is an isomorphism over the exact type.** If `Y` maps to the locus
`Gr_μ` of exact type, then every morphism `f : Z ⟶ Y` of `k`-schemes with `p = 0` whose points are
those of `D_μ ×_{Gr_{≤μ}} Y` becomes an isomorphism after perfection. -/
theorem isIso_perfection_of_isPullback_wittDemazureResolution
    (h : IsPullback x ((perfectPointsFunctor p k).map f)
      (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y)
    (hy : ∀ {S : PerfectFpAlgCat.{u} p k} (a : ((perfectPointsFunctor p k).obj Y).obj S),
      (y.app S a).val ∈ (schubertCellWittLatticeSubfunctor p n μ).obj _)
    (hZ : (p : Γ(Z.left, ⊤)) = 0) (hY : (p : Γ(Y.left, ⊤)) = 0) :
    IsIso (f.left.perfection p hZ hY) :=
  (isIso_perfectPointsFunctor_map_iff f hZ hY).1 <|
    isIso_map_of_isPullback_wittDemazureResolution h hy

end Schubert

end TauCeti.AffineGrassmannian
