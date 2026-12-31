/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.GrassmannianBundle
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Perfection
import TauCeti.AlgebraicGeometry.Morphisms.Projective.Composition
import TauCeti.AlgebraicGeometry.Scheme.Characteristic

/-!
# Smooth projective models of the Witt vector Demazure resolutions

Let `p` be a prime, `μ : Fin n → ℕ`, and let `k` be a commutative ring with `p = 0`. On perfect
`k`-algebras, the Demazure resolution `D_μ` in the Witt vector affine Grassmannian of `GL_n` has the
same points as a smooth projective `k`-scheme; that is, it is represented by the perfection of such
a scheme. The proof goes up the tower of the `D_{min(μ, m)}`. Each step
`D_{min(μ, m + 1)} → D_{min(μ, m)}` is the perfected Grassmannian bundle of a vector bundle, and the
perfected Grassmannian of a vector bundle on the perfection of a smooth projective scheme is again
the perfection of a smooth projective scheme.

If `p` is not zero in `k`, there is still such a scheme over `k ⧸ p`, because `Spec k` and
`Spec (k ⧸ p)` have the same points over perfect `k`-algebras of characteristic `p`.

## Main results

* `exists_smooth_isProjective_quotient_perfectAlgebraWittDemazureResolution_iso`: for every
  `k`, the Demazure resolution `D_μ` has a smooth projective model over `k ⧸ p`.
* `TauCeti.AffineGrassmannian.exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso`:
  if `p = 0` in `k`, the Demazure resolution `D_μ` has a smooth projective model over `k`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 8.4–8.6.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Finset TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

/-- If `μ = 0`, the Demazure resolution `D_μ` has the same points over perfect `k`-algebras as
`Spec k`, namely one over every algebra. -/
private theorem nonempty_perfectAlgebraWittDemazureResolution_iso_of_forall_eq_zero {p n : ℕ}
    [Fact p.Prime] {μ : Fin n → ℕ} (hμ : ∀ j, μ j = 0) (k : Type u) [CommRing k] :
    Nonempty (perfectAlgebraWittDemazureResolution p n μ k ≅
      (perfectPointsFunctor p k).obj (Over.mk (𝟙 (Spec (.of k))))) := by
  let h (A : PerfectFpAlgCat.{u} p k) :
      Unique (((perfectPointsFunctor p k).obj (Over.mk (𝟙 (Spec (.of k))))).obj A) :=
    ⟨⟨Over.mkIdTerminal.from _⟩, fun _ ↦ Over.mkIdTerminal.hom_ext _ _⟩
  have e (A : PerfectFpAlgCat.{u} p k) : Nonempty
      ((perfectAlgebraWittDemazureResolution p n μ k).obj A ≅
        ((perfectPointsFunctor p k).obj (Over.mk (𝟙 (Spec (.of k))))).obj A) := by
    obtain ⟨_⟩ : Nonempty (Unique ((perfectAlgebraWittDemazureResolution p n μ k).obj A)) :=
      DemazureSublattice.nonempty_unique_of_forall_eq_zero hμ
    exact ⟨(Equiv.ofUnique _ _).toIso⟩
  exact ⟨NatIso.ofComponents (fun A ↦ (e A).some) fun {_ A} _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _⟩

/-- **The Witt vector Demazure resolutions have smooth projective models over the locus `p = 0`.**
For every commutative ring `k` there is a smooth projective scheme over `k ⧸ p` which, as a
`k`-scheme, has the same points over perfect `k`-algebras as the Demazure resolution `D_μ`. -/
theorem exists_smooth_isProjective_quotient_perfectAlgebraWittDemazureResolution_iso (p : ℕ) {n : ℕ}
    [Fact p.Prime] (μ : Fin n → ℕ) (k : Type u) [CommRing k] :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of (k ⧸ Ideal.span {(p : k)}))) (_ : Smooth x)
        (_ : TauCeti.AlgebraicGeometry.IsProjective x),
      Nonempty (perfectAlgebraWittDemazureResolution p n μ k ≅ (perfectPointsFunctor p k).obj
        (Over.mk (x ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))))) := by
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : k)})))
  have hS : (p : Γ(Spec (.of (k ⧸ Ideal.span {(p : k)})), ⊤)) = 0 :=
    ((TauCeti.AlgebraicGeometry.SchemeCharP.spec_iff_natCast_eq_zero (.of _)).2
      (Ideal.Quotient.natCast_singleton_self p)).natCast_eq_zero ⊤
  -- Induct on a bound for the parts of `μ`.
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, μ j ≤ m := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction m generalizing μ with
  | zero =>
    obtain ⟨e⟩ := nonempty_perfectAlgebraWittDemazureResolution_iso_of_forall_eq_zero (p := p)
      (fun j ↦ Nat.le_zero.1 (hm j)) k
    have := isIso_perfectPointsFunctor_map_specMap_quotientMk p k
    exact ⟨_, 𝟙 _, inferInstance, inferInstance,
      ⟨e ≪≫ (asIso ((perfectPointsFunctor p k).map
        (Over.homMk j (Category.comp_id j) : Over.mk j ⟶ Over.mk (𝟙 _)))).symm ≪≫
        (perfectPointsFunctor p k).mapIso (Over.isoMk (.refl _))⟩⟩
  | succ m ih =>
    obtain ⟨X, x, _, _, ⟨e₀⟩⟩ := ih (fun j ↦ min (μ j) m) fun _ ↦ min_le_right _ _
    have hX : (p : Γ(X, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom x hS
    let P : Over (Spec (.of k)) := Over.mk (X.fromPerfection p hX ≫ x ≫ j)
    have : Scheme.IsPerfect P.left p := X.isPerfect_perfection p hX
    let e₁ : _ ≅ (perfectPointsFunctor p k).obj P :=
      e₀ ≪≫ (perfectPointsFunctorFromPerfectionIso p (Over.mk (x ≫ j)) hX).symm
    obtain ⟨e, -⟩ := exists_iso_grassmannianOver_reducedLatticeBundle hm e₁
    let E := reducedLatticeBundle
      (e₁.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)
    have hG : (p : Γ(Scheme.Modules.grassmannian E.obj #{j | m < μ j}, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (Scheme.Modules.grassmannianToBase _ _ ≫
        X.fromPerfection p hX ≫ x) hS
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
    have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated x
    obtain ⟨Y, _, _, y, hy, hy', hY, φ, hφ⟩ :=
      Scheme.exists_smooth_isProjective_perfection_grassmannian_iso x (.refl _) E
        #{j | m < μ j} hG
    let φ' : Over.mk ((Scheme.Modules.grassmannian E.obj #{j | m < μ j}).fromPerfection p hG ≫
        Scheme.Modules.grassmannianToBase E.obj #{j | m < μ j} ≫ P.hom) ≅
          Over.mk (Y.fromPerfection p hY ≫ y ≫ j) :=
      Over.isoMk φ (by simpa [P] using congr($hφ ≫ j))
    exact ⟨Y, y, hy, hy', ⟨e ≪≫ (perfectPointsFunctorFromPerfectionIso p
      (E.obj.grassmannianOver P #{j | m < μ j}) hG).symm ≪≫ (perfectPointsFunctor p k).mapIso φ' ≪≫
        perfectPointsFunctorFromPerfectionIso p (Over.mk (y ≫ j)) hY⟩⟩

/-- **The Witt vector Demazure resolutions have smooth projective models.** For every commutative
ring `k` with `p = 0` there is a smooth projective `k`-scheme with the same points over perfect
`k`-algebras as the Demazure resolution `D_μ`. -/
theorem exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso {p n : ℕ}
    [Fact p.Prime] (μ : Fin n → ℕ) {k : Type u} [CommRing k] (hk : (p : k) = 0) :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of k)) (_ : Smooth x)
        (_ : TauCeti.AlgebraicGeometry.IsProjective x),
      Nonempty (perfectAlgebraWittDemazureResolution p n μ k ≅
        (perfectPointsFunctor p k).obj (Over.mk x)) := by
  obtain ⟨X, x, _, _, e⟩ :=
    exists_smooth_isProjective_quotient_perfectAlgebraWittDemazureResolution_iso p μ k
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : k)}))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 <| (Ideal.Quotient.mk_bijective_iff_eq_bot _).2 <|
      Ideal.span_singleton_eq_bot.2 hk
  exact ⟨X, _, inferInstance, inferInstance, e⟩

end TauCeti.AffineGrassmannian
