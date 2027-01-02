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

## Main results

* `TauCeti.AffineGrassmannian.exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso`:
  the Demazure resolution `D_μ` has a smooth projective model.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), 8.4–8.6.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Finset TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect TauCeti.ProjectiveLattice

namespace TauCeti.AffineGrassmannian

universe u

/-- **The Witt vector Demazure resolutions have smooth projective models.** For every commutative
ring `k` with `p = 0` there is a smooth projective `k`-scheme with the same points over perfect
`k`-algebras as the Demazure resolution `D_μ`. -/
theorem exists_smooth_isProjective_perfectAlgebraWittDemazureResolution_iso {p n : ℕ}
    [Fact p.Prime] (μ : Fin n → ℕ) {k : Type u} [CommRing k] (hk : (p : k) = 0) :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of k)) (_ : Smooth x)
        (_ : TauCeti.AlgebraicGeometry.IsProjective x),
      Nonempty (perfectAlgebraWittDemazureResolution p n μ k ≅
        (perfectPointsFunctor p k).obj (Over.mk x)) := by
  have hS : (p : Γ(Spec (.of k), ⊤)) = 0 :=
    ((TauCeti.AlgebraicGeometry.SchemeCharP.spec_iff_natCast_eq_zero (.of k)).2
      hk).natCast_eq_zero ⊤
  -- Induct on a bound for the parts of `μ`.
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, μ j ≤ m := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction m generalizing μ with
  | zero =>
    -- Both functors have exactly one point over every algebra.
    have h (S : PerfectFpAlgCat.{u} p k) :
        Subsingleton (((perfectPointsFunctor p k).obj (Over.mk (𝟙 (Spec (.of k))))).obj S) :=
      ⟨Over.mkIdTerminal.hom_ext⟩
    have e (S : PerfectFpAlgCat.{u} p k) : Nonempty
        ((perfectAlgebraWittDemazureResolution p n μ k).obj S ≅
          ((perfectPointsFunctor p k).obj (Over.mk (𝟙 (Spec (.of k))))).obj S) := by
      obtain ⟨_⟩ : Nonempty (Unique ((perfectAlgebraWittDemazureResolution p n μ k).obj S)) :=
        DemazureSublattice.nonempty_unique_of_forall_eq_zero fun j ↦ Nat.le_zero.1 (hm j)
      exact ⟨Equiv.toIso ⟨fun _ ↦ Over.mkIdTerminal.from _, fun _ ↦ default,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ (h S).elim _ _⟩⟩
    exact ⟨Spec (.of k), 𝟙 _, inferInstance, inferInstance,
      ⟨NatIso.ofComponents (fun S ↦ (e S).some) fun {_ S} _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ (h S).elim _ _⟩⟩
  | succ m ih =>
    obtain ⟨X, x, _, _, ⟨e₀⟩⟩ := ih (fun j ↦ min (μ j) m) fun _ ↦ min_le_right _ _
    have hX : (p : Γ(X, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom x hS
    let P : Over (Spec (.of k)) := Over.mk (X.fromPerfection p hX ≫ x)
    have : Scheme.IsPerfect P.left p := X.isPerfect_perfection p hX
    let e₁ : _ ≅ (perfectPointsFunctor p k).obj P :=
      e₀ ≪≫ (perfectPointsFunctorFromPerfectionIso p (Over.mk x) hX).symm
    obtain ⟨e, -⟩ := exists_iso_grassmannianOver_reducedLatticeBundle hm e₁
    let E := reducedLatticeBundle
      (e₁.inv ≫ perfectAlgebraWittDemazureResolutionToLattice p n _ k)
    have hG : (p : Γ(Scheme.Modules.grassmannian E.obj #{j | m < μ j}, ⊤)) = 0 :=
      Scheme.natCast_eq_zero_of_hom (Scheme.Modules.grassmannianToBase _ _ ≫ P.hom) hS
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
    have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated x
    obtain ⟨Y, _, _, y, hy, hy', hY, φ, hφ⟩ :=
      Scheme.exists_smooth_isProjective_perfection_grassmannian_iso x (.refl _) E
        #{j | m < μ j} hG
    let φ' : Over.mk ((Scheme.Modules.grassmannian E.obj #{j | m < μ j}).fromPerfection p hG ≫
        Scheme.Modules.grassmannianToBase E.obj #{j | m < μ j} ≫ P.hom) ≅
          Over.mk (Y.fromPerfection p hY ≫ y) := Over.isoMk φ hφ
    exact ⟨Y, y, hy, hy', ⟨e ≪≫ (perfectPointsFunctorFromPerfectionIso p
      (E.obj.grassmannianOver P #{j | m < μ j}) hG).symm ≪≫ (perfectPointsFunctor p k).mapIso φ' ≪≫
        perfectPointsFunctorFromPerfectionIso p (Over.mk y) hY⟩⟩

end TauCeti.AffineGrassmannian
