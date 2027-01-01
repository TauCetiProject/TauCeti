/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.FiniteEtale.CofilteredLimit
import TauCeti.AlgebraicGeometry.Limits.Affine.Integral
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Finite étale covers are defined over finitely generated subalgebras

Let `k` be a commutative ring, `A` a `k`-algebra, `X` a quasi-compact quasi-separated `k`-scheme and
`X' = X ×_k A` its base change to `A`. Every finite étale cover of `X'` is the base change of a
finite étale cover of `X ×_k B` for some finitely generated `k`-subalgebra `B` of `A`: the scheme
`X'` is the cofiltered limit of the `X ×_k B`, with affine transition maps, and finite étale covers
descend along such limits (`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isLimit`).

`X'` is given by a cartesian square, so that the result applies to every model of the base change.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_subalgebra_fg_nonempty_pullback_iso`: the descent to a finitely
  generated subalgebra.

## References

* [The Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM), descent of finitely
  presented schemes along cofiltered limits.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace TauCeti.FiniteEtaleScheme

/-- **Finite étale covers are defined over finitely generated subalgebras.** Let `X` be a
quasi-compact quasi-separated scheme over a ring `k`, let `A` be a `k`-algebra and let `X'` be the
base change of `X` to `A`. Every finite étale scheme over `X'` is the base change, along the
canonical morphism `X' ⟶ X ×_k B`, of a finite étale scheme over `X ×_k B` for some finitely
generated `k`-subalgebra `B` of `A`. -/
theorem exists_subalgebra_fg_nonempty_pullback_iso {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] {X X' : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of A)} {g : X' ⟶ X}
    (H : IsPullback g p' p (Spec.algebraMap k A)) (Y : FiniteEtaleScheme X') :
    ∃ (B : Subalgebra k A) (_ : B.FG)
      (Y₀ : FiniteEtaleScheme (Limits.pullback p (Spec.algebraMap k B))),
      Nonempty ((pullback (pullback.lift g (p' ≫ Spec.algebraMap B A)
        (by rw [Category.assoc, Spec.algebraMap_comp_algebraMap, H.w]))).obj Y₀ ≅ Y) := by
  let D := CommRingCat.specAdjoinFinsetDiagram (.of k) A
  let c : Cone D := CommRingCat.specAdjoinFinsetCone (.of k) A
  have hc : IsLimit c := CommRingCat.isLimitSpecAdjoinFinsetCone (.of k) A
  let B (s : (Finset A)ᵒᵖ) : Subalgebra k A := Algebra.adjoin k (s.unop : Set A)
  let i₀ : (Finset A)ᵒᵖ := op ∅
  -- The types below use that, by definition, `D.obj s` is `Spec (B s)` and `c.pt` is `Spec A`
  -- (`CommRingCat.adjoinFinsetDiagram_obj`, `CommRingCat.adjoinFinsetCocone_pt`).
  have hπ (s) : c.π.app s = Spec.algebraMap (B s) A :=
    congrArg Spec.map (CommRingCat.adjoinFinsetCocone_ι_app k A s.unop)
  -- The schemes `X ×_k B s`, as base changes of `X ×_k B i₀` along the diagram, have limit `X'`.
  let ρ (s) : D.obj s ⟶ Spec (.of k) := Spec.algebraMap k (B s)
  have hρ (s) : c.π.app s ≫ ρ s = Spec.algebraMap k A :=
    (congrArg (· ≫ ρ s) (hπ s)).trans (Spec.algebraMap_comp_algebraMap k (B s) A)
  have hDρ {s t} (f : s ⟶ t) : D.map f ≫ ρ t = ρ s :=
    CommRingCat.specAdjoinFinsetDiagram_map_comp_algebraMap (.of k) A f
  let r : Limits.pullback p (ρ i₀) ⟶ D.obj i₀ := pullback.snd p (ρ i₀)
  have H₀ : IsPullback g p' p (c.π.app i₀ ≫ ρ i₀) := (hρ i₀).symm ▸ H
  have sq := H₀.of_right' (IsPullback.of_hasPullback p (ρ i₀))
  let c' := c.pullbackOverOfIsPullback sq
  have hc' : IsLimit c' := hc.pullbackOverOfIsPullback sq
  have hD {s t : (Finset A)ᵒᵖ} (f : s ⟶ t) : IsAffineHom (D.map f) :=
    CommRingCat.isAffineHom_specAdjoinFinsetDiagram_map (.of k) A f
  have : IsAffineHom (ρ i₀) := inferInstanceAs (IsAffineHom (Spec.algebraMap k (B i₀)))
  have : CompactSpace ((D.pullbackOver r).obj (Over.mk (𝟙 i₀))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map (𝟙 i₀)) r ≫ pullback.fst _ _)
  have : QuasiSeparatedSpace ((D.pullbackOver r).obj (Over.mk (𝟙 i₀))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map (𝟙 i₀)) r ≫ pullback.fst _ _)
  obtain ⟨j, -, E, β, _, _, a, sqE⟩ :=
    exists_isPullback_of_isLimit hc' (Over.mk (𝟙 i₀)) (A := Y.obj.left) Y.obj.hom
  -- The member at `j` is `X ×_k B s` for `s = j.left`, by an isomorphism `θ`.
  let s := j.left
  have hθ : IsPullback (pullback.snd (D.map j.hom) r ≫ pullback.fst p (ρ i₀))
      (pullback.fst (D.map j.hom) r) p (ρ s) := by
    rw [← hDρ j.hom]
    exact (IsPullback.of_hasPullback (D.map j.hom) r).flip.paste_horiz (.of_hasPullback p (ρ i₀))
  let θ : (D.pullbackOver r).obj j ≅ Limits.pullback p (Spec.algebraMap k (B s)) := hθ.isoPullback
  have hθ₁ : θ.hom ≫ pullback.fst _ _ = pullback.snd _ r ≫ _ := hθ.isoPullback_hom_fst
  have hθ₂ : θ.hom ≫ pullback.snd _ _ = pullback.fst _ r := hθ.isoPullback_hom_snd
  have hℓ : c'.π.app j ≫ θ.hom = pullback.lift g (p' ≫ Spec.algebraMap (B s) A)
      (by rw [Category.assoc, Spec.algebraMap_comp_algebraMap, H.w]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hθ₁, pullback.lift_fst, c.pullbackOverOfIsPullback_π_app_snd_assoc sq j]
      exact IsPullback.lift_fst ..
    · rw [Category.assoc, hθ₂, pullback.lift_snd, ← hπ]
      exact c.pullbackOverOfIsPullback_π_app_fst sq j
  have sqY : IsPullback a Y.obj.hom (β ≫ θ.hom) (c'.π.app j ≫ θ.hom) :=
    sqE.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) θ (by simp) (by simp) (by simp) (by simp)
  rw [hℓ] at sqY
  exact ⟨B s, ⟨s.unop, rfl⟩, ofHom (β ≫ θ.hom),
    ⟨ObjectProperty.isoMk _ (Over.isoMk sqY.isoPullback.symm sqY.isoPullback_inv_snd)⟩⟩

end TauCeti.FiniteEtaleScheme
