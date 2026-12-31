/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Topology.Semicontinuity.Defs
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Limit

/-!
# Fibre cohomology of vector bundles in proper flat families

Let `f : X ⟶ S` be proper, flat and locally of finite presentation, and let `E` be a finite locally
free sheaf on `X`. This file proves that the dimension of `Hⁿ(X_s, E_s)` over the residue field of
`s` is an upper semicontinuous function of `s`, and in particular that the points `s` with
`Hⁿ(X_s, E_s) = 0` form an open subset of `S`. No Noetherian hypothesis is made on `S`.

Semicontinuity over a Noetherian affine base is
`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`. The general case is
reduced to it by Noetherian approximation: over an affine base, `f` and `E` are pulled back together
from a proper flat morphism and a finite locally free sheaf over an affine Noetherian scheme, and
the dimension of the cohomology of a fibre does not change under extension of the residue field.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf`: the
  Noetherian model of a proper flat morphism together with a finite locally free sheaf.
* `AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf`:
  semicontinuity over an arbitrary base.
* `AlgebraicGeometry.Scheme.Hom.isOpen_setOf_subsingleton_cohomology_fiber_of_finiteLocallyFreeSheaf`:
  the vanishing of the cohomology of the fibres in a given degree is an open condition.

## References

* [Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN)
-/

public section

open CategoryTheory Limits Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Noetherian approximation for vector bundles in proper flat families.** Let `f : X ⟶ S` be
proper, flat and locally of finite presentation over an affine scheme `S`, and `E` a finite locally
free sheaf on `X`. Then `f` is the base change of a proper flat morphism `f₀ : X₀ ⟶ S₀` over an
affine Noetherian scheme, and `E` is the pullback of a finite locally free sheaf on `X₀`. -/
theorem exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : FiniteLocallyFreeSheaf X) :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : IsNoetherian S₀) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ S₀)
      (_ : IsProper f₀) (_ : Flat f₀) (E₀ : FiniteLocallyFreeSheaf X₀) (a : X ⟶ X₀) (b : S ⟶ S₀),
      IsPullback a f f₀ b ∧ Nonempty ((FiniteLocallyFreeSheaf.pullback a).obj E₀ ≅ E) := by
  obtain ⟨I, _, _, D, τ, ⟨hc⟩, htrans, hstage⟩ := S.exists_isLimit_noetherian_of_isAffine
  have : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a) := fun a ↦ htrans a
  have (i : I) : IsAffine (D.obj i) := (hstage i).1
  have (i : I) : IsNoetherian (D.obj i) := (hstage i).2.1
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  -- The family descends to a proper model, which becomes flat at a later stage.
  obtain ⟨i, X₀, f₀, _, _, a₀, H₀⟩ := hc.exists_isPullback_of_isProper i₀ f
  have : Flat (pullback.snd f₀ (τ.app i)) := by
    rw [← H₀.isoPullback_inv_snd]
    infer_instance
  obtain ⟨k, t, _⟩ := hc.exists_flat_pullback_snd f₀
  obtain ⟨a₁, H₁, -⟩ := (Cone.mk _ τ).exists_isPullback_pullback_snd t H₀
  -- The total space is the limit of the base changes of the flat model `f₁`.
  let f₁ := pullback.snd f₀ (D.map t)
  let e : X ≅ pullback (τ.app k) f₁ := H₁.flip.isoPullback
  let j₀ : Over k := Over.mk (𝟙 k)
  have : CompactSpace ((D.pullbackOver f₁).obj j₀) := by
    dsimp; infer_instance
  have : QuasiSeparatedSpace ((D.pullbackOver f₁).obj j₀) := by
    dsimp; infer_instance
  obtain ⟨j, -, M, ⟨φ⟩⟩ := (hc.pullbackOver f₁).exists_pullback_obj_iso_of_finiteLocallyFree j₀
    ((FiniteLocallyFreeSheaf.pullback e.inv).obj E)
  let q := (Cone.pullbackOver f₁ (Cone.mk _ τ)).π.app j
  have hq₁ : q ≫ pullback.fst (D.map j.hom) f₁ = pullback.fst (τ.app k) f₁ ≫ τ.app j.left :=
    Cone.pullbackOver_π_app_fst _ _ _
  have hq₂ : q ≫ pullback.snd (D.map j.hom) f₁ = pullback.snd (τ.app k) f₁ :=
    Cone.pullbackOver_π_app_snd _ _ _
  have hτ : τ.app j.left ≫ D.map j.hom = τ.app k := (Cone.mk _ τ).w j.hom
  refine ⟨D.obj j.left, inferInstance, inferInstance, _, pullback.fst (D.map j.hom) f₁,
    inferInstance, inferInstance, M, e.hom ≫ q, τ.app j.left, ?_, ⟨?_⟩⟩
  · refine .of_right (t := (IsPullback.of_hasPullback (D.map j.hom) f₁).flip) ?_ ?_
    · rw [Category.assoc, hq₂, hτ, H₁.flip.isoPullback_hom_snd]
      exact H₁
    · rw [Category.assoc, hq₁, H₁.flip.isoPullback_hom_fst_assoc]
  · exact ((FiniteLocallyFreeSheaf.pullbackComp e.hom q).app M).symm ≪≫
      (FiniteLocallyFreeSheaf.pullback e.hom).mapIso φ ≪≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq e.hom_inv_id).app E ≪≫
      (FiniteLocallyFreeSheaf.pullbackId X).app E

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
  (E : FiniteLocallyFreeSheaf X)

/-- **Semicontinuity.** The dimension of the `n`-th cohomology of the restriction of a finite
locally free sheaf to the fibres of a proper flat morphism locally of finite presentation is an
upper semicontinuous function on the base, which can be any scheme. -/
theorem upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf (n : ℕ) :
    UpperSemicontinuous (Scheme.Modules.fiberCohomologyFinrank E.obj f n) := by
  refine (upperSemicontinuous_fiberCohomologyFinrank_iff_openCover f E.obj S.affineCover
    n).mpr fun i ↦ ?_
  have : IsAffine (S.affineCover.X i) := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨S₀, _, _, X₀, f₀, _, _, E₀, a, b, H, ⟨φ⟩⟩ :=
    (pullback.snd f (S.affineCover.f i)).exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf
      ((FiniteLocallyFreeSheaf.pullback (pullback.fst f (S.affineCover.f i))).obj E)
  have e : ((FiniteLocallyFreeSheaf.pullback a).obj E₀).obj ≅
      ((FiniteLocallyFreeSheaf.pullback (pullback.fst f (S.affineCover.f i))).obj E).obj :=
    (ObjectProperty.ι _).mapIso φ
  simp only [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  rw [← Scheme.Modules.fiberCohomologyFinrank_congr e]
  exact H.upperSemicontinuous_fiberCohomologyFinrank_baseChange E₀.obj n
    (f₀.upperSemicontinuous_fiberCohomologyFinrank E₀.obj
      (fun x ↦ Scheme.Modules.flat_stalk_over_target f₀ E₀.obj x) n)

/-- For a finite locally free sheaf `E` on the source of a proper flat morphism locally of finite
presentation, the points `s` of the base with `Hⁿ(X_s, E_s) = 0` form an open subset. -/
theorem isOpen_setOf_subsingleton_cohomology_fiber_of_finiteLocallyFreeSheaf (n : ℕ) :
    IsOpen {s : S | Subsingleton
      (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj E.obj) n)} := by
  simp only [← f.fiberCohomologyFinrank_eq_zero_iff, ← Nat.lt_one_iff]
  exact (f.upperSemicontinuous_fiberCohomologyFinrank_of_finiteLocallyFreeSheaf E n).isOpen_preimage
    1

end AlgebraicGeometry.Scheme.Hom
