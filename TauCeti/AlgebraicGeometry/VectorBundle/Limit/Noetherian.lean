/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Basic

/-!
# Noetherian models of proper flat families with a finite locally free sheaf

Let `f : X ⟶ S` be a proper flat morphism locally of finite presentation over an affine scheme, and
`E` a finite locally free sheaf on `X`. Then `f` and `E` are pulled back together from a proper flat
morphism and a finite locally free sheaf over a Noetherian affine scheme. So statements about vector
bundles on proper flat families over an arbitrary base reduce to a Noetherian base.

The base `S` is a limit of Noetherian affine schemes. The morphism `f` descends to a proper morphism
over one of them, which becomes flat at a later stage, and `E` descends to a still later one. The
analogue for line-bundle classes is in `TauCeti.AlgebraicGeometry.LineBundle.Limit.Noetherian`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf`: the
  Noetherian model of a proper flat morphism together with a finite locally free sheaf.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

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
  let j₀ : Over k := Over.mk (𝟙 k)
  have : CompactSpace ((D.pullbackOver f₁).obj j₀) := by
    dsimp; infer_instance
  have : QuasiSeparatedSpace ((D.pullbackOver f₁).obj j₀) := by
    dsimp; infer_instance
  obtain ⟨j, -, M, hM⟩ :=
    (hc.pullbackOverOfIsPullback H₁).exists_pullback_obj_iso_of_finiteLocallyFree j₀ E
  exact ⟨D.obj j.left, inferInstance, inferInstance, _, pullback.fst (D.map j.hom) f₁,
    inferInstance, inferInstance, M, _, τ.app j.left,
    (Cone.mk _ τ).isPullback_pullbackOverOfIsPullback_π_app H₁ j, hM⟩

end AlgebraicGeometry.Scheme.Hom
