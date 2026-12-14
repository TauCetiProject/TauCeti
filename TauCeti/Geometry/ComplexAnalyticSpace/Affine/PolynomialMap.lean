/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Polynomial maps between affine analytic models

Polynomials `P₀, …, Pₘ₋₁` in `ℂ[X₀, …, Xₙ₋₁]` define a holomorphic map `ℂⁿ → ℂᵐ`
(`TauCeti.ComplexAnalyticSpace.polynomialMapTop`), which pulls the holomorphic function of a
polynomial `q` back to that of the substitution `q(P)`. When substituting `P` maps an ideal `J` of
`ℂ[Y₀, …, Yₘ₋₁]` into an ideal `I` of `ℂ[X]`, this map induces a morphism between the closed
analytic subspaces cut out by the extensions of `I` and `J`
(`TauCeti.ComplexAnalyticSpace.map_toHolomorphic_le_toHolomorphic`).

More generally, let `f : ℂⁿ → ℂᵐ` be a holomorphic map inducing a morphism between these closed
analytic subspaces, and pulling the holomorphic function of each polynomial `q` back to that of
`F q`, for a ring map `F : ℂ[Y] → ℂ[X]`. If `F` lifts a map `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I`, then on
global sections the induced morphism pulls polynomial classes back along `φ`
(`TauCeti.ComplexAnalyticSpace.polynomialQuotientToSections_comp_Γ_map_map`). A morphism of closed
analytic subspaces which is compatible with `φ` in this way lies, as a morphism of affine analytic
models, over the morphism of spectra induced by `φ`
(`TauCeti.ComplexAnalyticSpace.uliftMap_comp_toSpecQuotient`). This covers both the projection of
the model of a basic open subset, which forgets the last coordinate, and the morphisms of models
induced by maps of finitely generated `ℂ`-algebras.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TopologicalSpace
open scoped Manifold ContDiff

universe u

variable {n m : ℕ}

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

section PolynomialMap

variable (P : Fin m → MvPolynomial (Fin n) ℂ)

/-- The polynomial map `ℂⁿ → ℂᵐ` with coordinate functions `P`, on the top open subsets, the
carriers of the affine analytic models. -/
def polynomialMapTop : (⊤ : Opens (Fin n → ℂ)) → (⊤ : Opens (Fin m → ℂ)) :=
  fun x ↦ ⟨fun j ↦ MvPolynomial.eval x.val (P j), trivial⟩

/-- `polynomialMapTop P` evaluates the polynomials `P j`. -/
@[simp]
theorem coe_polynomialMapTop (x : (⊤ : Opens (Fin n → ℂ))) :
    (polynomialMapTop P x : Fin m → ℂ) = fun j ↦ MvPolynomial.eval x.val (P j) :=
  (rfl)

/-- A polynomial map is holomorphic. -/
theorem contMDiff_polynomialMapTop :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (polynomialMapTop P) :=
  (ContMDiff.subtypeVal_comp_iff ⊤ _).mp
    ((contDiff_pi.mpr fun j ↦ (AnalyticOnNhd.eval_mvPolynomial (P j)).contDiff).contMDiff.comp
      contMDiff_subtypeVal)

/-- Pulling back the holomorphic function of a polynomial `q` along the polynomial map with
coordinates `P` gives the holomorphic function of the substitution `q(P)`. -/
@[simp]
theorem precompTop_polynomialMapTop_polynomialToHolomorphic (q : MvPolynomial (Fin m) ℂ) :
    precompTop _ _ (polynomialMapTop P) (contMDiff_polynomialMapTop P)
        (polynomialToHolomorphic m q) =
      polynomialToHolomorphic n (MvPolynomial.aeval P q) :=
  holomorphicStructureSheaf.ext fun x ↦
    (precompTop_apply _ _ _ (contMDiff_polynomialMapTop P) _ x).trans <|
      (q.polynomialToHolomorphic_apply _).trans <|
        ((MvPolynomial.comp_aeval_apply (f := P) (MvPolynomial.aeval x.val.val) q).symm :
          MvPolynomial.eval (polynomialMapTop P x.val).val q =
            MvPolynomial.eval x.val.val (MvPolynomial.aeval P q)).trans
          ((MvPolynomial.aeval P q).polynomialToHolomorphic_apply x.val).symm

variable {P} {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}

/-- If substituting `P` maps `J` into `I`, the extension of `J`, pulled back along the polynomial
map with coordinates `P`, lies in the extension of `I`, so that this map induces a morphism between
the closed analytic subspaces they define. -/
theorem map_toHolomorphic_le_toHolomorphic (h : J ≤ I.comap (MvPolynomial.aeval P)) :
    (Ideal.toHolomorphic J).map (precompTop _ _ (polynomialMapTop P) (contMDiff_polynomialMapTop P))
      ≤ Ideal.toHolomorphic I := by
  have hcomp : (precompTop _ _ (polynomialMapTop P) (contMDiff_polynomialMapTop P)).comp
      (polynomialToHolomorphic m).toRingHom =
        (polynomialToHolomorphic n).toRingHom.comp (MvPolynomial.aeval P).toRingHom :=
    RingHom.ext (precompTop_polynomialMapTop_polynomialToHolomorphic P)
  rw [Ideal.toHolomorphic_def, Ideal.toHolomorphic_def, Ideal.map_map, hcomp, ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h)

end PolynomialMap

/-! ### Morphisms of local models compatible with maps of polynomial quotients -/

variable {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}

/-- **Morphisms of local models on global sections.** Let `f` be a holomorphic map inducing a
morphism between the closed analytic subspaces of `I` and `J`, and pulling the holomorphic function
of each polynomial `q` back to that of `F q`. If `F` lifts `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I`, then on
global sections the induced morphism pulls polynomial classes back along `φ`. -/
theorem polynomialQuotientToSections_comp_Γ_map_map
    {f : (⊤ : Opens (Fin n → ℂ)) → (⊤ : Opens (Fin m → ℂ))}
    (hf : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f)
    (h : (Ideal.toHolomorphic J).map (precompTop _ _ f hf) ≤ Ideal.toHolomorphic I)
    (F : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ)
    (hF : ∀ q, precompTop _ _ f hf (polynomialToHolomorphic m q) = polynomialToHolomorphic n (F q))
    (φ : MvPolynomial (Fin m) ℂ ⧸ J →+* MvPolynomial (Fin n) ℂ ⧸ I)
    (hφ : ∀ q, φ (Ideal.Quotient.mk J q) = Ideal.Quotient.mk I (F q)) :
    CommRingCat.ofHom (Ideal.polynomialQuotientToSections J) ≫
        LocallyRingedSpace.Γ.map (closedAnalyticSubspace.map hf h).op =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.polynomialQuotientToSections I) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  -- `precomp … (op ⊤)` and `precompTop` agree pointwise.
  have hq : precomp _ _ f hf (op ⊤) (polynomialToHolomorphic m q) =
      polynomialToHolomorphic n (F q) :=
    (holomorphicStructureSheaf.ext fun z ↦
      (precomp_apply _ _ _ hf _ _ z).trans
        (precompTop_apply _ _ _ hf _ ⟨z.val, trivial⟩).symm).trans (hF q)
  -- `Γ.map` of the morphism is its component on the top open subset, which pulls sections back
  -- along `f` (`map_c_app_restrictRingHom`).
  have hΓ : (LocallyRingedSpace.Γ.map (closedAnalyticSubspace.map hf h).op).hom
      (Ideal.polynomialQuotientToSections J (Ideal.Quotient.mk J q)) =
        Ideal.polynomialQuotientToSections I (Ideal.Quotient.mk I (F q)) := by
    rw [Ideal.polynomialQuotientToSections_mk, Ideal.polynomialQuotientToSections_mk]
    exact (closedAnalyticSubspace.map_c_app_restrictRingHom hf h ⊤ _).trans (congrArg _ hq)
  -- The underlying ring maps of the composites in `CommRingCat` are by definition the composites.
  exact hΓ.trans (congrArg _ (hφ q).symm)

/-- **Morphisms of local models over morphisms of spectra.** A morphism from the closed analytic
subspace of `I` to that of `J` which, on global sections, pulls polynomial classes back along
`φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` is, as a morphism of affine analytic models, compatible with the
comparisons and the morphism of spectra induced by `φ`. -/
theorem uliftMap_comp_toSpecQuotient
    (g : closedAnalyticSubspace (Ideal.toHolomorphic I) ⟶
      closedAnalyticSubspace (Ideal.toHolomorphic J))
    (φ : MvPolynomial (Fin m) ℂ ⧸ J →+* MvPolynomial (Fin n) ℂ ⧸ I)
    (hΓ : CommRingCat.ofHom (Ideal.polynomialQuotientToSections J) ≫ LocallyRingedSpace.Γ.map g.op =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.polynomialQuotientToSections I)) :
    eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I) ≫ LocallyRingedSpace.uliftMap.{u} g ≫
        eqToHom (Ideal.toComplexAnalyticSpace_left.{u} J).symm ≫
          (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.ulift) := by
  rw [Ideal.toSpecQuotient_left, Ideal.toSpecQuotient_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have key := LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap.{u, 0} g _ _ hΓ
  rw [← Spec.locallyRingedSpaceMap_comp]
  congr 1
  rw [Ideal.polynomialQuotientToLiftedSections_def, Ideal.polynomialQuotientToLiftedSections_def]
  -- `key` holds with the spectrum written as `Spec.locallyRingedSpaceObj` rather than as the
  -- underlying object of `Over.mk`, which agree by definition, so it is applied up to unfolding.
  refine key.trans ?_
  -- The remaining ring maps agree: the universe lift of `φ ≫ ψ` is the lift of `φ` followed by
  -- that of `ψ` (`CommRingCat.uliftFunctor_map_hom`). The composite `φ ≫ ψ` is typed with the
  -- global sections written as `Γ.obj` on one side and as the presheaf on `⊤` on the other, so it
  -- cannot be rewritten; `congr` closes the goal by unfolding `uliftFunctor.map` instead.
  congr 2

end TauCeti.ComplexAnalyticSpace
