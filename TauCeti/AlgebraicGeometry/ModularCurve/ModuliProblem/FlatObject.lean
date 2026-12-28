/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep

/-!
# Objects of `Ell/B` which are flat over `Ell/B`

An object `V` of `Ell/B` is *flat over `Ell/B`* (`EllObj.IsFlat`) if every object `X` of `Ell/B` has
a product with `V` whose projection to `X` is flat on bases. If `V` represents a moduli problem `𝒬`,
this product is the base change of `X = (E/S)` to the representing scheme `𝒬_{E/S}`, so `V` is flat
over `Ell/B` as soon as `𝒬` is (`ModuliProblem.RelRepData.HasProperty.isFlat`). In particular the
objects over which Katz and Mazur test quotients of moduli problems, those representing étale
surjective moduli problems, are flat over `Ell/B`.

The product of two flat objects is flat (`EllObj.IsFlat.prod`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.3 and 7.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace EllObj

/-- An object `V` of `Ell/B` is **flat over `Ell/B`** if every object `X` has a product with `V` in
`Ell/B` whose projection to `X` is flat on bases. -/
structure IsFlat (V : EllObj B) : Prop where
  /-- Every object has a product with `V`. -/
  hasBinaryProduct (X : EllObj B) : HasBinaryProduct X V
  /-- The projection of the product of `X` and `V` to `X` is flat on bases. -/
  flat_fst_base (X : EllObj B) : Flat (prod.fst : X ⨯ V ⟶ X).base

/-- An object `V` is flat over `Ell/B` if and only if every object `X` has a product with `V`, given
by some limit cone, whose projection to `X` is flat on bases. -/
theorem isFlat_iff {V : EllObj B} : V.IsFlat ↔ ∀ X : EllObj B, ∃ (W : EllObj B) (p : W ⟶ X)
    (a : W ⟶ V), Nonempty (IsLimit (BinaryFan.mk p a)) ∧ Flat p.base := by
  refine ⟨fun hV X ↦ ?_, fun h ↦ ?_⟩
  · have := hV.hasBinaryProduct X
    exact ⟨X ⨯ V, prod.fst, prod.snd, ⟨prodIsProd X V⟩, hV.flat_fst_base X⟩
  · have hprod (X : EllObj B) : HasBinaryProduct X V :=
      have ⟨_, _, _, ⟨hl⟩, _⟩ := h X
      ⟨⟨_, hl⟩⟩
    refine ⟨hprod, fun X ↦ ?_⟩
    obtain ⟨W, p, a, ⟨hl⟩, hp⟩ := h X
    let e : X ⨯ V ≅ W := (prodIsProd X V).conePointUniqueUpToIso hl
    have he : e.hom ≫ p = prod.fst :=
      (prodIsProd X V).conePointUniqueUpToIso_hom_comp hl ⟨.left⟩
    rw [← he, comp_base]
    infer_instance

/-- The product of two objects flat over `Ell/B` is flat over `Ell/B`. -/
theorem IsFlat.prod {V V' : EllObj B} (hV : V.IsFlat) (hV' : V'.IsFlat) [HasBinaryProduct V V'] :
    (V ⨯ V').IsFlat := isFlat_iff.mpr fun X ↦ by
  have := hV.hasBinaryProduct X
  have := hV'.hasBinaryProduct (X ⨯ V)
  have := hV.flat_fst_base X
  have := hV'.flat_fst_base (X ⨯ V)
  refine ⟨(X ⨯ V) ⨯ V', prod.fst ≫ prod.fst, prod.lift (prod.fst ≫ prod.snd) prod.snd,
    ⟨BinaryFan.isLimitMk
      (fun s ↦ prod.lift (prod.lift s.fst (s.snd ≫ prod.fst)) (s.snd ≫ prod.snd))
      (fun s ↦ by simp) (fun s ↦ by ext <;> simp)
      fun s m h₁ h₂ ↦ by ext <;> simp [← h₁, ← h₂]⟩, ?_⟩
  rw [comp_base]
  infer_instance

end EllObj

namespace ModuliProblem

/-- **An object representing a flat moduli problem is flat over `Ell/B`.** -/
theorem RelRepData.HasProperty.isFlat {Q : ModuliProblem B} {D : Q.RelRepData}
    (hD : D.HasProperty @Flat) {V : EllObj B} (R : Q.RepresentableBy V) : V.IsFlat := by
  refine EllObj.isFlat_iff.mpr fun X ↦ ?_
  -- An arrow to `V` is a `𝒬`-structure, so the product of `X = (E/S)` with `V` is the base change
  -- of `E` to `𝒬_{E/S}`.
  refine ⟨_, X.baseChangeFunctorHom (D.rep X), R.homEquiv.symm (D.universal X),
    ⟨BinaryFan.isLimitMk (fun s ↦ D.classify s.fst (R.homEquiv s.snd)) (fun s ↦ by simp)
      (fun s ↦ R.homEquiv.injective ?_) fun s m h₁ h₂ ↦ D.hom_ext_universal (by simp [h₁]) ?_⟩, ?_⟩
  · rw [R.homEquiv_comp, Equiv.apply_symm_apply, D.map_classify_universal]
  · rw [D.map_classify_universal, ← h₂, R.homEquiv_comp, Equiv.apply_symm_apply]
  · rw [EllObj.baseChangeFunctorHom_base]
    exact D.hasProperty_iff.mp hD X

end ModuliProblem

end TauCeti.AlgebraicGeometry
