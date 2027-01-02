/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Closed immersions into fibre products

For arbitrary schemes, jointly monic components give a closed immersion into the fibre product
if the first component is proper and the second factor is separated over the base.

A morphism `k : R ⟶ X ×_S Y` into a fibre product of affine schemes is a closed immersion exactly
when `R` is affine and the ring homomorphism `Γ(X) ⊗[ℤ] Γ(Y) →+* Γ(R)` given by the two components
of `k` is surjective (`AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap`).
The base `S` does not enter, because `Γ(X) ⊗[ℤ] Γ(Y)` surjects onto `Γ(X ×_S Y)`. For `R` a fibre
product of `X` and `Y` over a scheme or an algebraic space over `S`, this is the test of
separatedness on affine charts.

## Main results

* `AlgebraicGeometry.isClosedImmersion_of_isProper_fst`: the criterion using properness.
* `AlgebraicGeometry.isClosedImmersion_comp_mapSnd` and
  `AlgebraicGeometry.isClosedImmersion_ker_subschemeι_comp_mapSnd`: the criterion after
  changing the second factor along a monomorphism into a separated scheme.
* `AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap`: the affine test.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

/-- A map to a fiber product is a closed immersion if its projections are jointly monic, the
first projection is proper, and the second factor is separated over the base. -/
theorem AlgebraicGeometry.isClosedImmersion_of_isProper_fst
    {S X Y R : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    [IsSeparated g] {i : R ⟶ pullback f g} [IsProper (i ≫ pullback.fst f g)]
    [JointlyMono₂ (i ≫ pullback.fst f g) (i ≫ pullback.snd f g)] :
    IsClosedImmersion i := by
  have hproper : IsProper i := IsProper.of_comp i (pullback.fst f g)
  have hmono : Mono i := ⟨fun a b hab ↦ JointlyMono₂.right_cancellation
    (p₁ := i ≫ pullback.fst f g) (p₂ := i ≫ pullback.snd f g) a b
    (by simpa only [← Category.assoc] using congrArg (· ≫ pullback.fst f g) hab)
    (by simpa only [← Category.assoc] using congrArg (· ≫ pullback.snd f g) hab)⟩
  exact (IsClosedImmersion.iff_isProper_and_mono i).mpr ⟨hproper, hmono⟩

namespace AlgebraicGeometry

variable {S Z P R : Scheme.{u}} {f : Z ⟶ S} {g : P ⟶ S} {i : R ⟶ pullback f f}
  (j : Z ⟶ P) (hj : j ≫ g = f) [Mono j] [IsSeparated g] [IsProper (i ≫ pullback.fst f f)]
  (hm : JointlyMono₂ (i ≫ pullback.fst f f) (i ≫ pullback.snd f f))

include hm in
/-- Changing the second factor along a monomorphism into a separated scheme gives a closed
immersion for a jointly monic pair with proper first projection. -/
theorem isClosedImmersion_comp_mapSnd :
    IsClosedImmersion (i ≫ pullback.mapSnd f g f j hj) := by
  have : IsSeparated f := by rw [← hj]; infer_instance
  let := hm
  have : IsClosedImmersion i := isClosedImmersion_of_isProper_fst (i := i)
  have : IsProper ((i ≫ pullback.mapSnd f g f j hj) ≫ pullback.fst f g) := by
    rw [Category.assoc, pullback.mapSnd_fst]
    infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ (pullback.fst f g), inferInstance⟩

include hm in
/-- The closed subscheme defined by the kernel also embeds as a closed subscheme after changing
the second factor. -/
theorem isClosedImmersion_ker_subschemeι_comp_mapSnd :
    IsClosedImmersion (i.ker.subschemeι ≫ pullback.mapSnd f g f j hj) := by
  have : IsSeparated f := by rw [← hj]; infer_instance
  let := hm
  have : IsClosedImmersion i := isClosedImmersion_of_isProper_fst (i := i)
  exact (i.property_ker_subschemeι_comp_iff _ @IsClosedImmersion).mpr
    (isClosedImmersion_comp_mapSnd j hj hm)

end AlgebraicGeometry

/-- A morphism `k : R ⟶ P` to a fibre product `P = X ×_S Y` of affine schemes is a closed immersion
exactly when `R` is affine and the ring homomorphism `Γ(X) ⊗[ℤ] Γ(Y) →+* Γ(R)` given by the
components `p` and `q` of `k` is surjective. -/
theorem AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap
    {R P X Y S : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine S] {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) {k : R ⟶ P} {p : R ⟶ X} {q : R ⟶ Y}
    (hp : k ≫ fst = p) (hq : k ≫ snd = q) :
    IsClosedImmersion k ↔ IsAffine R ∧ Function.Surjective
      (Algebra.TensorProduct.productMap p.appTop.hom.toIntAlgHom q.appTop.hom.toIntAlgHom) := by
  have : IsAffine P := .of_isPullback h
  have hk : Algebra.TensorProduct.productMap p.appTop.hom.toIntAlgHom q.appTop.hom.toIntAlgHom =
      k.appTop.hom.toIntAlgHom.comp (Algebra.TensorProduct.productMap
        fst.appTop.hom.toIntAlgHom snd.appTop.hom.toIntAlgHom) := by
    rw [← hp, ← hq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    ext <;> simp
  rw [hk, AlgHom.coe_comp, (CommRingCat.surjective_productMap_of_isPushout
    (isPushout_appTop_of_isPullback h)).of_comp_iff]
  exact ⟨fun _ ↦ IsClosedImmersion.isAffine_surjective_of_isAffine k,
    fun ⟨_, hs⟩ ↦ .of_surjective_of_isAffine k hs⟩
