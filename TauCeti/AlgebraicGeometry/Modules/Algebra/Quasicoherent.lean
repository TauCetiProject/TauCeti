/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Quasi-coherent direct-image algebras

For a quasi-compact quasi-separated morphism `f : X ⟶ S`, the actual direct image
`f_* 𝒪_X`, with its canonical algebra structure, is a quasi-coherent `𝒪_S`-algebra.
This bundle supplies the regular-function algebra to constructions requiring quasi-coherence,
such as algebra pullback and relative spectra.

Whenever `f_* 𝒪_X` is quasi-coherent, the pullback of a function `r` on a quasi-compact open
is nilpotent exactly when the inverse image of `D(r)` is empty.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_pushforwardStructureAlgebra`: the function
  algebra of a quasi-compact quasi-separated (e.g. affine) morphism is quasi-coherent;
* `AlgebraicGeometry.Scheme.Hom.isNilpotent_app_iff_preimage_basicOpen_eq_bot` gives the
  nilpotence criterion for a quasi-coherent direct image.
* `AlgebraicGeometry.Scheme.Hom.isFiniteType_pushforwardStructureAlgebra` and
  `AlgebraicGeometry.Scheme.Hom.isFinitePresentation_pushforwardStructureAlgebra`: the function
  algebra of a finite morphism is of finite type, and of finite presentation when the morphism is
  moreover locally of finite presentation;
* `AlgebraicGeometry.Scheme.Hom.pushforwardAlgebra`: that algebra as a quasi-coherent algebra.

## References

* The Stacks Project, Lemma 26.24.1 (01LC), quasi-coherence of direct images.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- The function algebra `f_* 𝒪_X` of a quasi-compact quasi-separated (e.g. affine) morphism
`f : X ⟶ S` is quasi-coherent (Stacks Project, Tag 01LC). -/
instance isQuasicoherent_pushforwardStructureAlgebra (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] : f.pushforwardStructureAlgebra.X.IsQuasicoherent :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsQuasicoherent

/-- If the direct image of the structure sheaf is quasi-coherent, a function on a quasi-compact
open pulls back to a nilpotent function exactly when its nonvanishing locus has empty
inverse image. The exponent is uniform even on a non-quasi-compact inverse image. -/
theorem isNilpotent_app_iff_preimage_basicOpen_eq_bot (f : X ⟶ S)
    [f.pushforwardStructureAlgebra.X.IsQuasicoherent] {U : S.Opens}
    (hU : IsCompact (U : Set S)) (r : Γ(S, U)) :
    IsNilpotent (f.app U r) ↔ f ⁻¹ᵁ S.basicOpen r = ⊥ := by
  refine ⟨fun h ↦ (f.preimage_basicOpen r).trans
    (X.basicOpen_eq_bot_of_isNilpotent _ _ h), fun h ↦ ?_⟩
  let A := f.pushforwardStructureAlgebra
  have hzero : Subsingleton Γ(X, f ⁻¹ᵁ S.basicOpen r) := by rw [h]; infer_instance
  have : Subsingleton Γ(A.X, S.basicOpen r) :=
    (f.pushforwardStructureAlgebraSectionsRingEquiv _).injective.subsingleton
  obtain ⟨n, hn⟩ := A.X.exists_pow_smul_eq_zero_of_isCompact hU r (1 : Γ(A.X, U))
    (Subsingleton.elim _ _)
  have hnil : IsNilpotent (algebraMap Γ(S, U) Γ(A.X, U) r) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, ← mul_one (algebraMap _ _ _), ← Algebra.smul_def]
    exact hn
  have he := hnil.map (f.pushforwardStructureAlgebraSectionsRingEquiv U)
  rwa [pushforwardStructureAlgebraSectionsRingEquiv_apply,
    pushforwardStructureAlgebra_algebraMap] at he

/-- The function algebra `f_* 𝒪_X` of a finite morphism `f : X ⟶ S` is of finite type. -/
instance isFiniteType_pushforwardStructureAlgebra (f : X ⟶ S) [IsFinite f] :
    f.pushforwardStructureAlgebra.X.IsFiniteType :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsFiniteType

/-- The function algebra `f_* 𝒪_X` of a finite morphism `f : X ⟶ S` that is locally of finite
presentation is of finite presentation (see Stacks, Lemma 10.36.23 (0564) for the affine case). -/
instance isFinitePresentation_pushforwardStructureAlgebra (f : X ⟶ S) [IsFinite f]
    [LocallyOfFinitePresentation f] : f.pushforwardStructureAlgebra.X.IsFinitePresentation :=
  inferInstanceAs ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).IsFinitePresentation

/-- The quasi-coherent direct-image algebra of a quasi-compact quasi-separated morphism,
carried by the actual direct image of its structure sheaf. -/
def pushforwardAlgebra (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    QuasicoherentAlgebra S :=
  ⟨f.pushforwardStructureAlgebra, inferInstance⟩

/-- Forgetting quasi-coherence recovers the canonical direct-image structure algebra. -/
@[simp]
lemma pushforwardAlgebra_obj (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    f.pushforwardAlgebra.obj = f.pushforwardStructureAlgebra :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
