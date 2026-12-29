/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Immersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Polynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# H-projective and H-quasi-projective morphisms

For a scheme `S` and a finite set `σ` of homogeneous coordinates, projective space over `S` is
`ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, the pullback of `Proj.toSpecCoeff : Proj ℤ[σ] ⟶ Spec ℤ` along the unique
morphism `S ⟶ Spec ℤ`; for `σ` with `n + 1` elements it is `ℙⁿ_S`. Following Hartshorne, a morphism
`f : X ⟶ S` is *H-projective* if it factors as a closed immersion `X ⟶ ℙ^σ_S` followed by the
projection `ℙ^σ_S ⟶ S`, and *H-quasi-projective* if it factors in the same way through a
quasi-compact immersion, as in the second parts of Stacks, Tags 01W8 and 01VW.

H-projectivity is stronger than projectivity in Tau Ceti's sense
(`TauCeti.AlgebraicGeometry.IsProjective`, a closed subscheme of the projective bundle of a
finite-type quasi-coherent module), which is local on the base: a disjoint union of projective
spaces `ℙⁿ_k`, one over each point `sₙ` of a disjoint union of points, is projective over that union
but not H-projective. Over the spectrum of a ring the two notions agree.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsHProjective f`: `f` is a closed subscheme of some `ℙ^σ_S` over `S`.
* `TauCeti.AlgebraicGeometry.IsHQuasiProjective f`: `f` is a quasi-compact immersion into some
  `ℙ^σ_S` over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.isHProjective_iff_exists_fin`: the same notion with the coordinates
  `{0, …, n}`, that is, with a closed immersion into `ℙⁿ_S` for some `n ≥ 0`.
* `TauCeti.AlgebraicGeometry.isHProjective_iff_exists_isClosedImmersion_pullbackLift`: `f` is
  H-projective exactly when `(g, f) : X ⟶ Proj ℤ[σ] ×_ℤ S` is a closed immersion for some finite
  `σ` and some `g : X ⟶ Proj ℤ[σ]`.
* `TauCeti.AlgebraicGeometry.IsHProjective.isProjective`: H-projective morphisms are projective,
  hence proper.
* `TauCeti.AlgebraicGeometry.isPullback_projSpaceMap`: for `f : X ⟶ S`, the induced morphism
  `ℙ^σ_X ⟶ ℙ^σ_S` is the base change of `f`.
* H-projective morphisms are stable under base change and composition (a multiplicative
  morphism property), and closed immersions are H-projective. Composition uses the Segre embedding
  of `ℙ^σ_S ×_S ℙ^τ_S` into a projective space over `S`.
* `TauCeti.AlgebraicGeometry.IsHProjective.of_comp`: if `f ≫ g` is H-projective and `g` is
  separated, then `f` is H-projective. In particular every morphism over `S` from an H-projective
  `S`-scheme to a separated `S`-scheme is H-projective.
* `TauCeti.AlgebraicGeometry.isHProjective_iff_isProjectiveOver`: a scheme over `Spec R` is
  H-projective over `Spec R` exactly when it is projective over `R`.
* `TauCeti.AlgebraicGeometry.isHProjective_iff_isHQuasiProjective_and_universallyClosed`: the
  H-projective morphisms are the universally closed H-quasi-projective ones.
* H-quasi-projective morphisms are quasi-compact, separated and locally of finite type.

## References

* [The Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8), H-projective
  morphisms, and Section 29.43 for their properties.
* [The Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW),
  H-quasi-projective morphisms.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` is *H-projective* if it is the composite of a closed immersion
`X ⟶ ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, for a finite set `σ` of homogeneous coordinates, and the projection
`ℙ^σ_S ⟶ S`. See `isHProjective_iff_exists_fin` for the form with `ℙⁿ_S`. -/
@[mk_iff, stacks 01W8]
class IsHProjective (f : X ⟶ S) : Prop where
  /-- A closed immersion over `S` into a projective space over `S` on finitely many
  coordinates. -/
  exists_isClosedImmersion : ∃ (σ : Type u) (_ : Finite σ)
    (i : X ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from S)),
    IsClosedImmersion i ∧ i ≫ pullback.snd _ _ = f

/-- A morphism `f : X ⟶ S` is *H-quasi-projective* if it is the composite of a quasi-compact
immersion `X ⟶ ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, for a finite set `σ` of homogeneous coordinates, and the
projection `ℙ^σ_S ⟶ S`. -/
@[mk_iff, stacks 01VW]
class IsHQuasiProjective (f : X ⟶ S) : Prop where
  /-- A quasi-compact immersion over `S` into a projective space over `S` on finitely many
  coordinates. -/
  exists_isImmersion : ∃ (σ : Type u) (_ : Finite σ)
    (i : X ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from S)),
    IsImmersion i ∧ QuasiCompact i ∧ i ≫ pullback.snd _ _ = f

/-! ### Projective space over a base -/

section ProjectiveSpace

/-- Projective space `Proj R[σ]` on finitely many coordinates is projective over `Spec R`. -/
instance isProjective_toSpecCoeff (R σ : Type u) [CommRing R] [Finite σ] :
    IsProjective (Proj.toSpecCoeff (homogeneousSubmodule σ R)) :=
  (Scheme.isProjective_iff_isProjectiveOver R _).mpr inferInstance

variable (σ : Type u)

/-- The morphism `ℙ^σ_X ⟶ ℙ^σ_S` of projective spaces induced by `f : X ⟶ S`, the identity on the
factor `Proj ℤ[σ]`. -/
noncomputable def projSpaceMap (f : X ⟶ S) :
    pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from X) ⟶
      pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f) (specULiftZIsTerminal.hom_ext _ _)

/-- The morphism `ℙ^σ_X ⟶ ℙ^σ_S` is the identity on the factor `Proj ℤ[σ]`. -/
@[reassoc (attr := simp)]
theorem projSpaceMap_fst (f : X ⟶ S) :
    projSpaceMap σ f ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The morphism `ℙ^σ_X ⟶ ℙ^σ_S` lies over `f : X ⟶ S`. -/
@[reassoc (attr := simp)]
theorem projSpaceMap_snd (f : X ⟶ S) :
    projSpaceMap σ f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f :=
  pullback.lift_snd _ _ _

/-- **Base change of projective space.** The morphism `ℙ^σ_X ⟶ ℙ^σ_S` induced by `f : X ⟶ S` is
the base change of `f` along `ℙ^σ_S ⟶ S`, so that `ℙ^σ_X = ℙ^σ_S ×_S X`. -/
theorem isPullback_projSpaceMap (f : X ⟶ S) :
    IsPullback (projSpaceMap σ f)
      (pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from X))
      (pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)) f := by
  refine IsPullback.of_right ?_ (projSpaceMap_snd σ f) (IsPullback.of_hasPullback _ _)
  rw [projSpaceMap_fst, show f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from X from
    specULiftZIsTerminal.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

/-- A morphism `i : Y ⟶ ℙ^σ_S` base changes along `f : X ⟶ S` to the morphism
`Y ×_S X ⟶ ℙ^σ_X` with components `Y ×_S X ⟶ Y ⟶ ℙ^σ_S ⟶ Proj ℤ[σ]` and `Y ×_S X ⟶ X`. -/
private theorem isPullback_pullbackLift_of_isPullback {Y' : Scheme.{u}} {f : X ⟶ S}
    {i : Y ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from S)}
    {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (h : IsPullback f' g' (i ≫ pullback.snd _ _) f) :
    IsPullback f'
      (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from X) (f' ≫ i ≫ pullback.fst _ _) g'
        (specULiftZIsTerminal.hom_ext _ _)) i (projSpaceMap σ f) := by
  refine (IsPullback.of_right ?_ ?_ (isPullback_projSpaceMap σ f).flip).flip
  · rw [pullback.lift_snd]
    exact h.flip
  · exact pullback.hom_ext (by simp) (by simp [h.w])

end ProjectiveSpace

/-! ### H-projective morphisms -/

section IsHProjective

/-- **H-projectivity through a closed immersion into `Proj ℤ[σ] ×_ℤ S`.** A morphism `f : X ⟶ S` is
H-projective exactly when, for some finite set `σ` of coordinates and some `g : X ⟶ Proj ℤ[σ]`,
the morphism `(g, f) : X ⟶ Proj ℤ[σ] ×_ℤ S` is a closed immersion. -/
theorem isHProjective_iff_exists_isClosedImmersion_pullbackLift (f : X ⟶ S) :
    IsHProjective f ↔ ∃ (σ : Type u) (_ : Finite σ)
      (g : X ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsClosedImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ _))
        (g := specULiftZIsTerminal.from S) g f (specULiftZIsTerminal.hom_ext _ _)) := by
  refine ⟨fun ⟨σ, hσ, i, hi, hf⟩ ↦ ⟨σ, hσ, i ≫ pullback.fst _ _, ?_⟩,
    fun ⟨σ, hσ, g, hg⟩ ↦ ⟨σ, hσ, _, hg, pullback.lift_snd _ _ _⟩⟩
  convert hi
  exact pullback.hom_ext (by simp) (by simp [hf])

/-- Projective spaces over `S` on two equinumerous sets of coordinates are isomorphic over `S`:
there is an isomorphism `ℙ^σ_S ⟶ ℙ^τ_S` commuting with the projections to `S`. -/
private theorem exists_isIso_pullback_snd {σ τ : Type u} (e : σ ≃ τ) :
    ∃ φ : pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) ⟶
      pullback (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S),
      IsIso φ ∧ φ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let E := Proj.polynomialIsoOfEquiv (ULift.{u} ℤ) e
  refine ⟨pullback.lift (pullback.fst _ _ ≫ E.hom) (pullback.snd _ _)
      (by simp [E, pullback.condition]),
    ⟨pullback.lift (pullback.fst _ _ ≫ E.inv) (pullback.snd _ _)
      (by simp [E, pullback.condition]),
      pullback.hom_ext (by simp) (by simp), pullback.hom_ext (by simp) (by simp)⟩,
    pullback.lift_snd _ _ _⟩

/-- **H-projectivity through `ℙⁿ_S`.** A morphism `f : X ⟶ S` is H-projective exactly when for some
`n ≥ 0` it is the composite of a closed immersion into `ℙⁿ_S = Proj ℤ[x₀, …, xₙ] ×_ℤ S` and the
projection to `S`. -/
theorem isHProjective_iff_exists_fin (f : X ⟶ S) :
    IsHProjective f ↔ ∃ (n : ℕ)
      (i : X ⟶ pullback
        (Proj.toSpecCoeff (homogeneousSubmodule (ULift.{u} (Fin (n + 1))) (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)),
      IsClosedImmersion i ∧ i ≫ pullback.snd _ _ = f := by
  refine ⟨fun ⟨σ, _, i, hi, hf⟩ ↦ ?_, fun ⟨n, i, hi, hf⟩ ↦ ⟨_, inferInstance, i, hi, hf⟩⟩
  cases isEmpty_or_nonempty σ
  · -- Projective space on no coordinates is `Proj (Sym 0)`, which is empty, so `X` is empty.
    let b : Module.Basis σ (ULift.{u} ℤ) (σ →₀ ULift.{u} ℤ) := Finsupp.basisSingleOne
    have : IsEmpty X := ⟨fun x ↦ isEmptyElim
      ((i ≫ pullback.fst _ _ ≫ b.projSymmetricAlgebraIsoPolynomial.inv) x)⟩
    have : Unique (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Unique (ULift (Fin 1)))
    exact ⟨0, f ≫ inv (pullback.snd _ _), inferInstance, by simp⟩
  · have : Fintype σ := Fintype.ofFinite σ
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := σ))
    obtain ⟨φ, _, hφ⟩ := exists_isIso_pullback_snd (S := S)
      ((Fintype.equivFin σ).trans ((finCongr hn).trans Equiv.ulift.symm))
    exact ⟨n, i ≫ φ, inferInstance, by rw [Category.assoc, hφ, hf]⟩

namespace IsHProjective

/-- **H-projective morphisms are projective.** -/
instance isProjective (f : X ⟶ S) [IsHProjective f] : IsProjective f := by
  obtain ⟨σ, _, i, _, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := f)
  infer_instance

/-- A closed immersion is H-projective: it is a closed subscheme of `ℙ⁰_S = S`. -/
instance of_isClosedImmersion (f : X ⟶ S) [IsClosedImmersion f] : IsHProjective f :=
  ⟨⟨PUnit, inferInstance, f ≫ inv (pullback.snd _ _), inferInstance, by simp⟩⟩

/-- **H-projective morphisms are stable under base change.** -/
instance : MorphismProperty.IsStableUnderBaseChange @IsHProjective.{u} where
  of_isPullback {X Y Y' S f g f' g'} h hg := by
    obtain ⟨σ, hσ, i, hi, rfl⟩ := hg.exists_isClosedImmersion
    exact ⟨σ, hσ, _, MorphismProperty.of_isPullback
      (isPullback_pullbackLift_of_isPullback σ h) hi, pullback.lift_snd _ _ _⟩

/-- **H-projective morphisms are stable under composition.** -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHProjective f] [IsHProjective g] :
    IsHProjective (f ≫ g) := by
  obtain ⟨σ, _, i, hi, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := f)
  obtain ⟨τ, _, j, hj, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := g)
  -- `X ⊆ ℙ^σ_Y ⊆ ℙ^σ_{ℙ^τ_S}`, where `ℙ^σ_{ℙ^τ_S}` is the product of `ℙ^σ_S` and `ℙ^τ_S` over `S`,
  -- which embeds into some `ℙ^ρ_S` by the Segre embedding.
  have : IsClosedImmersion (projSpaceMap σ j) :=
    MorphismProperty.of_isPullback (isPullback_projSpaceMap σ j).flip hj
  let P (ρ : Type u) : Over S := (Over.pullback (specULiftZIsTerminal.from S)).obj
    (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ))))
  obtain ⟨ρ, _, E, hE⟩ := exists_isClosedImmersion_pullback_finite_product
    (fun k : WalkingPair ↦ WalkingPair.casesOn k (P σ) (P τ)) <| by
      rintro (_ | _)
      exacts [⟨σ, inferInstance, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 _))⟩,
        ⟨τ, inferInstance, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 _))⟩]
  let e := (isPullback_projSpaceMap σ (P τ).hom).isoPullback ≪≫
    (Over.prodLeftIsoPullback (P σ) (P τ)).symm
  have hE' : E.left ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from S) = (prod.fst : P σ ⨯ P τ ⟶ P σ).left ≫
      pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) :=
    (Over.w E).trans (Over.w prod.fst).symm
  exact ⟨ρ, inferInstance, i ≫ projSpaceMap σ j ≫ e.hom ≫ E.left, inferInstance, by
    simp [e, hE', P]⟩

/-- H-projective morphisms form a multiplicative morphism property. -/
instance : MorphismProperty.IsMultiplicative @IsHProjective.{u} where
  id_mem _ := inferInstance
  comp_mem f g _ _ := comp f g

/-- H-projectivity cancels along separated morphisms: if `f ≫ g` is H-projective and `g` is
separated, then `f` is H-projective. -/
instance : MorphismProperty.HasOfPostcompProperty @IsHProjective.{u} @IsSeparated :=
  MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    fun _ _ _ _ ↦ inferInstanceAs (IsHProjective _)

/-- **Cancellation of H-projectivity.** If `f ≫ g` is H-projective and `g` is separated, then `f` is
H-projective. Thus a morphism over `S` from an H-projective `S`-scheme to a separated `S`-scheme
is H-projective. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHProjective (f ≫ g)] [IsSeparated g] :
    IsHProjective f :=
  MorphismProperty.of_postcomp _ _ g ‹_› ‹_›

end IsHProjective

/-- **H-projectivity over an affine base.** A scheme over `Spec R` is H-projective over `Spec R`
exactly when it is projective over `R`. -/
theorem isHProjective_iff_isProjectiveOver (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : IsHProjective (X ↘ Spec (.of R)) ↔ X.IsProjectiveOver R := by
  refine ⟨fun _ ↦ (Scheme.isProjective_iff_isProjectiveOver R X).mp inferInstance, fun _ ↦ ?_⟩
  obtain ⟨σ, hσ, j, _, hj⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_polynomial R (X := X)
  -- `Proj ℤ[σ] ×_ℤ Spec R` is `Proj R[σ]`, by base change of the coefficients.
  let : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
  have hpb := isPullback_projectiveCoeffMap_specULiftZ σ R
  exact ⟨σ, hσ, j ≫ hpb.isoPullback.hom, inferInstance, by
    rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← Proj.over_polynomial]
    exact comp_over j _⟩

end IsHProjective

/-! ### H-quasi-projective morphisms -/

namespace IsHQuasiProjective

/-- H-projective morphisms are H-quasi-projective. -/
instance of_isHProjective (f : X ⟶ S) [IsHProjective f] : IsHQuasiProjective f := by
  obtain ⟨σ, hσ, i, _, hf⟩ := IsHProjective.exists_isClosedImmersion (f := f)
  exact ⟨σ, hσ, i, inferInstance, inferInstance, hf⟩

/-- A quasi-compact immersion is H-quasi-projective: it is a locally closed subscheme of
`ℙ⁰_S = S`. -/
instance of_isImmersion (f : X ⟶ S) [IsImmersion f] [QuasiCompact f] : IsHQuasiProjective f :=
  ⟨⟨PUnit, inferInstance, f ≫ inv (pullback.snd _ _), inferInstance, inferInstance, by simp⟩⟩

/-- H-quasi-projective morphisms are quasi-compact. -/
instance quasiCompact (f : X ⟶ S) [IsHQuasiProjective f] : QuasiCompact f := by
  obtain ⟨σ, _, i, _, _, rfl⟩ := IsHQuasiProjective.exists_isImmersion (f := f)
  infer_instance

/-- H-quasi-projective morphisms are separated. -/
instance isSeparated (f : X ⟶ S) [IsHQuasiProjective f] : IsSeparated f := by
  obtain ⟨σ, _, i, _, _, rfl⟩ := IsHQuasiProjective.exists_isImmersion (f := f)
  infer_instance

/-- H-quasi-projective morphisms are locally of finite type. -/
instance locallyOfFiniteType (f : X ⟶ S) [IsHQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨σ, _, i, _, _, rfl⟩ := IsHQuasiProjective.exists_isImmersion (f := f)
  infer_instance

/-- **H-quasi-projective morphisms are stable under base change.** -/
instance : MorphismProperty.IsStableUnderBaseChange @IsHQuasiProjective.{u} where
  of_isPullback {X Y Y' S f g f' g'} h hg := by
    obtain ⟨σ, hσ, i, hi, hi', rfl⟩ := hg.exists_isImmersion
    have h' := isPullback_pullbackLift_of_isPullback σ h
    exact ⟨σ, hσ, _, MorphismProperty.of_isPullback h' hi, MorphismProperty.of_isPullback h' hi',
      pullback.lift_snd _ _ _⟩

end IsHQuasiProjective

/-- **H-projective morphisms are the universally closed H-quasi-projective morphisms.** -/
theorem isHProjective_iff_isHQuasiProjective_and_universallyClosed (f : X ⟶ S) :
    IsHProjective f ↔ IsHQuasiProjective f ∧ UniversallyClosed f := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨⟨σ, hσ, i, _, _, hf⟩, _⟩ ↦ ?_⟩
  -- The immersion `i : X ⟶ ℙ^σ_S` is closed since `X ⟶ S` is universally closed and
  -- `ℙ^σ_S ⟶ S` is separated.
  have : UniversallyClosed (i ≫ pullback.snd _ _) := hf ▸ inferInstance
  exact ⟨σ, hσ, i, IsClosedImmersion.of_comp_of_isSeparated i (pullback.snd _ _), hf⟩

end TauCeti.AlgebraicGeometry
