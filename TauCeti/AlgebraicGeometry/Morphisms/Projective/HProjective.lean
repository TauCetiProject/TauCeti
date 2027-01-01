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
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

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
finite-type quasi-coherent module), where the projective bundle need not be trivial and its fibre
dimension may be unbounded: a disjoint union of projective spaces `ℙⁿ_k`, one over each point `sₙ`
of an infinite disjoint union of points, is projective over that union but not H-projective. Over
the spectrum of a ring the two notions agree.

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
* `TauCeti.AlgebraicGeometry.isHQuasiProjective_iff_exists_fin` and
  `TauCeti.AlgebraicGeometry.isHQuasiProjective_iff_exists_isImmersion_pullbackLift`: the same two
  forms of H-quasi-projectivity, with quasi-compact immersions.
* H-quasi-projective morphisms are stable under base change and composition (a multiplicative
  morphism property), and are quasi-compact, separated and locally of finite type.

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

/-- `ℙ^σ_S` is a closed subscheme of `ℙⁿ_S` over `S` for some `n ≥ 0`: for `σ` empty it is empty,
and otherwise renaming the coordinates identifies it with `ℙⁿ_S` for `n + 1` the cardinality of
`σ`. -/
private theorem exists_isClosedImmersion_fin (σ : Type u) [Finite σ] (S : Scheme.{u}) :
    ∃ (n : ℕ) (φ : pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) ⟶ pullback
        (Proj.toSpecCoeff (homogeneousSubmodule (ULift.{u} (Fin (n + 1))) (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)),
      IsClosedImmersion φ ∧ φ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  cases isEmpty_or_nonempty σ
  · -- Projective space on no coordinates is `Proj (Sym 0)`, which is empty, so `ℙ^σ_S` is empty.
    let b : Module.Basis σ (ULift.{u} ℤ) (σ →₀ ULift.{u} ℤ) := Finsupp.basisSingleOne
    have : IsEmpty (pullback (C := Scheme.{u}) (Proj.toSpecCoeff (homogeneousSubmodule σ _))
        (specULiftZIsTerminal.from S)) :=
      ⟨fun x ↦ isEmptyElim ((pullback.fst _ _ ≫ b.projSymmetricAlgebraIsoPolynomial.inv) x)⟩
    have : Unique (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Unique (ULift (Fin 1)))
    exact ⟨0, pullback.snd _ _ ≫ inv (pullback.snd _ _), inferInstance, by simp⟩
  · have : Fintype σ := Fintype.ofFinite σ
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := σ))
    -- Renaming the coordinates gives an isomorphism `ℙ^σ_S ≅ ℙⁿ_S` over `S`.
    let E := Proj.polynomialIsoOfEquiv (ULift.{u} ℤ)
      ((Fintype.equivFin σ).trans ((finCongr hn).trans Equiv.ulift.symm))
    exact ⟨n, pullback.map _ _ _ _ E.hom (𝟙 S) (𝟙 _) (by simp [E]) (by simp), inferInstance,
      by simp⟩

/-- **The Segre step.** For finite `σ` and `τ`, projective space `ℙ^σ` over `ℙ^τ_S` is a closed
subscheme of some `ℙ^ρ_S` over `S`: it is the product of `ℙ^σ_S` and `ℙ^τ_S` over `S`, which embeds
into a projective space over `S` by the Segre embedding. -/
private theorem exists_isClosedImmersion_pullback_pullback (σ τ : Type u) [Finite σ] [Finite τ]
    (S : Scheme.{u}) :
    ∃ (ρ : Type u) (_ : Finite ρ)
      (E : pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
          (specULiftZIsTerminal.from (pullback
            (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
            (specULiftZIsTerminal.from S))) ⟶
        pullback (Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ)))
          (specULiftZIsTerminal.from S)),
      IsClosedImmersion E ∧ E ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
  let π (ρ : Type u) := Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ))
  let P (ρ : Type u) : Over S := (Over.pullback (specULiftZIsTerminal.from S)).obj
    (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ))))
  obtain ⟨ρ, _, E, hE⟩ := exists_isClosedImmersion_pullback_finite_product
    (fun k : WalkingPair ↦ WalkingPair.casesOn k (P σ) (P τ)) <| by
      rintro (_ | _)
      exacts [⟨σ, inferInstance, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 _))⟩,
        ⟨τ, inferInstance, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 _))⟩]
  let e := (isPullback_mapSnd_snd (P τ).hom _ (specULiftZIsTerminal.comp_from _)
    (π σ)).isoPullback ≪≫ (Over.prodLeftIsoPullback (P σ) (P τ)).symm
  have hE' : E.left ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule ρ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from S) = (prod.fst : P σ ⨯ P τ ⟶ P σ).left ≫
      pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) :=
    (Over.w E).trans (Over.w prod.fst).symm
  exact ⟨ρ, inferInstance, e.hom ≫ E.left, inferInstance, by simp [e, hE', P, π]⟩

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
  obtain ⟨n, φ, _, hφ⟩ := exists_isClosedImmersion_fin σ S
  exact ⟨n, i ≫ φ, inferInstance, by simp [hφ, hf]⟩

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
    -- `ℙ^σ_X ⟶ ℙ^σ_S` is the base change of `f`, so `i` base changes to `Y' ⟶ ℙ^σ_X`.
    have t := isPullback_mapSnd_snd f (specULiftZIsTerminal.from S)
      (specULiftZIsTerminal.comp_from f) (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
    exact ⟨σ, hσ, _, MorphismProperty.of_isPullback (h.of_bot' t) hi, t.lift_snd _ _ _⟩

/-- **H-projective morphisms are stable under composition.** -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHProjective f] [IsHProjective g] :
    IsHProjective (f ≫ g) := by
  obtain ⟨σ, _, i, hi, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := f)
  obtain ⟨τ, _, j, hj, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := g)
  -- `X ⊆ ℙ^σ_Y ⊆ ℙ^σ_{ℙ^τ_S}`, which is a closed subscheme of some `ℙ^ρ_S` by the Segre step.
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_mapSnd_snd j _ (specULiftZIsTerminal.comp_from j)
      (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))).flip hj
  obtain ⟨ρ, _, E, _, hE⟩ := exists_isClosedImmersion_pullback_pullback σ τ S
  exact ⟨ρ, inferInstance, i ≫ pullback.mapSnd _ _ _ j (specULiftZIsTerminal.comp_from j) ≫ E,
    inferInstance, by simp [hE]⟩

/-- The base change `X ×_S Y ⟶ Y` of an H-projective morphism `X ⟶ S` is H-projective. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [IsHProjective f] :
    IsHProjective (pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

/-- The base change `X ×_S Y ⟶ X` of an H-projective morphism `Y ⟶ S` is H-projective. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [IsHProjective g] :
    IsHProjective (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip ‹_›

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

section IsHQuasiProjective

/-- **H-quasi-projectivity through an immersion into `Proj ℤ[σ] ×_ℤ S`.** A morphism `f : X ⟶ S` is
H-quasi-projective exactly when, for some finite set `σ` of coordinates and some
`g : X ⟶ Proj ℤ[σ]`, the morphism `(g, f) : X ⟶ Proj ℤ[σ] ×_ℤ S` is a quasi-compact immersion. -/
theorem isHQuasiProjective_iff_exists_isImmersion_pullbackLift (f : X ⟶ S) :
    IsHQuasiProjective f ↔ ∃ (σ : Type u) (_ : Finite σ)
      (g : X ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ _))
          (g := specULiftZIsTerminal.from S) g f (specULiftZIsTerminal.hom_ext _ _)) ∧
        QuasiCompact (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ _))
          (g := specULiftZIsTerminal.from S) g f (specULiftZIsTerminal.hom_ext _ _)) := by
  refine ⟨fun ⟨σ, hσ, i, hi, hi', hf⟩ ↦ ⟨σ, hσ, i ≫ pullback.fst _ _, ?_⟩,
    fun ⟨σ, hσ, g, hg, hg'⟩ ↦ ⟨σ, hσ, _, hg, hg', pullback.lift_snd _ _ _⟩⟩
  have h : pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ _))
      (g := specULiftZIsTerminal.from S) (i ≫ pullback.fst _ _) f
      (specULiftZIsTerminal.hom_ext _ _) = i :=
    pullback.hom_ext (by simp) (by simp [hf])
  rw [h]
  exact ⟨hi, hi'⟩

/-- **H-quasi-projectivity through `ℙⁿ_S`.** A morphism `f : X ⟶ S` is H-quasi-projective exactly
when for some `n ≥ 0` it is the composite of a quasi-compact immersion into
`ℙⁿ_S = Proj ℤ[x₀, …, xₙ] ×_ℤ S` and the projection to `S`. -/
theorem isHQuasiProjective_iff_exists_fin (f : X ⟶ S) :
    IsHQuasiProjective f ↔ ∃ (n : ℕ)
      (i : X ⟶ pullback
        (Proj.toSpecCoeff (homogeneousSubmodule (ULift.{u} (Fin (n + 1))) (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)),
      IsImmersion i ∧ QuasiCompact i ∧ i ≫ pullback.snd _ _ = f := by
  refine ⟨fun ⟨σ, _, i, _, _, hf⟩ ↦ ?_,
    fun ⟨n, i, hi, hi', hf⟩ ↦ ⟨_, inferInstance, i, hi, hi', hf⟩⟩
  obtain ⟨n, φ, _, hφ⟩ := exists_isClosedImmersion_fin σ S
  exact ⟨n, i ≫ φ, inferInstance, inferInstance, by simp [hφ, hf]⟩

end IsHQuasiProjective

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
    have t := isPullback_mapSnd_snd f (specULiftZIsTerminal.from S)
      (specULiftZIsTerminal.comp_from f) (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
    exact ⟨σ, hσ, _, MorphismProperty.of_isPullback (h.of_bot' t) hi,
      MorphismProperty.of_isPullback (h.of_bot' t) hi', t.lift_snd _ _ _⟩

/-- **H-quasi-projective morphisms are stable under composition.** -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHQuasiProjective f] [IsHQuasiProjective g] :
    IsHQuasiProjective (f ≫ g) := by
  obtain ⟨σ, _, i, _, _, rfl⟩ := IsHQuasiProjective.exists_isImmersion (f := f)
  obtain ⟨τ, _, j, hj, hj', rfl⟩ := IsHQuasiProjective.exists_isImmersion (f := g)
  -- `X ⊆ ℙ^σ_Y ⊆ ℙ^σ_{ℙ^τ_S}`, which is a closed subscheme of some `ℙ^ρ_S` by the Segre step.
  have t := (isPullback_mapSnd_snd j _ (specULiftZIsTerminal.comp_from j)
    (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))).flip
  have := MorphismProperty.of_isPullback (P := @IsImmersion) t hj
  have := MorphismProperty.of_isPullback (P := @QuasiCompact) t hj'
  obtain ⟨ρ, _, E, _, hE⟩ := exists_isClosedImmersion_pullback_pullback σ τ S
  exact ⟨ρ, inferInstance, i ≫ pullback.mapSnd _ _ _ j (specULiftZIsTerminal.comp_from j) ≫ E,
    inferInstance, inferInstance, by simp [hE]⟩

/-- H-quasi-projective morphisms form a multiplicative morphism property. -/
instance : MorphismProperty.IsMultiplicative @IsHQuasiProjective.{u} where
  id_mem _ := inferInstance
  comp_mem f g _ _ := comp f g

/-- The base change `X ×_S Y ⟶ Y` of an H-quasi-projective morphism `X ⟶ S` is
H-quasi-projective. -/
instance pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [IsHQuasiProjective f] :
    IsHQuasiProjective (pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

/-- The base change `X ×_S Y ⟶ X` of an H-quasi-projective morphism `Y ⟶ S` is
H-quasi-projective. -/
instance pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [IsHQuasiProjective g] :
    IsHQuasiProjective (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip ‹_›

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
