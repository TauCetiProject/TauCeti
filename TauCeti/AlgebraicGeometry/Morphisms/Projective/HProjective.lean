/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Immersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Polynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre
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
* H-projective morphisms are stable under base change and composition, and closed immersions are
  H-projective. Composition uses the Segre embedding `ℙ^σ_ℤ ×_ℤ ℙ^τ_ℤ ⟶ ℙ^{σ × τ}_ℤ`.
* `TauCeti.AlgebraicGeometry.IsHProjective.of_comp`: if `f ≫ g` is H-projective and `g` is
  separated, then `f` is H-projective. In particular every morphism over `S` from an H-projective
  `S`-scheme to a separated `S`-scheme is H-projective.
* `TauCeti.AlgebraicGeometry.isHProjective_iff_isProjectiveOver`: a scheme over `Spec R` is
  H-projective over `Spec R` exactly when it is projective over `R`.
* `TauCeti.AlgebraicGeometry.isHProjective_iff_isHQuasiProjective_and_universallyClosed`: the
  H-projective morphisms are the universally closed H-quasi-projective ones.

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

/-- Projective space `Proj ℤ[σ] ×_ℤ S` on finitely many coordinates is projective over `S`. -/
instance isProjective_pullback_snd_toSpecCoeff (σ : Type u) [Finite σ]
    (g : S ⟶ Spec (.of (ULift.{u} ℤ))) :
    IsProjective (pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ))) g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) (isProjective_toSpecCoeff _ σ)

variable (σ : Type u)

/-- The morphism `ℙ^σ_X ⟶ ℙ^σ_S` induced by `f : X ⟶ S` is the base change of `f`. -/
private theorem isPullback_pullbackLift_snd (f : X ⟶ S) :
    IsPullback
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f) (specULiftZIsTerminal.hom_ext _ _))
      (pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from X))
      (pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)) f := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst, show f ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from X from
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
        (specULiftZIsTerminal.hom_ext _ _)) i
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f)
        (specULiftZIsTerminal.hom_ext _ _)) := by
  refine (IsPullback.of_right ?_ ?_ (isPullback_pullbackLift_snd σ f).flip).flip
  · rw [pullback.lift_snd]
    exact h.flip
  · exact pullback.hom_ext (by simp) (by simp [h.w])

/-- The morphism `Proj ℤ[σ] ×_ℤ (Proj ℤ[τ] ×_ℤ S) ⟶ Proj ℤ[σ × τ] ×_ℤ S` given by the Segre
embedding on the first two factors is the base change of the Segre embedding. -/
private theorem isPullback_segre (τ : Type u) :
    IsPullback
      (pullback.lift
        (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
          (specULiftZIsTerminal.hom_ext _ _) ≫ Proj.segre (σ := σ) (τ := τ) (ULift.{u} ℤ))
        (pullback.snd _ _ ≫ pullback.snd _ _) (specULiftZIsTerminal.hom_ext _ _) :
        pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
            (specULiftZIsTerminal.from (pullback
              (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
              (specULiftZIsTerminal.from S))) ⟶
          pullback (Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) (ULift.{u} ℤ)))
            (specULiftZIsTerminal.from S))
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (specULiftZIsTerminal.hom_ext _ _))
      (pullback.fst _ _) (Proj.segre (σ := σ) (τ := τ) (ULift.{u} ℤ)) := by
  set πσ := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ))
  set πτ := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))
  set P := pullback πτ (specULiftZIsTerminal.from S)
  set φ : pullback πσ (specULiftZIsTerminal.from P) ⟶ pullback πσ πτ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (specULiftZIsTerminal.hom_ext _ _)
  -- Associativity: `Proj ℤ[σ] ×_ℤ (Proj ℤ[τ] ×_ℤ S)` is `(Proj ℤ[σ] ×_ℤ Proj ℤ[τ]) ×_ℤ S`.
  have hleft : IsPullback (pullback.snd πσ (specULiftZIsTerminal.from P)) φ (pullback.fst _ _)
      (pullback.snd πσ πτ) := by
    refine IsPullback.of_bot ?_ (by simp [φ]) (IsPullback.of_hasPullback πσ πτ).flip
    rw [show φ ≫ pullback.fst πσ πτ = pullback.fst _ _ from pullback.lift_fst _ _ _,
      show pullback.fst πτ (specULiftZIsTerminal.from S) ≫ πτ = specULiftZIsTerminal.from P from
        specULiftZIsTerminal.hom_ext _ _]
    exact (IsPullback.of_hasPullback _ _).flip
  have hassoc := hleft.paste_horiz (IsPullback.of_hasPullback πτ (specULiftZIsTerminal.from S)).flip
  rw [← pullback.condition] at hassoc
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ (specULiftZIsTerminal.from S)).flip
  rw [pullback.lift_snd, Proj.segre_toSpecCoeff]
  exact hassoc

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
  let b : Module.Basis σ (ULift.{u} ℤ) (σ →₀ ULift.{u} ℤ) := Finsupp.basisSingleOne
  let E := b.projSymmetricAlgebraIsoPolynomial.symm ≪≫
    (b.reindex e).projSymmetricAlgebraIsoPolynomial
  have hE : E.hom ≫ Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)) =
      Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)) := by
    simp [E]
  have hE' : E.inv ≫ Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)) =
      Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)) := by
    rw [Iso.inv_comp_eq, hE]
  refine ⟨pullback.lift (pullback.fst _ _ ≫ E.hom) (pullback.snd _ _)
      (by simp [hE, pullback.condition]),
    ⟨pullback.lift (pullback.fst _ _ ≫ E.inv) (pullback.snd _ _)
      (by simp [hE', pullback.condition]),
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

/-- **H-projective morphisms are stable under composition.** If `X ⊆ ℙ^σ_Y` and `Y ⊆ ℙ^τ_S`, then
`X ⊆ ℙ^σ_Y ⊆ ℙ^σ_{ℙ^τ_S} = ℙ^σ_ℤ ×_ℤ ℙ^τ_ℤ ×_ℤ S ⊆ ℙ^{σ × τ}_S` by the Segre embedding. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHProjective f] [IsHProjective g] :
    IsHProjective (f ≫ g) := by
  obtain ⟨σ, _, i, hi, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := f)
  obtain ⟨τ, _, j, hj, rfl⟩ := IsHProjective.exists_isClosedImmersion (f := g)
  -- `m : ℙ^σ_Y ⟶ ℙ^σ_{ℙ^τ_S}` is the base change of `j`, and the Segre morphism
  -- `k : ℙ^σ_{ℙ^τ_S} ⟶ ℙ^{σ × τ}_S` is the base change of the Segre embedding.
  let m := pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
    (g := specULiftZIsTerminal.from
      (pullback (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S)))
    (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from Y)) (pullback.snd _ _ ≫ j) (specULiftZIsTerminal.hom_ext _ _)
  have : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (isPullback_pullbackLift_snd σ j).flip hj
  let k : pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from (pullback
          (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
          (specULiftZIsTerminal.from S))) ⟶
      pullback (Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) :=
    pullback.lift
      (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
        (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (specULiftZIsTerminal.hom_ext _ _) ≫ Proj.segre (σ := σ) (τ := τ) (ULift.{u} ℤ))
      (pullback.snd _ _ ≫ pullback.snd _ _) (specULiftZIsTerminal.hom_ext _ _)
  have : IsClosedImmersion k := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_segre (S := S) σ τ).flip inferInstance
  exact ⟨⟨σ × τ, inferInstance, i ≫ m ≫ k, inferInstance, by simp [m, k]⟩⟩

/-- **Cancellation of H-projectivity.** If `f ≫ g` is H-projective and `g` is separated, then `f` is
H-projective. Thus a morphism over `S` from an H-projective `S`-scheme to a separated `S`-scheme
is H-projective. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ S) [IsHProjective (f ≫ g)] [IsSeparated g] :
    IsHProjective f := by
  obtain ⟨σ, hσ, i, hi, hfg⟩ := IsHProjective.exists_isClosedImmersion (f := f ≫ g)
  let m := pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
    (g := specULiftZIsTerminal.from S)
    (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from Y))
    (pullback.snd _ _ ≫ g) (specULiftZIsTerminal.hom_ext _ _)
  have : IsSeparated m := MorphismProperty.of_isPullback (isPullback_pullbackLift_snd σ g).flip
    inferInstance
  let ι := pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
    (g := specULiftZIsTerminal.from Y) (i ≫ pullback.fst _ _) f (specULiftZIsTerminal.hom_ext _ _)
  have : IsClosedImmersion (ι ≫ m) := by
    convert hi
    exact pullback.hom_ext (by simp [ι, m]) (by simp [ι, m, hfg])
  exact ⟨σ, hσ, ι, IsClosedImmersion.of_comp ι m, pullback.lift_snd _ _ _⟩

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

/-- **H-quasi-projective morphisms are stable under base change.** -/
instance : MorphismProperty.IsStableUnderBaseChange @IsHQuasiProjective.{u} where
  of_isPullback {X Y Y' S f g f' g'} h hg := by
    obtain ⟨σ, hσ, i, hi, hi', rfl⟩ := hg.exists_isImmersion
    have h' := isPullback_pullbackLift_of_isPullback σ h
    exact ⟨σ, hσ, _, MorphismProperty.of_isPullback h' hi, MorphismProperty.of_isPullback h' hi',
      pullback.lift_snd _ _ _⟩

end IsHQuasiProjective

/-- **H-projective morphisms are the universally closed H-quasi-projective morphisms.** A
quasi-compact immersion `X ⟶ ℙ^σ_S` over `S` is closed when `X ⟶ S` is universally closed, since
`ℙ^σ_S ⟶ S` is separated. -/
theorem isHProjective_iff_isHQuasiProjective_and_universallyClosed (f : X ⟶ S) :
    IsHProjective f ↔ IsHQuasiProjective f ∧ UniversallyClosed f := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨⟨σ, hσ, i, _, _, hf⟩, _⟩ ↦ ?_⟩
  have : UniversallyClosed (i ≫ pullback.snd _ _) := hf ▸ inferInstance
  exact ⟨σ, hσ, i, IsClosedImmersion.of_comp_of_isSeparated i (pullback.snd _ _), hf⟩

end TauCeti.AlgebraicGeometry
