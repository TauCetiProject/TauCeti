/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.WeaklyHolomorphicForm
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Descent

/-!
# Extension of scalars for weakly holomorphic forms of multiplicative level `N`

Let `R` be a commutative ring and `N ≥ 1`. A weakly holomorphic form of weight `k` on the
multiplicative level problem over `Ell/R` is a rule assigning a section of `ω_{E/S}^{⊗k}` to every
elliptic curve `E/S` over an `R`-scheme with a closed immersion of group schemes `α : μ_N ↪ E[N]`,
compatibly with base change. These are the arithmetic modular forms of Deligne and Serre before any
condition at the cusps.

The multiplicative level problem over `Ell/R'` is the restriction of the one over `Ell/R` along
every ring homomorphism `φ : R →+* R'`, so a form over `R` gives a form over `R'` by the same rule
(`weaklyHolomorphicForms.multiplicativeLevelBaseChange`). If fine modular curves `Y_μ(N)` represent
the problems over `R` and over `R'`, the identification of forms with sections of `ω^{⊗k}` over
these curves (`weaklyHolomorphicForms.universalEquiv`) turns extension of scalars of forms into
pullback of sections along the classifying morphism from the curve over `R'` to the curve over `R`.
For `N ≥ 4` and a primitive section of `μ_N` over `R` the curve is constructed in
`ModuliProblem.multiplicativeLevelRepresentableBy`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.multiplicativeLevelBaseChange φ`:
  extension of scalars of forms on the multiplicative level problem.

## Main results

* `ModuliProblem.weaklyHolomorphicForms.multiplicativeLevelBaseChange_id` and
  `ModuliProblem.weaklyHolomorphicForms.multiplicativeLevelBaseChange_comp`: extension of scalars is
  functorial in the base ring.
* `ModuliProblem.weaklyHolomorphicForms.universalEquiv_multiplicativeLevelBaseChange`: on a fine
  modular curve, extension of scalars is pullback of sections.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.1.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular Functions of One
  Variable III, Lecture Notes in Mathematics 350, 1973, §1.2.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms

noncomputable section

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') {N : ℕ} [NeZero N] {k : ℕ}

/-- **Extension of scalars of weakly holomorphic forms on the multiplicative level problem** along
`φ : R →+* R'`: the same rule, on elliptic curves over `R'`-schemes with a closed immersion
`μ_N ↪ E[N]`. -/
def multiplicativeLevelBaseChange :
    (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k →ₛₗ[φ]
      (multiplicativeLevel (Spec (.of R')) N).weaklyHolomorphicForms k :=
  (congr (multiplicativeLevelRestrictIso (Spec.map (CommRingCat.ofHom φ)))).toLinearMap.comp
    (baseChange φ)

/-- `multiplicativeLevelBaseChange` is the general extension of scalars `baseChange`, followed by
the identification of the restricted problem with the multiplicative level problem over `R'`. -/
theorem multiplicativeLevelBaseChange_def
    (F : (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k) :
    multiplicativeLevelBaseChange φ F =
      congr (multiplicativeLevelRestrictIso (Spec.map (CommRingCat.ofHom φ))) (baseChange φ F) :=
  (rfl)

/-- The extension of scalars of `F` takes at `(E/S, α)` the value of `F` at `(E/S, α)`, with `S`
regarded as an `R`-scheme. -/
@[simp]
theorem multiplicativeLevelBaseChange_apply
    (F : (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k)
    (X : EllObj (Spec (.of R'))) (α : (multiplicativeLevel (Spec (.of R')) N).obj (op X)) :
    multiplicativeLevelBaseChange φ F X α =
      EllObj.mapDifferentialPowerSections φ X k
        (F ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X)
          ((multiplicativeLevelEquiv ((EllObj.map _).obj X)).symm
            (multiplicativeLevelEquiv X α))) := by
  have h := multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_inv_app
    (Spec.map (CommRingCat.ofHom φ)) X α
  rw [← h]
  simp [multiplicativeLevelBaseChange_def]

/-- The coefficient of the extension of scalars of `F` on `(E/S, α)` is the coefficient of `F` on
`(E/S, α)`, with `S` regarded as an `R`-scheme. -/
@[simp]
theorem coefficient_multiplicativeLevelBaseChange
    (F : (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k)
    {X : EllObj (Spec (.of R'))} (α : (multiplicativeLevel (Spec (.of R')) N).obj (op X))
    {η : Γ(X.curve.invariantDifferentialLine.obj, ⊤)}
    (hη : X.curve.invariantDifferentialLine.obj.nonvanishingLocus η = ⊤) :
    coefficient (multiplicativeLevelBaseChange φ F) α hη =
      coefficient (Y := (EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X) F
        ((multiplicativeLevelEquiv ((EllObj.map _).obj X)).symm (multiplicativeLevelEquiv X α))
        hη := by
  have h := multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_inv_app
    (Spec.map (CommRingCat.ofHom φ)) X α
  rw [← h, Equiv.symm_apply_apply, multiplicativeLevelBaseChange_def, congr_apply,
    coefficient_comap, coefficient_baseChange]

/-- Replacing the structure morphism of `S` by an equal one does not change the closed immersion
`μ_N ↪ E[N]` of a level structure on `E/S`. -/
private theorem map_eqToHom_multiplicativeLevelEquiv_symm {B : Scheme.{u}} (X : EllObj B)
    {s : X.base ⟶ B} (hs : s = X.structureMap)
    (a : {a : (GroupScheme.mu X.base N).X ⟶ (X.curve.torsion N).X //
      IsMonHom a ∧ IsClosedImmersion a.left}) :
    (multiplicativeLevel B N).map (eqToHom (by rw [hs])).op
        ((multiplicativeLevelEquiv X).symm a) =
      (multiplicativeLevelEquiv ⟨X.base, s, X.curve⟩).symm a := by
  subst hs
  simp

/-- Extension of scalars along the identity of `R` is the identity. -/
@[simp]
theorem multiplicativeLevelBaseChange_id :
    multiplicativeLevelBaseChange (N := N) (k := k) (RingHom.id R) = LinearMap.id := by
  ext F X α
  have h := baseChange_id_apply F X
    ((multiplicativeLevelEquiv X).symm (multiplicativeLevelEquiv X α))
  rw [baseChange_apply] at h
  rw [multiplicativeLevelBaseChange_apply, LinearMap.id_apply]
  -- `EllObj.map p` sends `(E/S)` to `⟨X.base, X.structureMap ≫ p, X.curve⟩` by definition
  exact (congrArg (fun β ↦ EllObj.mapDifferentialPowerSections _ X k (F _ β))
    (map_eqToHom_multiplicativeLevelEquiv_symm X
      (s := X.structureMap ≫ Spec.map (CommRingCat.ofHom (RingHom.id R))) (by simp) _).symm).trans
        (h.trans (congrArg (F X) (Equiv.symm_apply_apply _ α)))

/-- Extension of scalars along a composite `ψ ∘ φ` is extension along `φ` and then along `ψ`. -/
theorem multiplicativeLevelBaseChange_comp {R'' : Type u} [CommRing R''] (ψ : R' →+* R'')
    (F : (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k) :
    multiplicativeLevelBaseChange (ψ.comp φ) F =
      multiplicativeLevelBaseChange ψ (multiplicativeLevelBaseChange φ F) := by
  ext X α
  -- `X'` and `X''` are the elliptic curve `X` over `R'` and over `R`
  let X' := (EllObj.map (Spec.map (CommRingCat.ofHom ψ))).obj X
  let X'' := (EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X'
  have hs : X.structureMap ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) = X''.structureMap := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    -- `X''.structureMap` is the composite bracketed to the left, by `EllObj.map_obj_structureMap`
    exact (Category.assoc _ _ _).symm
  have h := baseChange_comp_apply φ ψ F X
    ((multiplicativeLevelEquiv X'').symm (multiplicativeLevelEquiv X α))
  rw [baseChange_apply, baseChange_apply, baseChange_apply] at h
  rw [multiplicativeLevelBaseChange_apply, multiplicativeLevelBaseChange_apply,
    multiplicativeLevelBaseChange_apply]
  -- `EllObj.map p` sends `(E/S)` to `⟨X.base, X.structureMap ≫ p, X.curve⟩` by definition
  exact (congrArg (fun β ↦ EllObj.mapDifferentialPowerSections _ X k (F _ β))
    (map_eqToHom_multiplicativeLevelEquiv_symm X'' hs _).symm).trans
      (h.trans (congrArg (fun a ↦ EllObj.mapDifferentialPowerSections ψ X k
        (EllObj.mapDifferentialPowerSections φ X' k
          (F X'' ((multiplicativeLevelEquiv X'').symm a))))
            (Equiv.apply_symm_apply (multiplicativeLevelEquiv X') _).symm))

/-- **Extension of scalars is pullback of sections.** Let `U` and `U'` represent the multiplicative
level problems over `R` and over `R'`. The section attached to the extension of scalars of a form
`F` is the pullback of the section attached to `F` along the arrow `U' ⟶ U` of `Ell/R` which
classifies the universal embedding of `μ_N` on `U'`. -/
theorem universalEquiv_multiplicativeLevelBaseChange {U : EllObj (Spec (.of R))}
    {U' : EllObj (Spec (.of R'))}
    (h : (multiplicativeLevel (Spec (.of R)) N).RepresentableBy U)
    (h' : (multiplicativeLevel (Spec (.of R')) N).RepresentableBy U')
    (F : (multiplicativeLevel (Spec (.of R)) N).weaklyHolomorphicForms k) :
    universalEquiv k h' (multiplicativeLevelBaseChange φ F) =
      EllObj.mapDifferentialPowerSections φ U' k
        ((h.homEquiv.symm ((multiplicativeLevelEquiv ((EllObj.map _).obj U')).symm
            (multiplicativeLevelEquiv U' (h'.homEquiv (𝟙 U'))))).pullbackDifferentialPower k
          (universalEquiv k h F)) := by
  rw [universalEquiv_apply, multiplicativeLevelBaseChange_apply,
    apply_eq_pullbackDifferentialPower h F]

end

end TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms
