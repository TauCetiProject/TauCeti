/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections

/-!
# Base change of exterior powers of relative differentials

For any cartesian square of schemes `X' ⟶ X` over `Y' ⟶ Y`, the pullback of the `q`-th exterior
power `⋀^q Ω_{X/Y}` is canonically isomorphic to `⋀^q Ω_{X'/Y'}`:
`g'^* (⋀^q Ω_{X/Y}) ≅ ⋀^q Ω_{X'/Y'}` ([Kat72, (1.0.3.6)]). No flatness or finiteness assumption is
needed, and the base schemes `Y`, `Y'` are arbitrary (not required to be affine). In particular,
for the Frobenius twist square `X^{(p)} = X ×_S S` along `F_{abs, S} : S ⟶ S` ([Kat72, (2.0.1)]),
this gives the canonical isomorphism `σ_{X/S}^* (⋀^q Ω_{X/S}) ≅ ⋀^q Ω_{X^{(p)}/S}`.

## Main definitions

* `CategoryTheory.CommSq.exteriorPowerRelativeDifferentialsPullbackHom`: the canonical map
  `g'^* (⋀^q Ω_{X/Y}) ⟶ ⋀^q Ω_{X'/Y'}` of any commutative square.
* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso`: the base-change
  isomorphism `g'^* (⋀^q Ω_{X/Y}) ≅ ⋀^q Ω_{X'/Y'}`.

## Main results

* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso_hom`: formula for the
  forward map.
* `CategoryTheory.IsPullback.exteriorPowerRelativeDifferentialsBaseChangeIso_inv_comp`: inverse
  characterization via `relativeDifferentialsBaseChangeIso`.
* `exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSectionsLE_mk_d`: the canonical map of
  a commutative square sends the pullback of `d a₁ ∧ ⋯ ∧ d a_q` to `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)`.
* `exteriorPowerRelativeDifferentialsBaseChangeIso_hom_app_pullbackSectionsLE_mk_d`,
  `exteriorPowerRelativeDifferentialsBaseChangeIso_inv_app_mk_d_appLE`:
  section-level evaluation of the base-change isomorphism and its inverse on wedges of
  differentials.

## References

* [Kat72] N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, (1.0.3.6) for base change of `Ω^q` and
  (2.0.1) for the Frobenius twist square.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

namespace CategoryTheory.CommSq

/-- The canonical map `g'^* (⋀^q Ω_{X/Y}) ⟶ ⋀^q Ω_{X'/Y'}` of a commutative square of schemes
`X' ⟶ X` over `Y' ⟶ Y`: the exterior-power pullback comparison followed by `⋀^q` of
`relativeDifferentialsPullbackHom`. -/
def exteriorPowerRelativeDifferentialsPullbackHom (sq : CommSq g' f' f g) (q : ℕ) :
    (Modules.pullback g').obj ((Modules.exteriorPower q).obj f.relativeDifferentials)
      ⟶ (Modules.exteriorPower q).obj f'.relativeDifferentials :=
  (Modules.pullbackExteriorPowerComparison g' q).app f.relativeDifferentials ≫
    (Modules.exteriorPower q).map sq.relativeDifferentialsPullbackHom

/-- `exteriorPowerRelativeDifferentialsPullbackHom` is the exterior-power pullback comparison
followed by `⋀^q` of `relativeDifferentialsPullbackHom`. -/
lemma exteriorPowerRelativeDifferentialsPullbackHom_def (sq : CommSq g' f' f g) (q : ℕ) :
    sq.exteriorPowerRelativeDifferentialsPullbackHom q =
      (Modules.pullbackExteriorPowerComparison g' q).app f.relativeDifferentials ≫
        (Modules.exteriorPower q).map sq.relativeDifferentialsPullbackHom := by
  rw [exteriorPowerRelativeDifferentialsPullbackHom]

/-- Over an open `V ≤ g'⁻¹ U`, `exteriorPowerRelativeDifferentialsPullbackHom`
sends the pullback of a wedge `d a₁ ∧ ⋯ ∧ d a_q` to `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSectionsLE_mk_d
    (sq : CommSq g' f' f g) (q : ℕ) (U : X.Opens) (V : X'.Opens) (hV : V ≤ g' ⁻¹ᵁ U)
    (a : Fin q → Γ(X, U)) :
    (sq.exteriorPowerRelativeDifferentialsPullbackHom q).app V
        (g'.pullbackSectionsLE _ U V hV
          (f.relativeDifferentials.exteriorPowerSections U q
            (ModuleCat.exteriorPower.mk fun k ↦
              f.universalDerivation.d (X := .op U) (a k)))) =
      f'.relativeDifferentials.exteriorPowerSections V q
        (ModuleCat.exteriorPower.mk fun k ↦
          f'.universalDerivation.d (X := .op V) (g'.appLE U V hV (a k))) := by
  rw [exteriorPowerRelativeDifferentialsPullbackHom_def, Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  refine (congrArg _
    (Modules.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk
      f.relativeDifferentials g' U V hV _)).trans ?_
  refine (Modules.exteriorPower_map_app_exteriorPowerSections_mk _ _ _ _).trans ?_
  congr 2
  ext k
  exact sq.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d U V hV (a k)

/-- Over `g'⁻¹ U`, `exteriorPowerRelativeDifferentialsPullbackHom` sends the
pullback of `d a₁ ∧ ⋯ ∧ d a_q` to `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSections_mk_d
    (sq : CommSq g' f' f g) (q : ℕ) (U : X.Opens) (a : Fin q → Γ(X, U)) :
    (sq.exteriorPowerRelativeDifferentialsPullbackHom q).app (g' ⁻¹ᵁ U)
        (g'.pullbackSections _ U
          (f.relativeDifferentials.exteriorPowerSections U q
            (ModuleCat.exteriorPower.mk fun k ↦
              f.universalDerivation.d (X := .op U) (a k)))) =
      f'.relativeDifferentials.exteriorPowerSections (g' ⁻¹ᵁ U) q
        (ModuleCat.exteriorPower.mk fun k ↦
          f'.universalDerivation.d (X := .op (g' ⁻¹ᵁ U)) (g'.app U (a k))) := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (congrArg _ (g'.pullbackSectionsLE_self
      ((Modules.exteriorPower q).obj f.relativeDifferentials) U _).symm).trans
      (sq.exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSectionsLE_mk_d
        q U (g' ⁻¹ᵁ U) le_rfl a)

end CategoryTheory.CommSq

namespace CategoryTheory.IsPullback

/-- **Exterior powers of relative differentials commute with arbitrary base change.** For any
cartesian square `H : IsPullback g' f' f g` of schemes, the pullback of `⋀^q Ω_{X/Y}` along `g'`
is canonically isomorphic to `⋀^q Ω_{X'/Y'}`. -/
def exteriorPowerRelativeDifferentialsBaseChangeIso (H : IsPullback g' f' f g) (q : ℕ) :
    (Modules.pullback g').obj ((Modules.exteriorPower q).obj f.relativeDifferentials)
      ≅ (Modules.exteriorPower q).obj f'.relativeDifferentials :=
  f.relativeDifferentials.pullbackExteriorPowerIso g' q ≪≫
    (Modules.exteriorPower q).mapIso H.relativeDifferentialsBaseChangeIso

/-- The forward map of `exteriorPowerRelativeDifferentialsBaseChangeIso` is the canonical map
`exteriorPowerRelativeDifferentialsPullbackHom` of the underlying commutative square. -/
@[simp]
lemma exteriorPowerRelativeDifferentialsBaseChangeIso_hom (H : IsPullback g' f' f g) (q : ℕ) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).hom =
      H.toCommSq.exteriorPowerRelativeDifferentialsPullbackHom q := by
  simp [exteriorPowerRelativeDifferentialsBaseChangeIso,
    CommSq.exteriorPowerRelativeDifferentialsPullbackHom_def]

/-- Composing the inverse of `exteriorPowerRelativeDifferentialsBaseChangeIso` with the exterior
power pullback comparison yields `⋀^q` of `H.relativeDifferentialsBaseChangeIso.inv`. -/
@[reassoc (attr := simp)]
lemma exteriorPowerRelativeDifferentialsBaseChangeIso_inv_comp (H : IsPullback g' f' f g)
    (q : ℕ) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).inv ≫
        (Modules.pullbackExteriorPowerComparison g' q).app f.relativeDifferentials =
      (Modules.exteriorPower q).map H.relativeDifferentialsBaseChangeIso.inv := by
  simp [exteriorPowerRelativeDifferentialsBaseChangeIso,
    ← Modules.pullbackExteriorPowerIso_hom]

/-- Over an open `V ≤ g'⁻¹ U`, the forward map of `exteriorPowerRelativeDifferentialsBaseChangeIso`
sends the pullback of a wedge `d a₁ ∧ ⋯ ∧ d a_q` to `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsBaseChangeIso_hom_app_pullbackSectionsLE_mk_d
    (H : IsPullback g' f' f g) (q : ℕ) (U : X.Opens) (V : X'.Opens) (hV : V ≤ g' ⁻¹ᵁ U)
    (a : Fin q → Γ(X, U)) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).hom.app V
        (g'.pullbackSectionsLE _ U V hV
          (f.relativeDifferentials.exteriorPowerSections U q
            (ModuleCat.exteriorPower.mk fun k ↦
              f.universalDerivation.d (X := .op U) (a k)))) =
      f'.relativeDifferentials.exteriorPowerSections V q
        (ModuleCat.exteriorPower.mk fun k ↦
          f'.universalDerivation.d (X := .op V) (g'.appLE U V hV (a k))) := by
  rw [exteriorPowerRelativeDifferentialsBaseChangeIso_hom]
  exact H.toCommSq.exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSectionsLE_mk_d
    q U V hV a

/-- Over `g'⁻¹ U`, the forward map of `exteriorPowerRelativeDifferentialsBaseChangeIso` sends the
pullback of `d a₁ ∧ ⋯ ∧ d a_q` to `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsBaseChangeIso_hom_app_pullbackSections_mk_d
    (H : IsPullback g' f' f g) (q : ℕ) (U : X.Opens) (a : Fin q → Γ(X, U)) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).hom.app (g' ⁻¹ᵁ U)
        (g'.pullbackSections _ U
          (f.relativeDifferentials.exteriorPowerSections U q
            (ModuleCat.exteriorPower.mk fun k ↦
              f.universalDerivation.d (X := .op U) (a k)))) =
      f'.relativeDifferentials.exteriorPowerSections (g' ⁻¹ᵁ U) q
        (ModuleCat.exteriorPower.mk fun k ↦
          f'.universalDerivation.d (X := .op (g' ⁻¹ᵁ U)) (g'.app U (a k))) := by
  rw [exteriorPowerRelativeDifferentialsBaseChangeIso_hom]
  exact H.toCommSq.exteriorPowerRelativeDifferentialsPullbackHom_app_pullbackSections_mk_d q U a

/-- Over an open `V ≤ g'⁻¹ U`, the inverse of `exteriorPowerRelativeDifferentialsBaseChangeIso`
sends `d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)` back to the pullback of `d a₁ ∧ ⋯ ∧ d a_q`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsBaseChangeIso_inv_app_mk_d_appLE
    (H : IsPullback g' f' f g) (q : ℕ) (U : X.Opens) (V : X'.Opens) (hV : V ≤ g' ⁻¹ᵁ U)
    (a : Fin q → Γ(X, U)) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).inv.app V
        (f'.relativeDifferentials.exteriorPowerSections V q
          (ModuleCat.exteriorPower.mk fun k ↦
            f'.universalDerivation.d (X := .op V) (g'.appLE U V hV (a k)))) =
      g'.pullbackSectionsLE _ U V hV
        (f.relativeDifferentials.exteriorPowerSections U q
          (ModuleCat.exteriorPower.mk fun k ↦
            f.universalDerivation.d (X := .op U) (a k))) := by
  rw [← H.exteriorPowerRelativeDifferentialsBaseChangeIso_hom_app_pullbackSectionsLE_mk_d
    q U V hV a, Iso.modules_hom_inv_id_app_apply]

/-- Over `g'⁻¹ U`, the inverse of `exteriorPowerRelativeDifferentialsBaseChangeIso` sends
`d (g'^♯ a₁) ∧ ⋯ ∧ d (g'^♯ a_q)` back to the pullback of `d a₁ ∧ ⋯ ∧ d a_q`. -/
@[simp↓]
theorem exteriorPowerRelativeDifferentialsBaseChangeIso_inv_app_mk_d
    (H : IsPullback g' f' f g) (q : ℕ) (U : X.Opens) (a : Fin q → Γ(X, U)) :
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso q).inv.app (g' ⁻¹ᵁ U)
        (f'.relativeDifferentials.exteriorPowerSections (g' ⁻¹ᵁ U) q
          (ModuleCat.exteriorPower.mk fun k ↦
            f'.universalDerivation.d (X := .op (g' ⁻¹ᵁ U)) (g'.app U (a k)))) =
      g'.pullbackSections _ U
        (f.relativeDifferentials.exteriorPowerSections U q
          (ModuleCat.exteriorPower.mk fun k ↦
            f.universalDerivation.d (X := .op U) (a k))) := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (H.exteriorPowerRelativeDifferentialsBaseChangeIso_inv_app_mk_d_appLE
      q U (g' ⁻¹ᵁ U) le_rfl a).trans
      (g'.pullbackSectionsLE_self ((Modules.exteriorPower q).obj f.relativeDifferentials) U _)

end CategoryTheory.IsPullback

end
