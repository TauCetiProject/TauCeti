/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.MatrixCurrents
public import TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel

/-!
# The critical fibres of `sl₂` and the action of `SL₂(K⸨t⸩)`

Let `K` be a field of characteristic zero and let `Û` be the completed enveloping algebra, at the
central value `a`, of the residue central extension of `sl₂⸨t⸩` for an invariant symmetric form `Φ`.
Suppose that `2 a Φ` is the Killing form, which is the critical level. By the Feigin--Frenkel
theorem for `sl₂` the center `Z` of `Û` is the coordinate algebra of the space of Laurent series
`q = ∑ⱼ q_j tʲ`, the potentials of the projective connections `∂_t² - q(t)`, with
`Sₙ ↦ q_{-n-2}` for the Segal--Sugawara modes `Sₙ`
(`TauCeti.CurrentAlgebra.slTwoFeiginFrenkelEquiv`).

A Laurent series `q ∈ K⸨t⸩` therefore gives a character `χ_q : Z → K`, the Feigin--Frenkel
isomorphism followed by evaluation at `q` (`TauCeti.CurrentAlgebra.slTwoCentralCharacter`). The
**critical fibre** at `q` is the category of discrete `Û`-modules on which `Z` acts through `χ_q`.

* A discrete module lies in the fibre at `q` exactly when each mode `Sₙ` acts on it by the scalar
  `q_{-n-2}` (`TauCeti.CurrentAlgebra.slTwoCriticalModules_iff_slTwoSugawaraMode_smul`).
* The fibres at two different series have only the zero modules in common
  (`TauCeti.CurrentAlgebra.subsingleton_of_slTwoCriticalModules`).

A matrix `g ∈ SL₂(K⸨t⸩)` acts on `Û` by the automorphism with
`g · ι(u) = ι(g u g⁻¹) - 2 Res tr(g⁻¹ g' u)`
(`TauCeti.CurrentAlgebra.slTwo_completedEnvelopingAut_toCompletedEnveloping`), and it fixes `Z`
pointwise. So twisting by the inverse automorphisms is a coherent action of the group `SL₂(K⸨t⸩)` on
every critical fibre (`TauCeti.CurrentAlgebra.slTwoCriticalMonoidalLeftAction`). The classifying
pseudofunctor of this action is `TauCeti.CurrentAlgebra.slTwoCriticalPseudofunctor`. Its unit and
composition comparisons are not chosen: they are the comparisons `ModuleCat.restrictScalarsId'App`
and `ModuleCat.restrictScalarsComp'App` of restriction of scalars, whose underlying maps are
identities (`TauCeti.CurrentAlgebra.slTwoCriticalPseudofunctor_mapId_app`,
`TauCeti.CurrentAlgebra.slTwoCriticalPseudofunctor_mapComp_app`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 for the center at the critical level, §1.3.6 for the action of the loop group, and §10.1 for
  the categories of modules with a fixed central character and the action of the loop group on them.
-/

public section

noncomputable section

universe v

open CategoryTheory Bicategory LieAlgebra Matrix MonoidalCategory
open LieAlgebra.SpecialLinear (sl baseChangeEquiv)
open LieAlgebra.ofTwoCocycle (envelopingι)
open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {K : Type*} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K (sl (Fin 2) K)}
  {hΦ : Φ.lieInvariant (sl (Fin 2) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-! ### The central character of a Laurent series -/

/-- **The central character `χ_q` of a Laurent series `q`** at the critical level of `sl₂`: the
Feigin--Frenkel isomorphism followed by evaluation at `q`. -/
def slTwoCentralCharacter (q : K⸨X⸩) : Z →ₐ[K] K :=
  (LaurentCoordinateAlgebra.eval (fun _ ↦ q) (LaurentCoordinateAlgebra.exists_isPoleBound _)).comp
    (slTwoFeiginFrenkelEquiv h).toAlgEquiv.toAlgHom

/-- The value of `χ_q` at a central element `z` is the value at `q` of the function on Laurent
series corresponding to `z`. -/
theorem slTwoCentralCharacter_apply (q : K⸨X⸩) (z : Z) :
    slTwoCentralCharacter h q z =
      LaurentCoordinateAlgebra.eval (fun _ ↦ q) (LaurentCoordinateAlgebra.exists_isPoleBound _)
        (slTwoFeiginFrenkelEquiv h z) :=
  (rfl)

/-- The character `χ_q` sends the Segal--Sugawara mode `Sₙ` to the coefficient of `q` in degree
`-n - 2`. -/
@[simp]
theorem slTwoCentralCharacter_slTwoSugawaraMode (q : K⸨X⸩) (n : ℤ) :
    slTwoCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h q
        ⟨slTwoSugawaraMode Φ hΦ hΦs a n, slTwoSugawaraMode_mem_center h n⟩ =
      q.coeff (-n - 2) := by
  rw [slTwoCentralCharacter_apply, slTwoFeiginFrenkelEquiv_slTwoSugawaraMode,
    LaurentCoordinateAlgebra.eval_coord]

/-- The character `χ_q` is continuous, for every topology on `K`. -/
theorem continuous_slTwoCentralCharacter [TopologicalSpace K] (q : K⸨X⸩) :
    Continuous (slTwoCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h q) :=
  (LaurentCoordinateAlgebra.continuous_eval _).comp (slTwoFeiginFrenkelEquiv h).continuous

/-- For the discrete topology on `K`, the characters `χ_q` are the values of
`TauCeti.CurrentAlgebra.slTwoCentralCharacterEquiv`. So every continuous character is some `χ_q`. -/
@[simp]
theorem coe_slTwoCentralCharacterEquiv [TopologicalSpace K] [DiscreteTopology K] (q : K⸨X⸩) :
    (slTwoCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h K q : Z →ₐ[K] K) =
      slTwoCentralCharacter h q :=
  AlgHom.ext fun z ↦ slTwoCentralCharacterEquiv_apply_apply h q z

/-- Different Laurent series have different central characters. -/
theorem slTwoCentralCharacter_injective :
    Function.Injective (slTwoCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h) := fun q q' hq ↦ by
  ext j
  simpa using DFunLike.congr_fun hq
    ⟨slTwoSugawaraMode Φ hΦ hΦs a (-j - 2), slTwoSugawaraMode_mem_center h _⟩

/-! ### The critical fibres -/

/-- **The critical fibre of `sl₂` at a Laurent series `q`**: the discrete modules over the completed
enveloping algebra on which the center acts through the character `χ_q`. -/
abbrev slTwoCriticalModules (q : K⸨X⸩) : ObjectProperty (ModuleCat.{v} Û) :=
  discreteCentralCharacterModules (slTwoCentralCharacter h q)

/-- **The critical fibre in terms of the Segal--Sugawara modes.** A discrete module lies in the
fibre at `q` exactly when every mode `Sₙ` acts by the coefficient of `q` in degree `-n - 2`. -/
theorem slTwoCriticalModules_iff_slTwoSugawaraMode_smul {q : K⸨X⸩} {M : ModuleCat.{v} Û}
    (hM : discreteModules Û M) :
    slTwoCriticalModules h q M ↔ ∀ (n : ℤ) (m : M),
      slTwoSugawaraMode Φ hΦ hΦs a n • m = algebraMap K Û (q.coeff (-n - 2)) • m := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine (discreteCentralCharacterModules_iff _ M).trans ?_
  rw [and_iff_right hM, centralCharacterModules_iff_of_dense_adjoin
    (continuous_slTwoCentralCharacter h q) (dense_adjoin_range_slTwoSugawaraMode h) hM]
  simp

/-- **Different critical fibres are disjoint**: a module in the fibres at two different Laurent
series is zero. -/
theorem subsingleton_of_slTwoCriticalModules {q q' : K⸨X⸩} (hq : q ≠ q') {M : ModuleCat.{v} Û}
    (hM : slTwoCriticalModules h q M) (hM' : slTwoCriticalModules h q' M) : Subsingleton M := by
  obtain ⟨z, hz⟩ := DFunLike.exists_ne ((slTwoCentralCharacter_injective h).ne hq)
  exact subsingleton_of_centralCharacterModules
    ((discreteCentralCharacterModules_iff _ M).1 hM).2
    ((discreteCentralCharacterModules_iff _ M).1 hM').2 (sub_ne_zero.2 hz).isUnit

/-! ### The action of the loop group -/

include h in
/-- **The action of `SL₂(K⸨t⸩)` on the generators at the critical level**:
`g · ι(u) = ι(g u g⁻¹) - 2 Res tr(g⁻¹ g' u)`. -/
theorem slTwo_completedEnvelopingAut_toCompletedEnveloping
    (g : SpecialLinearGroup (Fin 2) K⸨X⸩) (u : currentAlgebra K (sl (Fin 2) K)) :
    (matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a g
        (toCompletedEnveloping Φ hΦ hΦs a (envelopingι _ a u)) =
      toCompletedEnveloping Φ hΦ hΦs a
          (envelopingι _ a ((matrixLoopMaurerCartanAction hΦ).toMonoidHom g u)) -
        algebraMap K Û (2 * (((g⁻¹ : SpecialLinearGroup (Fin 2) K⸨X⸩) *
          (g : Matrix (Fin 2) (Fin 2) K⸨X⸩).map (relativeLaurentSeriesDerivation K K) *
            (baseChangeEquiv K K⸨X⸩ (Fin 2) u : Matrix (Fin 2) (Fin 2) K⸨X⸩)).trace.coeff
              (-1))) := by
  have hc : a • Φ = (2 : K) • LieAlgebra.SpecialLinear.traceForm K (Fin 2) := by
    refine LinearMap.ext₂ fun x y ↦ ?_
    have hxy := LinearMap.congr_fun₂ h x y
    rw [killingForm_slFinTwo_apply] at hxy
    simp only [LinearMap.smul_apply, smul_eq_mul, LieAlgebra.SpecialLinear.traceForm_apply]
      at hxy ⊢
    linear_combination hxy / 2
  rw [MaurerCartanAction.completedEnvelopingAut_toCompletedEnveloping,
    envelopingAut_matrixLoopMaurerCartanAction_envelopingι hΦ hΦs hc, map_sub, AlgHom.commutes]

/-- **The action of `SL₂(K⸨t⸩)` on a critical fibre**, by twisting along the inverses of the
automorphisms of the completed enveloping algebra. -/
abbrev slTwoCriticalMonoidalLeftAction (q : K⸨X⸩) :
    MonoidalLeftAction (Discrete (SpecialLinearGroup (Fin 2) K⸨X⸩))
      (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory :=
  matrixLoopDiscreteCentralCharacterMonoidalLeftAction (slTwoCentralCharacter h q)

/-- **The critical fibre at `q` as a pseudofunctor** on the one-object groupoid of `SL₂(K⸨t⸩)`: the
classifying pseudofunctor of the action by twisting. -/
abbrev slTwoCriticalPseudofunctor (q : K⸨X⸩) :
    LocallyDiscrete (SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩)) ⥤ᵖ Cat :=
  letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
  MonoidalLeftAction.pseudofunctor (SpecialLinearGroup (Fin 2) K⸨X⸩)
    (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory

variable (q : K⸨X⸩)

/-- The unit comparison of the critical fibre is `ModuleCat.restrictScalarsId'App` for the inverse
of the automorphism of `1 ∈ SL₂(K⸨t⸩)`. -/
theorem slTwoCriticalPseudofunctor_mapId_app
    (x : LocallyDiscrete (SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory) :
    (slTwoCriticalModules h q).ι.mapIso
        ((Cat.Hom.toNatIso ((slTwoCriticalPseudofunctor.{v} h q).mapId x)).app M) =
      ModuleCat.restrictScalarsId'App
        ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a 1).symm.toRingHom
        (by ext; simp [← AlgEquiv.aut_inv]) M.obj :=
  MonoidHom.pseudofunctor_discreteCentralCharacterMonoidalLeftAction_mapId_app ..

/-- The composition comparison of the critical fibre at `g ≫ g'`, which is the product `g' * g` of
matrices, is `ModuleCat.restrictScalarsComp'App` for the inverses of the automorphisms of `g'`, `g`
and `g' * g`. -/
theorem slTwoCriticalPseudofunctor_mapComp_app
    {x y z : LocallyDiscrete (SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩))} (g : x ⟶ y)
    (g' : y ⟶ z) (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory) :
    let A := (matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a
    let γ : SpecialLinearGroup (Fin 2) K⸨X⸩ := g.as
    let γ' : SpecialLinearGroup (Fin 2) K⸨X⸩ := g'.as
    (slTwoCriticalModules h q).ι.mapIso
        ((Cat.Hom.toNatIso ((slTwoCriticalPseudofunctor.{v} h q).mapComp g g')).app M) =
      ModuleCat.restrictScalarsComp'App (A γ').symm.toRingHom (A γ).symm.toRingHom
        (A (γ' * γ)).symm.toRingHom
        (by ext; simp [← AlgEquiv.aut_inv, _root_.mul_inv_rev]) M.obj :=
  MonoidHom.pseudofunctor_discreteCentralCharacterMonoidalLeftAction_mapComp_app ..

/-- The action on the critical fibre is recovered from its pseudofunctor. -/
theorem monoidalLeftAction_slTwoCriticalPseudofunctor :
    (slTwoCriticalPseudofunctor.{v} (hΦ := hΦ) (hΦs := hΦs) h q).monoidalLeftAction =
      slTwoCriticalMonoidalLeftAction h q :=
  letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
  MonoidalLeftAction.monoidalLeftAction_pseudofunctor _ _

end TauCeti.CurrentAlgebra
