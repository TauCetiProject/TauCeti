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
* Every morphism between modules in the fibres at two different series is zero
  (`TauCeti.CurrentAlgebra.eq_zero_of_slTwoCriticalModules`), so these fibres have only the zero
  modules in common (`TauCeti.CurrentAlgebra.subsingleton_of_slTwoCriticalModules`).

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

/-- **Morphisms between different critical fibres are zero**: every morphism from a module in the
fibre at `q` to a module in the fibre at `q' ≠ q` is zero. In particular no functor between the two
fibres sends a nonzero module to an isomorphic one. -/
theorem eq_zero_of_slTwoCriticalModules {q q' : K⸨X⸩} (hq : q ≠ q') {M N : ModuleCat.{v} Û}
    (hM : slTwoCriticalModules h q M) (hN : slTwoCriticalModules h q' N) (f : M ⟶ N) : f = 0 := by
  obtain ⟨z, hz⟩ := DFunLike.exists_ne ((slTwoCentralCharacter_injective h).ne hq)
  exact eq_zero_of_centralCharacterModules
    ((discreteCentralCharacterModules_iff _ M).1 hM).2
    ((discreteCentralCharacterModules_iff _ N).1 hN).2 (sub_ne_zero.2 hz).isUnit f

/-- **Different critical fibres are disjoint**: a module in the fibres at two different Laurent
series is zero. -/
theorem subsingleton_of_slTwoCriticalModules {q q' : K⸨X⸩} (hq : q ≠ q') {M : ModuleCat.{v} Û}
    (hM : slTwoCriticalModules h q M) (hM' : slTwoCriticalModules h q' M) : Subsingleton M :=
  ModuleCat.subsingleton_of_isZero
    ((Limits.IsZero.iff_id_eq_zero M).2 (eq_zero_of_slTwoCriticalModules h hq hM hM' (𝟙 M)))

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
  ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs
    a).discreteCentralCharacterPseudofunctor.{v} (slTwoCentralCharacter h q)
      ((matrixLoopMaurerCartanAction hΦ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      (comp_centerCongr_matrixLoopMaurerCartanAction_symm _)

variable (q : K⸨X⸩)

/-- The unit comparison of the critical fibre is the identity on underlying modules: it is
`ModuleCat.restrictScalarsId'App` for the inverse of the automorphism of `1 ∈ SL₂(K⸨t⸩)`
(`MonoidHom.discreteCentralCharacterPseudofunctor_mapId_app`). -/
theorem slTwoCriticalPseudofunctor_mapId_app
    (x : LocallyDiscrete (SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory)
    (m : M.obj) :
    (((slTwoCriticalPseudofunctor.{v} h q).mapId x).hom.toNatTrans.app M).hom m = m :=
  congr($(MonoidHom.discreteCentralCharacterPseudofunctor_mapId_app
    ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a) _ _ _ x M).hom m)

/-- The composition comparison of the critical fibre at `g ≫ g'`, which is the product `g' * g` of
matrices, is the identity on underlying modules: it is `ModuleCat.restrictScalarsComp'App` for the
inverses of the automorphisms of `g'`, `g` and `g' * g`
(`MonoidHom.discreteCentralCharacterPseudofunctor_mapComp_app`). -/
theorem slTwoCriticalPseudofunctor_mapComp_app
    {x y z : LocallyDiscrete (SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩))} (g : x ⟶ y)
    (g' : y ⟶ z) (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory)
    (m : M.obj) :
    (((slTwoCriticalPseudofunctor.{v} h q).mapComp g g').hom.toNatTrans.app M).hom m = m :=
  congr($(MonoidHom.discreteCentralCharacterPseudofunctor_mapComp_app
    ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a) _ _ _ g g' M).hom m)

/-- The action on the critical fibre is recovered from its pseudofunctor. -/
theorem monoidalLeftAction_slTwoCriticalPseudofunctor :
    (slTwoCriticalPseudofunctor.{v} (hΦ := hΦ) (hΦs := hΦs) h q).monoidalLeftAction =
      slTwoCriticalMonoidalLeftAction h q :=
  letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
  MonoidalLeftAction.monoidalLeftAction_pseudofunctor _ _

end TauCeti.CurrentAlgebra
