/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.LieRinehart
public import TauCeti.RingTheory.Poisson.CompletedCotangent
import TauCeti.Algebra.Module.Basic

/-!
# Self-extensions attached to the continuous differentials of a coordinate algebra

Let `A` be a topological algebra over `k` with center `Z`, and let `C` be the coordinate algebra of
the `ι`-tuples of Laurent series, for a finite `ι`, with a jointly continuous Poisson bracket `ρ`.
Let `θ` be a morphism of Lie–Rinehart algebras from the continuous differentials of `C` to the
continuous outer derivations of `A`, over a homomorphism `σ : C → Z`.

A character `χ` of `Z` lies over the tuple `q` if `χ (σ f) = f(q)` for all `f` in `C`. Let the
derivation `D` represent `θ ξ`. Then the first-order motion `χ + ε χ ∘ D` lies over
`q + ε P_q(ξ(q))`, where `ξ(q)` is the value of `ξ` at `q` and `P_q` is the Hamiltonian operator of
`ρ` at `q` (`TauCeti.PoissonBracket.hamiltonianOperator`). So the motion of `χ` is the anchor of `ξ`
at the point `q`, and it depends only on the value of `ξ` at this point.

Let `k` be a field and let `Z` act on the nonzero discrete module `M` by `χ`. If `P_q(ξ(q)) ≠ 0`,
then the class of `ξ` in `Ext¹(M, M)` is not zero. If `σ` is surjective, then the self-extension
`E_D(M)` has the central character `χ` exactly when `P_q(ξ(q)) = 0`.

## Main results

* `LieRinehartAlgebra.Hom.firstOrderCharacter_comp_of_mkQ_eq`,
  `LieRinehartAlgebra.Hom.characterDeformation_comp_of_mkQ_eq`: the first-order motion of a central
  character along `θ ξ`.
* `TauCeti.PoissonBracket.hamiltonianOperator_valueAt_eq_zero_of_forall_smul_eq_zero`: `P_q(ξ(q))`
  is zero if the values of the anchor of `ξ` at `χ` act by zero on a nonzero module.
* `LieRinehartAlgebra.Hom.centralCharacterModules_derivationExtension_iff_of_mkQ_eq`: when the
  self-extension keeps the central character.
* `LieRinehartAlgebra.Hom.selfExtClass_ne_zero_of_hamiltonianOperator_ne_zero`: self-extensions with
  nonzero class.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for the case of the critical center.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.DerivationExtension
open TauCeti.LaurentCoordinateAlgebra
open scoped LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear TauCeti.instLinearCenterDiscreteModules

namespace LieRinehartAlgebra.Hom

universe u w

variable {ι : Type*} [Fintype ι]

section Motion

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] [ContinuousConstSMul k A]
  {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
  {hρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
    ρ y.1 y.2}
  {σ : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k A}
  {θ : LieRinehartAlgebra.Hom σ (ρ.CompletedCotangent hρ) (ContinuousOuterDerivation k A)}
  {ξ : CompletedDifferential ι k} {D : continuousDerivationLieAlgebra k A}
  (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation k A) = θ (ρ.ofCompletedDifferential hρ ξ))

section Points

variable {S : Type*} [CommRing S] [Algebra k S] {χ : Subalgebra.center k A →ₐ[k] S}
  {q : ι → S⸨X⸩} (hχ : χ.comp σ = eval q (exists_isPoleBound q))

include hD hχ in
/-- **The anchor at a point.** Let the character `χ` lie over the tuple `q`, and let `D` represent
`θ ξ`. Then `χ ∘ D` is the derivative at `q` in the direction `P_q(ξ(q))`. -/
theorem apply_restrictCenter_of_mkQ_eq (f : LaurentCoordinateAlgebra ι k) :
    χ (derivationLieAlgebra.restrictCenter k A D (σ f)) =
      (evalFirstOrder q (ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)))
        (exists_isPoleBound q) (exists_isPoleBound _) f).snd := by
  rw [restrictCenter_of_mkQ_eq hD, ← AlgHom.comp_apply, hχ,
    PoissonBracket.ofCompletedDifferential_lie,
    PoissonBracket.snd_evalFirstOrder_hamiltonianOperator_valueAt]

include hD hχ in
/-- **The first-order motion of a character over `q` along `θ ξ`** lies over `q + e P_q(ξ(q))`, for
every scalar `e` of square zero. -/
theorem firstOrderCharacter_comp_of_mkQ_eq (e : S) (he : e * e = 0) :
    ((derivationLieAlgebra.restrictCenter k A D).firstOrderCharacter e he χ).comp σ =
      eval (fun i ↦ q i + HahnSeries.C e *
        ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) i)
        (exists_isPoleBound _) := by
  ext f
  rw [AlgHom.comp_apply, Derivation.firstOrderCharacter_apply,
    apply_restrictCenter_of_mkQ_eq hD hχ, ← AlgHom.comp_apply, hχ,
    eval_add_C_mul (exists_isPoleBound _) (exists_isPoleBound _) he]

end Points

include hD in
/-- **The first-order motion along `θ ξ` of a character over `q`**, with values in the dual numbers,
lies over `q + ε P_q(ξ(q))`. -/
theorem characterDeformation_comp_of_mkQ_eq {χ : Subalgebra.center k A →ₐ[k] k} {q : ι → k⸨X⸩}
    (hχ : χ.comp σ = eval q (exists_isPoleBound q)) :
    (derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra k A) χ).comp σ =
      evalFirstOrder q (ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)))
        (exists_isPoleBound q) (exists_isPoleBound _) := by
  ext f
  · rw [AlgHom.comp_apply, derivationLieAlgebra.fst_characterDeformation, fst_evalFirstOrder,
      ← AlgHom.comp_apply, hχ]
  · rw [AlgHom.comp_apply, derivationLieAlgebra.snd_characterDeformation,
      apply_restrictCenter_of_mkQ_eq hD hχ]

end Motion

section SelfExtension

variable {k : Type*} {A : Type u} [Field k] [Ring A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] [ContinuousConstSMul k A]
  {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
  {hρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
    ρ y.1 y.2}
  {σ : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k A}
  {θ : LieRinehartAlgebra.Hom σ (ρ.CompletedCotangent hρ) (ContinuousOuterDerivation k A)}
  {χ : Subalgebra.center k A →ₐ[k] k} {q : ι → k⸨X⸩}
  (hχ : χ.comp σ = eval q (exists_isPoleBound q)) {ξ : CompletedDifferential ι k}

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul k A] in
include hχ in
/-- Let the character `χ` lie over `q`. If the values at `χ` of the anchor of `ξ` act by zero on a
nonzero module `M`, then `P_q(ξ(q)) = 0`. Here `σ` need not be surjective. -/
theorem _root_.TauCeti.PoissonBracket.hamiltonianOperator_valueAt_eq_zero_of_forall_smul_eq_zero
    {M : ModuleCat.{w} A} [Nontrivial M]
    (h : ∀ (f : LaurentCoordinateAlgebra ι k) (m : M),
      algebraMap k A (χ (σ ⁅ρ.ofCompletedDifferential hρ ξ, f⁆)) • m = 0) :
    ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) = 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  ext i j
  have h0 := (algebraMap_smul_eq_zero_iff.1 (h (coord i j) m)).resolve_right hm
  rw [← AlgHom.comp_apply, hχ, PoissonBracket.ofCompletedDifferential_lie] at h0
  simpa using h0

include hχ in
/-- **The self-extension keeps the central character exactly when the anchor vanishes at the
point.** Let the center of `A` act on the nonzero module `M` by the character `χ` over `q`, let `D`
represent `θ ξ`, and let `σ` be surjective. The center acts on the self-extension `E_D(M)` by `χ`
exactly when `P_q(ξ(q)) = 0`. -/
theorem centralCharacterModules_derivationExtension_iff_of_mkQ_eq (hσ : Function.Surjective σ)
    {D : continuousDerivationLieAlgebra k A}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation k A) =
      θ (ρ.ofCompletedDifferential hρ ξ)) {M : ModuleCat.{w} A} [Nontrivial M]
    (hM : centralCharacterModules χ M) :
    centralCharacterModules χ
        (ModuleCat.of A (DerivationExtension (D : derivationLieAlgebra k A) M)) ↔
      ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) = 0 := by
  rw [centralCharacterModules_derivationExtension_iff hM]
  refine ⟨fun h ↦ PoissonBracket.hamiltonianOperator_valueAt_eq_zero_of_forall_smul_eq_zero hχ
    fun f m ↦ by rw [← restrictCenter_of_mkQ_eq hD, h], fun h z m ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hσ z
  simp only [apply_restrictCenter_of_mkQ_eq hD hχ, h, snd_evalFirstOrder_zero_direction, map_zero,
    zero_smul]

include hχ in
/-- **Nonvanishing of self-extensions along moving characters.** Let the center of `A` act on the
nonzero discrete module `M` by the character `χ` over `q`. If `P_q(ξ(q)) ≠ 0`, then the class of `ξ`
in `Ext¹(M, M)` is not zero. -/
theorem selfExtClass_ne_zero_of_hamiltonianOperator_ne_zero
    {M : (discreteModules.{max u w} A).FullSubcategory} [Nontrivial M.obj]
    (hM : centralCharacterModules χ M.obj)
    (hξ : ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) ≠ 0) :
    θ.selfExtClass M (ρ.ofCompletedDifferential hρ ξ) ≠ 0 := fun h0 ↦
  hξ (PoissonBracket.hamiltonianOperator_valueAt_eq_zero_of_forall_smul_eq_zero hχ
    (θ.apply_lie_smul_eq_zero_of_selfExtClass_eq_zero hM h0))

end SelfExtension

end LieRinehartAlgebra.Hom
