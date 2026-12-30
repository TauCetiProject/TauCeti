/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.VectorField
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Character
public import TauCeti.Algebra.Lie.Current.Sugawara.Coordinate
public import TauCeti.Algebra.Lie.Current.Sugawara.Independence
public import TauCeti.Algebra.Lie.Current.Sugawara.OuterDerivation

import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Lie.Current.LevelDeformation.ProductDefect

/-!
# The Poisson property of the Segal--Sugawara map, and the anchor in oper coordinates

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ_L`,
let `Φ` be an invariant symmetric form and `a` a central value at the critical level `2 a Φ = κ_L`.
Let `Z` be the center of the completed enveloping algebra `Û`, with the Poisson bracket defined by
the deformation in the level. There is a continuous homomorphism `ψ` from the functions on
`PGL₂`-opers with coordinate `q = ∑ⱼ q_j tʲ` to `Z`, sending `q_j` to the normalized Segal--Sugawara
mode `(6 / dim L) S_{-j-2}`. For a continuous character `χ` of `Z`, the composite `χ ∘ ψ` is
evaluation at the oper coordinate `q_χ` (`TauCeti.CurrentAlgebra.sugawaraOperCoordinate`).

**Poisson property.** The homomorphism `ψ` multiplies Poisson brackets by a constant:

`{ψ f, ψ g} = -(6 / (a dim L)) ψ {f, g}`.

If `6`, `a` or `dim L` vanishes in `K`, both sides are zero.

**The anchor.** Let `θ` be the morphism from the differentials of `Z` to the continuous outer
derivations of `Û`. If the derivation `D` represents `θ α`, then the first-order motion
`χ + ε χ ∘ D` of the character `χ` is given by the value at `χ` of the anchor of `α`. For `α` in the
`Z`-span of the differentials `d ψ(f)`, this motion replaces `q_χ` by `q_χ + ε P_(q_χ)(v)` for a
Laurent series `v`, where `P_q(v) = v q' + 2 v' q - (1/2) v'''`
(`TauCeti.ProjectiveGeneralLinear.operLieDeriv`). The vectors `P_q(v)` are tangent to the gauge
classes, so along `θ α` the oper changes, to first order, only by a gauge transformation.

The homomorphism `ψ` is not surjective in general, and the results on the anchor concern only its
image. For `𝔰𝔩₂` in characteristic zero it is an isomorphism by a theorem of Feigin and Frenkel,
which is not used here.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraOperHom`: the homomorphism `ψ` from the functions on opers to the
  critical center.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraCenterHom_coord`: the homomorphism
  `TauCeti.CurrentAlgebra.sugawaraCenterHom` sends `q_j` to the critical mode `S_{-j-2}`.
* `TauCeti.CurrentAlgebra.comp_sugawaraOperHom`: `χ ∘ ψ` is evaluation at `q_χ`.
* `TauCeti.CurrentAlgebra.isPoissonHom_sugawaraOperHom`: the Poisson property of `ψ`.
* `TauCeti.CurrentAlgebra.neg_six_div_ne_zero`: the constant is not zero in characteristic zero.
* `TauCeti.CurrentAlgebra.exists_characterDeformation_comp_sugawaraOperHom_eq`: the first-order
  motion of a central character along `θ α`.
* `TauCeti.CurrentAlgebra.characterDeformation_comp_sugawaraOperHom_eq_evalFirstOrder`: the
  first-order motion of a central character along any derivation `D` of `Û` for which `χ ∘ D`, on
  the functions on opers, is the derivative at `q_χ` in the direction of a Laurent series.
* `TauCeti.CurrentAlgebra.exists_pointGauge_operTangent_eq_of_characterDeformation_comp_eq`: if the
  motion of `χ` along a derivation is evaluation at `q_χ + ε P_(q_χ)(v)`, the oper of the deformed
  character is gauge equivalent to the constant deformation.
* `TauCeti.CurrentAlgebra.exists_pointGauge_operTangent_eq_characterDeformation`: this holds for the
  motions along `θ α`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4 and §7.4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.3, for the Poisson structures on the center and on opers.
-/

public section

noncomputable section

open scoped LaurentSeries Topology
open TauCeti.LaurentCoordinateAlgebra TauCeti.ProjectiveGeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-! ### The normalized homomorphism to the critical center -/

/-- The homomorphism `TauCeti.CurrentAlgebra.sugawaraCenterHom` sends the coordinate `q_j` to the
critical Segal--Sugawara mode `S_{-j-2}`. -/
@[simp]
theorem sugawaraCenterHom_coord (j : ℤ) :
    sugawaraCenterHom h (coord () j) = criticalSugawaraMode hΦ hΦs h (-j - 2) :=
  Subtype.ext (by rw [coe_sugawaraCenterHom_coord, coe_criticalSugawaraMode])

variable {hΦ hΦs} in
/-- The inverse of `TauCeti.CurrentAlgebra.sugawaraCenterEquiv` sends the critical Segal--Sugawara
mode `Sₙ` to the coordinate `q_{-n-2}`. -/
@[simp]
theorem sugawaraCenterEquiv_symm_criticalSugawaraMode [Nontrivial L]
    (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h)) (n : ℤ) :
    (sugawaraCenterEquiv h hs).symm (criticalSugawaraMode hΦ hΦs h n) = coord () (-n - 2) := by
  rw [criticalSugawaraMode_def, sugawaraCenterEquiv_symm_sugawaraMode]

/-- The normalized modes `(6 / dim L) S_{-j-2}` tend to zero in the center as `j → -∞`. -/
private theorem exists_smul_criticalSugawaraMode_mem (V : Set Z) (hV : V ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ _ : Unit, ∀ j < -(N : ℤ),
      (6 / Module.finrank K L : K) • criticalSugawaraMode hΦ hΦs h (-j - 2) ∈ V := by
  have hc : Continuous fun x : LaurentCoordinateAlgebra Unit K ↦
      sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h ((6 / Module.finrank K L : K) • x) := by
    simp only [Algebra.smul_def]
    exact (continuous_sugawaraCenterHom h).comp (continuous_const_mul _)
  obtain ⟨N, -, hN⟩ := LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_iff.1
    (hc.tendsto' 0 0 (by simp) hV)
  refine ⟨N, fun _ j hj ↦ ?_⟩
  have hmem := hN (show proj N (coord (k := K) () j) = 0 from proj_coord_of_lt () hj)
  rwa [Set.mem_preimage, map_smul, sugawaraCenterHom_coord] at hmem

/-- **The functions on `PGL₂`-opers in the critical center.** At the critical level `2 a Φ = κ_L`,
the continuous homomorphism from the functions of a Laurent series `q` to the center of `Û` which
sends the coordinate `q_j` to `(6 / dim L) S_{-j-2}`. -/
def sugawaraOperHom : LaurentCoordinateAlgebra Unit K →ₐ[K] Z :=
  lift (fun _ j ↦ (6 / Module.finrank K L : K) • criticalSugawaraMode hΦ hΦs h (-j - 2))
    (exists_smul_criticalSugawaraMode_mem hΦ hΦs h)

/-- The coordinate `q_j` goes to `(6 / dim L) S_{-j-2}`. -/
@[simp]
theorem sugawaraOperHom_coord (j : ℤ) :
    sugawaraOperHom hΦ hΦs h (coord () j) =
      (6 / Module.finrank K L : K) • criticalSugawaraMode hΦ hΦs h (-j - 2) :=
  lift_coord _ () j

/-- The homomorphism from the functions on opers to the critical center is continuous. -/
theorem continuous_sugawaraOperHom : Continuous (sugawaraOperHom hΦ hΦs h) :=
  continuous_lift _

/-- **The oper of a central character.** A continuous character `χ` of the critical center,
restricted to the functions on opers, is evaluation at the oper with coordinate `q_χ`. -/
theorem comp_sugawaraOperHom [TopologicalSpace K] [DiscreteTopology K] (χ : Z →ₐ[K] K)
    (hχ : Continuous χ) :
    χ.comp (sugawaraOperHom hΦ hΦs h) =
      eval (fun _ ↦ sugawaraOperCoordinate h χ hχ) (exists_isPoleBound _) := by
  refine algHom_ext_of_continuous (hχ.comp (continuous_sugawaraOperHom hΦ hΦs h))
    (continuous_eval (exists_isPoleBound _)) fun _ j ↦ ?_
  rw [AlgHom.comp_apply, sugawaraOperHom_coord, AlgHom.map_smul_of_tower, eval_coord,
    coeff_sugawaraOperCoordinate, smul_eq_mul, criticalSugawaraMode_def]

/-! ### The Poisson property -/

section Poisson

variable [Invertible (2 : K)]

/-- The brackets of the normalized modes match the brackets of the coordinates of an oper. -/
private theorem sugawaraOperHom_completedOperPoisson_coord_coord (i j : ℤ) :
    -(6 / (a * Module.finrank K L)) •
        sugawaraOperHom hΦ hΦs h (completedOperPoisson K (coord () i) (coord () j)) =
      completedCenterBracket Φ hΦ hΦs a (sugawaraOperHom hΦ hΦs h (coord () i))
        (sugawaraOperHom hΦ hΦs h (coord () j)) := by
  -- the cocycles agree: `6 ((m ^ 3 - m) / 6) = m ^ 3 - m` for `m = -i - 2`
  have hcocycle : (6 : K) * (((-i - 2) ^ 3 - (-i - 2)) / 6 : ℤ) =
      -((i + 1) * ((i + 2) * (i + 3)) : ℤ) := by
    have h6 : (6 : ℤ) ∣ (-i - 2) ^ 3 - (-i - 2) :=
      ⟨_, (Finset.six_mul_sum_Ico_zero_mul_sub_sub_sum_Ico_zero_mul_sub _).symm⟩
    rw [← Int.cast_ofNat, ← Int.cast_mul, Int.mul_ediv_cancel' h6, ← Int.cast_neg]
    congr 1
    ring
  rw [sugawaraOperHom_coord, sugawaraOperHom_coord, map_smul, map_smul, LinearMap.smul_apply,
    completedCenterBracket_criticalSugawaraMode, completedOperPoisson_coord_coord, operPoisson_X_X,
    apply_ite (algebraMap K Z), show -i - 2 + (-j - 2) = -(i + j + 2) - 2 by ring,
    show -j - 2 - (-i - 2) = i - j by ring]
  have hcond : -(i + j + 2) - 2 = 0 ↔ i + j + 4 = 0 := by omega
  simp only [hcond, map_add, map_mul, MvPolynomial.algHom_C, toOperCompletion_X,
    sugawaraOperHom_coord, AlgHom.commutes, apply_ite (toOperCompletion K),
    apply_ite (sugawaraOperHom hΦ hΦs h), map_zero]
  -- compare the coefficients of `S_(-i-j-4)` and the constants
  have hlin : -(6 / (a * Module.finrank K L)) * ((j - i : ℤ) * (6 / Module.finrank K L)) =
      6 / Module.finrank K L * (6 / Module.finrank K L * (a⁻¹ * ((i - j : ℤ) : K))) := by
    push_cast
    ring
  have hconst : -(6 / (a * Module.finrank K L)) *
        (⅟(2 : K) * ((i + 1) * ((i + 2) * (i + 3)) : ℤ)) =
      6 / Module.finrank K L * (6 / Module.finrank K L * (a⁻¹ *
        ((((-i - 2) ^ 3 - (-i - 2)) / 6 : ℤ) * ((Module.finrank K L : K) / 2)))) := by
    rcases eq_or_ne (Module.finrank K L : K) 0 with hd | hd
    · simp [hd]
    rw [div_eq_mul_inv _ (2 : K), ← invOf_eq_inv (2 : K)]
    linear_combination -(6 * a⁻¹ * (Module.finrank K L : K)⁻¹ * ⅟(2 : K)) * hcocycle -
      36 * (Module.finrank K L : K)⁻¹ * a⁻¹ * ⅟(2 : K) *
        (((-i - 2) ^ 3 - (-i - 2)) / 6 : ℤ) * mul_inv_cancel₀ hd
  split_ifs
  · simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul,
      mul_assoc, hlin, hconst]
  · simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul,
      hlin, smul_zero]

/-- **The Poisson property of the Segal--Sugawara homomorphism**:
`{ψ f, ψ g} = -(6 / (a dim L)) ψ {f, g}` for the homomorphism `ψ` from the functions on opers to the
critical center. -/
theorem isPoissonHom_sugawaraOperHom :
    PoissonBracket.IsPoissonHom (-(6 / (a * Module.finrank K L)) • completedOperPoisson K)
      (completedCenterPoissonBracket Φ hΦ hΦs a) (sugawaraOperHom hΦ hΦs h) := by
  refine PoissonBracket.isPoissonHom_of_dense_adjoin dense_adjoin_range_coord
    (continuous_sugawaraOperHom hΦ hΦs h)
    (fun f ↦ (continuous_smul_completedOperPoisson K _).comp (.prodMk_right f)) (fun z ↦ ?_) ?_
  · exact ((continuous_completedCenterBracket Φ hΦ hΦs a).comp (.prodMk_right z)).congr fun w ↦
      (AlgHom.centerPoissonBracket_apply ..).symm
  · rintro _ ⟨⟨⟨⟩, i⟩, rfl⟩ _ ⟨⟨⟨⟩, j⟩, rfl⟩
    rw [AlgHom.centerPoissonBracket_apply, ← sugawaraOperHom_completedOperPoisson_coord_coord,
      ← map_smul, PoissonBracket.smul_apply, _root_.smul_apply]

omit [FiniteDimensional K L] [Invertible (2 : K)] in
include h in
/-- The factor `-(6 / (a dim L))` between the brackets of opers and of the center is not zero, in
characteristic zero and for a nontrivial Lie algebra. -/
theorem neg_six_div_ne_zero [CharZero K] [Nontrivial L] :
    -(6 / (a * Module.finrank K L)) ≠ 0 := by
  have h2 := two_mul_ne_zero_of_smul_eq_killingForm h
  have : FiniteDimensional K L := by
    -- otherwise `L` has no finite basis, so all traces and the Killing form are zero
    by_contra hL
    refine (LieAlgebra.IsKilling.killingForm_nondegenerate K L).ne_zero ?_
    ext x y
    rw [LieModule.traceForm_apply_apply, LinearMap.trace, dite_eq_right, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply]
    exact fun ⟨_, ⟨b⟩⟩ ↦ hL (.of_basis b)
  simp [right_ne_zero_of_mul h2, Module.finrank_pos.ne']

/-! ### The anchor -/

variable [TopologicalSpace K] [DiscreteTopology K]
  (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K) (hχ : Continuous χ)

omit [Invertible (2 : K)] in
/-- **The motion of the oper of a central character.** Let `D` be a derivation of `Û`. If on the
functions on opers the derivation `χ ∘ D` is the derivative at `q_χ` in the direction of the Laurent
series `u`, then the first-order motion of the character `χ` along `D`, restricted to the functions
on opers, is evaluation at `q_χ + ε u`. -/
theorem characterDeformation_comp_sugawaraOperHom_eq_evalFirstOrder
    {D : derivationLieAlgebra K Û} {u : K⸨X⸩}
    (hu : ∀ g, (derivationLieAlgebra.characterDeformation D χ (sugawaraOperHom hΦ hΦs h g)).snd =
      (evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ) (fun _ ↦ u)
        (exists_isPoleBound _) (exists_isPoleBound _) g).snd) :
    (derivationLieAlgebra.characterDeformation D χ).comp (sugawaraOperHom hΦ hΦs h) =
      evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ) (fun _ ↦ u)
        (exists_isPoleBound _) (exists_isPoleBound _) := by
  ext g
  · rw [AlgHom.comp_apply, derivationLieAlgebra.fst_characterDeformation, fst_evalFirstOrder,
      ← AlgHom.comp_apply, comp_sugawaraOperHom]
  · rw [AlgHom.comp_apply, hu]

/-- **Motions along the vectors `P_q(v)` are isomonodromic.** If the first-order motion of the
character `χ` along the derivation `D`, restricted to the functions on opers, is evaluation at
`q_χ + ε P_(q_χ)(v)`, then the oper of the deformed character over the dual numbers is gauge
equivalent to the constant deformation of the oper of `χ`. -/
theorem exists_pointGauge_operTangent_eq_of_characterDeformation_comp_eq
    {D : derivationLieAlgebra K Û} {v : K⸨X⸩}
    (hv : (derivationLieAlgebra.characterDeformation D χ).comp (sugawaraOperHom hΦ hΦs h) =
      evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ)
        (fun _ ↦ operLieDeriv v (sugawaraOperCoordinate h χ hχ))
        (exists_isPoleBound _) (exists_isPoleBound _)) :
    ∃ q : (DualNumber K)⸨X⸩,
      (∀ j, q.coeff j = derivationLieAlgebra.characterDeformation D χ
        (sugawaraOperHom hΦ hΦs h (coord () j))) ∧
      ∃ g : GL (Fin 2) (DualNumber K)⸨X⸩,
        (laurentSeriesAlgebraDerivation (DualNumber K)).pointGauge (pointOfMatrix 2 g)
            (operTangent (DualNumber K) (HahnSeries.mapRingHom (TrivSqZeroExt.inlHom K K)
              (sugawaraOperCoordinate h χ hχ))) =
          operTangent (DualNumber K) q := by
  refine ⟨_, fun j ↦ ?_, exists_pointGauge_operTangent_eq_dualNumber v _⟩
  rw [← AlgHom.comp_apply, hv, evalFirstOrder_coord]
  simp

/-- **The anchor of a differential in oper coordinates.** Let `α` be a differential on the critical
center in the span of the differentials of functions on opers, and let `D` be a continuous
derivation of `Û` representing `θ α`. The first-order motion of the character `χ` along `D`,
restricted to the functions on opers, is evaluation at `q_χ + ε P_(q_χ)(v)` for a Laurent series
`v`. -/
theorem exists_characterDeformation_comp_sugawaraOperHom_eq
    {α : (completedCenterPoissonBracket Φ hΦ hΦs a).Cotangent}
    (hα : α ∈ Submodule.span Z (Set.range fun f ↦
      (completedCenterPoissonBracket Φ hΦ hΦs a).d (sugawaraOperHom hΦ hΦs h f)))
    {D : continuousDerivationLieAlgebra K Û}
    (hD : LieIdeal.mkQ _ D = centerCotangentToOuterDerivation Φ hΦ hΦs a α) :
    ∃ v : K⸨X⸩,
      (derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û) χ).comp
          (sugawaraOperHom hΦ hΦs h) =
        evalFirstOrder (fun _ ↦ sugawaraOperCoordinate h χ hχ)
          (fun _ ↦ operLieDeriv v (sugawaraOperCoordinate h χ hχ))
          (exists_isPoleBound _) (exists_isPoleBound _) := by
  obtain ⟨v, hv⟩ := exists_apply_lie_eq_snd_evalFirstOrder
    (isPoissonHom_sugawaraOperHom hΦ hΦs h) (comp_sugawaraOperHom hΦ hΦs h χ hχ) hα
  exact ⟨v, characterDeformation_comp_sugawaraOperHom_eq_evalFirstOrder hΦ hΦs h χ hχ fun g ↦
    -- `θ` lies over the identity of the center, so the lemma gives the motion at `AlgHom.id K Z z`
    (LieRinehartAlgebra.Hom.snd_characterDeformation_of_mkQ_eq hD χ _).trans (hv g)⟩

/-- **The first-order motion of a central character along `θ` is isomonodromic.** Let `α` be a
differential on the critical center in the span of the differentials of functions on opers, and let
`D` be a continuous derivation of `Û` representing `θ α`. The first-order motion of the character
`χ` along `D` is a character with values in the dual numbers. Its oper over the dual numbers is
gauge equivalent to the constant deformation of the oper of `χ`. -/
theorem exists_pointGauge_operTangent_eq_characterDeformation
    {α : (completedCenterPoissonBracket Φ hΦ hΦs a).Cotangent}
    (hα : α ∈ Submodule.span Z (Set.range fun f ↦
      (completedCenterPoissonBracket Φ hΦ hΦs a).d (sugawaraOperHom hΦ hΦs h f)))
    {D : continuousDerivationLieAlgebra K Û}
    (hD : LieIdeal.mkQ _ D = centerCotangentToOuterDerivation Φ hΦ hΦs a α) :
    ∃ q : (DualNumber K)⸨X⸩,
      (∀ j, q.coeff j =
        derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra K Û) χ
          (sugawaraOperHom hΦ hΦs h (coord () j))) ∧
      ∃ g : GL (Fin 2) (DualNumber K)⸨X⸩,
        (laurentSeriesAlgebraDerivation (DualNumber K)).pointGauge (pointOfMatrix 2 g)
            (operTangent (DualNumber K) (HahnSeries.mapRingHom (TrivSqZeroExt.inlHom K K)
              (sugawaraOperCoordinate h χ hχ))) =
          operTangent (DualNumber K) q := by
  obtain ⟨v, hv⟩ := exists_characterDeformation_comp_sugawaraOperHom_eq hΦ hΦs h χ hχ hα hD
  exact exists_pointGauge_operTangent_eq_of_characterDeformation_comp_eq hΦ hΦs h χ hχ hv

end Poisson

end TauCeti.CurrentAlgebra
