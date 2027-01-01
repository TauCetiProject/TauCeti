/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.HamiltonianOperator
public import TauCeti.Algebra.Lie.Current.LevelDeformation.CompletedDifferential
public import TauCeti.Algebra.Lie.Current.Sugawara.SpecialLinear
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# The morphism `θ` and the self-extensions for `sl n` at the critical level

Let `K` be a field of characteristic zero, let `n = m + 1`, and let `Û` be the completed enveloping
algebra of `sl n` at the critical level `2 a Φ = κ`, with center `Z`. The modes of the higher
Segal--Sugawara states `S₂, …, Sₙ` identify `Z`, as a topological algebra, with the coordinate
algebra of the `m`-tuples `q` of Laurent series: the coordinate `q_(i,j)` is `S_(i+2)[-j-1]`
(`TauCeti.CurrentAlgebra.slCriticalCenterEquiv`). So the continuous differentials of `Z` are the
convergent sums `ξ = ∑ f_(i,j) dq_(i,j)`.

**The morphism.** The deformation of `Û` in the level gives a morphism `θ` of Lie–Rinehart algebras
from all the continuous differentials of `Z` to the continuous outer derivations of `Û`
(`TauCeti.CurrentAlgebra.slOuterDerivationHom`). On the differential `dz` of a central element it is
given by the commutators with a lift of `z`, divided by the deformation parameter. The value
`θ (dq_(0,j))` is the class of `2 n a⁻¹ t^{-j-1} d/dt`.

**The anchor.** Let `P_q` be the Hamiltonian operator at the tuple `q` of the Poisson bracket of
`Z`. If the derivation `D` represents `θ ξ`, then the first-order motion `χ_q + e χ_q ∘ D` of the
central character `χ_q` is the central character of `q + e P_q(ξ(q))`. The vector fields `d/dt` and
`t d/dt` give

`P_q(1, 0, …, 0)_i = -2 n a⁻¹ q_i'`  and  `P_q(t, 0, …, 0)_i = -2 n a⁻¹ (t q_i' + (i + 2) q_i)`.

**Self-extensions.** Let `Z` act on the nonzero discrete module `M` by `χ_q`. The self-extension
`E_D(M)` has the central character `χ_q` exactly when `P_q(ξ(q)) = 0`, and otherwise its class in
`Ext¹(M, M)` is not zero. In particular the self-extension along `d/dt` is not split if some `q_i`
is not constant, and the one along `t d/dt` is not split if some `q_i` is not a multiple of
`t^{-i-2}`.

The coordinates `q_(i,j)` depend on the choice of the states `Sₖ`. We do not compare them with the
coordinates of opers, and we do not compute the brackets of `q_(i,j)` and `q_(i',j')` for
`i, i' ≥ 1`.

## Main definitions

* `TauCeti.CurrentAlgebra.slPoissonBracket`: the Poisson bracket of the center in the coordinates
  `q_(i,j)`.
* `TauCeti.CurrentAlgebra.slOuterDerivationHom`: the morphism `θ`.

## Main results

* `TauCeti.CurrentAlgebra.slOuterDerivationHom_completedD_slCriticalCenterEquiv`,
  `TauCeti.CurrentAlgebra.slOuterDerivationHom_completedD_coord_zero`: the values of `θ` at `dz` and
  at `dq_(0,j)`.
* `TauCeti.CurrentAlgebra.firstOrderCharacter_slCentralCharacter_of_mkQ_eq`: the first-order motion
  of the central characters along `θ ξ`.
* `TauCeti.CurrentAlgebra.hamiltonianOperator_slPoissonBracket_single_zero_one`,
  `TauCeti.CurrentAlgebra.hamiltonianOperator_slPoissonBracket_single_single_one`: the motions along
  `d/dt` and `t d/dt`.
* `TauCeti.CurrentAlgebra.centralCharacterModules_sl_derivationExtension_iff`,
  `TauCeti.CurrentAlgebra.selfExtClass_sl_ne_zero`: the self-extensions attached to `ξ`.
* `TauCeti.CurrentAlgebra.extClass_sl_one_ne_zero`,
  `TauCeti.CurrentAlgebra.extClass_sl_single_one_ne_zero`: nonzero classes of the self-extensions
  along `d/dt` and `t d/dt`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 and §8.3, for the center and its Poisson structure.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian LieAlgebra
open scoped LaurentSeries
open LieAlgebra.SpecialLinear (sl)
open TauCeti.LaurentCoordinateAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear TauCeti.instLinearCenterDiscreteModules

namespace TauCeti.CurrentAlgebra

universe u w

variable {K : Type u} [Field K] [CharZero K] {m : ℕ}
  {Φ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)}
  {hΦ : Φ.lieInvariant (sl (Fin (m + 1)) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin (m + 1)) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-! ### The morphism on continuous differentials -/

variable (hΦ hΦs) in
/-- **The Poisson bracket of the critical center of `sl n` in the coordinates `q_(i,j)`**, for
`n = m + 1`: the bracket on the coordinate algebra for which the isomorphism
`q_(i,j) ↦ S_(i+2)[-j-1]` to the center is Poisson. -/
def slPoissonBracket : PoissonBracket K (LaurentCoordinateAlgebra (Fin m) K) :=
  centerChartPoissonBracket (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm

/-- The values of the Poisson bracket in the coordinates `q_(i,j)`. -/
theorem slPoissonBracket_apply (f g : LaurentCoordinateAlgebra (Fin m) K) :
    slPoissonBracket hΦ hΦs h f g = slCriticalCenterEquiv h
      (completedCenterBracket Φ hΦ hΦs a ((slCriticalCenterEquiv h).symm f)
        ((slCriticalCenterEquiv h).symm g)) :=
  centerChartPoissonBracket_apply _ f g

/-- The Poisson bracket in the coordinates `q_(i,j)` is jointly continuous. -/
theorem continuous_slPoissonBracket :
    Continuous fun y : LaurentCoordinateAlgebra (Fin m) K × LaurentCoordinateAlgebra (Fin m) K ↦
      slPoissonBracket hΦ hΦs h y.1 y.2 :=
  continuous_centerChartPoissonBracket _

local notation "ρ" => slPoissonBracket hΦ hΦs h
local notation "hρ" => continuous_slPoissonBracket (hΦ := hΦ) (hΦs := hΦs) h
-- the isomorphism from the coordinate algebra to the center
local notation "σ" =>
  AlgEquiv.toAlgHom (ContinuousAlgEquiv.toAlgEquiv (ContinuousAlgEquiv.symm
    (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h)))

private theorem coe_toAlgHom_slCriticalCenterEquiv_symm :
    ⇑σ = (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm := by
  rw [AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The isomorphism `q_(i,j) ↦ S_(i+2)[-j-1]` is a Poisson homomorphism to the center. -/
theorem isPoissonHom_slPoissonBracket :
    PoissonBracket.IsPoissonHom ρ (completedCenterPoissonBracket Φ hΦ hΦs a) σ :=
  isPoissonHom_centerChartPoissonBracket _

variable (hΦ hΦs) in
/-- **The morphism `θ` at the critical level for `sl n`**, for `n = m + 1`, on all the continuous
differentials of the center. -/
def slOuterDerivationHom :
    LieRinehartAlgebra.Hom σ (PoissonBracket.CompletedCotangent ρ hρ)
      (ContinuousOuterDerivation K Û) :=
  completedCotangentToOuterDerivation (χ := σ)
    (by rw [coe_toAlgHom_slCriticalCenterEquiv_symm]; exact ContinuousAlgEquiv.continuous _) hρ
    (isPoissonHom_slPoissonBracket h)

/-- The morphism `θ` is continuous. -/
theorem continuous_slOuterDerivationHom : Continuous (slOuterDerivationHom hΦ hΦs h) :=
  continuous_completedCotangentToOuterDerivation ..

/-- **The value of `θ` at the differential of a central element `z`**, written in the coordinates
`q_(i,j)`, is its value on the algebraic differential `dz`. -/
theorem slOuterDerivationHom_completedD_slCriticalCenterEquiv (z : Subalgebra.center K Û) :
    slOuterDerivationHom hΦ hΦs h (PoissonBracket.completedD ρ hρ (slCriticalCenterEquiv h z)) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d z) := by
  rw [slOuterDerivationHom, completedCotangentToOuterDerivation_completedD,
    coe_toAlgHom_slCriticalCenterEquiv_symm, ContinuousAlgEquiv.symm_apply_apply]

/-- The value of `θ` at `dq_(i,j)` is its value on the algebraic differential `dS_(i+2)[-j-1]`. -/
theorem slOuterDerivationHom_completedD_coord (i : Fin m) (j : ℤ) :
    slOuterDerivationHom hΦ hΦs h (PoissonBracket.completedD ρ hρ (coord i j)) =
      centerCotangentToOuterDerivation Φ hΦ hΦs a ((completedCenterPoissonBracket Φ hΦ hΦs a).d
        (slCriticalTraceMode hΦ hΦs h (i + 2) (-j - 1))) := by
  rw [← slOuterDerivationHom_completedD_slCriticalCenterEquiv, ← slCriticalCenterEquiv_symm_coord,
    ContinuousAlgEquiv.apply_symm_apply]

private theorem slCriticalTraceMode_two_fin (r : ℤ) :
    slCriticalTraceMode hΦ hΦs h 2 r =
      (2 * (m + 1) : K) • criticalSugawaraMode hΦ hΦs h (r - 1) := by
  have hc : (2 * Fintype.card (Fin (m + 1)) : K) = 2 * (m + 1) := by
    rw [Fintype.card_fin, Nat.cast_succ]
  rw [slCriticalTraceMode_two, hc]

/-- **The value of `θ` at `dq_(0,j)`** is the class of the completed Witt vector field
`t^{-j-1} d/dt`, up to the scalar `2 n a⁻¹`, for `n = m + 1 ≥ 2`. -/
theorem slOuterDerivationHom_completedD_coord_zero [NeZero m] (j : ℤ) :
    slOuterDerivationHom hΦ hΦs h (PoissonBracket.completedD ρ hρ (coord 0 j)) =
      (2 * (m + 1) * a⁻¹ : K) •
        LieIdeal.mkQ _ (⟨vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
          (HahnSeries.single (-j - 1) 1), mem_continuousDerivationLieAlgebra.2
            (continuous_vectorFieldCompletedEnvelopingDerivation ..)⟩ :
              continuousDerivationLieAlgebra K Û) := by
  have hθ := centerCotangentToOuterDerivation_d_criticalSugawaraMode hΦ hΦs h (-j - 1 - 1)
  rw [sub_add_cancel] at hθ
  rw [slOuterDerivationHom_completedD_coord, Fin.val_zero, zero_add, slCriticalTraceMode_two_fin,
    Derivation.map_smul, mul_smul (2 * (m + 1) : K), ← hθ]
  exact map_smul _ _ _

/-! ### The motions of the central characters -/

section Motion

variable {R : Type*} [CommRing R] [Algebra K R] (q : Fin m → R⸨X⸩)

private theorem slCentralCharacter_comp :
    (slCentralCharacter h q).comp σ = eval q (exists_isPoleBound q) :=
  AlgHom.ext fun f ↦ by
    rw [AlgHom.comp_apply, coe_toAlgHom_slCriticalCenterEquiv_symm,
      slCentralCharacter_slCriticalCenterEquiv_symm]

/-- **The first-order motion of the central characters of `sl n` along `θ`.** Let the derivation `D`
represent `θ ξ`, and let `e` be a scalar of square zero. The motion `χ_q + e (χ_q ∘ D)` of the
central character `χ_q` is the central character of `q + e P_q(ξ(q))`. -/
theorem firstOrderCharacter_slCentralCharacter_of_mkQ_eq (e : R) (he : e * e = 0)
    {ξ : CompletedDifferential (Fin m) K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      slOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    (derivationLieAlgebra.restrictCenter K Û D).firstOrderCharacter e he (slCentralCharacter h q) =
      slCentralCharacter h (fun i ↦ q i + HahnSeries.C e *
        PoissonBracket.hamiltonianOperator ρ hρ q (ξ.valueAt q (exists_isPoleBound q)) i) := by
  ext z
  obtain ⟨f, rfl⟩ := (slCriticalCenterEquiv h).symm.surjective z
  rw [slCentralCharacter_slCriticalCenterEquiv_symm,
    ← LieRinehartAlgebra.Hom.firstOrderCharacter_comp_of_mkQ_eq hD (slCentralCharacter_comp h q)
      e he, AlgHom.comp_apply, coe_toAlgHom_slCriticalCenterEquiv_symm]

variable [NeZero m]

/-- The value at `χ_q` of the bracket of `q_(0,j)` with `q_(i,l)`, in terms of a Witt vector field
on the center. -/
private theorem coeff_hamiltonianOperator_single_zero (r : ℤ) (i : Fin m) (l s : ℤ) (c : ℤ)
    (hs : (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single r 1) :
      Module.End K Û) (slCriticalTraceMode hΦ hΦs h (i + 2) (-l - 1)) =
        (c • slCriticalTraceMode hΦ hΦs h (i + 2) s :)) :
    (PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single r 1)) i).coeff l =
      (2 * (m + 1) * a⁻¹ : K) • (c • (q i).coeff (-s - 1)) := by
  have hbr : completedCenterBracket Φ hΦ hΦs a (slCriticalTraceMode hΦ hΦs h 2 r)
      (slCriticalTraceMode hΦ hΦs h (i + 2) (-l - 1)) =
        (2 * (m + 1) * a⁻¹ : K) • c • slCriticalTraceMode hΦ hΦs h (i + 2) s := by
    have hc := coe_completedCenterBracket_criticalSugawaraMode hΦ hΦs h (r - 1)
      (slCriticalTraceMode hΦ hΦs h (i + 2) (-l - 1))
    rw [sub_add_cancel, hs, ← Subalgebra.coe_smul] at hc
    rw [slCriticalTraceMode_two_fin, map_smul, LinearMap.smul_apply, Subtype.ext hc, smul_smul]
  have hg : (Pi.single 0 (HahnSeries.single r 1) : Fin m → R⸨X⸩) =
      gradient q (exists_isPoleBound q) (coord (k := K) 0 (-r - 1)) := by
    rw [gradient_coord, show -1 - (-r - 1) = r by ring]
  have hr : -(-r - 1) - 1 = r := by ring
  rw [hg, PoissonBracket.coeff_hamiltonianOperator_gradient,
    ← slCentralCharacter_slCriticalCenterEquiv_symm (hΦ := hΦ) (hΦs := hΦs) h,
    slPoissonBracket_apply]
  simp only [ContinuousAlgEquiv.symm_apply_apply, slCriticalCenterEquiv_symm_coord, Fin.val_zero,
    zero_add, hr, hbr]
  rw [AlgHom.map_smul_of_tower, map_zsmul, slCentralCharacter_slCriticalTraceMode]

/-- **The motion by translation.** The value `P_q(1, 0, …, 0)` of the Hamiltonian operator, the
motion of `χ_q` along `θ(dq_(0,-1)) = 2 n a⁻¹ [d/dt]`, is `-2 n a⁻¹ q'`. -/
theorem hamiltonianOperator_slPoissonBracket_single_zero_one (i : Fin m) :
    PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 1) i =
      -((2 * (m + 1) * a⁻¹ : K) • LaurentSeries.derivative R (q i)) := by
  ext l
  have hc := coeff_hamiltonianOperator_single_zero (hΦ := hΦ) (hΦs := hΦs) h q 0 i l
    (-l - 1 - 1) (-l - 1) (by rw [HahnSeries.single_zero_one,
      vectorFieldCompletedEnvelopingDerivation_one_slCriticalTraceMode])
  rw [HahnSeries.single_zero_one] at hc
  have hl : -(-l - 1 - 1) - 1 = l + 1 := by ring
  simp only [hc, hl, HahnSeries.coeff_neg, HahnSeries.coeff_smul, LaurentSeries.coeff_derivative]
  module

/-- **The motion by rescaling.** The value `P_q(t, 0, …, 0)` of the Hamiltonian operator, the
motion of `χ_q` along `θ(dq_(0,-2)) = 2 n a⁻¹ [t d/dt]`, has the components
`-2 n a⁻¹ (t q_i' + (i + 2) q_i)`. So the series `q i` moves like a differential of order
`i + 2`. -/
theorem hamiltonianOperator_slPoissonBracket_single_single_one (i : Fin m) :
    PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single 1 1)) i =
      -((2 * (m + 1) * a⁻¹ : K) • (HahnSeries.single 1 1 * LaurentSeries.derivative R (q i) +
        (i + 2 : ℕ) • q i)) := by
  ext l
  have hc := coeff_hamiltonianOperator_single_zero (hΦ := hΦ) (hΦs := hΦs) h q 1 i l (-l - 1)
    (-l - 1 + 1 - (i + 2 : ℕ))
    (vectorFieldCompletedEnvelopingDerivation_single_one_slCriticalTraceMode h _ _)
  have hl : -(-l - 1) - 1 = l := by ring
  simp only [hc, hl, HahnSeries.coeff_neg, HahnSeries.coeff_smul, HahnSeries.coeff_add,
    LaurentSeries.coeff_single_one_mul_derivative]
  module

include h in
private theorem two_mul_mul_inv_ne_zero : (2 * (m + 1) * a⁻¹ : K) ≠ 0 := by
  have : Nontrivial (Fin (m + 1)) :=
    Fin.nontrivial_iff_two_le.2 (Nat.succ_le_succ (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)))
  have ha : a ≠ 0 := right_ne_zero_of_mul (two_mul_ne_zero_of_smul_eq_killingForm h)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero m)) (inv_ne_zero ha)

variable {q} in
/-- `P_q(1, 0, …, 0)` vanishes exactly when all the series `q i` are constant. -/
theorem hamiltonianOperator_slPoissonBracket_single_zero_one_eq_zero_iff :
    PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 1) = 0 ↔
      ∀ i, q i = HahnSeries.single 0 ((q i).coeff 0) := by
  have := HasUniqueDiv.of_isTorsionFree K R
  have hc := two_mul_mul_inv_ne_zero h
  simp only [funext_iff, hamiltonianOperator_slPoissonBracket_single_zero_one, Pi.zero_apply,
    neg_eq_zero, smul_eq_zero_iff_right hc, LaurentSeries.derivative_eq_zero_iff_eq_single]

variable {q} in
/-- `P_q(t, 0, …, 0)` vanishes exactly when every `q i` is a multiple of `t^{-i-2}`. -/
theorem hamiltonianOperator_slPoissonBracket_single_single_one_eq_zero_iff :
    PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single 1 1)) = 0 ↔
      ∀ i, q i = HahnSeries.single (-(i + 2 : ℕ) : ℤ) ((q i).coeff (-(i + 2 : ℕ))) := by
  have := HasUniqueDiv.of_isTorsionFree K R
  have hc := two_mul_mul_inv_ne_zero h
  have hn (i : Fin m) : -((i + 2 : ℕ) • q i) = (-(i + 2 : ℕ) : ℤ) • q i := by
    rw [neg_smul, natCast_zsmul]
  simp only [funext_iff, hamiltonianOperator_slPoissonBracket_single_single_one, Pi.zero_apply,
    neg_eq_zero, smul_eq_zero_iff_right hc, add_eq_zero_iff_eq_neg, hn,
    LaurentSeries.single_one_mul_derivative_eq_zsmul_iff]

end Motion

/-! ### The self-extensions -/

section SelfExtension

variable {q : Fin m → K⸨X⸩}

/-- **When the self-extension keeps the central character.** Let the center of `Û` act on the
nonzero module `M` by the character `χ_q`, and let `D` represent `θ ξ`. The center acts on the
self-extension `E_D(M)` by `χ_q` exactly when `P_q(ξ(q)) = 0`. -/
theorem centralCharacterModules_sl_derivationExtension_iff {M : ModuleCat.{w} Û} [Nontrivial M]
    (hM : centralCharacterModules (slCentralCharacter h q) M)
    {ξ : CompletedDifferential (Fin m) K} {D : continuousDerivationLieAlgebra K Û}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K Û) =
      slOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ)) :
    centralCharacterModules (slCentralCharacter h q)
        (ModuleCat.of Û (DerivationExtension (D : derivationLieAlgebra K Û) M)) ↔
      PoissonBracket.hamiltonianOperator ρ hρ q (ξ.valueAt q (exists_isPoleBound q)) = 0 :=
  LieRinehartAlgebra.Hom.centralCharacterModules_derivationExtension_iff_of_mkQ_eq
    (slCentralCharacter_comp h q) (by
      rw [coe_toAlgHom_slCriticalCenterEquiv_symm]; exact ContinuousAlgEquiv.surjective _) hD hM

/-- **Nonvanishing of the self-extensions of `sl n` along moving characters.** Let the center of
`Û` act on the nonzero discrete module `M` by the character `χ_q`. If `P_q(ξ(q)) ≠ 0`, then the
class of `ξ` in `Ext¹(M, M)` is not zero. -/
theorem selfExtClass_sl_ne_zero {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slCentralCharacter h q) M.obj)
    {ξ : CompletedDifferential (Fin m) K}
    (hξ : PoissonBracket.hamiltonianOperator ρ hρ q (ξ.valueAt q (exists_isPoleBound q)) ≠ 0) :
    (slOuterDerivationHom hΦ hΦs h).selfExtClass M
      (PoissonBracket.ofCompletedDifferential ρ hρ ξ) ≠ 0 :=
  LieRinehartAlgebra.Hom.selfExtClass_ne_zero_of_hamiltonianOperator_ne_zero
    (slCentralCharacter_comp h q) hM hξ

variable [NeZero m]

/-- The completed Witt vector field `t^r d/dt` represents `θ ξ` for a multiple `ξ` of
`dq_(0,-r-1)`, for which `P_q(ξ(q))` vanishes exactly when `P_q(t^r, 0, …, 0)` does. -/
private theorem exists_mkQ_vectorField_eq (r : ℤ) :
    ∃ ξ : CompletedDifferential (Fin m) K,
      (LieIdeal.mkQ _ (⟨vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
        (HahnSeries.single r 1), mem_continuousDerivationLieAlgebra.2
          (continuous_vectorFieldCompletedEnvelopingDerivation ..)⟩ :
            continuousDerivationLieAlgebra K Û) : ContinuousOuterDerivation K Û) =
        slOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ ξ) ∧
      ∀ q : Fin m → K⸨X⸩,
        PoissonBracket.hamiltonianOperator ρ hρ q (ξ.valueAt q (exists_isPoleBound q)) = 0 ↔
          PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single r 1)) = 0 := by
  have hc := two_mul_mul_inv_ne_zero h
  refine ⟨algebraMap K (LaurentCoordinateAlgebra (Fin m) K) (2 * (m + 1) * a⁻¹ : K)⁻¹ •
    LaurentCoordinateAlgebra.d (Fin m) K (coord 0 (-r - 1)), ?_, fun q ↦ ?_⟩
  · have hθ := slOuterDerivationHom_completedD_coord_zero (hΦ := hΦ) (hΦs := hΦs) h (-r - 1)
    rw [show -(-r - 1) - 1 = r by ring] at hθ
    rw [map_smul, PoissonBracket.ofCompletedDifferential_d, algebraMap_smul, map_smul, hθ,
      inv_smul_smul₀ hc]
  · have hr : -1 - (-r - 1) = r := by ring
    rw [LinearMap.map_smulₛₗ, CompletedDifferential.valueAt_d, gradient_coord, hr,
      LinearMap.map_smul]
    simp only [RingHom.coe_coe, AlgHom.commutes, algebraMap_smul,
      smul_eq_zero_iff_right (inv_ne_zero hc)]

/-- **The self-extensions along the Witt vector fields.** Let the center of `Û` act on the nonzero
module `M` by the character `χ_q`. The center acts on the self-extension of `M` along `t^r d/dt` by
`χ_q` exactly when `P_q(t^r, 0, …, 0) = 0`. -/
theorem centralCharacterModules_sl_derivationExtension_single_iff (r : ℤ) {M : ModuleCat.{w} Û}
    [Nontrivial M] (hM : centralCharacterModules (slCentralCharacter h q) M) :
    centralCharacterModules (slCentralCharacter h q) (ModuleCat.of Û (DerivationExtension
        (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single r 1)) M)) ↔
      PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single r 1)) = 0 := by
  obtain ⟨ξ, hξ, hP⟩ := exists_mkQ_vectorField_eq (hΦ := hΦ) (hΦs := hΦs) h r
  rw [← hP, ← centralCharacterModules_sl_derivationExtension_iff h hM hξ]

/-- Let the center of `Û` act on the nonzero discrete module `M` by the character `χ_q`. If
`P_q(t^r, 0, …, 0) ≠ 0`, then the class in `Ext¹(M, M)` of the self-extension of `M` along
`t^r d/dt` is not zero. -/
theorem extClass_sl_single_ne_zero (r : ℤ) {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slCentralCharacter h q) M.obj)
    (hq : PoissonBracket.hamiltonianOperator ρ hρ q (Pi.single 0 (HahnSeries.single r 1)) ≠ 0) :
    DerivationExtension.extClass (continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
      (HahnSeries.single r 1)) M ≠ 0 := by
  obtain ⟨ξ, hξ, hP⟩ := exists_mkQ_vectorField_eq (hΦ := hΦ) (hΦs := hΦs) h r
  have hne := selfExtClass_sl_ne_zero h hM (mt (hP q).1 hq)
  rwa [LieRinehartAlgebra.Hom.selfExtClass_eq_extClass _ hξ] at hne

/-- **The self-extension along `d/dt`** of a nonzero discrete module with central character `χ_q`
has a nonzero class in `Ext¹(M, M)` if some series `q i` is not constant. -/
theorem extClass_sl_one_ne_zero {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slCentralCharacter h q) M.obj) {i : Fin m}
    (hi : q i ≠ HahnSeries.single 0 ((q i).coeff 0)) :
    DerivationExtension.extClass
      (continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a 1) M ≠ 0 := by
  have key := extClass_sl_single_ne_zero h 0 hM
  simp only [HahnSeries.single_zero_one] at key
  exact key fun h0 ↦
    hi ((hamiltonianOperator_slPoissonBracket_single_zero_one_eq_zero_iff h).1 h0 i)

/-- **The self-extension along `t d/dt`** of a nonzero discrete module with central character `χ_q`
has a nonzero class in `Ext¹(M, M)` if some series `q i` is not a multiple of `t^{-i-2}`. -/
theorem extClass_sl_single_one_ne_zero {M : (discreteModules.{max u w} Û).FullSubcategory}
    [Nontrivial M.obj] (hM : centralCharacterModules (slCentralCharacter h q) M.obj) {i : Fin m}
    (hi : q i ≠ HahnSeries.single (-(i + 2 : ℕ) : ℤ) ((q i).coeff (-(i + 2 : ℕ)))) :
    DerivationExtension.extClass (continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
      (HahnSeries.single 1 1)) M ≠ 0 :=
  extClass_sl_single_ne_zero h 1 hM fun h0 ↦
    hi ((hamiltonianOperator_slPoissonBracket_single_single_one_eq_zero_iff h).1 h0 i)

end SelfExtension

end TauCeti.CurrentAlgebra
