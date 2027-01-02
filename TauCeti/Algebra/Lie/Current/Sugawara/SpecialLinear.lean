/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import TauCeti.Algebra.Lie.Current.JetSymbol.CentralMode
public import TauCeti.Algebra.Lie.Current.Sugawara.Coordinate
public import TauCeti.Algebra.Lie.Current.Sugawara.OuterDerivation
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.SpecialLinear
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Field
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.SpecialLinear.ArcInvariants

/-!
# The center of the completed enveloping algebra of `sl n` at the critical level

Let `K` be a field of characteristic zero, let `Φ` be an invariant symmetric form on `sl n` and let
`a` be a central value at the critical level `2 a Φ = κ`, where `κ` is the Killing form. Let `Û` be
the completed enveloping algebra of the residue central extension of `sl n ((t))` at the central
value `a`, and let `Z` be its center.

**The generators.** The higher Segal--Sugawara states `Sₖ = tr ((T + E₋₁) ^ k) |0⟩` lie in the
center of the affine vertex algebra, so all their modes `Sₖ[r]` are elements of `Z`
(`TauCeti.CurrentAlgebra.slCriticalTraceMode`). Here the index is that of
`TauCeti.CurrentAlgebra.vacuumMode`, so `Sₖ[r]` is the coefficient of `z ^ (-r - 1)` in the field of
`Sₖ`. The series `S₁` vanishes, and `S₂[r + 1]` is `2 n` times the Segal--Sugawara mode of index
`r`.

**The center.** Let `n = m + 1`. The modes of `S₂, …, Sₙ` are free topological generators of `Z`:
there is exactly one isomorphism of topological algebras

`Z ≃ lim_N K[q_(i,j) : 0 ≤ i < m, j ≥ -N]`,  `S_(i+2)[r] ↦ q_(i,-r-1)`,

from `Z` to the coordinate algebra of the `m`-tuples of Laurent series
(`TauCeti.CurrentAlgebra.slCriticalCenterEquiv`). It is compatible with the filtration of `Û` by the
kernels of `Û → U / I_N`: an element of `Z` vanishes in `U / I_N` exactly when its image in
`K[q_(i,j) : j ≥ -(i + 2) N]` is zero. In particular `S_(i+2)[r]` vanishes there exactly when
`r ≥ (i + 2) N`.

**The modes of all central states.** The center `𝔷` of the affine vertex algebra is the free
commutative differential algebra on `S₂, …, Sₙ`
(`TauCeti.CurrentAlgebra.lift_slCriticalState_bijective`). The isomorphism sends
the mode of index `r` of the central state `Q(S₂, …, Sₙ)`, for a differential polynomial `Q`, to the
function `q ↦ Res tʳ Q(q) dt`. Hence `Z` is the completed mode algebra of `𝔷`
(`TauCeti.CurrentAlgebra.slCriticalModeAlgebraEquiv`): all relations between the modes of central
states follow from the rules for the modes of `1`, of a translate and of a product.

**Central characters.** For a commutative `K`-algebra `R` with the discrete topology, the continuous
characters `Z → R` are therefore the `m`-tuples `q` of Laurent series over `R`. The character `χ_q`
has the values `χ_q(S_(i+2)[r]) = coeff_(-r-1) (q i)`. They are also the homomorphisms of
differential algebras `φ : 𝔷 → R((t))`, by `φ(v) = ∑ᵣ χ(v[r]) t^(-r-1)`.

**Coordinate changes.** The coordinate change `t ↦ u t` multiplies `Sₖ[r]` by `u ^ (r + 1 - k)`, and
so replaces `q i` by `u ^ (i + 2) (q i)(u t)`: the series `q i` transforms like a differential of
order `i + 2`. For a general change of coordinate `φ` we treat only the first series. The multiple
`3 / (n (n ^ 2 - 1)) q 0` is the `PGL₂`-oper coordinate of `χ_q`, and so it transforms like a
projective connection, with a Schwarzian derivative.

The isomorphism depends on the choice of the states `Sₖ`. We do not compare it with the isomorphism
of Feigin and Frenkel from `Z` to the functions on the opers of the Langlands dual group on the
punctured disc, and we do not determine how `q i` transforms under a general change of coordinate
for `i ≥ 1`.

The case of `sl₂`, with the Segal--Sugawara modes as generators, is
`TauCeti.CurrentAlgebra.slTwoFeiginFrenkelEquiv`. The analogue for the center of the affine vertex
algebra of `sl n` is `TauCeti.CurrentAlgebra.lift_slCriticalState_bijective`.

## Main definitions

* `TauCeti.CurrentAlgebra.slCriticalTraceMode`: the mode `Sₖ[r]` as an element of the center.
* `TauCeti.CurrentAlgebra.slCriticalCenterEquiv`: the isomorphism from the center to the coordinate
  algebra.
* `TauCeti.CurrentAlgebra.slCriticalModeAlgebraEquiv`: the isomorphism from the completed mode
  algebra of the center of the vertex algebra to the center of `Û`.
* `TauCeti.CurrentAlgebra.slCentralCharacter`, `TauCeti.CurrentAlgebra.slCentralCharacterEquiv`: the
  central character of a tuple of Laurent series, and the bijection with the continuous characters.

## Main results

* `TauCeti.CurrentAlgebra.centerCongr_homothety_slCriticalTraceMode`: the modes `Sₖ[r]` under the
  coordinate change `t ↦ u t`.
* `TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_one_slCriticalTraceMode`,
  `TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_slCriticalTraceMode`:
  the vector fields `d/dt` and `t d/dt` on the modes `Sₖ[r]`.
* `TauCeti.CurrentAlgebra.eq_slCriticalCenterEquiv`: the isomorphism is determined by its values on
  the modes.
* `TauCeti.CurrentAlgebra.dense_adjoin_range_slCriticalTraceMode`,
  `TauCeti.CurrentAlgebra.algebraicIndependent_slCriticalTraceMode`: the modes of `S₂, …, Sₙ` are
  topological generators of the center, and are algebraically independent.
* `TauCeti.CurrentAlgebra.multiProj_slCriticalCenterEquiv_eq_zero_iff`: the isomorphism is
  compatible with the filtrations.
* `TauCeti.CurrentAlgebra.slCentralCharacter_comp_slCriticalCenterEquiv_symm`: in the coordinates
  `q_(i,j)` of the center, the character `χ_q` is evaluation at `q`.
* `TauCeti.CurrentAlgebra.slCriticalCenterEquiv_mode_lift`,
  `TauCeti.CurrentAlgebra.slCentralCharacter_mode_lift`: the isomorphism and the central characters
  on the modes of all central states.
* `TauCeti.CurrentAlgebra.laurentEquiv_map_bijective_sl`: the continuous characters as homomorphisms
  of differential algebras from the center of the vertex algebra to Laurent series.
* `TauCeti.CurrentAlgebra.slCentralCharacter_homothety`,
  `TauCeti.CurrentAlgebra.operCoordChange_of_slCentralCharacter_comp`: the central characters under
  coordinate changes.

## References

* B. Feigin, E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.2 for the algebra of modes of a vertex algebra, and §4.3 for the center of the completed
  enveloping algebra and its characters.
* A. Chervov, A. Molev, *On higher-order Sugawara operators*, Int. Math. Res. Not. IMRN 2009,
  1612--1635, for the states `Sₖ`.
* A. Molev, *Sugawara Operators for Classical Lie Algebras*, Mathematical Surveys and Monographs
  229, American Mathematical Society, 2018.
-/

public section

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear Matrix
open scoped LaurentSeries
open TauCeti.ProjectiveGeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

-- The coefficientwise algebra structure on Laurent series, as in
-- `Derivation.ModeFamily.laurentEquiv`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-! ### The central modes -/

section Modes

variable {n : Type*} [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : K)]
  {Φ : LinearMap.BilinForm K (sl n K)} {hΦ : Φ.lieInvariant (sl n K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl n K))

variable (hΦ hΦs) in
/-- **The higher Segal--Sugawara modes of `sl n` in the critical center.** The mode `Sₖ[r]` of the
state `Sₖ = tr ((T + E₋₁) ^ k) |0⟩`, as an element of the center of the completed enveloping algebra
at the critical level `2 a Φ = κ`. The index `r` is that of `TauCeti.CurrentAlgebra.vacuumMode`. -/
def slCriticalTraceMode (k : ℕ) (r : ℤ) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) :=
  (centerModeFamily Φ hΦ hΦs a).mode r (slCriticalState hΦ hΦs h k)

/-- The modes `Sₖ[r]` are those of the central state `Sₖ` in the mode family of the center. -/
@[simp]
theorem centerModeFamily_mode_slCriticalState (k : ℕ) (r : ℤ) :
    (centerModeFamily Φ hΦ hΦs a).mode r (slCriticalState hΦ hΦs h k) =
      slCriticalTraceMode hΦ hΦs h k r :=
  (rfl)

@[simp]
theorem coe_slCriticalTraceMode (k : ℕ) (r : ℤ) :
    (slCriticalTraceMode hΦ hΦs h k r : CompletedEnveloping Φ hΦ hΦs a) =
      vacuumMode r (traceSugawaraVacuum Φ hΦ hΦs a (slProjection K n) k) := by
  rw [slCriticalTraceMode, coe_centerModeFamily_mode, coe_slCriticalState]

/-- The only nonzero mode of `S₀ = n |0⟩` is `S₀[-1] = n`. -/
@[simp]
theorem slCriticalTraceMode_zero (r : ℤ) :
    slCriticalTraceMode hΦ hΦs h 0 r = if r = -1 then ↑(Fintype.card n) else 0 :=
  Subtype.ext <| by
    rw [coe_slCriticalTraceMode, traceSugawaraVacuum_zero, map_smul, vacuumMode_vacuum]
    split_ifs <;> simp [Nat.cast_smul_eq_nsmul]

/-- The modes of `S₁` vanish. -/
@[simp]
theorem slCriticalTraceMode_one (r : ℤ) : slCriticalTraceMode hΦ hΦs h 1 r = 0 :=
  Subtype.ext (by simp)

/-- The mode `S₂[r]` is `2 n` times the Segal--Sugawara mode of index `r - 1`. -/
theorem slCriticalTraceMode_two (r : ℤ) :
    slCriticalTraceMode hΦ hΦs h 2 r =
      (2 * Fintype.card n : K) • criticalSugawaraMode hΦ hΦs h (r - 1) :=
  Subtype.ext <| by
    rw [coe_slCriticalTraceMode, traceSugawaraVacuum_slProjection_two, map_smul,
      Subalgebra.coe_smul, coe_criticalSugawaraMode, ← vacuumMode_sugawaraVacuum, sub_add_cancel]

/-- **The coordinate change `t ↦ u t`** multiplies `Sₖ[r]` by `u ^ (r + 1 - k)`. -/
@[simp]
theorem centerCongr_homothety_slCriticalTraceMode (u : Kˣ) (k : ℕ) (r : ℤ) :
    Subalgebra.centerCongr (coordinateCompletedEnvelopingAut Φ hΦ hΦs a
        (FormalCoordinate.homothety u).substAlgEquiv) (slCriticalTraceMode hΦ hΦs h k r) =
      (u : K) ^ (r + 1 - k) • slCriticalTraceMode hΦ hΦs h k r :=
  Subtype.ext <| (Subalgebra.centerCongr_apply_coe _ _).trans <| by
    rw [Subalgebra.coe_smul, coe_slCriticalTraceMode,
      coordinateCompletedEnvelopingAut_homothety_vacuumMode,
      vacuumCoordinateAction_homothety_of_mem_vacuumDegreePiece Φ hΦ hΦs a u
        (traceSugawaraVacuum_mem_vacuumDegreePiece _ k),
      map_smul, smul_smul, ← zpow_add₀ u.ne_zero, sub_eq_add_neg]

/-- The inverse of the coordinate change `t ↦ u t` multiplies `Sₖ[r]` by `u ^ (k - r - 1)`. -/
@[simp]
theorem centerCongr_homothety_symm_slCriticalTraceMode (u : Kˣ) (k : ℕ) (r : ℤ) :
    Subalgebra.centerCongr (coordinateCompletedEnvelopingAut Φ hΦ hΦs a
        (FormalCoordinate.homothety u).substAlgEquiv).symm (slCriticalTraceMode hΦ hΦs h k r) =
      (u : K) ^ (k - r - 1 : ℤ) • slCriticalTraceMode hΦ hΦs h k r := by
  have key := (Subalgebra.centerCongr_apply_coe _ _).symm.trans <| congrArg Subtype.val
    (centerCongr_homothety_slCriticalTraceMode (hΦ := hΦ) (hΦs := hΦs) h u k r)
  refine Subtype.ext <| (Subalgebra.centerCongr_symm_apply_coe _ _).trans <|
    (AlgEquiv.symm_apply_eq _).2 ?_
  rw [Subalgebra.coe_smul, map_smul, key, Subalgebra.coe_smul, smul_smul, ← zpow_add₀ u.ne_zero,
    show (k - r - 1 + (r + 1 - k) : ℤ) = 0 by ring, zpow_zero, one_smul]

/-- **The vector field `d/dt`** sends `Sₖ[r]` to `r Sₖ[r - 1]`. -/
theorem vectorFieldCompletedEnvelopingDerivation_one_slCriticalTraceMode (k : ℕ) (r : ℤ) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a 1 :
        Module.End K (CompletedEnveloping Φ hΦ hΦs a)) (slCriticalTraceMode hΦ hΦs h k r) =
      (r • slCriticalTraceMode hΦ hΦs h k (r - 1) :) := by
  rw [AddSubgroupClass.coe_zsmul, coe_slCriticalTraceMode, coe_slCriticalTraceMode,
    vectorFieldCompletedEnvelopingDerivation_one_vacuumMode]

/-- **The vector field `t d/dt`** multiplies `Sₖ[r]` by `r + 1 - k`. -/
theorem vectorFieldCompletedEnvelopingDerivation_single_one_slCriticalTraceMode (k : ℕ) (r : ℤ) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) :
        Module.End K (CompletedEnveloping Φ hΦ hΦs a)) (slCriticalTraceMode hΦ hΦs h k r) =
      ((r + 1 - k) • slCriticalTraceMode hΦ hΦs h k r :) := by
  have hk := Module.End.mem_eigenspace_iff.1 <| vacuumDegreePiece_le_eigenspace Φ hΦ hΦs a k
    (traceSugawaraVacuum_mem_vacuumDegreePiece (slProjection K n) k)
  rw [AddSubgroupClass.coe_zsmul, coe_slCriticalTraceMode,
    vectorFieldCompletedEnvelopingDerivation_single_one_vacuumMode, hk, map_smul,
    Nat.cast_smul_eq_nsmul, sub_smul, natCast_zsmul]

/-- **The jet symbols of the higher Segal--Sugawara series.** For exponents `d i`, the generating
series of the modes of the states `S_(d i)` have as jet symbols, in degrees `d i`, the traces of the
powers of exponent `d i` of the generic trace-zero matrix. -/
theorem hasJetSymbols_slCriticalTraceMode {ι : Type*} (d : ι → ℕ) :
    HasJetSymbols (fun i ↦ (genericSlMatrix K n ^ d i).trace) d
      fun i j ↦ slCriticalTraceMode hΦ hΦs h (d i) (-j - 1) :=
  hasJetSymbols_centerModeFamily
    (fun i ↦ by
      rw [coe_slCriticalState]
      exact traceSugawaraVacuum_mem_vacuumDegreePiece _ (d i))
    fun i ↦ by
      rw [coe_slCriticalState]
      exact hasVacuumSymbol_traceSugawaraVacuum_slProjection (d i)

end Modes

/-! ### The critical center -/

section Center

variable {m : ℕ} {Φ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)}
  {hΦ : Φ.lieInvariant (sl (Fin (m + 1)) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin (m + 1)) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

variable (K m) in
private theorem algebraicIndependent_trace : AlgebraicIndependent K fun p : Fin m × ℕ ↦
    jetCoord K ⊤ (genericSlMatrix K (Fin (m + 1)) ^ (p.1 + 2 : ℕ)).trace p.2 :=
  algebraicIndependent_jetCoord_trace_pow K m (.natCast_factorial_of_algebra ℚ _)

private theorem hasJetSymbols_sl :
    HasJetSymbols (fun i : Fin m ↦ (genericSlMatrix K (Fin (m + 1)) ^ (i + 2 : ℕ)).trace)
      (fun i ↦ (i + 2 : ℕ)) fun i j ↦ slCriticalTraceMode hΦ hΦs h (i + 2) (-j - 1) :=
  hasJetSymbols_slCriticalTraceMode h fun i : Fin m ↦ (i + 2 : ℕ)

private theorem centerHom_bijective :
    Function.Bijective (hasJetSymbols_sl (hΦ := hΦ) (hΦs := hΦs) h).centerHom :=
  HasJetSymbols.centerHom_bijective _ (algebraicIndependent_trace K m)
    (currentInvariants_sl_eq_adjoin_trace_pow K m (.natCast_factorial_of_algebra ℚ _)).le

/-- **The critical center of `sl n`**, for `n = m + 1`. The center of the completed enveloping
algebra at the critical level is isomorphic, as a topological algebra, to the coordinate algebra of
the `m`-tuples of Laurent series, and the isomorphism sends the mode `S_(i+2)[r]` to the coordinate
`q_(i,-r-1)`. -/
def slCriticalCenterEquiv : Z ≃A[K] LaurentCoordinateAlgebra (Fin m) K :=
  ((hasJetSymbols_sl h).centerEquiv (algebraicIndependent_trace K m)
    (centerHom_bijective h).2).symm

/-- The inverse isomorphism sends the coordinate `q_(i,j)` to the mode `S_(i+2)[-j-1]`. -/
@[simp]
theorem slCriticalCenterEquiv_symm_coord (i : Fin m) (j : ℤ) :
    (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm (LaurentCoordinateAlgebra.coord i j) =
      slCriticalTraceMode hΦ hΦs h (i + 2) (-j - 1) := by
  rw [slCriticalCenterEquiv, ContinuousAlgEquiv.symm_symm, HasJetSymbols.centerEquiv_apply,
    HasJetSymbols.centerHom_coord]

/-- The isomorphism sends the mode `S_(i+2)[r]` to the coordinate `q_(i,-r-1)`. -/
@[simp]
theorem slCriticalCenterEquiv_slCriticalTraceMode (i : Fin m) (r : ℤ) :
    slCriticalCenterEquiv h (slCriticalTraceMode hΦ hΦs h (i + 2) r) =
      LaurentCoordinateAlgebra.coord i (-r - 1) := by
  rw [← ContinuousAlgEquiv.eq_symm_apply, slCriticalCenterEquiv_symm_coord,
    show -(-r - 1) - 1 = r by ring]

/-- The isomorphism sends the Segal--Sugawara mode of index `r` to `(2 n)⁻¹ q_(0,-r-2)`, for
`n = m + 1 ≥ 2`. -/
@[simp]
theorem slCriticalCenterEquiv_criticalSugawaraMode [NeZero m] (r : ℤ) :
    slCriticalCenterEquiv h (criticalSugawaraMode hΦ hΦs h r) =
      (2 * (m + 1) : K)⁻¹ • LaurentCoordinateAlgebra.coord 0 (-r - 2) := by
  have hm : (2 * (m + 1) : K) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero m)
  have hc : (2 * Fintype.card (Fin (m + 1)) : K) = 2 * (m + 1) := by
    rw [Fintype.card_fin, Nat.cast_succ]
  have h2 := slCriticalTraceMode_two (hΦ := hΦ) (hΦs := hΦs) h (r + 1)
  rw [add_sub_cancel_right, hc] at h2
  have h3 := slCriticalCenterEquiv_slCriticalTraceMode (hΦ := hΦ) (hΦs := hΦs) h 0 (r + 1)
  rw [Fin.val_zero, zero_add, h2, show -(r + 1) - 1 = -r - 2 by ring] at h3
  exact (eq_inv_smul_iff₀ hm).2 <| (AlgHom.map_smul_of_tower
    (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).toAlgEquiv.toAlgHom _ _).symm.trans h3

/-- **The modes of `S₂, …, Sₙ` generate the critical center topologically.** -/
theorem dense_adjoin_range_slCriticalTraceMode :
    Dense (Algebra.adjoin K (Set.range fun p : Fin m × ℤ ↦
      slCriticalTraceMode hΦ hΦs h (p.1 + 2) p.2) : Set Z) := by
  refine ((hasJetSymbols_sl h).dense_adjoin_range
    (centerHom_bijective h).2.denseRange).mono (Algebra.adjoin_mono ?_)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨(i, -j - 1), rfl⟩

/-- The isomorphism `TauCeti.CurrentAlgebra.slCriticalCenterEquiv` is the only continuous
homomorphism with its values on the modes `S_(i+2)[r]`. -/
theorem eq_slCriticalCenterEquiv {ψ : Z →A[K] LaurentCoordinateAlgebra (Fin m) K}
    (hψ : ∀ (i : Fin m) (r : ℤ), ψ (slCriticalTraceMode hΦ hΦs h (i + 2) r) =
      LaurentCoordinateAlgebra.coord i (-r - 1)) :
    ψ = slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h := by
  refine ContinuousAlgHom.ext_on (dense_adjoin_range_slCriticalTraceMode h) ?_
  rintro _ ⟨⟨i, r⟩, rfl⟩
  exact (hψ i r).trans (slCriticalCenterEquiv_slCriticalTraceMode h i r).symm

/-- The modes of `S₂, …, Sₙ` are algebraically independent. -/
theorem algebraicIndependent_slCriticalTraceMode :
    AlgebraicIndependent K fun p : Fin m × ℤ ↦ slCriticalTraceMode hΦ hΦs h (p.1 + 2) p.2 := by
  convert ((hasJetSymbols_sl (hΦ := hΦ) (hΦs := hΦs) h).algebraicIndependent
    (algebraicIndependent_trace K m)).comp (fun p : Fin m × ℤ ↦ (p.1, -p.2 - 1))
    (fun p q hpq ↦ by simp only [Prod.mk.injEq] at hpq; exact Prod.ext hpq.1 (by omega)) using 1
  exact funext fun p ↦ by simp

private theorem slCriticalCenterEquiv_centerHom (x : LaurentCoordinateAlgebra (Fin m) K) :
    slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h ((hasJetSymbols_sl h).centerHom x) = x :=
  HasJetSymbols.centerEquiv_symm_centerHom ..

/-! ### The center as a completed mode algebra -/

local notation "𝔷" => FormalVertexAxioms.center (vacuumFormalVertexAxioms Φ hΦ hΦs a)
local notation "T" => FormalVertexAxioms.centerDerivation (vacuumFormalVertexAxioms Φ hΦ hΦs a)

/-- **The modes of all central states under the isomorphism.** The mode of index `r` of the central
state `Q(S₂, …, Sₙ)`, for a differential polynomial `Q`, goes to the function `q ↦ Res tʳ Q(q) dt`.
By `TauCeti.CurrentAlgebra.lift_slCriticalState_bijective` every central state is
of this form, for exactly one `Q`. -/
@[simp]
theorem slCriticalCenterEquiv_mode_lift (r : ℤ) (Q : DifferentialPolynomial K (Fin m)) :
    slCriticalCenterEquiv h
        ((centerModeFamily Φ hΦ hΦs a).mode r (DifferentialPolynomial.lift T
          (fun i : Fin m ↦ slCriticalState hΦ hΦs h (i + 2)) Q)) =
      DifferentialPolynomial.mode r Q :=
  HasJetSymbols.centerEquiv_symm_mode_lift ..

variable (hΦ hΦs) in
/-- **The critical center of `sl n` is the completed mode algebra of the center of the vertex
algebra**, for `n = m + 1`: the center `Z` of the completed enveloping algebra at the critical level
is the universal complete linearly topologized algebra generated by the modes `z₍ᵣ₎` of the central
states `z` of the affine vertex algebra, subject to the relations of `Derivation.ModeFamily`. -/
def slCriticalModeAlgebraEquiv : (T).ModeAlgebra ≃A[K] Z :=
  (hasJetSymbols_sl h).modeAlgebraEquiv (algebraicIndependent_trace K m) (centerHom_bijective h).2

@[simp]
theorem slCriticalModeAlgebraEquiv_mode (r : ℤ) (v : 𝔷) :
    slCriticalModeAlgebraEquiv hΦ hΦs h ((Derivation.ModeAlgebra.modes T).mode r v) =
      (centerModeFamily Φ hΦ hΦs a).mode r v :=
  HasJetSymbols.modeAlgebraEquiv_mode ..

/-- The inverse isomorphism sends the mode `v₍ᵣ₎` in `Û` to the universal mode. -/
@[simp]
theorem slCriticalModeAlgebraEquiv_symm_mode (r : ℤ) (v : 𝔷) :
    (slCriticalModeAlgebraEquiv hΦ hΦs h).symm ((centerModeFamily Φ hΦ hΦs a).mode r v) =
      (Derivation.ModeAlgebra.modes T).mode r v :=
  HasJetSymbols.modeAlgebraEquiv_symm_mode ..

/-- The inverse isomorphism sends the mode `Sₖ[r]` in `Û` to the universal mode of `Sₖ`. -/
@[simp]
theorem slCriticalModeAlgebraEquiv_symm_slCriticalTraceMode (k : ℕ) (r : ℤ) :
    (slCriticalModeAlgebraEquiv hΦ hΦs h).symm (slCriticalTraceMode hΦ hΦs h k r) =
      (Derivation.ModeAlgebra.modes T).mode r (slCriticalState hΦ hΦs h k) := by
  rw [← centerModeFamily_mode_slCriticalState, slCriticalModeAlgebraEquiv_symm_mode]

/-- The homomorphism underlying the isomorphism is `TauCeti.CurrentAlgebra.centerModeHom`. -/
theorem coe_slCriticalModeAlgebraEquiv :
    (slCriticalModeAlgebraEquiv hΦ hΦs h : (T).ModeAlgebra →A[K] Z) = centerModeHom Φ hΦ hΦs a :=
  HasJetSymbols.coe_modeAlgebraEquiv ..

/-- **The isomorphism is compatible with the filtrations**: a central element vanishes in `U / I_N`
exactly when its image in the polynomial ring `K[q_(i,j) : j ≥ -(i + 2) N]` is zero. -/
theorem multiProj_slCriticalCenterEquiv_eq_zero_iff {N : ℕ} {z : Z} :
    LaurentCoordinateAlgebra.multiProj (fun i : Fin m ↦ (i + 2 : ℕ) * N)
      (slCriticalCenterEquiv h z) = 0 ↔ z ∈ centerOrderIdeal Φ hΦ hΦs a N := by
  obtain ⟨x, rfl⟩ := (centerHom_bijective h).2 z
  rw [slCriticalCenterEquiv_centerHom]
  exact ((hasJetSymbols_sl h).centerHom_mem_centerOrderIdeal_iff
    (algebraicIndependent_trace K m)).symm

/-- The mode `S_(i+2)[r]` vanishes in `U / I_N` exactly when `r ≥ (i + 2) N`. -/
theorem slCriticalTraceMode_mem_centerOrderIdeal_iff {N : ℕ} {i : Fin m} {r : ℤ} :
    slCriticalTraceMode hΦ hΦs h (i + 2) r ∈ centerOrderIdeal Φ hΦ hΦs a N ↔
      ((i + 2) * N : ℕ) ≤ r := by
  rw [← multiProj_slCriticalCenterEquiv_eq_zero_iff h, slCriticalCenterEquiv_slCriticalTraceMode,
    LaurentCoordinateAlgebra.multiProj_coord]
  split_ifs with hr
  · simp only [MvPolynomial.X_ne_zero, false_iff]
    omega
  · simp only [true_iff]
    omega

/-! ### Central characters -/

section Character

variable {R : Type*} [CommRing R] [Algebra K R]

/-- **The central character `χ_q` of an `m`-tuple `q` of Laurent series** over a commutative
`K`-algebra `R`: the character of the critical center of `sl n`, for `n = m + 1`, with
`χ_q(S_(i+2)[r]) = coeff_(-r-1) (q i)`. -/
def slCentralCharacter (q : Fin m → R⸨X⸩) : Z →ₐ[K] R :=
  (hasJetSymbols_sl h).centralCharacter (algebraicIndependent_trace K m)
    (centerHom_bijective h).2 q

/-- The central character `χ_q` is `TauCeti.CurrentAlgebra.slCriticalCenterEquiv` followed by
evaluation at `q`. -/
theorem slCentralCharacter_apply (q : Fin m → R⸨X⸩) (z : Z) :
    slCentralCharacter h q z = LaurentCoordinateAlgebra.eval q
      (LaurentCoordinateAlgebra.exists_isPoleBound q) (slCriticalCenterEquiv h z) :=
  HasJetSymbols.centralCharacter_apply ..

/-- The values of `χ_q` in the coordinates of the center. -/
@[simp]
theorem slCentralCharacter_slCriticalCenterEquiv_symm (q : Fin m → R⸨X⸩)
    (f : LaurentCoordinateAlgebra (Fin m) K) :
    slCentralCharacter h q ((slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm f) =
      LaurentCoordinateAlgebra.eval q (LaurentCoordinateAlgebra.exists_isPoleBound q) f := by
  rw [slCentralCharacter_apply, ContinuousAlgEquiv.apply_symm_apply]

/-- **The central character `χ_q` lies over the tuple `q`**: composed with the isomorphism
`q_(i,j) ↦ S_(i+2)[-j-1]` from the coordinate algebra to the center, it is evaluation at `q`. -/
theorem slCentralCharacter_comp_slCriticalCenterEquiv_symm (q : Fin m → R⸨X⸩) :
    (slCentralCharacter h q).comp
        (slCriticalCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm.toAlgEquiv.toAlgHom =
      LaurentCoordinateAlgebra.eval q (LaurentCoordinateAlgebra.exists_isPoleBound q) :=
  AlgHom.ext fun f ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv,
      slCentralCharacter_slCriticalCenterEquiv_symm]

/-- `χ_q(S_(i+2)[r]) = coeff_(-r-1) (q i)`. -/
@[simp]
theorem slCentralCharacter_slCriticalTraceMode (q : Fin m → R⸨X⸩) (i : Fin m) (r : ℤ) :
    slCentralCharacter h q (slCriticalTraceMode hΦ hΦs h (i + 2) r) = (q i).coeff (-r - 1) := by
  rw [slCentralCharacter_apply, slCriticalCenterEquiv_slCriticalTraceMode,
    LaurentCoordinateAlgebra.eval_coord]

/-- **The values of `χ_q` at the modes of all central states**: the mode of index `r` of the central
state `Q(S₂, …, Sₙ)`, for a differential polynomial `Q`, has the value `Res tʳ Q(q) dt`. -/
@[simp]
theorem slCentralCharacter_mode_lift (q : Fin m → R⸨X⸩) (r : ℤ)
    (Q : DifferentialPolynomial K (Fin m)) :
    slCentralCharacter h q
        ((centerModeFamily Φ hΦ hΦs a).mode r (DifferentialPolynomial.lift T
          (fun i : Fin m ↦ slCriticalState hΦ hΦs h (i + 2)) Q)) =
      (DifferentialPolynomial.lift (relativeLaurentSeriesDerivation K R) q Q).coeff (-1 - r) :=
  HasJetSymbols.centralCharacter_mode_lift ..

/-- **The central character of a homomorphism of differential algebras.** Let `φ` be a homomorphism
of differential algebras from the center of the affine vertex algebra at the critical level to the
Laurent series over `R`. The character attached to the tuple of the `φ(S_(i+2))` sends the mode of
index `r` of every central state `v` to the coefficient of `φ(v)` in degree `-1 - r`. -/
theorem slCentralCharacter_mode (φ : 𝔷 →ₐ[K] R⸨X⸩)
    (hφ : ∀ v, φ (T v) = relativeLaurentSeriesDerivation K R (φ v)) (r : ℤ) (v : 𝔷) :
    slCentralCharacter h (fun i ↦ φ (slCriticalState hΦ hΦs h (i + 2)))
        ((centerModeFamily Φ hΦ hΦs a).mode r v) =
      (φ v).coeff (-1 - r) :=
  (hasJetSymbols_sl h).centralCharacter_mode (algebraicIndependent_trace K m)
    (centerHom_bijective h).2 φ hφ r v

variable (R) in
include h in
/-- **The continuous characters of the critical center are the points of the center of the vertex
algebra over Laurent series.** For a commutative `K`-algebra `R` with the discrete topology, the
continuous characters `χ` of `Z` with values in `R` correspond to the homomorphisms of differential
algebras `φ : 𝔷 → R((t))`, by `φ(v) = ∑ᵣ χ(v₍ᵣ₎) t^(-r-1)`. -/
theorem laurentEquiv_map_bijective_sl [TopologicalSpace R] [DiscreteTopology R] :
    Function.Bijective fun χ : Z →A[K] R ↦
      Derivation.ModeFamily.laurentEquiv ((centerModeFamily Φ hΦ hΦs a).map χ) :=
  (hasJetSymbols_sl h).laurentEquiv_map_bijective (algebraicIndependent_trace K m)
    (centerHom_bijective h).2 R

/-- The central character `χ_q` is continuous, for every topology on `R`. -/
theorem continuous_slCentralCharacter [TopologicalSpace R] (q : Fin m → R⸨X⸩) :
    Continuous (slCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h q) :=
  HasJetSymbols.continuous_centralCharacter ..

/-- The central characters `χ_q` are natural in the coefficients. -/
@[simp]
theorem slCentralCharacter_map {S : Type*} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (q : Fin m → R⸨X⸩) :
    slCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h (fun i ↦ (q i).map f) =
      f.comp (slCentralCharacter h q) :=
  HasJetSymbols.centralCharacter_map ..

/-- The central character `χ_q` determines `q`. -/
theorem slCentralCharacter_injective :
    Function.Injective (slCentralCharacter (R := R) (hΦ := hΦ) (hΦs := hΦs) h) := fun q q' hq ↦ by
  ext i j
  simpa using DFunLike.congr_fun hq (slCriticalTraceMode hΦ hΦs h (i + 2) (-j - 1))

variable (R) in
/-- **The continuous characters of the critical center of `sl n` are the `m`-tuples of Laurent
series**, for `n = m + 1` and a commutative `K`-algebra `R` with the discrete topology: the tuple
`q` corresponds to `χ_q`. -/
def slCentralCharacterEquiv [TopologicalSpace R] [DiscreteTopology R] :
    (Fin m → R⸨X⸩) ≃ {χ : Z →ₐ[K] R // Continuous χ} :=
  (hasJetSymbols_sl h).centralCharacterEquiv (algebraicIndependent_trace K m)
    (centerHom_bijective h).2 R

@[simp]
theorem coe_slCentralCharacterEquiv [TopologicalSpace R] [DiscreteTopology R]
    (q : Fin m → R⸨X⸩) :
    (slCentralCharacterEquiv (hΦ := hΦ) (hΦs := hΦs) h R q : Z →ₐ[K] R) =
      slCentralCharacter h q :=
  HasJetSymbols.coe_centralCharacterEquiv_apply ..

/-- The tuple attached to a continuous character `χ` has the coefficients `χ(S_(i+2)[-j-1])`. -/
@[simp]
theorem coeff_slCentralCharacterEquiv_symm [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : Z →ₐ[K] R // Continuous χ}) (i : Fin m) (j : ℤ) :
    ((slCentralCharacterEquiv h R).symm χ i).coeff j =
      χ.val (slCriticalTraceMode hΦ hΦs h (i + 2) (-j - 1)) :=
  HasJetSymbols.coeff_centralCharacterEquiv_symm_apply ..

/-- A character of the critical center which is continuous, for some Hausdorff topology on `R`, is
`χ_q` as soon as it has the values of `χ_q` on the modes `S_(i+2)[r]`. -/
theorem eq_slCentralCharacter [TopologicalSpace R] [T2Space R] {χ : Z →ₐ[K] R} (hχ : Continuous χ)
    {q : Fin m → R⸨X⸩} (h' : ∀ (i : Fin m) (r : ℤ),
      χ (slCriticalTraceMode hΦ hΦs h (i + 2) r) = (q i).coeff (-r - 1)) :
    χ = slCentralCharacter h q := by
  refine congrArg ContinuousAlgHom.toAlgHom <| ContinuousAlgHom.ext_on (f := ⟨χ, hχ⟩)
    (g := ⟨slCentralCharacter h q, continuous_slCentralCharacter h q⟩)
    (dense_adjoin_range_slCriticalTraceMode h) ?_
  rintro _ ⟨⟨i, r⟩, rfl⟩
  exact (h' i r).trans (slCentralCharacter_slCriticalTraceMode h q i r).symm

/-- The value of `χ_q` at the Segal--Sugawara mode of index `r` is `(2 n)⁻¹ coeff_(-r-2) (q 0)`, for
`n = m + 1 ≥ 2`. -/
@[simp]
theorem slCentralCharacter_criticalSugawaraMode [NeZero m] (q : Fin m → R⸨X⸩) (r : ℤ) :
    slCentralCharacter h q (criticalSugawaraMode hΦ hΦs h r) =
      (2 * (m + 1) : K)⁻¹ • (q 0).coeff (-r - 2) := by
  rw [slCentralCharacter_apply, slCriticalCenterEquiv_criticalSugawaraMode,
    AlgHom.map_smul_of_tower, LaurentCoordinateAlgebra.eval_coord]

end Character

/-! ### Coordinate changes -/

/-- **The central characters under the coordinate change `t ↦ u t`**, with values in a commutative
`K`-algebra `R`: the character `χ_q ∘ a_u⁻¹`, for the automorphism `a_u` of `Û` substituting `u t`
for `t`, is attached to the tuple of the series `u ^ (i + 2) (q i)(u t)`. -/
theorem slCentralCharacter_homothety {R : Type*} [CommRing R] [Algebra K R] (u : Kˣ)
    (q : Fin m → R⸨X⸩) :
    slCentralCharacter (hΦ := hΦ) (hΦs := hΦs) h (fun i ↦ (u : K) ^ (i + 2 : ℕ) •
        LaurentSeries.rescale (Units.map (algebraMap K R : K →* R) u) (q i)) =
      (slCentralCharacter h q).comp (Subalgebra.centerCongr (coordinateCompletedEnvelopingAut
        Φ hΦ hΦs a (FormalCoordinate.homothety u).substAlgEquiv).symm).toAlgHom := by
  -- The statement does not involve a topology on `R`. The discrete one serves for the
  -- characterization of the central characters by their values on the modes.
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  refine (eq_slCentralCharacter h (continuous_comp_centerCongr_coordinateCompletedEnvelopingAut_symm
    (continuous_slCentralCharacter h q) _) fun i r ↦ ?_).symm
  have hu : (u : K) ^ ((i + 2 : ℕ) - r - 1 : ℤ) = (u : K) ^ (i + 2 : ℕ) * (u : K) ^ (-r - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ u.ne_zero]
    congr 1
    ring
  refine (congrArg (slCentralCharacter h q)
    (centerCongr_homothety_symm_slCriticalTraceMode h u _ r)).trans ?_
  rw [AlgHom.map_smul_of_tower, slCentralCharacter_slCriticalTraceMode, HahnSeries.coeff_smul,
    LaurentSeries.coeff_rescale, hu, mul_smul, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
    Units.val_zpow_eq_zpow_val, ← Algebra.smul_def]

variable [NeZero m]

/-- **The oper coordinate of `χ_q`** is `3 / (n (n ^ 2 - 1)) q 0`, for `n = m + 1 ≥ 2`. -/
@[simp]
theorem sugawaraOperCoordinate_slCentralCharacter [TopologicalSpace K] [DiscreteTopology K]
    (q : Fin m → K⸨X⸩) :
    sugawaraOperCoordinate (hΦ := hΦ) (hΦs := hΦs) h (slCentralCharacter h q)
      (continuous_slCentralCharacter h q) =
      (3 / ((m + 1) * ((m + 1) ^ 2 - 1)) : K) • q 0 := by
  have hn := natCast_finrank_sl K (Fin (m + 1)) K
  rw [Fintype.card_fin, Nat.cast_succ] at hn
  ext j
  rw [coeff_sugawaraOperCoordinate, ← criticalSugawaraMode_def hΦ hΦs h,
    slCentralCharacter_criticalSugawaraMode, HahnSeries.coeff_smul, ← hn,
    show -(-j - 2) - 2 = j by ring, smul_eq_mul, smul_eq_mul]
  have : (Module.finrank K (sl (Fin (m + 1)) K) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have := Nat.cast_add_one_ne_zero (R := K) m
  field_simp
  ring

/-- **The first series of a central character under a change of coordinate.** Let `φ` be a formal
coordinate and `a_φ` the automorphism of `Û` substituting `φ`. If `χ_q ∘ a_φ⁻¹ = χ_q'`, then the
multiple `3 / (n (n ^ 2 - 1)) q' 0` is obtained from `3 / (n (n ^ 2 - 1)) q 0` by the law
`p ↦ (φ')² p(φ) - (1/2) {φ, t}` of projective connections, for `n = m + 1 ≥ 2`. -/
theorem operCoordChange_of_slCentralCharacter_comp (φ : FormalCoordinate K) {q q' : Fin m → K⸨X⸩}
    (hq : (slCentralCharacter h q).comp (Subalgebra.centerCongr
        (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ.substAlgEquiv).symm).toAlgHom =
      slCentralCharacter h q') :
    operCoordChange φ ((3 / ((m + 1) * ((m + 1) ^ 2 - 1)) : K) • q 0) =
      (3 / ((m + 1) * ((m + 1) ^ 2 - 1)) : K) • q' 0 := by
  -- The statement does not involve a topology on `K`. The discrete one is introduced only because
  -- the oper coordinate `sugawaraOperCoordinate` is defined for continuous characters.
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have key := sugawaraOperCoordinate_comp_centerCongr_symm (hΦ := hΦ) (hΦs := hΦs) h
    (continuous_slCentralCharacter h q) (Nat.cast_ne_zero.2 Module.finrank_pos.ne') φ
  simpa only [hq, sugawaraOperCoordinate_slCentralCharacter] using key.symm

end Center

end TauCeti.CurrentAlgebra
