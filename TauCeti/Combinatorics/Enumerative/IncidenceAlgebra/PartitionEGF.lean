/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.LowerIntervalSum
public import TauCeti.RingTheory.PowerSeries.Coordinate.FormalSubstitution
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid
import TauCeti.Data.Setoid.Finite
import TauCeti.Order.Partition.Setoid

/-!
# Exponential generating functions of multiplicative sequences

Let `Π_n` be the lattice of set partitions of `Fin n`, ordered by refinement, and let `F = (F_n)` be
a sequence of incidence functions, one on each `Π_n`. Over a `ℚ`-algebra `K`, its *exponential
series* is `E_F = ∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!`, starting at size one.

For multiplicative sequences this series turns convolution into composition of power series, with
the order of the factors reversed: `E_{F * G} = E_G(E_F)`. Since a multiplicative sequence is
determined by its values at `(⊥, ⊤)`, and every such list of values occurs, `F ↦ E_F` is a
bijection from the multiplicative sequences onto the power series with constant coefficient `0`.
Together these say that `F ↦ E_F` is an isomorphism from the monoid of multiplicative sequences
onto the opposite of the monoid of power series with constant coefficient `0` under composition.
It restricts to an isomorphism from the group of units, the multiplicative sequences with `F_1`
invertible, onto the opposite of the group of formal coordinates.

The identity has `E_δ = X`, the zeta functions have `E_ζ = exp X - 1`, and so the Möbius functions,
whose sequence is the inverse of that of the zeta functions, have the compositional inverse
`E_μ = log (1 + X)`. Its coefficients, times `n!`, are the values
`μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!` of the Möbius function of the partition lattice. Over a
`ℚ`-algebra the lower-interval sums of a multiplicative `F` are the entries of the Bell matrix
`[1, E_F]`.

## Main definitions

* `TauCeti.PartitionIncidence.multiplicativeEGF F`: the exponential series
  `∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!`.
* `TauCeti.PartitionIncidence.multiplicativeEGFEquiv K`: `F ↦ E_F` as an isomorphism from the
  submonoid of multiplicative sequences onto the opposite of the composition monoid
  `TauCeti.FormalSubstitution K`.
* `TauCeti.PartitionIncidence.unitsMultiplicativeEGFEquiv K`: its restriction to the units, onto
  the opposite of the group `TauCeti.FormalCoordinate K`.

## Main results

* `TauCeti.PartitionIncidence.IsMultiplicative.multiplicativeEGF_mul`: `E_{F * G} = E_G(E_F)` for
  multiplicative `F` and `G` (Stanley, EC2, Theorem 5.1.11).
* `TauCeti.PartitionIncidence.bijOn_multiplicativeEGF`: `F ↦ E_F` is a bijection from the
  multiplicative sequences onto the power series with constant coefficient `0`.
* `TauCeti.PartitionIncidence.multiplicativeEGF_one`,
  `TauCeti.PartitionIncidence.multiplicativeEGF_zeta` and
  `TauCeti.PartitionIncidence.multiplicativeEGF_mu`: `E_δ = X`, `E_ζ = exp X - 1` and
  `E_μ = log (1 + X)`.
* `TauCeti.PartitionIncidence.IsMultiplicative.lowerIntervalSum_eq_expRiordanArray`: the
  lower-interval sums of a multiplicative `F` are the entries of the Bell matrix `[1, E_F]`.
* `TauCeti.Finpartition.mu_bot_top` and `TauCeti.Finpartition.mu_bot_top_fin`: on the lattice of
  set partitions of a finite set `s`, `μ(⊥, ⊤) = (-1) ^ (#s - 1) (#s - 1)!`; for `s = Fin n` these
  values are `n!` times the coefficients of `E_μ = log (1 + X)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1, Theorem 5.1.11 and the
  discussion of multiplicative functions around it.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, Section 5.2.
-/

public section

open Finset PowerSeries
open scoped Nat

namespace TauCeti

namespace PartitionIncidence

variable {K : Type*}

section Semiring

variable [Semiring K] [Algebra ℚ K]

/-- The *exponential series* `E_F = ∑_{n ≥ 1} F_n(⊥, ⊤) Xⁿ / n!` of a sequence of incidence
functions on the partition lattices. It starts at size one: its constant coefficient is `0`. -/
noncomputable def multiplicativeEGF (F : PartitionIncidence K) : K⟦X⟧ :=
  egf fun n ↦ if n = 0 then 0 else F n ⊥ ⊤

/-- The defining formula of the exponential series. -/
theorem multiplicativeEGF_def (F : PartitionIncidence K) :
    F.multiplicativeEGF = egf fun n ↦ if n = 0 then 0 else F n ⊥ ⊤ :=
  (rfl)

/-- The exponential series has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_multiplicativeEGF (F : PartitionIncidence K) :
    constantCoeff F.multiplicativeEGF = 0 := by
  simp [multiplicativeEGF_def]

/-- For `n ≠ 0`, the coefficient of `Xⁿ` in the exponential series is `F_n(⊥, ⊤) / n!`. -/
theorem coeff_multiplicativeEGF (F : PartitionIncidence K) {n : ℕ} (hn : n ≠ 0) :
    coeff n F.multiplicativeEGF = algebraMap ℚ K (1 / n !) * F n ⊥ ⊤ := by
  rw [multiplicativeEGF_def, coeff_egf, ite_eq_right hn]

/-- For `n ≠ 0`, the value `F_n(⊥, ⊤)` is `n!` times the coefficient of `Xⁿ` in the exponential
series. -/
theorem factorial_mul_coeff_multiplicativeEGF (F : PartitionIncidence K) {n : ℕ} (hn : n ≠ 0) :
    (n ! : K) * coeff n F.multiplicativeEGF = F n ⊥ ⊤ := by
  rw [multiplicativeEGF_def, factorial_mul_coeff_egf, ite_eq_right hn]

/-- The linear coefficient of the exponential series is `F_1(⊥, ⊤)`. -/
@[simp]
theorem coeff_one_multiplicativeEGF (F : PartitionIncidence K) :
    coeff 1 F.multiplicativeEGF = F 1 ⊥ ⊤ := by
  simpa using F.factorial_mul_coeff_multiplicativeEGF one_ne_zero

end Semiring

section CommSemiring

variable [CommSemiring K] [Algebra ℚ K] {F G : PartitionIncidence K} {f : ℕ → K}

/-- The exponential series of a sequence that is multiplicative with `f` is the exponential
generating function of `f`, with its value at `0` replaced by `0`. -/
theorem IsMultiplicativeWith.multiplicativeEGF_eq (hF : F.IsMultiplicativeWith f) :
    F.multiplicativeEGF = egf fun n ↦ if n = 0 then 0 else f n := by
  rw [multiplicativeEGF_def]
  congr 1
  funext n
  split_ifs with hn
  · rfl
  · exact hF.apply_bot_top hn

/-- If `F` is multiplicative with `f` and `f 0 = 0`, the exponential series of `F` is the
exponential generating function of `f`. -/
theorem IsMultiplicativeWith.multiplicativeEGF_eq_egf (hF : F.IsMultiplicativeWith f)
    (hf : f 0 = 0) : F.multiplicativeEGF = egf f := by
  rw [hF.multiplicativeEGF_eq]
  congr 1
  funext n
  split_ifs with hn
  · rw [hn, hf]
  · rfl

/-- **Determination by the exponential series.** Two multiplicative sequences with the same
exponential series are equal. -/
theorem IsMultiplicative.eq_of_multiplicativeEGF_eq (hF : F.IsMultiplicative)
    (hG : G.IsMultiplicative) (h : F.multiplicativeEGF = G.multiplicativeEGF) : F = G :=
  hF.ext hG fun n hn ↦ by
    rw [← factorial_mul_coeff_multiplicativeEGF F hn, h, factorial_mul_coeff_multiplicativeEGF G hn]

/-- **Every series occurs.** Every power series with constant coefficient `0` is the exponential
series of a multiplicative sequence. -/
theorem exists_isMultiplicative_multiplicativeEGF_eq {φ : K⟦X⟧} (hφ : constantCoeff φ = 0) :
    ∃ F : PartitionIncidence K, F.IsMultiplicative ∧ F.multiplicativeEGF = φ := by
  obtain ⟨F, hF⟩ := (existsUnique_isMultiplicativeWith fun n ↦ (n ! : K) * coeff n φ).exists
  refine ⟨F, hF.isMultiplicative, ?_⟩
  rw [hF.multiplicativeEGF_eq_egf (by simp [hφ]), egf_factorial_mul_coeff]

/-- **The exponential series is a bijection.** Over a `ℚ`-algebra, `F ↦ E_F` maps the
multiplicative sequences bijectively onto the power series with constant coefficient `0`. -/
theorem bijOn_multiplicativeEGF :
    Set.BijOn multiplicativeEGF {F : PartitionIncidence K | F.IsMultiplicative}
      {φ : K⟦X⟧ | constantCoeff φ = 0} :=
  ⟨fun F _ ↦ constantCoeff_multiplicativeEGF F,
    fun _ hF _ hG h ↦ IsMultiplicative.eq_of_multiplicativeEGF_eq hF hG h,
    fun _ hφ ↦ exists_isMultiplicative_multiplicativeEGF_eq hφ⟩

/-- **Bell matrices.** Over a `ℚ`-algebra, the lower-interval sums of a multiplicative sequence `F`
are the entries of the Bell matrix `[1, E_F]` of its exponential series. -/
theorem IsMultiplicative.lowerIntervalSum_eq_expRiordanArray (hF : F.IsMultiplicative) (n k : ℕ) :
    F.lowerIntervalSum n k = expRiordanArray 1 F.multiplicativeEGF n k := by
  obtain ⟨f, hf⟩ := isMultiplicative_iff.1 hF
  rw [hf.multiplicativeEGF_eq]
  exact hf.lowerIntervalSum_eq_expRiordanArray n k

/-- The exponential series of the identity is `X`. -/
@[simp]
theorem multiplicativeEGF_one : (1 : PartitionIncidence K).multiplicativeEGF = X := by
  rw [isMultiplicativeWith_one.multiplicativeEGF_eq_egf (ite_eq_right zero_ne_one)]
  ext n
  rw [coeff_egf, coeff_X]
  split_ifs with hn
  · simp [hn]
  · rw [mul_zero]

end CommSemiring

section CommRing

variable [CommRing K] [Algebra ℚ K] {F G : PartitionIncidence K}

/-- **Convolution is composition** (Stanley, EC2, Theorem 5.1.11). Over a `ℚ`-algebra, the
exponential series of the convolution of two multiplicative sequences is the composite of their
exponential series in the reverse order: `E_{F * G} = E_G(E_F)`. No hypothesis on `F_1` or `G_1`
enters. -/
theorem IsMultiplicative.multiplicativeEGF_mul (hF : F.IsMultiplicative)
    (hG : G.IsMultiplicative) :
    (F * G).multiplicativeEGF = G.multiplicativeEGF.subst F.multiplicativeEGF := by
  obtain ⟨f, hf⟩ := isMultiplicative_iff.1 hF
  obtain ⟨g, hg⟩ := isMultiplicative_iff.1 hG
  -- Replace the values at `0` by `0`; they play no role in the sequences.
  set f₀ : ℕ → K := fun n ↦ if n = 0 then 0 else f n
  set g₀ : ℕ → K := fun n ↦ if n = 0 then 0 else g n
  have hf₀ : F.IsMultiplicativeWith f₀ :=
    hf.isMultiplicativeWith_iff.2 fun n hn ↦ (ite_eq_right hn).symm
  have hg₀ : G.IsMultiplicativeWith g₀ :=
    hg.isMultiplicativeWith_iff.2 fun n hn ↦ (ite_eq_right hn).symm
  -- The only partition of the empty set has no parts, and `g₀ 0 = 0`.
  have h₀ : ∑ π : Finpartition (univ : Finset (Fin 0)), g₀ #π.parts * ∏ B ∈ π.parts, f₀ #B = 0 :=
    sum_eq_zero fun π _ ↦ by
      simp [g₀, (Finpartition.parts_eq_empty_iff (P := π)).2 univ_eq_empty]
  rw [(hf₀.mul hg₀).multiplicativeEGF_eq_egf h₀, hf₀.multiplicativeEGF_eq_egf (ite_eq_left rfl),
    hg₀.multiplicativeEGF_eq_egf (ite_eq_left rfl)]
  exact egf_sum_finpartition_eq_subst g₀ f₀ (ite_eq_left rfl)

variable (K) in
/-- **Theorem 5.1.11 as an isomorphism of monoids.** Over a `ℚ`-algebra, `F ↦ E_F` is an
isomorphism from the monoid of multiplicative sequences onto the opposite of the monoid of power
series with constant coefficient `0` under composition. -/
noncomputable def multiplicativeEGFEquiv :
    multiplicativeSubmonoid K ≃* (FormalSubstitution K)ᵐᵒᵖ :=
  MulEquiv.ofBijective
    (show multiplicativeSubmonoid K →* (FormalSubstitution K)ᵐᵒᵖ from
      { toFun F := .op ⟨(F : PartitionIncidence K).multiplicativeEGF,
          constantCoeff_multiplicativeEGF _⟩
        map_one' := MulOpposite.unop_injective <| FormalSubstitution.ext multiplicativeEGF_one
        map_mul' F G := MulOpposite.unop_injective <| FormalSubstitution.ext <|
          IsMultiplicative.multiplicativeEGF_mul (mem_multiplicativeSubmonoid.1 F.property)
            (mem_multiplicativeSubmonoid.1 G.property) })
    ⟨fun F G h ↦ Subtype.ext <| IsMultiplicative.eq_of_multiplicativeEGF_eq
        (mem_multiplicativeSubmonoid.1 F.property) (mem_multiplicativeSubmonoid.1 G.property) <|
        congrArg (fun φ : (FormalSubstitution K)ᵐᵒᵖ ↦ φ.unop.toPowerSeries) h,
      fun φ ↦
        let ⟨F, hF, hFφ⟩ :=
          exists_isMultiplicative_multiplicativeEGF_eq φ.unop.constantCoeff_toPowerSeries
        ⟨⟨F, mem_multiplicativeSubmonoid.2 hF⟩,
          MulOpposite.unop_injective <| FormalSubstitution.ext hFφ⟩⟩

@[simp]
theorem toPowerSeries_unop_multiplicativeEGFEquiv (F : multiplicativeSubmonoid K) :
    (multiplicativeEGFEquiv K F).unop.toPowerSeries =
      (F : PartitionIncidence K).multiplicativeEGF :=
  (rfl)

@[simp]
theorem multiplicativeEGF_multiplicativeEGFEquiv_symm (φ : (FormalSubstitution K)ᵐᵒᵖ) :
    (((multiplicativeEGFEquiv K).symm φ : multiplicativeSubmonoid K) :
      PartitionIncidence K).multiplicativeEGF = φ.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_multiplicativeEGFEquiv, MulEquiv.apply_symm_apply]

variable (K) in
/-- **The group law.** Over a `ℚ`-algebra, `F ↦ E_F` restricts to an isomorphism from the group of
units of the monoid of multiplicative sequences, the sequences with `F_1(⊥, ⊤)` invertible, onto the
opposite of the group of formal coordinates, the power series with constant coefficient `0` and
invertible linear coefficient. -/
noncomputable def unitsMultiplicativeEGFEquiv :
    (multiplicativeSubmonoid K)ˣ ≃* (FormalCoordinate K)ᵐᵒᵖ :=
  (Units.mapEquiv (multiplicativeEGFEquiv K)).trans <|
    Units.opEquiv.trans (MulEquiv.op FormalCoordinate.equivUnitsFormalSubstitution.symm)

@[simp]
theorem toPowerSeries_unop_unitsMultiplicativeEGFEquiv (u : (multiplicativeSubmonoid K)ˣ) :
    (unitsMultiplicativeEGFEquiv K u).unop.toPowerSeries =
      ((u : multiplicativeSubmonoid K) : PartitionIncidence K).multiplicativeEGF := by
  simp [unitsMultiplicativeEGFEquiv]

@[simp]
theorem multiplicativeEGF_unitsMultiplicativeEGFEquiv_symm (u : (FormalCoordinate K)ᵐᵒᵖ) :
    ((((unitsMultiplicativeEGFEquiv K).symm u : (multiplicativeSubmonoid K)ˣ) :
      multiplicativeSubmonoid K) : PartitionIncidence K).multiplicativeEGF =
      u.unop.toPowerSeries := by
  rw [← toPowerSeries_unop_unitsMultiplicativeEGFEquiv, MulEquiv.apply_symm_apply]

/-- The exponential series of the zeta functions is `exp X - 1`. -/
@[simp]
theorem multiplicativeEGF_zeta :
    multiplicativeEGF (fun _ ↦ IncidenceAlgebra.zeta K : PartitionIncidence K) = exp K - 1 := by
  rw [isMultiplicativeWith_zeta.multiplicativeEGF_eq]
  ext n
  rw [coeff_egf, map_sub, coeff_exp, coeff_one]
  split_ifs with hn
  · simp [hn]
  · rw [Pi.one_apply, mul_one, sub_zero]

/-- The exponential series of the Möbius functions is `log (1 + X)`, the compositional inverse of
the exponential series `exp X - 1` of the zeta functions. -/
@[simp]
theorem multiplicativeEGF_mu :
    multiplicativeEGF (fun _ ↦ IncidenceAlgebra.mu K : PartitionIncidence K) = log K := by
  -- Both `E_μ` and `log (1 + X)` are left inverses of the unit `exp X - 1` under composition.
  let μ : PartitionIncidence K := fun _ ↦ IncidenceAlgebra.mu K
  let e : FormalSubstitution K := ⟨exp K - 1, by simp⟩
  have he : IsUnit e := e.isUnit_iff.2 (by simp [e])
  have hζμ : (fun _ ↦ IncidenceAlgebra.zeta K) * μ = 1 :=
    funext fun _ ↦ IncidenceAlgebra.zeta_mul_mu
  have hμ : μ.multiplicativeEGF.subst (exp K - 1) = X := by
    rw [← multiplicativeEGF_zeta,
      ← isMultiplicativeWith_zeta.isMultiplicative.multiplicativeEGF_mul isMultiplicative_mu, hζμ,
      multiplicativeEGF_one]
  have hcancel : (⟨μ.multiplicativeEGF, constantCoeff_multiplicativeEGF μ⟩ : FormalSubstitution K) *
      e = ⟨log K, constantCoeff_log⟩ * e :=
    FormalSubstitution.ext (hμ.trans (subst_log_exp_sub_one K).symm)
  exact congrArg FormalSubstitution.toPowerSeries (he.mul_right_cancel hcancel)

end CommRing

end PartitionIncidence

namespace Finpartition

/-- **The Möbius function of the partition lattice.** On the lattice of set partitions of a finite
set `s`, the Möbius function takes the value `μ(⊥, ⊤) = (-1) ^ (#s - 1) (#s - 1)!`. For `s = ∅`
both sides are `1`. This is the value `Setoid.mu_bot_top` for the lattice of equivalence relations,
transported along `Finpartition.equivSetoidCoe`. For `s = univ : Finset (Fin n)` it is `n!` times
the coefficient of `Xⁿ` in `E_μ = log (1 + X)`, `TauCeti.PartitionIncidence.multiplicativeEGF_mu`
(for `n ≥ 1`). -/
theorem mu_bot_top {α R : Type*} [DecidableEq α] [Ring R] (s : Finset α) :
    IncidenceAlgebra.mu R (⊥ : Finpartition s) ⊤ = (-1) ^ (#s - 1) * (#s - 1)! := by
  classical
  let _ := Fintype.ofFinite (Setoid s)
  let _ : LocallyFiniteOrder (Setoid s) := .ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [← (Finpartition.equivSetoidCoe s).mu_map, map_bot, map_top, Setoid.mu_bot_top,
    Nat.card_eq_finsetCard]

/-- **The Möbius function of `Π_n`.** On the lattice of set partitions of `Fin n`, the Möbius
function takes the value `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`. -/
theorem mu_bot_top_fin {R : Type*} [Ring R] (n : ℕ) :
    IncidenceAlgebra.mu R (⊥ : Finpartition (univ : Finset (Fin n))) ⊤ =
      (-1) ^ (n - 1) * (n - 1)! := by
  rw [mu_bot_top, card_univ, Fintype.card_fin]

end Finpartition

end TauCeti
