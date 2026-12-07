/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.PowerSubstitution
public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.RingTheory.LaurentSeries.Level.Kummer
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Ramification of meromorphic germs

For the power substitution `z = u ^ d`, the Laurent coefficients of a meromorphic germ in `u`
split into `d` convergent Laurent series in `z`, one for each exponent class modulo `d`.
They are the coordinates in the basis `1, u, …, u ^ (d - 1)` of the ramified field.
When the coefficient field has `d` distinct `d`-th roots of unity, the extension is Galois,
with deck transformations given by these roots. Laurent expansion intertwines the analytic
and formal deck actions. Rescaling `u` by `p` extends the base rescaling by `p ^ d` and
commutes with the deck transformations.

This is the analytic counterpart of `TauCeti.LaurentSeries.Level`. The construction uses
the formal Laurent decomposition from `TauCeti.RingTheory.LaurentSeries.Ramified`.
For its use in difference modules, see van der Put and Reversat,
*Galois theory of q-difference equations*, §1.4.
-/

public noncomputable section

open HahnSeries
open scoped ENNReal NNReal

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Pullback by `z = u ^ d` intertwines rescaling by `p ^ d` on the base and by `p`
on the ramified field. -/
@[simp]
theorem rescale_pullbackPow (p : 𝕜ˣ) (d : ℕ+) (f : meromorphicGerms 𝕜 0) :
    rescale p (pullbackPow d f) = pullbackPow d (rescale (p ^ (d : ℕ)) f) := by
  apply laurentSeries_injective (a := 0)
  rw [laurentSeries_rescale, laurentSeries_pullbackPow, LaurentSeries.rescale_expand,
    laurentSeries_pullbackPow, laurentSeries_rescale]

section Complete

variable [CompleteSpace 𝕜]

private theorem exists_laurentSeries_contract_mk {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0)
    (d : ℕ+) (r : Fin d) :
    ∃ g : meromorphicGerms 𝕜 0,
      laurentSeries 0 g = LaurentSeries.contract d (laurentSeries 0 (mk f hf.meromorphicAt)) r := by
  obtain ⟨p, hp⟩ := hf
  let c (n : ℕ) := p.coeff ((d : ℕ) * n + (r : ℕ))
  let s := FormalMultilinearSeries.ofScalars 𝕜 c
  obtain ⟨ρ, hρpos, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hρ
  -- On radius ρ ^ d, the grouped coefficients satisfy the old bound divided by ρ ^ r.
  have hρ' : 0 < (ρ : ℝ) := by exact_mod_cast hρpos
  have hs : ((ρ ^ (d : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ s.radius := by
    refine s.le_radius_of_bound (C / (ρ : ℝ) ^ (r : ℕ)) fun n ↦ ?_
    have hn := hC ((d : ℕ) * n + (r : ℕ))
    rw [← FormalMultilinearSeries.ofScalars_coeff p, FormalMultilinearSeries.ofScalars_norm] at hn
    simp only [s, FormalMultilinearSeries.ofScalars_norm]
    rw [NNReal.coe_pow,
      le_div_iff₀ (pow_pos hρ' _), mul_assoc, ← pow_mul, ← pow_add]
    exact hn
  have hpos : (0 : ℝ≥0∞) < ((ρ ^ (d : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast pow_pos (by exact_mod_cast hρpos : 0 < ρ) (d : ℕ)
  have hg := (s.hasFPowerSeriesOnBall (hpos.trans_le hs)).hasFPowerSeriesAt
  refine ⟨mk s.sum hg.analyticAt.meromorphicAt, ?_⟩
  ext k
  rw [laurentSeries_mk_of_analyticAt hg.analyticAt, LaurentSeries.coeff_contract,
    laurentSeries_mk_of_analyticAt hp.analyticAt, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases k with k | k
  · have hi : (d : ℤ) * (k : ℤ) + r = (((d : ℕ) * k + (r : ℕ) : ℕ) : ℤ) := by norm_cast
    rw [Int.ofNat_eq_natCast, hi]
    simp only [not_lt.mpr (Int.natCast_nonneg _), ite_false, Int.natAbs_natCast,
      hg.coeff_taylorSeries, hp.coeff_taylorSeries, s, FormalMultilinearSeries.coeff_ofScalars, c]
  · have hr : (r : ℤ) < d := by exact_mod_cast r.isLt
    have hi : (d : ℤ) * Int.negSucc k + r < 0 := by
      rw [Int.negSucc_eq]
      nlinarith only [hr, mul_nonneg (by positivity : 0 ≤ (d : ℤ)) (Int.natCast_nonneg k)]
    simp [Int.negSucc_lt_zero, hi]

private theorem exists_laurentSeries_contract (d : ℕ+) (f : meromorphicGerms 𝕜 0)
    (r : Fin d) :
    ∃ g : meromorphicGerms 𝕜 0,
      laurentSeries 0 g = LaurentSeries.contract d (laurentSeries 0 f) r := by
  obtain ⟨N, h, hh, hf⟩ := exists_eq_inv_pow_mul f
  -- Clearing the pole shifts the residue class by N and the contracted exponent by m.
  let m := ((r : ℕ) + N) / (d : ℕ)
  let t : Fin d := ⟨((r : ℕ) + N) % (d : ℕ), Nat.mod_lt _ d.pos⟩
  have hdiv : (r : ℤ) + N = (d : ℤ) * (m : ℤ) + t := by
    exact_mod_cast (Nat.mod_add_div ((r : ℕ) + N) (d : ℕ)).symm.trans (add_comm _ _)
  obtain ⟨g, hg⟩ := exists_laurentSeries_contract_mk hh d t
  refine ⟨coordinate 0 ^ (-(m : ℤ)) * g, ?_⟩
  ext k
  have hidx : (d : ℤ) * (k + m) + t = (d : ℤ) * k + r + N := by
    linear_combination -hdiv
  simp [hg, laurentSeries_eq hh hf, laurentSeries_mk_of_analyticAt hh,
    coeff_single_mul, LaurentSeries.coeff_contract, hidx]

/-- The germ with Laurent coefficients `a_(d * k + r)`, indexed by `k`, where
`a` is the Laurent coefficient sequence of `f`. -/
def contract (d : ℕ+) (f : meromorphicGerms 𝕜 0) (r : Fin d) : meromorphicGerms 𝕜 0 :=
  (exists_laurentSeries_contract d f r).choose

/-- Laurent expansion identifies the analytic and formal congruence components. -/
@[simp]
theorem laurentSeries_contract (d : ℕ+) (f : meromorphicGerms 𝕜 0) (r : Fin d) :
    laurentSeries 0 (contract d f r) = LaurentSeries.contract d (laurentSeries 0 f) r :=
  (exists_laurentSeries_contract d f r).choose_spec

end Complete

/-- The field of germs in the ramified coordinate `u`, with base coordinate `z = u ^ d`.
The wrapper distinguishes the power pullback algebra structure from the identity one. -/
@[ext]
structure Ramified (𝕜 : Type*) [NontriviallyNormedField 𝕜] (d : ℕ+) where
  ofGerm ::
  /-- The germ in the ramified coordinate. -/
  toGerm : meromorphicGerms 𝕜 0

namespace Ramified

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (d : ℕ+)

private def equivGerm : Ramified 𝕜 d ≃ meromorphicGerms 𝕜 0 :=
  ⟨toGerm, ofGerm, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[no_expose]
instance : Field (Ramified 𝕜 d) := (equivGerm 𝕜 d).field

/-- View the ramified field in the coordinate `u`. -/
def ringEquivGerm : Ramified 𝕜 d ≃+* meromorphicGerms 𝕜 0 := (equivGerm 𝕜 d).ringEquiv

/-- The underlying germ of a ramified element is its image under `ringEquivGerm`. -/
@[simp]
theorem toGerm_eq_ringEquivGerm (f : Ramified 𝕜 d) :
    f.toGerm = ringEquivGerm 𝕜 d f := (rfl)

/-- Reading a wrapped germ in its ramified coordinate gives the original germ. -/
@[simp]
theorem ringEquivGerm_ofGerm (f : meromorphicGerms 𝕜 0) :
    ringEquivGerm 𝕜 d (.ofGerm f) = f := (rfl)

/-- Wrapping the underlying germ of a ramified element recovers it. -/
@[simp]
theorem ofGerm_ringEquivGerm (f : Ramified 𝕜 d) :
    ofGerm (ringEquivGerm 𝕜 d f) = f := (rfl)

/-- The inverse of `ringEquivGerm` wraps a germ in the ramified field. -/
@[simp]
theorem ringEquivGerm_symm_apply (f : meromorphicGerms 𝕜 0) :
    (ringEquivGerm 𝕜 d).symm f = .ofGerm f := (rfl)

instance : Algebra (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  ((ringEquivGerm 𝕜 d).symm.toRingHom.comp (pullbackPow d).toRingHom).toAlgebra

/-- The base-field map substitutes `u ^ d` for `z`. -/
@[simp]
theorem ringEquivGerm_algebraMap (f : meromorphicGerms 𝕜 0) :
    ringEquivGerm 𝕜 d (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) f) =
      pullbackPow d f := by
  simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgHom.coe_toRingHom,
    RingEquiv.apply_symm_apply]

/-- The coordinate `u` of the ramified field. -/
def parameter : Ramified 𝕜 d := (ringEquivGerm 𝕜 d).symm (coordinate 0)

/-- The ramified parameter represents the coordinate germ in `u`. -/
@[simp]
theorem ringEquivGerm_parameter :
    ringEquivGerm 𝕜 d (parameter 𝕜 d) = coordinate 0 := by
  simp [parameter]

/-- The `d`-th power of the ramified coordinate is the image of the base coordinate. -/
theorem parameter_pow :
    parameter 𝕜 d ^ (d : ℕ) = algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (coordinate 0) := by
  apply (ringEquivGerm 𝕜 d).injective
  simp

/-- Laurent expansion into the formal field in the same ramified coordinate. -/
def toLaurentLevel : Ramified 𝕜 d →+* LaurentSeries.Level 𝕜 d :=
  (LaurentSeries.Level.ringEquivLaurentSeries 𝕜 d).symm.toRingHom.comp
    ((meromorphicGerms.laurentSeries 0).toRingHom.comp (ringEquivGerm 𝕜 d).toRingHom)

/-- The underlying series of the ramified comparison is the Laurent expansion in `u`. -/
@[simp]
theorem ringEquivLaurentSeries_toLaurentLevel (f : Ramified 𝕜 d) :
    LaurentSeries.Level.ringEquivLaurentSeries 𝕜 d (toLaurentLevel 𝕜 d f) =
      meromorphicGerms.laurentSeries 0 (ringEquivGerm 𝕜 d f) := by
  simp [toLaurentLevel]

/-- Passing to Laurent expansions commutes with the two ramified coefficient-field embeddings. -/
@[simp]
theorem toLaurentLevel_algebraMap (f : meromorphicGerms 𝕜 0) :
    toLaurentLevel 𝕜 d (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) f) =
      algebraMap (_root_.LaurentSeries 𝕜) (LaurentSeries.Level 𝕜 d)
        (meromorphicGerms.laurentSeries 0 f) := by
  apply (LaurentSeries.Level.ringEquivLaurentSeries 𝕜 d).injective
  simp [laurentSeries_pullbackPow]

/-- Laurent expansion takes the analytic ramified coordinate to the formal one. -/
@[simp]
theorem toLaurentLevel_parameter :
    toLaurentLevel 𝕜 d (parameter 𝕜 d) = LaurentSeries.Level.parameter 𝕜 d := by
  apply (LaurentSeries.Level.ringEquivLaurentSeries 𝕜 d).injective
  simp

private def combination :
    (Fin d → meromorphicGerms 𝕜 0) →ₗ[meromorphicGerms 𝕜 0] Ramified 𝕜 d :=
  ∑ r : Fin d, (LinearMap.proj r).smulRight (parameter 𝕜 d ^ (r : ℕ))

private theorem combination_apply (g : Fin d → meromorphicGerms 𝕜 0) :
    combination 𝕜 d g = ∑ r : Fin d, g r • parameter 𝕜 d ^ (r : ℕ) := by
  simp [combination]

private theorem laurentSeries_combination (g : Fin d → meromorphicGerms 𝕜 0) :
    meromorphicGerms.laurentSeries 0 (ringEquivGerm 𝕜 d (combination 𝕜 d g)) =
      ∑ r : Fin d, single (r : ℤ) 1 * LaurentSeries.expand 𝕜 d
        (meromorphicGerms.laurentSeries 0 (g r)) := by
  rw [combination_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Algebra.smul_def, map_mul, map_pow, ringEquivGerm_algebraMap, ringEquivGerm_parameter,
    laurentSeries_pullbackPow, laurentSeries_coordinate, single_pow, mul_one, one_pow]
  exact mul_comm _ _

private theorem contract_combination (g : Fin d → meromorphicGerms 𝕜 0) (r : Fin d)
    [CompleteSpace 𝕜] :
    contract d (ringEquivGerm 𝕜 d (combination 𝕜 d g)) r = g r := by
  apply laurentSeries_injective (a := 0)
  rw [laurentSeries_contract, laurentSeries_combination]
  exact LaurentSeries.contract_eq_of_sum_eq d _ _ rfl r

section Complete

variable [CompleteSpace 𝕜]

private def combinationEquiv :
    (Fin d → meromorphicGerms 𝕜 0) ≃ₗ[meromorphicGerms 𝕜 0] Ramified 𝕜 d :=
  LinearEquiv.ofBijective (combination 𝕜 d) ⟨fun g h hgh ↦ funext fun r ↦ by
    rw [← contract_combination 𝕜 d g r, hgh, contract_combination],
    fun f ↦ by
      refine ⟨fun r ↦ contract d (ringEquivGerm 𝕜 d f) r, ?_⟩
      apply (ringEquivGerm 𝕜 d).injective
      apply laurentSeries_injective (a := 0)
      rw [laurentSeries_combination]
      simp only [laurentSeries_contract, LaurentSeries.sum_single_mul_expand_contract]⟩

private theorem combinationEquiv_apply (g : Fin d → meromorphicGerms 𝕜 0) :
    combinationEquiv 𝕜 d g = combination 𝕜 d g := (rfl)

/-- The basis obtained by grouping Laurent exponents by their residue class modulo `d`. -/
def basis : Module.Basis (Fin d) (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  Module.Basis.ofEquivFun (combinationEquiv 𝕜 d).symm

/-- The basis vectors are the powers `1, u, …, u ^ (d - 1)` of the ramified coordinate. -/
@[simp]
theorem basis_apply (r : Fin d) : basis 𝕜 d r = parameter 𝕜 d ^ (r : ℕ) := by
  simp only [basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm, combinationEquiv_apply,
    combination_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    simp [Pi.single_eq_of_ne hsr]
  · simp

/-- The power basis of the ramified field, generated by the coordinate `u`. -/
def powerBasis : PowerBasis (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) where
  gen := parameter 𝕜 d
  dim := d
  basis := basis 𝕜 d
  basis_eq_pow := basis_apply 𝕜 d

/-- The generator chosen for the power basis is the ramified coordinate. -/
@[simp]
theorem powerBasis_gen : (powerBasis 𝕜 d).gen = parameter 𝕜 d := (rfl)

/-- The power basis has `d` vectors. -/
@[simp]
theorem powerBasis_dim : (powerBasis 𝕜 d).dim = d := (rfl)

/-- The basis coordinates are the convergent germs obtained by grouping the Laurent coefficients
into their residue classes modulo `d`. -/
@[simp]
theorem basis_repr_apply (f : Ramified 𝕜 d) (r : Fin d) :
    (basis 𝕜 d).repr f r = contract d (ringEquivGerm 𝕜 d f) r := by
  rw [basis, Module.Basis.ofEquivFun_repr_apply]
  rw [← contract_combination 𝕜 d ((combinationEquiv 𝕜 d).symm f) r,
    ← combinationEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The analytic ramified extension has degree `d`. -/
@[simp]
theorem finrank : Module.finrank (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) = d :=
  (powerBasis 𝕜 d).finrank

instance : FiniteDimensional (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  Module.Finite.of_basis (basis 𝕜 d)

end Complete

/-- The shift on the ramified field induced by `u ↦ p * u` for a unit `p`. -/
def rescale : 𝕜ˣ →* RingAut (Ramified 𝕜 d) where
  toFun p := ((ringEquivGerm 𝕜 d).trans (meromorphicGerms.rescale p).toRingEquiv).trans
    (ringEquivGerm 𝕜 d).symm
  map_one' := by
    ext f : 1
    apply (ringEquivGerm 𝕜 d).injective
    simp
  map_mul' p q := by
    ext f : 1
    apply (ringEquivGerm 𝕜 d).injective
    simp

/-- In the coordinate `u`, the ramified shift is ordinary rescaling of germs. -/
@[simp]
theorem ringEquivGerm_rescale (p : 𝕜ˣ) (f : Ramified 𝕜 d) :
    ringEquivGerm 𝕜 d (rescale 𝕜 d p f) =
      meromorphicGerms.rescale p (ringEquivGerm 𝕜 d f) := by
  simp [rescale]

/-- The ramified shift multiplies the ramified coordinate by `p`. -/
@[simp]
theorem rescale_parameter (p : 𝕜ˣ) :
    rescale 𝕜 d p (parameter 𝕜 d) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (algebraMap 𝕜 _ (p : 𝕜)) *
        parameter 𝕜 d := by
  apply (ringEquivGerm 𝕜 d).injective
  simp

/-- The ramified shift by `p` extends the base shift by `p ^ d`. -/
@[simp]
theorem rescale_algebraMap (p : 𝕜ˣ) (f : meromorphicGerms 𝕜 0) :
    rescale 𝕜 d p (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) f) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)
        (meromorphicGerms.rescale (p ^ (d : ℕ)) f) := by
  apply (ringEquivGerm 𝕜 d).injective
  simp

/-- A `d`-th root of unity acts by rescaling the ramified coordinate and fixes the base field. -/
def kummer : rootsOfUnity (d : ℕ) 𝕜 →* Gal(Ramified 𝕜 d/meromorphicGerms 𝕜 0) where
  toFun η := AlgEquiv.ofCommutes (rescale 𝕜 d (η : 𝕜ˣ)) fun f ↦ by
    rw [rescale_algebraMap, (mem_rootsOfUnity _ _).mp η.prop, map_one, AlgEquiv.one_apply]
  map_one' := by
    ext f : 1
    simp [AlgEquiv.ofCommutes_apply]
  map_mul' η ζ := by
    ext f : 1
    simp [AlgEquiv.ofCommutes_apply]

/-- The underlying field automorphism of a deck transformation is the corresponding shift. -/
@[simp]
theorem kummer_toRingEquiv (η : rootsOfUnity (d : ℕ) 𝕜) :
    (kummer 𝕜 d η).toRingEquiv = rescale 𝕜 d (η : 𝕜ˣ) := (rfl)

/-- In the coordinate `u`, the deck transformation is pullback by multiplication by `η`. -/
@[simp]
theorem ringEquivGerm_kummer (η : rootsOfUnity (d : ℕ) 𝕜) (f : Ramified 𝕜 d) :
    ringEquivGerm 𝕜 d (kummer 𝕜 d η f) =
      meromorphicGerms.rescale (η : 𝕜ˣ) (ringEquivGerm 𝕜 d f) := by
  simpa only [AlgEquiv.coe_toRingEquiv, ← kummer_toRingEquiv] using
    (ringEquivGerm_rescale 𝕜 d (η : 𝕜ˣ) f)

/-- The deck transformation attached to `η` multiplies the ramified coordinate by `η`. -/
@[simp]
theorem kummer_parameter (η : rootsOfUnity (d : ℕ) 𝕜) :
    kummer 𝕜 d η (parameter 𝕜 d) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (algebraMap 𝕜 _ ((η : 𝕜ˣ) : 𝕜)) *
        parameter 𝕜 d :=
  rescale_parameter 𝕜 d (η : 𝕜ˣ)

/-- Laurent expansion intertwines the analytic and formal deck transformations. -/
@[simp]
theorem toLaurentLevel_kummer (η : rootsOfUnity (d : ℕ) 𝕜) (f : Ramified 𝕜 d) :
    toLaurentLevel 𝕜 d (kummer 𝕜 d η f) =
      LaurentSeries.Level.kummer 𝕜 d η (toLaurentLevel 𝕜 d f) := by
  apply (LaurentSeries.Level.ringEquivLaurentSeries 𝕜 d).injective
  simp

/-- The deck transformations commute with the ramified shift, for any choice of its parameter. -/
theorem commute_rescale_kummer (p : 𝕜ˣ) (η : rootsOfUnity (d : ℕ) 𝕜) :
    Commute (rescale 𝕜 d p) ((kummer 𝕜 d η).toRingEquiv) := by
  rw [kummer_toRingEquiv]
  exact (Commute.all p (η : 𝕜ˣ)).map (rescale 𝕜 d)

/-- Different roots of unity induce different deck transformations. -/
theorem kummer_injective : Function.Injective (kummer 𝕜 d) := by
  intro η ζ he
  have hp := DFunLike.congr_fun he (parameter 𝕜 d)
  rw [kummer_parameter, kummer_parameter] at hp
  have hu : parameter 𝕜 d ≠ 0 := fun h ↦ by
    simpa [coordinate_ne_zero] using congrArg (ringEquivGerm 𝕜 d) h
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap 𝕜 (meromorphicGerms 𝕜 0)).injective
  apply (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)).injective
  exact mul_right_cancel₀ hu hp

variable [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (d : ℕ)]

private theorem card_gal :
    Nat.card Gal(Ramified 𝕜 d/meromorphicGerms 𝕜 0) = d := by
  have : NeZero (d : ℕ) := ⟨d.ne_zero⟩
  apply le_antisymm
  · rw [← finrank 𝕜 d, Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [← HasEnoughRootsOfUnity.natCard_rootsOfUnity 𝕜 (d : ℕ)]
    exact Nat.card_le_card_of_injective _ (kummer_injective 𝕜 d)

/-- With enough `d`-th roots of unity, the meromorphic-germ extension is Galois. -/
instance : IsGalois (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  IsGalois.of_card_aut_eq_finrank _ _ ((card_gal 𝕜 d).trans (finrank 𝕜 d).symm)

/-- The Galois group of the ramified extension identifies with the `d`-th roots of unity. -/
def galEquivRootsOfUnity :
    Gal(Ramified 𝕜 d/meromorphicGerms 𝕜 0) ≃* rootsOfUnity (d : ℕ) 𝕜 :=
  haveI : NeZero (d : ℕ) := ⟨d.ne_zero⟩
  letI : Fintype (rootsOfUnity (d : ℕ) 𝕜) := Fintype.ofFinite _
  (MulEquiv.ofBijective (kummer 𝕜 d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨kummer_injective 𝕜 d, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        HasEnoughRootsOfUnity.natCard_rootsOfUnity, card_gal]⟩)).symm

/-- The inverse Galois identification sends a root of unity to its deck transformation. -/
@[simp]
theorem galEquivRootsOfUnity_symm_apply (η : rootsOfUnity (d : ℕ) 𝕜) :
    (galEquivRootsOfUnity 𝕜 d).symm η = kummer 𝕜 d η := (rfl)

/-- The Galois identification sends the deck transformation attached to `η` back to `η`. -/
@[simp]
theorem galEquivRootsOfUnity_kummer (η : rootsOfUnity (d : ℕ) 𝕜) :
    galEquivRootsOfUnity 𝕜 d (kummer 𝕜 d η) = η := by
  rw [← galEquivRootsOfUnity_symm_apply, MulEquiv.apply_symm_apply]

end Ramified

end TauCeti.meromorphicGerms
