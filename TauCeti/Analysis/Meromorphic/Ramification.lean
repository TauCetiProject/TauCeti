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
import TauCeti.RingTheory.RootsOfUnity.PowFiber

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

/-- The dilation commutes with power substitution when the multipliers are compatible. -/
theorem pullbackPow_comp_rescale {q : 𝕜ˣ} (d : ℕ+) (p : 𝕜ˣ) (hp : p ^ (d : ℕ) = q) :
    (pullbackPow (𝕜 := 𝕜) d).toRingHom.comp (rescale q).toRingEquiv.toRingHom =
      (rescale p).toRingEquiv.toRingHom.comp (pullbackPow d).toRingHom := by
  subst q
  exact RingHom.ext fun x ↦ (rescale_pullbackPow p d x).symm

section Complete

variable [CompleteSpace 𝕜]

private theorem exists_laurentSeries_contract_mk {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0)
    (d : ℕ+) (r : Fin d) :
    ∃ g : meromorphicGerms 𝕜 0,
      laurentSeries 0 g = LaurentSeries.contract d (laurentSeries 0 (mk f hf.meromorphicAt)) r := by
  obtain ⟨p, hp⟩ := hf
  let c (n : ℕ) := p.coeff ((d : ℕ) * n + (r : ℕ))
  let s := FormalMultilinearSeries.ofScalars 𝕜 c
  have hs : p.radius ^ (d : ℕ) ≤ s.radius := by
    rw [← FormalMultilinearSeries.ofScalars_coeff p]
    exact FormalMultilinearSeries.radius_pow_le_radius_ofScalars_comp_mul_add p.coeff d r
  have hg :=
    (s.hasFPowerSeriesOnBall ((ENNReal.pow_pos hp.radius_pos _).trans_le hs)).hasFPowerSeriesAt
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
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]

/-- For degree `1`, viewing a base germ in the ramified coordinate returns the same germ. -/
theorem ringEquivGerm_one_algebraMap (f : meromorphicGerms 𝕜 0) :
    ringEquivGerm 𝕜 1 (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 1) f) = f := by
  simp only [ringEquivGerm_algebraMap, pullbackPow_one, AlgHom.id_apply]

/-- For degree `1`, embedding the underlying germ of a ramified element recovers it. -/
@[simp]
theorem algebraMap_ringEquivGerm_one (f : Ramified 𝕜 1) :
    algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 1) (ringEquivGerm 𝕜 1 f) = f :=
  (ringEquivGerm 𝕜 1).injective (ringEquivGerm_one_algebraMap 𝕜 _)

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

/-- The ramified coordinate `u` is nonzero. -/
@[simp]
theorem parameter_ne_zero : parameter 𝕜 d ≠ 0 := fun h ↦ by
  simpa [coordinate_ne_zero] using congrArg (ringEquivGerm 𝕜 d) h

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

/-- The zeroth basis coordinate of the unit element of the ramified field is one. -/
theorem basis_coord_zero_one : (basis 𝕜 d).coord 0 1 = 1 := by
  have h : basis 𝕜 d 0 = 1 := by simp
  rw [← h, Module.Basis.coord_apply, (basis 𝕜 d).repr_self, Finsupp.single_eq_same]

/-- The zeroth basis coordinate of `u ^ i * u ^ j` is `1` when `i + j = 0`,
`coordinate 0` when `i + j = d`, and `0` otherwise. -/
theorem basis_coord_zero_mul_basis (i j : Fin d) :
    (basis 𝕜 d).coord 0 (basis 𝕜 d i * basis 𝕜 d j) =
      if (i : ℕ) + (j : ℕ) = 0 then (1 : meromorphicGerms 𝕜 0)
      else if (i : ℕ) + (j : ℕ) = d then coordinate 0 else 0 := by
  have hj0 : ∀ k : Fin d, k ≠ 0 → (basis 𝕜 d).coord 0 (basis 𝕜 d k) = 0 := fun k hk ↦ by
    rw [Module.Basis.coord_apply, (basis 𝕜 d).repr_self, Finsupp.single_eq_of_ne hk.symm]
  rw [basis_apply, basis_apply, ← pow_add]
  by_cases h0 : (i : ℕ) + (j : ℕ) = 0
  · simp only [h0, pow_zero, basis_coord_zero_one, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases hr : (i : ℕ) + (j : ℕ) = d
    · simp only [hr, ↓reduceIte, parameter_pow, Algebra.algebraMap_eq_smul_one, map_smul,
        basis_coord_zero_one, smul_eq_mul, mul_one]
    · simp only [hr, ↓reduceIte]
      by_cases hlt : (i : ℕ) + (j : ℕ) < (d : ℕ)
      · rw [← basis_apply 𝕜 d ⟨_, hlt⟩]
        exact hj0 _ fun h ↦ h0 (congrArg Fin.val h)
      · have hsplit : (i : ℕ) + (j : ℕ) = (d : ℕ) + ((i : ℕ) + (j : ℕ) - d) := by omega
        rw [hsplit, pow_add,
          parameter_pow, ← Algebra.smul_def,
          ← basis_apply 𝕜 d ⟨(i : ℕ) + (j : ℕ) - d, by omega⟩, map_smul,
          hj0 _ fun h ↦ by simp only [Fin.ext_iff, Fin.val_zero] at h; omega, smul_zero]

private def dualPairing :
    Ramified 𝕜 d →ₗ[meromorphicGerms 𝕜 0] Module.Dual (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  (LinearMap.mul (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)).compr₂ ((basis 𝕜 d).coord 0)

private theorem dualPairing_injective : Function.Injective (dualPairing 𝕜 d) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    by_contra hx0
    -- Pairing a nonzero element with its inverse gives the zeroth coordinate of one.
    simpa only [dualPairing, LinearMap.compr₂_apply, LinearMap.mul_apply',
      mul_inv_cancel₀ hx0, basis_coord_zero_one, LinearMap.zero_apply,
      one_ne_zero] using LinearMap.congr_fun hx x⁻¹

/-- The ramified field is self-dual via the pairing that takes the zeroth basis coordinate
of a product. -/
def dualEquiv :
    Ramified 𝕜 d ≃ₗ[meromorphicGerms 𝕜 0] Module.Dual (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) :=
  (dualPairing 𝕜 d).linearEquivOfInjective (dualPairing_injective 𝕜 d)
    Subspace.dual_finrank_eq.symm

/-- The self-duality of the ramified field evaluates by taking the zeroth coordinate of a
product. -/
@[simp]
theorem dualEquiv_apply (x y : Ramified 𝕜 d) :
    dualEquiv 𝕜 d x y = (basis 𝕜 d).coord 0 (x * y) := by
  simp only [dualEquiv, LinearMap.linearEquivOfInjective_apply, dualPairing, LinearMap.compr₂_apply,
    LinearMap.mul_apply']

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

/-- The ramified shift by `p` multiplies the `a`-th power of the coordinate by `p ^ a`. -/
theorem rescale_parameter_zpow (p : 𝕜ˣ) (a : ℤ) :
    rescale 𝕜 d p (parameter 𝕜 d ^ a) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (algebraMap 𝕜 _ ((p : 𝕜) ^ a)) *
        parameter 𝕜 d ^ a := by
  simp only [map_zpow₀, rescale_parameter, mul_zpow]

/-- The ramified shift by `p` extends the base shift by `p ^ d`. -/
@[simp]
theorem rescale_algebraMap (p : 𝕜ˣ) (f : meromorphicGerms 𝕜 0) :
    rescale 𝕜 d p (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) f) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)
        (meromorphicGerms.rescale (p ^ (d : ℕ)) f) := by
  apply (ringEquivGerm 𝕜 d).injective
  simp

/-- As ring homomorphisms, `algebraMap` intertwines `meromorphicGerms.rescale q` and
`Ramified.rescale 𝕜 d p` whenever `p ^ d = q`. -/
theorem algebraMap_comp_rescale {q : 𝕜ˣ} (p : 𝕜ˣ) (hp : p ^ (d : ℕ) = q) :
    (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)).comp
        ((meromorphicGerms.rescale q).toRingEquiv :
          meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0) =
      ((rescale 𝕜 d p : Ramified 𝕜 d ≃+* Ramified 𝕜 d) :
          Ramified 𝕜 d →+* Ramified 𝕜 d).comp
        (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)) := by
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    rescale_algebraMap, hp]

/-- The ramified shift by `p` multiplies the `k`-th basis vector `u ^ k` by `p ^ k`. -/
theorem rescale_basis [CompleteSpace 𝕜] (p : 𝕜ˣ) (k : Fin d) :
    rescale 𝕜 d p (basis 𝕜 d k) =
      algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (algebraMap 𝕜 _ ((p : 𝕜) ^ (k : ℕ))) *
        basis 𝕜 d k := by
  simp only [basis_apply, map_pow, rescale_parameter, mul_pow]

/-- Rescaling the ramified coordinate by `p` rescales the `j`-th basis coordinate by `p ^ d`
and multiplies it by `p ^ j`. -/
theorem basis_coord_rescale [CompleteSpace 𝕜] (p : 𝕜ˣ) (w : Ramified 𝕜 d) (j : Fin d) :
    (basis 𝕜 d).coord j (rescale 𝕜 d p w) =
      (p : 𝕜) ^ (j : ℕ) • meromorphicGerms.rescale (p ^ (d : ℕ)) ((basis 𝕜 d).coord j w) := by
  let b := basis 𝕜 d
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum, map_sum]
  have hterm : ∀ k : Fin d, b.coord j (rescale 𝕜 d p (b.repr w k • b k)) =
      if k = j then (p : 𝕜) ^ (j : ℕ) • meromorphicGerms.rescale (p ^ (d : ℕ)) (b.repr w j)
      else 0 := fun k ↦ by
    rw [Algebra.smul_def, map_mul, rescale_algebraMap, rescale_basis, ← mul_assoc, ← map_mul,
      ← Algebra.smul_def, map_smul]
    by_cases hk : k = j
    · subst hk
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Algebra.smul_def, mul_comm]
    · rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hk),
        smul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  dsimp only [b] at hterm ⊢
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Module.Basis.coord_apply]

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

open Filter Topology in
variable {𝕜 d} in
/-- The deck transformation given by `η` sends the Laurent expansion of `f` to that of `g`
exactly when `f (η • z) = g z` on a punctured neighbourhood of zero. -/
theorem _root_.MeromorphicAt.kummer_toLaurentLevel_eq_iff {f g : 𝕜 → 𝕜}
    (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    (η : rootsOfUnity (d : ℕ) 𝕜) :
    LaurentSeries.Level.kummer 𝕜 d η (toLaurentLevel 𝕜 d (.ofGerm (mk f hf))) =
      toLaurentLevel 𝕜 d (.ofGerm (mk g hg)) ↔
        (fun z ↦ f (η • z)) =ᶠ[𝓝[≠] 0] g := by
  simp only [rootsOfUnity.smul_eq_mul]
  rw [← toLaurentLevel_kummer, (toLaurentLevel 𝕜 d).injective.eq_iff,
    ← (ringEquivGerm 𝕜 d).injective.eq_iff, ringEquivGerm_kummer, ringEquivGerm_ofGerm,
    ringEquivGerm_ofGerm, rescale_mk, mk_eq_mk_iff]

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
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap 𝕜 (meromorphicGerms 𝕜 0)).injective
  apply (algebraMap (meromorphicGerms 𝕜 0) (Ramified 𝕜 d)).injective
  exact mul_right_cancel₀ (parameter_ne_zero 𝕜 d) hp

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

/-- The `meromorphicGerms 𝕜 0`-algebra endomorphisms of `Ramified 𝕜 d` identify with the
`d`-th roots of unity, with inverse sending `η` to `kummer 𝕜 d η`. -/
def algHomEquivRootsOfUnity :
    (Ramified 𝕜 d →ₐ[meromorphicGerms 𝕜 0] Ramified 𝕜 d) ≃ rootsOfUnity (d : ℕ) 𝕜 :=
  (Normal.algHomEquivAut (meromorphicGerms 𝕜 0) (Ramified 𝕜 d) (Ramified 𝕜 d)).trans
    (galEquivRootsOfUnity 𝕜 d).toEquiv

/-- The inverse of `algHomEquivRootsOfUnity` sends a root of unity to its deck
transformation. -/
@[simp]
theorem algHomEquivRootsOfUnity_symm_apply (η : rootsOfUnity (d : ℕ) 𝕜) :
    (algHomEquivRootsOfUnity 𝕜 d).symm η = (kummer 𝕜 d η).toAlgHom := by
  ext x
  simp [algHomEquivRootsOfUnity]

/-- The endomorphism attached to `η` corresponds to `η` under `algHomEquivRootsOfUnity`. -/
@[simp]
theorem algHomEquivRootsOfUnity_kummer (η : rootsOfUnity (d : ℕ) 𝕜) :
    algHomEquivRootsOfUnity 𝕜 d (kummer 𝕜 d η).toAlgHom = η := by
  rw [← algHomEquivRootsOfUnity_symm_apply, Equiv.apply_symm_apply]

end Ramified

end TauCeti.meromorphicGerms
