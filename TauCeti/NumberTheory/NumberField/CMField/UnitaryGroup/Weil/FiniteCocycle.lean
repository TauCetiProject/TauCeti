/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
import TauCeti.Algebra.Module.Lattice
import TauCeti.Analysis.HeisenbergModel.WeilOperators
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Group.Coset.Average
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.NumberField.CMField.FiniteAdeleGaussSum
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Generation
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The finite cocycle is a Gauss sum and is trivial

Let `E` be a CM field with Weil data, `ψ₀` the character of `𝔸_f` for which `Ô` is self-dual,
`c₀ = (1 − j⁻¹)/2`, `β_f` the finite Heisenberg datum, `e_f` the finite vacuum and `λ` the Haar
measure on `𝔸_fⁿ`. For `g`, `s ∈ G_f` the finite cocycle of the multiplier `Δ_f` is
`Δ_f(g) Δ_f(s) Δ_f((gs)⁻¹)` times `I = ∫∫ e_f(s x) e_f(g s y) β_f(x, y) e_f(x + y) dλ(x) dλ(y)`.
The integrand of `I` is `ψ₀(conj c₀ · y* x)` on the compact `Ô`-module `M` of the `(x, y)` with
`x + y`, `s x`, `g s y ∈ Ôⁿ`, so `I` is a volume times a Gauss sum over `M / (M ∩ (Ôⁿ × Ôⁿ))`.

`G_f` keeps `β_f` and `λ`, so the restriction of `Δ_f` to `G_f` is a multiplier
`TauCeti.WeilData.unitaryFinMultiplier` for the action of `G_f` on `𝔸_fⁿ`, whose cocycle on `e_f`
is `c_f`. It is `1` when `s ∈ K₀`, as the Gauss sum then has one term; it has modulus one, as the
Weil operators of `G_f` are isometries; and it is trivial once `c_f(·, s) = 1` for the `s`
supported on each pair `{w, w.conjPlace}` of places, as these and `K₀` generate `G_f`.

If `E` contains a primitive fourth and a primitive seventh root of unity, then `c_f = 1`. For `s`
supported on `{w, conj w}` and `g = a b` with `a` supported on `{w, conj w}` and `b` off it, the
Gauss sum identity reads `c_f(g, s) Δ_f(s⁻¹) Δ_f(a s) = (Σ_q ψ₀(γ(q))) Δ_f(a)`, with `Q` living
at `conj w` once `s⁻¹` is integral at `w`, which can be arranged at a split place by multiplying
`s` by an element of `GL_n(E_w)` embedded in `G_f`
(`TauCeti.finiteAdelicUnitaryGroup.supportedOn_pair_le_of_forall_proj_inv_mem`). At a place with
`conj w ≠ w` every term of the sum is `1` and `Δ_f(a) / Δ_f(a s) / Δ_f(s⁻¹) ≥ 0`; at a place
with `conj w = w` the residue field has `r²` elements with `r ≡ 3 (mod 4)` and the multipliers
are powers of `-r`. In both cases the sign lemmas of
`TauCeti/NumberTheory/NumberField/CMField/FiniteAdeleGaussSum.lean` give `c_f(g, s) = 1`.

## Main results

* `TauCeti.WeilData.mem_map_piIntegralAdeles_iff_selfDualAddChar`: for `g ∈ G_f`, the unitary
  translate `g Ôⁿ` is self-dual under `TauCeti.WeilData.selfDualAddChar`.
* `TauCeti.WeilData.exists_integral_finiteVacuum_eq_smul_sum`: the double integral is a volume
  times a Gauss sum.
* `TauCeti.WeilData.unitaryFinMultiplier`: `Δ_f` as a multiplier of `G_f`.
* `TauCeti.WeilData.exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul`: the cocycle is a Gauss
  sum after multipliers.
* `TauCeti.WeilData.unitaryFinMultiplier_cocycle_eq_one_of_mem`,
  `TauCeti.WeilData.norm_unitaryFinMultiplier_cocycle`: `c_f(g, s) = 1` for `s ∈ K₀`, and
  `|c_f(g, s)| = 1`.
* `TauCeti.WeilData.exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul_cut`: the same identity with
  `g` replaced by its cut along a conjugation-stable set supporting `s`.
* `TauCeti.WeilData.unitaryFinMultiplier_cocycle_eq_one`: `c_f(g, s) = 1` for all `g`, `s ∈ G_f`
  when `E` contains a primitive fourth and a primitive seventh root of unity.

## Attribution

Follows `New.stdLattice.cocycleIntegrand_eq`, `New.stdLattice.selfDualAddChar_traceOne_dot_congr`,
`New.stdLattice.exists_gauss_sum_finProjAction`, `New.stdLattice.finProjAction`,
`New.stdLattice.finProjAction_cocycle_eq_one_of_mem`, `New.stdLattice.norm_cocycle_eq_one` and the
first step of `New.stdLattice.mem_cocycleRadical` in `grh/src/Lib/Weil/Construction/
FiniteCocycle.lean` of grh-lean at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).

`exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul_cut` and
`unitaryFinMultiplier_cocycle_eq_one` are ported from `New.stdLattice.mem_cocycleRadical` and
`New.finAction` in `src/Lib/Weil/Construction/FiniteCocycle.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean). There the roots of unity come
from a primitive `5040`-th root of unity assumed of `E`; here they are hypotheses.

`mem_map_piIntegralAdeles_iff_selfDualAddChar` is adapted from
`New.Seesaw.mem_map_stdLattice_iff_selfDualAddChar` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

universe u v

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type v} [Fintype n] [DecidableEq n]

local notation3 "Ô" => integralAdeles (𝓞 E) E
local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-- An element of `G_f` keeps the hermitian pairing `y* x`. -/
private theorem star_unitary_smul_dotProduct (h : finiteAdelicUnitaryGroup E n)
    (a b : n → 𝔸ᶠ[E]) : star (h • a) ⬝ᵥ (h • b) = star a ⬝ᵥ b :=
  star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp h.property) a b

/-- The finite adelic unitary group keeps the semicharacter: `semi(h z) = semi(z)`. -/
@[simp↓]
theorem semichar_unitary_smul (h : finiteAdelicUnitaryGroup E n) (z : n → 𝔸ᶠ[E]) :
    W.semichar (h • z) = W.semichar z := by
  simpa only [semichar_apply, dotProduct, Pi.star_apply] using
    congrArg (W.selfDualAddChar <| algebraMap E _ (W.traceOne / 2) * ·)
      (star_unitary_smul_dotProduct h z z)

/-- **Unimodularity of unitary translates of `Ôⁿ`**: for `g ∈ G_f`, the lattice `g Ôⁿ` is its own
dual under `TauCeti.WeilData.selfDualAddChar`. -/
theorem mem_map_piIntegralAdeles_iff_selfDualAddChar (g : finiteAdelicUnitaryGroup E n)
    {w : n → 𝔸ᶠ[E]} :
    w ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔
      ∀ x ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g),
        W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸ᶠ[E], g • v = w := MulAction.surjective g w
  have hsymm (a b : n → 𝔸ᶠ[E]) :
      W.selfDualAddChar (star a ⬝ᵥ b) = 1 ↔ W.selfDualAddChar (star b ⬝ᵥ a) = 1 := by
    rw [← star_star b, star_dotProduct_star, W.selfDualAddChar_star, AddChar.map_neg_eq_inv,
      inv_eq_one, star_star]
  have hmem : g • v ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔ v ∈ Ôⁿ :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [hmem, ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff]
  constructor
  · rintro hv _ ⟨y, hy, rfl⟩
    rw [DistribSMul.toAddMonoidHom_apply, star_unitary_smul_dotProduct, hsymm]
    exact hv y hy
  · intro hv y hy
    rw [← hsymm, ← star_unitary_smul_dotProduct g y v]
    exact hv (g • y) ⟨y, hy, rfl⟩

/-- The `Ô`-module `M` of the pairs `(x, y)` with `x + y`, `s x` and `g s y` in `Ôⁿ`. -/
private def cocyclePairs (g s : finiteAdelicUnitaryGroup E n) :
    Submodule Ô ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])) where
  carrier := {p | p.1 + p.2 ∈ Ôⁿ ∧ s • p.1 ∈ Ôⁿ ∧ (g * s) • p.2 ∈ Ôⁿ}
  add_mem' hp hq := ⟨by simpa [add_add_add_comm] using add_mem hp.1 hq.1,
    by simpa [smul_add] using add_mem hp.2.1 hq.2.1,
    by simpa [smul_add] using add_mem hp.2.2 hq.2.2⟩
  zero_mem' := by simp
  smul_mem' t p hp := by
    have ht {x : n → 𝔸ᶠ[E]} (hx : x ∈ Ôⁿ) : t • x ∈ Ôⁿ :=
      mem_piIntegralAdeles.mpr fun i ↦ mul_mem t.property (mem_piIntegralAdeles.mp hx i)
    have hs (h : finiteAdelicUnitaryGroup E n) (x : n → 𝔸ᶠ[E]) : h • (t • x) = t • (h • x) := by
      simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]
    exact ⟨smul_add t p.1 p.2 ▸ ht hp.1, (hs s p.1).symm ▸ ht hp.2.1,
      (hs (g * s) p.2).symm ▸ ht hp.2.2⟩

/-- `M` is the set of the pairs `(x, y)` with `x + y`, `s x` and `g s y` in `Ôⁿ`. -/
private theorem coe_cocyclePairs (g s : finiteAdelicUnitaryGroup E n) :
    (cocyclePairs g s : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) =
      {p | p.1 + p.2 ∈ Ôⁿ ∧ s • p.1 ∈ Ôⁿ ∧ (g * s) • p.2 ∈ Ôⁿ} :=
  rfl

/-- **The integrand of the finite cocycle** is `ψ₀(conj c₀ · y* x)` on `M` and `0` off it. -/
theorem finiteVacuum_mul_finiteVacuum_mul_finiteDatum_mul_finiteVacuum
    (g s : finiteAdelicUnitaryGroup E n) (x y : n → 𝔸ᶠ[E]) :
    W.finiteVacuum n (s • x) * W.finiteVacuum n ((g * s) • y) * W.finiteDatum n x y *
        W.finiteVacuum n (x + y) = Set.indicator {p | p.1 + p.2 ∈ Ôⁿ ∧ s • p.1 ∈ Ôⁿ ∧
          (g * s) • p.2 ∈ Ôⁿ} (fun p ↦ (W.selfDualAddChar
            (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p.2 ⬝ᵥ p.1)) : ℂ)) (x, y) := by
  classical
  rw [Set.indicator_apply]
  split_ifs with h
  · obtain ⟨hxy, hx, hy⟩ := h
    rw [W.finiteVacuum_of_mem hx, W.finiteVacuum_of_mem hy, W.finiteVacuum_of_mem hxy,
      semichar_unitary_smul, semichar_unitary_smul,
      semichar_mul_semichar_mul_finiteDatum_mul_semichar, ← Circle.coe_pow,
      W.semichar_sq_of_forall_mem (mem_piIntegralAdeles.mp hxy), Circle.coe_one, one_mul]
  · simp only [Set.mem_ofPred_eq, not_and_or] at h
    rcases h with h | h | h <;> simp [W.finiteVacuum_of_notMem h]

/-- Pairs of `M` that differ by an element of `Ôⁿ × Ôⁿ` have the same `ψ₀(conj c₀ · y* x)`. -/
private theorem selfDualAddChar_eq_of_sub_mem {g s : finiteAdelicUnitaryGroup E n}
    {p p' : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])} (hp : p ∈ cocyclePairs g s) (hp' : p' ∈ cocyclePairs g s)
    (hd₁ : (p' - p).1 ∈ Ôⁿ) (hd₂ : (p' - p).2 ∈ Ôⁿ) :
    W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p'.2 ⬝ᵥ p'.1)) =
      W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p.2 ⬝ᵥ p.1)) := by
  have hdot {a b : n → 𝔸ᶠ[E]} (ha : a ∈ Ôⁿ) (hb : b ∈ Ôⁿ) : star a ⬝ᵥ b ∈ Ô := by
    rw [mem_piIntegralAdeles] at ha hb
    exact TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.mpr ha) hb
  have hB : star p'.1 ⬝ᵥ (p'.1 - p.1) ∈ Ô := by
    rw [← star_unitary_smul_dotProduct s, smul_sub]
    exact hdot hp'.2.1 (sub_mem hp'.2.1 hp.2.1)
  have hD : star (p'.2 - p.2) ⬝ᵥ p.2 ∈ Ô := by
    rw [← star_unitary_smul_dotProduct (g * s), smul_sub]
    exact hdot (sub_mem hp'.2.2 hp.2.2) hp.2.2
  have hdiff : star p'.2 ⬝ᵥ p'.1 = star p.2 ⬝ᵥ p.1 +
      ((star (p'.1 + p'.2) ⬝ᵥ (p' - p).1 - star p'.1 ⬝ᵥ (p'.1 - p.1)) +
        (star (p' - p).2 ⬝ᵥ (p.1 + p.2) - star (p'.2 - p.2) ⬝ᵥ p.2)) := by
    simp only [Prod.fst_sub, Prod.snd_sub, star_add, star_sub, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub]
    ring
  rw [hdiff, mul_add, AddChar.map_add_eq_mul, W.selfDualAddChar_eq_one_of_mem (mul_mem
    (by simpa [algebraMap_star_comm] using W.algebraMap_traceOne_mem_integralAdeles)
    (add_mem (sub_mem (hdot hp'.1 hd₁) hB) (sub_mem (hdot hd₂ hp.1) hD))), mul_one]

/-- The module `M` of the pairs `(x, y)` with `x + y`, `s x` and `g s y` in `Ôⁿ` is compact. -/
private theorem isCompact_cocyclePairs (g s : finiteAdelicUnitaryGroup E n) :
    IsCompact (cocyclePairs g s : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) := by
  have hP : IsCompact (Ôⁿ : Set (n → 𝔸ᶠ[E])) :=
    coe_piIntegralAdeles (𝓞 E) E n ▸ isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  have hpre (h : finiteAdelicUnitaryGroup E n) : IsCompact {x : n → 𝔸ᶠ[E] | h • x ∈ Ôⁿ} := by
    rw [show {x | h • x ∈ Ôⁿ} = (h⁻¹ • ·) '' Ôⁿ from
      (Set.preimage_smul h _).trans Set.image_smul.symm]
    exact hP.image (by simp only [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec]; fun_prop)
  have he : (cocyclePairs g s : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) =
      ({x | s • x ∈ Ôⁿ} ×ˢ {y | (g * s) • y ∈ Ôⁿ}) ∩ {p | p.1 + p.2 ∈ Ôⁿ} :=
    Set.ext fun _ ↦ ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₂, h₃⟩, h₁⟩, fun ⟨⟨h₂, h₃⟩, h₁⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
  exact he ▸ ((hpre s).prod (hpre (g * s))).inter_right
    ((AddSubgroup.isClosed_of_isOpen _ (isOpen_piIntegralAdeles _ _ _)).preimage continuous_add)

omit [DecidableEq n] in
/-- The pairing `conj c₀ · y* x` is hermitian: scaling by `t ∈ Ô` multiplies it by `conj t · t`. -/
private theorem pairing_smul (t : Ô) (p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])) :
    algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star (t • p).2 ⬝ᵥ (t • p).1) =
      star (t : 𝔸ᶠ[E]) * t * (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p.2 ⬝ᵥ p.1)) := by
  simp only [Prod.smul_fst, Prod.smul_snd, Subalgebra.smul_def, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- If `t s⁻¹` is integral, then `t` carries `M` into `Ôⁿ × Ôⁿ`. -/
private theorem smul_mem_prod_of_mem_cocyclePairs {g s : finiteAdelicUnitaryGroup E n} {t : Ô}
    {p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])} (hp : p ∈ cocyclePairs g s)
    (ht : ∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ Ô) :
    t • p ∈ (Ôⁿ : Set (n → 𝔸ᶠ[E])) ×ˢ Ôⁿ := by
  have he : t • p.1 = ((t : 𝔸ᶠ[E]) •
      (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) *ᵥ (s • p.1) := by
    rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, smul_mulVec, mulVec_mulVec,
      Units.inv_mul, one_mulVec, Subalgebra.smul_def]
  have h₁ : t • p.1 ∈ Ôⁿ := he ▸ mem_piIntegralAdeles.mpr (Matrix.mulVec_apply_mem
    (fun i j ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using ht i j)
    (mem_piIntegralAdeles.mp hp.2.1))
  exact ⟨h₁, by simpa [smul_add] using sub_mem ((cocyclePairs g s).smul_mem t hp).1 h₁⟩

/-- `M ⧸ (K ∩ M)`, as a quotient of additive groups, is finite for an open submodule `K`, as `M`
is compact. -/
private theorem finite_addSubgroup_quotient_inf_cocyclePairs (g s : finiteAdelicUnitaryGroup E n)
    {K : Submodule Ô ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))}
    (hK : IsOpen (K : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])))) :
    Finite ((cocyclePairs g s).toAddSubgroup ⧸
      (K ⊓ cocyclePairs g s).toAddSubgroup.addSubgroupOf (cocyclePairs g s).toAddSubgroup) :=
  @AddSubgroup.finite_quotient_of_finiteIndex _ _ _ ⟨(AddSubgroup.inf_relIndex_right
    K.toAddSubgroup _).trans_ne
      (AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hK (isCompact_cocyclePairs g s))⟩

/-- The `Ô`-module `M ⧸ (K ∩ M)` is finite for an open submodule `K`, as `M` is compact. -/
private theorem finite_quotient_inf_cocyclePairs (g s : finiteAdelicUnitaryGroup E n)
    {K : Submodule Ô ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))}
    (hK : IsOpen (K : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])))) :
    Finite (cocyclePairs g s ⧸ (K ⊓ cocyclePairs g s).submoduleOf (cocyclePairs g s)) := by
  have := finite_addSubgroup_quotient_inf_cocyclePairs g s hK
  -- `M ⧸ N` is by definition the quotient of additive groups of `M` by `N.toAddSubgroup`, which
  -- is the subgroup above by `Submodule.toAddSubgroup_submoduleOf`.
  have : Finite (cocyclePairs g s ⧸
      ((K ⊓ cocyclePairs g s).submoduleOf (cocyclePairs g s)).toAddSubgroup) := by
    rwa [Submodule.toAddSubgroup_submoduleOf]
  exact this

/-- `ψ₀(conj c₀ · y* x)` is constant on the classes of `M ⧸ N`, for `N` inside `Ôⁿ × Ôⁿ`. -/
private theorem selfDualAddChar_eq_of_mk_eq {g s : finiteAdelicUnitaryGroup E n}
    {N : Submodule Ô (cocyclePairs g s)}
    (hN : ∀ p ∈ N, (p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).1 ∈ Ôⁿ ∧
      (p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).2 ∈ Ôⁿ)
    {p p' : cocyclePairs g s}
    (h : (Submodule.Quotient.mk p : cocyclePairs g s ⧸ N) = Submodule.Quotient.mk p') :
    W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) *
        (star (p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).2 ⬝ᵥ (p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).1)) =
      W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) *
        (star (p' : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).2 ⬝ᵥ (p' : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])).1)) :=
  have hd := hN _ ((Submodule.Quotient.eq N).mp h)
  W.selfDualAddChar_eq_of_sub_mem p'.property p.property hd.1 hd.2

/-- **The double integral of the finite cocycle is a volume times a Gauss sum**: it is
`λ(Ôⁿ ∩ s⁻¹Ôⁿ) λ(Ôⁿ ∩ (g s)⁻¹Ôⁿ)` times a sum `Σ_q ψ₀(γ q)` over a finite `Ô`-module `Q`, for a
`γ : Q → 𝔸_f` hermitian modulo `ker ψ₀`, with `t Q = 0` whenever `t s⁻¹` is integral. -/
theorem exists_integral_finiteVacuum_eq_smul_sum (g s : finiteAdelicUnitaryGroup E n) :
    ∃ (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module Ô Q) (_ : Fintype Q)
      (γ : Q → 𝔸ᶠ[E]),
      ∫ x, ∫ y, W.finiteVacuum n (s • x) * W.finiteVacuum n ((g * s) • y) *
          W.finiteDatum n x y * W.finiteVacuum n (x + y)
            ∂finiteVectorMeasure (𝓞 E) E n ∂finiteVectorMeasure (𝓞 E) E n =
        ((finiteVectorMeasure (𝓞 E) E n).real {x | x ∈ Ôⁿ ∧ s • x ∈ Ôⁿ} *
          (finiteVectorMeasure (𝓞 E) E n).real {y | y ∈ Ôⁿ ∧ (g * s) • y ∈ Ôⁿ}) •
          ∑ q, (W.selfDualAddChar (γ q) : ℂ) ∧
      ∀ (t : Ô) (q : Q),
        W.selfDualAddChar (γ (t • q)) = W.selfDualAddChar (star (t : 𝔸ᶠ[E]) * t * γ q) ∧
        ((∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ Ô) →
          t • q = 0) := by
  -- `I` is the integral over the compact `M` of `ψ₀ ∘ F`, which is constant on the classes of
  -- the finite `M ⧸ N`, `N = M ∩ (Ôⁿ × Ôⁿ)`; take `Q = M ⧸ N` and `γ = F` on representatives.
  set L := LinearMap.range ((Algebra.linearMap Ô 𝔸ᶠ[E]).compLeft n)
  have hL (x) : x ∈ L ↔ x ∈ Ôⁿ := SetLike.ext_iff.mp toAddSubgroup_range_compLeft_algebraLinearMap x
  set M := cocyclePairs g s
  set N := (L.prod L ⊓ M).submoduleOf M
  -- Name the scalar action on `M ⧸ N`; searching for it through the subring instances is slow.
  let : SMul Ô (M ⧸ N) := Submodule.Quotient.instSMul N
  set F : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]) → 𝔸ᶠ[E] :=
    fun p ↦ algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p.2 ⬝ᵥ p.1)
  have hM := isCompact_cocyclePairs g s
  have hN (p) (hp : p ∈ N) := And.intro ((hL _).mp hp.1.1) ((hL _).mp hp.1.2)
  have hLo : IsOpen ((L.prod L : Submodule Ô _) : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) := by
    convert (isOpen_piIntegralAdeles (𝓞 E) E n).prod (isOpen_piIntegralAdeles (𝓞 E) E n)
    exact Set.ext fun p ↦ and_congr (hL p.1) (hL p.2)
  have := finite_addSubgroup_quotient_inf_cocyclePairs g s hLo
  have := finite_quotient_inf_cocyclePairs g s hLo
  have hQ : Fintype (M ⧸ N) := .ofFinite _
  have hMm : MeasurableSet (M : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) := hM.isClosed.measurableSet
  let o : M ⧸ N → M := Quotient.out (s := N.quotientRel)
  refine ⟨M ⧸ N, inferInstance, inferInstance, hQ, fun q ↦ F (o q), ?_, fun t q ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · simp_rw [finiteVacuum_mul_finiteVacuum_mul_finiteDatum_mul_finiteVacuum]
    rw [← coe_cocyclePairs]
    have hc : Continuous fun p ↦ (W.selfDualAddChar (F p) : ℂ) :=
      continuous_subtypeVal.comp (W.continuous_selfDualAddChar.comp (by fun_prop))
    rw [← integral_prod _ ((hc.continuousOn.integrableOn_compact hM).integrable_indicator hMm),
      integral_indicator hMm]
    refine (setIntegral_addSubgroup_eq_smul_finsum (L := (L.prod L ⊓ M).toAddSubgroup)
      (L' := M.toAddSubgroup) (fun _ hx ↦ hx.2) (hLo.measurableSet.inter hMm)
      (ne_top_of_le_ne_top hM.measure_lt_top.ne (measure_mono Set.inter_subset_right))
      fun x hx l hl ↦ congrArg (fun z : Circle ↦ (z : ℂ)) (W.selfDualAddChar_eq_of_sub_mem hx
        (add_mem hx hl.2) (by simpa using (hL _).mp hl.1.1)
          (by simpa using (hL _).mp hl.1.2))).trans ?_
    congr 1
    · rw [← measureReal_prod_prod]
      exact congrArg _ <| Set.ext fun _ ↦ ⟨fun ⟨⟨h₁, h₂⟩, _, h₃, h₄⟩ ↦
        ⟨⟨(hL _).mp h₁, h₃⟩, (hL _).mp h₂, h₄⟩,
        fun ⟨⟨h₁, h₃⟩, h₂, h₄⟩ ↦ ⟨⟨(hL _).mpr h₁, (hL _).mpr h₂⟩, add_mem h₁ h₂, h₃, h₄⟩⟩
    · refine (finsum_congr fun i ↦ ?_).trans (finsum_eq_sum_of_fintype (α := M ⧸ N) _)
      -- `i` ranges over the additive-group quotient, which is `M ⧸ N` since `N.toAddSubgroup` is
      -- the subgroup above (`Submodule.toAddSubgroup_submoduleOf`); so `i` is the class of `o i`.
      exact congrArg (fun z : Circle ↦ (z : ℂ)) (W.selfDualAddChar_eq_of_mk_eq (N := N) hN
        ((Quotient.out_eq i).trans (Quotient.out_eq (s := N.quotientRel) i).symm))
  · exact (W.selfDualAddChar_eq_of_mk_eq hN ((Quotient.out_eq (t • q)).trans (congrArg
      (t • · : M ⧸ N → M ⧸ N) (Quotient.out_eq q)).symm)).trans
        (congrArg W.selfDualAddChar (W.pairing_smul t _))
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have h := smul_mem_prod_of_mem_cocyclePairs p.property ht
    exact ⟨⟨(hL _).mpr h.1, (hL _).mpr h.2⟩, (t • p).property⟩

/-! ### The multiplier of `G_f` and its cocycle -/

/-- `G_f` preserves the Haar measure `λ` on `𝔸_fⁿ`: the Haar character of `g` is that of the
unitary scalar `det g`, which is `1`. -/
private theorem measurePreserving_unitary_smul (g : finiteAdelicUnitaryGroup E n) :
    MeasurePreserving (g • · : (n → 𝔸ᶠ[E]) → n → 𝔸ᶠ[E]) (finiteVectorMeasure (𝓞 E) E n)
      (finiteVectorMeasure (𝓞 E) E n) := by
  set d := GeneralLinearGroup.det (g : GL n 𝔸ᶠ[E])
  have hd : star d * d = 1 := Units.ext <| Unitary.star_mul_self_of_mem <| by
    rw [GeneralLinearGroup.val_det_apply]
    exact det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property)
  have h := congrArg (distribHaarChar 𝔸ᶠ[E]) hd
  rw [map_mul, distribHaarChar_star, map_one, ← sq,
    pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at h
  obtain ⟨L⟩ : Nonempty (TopologicalSpace.PositiveCompacts (n → 𝔸ᶠ[E])) := inferInstance
  have : (finiteVectorMeasure (𝓞 E) E n).Regular := Measure.regular_of_isAddLeftInvariant
    L.isCompact L.interior_nonempty L.isCompact.measure_ne_top
  simpa only [Subgroup.smul_def] using (⟨(continuous_const_smul (g : GL n 𝔸ᶠ[E])).measurable,
    (Measure.map_smul_eq_self_iff_distribHaarChar_eq_one _ _).mpr <| by
      rwa [GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det]⟩ :
    MeasurePreserving ((g : GL n 𝔸ᶠ[E]) • ·) _ _)

variable (n) in
/-- **The finite multiplier on `G_f`**: the restriction of `Δ_f` (`finMultiplier`) to `G_f`, bundled
as a multiplier for the action of `G_f` on `𝔸_fⁿ`, which keeps `β_f` and `λ`. -/
def unitaryFinMultiplier : (W.finiteDatum n).Multiplier (finiteVectorMeasure (𝓞 E) E n)
    (finiteAdelicUnitaryGroup E n) where
  toFun g := W.finMultiplier g.val
  apply_smul_smul g x y := by simp only [finiteDatum_apply, star_unitary_smul_dotProduct]
  measurePreserving_smul := measurePreserving_unitary_smul
  continuous_toFun := W.isLocallyConstant_finMultiplier.continuous.comp continuous_subtypeVal
  map_one' := W.finMultiplier_one
  map_inv' := W.finMultiplier_coe_inv

/-- `Δ_f` as a multiplier of `G_f` is `finMultiplier` of the underlying matrix. -/
@[simp]
theorem unitaryFinMultiplier_apply (g : finiteAdelicUnitaryGroup E n) :
    W.unitaryFinMultiplier n g = W.finMultiplier g.val := (rfl)

/-- **The finite cocycle is a Gauss sum**: `c_f(g, s) Δ_f(s⁻¹) Δ_f(g s) = (Σ_q ψ₀(γ(q))) Δ_f(g)`. -/
theorem exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul (g s : finiteAdelicUnitaryGroup E n) :
    ∃ (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module Ô Q) (_ : Fintype Q) (γ : Q → 𝔸ᶠ[E]),
      (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s * W.finMultiplier (s⁻¹).val *
          W.finMultiplier (g * s).val =
        (∑ q, (W.selfDualAddChar (γ q) : ℂ)) * W.finMultiplier g.val ∧
      ∀ (t : Ô) (q : Q),
        W.selfDualAddChar (γ (t • q)) = W.selfDualAddChar (star (t : 𝔸ᶠ[E]) * t * γ q) ∧
        ((∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ Ô) →
          t • q = 0) := by
  obtain ⟨Q, i₁, i₂, i₃, γ, h, h'⟩ := W.exists_integral_finiteVacuum_eq_smul_sum g s
  have hn (k : finiteAdelicUnitaryGroup E n) : W.finMultiplier k.val * W.finMultiplier (k⁻¹).val *
      ((finiteVectorMeasure (𝓞 E) E n).real {x | x ∈ Ôⁿ ∧ k • x ∈ Ôⁿ} : ℂ) = 1 := by
    rw [Subgroup.coe_inv, finMultiplier_coe_inv, Complex.mul_conj']
    simp only [Subgroup.smul_def]
    rw [W.measureReal_setOf_mem_piIntegralAdeles_and_smul_mem, Complex.ofReal_inv,
      Complex.ofReal_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero _))))]
  refine ⟨Q, i₁, i₂, i₃, γ, ?_, h'⟩
  rw [HeisenbergDatum.Multiplier.cocycle_def, unitaryFinMultiplier_apply,
    unitaryFinMultiplier_apply, unitaryFinMultiplier_apply, h, Complex.real_smul,
    Complex.ofReal_mul]
  linear_combination (W.finMultiplier g.val * ∑ q, (W.selfDualAddChar (γ q) : ℂ)) *
    congrArg₂ HMul.hMul (hn s) (hn (g * s))

/-- **The finite cocycle is `1` on `K₀`**: `c_f(g, s) = 1` for `s ∈ K₀`, as the Gauss sum then has
the single term `1`. -/
theorem unitaryFinMultiplier_cocycle_eq_one_of_mem {s : finiteAdelicUnitaryGroup E n}
    (hs : s ∈ integralAdelicUnitaryGroup E n) (g : finiteAdelicUnitaryGroup E n) :
    (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s = 1 := by
  obtain ⟨Q, _, _, _, γ, h, h'⟩ := W.exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul g s
  have hQ (q : Q) : q = 0 := by
    simpa using (h' 1 q).2 fun i j ↦ by
      simpa using mem_integralAdelicUnitaryGroup_iff.mp (inv_mem hs) i j
  have hsum : ∑ q, (W.selfDualAddChar (γ q) : ℂ) = 1 := by
    rw [Fintype.sum_eq_single 0 fun q hq ↦ absurd (hQ q) hq]
    simpa using congrArg (fun z : Circle ↦ (z : ℂ)) (h' 0 0).1
  have hgs : W.finMultiplier (g * s).val = W.finMultiplier g.val := by
    simpa using W.finMultiplier_mul_mul_of_mem (one_mem _) hs g.val
  rw [hsum, one_mul, W.finMultiplier_eq_one_of_mem (inv_mem hs), mul_one, hgs] at h
  exact mul_right_cancel₀ (W.finMultiplier_ne_zero _) (h.trans (one_mul _).symm)

open ReproducingModel in
/-- **The finite cocycle has modulus one**: `|c_f(g, s)| = 1`, as the Weil operators of `G_f` are
isometries and `ω((g s)⁻¹) ω(g) ω(s) = c_f(g, s)`. -/
theorem norm_unitaryFinMultiplier_cocycle (g s : finiteAdelicUnitaryGroup E n) :
    ‖(W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s‖ = 1 := by
  set Δ := W.unitaryFinMultiplier n
  let v : ReproducingModel (W.finiteDatum n) (finiteVectorMeasure (𝓞 E) E n) (W.finiteVacuum n) :=
    ReproducingModel.vacuum
  have hiso (k : finiteAdelicUnitaryGroup E n) (u) :
      innerSL (weilOp (W.finiteVacuum n) Δ k u) (weilOp (W.finiteVacuum n) Δ k u) = innerSL u u :=
    innerSL_weilOp Δ k u u (W.unitaryFinMultiplier_cocycle_eq_one_of_mem (one_mem _) k)
  have hv : innerSL v v = 1 := by
    rw [innerSL_vacuum, vacuum_apply, W.isVacuum_finiteVectorMeasure.apply_zero]
  have h : weilOp _ Δ (g * s)⁻¹ (weilOp _ Δ g (weilOp _ Δ s v)) =
      Δ.cocycle (W.finiteVacuum n) g s • v :=
    DFunLike.congr_fun (weilOp_inv_mul_weilOp_mul_weilOp (e := W.finiteVacuum n) Δ g s) v
  have h2 := congr(innerSL $h $h)
  rw [hiso, hiso, hiso, hv, map_smul, map_smulₛₗ, _root_.smul_apply, hv] at h2
  have h3 : ((‖Δ.cocycle (W.finiteVacuum n) g s‖ ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [← Complex.mul_conj', mul_comm] using h2.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (mod_cast h3)

/-- **Reduction of the triviality of `c_f` to pairs of places**: if `c_f(g, s) = 1` for every `g`
and every `s` supported on `{w, w.conjPlace}` for a finite place `w`, then `c_f = 1`, as `K₀`
and these elements generate `G_f`. -/
theorem unitaryFinMultiplier_cocycle_eq_one_of_forall_supportedOn
    (h : ∀ w : HeightOneSpectrum (𝓞 E),
      ∀ s ∈ finiteAdelicUnitaryGroup.supportedOn E n {w, w.conjPlace},
        ∀ g, (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s = 1)
    (g s : finiteAdelicUnitaryGroup E n) :
    (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s = 1 := by
  have hc (g : finiteAdelicUnitaryGroup E n) :=
    W.unitaryFinMultiplier_cocycle_eq_one_of_mem (one_mem (integralAdelicUnitaryGroup E n)) g
  have hR := finiteAdelicUnitaryGroup.eq_top_of_integralAdelicUnitaryGroup_le
    (H := ReproducingModel.cocycleRadical (W.unitaryFinMultiplier n) hc)
    (fun s hs ↦ (ReproducingModel.mem_cocycleRadical _ hc s).mpr
      (W.unitaryFinMultiplier_cocycle_eq_one_of_mem hs))
    fun w s hs ↦ (ReproducingModel.mem_cocycleRadical _ hc s).mpr (h w s hs)
  exact (ReproducingModel.mem_cocycleRadical _ hc s).mp (hR ▸ Subgroup.mem_top s) g

open finiteAdelicUnitaryGroup HeightOneSpectrum in
/-- **The Gauss sum identity along the support of `s`.** Let `S` be a set of finite places stable
under conjugation, `s ∈ G_f` supported on `S`, and `a` the cut of `g ∈ G_f` along `S`. Then
`c_f(g, s) Δ_f(s⁻¹) Δ_f(a s) = (Σ_q ψ₀(γ(q))) Δ_f(a)` for a finite `Ô`-module `Q` and a
`γ : Q → 𝔸_f` hermitian modulo `ker ψ₀`, with `t Q = 0` whenever `t s⁻¹` is integral. -/
theorem exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul_cut {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) {s : finiteAdelicUnitaryGroup E n} (hs : s ∈ supportedOn E n S)
    (g : finiteAdelicUnitaryGroup E n) :
    ∃ (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module (integralAdeles (𝓞 E) E) Q)
      (_ : Fintype Q) (γ : Q → 𝔸ᶠ[E]),
      (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s *
          W.finMultiplier (s : GL n 𝔸ᶠ[E])⁻¹ *
          W.finMultiplier ((cut E n S hS g : GL n 𝔸ᶠ[E]) * (s : GL n 𝔸ᶠ[E])) =
        (∑ q, (W.selfDualAddChar (γ q) : ℂ)) * W.finMultiplier (cut E n S hS g : GL n 𝔸ᶠ[E]) ∧
      ∀ (t : integralAdeles (𝓞 E) E) (q : Q),
        W.selfDualAddChar (γ (t • q)) = W.selfDualAddChar (star (t : 𝔸ᶠ[E]) * t * γ q) ∧
        ((∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈
          integralAdeles (𝓞 E) E) → t • q = 0) := by
  have hSc : conjPlace ⁻¹' Sᶜ = Sᶜ := by rw [Set.preimage_compl, hS]
  obtain ⟨Q, i₁, i₂, i₃, γ, h_sum, h_smul⟩ :=
    W.exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul g s
  -- `g = a b` with `a` supported on `S` and `b` on its complement; `Δ_f(b)` cancels.
  set a := cut E n S hS g
  set b := cut E n Sᶜ hSc g
  have ha : a ∈ supportedOn E n S := cut_mem_supportedOn hS g
  have hab : a * b = g := cut_mul_cut_compl hS g
  have hΔ {x : finiteAdelicUnitaryGroup E n} (hx : x ∈ supportedOn E n S) :
      W.finMultiplier (x * b).val = W.finMultiplier x.val * W.finMultiplier b.val :=
    W.finMultiplier_mul_of_mem_supportedOn_compl hx (cut_mem_supportedOn hSc g)
  have hgs : g * s = a * s * b := by
    rw [← hab, mul_assoc, mul_assoc, (commute_of_mem_supportedOn_of_disjoint disjoint_compl_left
      (cut_mem_supportedOn hSc g) hs).eq]
  rw [hgs, hΔ (mul_mem ha hs), ← hab, hΔ ha, hab] at h_sum
  refine ⟨Q, i₁, i₂, i₃, γ, ?_, h_smul⟩
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul]
  exact mul_right_cancel₀ (W.finMultiplier_ne_zero b.val) (by linear_combination h_sum)

end TauCeti.WeilData

/-! ### The finite cocycle is trivial -/

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type v} [Fintype n] [DecidableEq n]

open finiteAdelicUnitaryGroup HeightOneSpectrum

/-- The finite cocycle `c_f(g, s)` is `1` for `s` supported on `{w, conj w}` whose inverse is
integral at every place other than `conj w`, if `E` contains a primitive fourth and a primitive
seventh root of unity. -/
private theorem unitaryFinMultiplier_cocycle_eq_one_of_forall_proj_inv_mem {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {w : HeightOneSpectrum (𝓞 E)}
    {s : finiteAdelicUnitaryGroup E n} (hs : s ∈ supportedOn E n {w, w.conjPlace})
    (h_int : ∀ u ≠ w.conjPlace, ∀ i j,
      (proj E n u s⁻¹ : Matrix n n (u.adicCompletion E)) i j ∈ u.adicCompletionIntegers E)
    (g : finiteAdelicUnitaryGroup E n) :
    (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s = 1 := by
  set P : Set (HeightOneSpectrum (𝓞 E)) := {w, w.conjPlace}
  have hP : conjPlace ⁻¹' P = P := preimage_conjPlace_pair w
  obtain ⟨Q, _, _, _, γ, h_eq, h_smul⟩ :=
    W.exists_unitaryFinMultiplier_cocycle_mul_eq_sum_mul_cut hP hs g
  set a := cut E n P hP g
  have ha : a ∈ supportedOn E n P := cut_mem_supportedOn hP g
  -- `Q` is killed by the indicator of the places other than `conj w`.
  have h_kill (q : Q) : (⟨indicatorOne {w.conjPlace}ᶜ, indicatorOne_mem_integralAdeles _⟩ :
      integralAdeles (𝓞 E) E) • q = 0 := by
    refine (h_smul _ q).2 fun i j ↦ (indicatorOne_mul_mem_integralAdeles_iff _ _).2 fun u hu ↦ ?_
    rw [← Subgroup.coe_inv, ← finiteAdelicUnitaryGroup.proj_apply]
    exact h_int u (Set.mem_compl_singleton_iff.1 hu) i j
  by_cases hw : w.conjPlace = w
  · -- `w = conj w`: the residue field at `w` has `r²` elements, `r ≡ 3 (mod 4)`, and the
    -- multipliers are powers of `-r`.
    have : w.asIdeal.IsMaximal := w.isMaximal
    obtain ⟨r, hr, hr3⟩ := exists_natCard_quotient_eq_sq_and_mod_four_eq_three h₄ h₇ w.asIdeal
      (map_asIdeal_of_conjPlace_eq hw)
    have hPw : P = {w} := by simp [P, hw]
    rw [hPw] at hs ha
    obtain ⟨k₁, hk₁⟩ := W.exists_finMultiplier_eq_neg_pow hw hr (inv_mem hs)
    obtain ⟨k₂, hk₂⟩ := W.exists_finMultiplier_eq_neg_pow hw hr (mul_mem ha hs)
    obtain ⟨m, hm⟩ := W.exists_finMultiplier_eq_neg_pow hw hr ha
    rw [Subgroup.coe_inv] at hk₁
    rw [Subgroup.coe_mul] at hk₂
    refine eq_one_of_mul_eq_sum_addChar_mul_of_conjPlace_eq h₄ h₇ (by rw [hw, hw])
      (fun t q ↦ (h_smul t q).1) h_kill (r := -r) (by grind [Int.ModEq])
      (W.norm_unitaryFinMultiplier_cocycle g s) (k := k₁ + k₂) (m := m) ?_
    push_cast
    rw [pow_add, ← mul_assoc, ← hk₁, ← hk₂, ← hm]
    exact h_eq
  · -- `w ≠ conj w`: every term of the Gauss sum is `1`, and the multipliers have nonnegative
    -- ratio.
    have hS : Disjoint {w} (conjPlace ⁻¹' {w}) :=
      Set.disjoint_singleton_left.2 (by simpa using hw)
    have hSP : {w} ∪ conjPlace ⁻¹' {w} = P :=
      Function.Involutive.singleton_union_preimage conjPlace_conjPlace w
    rw [← hSP] at hs ha
    exact eq_one_of_mul_eq_sum_addChar_mul_of_conjPlace_ne (conjPlace_conjPlace_ne hw)
      (fun t q ↦ (h_smul t q).1) h_kill (W.norm_unitaryFinMultiplier_cocycle g s)
      (W.finMultiplier_ne_zero _) (W.finMultiplier_ne_zero _)
      (W.finMultiplier_div_nonneg_of_mem_supportedOn hS ha hs) h_eq

/-- **The finite cocycle is trivial** (Kudla's splitting at the finite places): if `E` contains a
primitive fourth and a primitive seventh root of unity, then `c_f(g, s) = 1` for all `g`,
`s ∈ G_f`, so the action of `G_f` on `𝔸_fⁿ` with multiplier `Δ_f` has trivial cocycle. -/
theorem unitaryFinMultiplier_cocycle_eq_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (g s : finiteAdelicUnitaryGroup E n) :
    (W.unitaryFinMultiplier n).cocycle (W.finiteVacuum n) g s = 1 := by
  have hc (g : finiteAdelicUnitaryGroup E n) :=
    W.unitaryFinMultiplier_cocycle_eq_one_of_mem (one_mem (integralAdelicUnitaryGroup E n)) g
  -- It suffices to treat `s` supported on a pair `{w, conj w}`. Away from `w` and `conj w` the
  -- element `s⁻¹` is `1`; at a split place, `s⁻¹` may be taken integral at `w`.
  refine W.unitaryFinMultiplier_cocycle_eq_one_of_forall_supportedOn (fun w s hs ↦ ?_) g s
  have h_away {s : finiteAdelicUnitaryGroup E n} (hs : s ∈ supportedOn E n {w, w.conjPlace})
      {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w) (hu' : u ≠ w.conjPlace) (i j : n) :
      (proj E n u s⁻¹ : Matrix n n (u.adicCompletion E)) i j ∈ u.adicCompletionIntegers E := by
    rw [mem_supportedOn_iff.1 (inv_mem hs) u (by simp [hu, hu']), Units.val_one,
      Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  by_cases hw : w.conjPlace = w
  · exact W.unitaryFinMultiplier_cocycle_eq_one_of_forall_proj_inv_mem h₄ h₇ hs
      fun u hu ↦ h_away hs (fun h ↦ hu (h.trans hw.symm)) hu
  refine (ReproducingModel.mem_cocycleRadical _ hc s).1 <|
    supportedOn_pair_le_of_forall_proj_inv_mem hw (fun s hs h_int ↦ ?_) hs
  refine (ReproducingModel.mem_cocycleRadical _ hc s).2 <|
    W.unitaryFinMultiplier_cocycle_eq_one_of_forall_proj_inv_mem h₄ h₇ hs fun u hu ↦ ?_
  obtain rfl | huw := eq_or_ne u w
  · exact h_int
  · exact h_away hs huw hu

end TauCeti.WeilData
