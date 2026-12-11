/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Group.Coset.Average
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The double integral of the finite cocycle is a Gauss sum

Let `E` be a CM field with Weil data, `ψ₀` the character of `𝔸_f` for which `Ô` is self-dual,
`c₀ = (1 − j⁻¹)/2`, `β_f` the finite Heisenberg datum, `e_f` the finite vacuum and `λ` the Haar
measure on `𝔸_fⁿ`. For `g`, `s ∈ G_f` the finite cocycle of the multiplier `Δ_f` is
`Δ_f(g) Δ_f(s) Δ_f((gs)⁻¹)` times `I = ∫∫ e_f(s x) e_f(g s y) β_f(x, y) e_f(x + y) dλ(x) dλ(y)`.
The integrand of `I` is `ψ₀(conj c₀ · y* x)` on the compact `Ô`-module `M` of the `(x, y)` with
`x + y`, `s x`, `g s y ∈ Ôⁿ`, so `I` is a volume times a Gauss sum over `M / (M ∩ (Ôⁿ × Ôⁿ))`.

## Attribution

Follows `New.stdLattice.cocycleIntegrand_eq`, `New.stdLattice.selfDualAddChar_traceOne_dot_congr`
and `New.stdLattice.exists_gauss_sum_finProjAction` in `grh/src/Lib/Weil/Construction/
FiniteCocycle.lean` of grh-lean at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).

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
theorem semichar_unitary_smul (h : finiteAdelicUnitaryGroup E n) (z : n → 𝔸ᶠ[E]) :
    W.semichar (h • z) = W.semichar z := by
  simpa only [semichar_apply, dotProduct, Pi.star_apply] using
    congrArg (W.selfDualAddChar <| algebraMap E _ (W.traceOne / 2) * ·)
      (star_unitary_smul_dotProduct h z z)

/-- **The semicharacter law off the lattice**, for all `x, y ∈ 𝔸_fⁿ`. -/
theorem semichar_mul_semichar_mul_finiteDatum_mul_semichar (x y : n → 𝔸ᶠ[E]) :
    (W.semichar x * W.semichar y : ℂ) * W.finiteDatum n x y * W.semichar (x + y) =
      (W.semichar (x + y) : ℂ) ^ 2 *
        W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star y ⬝ᵥ x)) := by
  set u := star y ⬝ᵥ x
  set c := algebraMap E 𝔸ᶠ[E] (W.traceOne / 2)
  set c' := algebraMap E 𝔸ᶠ[E] (star W.traceOne / 2)
  have hsum : ∑ i, star ((x + y) i) * (x + y) i =
      ∑ i, star (x i) * x i + ∑ i, star (y i) * y i + (u + star u) := by
    simp only [u, dotProduct, star_sum, star_mul, star_star, Pi.star_apply, Pi.add_apply,
      star_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc : c + c' = algebraMap E 𝔸ᶠ[E] 2⁻¹ := (map_add _ _ _).symm.trans
    (congrArg _ (by linear_combination (2⁻¹ : E) * W.traceOne_add_star))
  have hstar : star (c' * u) = c * star u := by
    rw [star_mul, ← algebraMap_star_comm, star_div₀, star_star, star_ofNat, mul_comm]
  have hhalf : W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (star W.traceOne) * u) =
      W.selfDualAddChar (c' * u - star (c' * u)) := by
    rw [selfDualAddChar_sub_star, selfDualAddChar_algebraMap_div_two_mul_sq]
  rw [hhalf, hstar, finiteDatum_apply, semichar_apply, semichar_apply, semichar_apply, hsum]
  simp only [← Circle.coe_mul, sq, ← AddChar.map_add_eq_mul]
  congr 2
  linear_combination (-u) * hc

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
  have hv (v : n → 𝔸ᶠ[E]) : t • v = (t : 𝔸ᶠ[E]) • v := rfl
  simp only [Prod.smul_fst, Prod.smul_snd, hv, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

/-- If `t s⁻¹` is integral, then `t` carries `M` into `Ôⁿ × Ôⁿ`. -/
private theorem smul_mem_prod_of_mem_cocyclePairs {g s : finiteAdelicUnitaryGroup E n} {t : Ô}
    {p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E])} (hp : p ∈ cocyclePairs g s)
    (ht : ∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ Ô) :
    t • p ∈ (Ôⁿ : Set (n → 𝔸ᶠ[E])) ×ˢ Ôⁿ := by
  have he : t • p.1 = ((t : 𝔸ᶠ[E]) •
      (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) *ᵥ (s • p.1) := by
    rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, smul_mulVec, mulVec_mulVec,
      Units.inv_mul, one_mulVec]
    rfl -- `Ô` acts on `𝔸_fⁿ` through its inclusion in `𝔸_f`
  have h₁ : t • p.1 ∈ Ôⁿ := he ▸ mem_piIntegralAdeles.mpr (Matrix.mulVec_apply_mem
    (fun i j ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using ht i j)
    (mem_piIntegralAdeles.mp hp.2.1))
  exact ⟨h₁, by simpa [smul_add] using sub_mem ((cocyclePairs g s).smul_mem t hp).1 h₁⟩

/-- **The double integral of the finite cocycle is a Gauss sum** over a finite `Ô`-module `Q`, for
a `γ : Q → 𝔸_f` hermitian modulo `ker ψ₀`, with `t Q = 0` whenever `t s⁻¹` is integral. -/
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
  set L := LinearMap.range ((Algebra.linearMap Ô 𝔸ᶠ[E]).compLeft n)
  have hL (x) : x ∈ L ↔ x ∈ Ôⁿ := SetLike.ext_iff.mp toAddSubgroup_range_compLeft_algebraLinearMap x
  set M := cocyclePairs g s
  set N := (L.prod L ⊓ M).submoduleOf M
  set F : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]) → 𝔸ᶠ[E] :=
    fun p ↦ algebraMap E 𝔸ᶠ[E] (star W.traceOne) * (star p.2 ⬝ᵥ p.1)
  have hM := isCompact_cocyclePairs g s
  have hLo : IsOpen ((L.prod L : Submodule Ô _) : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) := by
    convert (isOpen_piIntegralAdeles (𝓞 E) E n).prod (isOpen_piIntegralAdeles (𝓞 E) E n)
    exact Set.ext fun p ↦ and_congr (hL p.1) (hL p.2)
  have : Finite (M.toAddSubgroup ⧸ (L.prod L ⊓ M).toAddSubgroup.addSubgroupOf M.toAddSubgroup) :=
    @AddSubgroup.finite_quotient_of_finiteIndex _ _ _ ⟨(AddSubgroup.inf_relIndex_right
      (L.prod L).toAddSubgroup M.toAddSubgroup).trans_ne
        (AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hLo hM)⟩
  have hQ : Fintype (M ⧸ N) := @Fintype.ofFinite _ this -- `M ⧸ N` is that quotient
  have hMm : MeasurableSet (M : Set ((n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]))) := hM.isClosed.measurableSet
  let o : M ⧸ N → M := Quotient.out (s := N.quotientRel)
  refine ⟨M ⧸ N, inferInstance, inferInstance, hQ, fun q ↦ F (o q), ?_, fun t q ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · simp_rw [finiteVacuum_mul_finiteVacuum_mul_finiteDatum_mul_finiteVacuum]
    change ∫ x, ∫ y, (M : Set _).indicator (fun p ↦ (W.selfDualAddChar (F p) : ℂ)) (x, y) ∂_ ∂_ = _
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
    · exact @finsum_eq_sum_of_fintype _ _ _ hQ _
  · have h₁ : (Submodule.Quotient.mk (o (t • q)) : M ⧸ N) = Submodule.Quotient.mk (t • o q) :=
      (Quotient.out_eq (t • q)).trans (congrArg (t • · : M ⧸ N → M ⧸ N) (Quotient.out_eq q)).symm
    have h₂ := ((Submodule.Quotient.eq N).mp h₁).1
    exact (W.selfDualAddChar_eq_of_sub_mem (t • o q).property (o (t • q)).property
      ((hL _).mp h₂.1) ((hL _).mp h₂.2)).trans (congrArg W.selfDualAddChar (W.pairing_smul t _))
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have h := smul_mem_prod_of_mem_cocyclePairs p.property ht
    exact ⟨⟨(hL _).mpr h.1, (hL _).mpr h.2⟩, (t • p).property⟩

/-- **The finite cocycle is a Gauss sum**: `c_f(g, s) Δ_f(s⁻¹) Δ_f(g s) = (Σ_q ψ₀(γ(q))) Δ_f(g)`. -/
theorem exists_finiteCocycle_mul_eq_sum_mul (g s : finiteAdelicUnitaryGroup E n) :
    ∃ (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module Ô Q) (_ : Fintype Q) (γ : Q → 𝔸ᶠ[E]),
      W.finMultiplier g.val * W.finMultiplier s.val * W.finMultiplier ((g * s)⁻¹).val *
          (∫ x, ∫ y, W.finiteVacuum n (s • x) * W.finiteVacuum n ((g * s) • y) *
            W.finiteDatum n x y * W.finiteVacuum n (x + y)
              ∂finiteVectorMeasure (𝓞 E) E n ∂finiteVectorMeasure (𝓞 E) E n) *
          W.finMultiplier (s⁻¹).val * W.finMultiplier (g * s).val =
        (∑ q, (W.selfDualAddChar (γ q) : ℂ)) * W.finMultiplier g.val ∧
      ∀ (t : Ô) (q : Q),
        W.selfDualAddChar (γ (t • q)) = W.selfDualAddChar (star (t : 𝔸ᶠ[E]) * t * γ q) ∧
        ((∀ i j, (t : 𝔸ᶠ[E]) * (((s : GL n 𝔸ᶠ[E])⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i j ∈ Ô) →
          t • q = 0) := by
  obtain ⟨Q, i₁, i₂, i₃, γ, h, h'⟩ := W.exists_integral_finiteVacuum_eq_smul_sum g s
  have hn (k : finiteAdelicUnitaryGroup E n) : W.finMultiplier k.val * W.finMultiplier (k⁻¹).val *
      ((finiteVectorMeasure (𝓞 E) E n).real {x | x ∈ Ôⁿ ∧ k • x ∈ Ôⁿ} : ℂ) = 1 := by
    have hO := (isOpen_piIntegralAdeles (𝓞 E) E n).measurableSet
    set H := (Ôⁿ).comap ((k : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom
    have hk := W.norm_finMultiplier_sq k.val
    have : (Ôⁿ ⊓ H).IsFiniteRelIndex Ôⁿ := ⟨(AddSubgroup.inf_relIndex_left _ _).trans_ne <|
      Nat.cast_ne_zero (R := ℝ) |>.mp (hk ▸ by simp [finMultiplier_ne_zero])⟩
    have h1 := congrArg ENNReal.toReal <| AddSubgroup.relIndex_mul_measure_of_le (inf_le_left :
      Ôⁿ ⊓ H ≤ _) hO (hO.inter ((continuous_const.matrix_mulVec continuous_id).measurable hO))
        (finiteVectorMeasure _ E n)
    rw [Subgroup.coe_inv, finMultiplier_coe_inv, Complex.mul_conj', ← Complex.ofReal_pow,
      hk, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def,
      measureReal_piIntegralAdeles, AddSubgroup.inf_relIndex_left] at h1
  refine ⟨Q, i₁, i₂, i₃, γ, ?_, h'⟩
  rw [h, Complex.real_smul, Complex.ofReal_mul]
  linear_combination (W.finMultiplier g.val * ∑ q, (W.selfDualAddChar (γ q) : ℂ)) *
    congrArg₂ HMul.hMul (hn s) (hn (g * s))

end TauCeti.WeilData
