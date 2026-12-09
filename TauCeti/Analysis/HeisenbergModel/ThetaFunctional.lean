/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.Analysis.Fourier.CompactAbelian
import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Theta functionals on a reproducing model

Let `β` be a Heisenberg datum on a locally compact abelian group `W` with a vacuum `e` for a Haar
measure `μ`, and let `M(β, e)` be its reproducing model, with Heisenberg operators `ϱ x`. A
homomorphism `φ : I → W` is a *self-dual lattice* of `β`
(`TauCeti.HeisenbergDatum.IsSelfDualLattice`) when `Λ = φ(I)` is isotropic for `β`, the characters
`x ↦ β (φ γ) x ²` of `W / Λ` separate points and are pairwise distinct, and `φ` has finite
preimages of compact sets. When `W / Λ` is moreover compact, fix a right-invariant probability
measure `ν` on it. A *theta functional* is a bounded linear form `θ` on the model that is invariant
under the operators `ϱ (φ γ)` and normalised so that the mean of `|θ (ϱ x e)|²` over `x ∈ W / Λ`
is `1`. This file proves:

* *summation*: for bounded forms `ℓ`, `ℓ'` invariant under `ϱ (φ γ)` and `c` the mean of
  `ℓ (ϱ x e) · conj (ℓ' (ϱ x e))`, the series `Σ_γ c · ⟨f', ϱ (φ γ) f⟩` converges absolutely to
  `ℓ f · conj (ℓ' f')`;
* *existence and uniqueness*: theta functionals exist, and every invariant bounded form is the
  multiple of a theta functional `θ` by the mean of `ℓ (ϱ x e) · conj (θ (ϱ x e))`;
* *theta functions*: for a theta functional `θ`, `f` is determined by `x ↦ θ (ϱ x f)`, this
  function satisfies `θ (ϱ (x + φ γ) f) = β x (φ γ) · θ (ϱ x f)`, and `⟨f, f'⟩` is the mean of
  `θ (ϱ x f') · conj (θ (ϱ x f))`.

The proof of the summation formula is Fourier inversion at `0` on the compact group `W / Λ`
(`AddChar.hasSum_addChar_mul`) for the function `x ↦ ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))`, whose
Fourier coefficients are `c · ⟨f', ϱ (φ γ) f⟩` by Schur's lemma for the invariant form obtained by
averaging over `W / Λ` (`TauCeti.ReproducingModel.integral_form_eq_mul_innerSL`). The coefficients
are summable by Wiener's bound (`TauCeti.ReproducingModel.exists_isCompact_tsum_enorm_le`).
Existence follows by averaging the coefficients `⟨u, ϱ (φ γ) f⟩` over the lattice.

## Main definitions

* `TauCeti.HeisenbergDatum.IsSelfDualLattice`: self-dual lattices of a Heisenberg datum, and
  `TauCeti.HeisenbergDatum.IsSelfDualLattice.characterFamily`: the characters `x ↦ β (φ γ) x²` of
  `W / φ(I)`.
* `TauCeti.ReproducingModel.IsLatticeInvariant`: bounded forms invariant under `ϱ (φ γ)`.
* `TauCeti.ReproducingModel.IsThetaFunctional`: theta functionals.
* `TauCeti.ReproducingModel.latticeSum`: the invariant form `f ↦ Σ_γ ⟨u, ϱ (φ γ) f⟩`.

## Main results

* `TauCeti.ReproducingModel.IsLatticeInvariant.hasSum_mul_innerSL`,
  `TauCeti.ReproducingModel.IsThetaFunctional.hasSum_innerSL`: the summation formula.
* `TauCeti.ReproducingModel.IsLatticeInvariant.apply_heisenbergRep_add`: quasi-periodicity.
* `TauCeti.ReproducingModel.exists_isThetaFunctional`: theta functionals exist.
* `TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`: invariant bounded forms are multiples of a
  theta functional.
* `TauCeti.ReproducingModel.IsThetaFunctional.injective_apply_heisenbergRep`: a vector is
  determined by its theta function.
* `TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`: the inner product is the mean of
  the product of theta functions.

## Attribution

Adapted from `New.Space.IsRatInvariant`, `New.Space.IsThetaFunctional`,
`New.Space.summable_modelInner`, `New.Space.IsRatInvariant.isContPeriodic`,
`New.Space.IsRatInvariant.quotMean_eq_mul_modelInner`, `New.Space.IsRatInvariant.hasSum_modelInner`,
`New.Space.exists_isThetaFunctional`, `New.Space.IsThetaFunctional.exists_eq_apply_smul`,
`New.Space.IsThetaFunctional.eq_smul`, `New.Space.IsThetaFunctional.injective_apply_heisenbergOp`,
`New.Space.isDualFamily_beta_sq`,
`New.Space.apply_vecAtPoint_add` and `New.Space.dataInner_eq_quotMean` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There they are stated for the lattice `x⁻¹ E^n` of a
hermitian space over a CM field; here they are stated for a self-dual lattice of any Heisenberg
datum.

## References

The theory of theta functionals formalised here (existence and uniqueness up to a scalar, the
summation formula, and the reading of a vector as its theta function) is due to Weil and Mumford:

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
* D. Mumford, *On the equations defining abelian varieties. I*, Invent. Math. 1 (1966), 287–354.
* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983.
-/

public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {I : Type*} [AddCommGroup I]

namespace HeisenbergDatum

/-- A **self-dual lattice** of a Heisenberg datum `β`, parametrised by `φ : I →+ W`: the image
`Λ = φ(I)` is isotropic for `β`, the characters `x ↦ β (φ γ) x ²` of `W` (trivial on `Λ`) have
common kernel `Λ` and are pairwise distinct, and `φ` has finite preimages of compact sets. -/
structure IsSelfDualLattice (β : HeisenbergDatum W) (φ : I →+ W) : Prop where
  /-- `Λ` is isotropic: `β (φ a) (φ b) = 1`. -/
  apply_eq_one (a b : I) : β (φ a) (φ b) = 1
  /-- A point on which all the characters `x ↦ β (φ γ) x ²` are trivial lies in `Λ`. -/
  mem_range_of_forall (x : W) : (∀ γ, β (φ γ) x ^ 2 = 1) → x ∈ φ.range
  /-- Only the character of `γ = 0` is trivial. -/
  eq_zero_of_forall (γ : I) : (∀ x, β (φ γ) x ^ 2 = 1) → γ = 0
  /-- `φ` has finite preimages of compact sets. -/
  finite_preimage (K : Set W) : IsCompact K → (φ ⁻¹' K).Finite

namespace IsSelfDualLattice

variable {β : HeisenbergDatum W} {φ : I →+ W} (hφ : β.IsSelfDualLattice φ)
include hφ

/-- The characters `x ↦ β (φ γ) x ²` are trivial on `Λ`. -/
theorem sq_apply_add (γ : I) (x v : W) (hv : v ∈ φ.range) :
    β (φ γ) (x + v) ^ 2 = β (φ γ) x ^ 2 := by
  obtain ⟨a, rfl⟩ := hv
  rw [map_add_right, hφ.apply_eq_one, mul_one]

/-- The lattice `Λ = φ(I)` is closed: it is the common kernel of the continuous characters
`x ↦ β (φ γ) x ²`. -/
theorem isClosed_range : IsClosed (φ.range : Set W) := by
  have h : (φ.range : Set W) = ⋂ γ, {x | β (φ γ) x ^ 2 = 1} := by
    ext x
    refine ⟨?_, fun hx ↦ hφ.mem_range_of_forall x (Set.mem_iInter.1 hx)⟩
    rintro ⟨a, rfl⟩
    exact Set.mem_iInter.2 fun γ ↦ by simp [hφ.apply_eq_one]
  rw [h]
  exact isClosed_iInter fun γ ↦ isClosed_eq ((β.continuous_apply_apply continuous_const
    continuous_id).pow 2) continuous_const

/-! ### The characters of `W / φ(I)` -/

/-- The character `x ↦ β (φ γ) x²`, read at a representative of the class of `x`. -/
theorem sq_apply_out_mk (γ : I) (x : W) :
    β (φ γ) (Quotient.out (x : W ⧸ φ.range)) ^ 2 = β (φ γ) x ^ 2 :=
  QuotientAddGroup.apply_out_mk (f := fun y ↦ β (φ γ) y ^ 2) (hφ.sq_apply_add γ) x

/-- The character `q ↦ β (φ γ) x²` of `W / φ(I)`, `x` a representative of `q`; a helper for
`characterFamily`. -/
private def character (γ : I) : AddChar (W ⧸ φ.range) Circle where
  toFun q := ⟨β (φ γ) (Quotient.out q) ^ 2, by simp [Submonoid.unitSphere]⟩
  map_zero_eq_one' := Circle.ext <| by
    simpa [← QuotientAddGroup.mk_zero] using hφ.sq_apply_out_mk γ 0
  map_add_eq_mul' q r := by
    have h : q + r = ((Quotient.out q + Quotient.out r : W) : W ⧸ φ.range) := by
      rw [← QuotientAddGroup.add_mk_eq_mk_out_add, QuotientAddGroup.out_eq']
    have key : β (φ γ) (Quotient.out (q + r)) ^ 2 =
        β (φ γ) (Quotient.out q) ^ 2 * β (φ γ) (Quotient.out r) ^ 2 := by
      rw [h, hφ.sq_apply_out_mk, β.map_add_right, mul_pow]
    exact Circle.ext key

/-- The value of the character of `γ` at `q` is `β (φ γ) x²`, `x` the representative of `q`. -/
@[simp]
private theorem coe_character_apply (γ : I) (q : W ⧸ φ.range) :
    (hφ.character γ q : ℂ) = β (φ γ) (Quotient.out q) ^ 2 :=
  (rfl)

/-- The characters `q ↦ β (φ γ) x²` of `W / φ(I)`, `x` a representative of `q`, as a family
indexed by the group `I`. -/
def characterFamily : AddChar I (AddChar (W ⧸ φ.range) Circle) where
  toFun := hφ.character
  map_zero_eq_one' := DFunLike.ext _ _ fun q ↦ Circle.ext <| by simp
  map_add_eq_mul' a b := DFunLike.ext _ _ fun q ↦ Circle.ext <| by
    simp [β.map_add_left, mul_pow]

/-- The value of the character of `γ` at `q` is `β (φ γ) x²`, `x` the representative of `q`. -/
@[simp]
theorem coe_characterFamily_apply (γ : I) (q : W ⧸ φ.range) :
    (hφ.characterFamily γ q : ℂ) = β (φ γ) (Quotient.out q) ^ 2 :=
  (rfl)

/-- The characters of `W / φ(I)` are continuous. -/
theorem continuous_characterFamily_apply (γ : I) :
    Continuous (hφ.characterFamily γ) :=
  (QuotientAddGroup.continuous_apply_out
    ((β.continuous_apply_apply continuous_const continuous_id).pow 2)
    (hφ.sq_apply_add γ)).subtype_mk _

/-- The characters of `W / φ(I)` separate points. -/
theorem eq_zero_of_forall_characterFamily_eq_one (q : W ⧸ φ.range)
    (hq : ∀ γ, hφ.characterFamily γ q = 1) : q = 0 := by
  rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq_zero_iff]
  exact hφ.mem_range_of_forall _ fun γ ↦ by simpa [Circle.ext_iff] using hq γ

/-- The characters of `W / φ(I)` are pairwise distinct. -/
theorem injective_characterFamily : Function.Injective hφ.characterFamily := by
  intro a b hab
  refine sub_eq_zero.1 (hφ.eq_zero_of_forall _ fun x ↦ ?_)
  have h : β (φ a) x ^ 2 = β (φ b) x ^ 2 := by
    simpa [Circle.ext_iff, hφ.sq_apply_out_mk] using DFunLike.congr_fun hab (x : W ⧸ φ.range)
  rw [map_sub, β.map_sub_left, mul_pow, h, ← mul_pow, β.apply_mul_apply_swap, one_pow]

end IsSelfDualLattice

end HeisenbergDatum

namespace ReproducingModel

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [PolishSpace W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ}
  [μ.IsAddHaarMeasure] [he : β.IsVacuum μ e] {φ : I →+ W}

/-! ### Invariant forms and theta functionals -/

variable (φ) in
/-- A bounded form `ℓ` on the reproducing model is **invariant under the lattice** `φ(I)` when
`ℓ (ϱ (φ γ) v) = ℓ v` for every `γ` and `v`. -/
def IsLatticeInvariant (ℓ : ReproducingModel β μ e →L[ℂ] ℂ) : Prop :=
  ∀ γ v, ℓ (heisenbergRep (φ γ) v) = ℓ v

variable (φ) in
/-- A **theta functional** for the lattice `φ(I)` and the measure `ν` on `W / φ(I)`: a bounded
form `θ` invariant under the lattice with `∫ ‖θ (ϱ x e)‖² dν(x) = 1`, the integrand being
evaluated at a representative `x` of each class. -/
structure IsThetaFunctional (ν : Measure (W ⧸ φ.range)) (θ : ReproducingModel β μ e →L[ℂ] ℂ) :
    Prop where
  /-- A theta functional is invariant under the lattice. -/
  isLatticeInvariant : IsLatticeInvariant φ θ
  /-- The mean of `‖θ (ϱ x e)‖²` over `W / φ(I)` is `1`. -/
  integral_norm_sq_eq_one : ∫ q, ‖θ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν = 1

namespace IsLatticeInvariant

variable {ℓ ℓ' : ReproducingModel β μ e →L[ℂ] ℂ}

/-- **Quasi-periodicity**: for a form invariant under the lattice,
`ℓ (ϱ (x + φ γ) v) = β x (φ γ) · ℓ (ϱ x v)`. -/
theorem apply_heisenbergRep_add (hℓ : IsLatticeInvariant φ ℓ) (γ : I) (x : W)
    (v : ReproducingModel β μ e) :
    ℓ (heisenbergRep (x + φ γ) v) = β x (φ γ) * ℓ (heisenbergRep x v) := by
  have h := congrArg ℓ (heisenbergRep.apply_apply (φ γ) x v)
  rw [hℓ, map_smul, smul_eq_mul, add_comm] at h
  rw [h, ← mul_assoc, β.apply_mul_apply_swap, one_mul]

/-- For forms `ℓ`, `ℓ'` invariant under the lattice, `x ↦ ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))` is
invariant under translation by the lattice. -/
theorem apply_mul_conj_add (hℓ : IsLatticeInvariant φ ℓ) (hℓ' : IsLatticeInvariant φ ℓ')
    (f f' : ReproducingModel β μ e) (x v : W) (hv : v ∈ φ.range) :
    ℓ (heisenbergRep (x + v) f) * conj (ℓ' (heisenbergRep (x + v) f')) =
      ℓ (heisenbergRep x f) * conj (ℓ' (heisenbergRep x f')) := by
  obtain ⟨γ, rfl⟩ := hv
  rw [hℓ.apply_heisenbergRep_add, hℓ'.apply_heisenbergRep_add, β.mul_mul_conj_mul]

/-- The function `q ↦ ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))`, `x` the representative of `q`, is
continuous on `W / φ(I)`. -/
theorem continuous_apply_mul_conj (hℓ : IsLatticeInvariant φ ℓ) (hℓ' : IsLatticeInvariant φ ℓ')
    (f f' : ReproducingModel β μ e) :
    Continuous fun q : W ⧸ φ.range ↦
      ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ' (heisenbergRep (Quotient.out q) f')) :=
  QuotientAddGroup.continuous_apply_out
    ((ℓ.continuous.comp (heisenbergRep.continuous_apply_apply continuous_id continuous_const)).mul
      (Complex.continuous_conj.comp
        (ℓ'.continuous.comp (heisenbergRep.continuous_apply_apply continuous_id continuous_const))))
    (hℓ.apply_mul_conj_add hℓ' f f')

variable [LocallyCompactSpace W] [CompactSpace (W ⧸ φ.range)] {ν : Measure (W ⧸ φ.range)}
  [IsFiniteMeasure ν] [ν.IsAddRightInvariant]

/-- **The mean of an invariant pair of forms**: for a closed lattice `φ(I)` and forms `ℓ`, `ℓ'`
invariant under it, the mean over `W / φ(I)` of `ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))` is `c · ⟨f', f⟩`,
where `c` is the same mean for `f = f' = e`. -/
theorem integral_eq_mul_innerSL (hφ : IsClosed (φ.range : Set W)) (hℓ : IsLatticeInvariant φ ℓ)
    (hℓ' : IsLatticeInvariant φ ℓ') (f f' : ReproducingModel β μ e) :
    ∫ q, ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ' (heisenbergRep (Quotient.out q) f')) ∂ν =
      (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν) * innerSL f' f := by
  have := hφ
  -- Schur's lemma for the forms `(v, w) ↦ conj (ℓ' (ϱ x v)) · ℓ (ϱ x w)`.
  let B (q : W ⧸ φ.range) : ReproducingModel β μ e →L⋆[ℂ] ReproducingModel β μ e →L[ℂ] ℂ :=
    (_root_.innerSL ℂ (E := ℂ)).bilinearComp (ℓ' ∘L heisenbergRep (Quotient.out q))
      (ℓ ∘L heisenbergRep (Quotient.out q))
  have hB (q : W ⧸ φ.range) (v w : ReproducingModel β μ e) :
      B q v w =
        ℓ (heisenbergRep (Quotient.out q) w) * conj (ℓ' (heisenbergRep (Quotient.out q) v)) := by
    simp [B, mul_comm]
  have h := integral_form_eq_mul_innerSL (ν := ν) B
    (fun v w ↦ by
      simpa only [hB] using (hℓ.continuous_apply_mul_conj hℓ' w v).integrable_of_compactSpace)
    (fun x v w ↦ ?_) f' f
  · simpa only [hB] using h
  -- Invariance: the factors `β (x', x)` cancel, and the mean is invariant under translation.
  simp only [hB]
  have h_shift (q : W ⧸ φ.range) :
      ℓ (heisenbergRep (Quotient.out q) (heisenbergRep x w)) *
          conj (ℓ' (heisenbergRep (Quotient.out q) (heisenbergRep x v))) =
        ℓ (heisenbergRep (Quotient.out (q + (x : W ⧸ φ.range))) w) *
          conj (ℓ' (heisenbergRep (Quotient.out (q + (x : W ⧸ φ.range))) v)) := by
    rw [heisenbergRep.apply_apply, heisenbergRep.apply_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, β.mul_mul_conj_mul, QuotientAddGroup.add_mk_eq_mk_out_add,
      QuotientAddGroup.apply_out_mk
        (f := fun y ↦ ℓ (heisenbergRep y w) * conj (ℓ' (heisenbergRep y v)))
        (hℓ.apply_mul_conj_add hℓ' w v)]
  simp only [h_shift]
  exact integral_add_right_eq_self (fun q : W ⧸ φ.range ↦
    ℓ (heisenbergRep (Quotient.out q) w) * conj (ℓ' (heisenbergRep (Quotient.out q) v))) _

end IsLatticeInvariant

/-! ### Summability of the lattice coefficients -/

variable [LocallyCompactSpace W]

/-- **Wiener's bound for a lattice**: for `φ` with finite preimages of compact sets and `u` in the
model, the coefficients `⟨u, ϱ (φ γ) f⟩` are absolutely summable, with sum of norms at most
`C · ‖f‖` for a constant `C` that depends only on `u`. -/
theorem exists_summable_norm_innerSL_and_tsum_le (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (u : ReproducingModel β μ e) :
    ∃ C : ℝ, ∀ f : ReproducingModel β μ e,
      Summable (fun γ ↦ ‖innerSL u (heisenbergRep (φ γ) f)‖) ∧
        ∑' γ, ‖innerSL u (heisenbergRep (φ γ) f)‖ ≤ C * ‖f‖ := by
  obtain ⟨B, hB, M, hM⟩ := exists_isCompact_tsum_enorm_le (μ₁ := μ) (innerSL u)
    (u := vacuum) (by rw [vacuum_apply_zero]; exact one_ne_zero) (ContinuousAddMonoidHom.id W)
    u.integrable id fun z x ↦ by
      rw [innerSL_heisenbergRep_vacuum_right, RCLike.eNorm_conj]
      rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (φ ⁻¹' B).encard = N :=
    ⟨_, ((hφ B hB).cast_ncard_eq).symm⟩
  refine ⟨N * M, fun f ↦ ?_⟩
  have h := hM φ f
  simp only [ContinuousAddMonoidHom.id_toFun, hN, eNorm_eq_nnNorm] at h
  have hs : Summable fun γ ↦ ‖innerSL u (heisenbergRep (φ γ) f)‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)) h)
  refine ⟨NNReal.summable_coe.2 hs, ?_⟩
  rw [← ENNReal.coe_tsum hs] at h
  have h' := NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 (h.trans_eq (by norm_cast)))
  push_cast [NNReal.coe_tsum] at h'
  exact h'

/-- For `φ` with finite preimages of compact sets, the coefficients `⟨u, ϱ (φ γ) f⟩` are
absolutely summable. -/
theorem summable_norm_innerSL (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (u f : ReproducingModel β μ e) :
    Summable fun γ ↦ ‖innerSL u (heisenbergRep (φ γ) f)‖ :=
  ((exists_summable_norm_innerSL_and_tsum_le hφ u).choose_spec f).1

/-- The **lattice sum** of `u` in the model, for `φ` with finite preimages of compact sets: the
bounded form `f ↦ Σ_γ ⟨u, ϱ (φ γ) f⟩`. It is invariant under the lattice when the lattice is
isotropic (`isLatticeInvariant_latticeSum`). -/
def latticeSum (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite) (u : ReproducingModel β μ e) :
    ReproducingModel β μ e →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := ∑' γ, innerSL u (heisenbergRep (φ γ) f)
      map_add' f g := by
        simp only [map_add]
        exact (summable_norm_innerSL hφ u f).of_norm.tsum_add
          (summable_norm_innerSL hφ u g).of_norm
      map_smul' c f := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
    (exists_summable_norm_innerSL_and_tsum_le hφ u).choose fun f ↦
      (norm_tsum_le_tsum_norm (summable_norm_innerSL hφ u f)).trans
        ((exists_summable_norm_innerSL_and_tsum_le hφ u).choose_spec f).2

/-- The lattice sum of `u` at `f` is `Σ_γ ⟨u, ϱ (φ γ) f⟩`. -/
@[simp]
theorem latticeSum_apply (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (u f : ReproducingModel β μ e) :
    latticeSum hφ u f = ∑' γ, innerSL u (heisenbergRep (φ γ) f) :=
  (rfl)

/-- For an isotropic lattice, the lattice sum of `u` is invariant under the lattice: translating by
`φ a` reindexes the series, the factors `β (φ γ) (φ a)` being `1`. -/
theorem isLatticeInvariant_latticeSum (hφ : ∀ K, IsCompact K → (φ ⁻¹' K).Finite)
    (hβ : ∀ a b, β (φ a) (φ b) = 1) (u : ReproducingModel β μ e) :
    IsLatticeInvariant φ (latticeSum hφ u) := fun a f ↦ by
  simp only [latticeSum_apply, heisenbergRep.apply_apply, hβ, one_smul, ← map_add]
  exact (Equiv.addRight a).tsum_eq fun γ ↦ innerSL u (heisenbergRep (φ γ) f)

/-! ### The summation formula -/

variable [CompactSpace (W ⧸ φ.range)] {ν : Measure (W ⧸ φ.range)} [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant]

omit [LocallyCompactSpace W] [CompactSpace (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- The mean of `ℓ (ϱ x f) · conj (ℓ (ϱ x f))` is the mean of `‖ℓ (ϱ x f)‖²`, as a complex
number. -/
theorem integral_mul_conj_self (ℓ : ReproducingModel β μ e →L[ℂ] ℂ) (f : ReproducingModel β μ e) :
    ∫ q, ℓ (heisenbergRep (Quotient.out q) f) * conj (ℓ (heisenbergRep (Quotient.out q) f)) ∂ν =
      ((∫ q, ‖ℓ (heisenbergRep (Quotient.out q) f)‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj']
  exact_mod_cast integral_complex_ofReal

namespace IsLatticeInvariant

variable {ℓ ℓ' : ReproducingModel β μ e →L[ℂ] ℂ}

/-- **The summation formula.** For bounded forms `ℓ`, `ℓ'` invariant under the lattice, let `c`
be the mean over `W / φ(I)` of `ℓ (ϱ x e) · conj (ℓ' (ϱ x e))`. Then
`Σ_γ c · ⟨f', ϱ (φ γ) f⟩ = ℓ f · conj (ℓ' f')`, the series converging absolutely. -/
theorem hasSum_mul_innerSL (hφ : β.IsSelfDualLattice φ) (hℓ : IsLatticeInvariant φ ℓ)
    (hℓ' : IsLatticeInvariant φ ℓ') (f f' : ReproducingModel β μ e) :
    HasSum (fun γ ↦ (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν) * innerSL f' (heisenbergRep (φ γ) f))
      (ℓ f * conj (ℓ' f')) := by
  have := hφ.isClosed_range
  -- Fourier inversion at `0` for `x ↦ ℓ (ϱ x f) · conj (ℓ' (ϱ x f'))`.
  have h := (hφ.characterFamily).hasSum_addChar_mul ν hφ.continuous_characterFamily_apply
    hφ.injective_characterFamily hφ.eq_zero_of_forall_characterFamily_eq_one
    (hℓ.continuous_apply_mul_conj hℓ' f f')
    ((summable_norm_innerSL hφ.finite_preimage f' f).of_norm.mul_left
      (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
        conj (ℓ' (heisenbergRep (Quotient.out q) vacuum)) ∂ν)) (fun γ ↦ ?_) 0
  · have h_val := QuotientAddGroup.apply_out_mk
      (f := fun y ↦ ℓ (heisenbergRep y f) * conj (ℓ' (heisenbergRep y f')))
      (hℓ.apply_mul_conj_add hℓ' f f') (0 : W)
    rw [QuotientAddGroup.mk_zero] at h_val
    simpa [h_val] using h
  -- The coefficient at `γ` is the mean for the pair `ϱ (φ γ) f`, `f'`.
  rw [← hℓ.integral_eq_mul_innerSL hφ.isClosed_range hℓ']
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply, map_neg, β.neg_apply,
    heisenbergRep.apply_apply, map_smul, smul_eq_mul, hℓ.apply_heisenbergRep_add]
  ring

/-- **Normalisation.** A nonzero form `ℓ` invariant under the lattice, multiplied by the inverse
square root of the mean of `‖ℓ (ϱ x e)‖²` over `W / φ(I)`, is a theta functional. -/
theorem isThetaFunctional_smul (hφ : β.IsSelfDualLattice φ) (hℓ : IsLatticeInvariant φ ℓ)
    (h_ne : ℓ ≠ 0) :
    IsThetaFunctional φ ν
      (((√(∫ q, ‖ℓ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν))⁻¹ : ℂ) • ℓ) := by
  have hm : ∫ q, ‖ℓ (heisenbergRep (Quotient.out q) vacuum)‖ ^ 2 ∂ν ≠ 0 := fun hm ↦
    h_ne <| ContinuousLinearMap.ext fun f ↦ by
      have h := (hℓ.hasSum_mul_innerSL (ν := ν) hφ hℓ f f).tsum_eq
      rw [integral_mul_conj_self, hm] at h
      have h' : (‖ℓ f‖ : ℂ) ^ 2 = 0 := by simpa [Complex.mul_conj', eq_comm] using h
      simpa using h'
  have hm_pos := (integral_nonneg fun _ ↦ by positivity).lt_of_ne' hm
  refine { isLatticeInvariant := fun γ v ↦ by simp [hℓ γ v], integral_norm_sq_eq_one := ?_ }
  simp only [_root_.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hm_pos.le, integral_const_mul]
  exact inv_mul_cancel₀ hm

end IsLatticeInvariant

/-- **Existence of theta functionals**: for a self-dual lattice `φ(I)` with `W / φ(I)` compact,
and a right-invariant probability measure `ν` on `W / φ(I)`, there is a theta functional. -/
theorem exists_isThetaFunctional (hφ : β.IsSelfDualLattice φ) :
    ∃ θ : ReproducingModel β μ e →L[ℂ] ℂ, IsThetaFunctional φ ν θ := by
  have := hφ.isClosed_range
  -- Some lattice sum `f ↦ Σ_γ ⟨ϱ x e, ϱ (φ γ) f⟩` is nonzero: otherwise its value at `ϱ x e`,
  -- a Fourier series in `x` with constant term `e 0 = 1`, would vanish identically.
  obtain ⟨x, hx⟩ : ∃ x : W, latticeSum hφ.finite_preimage (heisenbergRep x vacuum) ≠ 0 := by
    by_contra! h_zero
    -- At `x`, the series is `Σ_γ β (φ γ) x² · e (-φ γ)`.
    have h_series (q : W ⧸ φ.range) : ∑' γ, (hφ.characterFamily γ q : ℂ) • e (-φ γ) = 0 := by
      have h := DFunLike.congr_fun (h_zero (Quotient.out q))
        (heisenbergRep (Quotient.out q) (vacuum : ReproducingModel β μ e))
      rw [latticeSum_apply, _root_.zero_apply] at h
      rw [← h]
      refine tsum_congr fun γ ↦ ?_
      rw [innerSL_heisenbergRep_vacuum, heisenbergRep_apply, heisenbergRep_apply, vacuum_apply,
        HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply, β.map_sub_right,
        β.apply_self, one_mul, sub_sub_cancel_left, smul_eq_mul]
      ring
    -- Its mean is its constant term `e 0 = 1`.
    have h_mean := AddChar.tsum_eq_integral_tsum_smul ν
      (fun γ ↦ (hφ.continuous_characterFamily_apply γ).subtypeVal.aestronglyMeasurable)
      (c := fun γ ↦ e (-φ γ)) ?_ (S := {0})
      fun γ ↦ hφ.injective_characterFamily.eq_iff' (AddChar.map_zero_eq_one _)
    · simp only [h_series, integral_zero] at h_mean
      simp [he.apply_zero] at h_mean
    · refine (summable_norm_innerSL hφ.finite_preimage (vacuum : ReproducingModel β μ e)
        vacuum).congr fun γ ↦ ?_
      rw [innerSL_vacuum, heisenbergRep_apply, β.apply_zero, one_mul, vacuum_apply, zero_sub]
  exact ⟨_, (isLatticeInvariant_latticeSum hφ.finite_preimage hφ.apply_eq_one
    _).isThetaFunctional_smul hφ hx⟩

namespace IsThetaFunctional

variable {ℓ θ : ReproducingModel β μ e →L[ℂ] ℂ}

omit [LocallyCompactSpace W] [CompactSpace (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- For a theta functional `θ`, the mean of `θ (ϱ x e) · conj (θ (ϱ x e))` is `1`. -/
theorem integral_mul_conj_eq_one (hθ : IsThetaFunctional φ ν θ) :
    ∫ q, θ (heisenbergRep (Quotient.out q) vacuum) *
      conj (θ (heisenbergRep (Quotient.out q) vacuum)) ∂ν = 1 := by
  rw [integral_mul_conj_self, hθ.integral_norm_sq_eq_one, Complex.ofReal_one]

omit [LocallyCompactSpace W] [CompactSpace (W ⧸ φ.range)] [IsProbabilityMeasure ν]
  [ν.IsAddRightInvariant] in
/-- A theta functional is nonzero. -/
theorem ne_zero (hθ : IsThetaFunctional φ ν θ) : θ ≠ 0 := by
  rintro rfl
  simpa using hθ.integral_norm_sq_eq_one

/-- **The summation formula for a theta functional**:
`Σ_γ ⟨f', ϱ (φ γ) f⟩ = θ f · conj (θ f')`, the series converging absolutely. -/
theorem hasSum_innerSL (hφ : β.IsSelfDualLattice φ) (hθ : IsThetaFunctional φ ν θ)
    (f f' : ReproducingModel β μ e) :
    HasSum (fun γ ↦ innerSL f' (heisenbergRep (φ γ) f)) (θ f * conj (θ f')) := by
  simpa [hθ.integral_mul_conj_eq_one] using
    hθ.isLatticeInvariant.hasSum_mul_innerSL (ν := ν) hφ hθ.isLatticeInvariant f f'

/-- **Uniqueness of theta functionals**: a bounded form `ℓ` invariant under the lattice is the
multiple of a theta functional `θ` by the mean of `ℓ (ϱ x e) · conj (θ (ϱ x e))`. -/
theorem eq_smul (hφ : β.IsSelfDualLattice φ) (hθ : IsThetaFunctional φ ν θ)
    (hℓ : IsLatticeInvariant φ ℓ) :
    ℓ = (∫ q, ℓ (heisenbergRep (Quotient.out q) vacuum) *
      conj (θ (heisenbergRep (Quotient.out q) vacuum)) ∂ν) • θ := by
  obtain ⟨u, hu⟩ : ∃ u, θ u ≠ 0 := by
    by_contra! h
    exact hθ.ne_zero (ContinuousLinearMap.ext h)
  ext f
  -- Compare the summation formulas of the pairs `ℓ, θ` and `θ, θ` at `f`, `u`.
  have h := (hℓ.hasSum_mul_innerSL (ν := ν) hφ hθ.isLatticeInvariant f u).unique
    ((hθ.hasSum_innerSL hφ f u).mul_left _)
  rw [_root_.smul_apply, smul_eq_mul]
  exact mul_right_cancel₀ ((map_ne_zero _).2 hu) (h.trans (mul_assoc ..).symm)

omit [IsProbabilityMeasure ν] in
/-- For a closed lattice `φ(I)`, a finite right-invariant measure `ν` and a theta functional `θ`,
`⟨f, f'⟩` is the mean of `θ (ϱ x f') · conj (θ (ϱ x f))`. -/
theorem innerSL_eq_integral [IsFiniteMeasure ν] (hφ : IsClosed (φ.range : Set W))
    (hθ : IsThetaFunctional φ ν θ) (f f' : ReproducingModel β μ e) :
    innerSL f f' = ∫ q, θ (heisenbergRep (Quotient.out q) f') *
      conj (θ (heisenbergRep (Quotient.out q) f)) ∂ν := by
  rw [hθ.isLatticeInvariant.integral_eq_mul_innerSL hφ hθ.isLatticeInvariant,
    hθ.integral_mul_conj_eq_one, one_mul]

omit [IsProbabilityMeasure ν] in
/-- **Theta functions determine vectors**: for a closed lattice `φ(I)`, a finite right-invariant
measure `ν` and a theta functional `θ`, a vector `f` of the model is determined by its theta
function `x ↦ θ (ϱ x f)`. -/
theorem injective_apply_heisenbergRep [IsFiniteMeasure ν] (hφ : IsClosed (φ.range : Set W))
    (hθ : IsThetaFunctional φ ν θ) :
    Function.Injective fun (f : ReproducingModel β μ e) (x : W) ↦ θ (heisenbergRep x f) := by
  intro f₁ f₂ h
  rw [← sub_eq_zero]
  refine eq_zero_of_innerSL_self ?_
  have h_zero (x : W) : θ (heisenbergRep x (f₁ - f₂)) = 0 := by
    simp [congr_fun h x]
  rw [hθ.innerSL_eq_integral hφ]
  simp only [h_zero, zero_mul, integral_zero]

end IsThetaFunctional

end ReproducingModel

end TauCeti
