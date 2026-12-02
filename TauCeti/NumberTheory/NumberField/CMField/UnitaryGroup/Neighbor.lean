/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.NumberTheory.NumberField.CMField.NeighborSteps
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection

/-!
# Neighbour vectors of a finite adelic unitary lattice

A neighbour vector at a finite place `w` (`IsDedekindDomain.HeightOneSpectrum.IsNeighborVector`)
is supported at `w`, has a simple pole there (`Valued.v (x i w) ≤ WithZero.exp 1` for all `i`,
with some coordinate nonintegral), and has integral hermitian norm. Multiplying by any uniformizer
`π` at `w` and reducing modulo the maximal ideal gives a nonzero residue vector whose projective
line `IsNeighborVector.residueLine` in `ℙ k_w (ι → k_w)` is independent of the choice of `π`
(`IsNeighborVector.residueLine_eq_mk`).

Every nonintegral element of the finite adelic unitary group sends some integral vector to a
neighbour vector (`TauCeti.finiteAdelicUnitaryGroup.exists_isNeighborVector_mulVec`). This is the
starting point of descent towards the standard lattice by neighbours.

The next step of the descent carries the neighbour back into the standard lattice `L = Ôⁿ`. An
element `ρ` of `G_f` maps the neighbour of `x` into `L`
(`TauCeti.finiteAdelicUnitaryGroup.MapsNeighbor`) if `ρ z ∈ L` for every `z ∈ L` with `x* z ∈ Ô`
and `ρ x ∈ L`. Assume given `c₀ ∈ Ô` with `c₀ + conj c₀ = 1` and a unit `ν` of `Ô` with
`conj ν = -ν` (Weil data supply `c₀`, and a primitive fourth root of unity in `E` supplies `ν`).
Then:

* `TauCeti.finiteAdelicUnitaryGroup.exists_mem_supportedOn_mulVec_eq`: for `u` vanishing outside
  a set `S` of places and `c + conj c = conj c * c * (u* u)`, the quasi-reflection
  `z ↦ z - c (u* z) u`, a unitary transvection (`Matrix.unitaryGroupOf.unitaryTransvection`), is
  an element of `G_f` supported on `S`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_mapsNeighbor`: for every neighbour vector `x` at `w`,
  some quasi-reflection supported on `{w, conj w}` maps the neighbour of `x` into `L`. If `x k` has
  a pole at `w` and `y ∈ L` satisfies `y* z = z k` at `w` and `0` elsewhere, it is the
  quasi-reflection in `x + y` with `c = (x k + t)⁻¹`, where `t = c₀ (x* x + y* y) + ν`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_family_mapsNeighbor`: finitely many such elements
  suffice for all neighbour vectors at `w`. They are indexed by the steps `(ℓ, r)` at `w`
  (`IsDedekindDomain.HeightOneSpectrum.neighborSteps`): the line `ℓ` of `x` and the residue `r` of
  `ϖ (b* (c x - b))_w`, for a base neighbour vector `b` on `ℓ` and a unit `c` of `O_w` with
  `c x - b ∈ L` (`IsDedekindDomain.HeightOneSpectrum.IsNeighborVector.exists_single_smul_sub_mem`).
  One element serves all neighbour vectors with the same step, because their neighbours are
  nested (`TauCeti.finiteAdelicUnitaryGroup.MapsNeighbor.of_sub_mem`).

The statements follow Kneser's neighbour method as used in Greenberg and Voight,
*Lattice methods for algebraic modular forms on classical groups* (2014), §5, and
`New.SiegelWeil.exists_isNeighbourVector_mulVec`, `New.SiegelWeil.MapsNeighbour`,
`New.SiegelWeil.exists_quasiReflection`, `New.SiegelWeil.IsNeighbourVector.exists_mapsNeighbour`
and `New.SiegelWeil.exists_family_mapsNeighbour` in `src/Lib/SiegelWeil/NeighbourLattices.lean`
of [ShortProof] (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). The
quasi-reflection, the choice of `x + y` and `t`, the base vectors on lines and the indexing by
residues follow that file; the proof of `exists_isNeighborVector_mulVec` here uses the least
power of a uniformizer making a nonintegral column integral.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing LinearAlgebra.Projectivization

namespace IsDedekindDomain.HeightOneSpectrum

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]

/-- A neighbour vector at a finite place `w`: it is supported at `w`, has pole order at most one
there (`Valued.v (x i w) ≤ WithZero.exp 1`), is not itself integral at `w`, and has integral
hermitian norm. -/
@[mk_iff]
structure IsNeighborVector (w : HeightOneSpectrum (𝓞 E)) (x : ι → 𝔸ᶠ[E]) : Prop where
  /-- The vector vanishes away from `w`. -/
  supported : ∀ v ≠ w, ∀ i, x i v = 0
  /-- The pole at `w` has order at most one. -/
  valuation_le : ∀ i, Valued.v (x i w) ≤ WithZero.exp (1 : ℤ)
  /-- The vector has a pole at `w`. -/
  not_integral : ¬ ∀ i, x i w ∈ w.adicCompletionIntegers E
  /-- The hermitian norm is integral. -/
  integral_norm : star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Testing `w.IsNeighborVector x` against any prescribed uniformizer `π` at `w`: the valuation
bound `Valued.v (x i w) ≤ WithZero.exp 1` is equivalent to `π * x i w ∈ w.adicCompletionIntegers E`.
-/
theorem isNeighborVector_iff_of_valuation_eq {w : HeightOneSpectrum (𝓞 E)}
    {π : w.adicCompletion E} (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) {x : ι → 𝔸ᶠ[E]} :
    w.IsNeighborVector x ↔
      (∀ v ≠ w, ∀ i, x i v = 0) ∧
      (∀ i, π * x i w ∈ w.adicCompletionIntegers E) ∧
      (¬ ∀ i, x i w ∈ w.adicCompletionIntegers E) ∧
      star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have hcoord (i : ι) :
      Valued.v (x i w) ≤ WithZero.exp (1 : ℤ) ↔ π * x i w ∈ w.adicCompletionIntegers E := by
    rw [mem_adicCompletionIntegers, map_mul, hπ, ← WithZero.inv_exp,
      inv_mul_le_one₀ WithZero.exp_pos]
  simp only [isNeighborVector_iff, hcoord]

/-- Multiplying a neighbour vector at `w` by any uniformizer `π` makes every `w`-coordinate
integral. -/
theorem IsNeighborVector.mul_mem_adicCompletionIntegers {w : HeightOneSpectrum (𝓞 E)}
    {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) (i : ι) :
    π * x i w ∈ w.adicCompletionIntegers E :=
  ((isNeighborVector_iff_of_valuation_eq hπ).mp hx).2.1 i

/-- A neighbour vector cannot be zero. -/
theorem IsNeighborVector.ne_zero {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) : x ≠ 0 := fun h ↦ hx.not_integral (by simp [h])

/-- The zero vector is not a neighbour vector. -/
@[simp]
theorem not_isNeighborVector_zero (w : HeightOneSpectrum (𝓞 E)) :
    ¬ w.IsNeighborVector (0 : ι → 𝔸ᶠ[E]) := fun h ↦ h.ne_zero rfl

/-- The reduction of `π • x` at `w` of a neighbour vector `x`, for any uniformizer `π`, is nonzero;
it spans the line `hx.residueLine` of the corresponding neighbour step. -/
theorem IsNeighborVector.residue_ne_zero {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
      ⟨π * x i w, hx.mul_mem_adicCompletionIntegers hπ i⟩) ≠ 0 := by
  intro h
  refine hx.not_integral fun i ↦ ?_
  have hi := congrFun h i
  rw [Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
    ← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff] at hi
  simpa [hπ, mem_adicCompletionIntegers] using hi

/-- The canonical projective line in `ℙ k_w (ι → k_w)` associated to a neighbour vector `x` at `w`,
obtained by multiplying by any uniformizer and reducing modulo the maximal ideal. -/
def IsNeighborVector.residueLine {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) :
    ℙ (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
      (ι → IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
  let h := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  Projectivization.mk _
    (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
      ⟨h.choose * x i w, hx.mul_mem_adicCompletionIntegers h.choose_spec i⟩)
    (hx.residue_ne_zero h.choose_spec)

/-- `IsNeighborVector.residueLine` is independent of the choice of uniformizer: for any `π` with
`Valued.v π = WithZero.exp (-1)`, it equals the line spanned by the residue of `π • x`. -/
theorem IsNeighborVector.residueLine_eq_mk {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    hx.residueLine = Projectivization.mk _
      (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
        ⟨π * x i w, hx.mul_mem_adicCompletionIntegers hπ i⟩)
      (hx.residue_ne_zero hπ) := by
  set π₀ := (w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))).choose
  have hπ₀ : Valued.v π₀ = WithZero.exp (-1 : ℤ) :=
    (w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))).choose_spec
  let π' : (Valued.v : Valuation (w.adicCompletion E) _).valuationSubring :=
    ⟨π, hπ.trans_le (WithZero.exp_le_one_iff.mpr (by decide))⟩
  let π₀' : (Valued.v : Valuation (w.adicCompletion E) _).valuationSubring :=
    ⟨π₀, hπ₀.trans_le (WithZero.exp_le_one_iff.mpr (by decide))⟩
  obtain ⟨u, hu⟩ := Valuation.associated_of_isUniformizer
    (v := (Valued.v : Valuation (w.adicCompletion E) _)) (π₁ := π') (π₂ := π₀')
    (TauCeti.isUniformizer_adicCompletion_iff.mpr hπ)
    (TauCeti.isUniformizer_adicCompletion_iff.mpr hπ₀)
  let u' : w.adicCompletionIntegers E := ⟨u.val.val, u.val.property⟩
  rw [IsNeighborVector.residueLine, Projectivization.mk_eq_mk_iff']
  refine ⟨IsLocalRing.residue (w.adicCompletionIntegers E) u', ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  have hu' : (u' : w.adicCompletion E) * π = π₀ := by
    have h := congrArg (Valued.v : Valuation (w.adicCompletion E) _).valuationSubring.subtype hu
    rw [map_mul] at h
    exact (mul_comm _ _).trans h
  rw [Subring.coe_mul, ← mul_assoc, hu']

/-- Some coordinate of a neighbour vector at `w` has a pole of order exactly one at `w`. -/
theorem IsNeighborVector.exists_valued_eq {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) : ∃ k, Valued.v (x k w) = WithZero.exp (1 : ℤ) := by
  obtain ⟨k, hk⟩ := not_forall.1 hx.not_integral
  refine ⟨k, (hx.valuation_le k).antisymm (not_lt.1 fun h ↦ hk ?_)⟩
  rw [mem_adicCompletionIntegers]
  exact (WithZero.lt_mul_exp_iff_le one_ne_zero).1 (by rwa [one_mul])

/-- Multiplying a neighbour vector at `w` by a finite adele supported at `w` whose component is a
unit of `O_w` gives a neighbour vector at `w`. -/
theorem IsNeighborVector.single_smul {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) {c : w.adicCompletion E} (hc : Valued.v c = 1) :
    w.IsNeighborVector (FiniteAdeleRing.single E w c • x) where
  supported v hv i := by simp [FiniteAdeleRing.single_apply_of_ne hv]
  valuation_le i := by simpa [hc] using hx.valuation_le i
  not_integral h := hx.not_integral fun i ↦ by
    simpa [mem_adicCompletionIntegers, hc] using h i
  integral_norm := by
    have hc' : FiniteAdeleRing.single E w c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
      FiniteAdeleRing.mem_integralAdeles.2 <| (FiniteAdeleRing.single_mem_integralAdeles_iff w).2 <|
        (mem_adicCompletionIntegers _ _ _).2 hc.le
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_mem (star_mem_integralAdeles_iff.2 hc') (mul_mem hc' hx.integral_norm)

/-- Two neighbour vectors at `w` on the same line differ, after multiplying one of them by a unit
`c` of `O_w` placed at `w`, by a vector of the standard lattice `Ôⁿ`. -/
theorem IsNeighborVector.exists_single_smul_sub_mem {w : HeightOneSpectrum (𝓞 E)}
    {x b : ι → 𝔸ᶠ[E]} (hb : w.IsNeighborVector b) (hx : w.IsNeighborVector x)
    (h : hb.residueLine = hx.residueLine) :
    ∃ c : w.adicCompletion E, Valued.v c = 1 ∧
      ∀ i, (FiniteAdeleRing.single E w c • x - b) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  rw [hb.residueLine_eq_mk hπ, hx.residueLine_eq_mk hπ, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective
    (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E))
  have hc1 : Valued.v (c : w.adicCompletion E) = 1 := by
    have hcu : ¬ Valued.v (c : w.adicCompletion E) < 1 := fun hlt ↦ a.ne_zero <| by
      rw [← hc, IsLocalRing.residue_eq_zero_iff]
      exact (Valuation.mem_maximalIdeal_iff _ _).2 hlt
    exact le_antisymm ((mem_adicCompletionIntegers _ _ _).1 c.prop) (not_lt.1 hcu)
  refine ⟨c, hc1, fun i ↦ FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_⟩
  rcases eq_or_ne v w with rfl | hv
  · have hres := congrFun ha i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, ← hc, ← map_mul] at hres
    have hmem : π * ((c : v.adicCompletion E) * x i v) ∈ v.adicCompletionIntegers E := by
      rw [mul_left_comm]
      exact mul_mem c.prop (hx.mul_mem_adicCompletionIntegers hπ i)
    have := (residue_mul_eq_residue_mul_iff hπ hmem (hb.mul_mem_adicCompletionIntegers hπ i)).1
      (by rw [← hres]; congr 1; ext1; simp only [MulMemClass.coe_mul]; ring)
    simpa using this
  · simp [FiniteAdeleRing.single_apply_of_ne hv, hx.supported v hv i, hb.supported v hv i]

/-- Let `x` be a neighbour vector at `w` whose coordinate `x k` has valuation `exp 1` at `w`, and
let `t ∈ Ô` agree with a unit `ν` of `Ô` away from `w`. Then `x k + t` has an inverse `c ∈ Ô`, and
`c x ∈ Ôⁿ`. -/
private theorem IsNeighborVector.exists_mul_add_eq_one {w : HeightOneSpectrum (𝓞 E)}
    {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x) {k : ι}
    (hk : Valued.v (x k w) = WithZero.exp (1 : ℤ)) {t : 𝔸ᶠ[E]}
    (ht : t ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ}
    (htν : ∀ v ≠ w, t v = ((ν : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v) :
    ∃ c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E, c * (x k + t) = 1 ∧
      ∀ i, (c • x) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  -- The inverse is `(x k + t)⁻¹` at `w` and `ν⁻¹` at the other places.
  set νi : 𝔸ᶠ[E] := (((ν⁻¹ : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ) :
    FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) with hνi
  have hνi_mem : νi ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := SetLike.coe_mem _
  have hνi_mul : νi * ((ν : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = 1 := by
    rw [hνi, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
  have hlt : Valued.v (t w) < Valued.v (x k w) := by
    rw [hk]
    exact ((mem_adicCompletionIntegers _ _ _).1
      (FiniteAdeleRing.mem_integralAdeles.1 ht w)).trans_lt (WithZero.one_lt_exp_iff.2 one_pos)
  have hd : Valued.v (x k w + t w) = WithZero.exp (1 : ℤ) :=
    (Valuation.map_add_eq_of_lt_left _ hlt).trans hk
  have hd0 : x k w + t w ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by rw [← hd, h, map_zero])
  have hdi : (x k w + t w)⁻¹ ∈ w.adicCompletionIntegers E := by
    rw [mem_adicCompletionIntegers, map_inv₀, hd, ← WithZero.exp_neg]
    exact WithZero.exp_le_one_iff.2 (by norm_num)
  refine ⟨FiniteAdeleRing.single E w ((x k w + t w)⁻¹ - νi w) + νi,
    add_mem (FiniteAdeleRing.mem_integralAdeles.2 <|
      (FiniteAdeleRing.single_mem_integralAdeles_iff w).2 <|
        sub_mem hdi (FiniteAdeleRing.mem_integralAdeles.1 hνi_mem w)) hνi_mem, ?_, fun i ↦ ?_⟩
  · ext v
    rcases eq_or_ne v w with rfl | hv
    · simp [hd0]
    · have h := congrArg (fun a : 𝔸ᶠ[E] ↦ a v) hνi_mul
      simp only [FiniteAdeleRing.mul_apply, FiniteAdeleRing.one_apply] at h
      simp only [FiniteAdeleRing.mul_apply, FiniteAdeleRing.add_apply, FiniteAdeleRing.one_apply,
        FiniteAdeleRing.single_apply_of_ne hv, zero_add, hx.supported v hv k, htν v hv, h]
  · refine FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_
    rcases eq_or_ne v w with rfl | hv
    · rw [mem_adicCompletionIntegers]
      simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply,
        FiniteAdeleRing.add_apply, FiniteAdeleRing.single_apply_self, sub_add_cancel,
        Valuation.map_mul, map_inv₀, hd]
      exact inv_mul_le_one₀ WithZero.exp_pos |>.2 (hx.valuation_le i)
    · simp [hx.supported v hv i]

/-- For neighbour vectors `b` and `x` at `w`, the finite adele `b* (x - b)` vanishes away from
`w`. -/
private theorem IsNeighborVector.star_dotProduct_sub_apply_eq_zero {w : HeightOneSpectrum (𝓞 E)}
    {x b : ι → 𝔸ᶠ[E]} (hb : w.IsNeighborVector b) (hx : w.IsNeighborVector x)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ≠ w) : (star b ⬝ᵥ (x - b)) v = 0 := by
  rw [← FiniteAdeleRing.proj_apply, dotProduct, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp [FiniteAdeleRing.proj_apply, hx.supported v hv i, hb.supported v hv i]

/-- For a neighbour vector `b` at `w` and `x` with `x - b ∈ Ôⁿ`, the component at `w` of
`b* (x - b)` has a pole of order at most one: `ϖ (b* (x - b))_w ∈ O_w` for `ϖ` of valuation
`exp (-1)`. -/
private theorem IsNeighborVector.mul_star_dotProduct_sub_apply_mem {w : HeightOneSpectrum (𝓞 E)}
    {x b : ι → 𝔸ᶠ[E]} (hb : w.IsNeighborVector b)
    (h : ∀ i, (x - b) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    π * (star b ⬝ᵥ (x - b)) w ∈ w.adicCompletionIntegers E := by
  have hb_le (i : ι) (v : HeightOneSpectrum (𝓞 E)) :
      Valued.v (b i v) ≤ WithZero.exp (1 : ℤ) := by
    rcases eq_or_ne v w with rfl | hv
    · exact hb.valuation_le i
    · simp [hb.supported v hv i]
  have hle : Valued.v ((star b ⬝ᵥ (x - b)) w) ≤ WithZero.exp (1 : ℤ) := by
    rw [← FiniteAdeleRing.proj_apply, dotProduct, map_sum]
    refine Valuation.map_sum_le _ fun i _ ↦ ?_
    simp only [map_mul, FiniteAdeleRing.proj_apply, Pi.star_apply,
      FiniteAdeleRing.valued_star_apply]
    exact (mul_le_mul' (hb_le i _) ((mem_adicCompletionIntegers _ _ _).1
      (FiniteAdeleRing.mem_integralAdeles.1 (h i) w))).trans_eq (mul_one _)
  rw [mem_adicCompletionIntegers, Valuation.map_mul, hπ, ← WithZero.inv_exp,
    inv_mul_le_one₀ WithZero.exp_pos]
  exact hle

/-- For neighbour vectors `b` and `x` at `w` with `x - b ∈ Ôⁿ`, the residue of
`ϖ (b* (x - b))_w` is a neighbour residue: `b* (x - b)` is a finite adele supported at `w` with
a pole of order at most one there, and its trace `x* x - b* b - (x - b)* (x - b)` is integral. -/
private theorem IsNeighborVector.residue_mem_neighborResidues {w : HeightOneSpectrum (𝓞 E)}
    {x b : ι → 𝔸ᶠ[E]} (hb : w.IsNeighborVector b) (hx : w.IsNeighborVector x)
    (h : ∀ i, (x - b) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.residue (w.adicCompletionIntegers E)
      ⟨_, hb.mul_star_dotProduct_sub_apply_mem h hπ⟩ ∈ w.neighborResidues π := by
  have hs : FiniteAdeleRing.single E w ((star b ⬝ᵥ (x - b)) w) = star b ⬝ᵥ (x - b) :=
    ((FiniteAdeleRing.eq_single_iff w _).2 fun v hv ↦
      hb.star_dotProduct_sub_apply_eq_zero hx hv).symm
  refine mem_neighborResidues.2 ⟨_, hb.mul_star_dotProduct_sub_apply_mem h hπ, ?_, rfl⟩
  have htrace : star b ⬝ᵥ (x - b) + star (star b ⬝ᵥ (x - b)) =
      star x ⬝ᵥ x - star b ⬝ᵥ b - star (x - b) ⬝ᵥ (x - b) := by
    simp only [← star_dotProduct, star_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [finiteAdeleConj_apply, hs, htrace]
  exact sub_mem (sub_mem hx.integral_norm hb.integral_norm)
    (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 h) h)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- If a component of a finite adelic unitary matrix has a nonintegral entry, it sends an integral
vector to a neighbour vector at that place. -/
theorem exists_isNeighborVector_mulVec_at (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E))
    (hw : ∃ i j, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E) :
    ∃ z : ι → 𝔸ᶠ[E], (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      w.IsNeighborVector (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  let A : Matrix ι ι 𝔸ᶠ[E] := (g : GL ι 𝔸ᶠ[E])
  obtain ⟨i, j, hij⟩ := hw
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  have hπlt : Valued.v π < 1 := by rw [hπ]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)
  have hπint : π ∈ w.adicCompletionIntegers E :=
    (mem_adicCompletionIntegers (𝓞 E) E w).mpr hπlt.le
  let vw : Valuation (w.adicCompletion E) _ := Valued.v
  obtain ⟨n, hn, hn'⟩ :=
    vw.exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer
      hπlt (fun k ↦ A k j w) (fun h ↦ hij (h i))
  let c : 𝔸ᶠ[E] := FiniteAdeleRing.single E w (π ^ n)
  let z : ι → 𝔸ᶠ[E] := Pi.single j c
  have hz (k : ι) : z k ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    (AddSubmonoid.single_mem_pi (I := Set.univ)
      (S := fun _ ↦ (FiniteAdeleRing.integralAdeles (𝓞 E) E).toAddSubmonoid) j c).mpr
      (fun _ ↦ FiniteAdeleRing.mem_integralAdeles.mpr
        ((FiniteAdeleRing.single_mem_integralAdeles_iff w).mpr (pow_mem hπint n))) k trivial
  have hAz (k : ι) : (A *ᵥ z) k = A k j * c :=
    congrFun (mulVec_single A j c) k
  have hAz_w (k : ι) : (A *ᵥ z) k w = π ^ n * A k j w := by
    rw [hAz]
    simp [c, mul_comm]
  refine ⟨z, hz, (isNeighborVector_iff_of_valuation_eq hπ).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v hv k
    rw [hAz]
    simp [c, FiniteAdeleRing.single_apply_of_ne hv]
  · intro k
    rw [hAz_w]
    exact hn k
  · intro h
    apply hn'
    intro k
    rw [← hAz_w]
    exact h k
  · rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property) z z]
    exact (FiniteAdeleRing.integralAdeles (𝓞 E) E).sum_mem fun k _ ↦
      mul_mem (star_mem_integralAdeles_iff.mpr (hz k)) (hz k)

/-- Every nonintegral finite adelic unitary matrix sends an integral vector to a neighbour
vector at a place where its component is not the identity. -/
theorem exists_isNeighborVector_mulVec (g : finiteAdelicUnitaryGroup E ι)
    (hg : g ∉ integralAdelicUnitaryGroup E ι) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (z : ι → 𝔸ᶠ[E]),
      proj E ι w g ≠ 1 ∧
        (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
        w.IsNeighborVector (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∉
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    simpa only [mem_integralAdelicUnitaryGroup_iff, not_forall] using hg
  obtain ⟨w, hw⟩ : ∃ w, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E := by
    simpa only [FiniteAdeleRing.mem_integralAdeles, not_forall] using hij
  obtain ⟨z, hz, hn⟩ := exists_isNeighborVector_mulVec_at g w ⟨i, j, hw⟩
  refine ⟨w, z, ?_, hz, hn⟩
  intro heq
  have he := congrArg
    (fun B : GL ι (w.adicCompletion E) ↦ (B : Matrix ι ι (w.adicCompletion E)) i j) heq
  rw [proj_apply] at he
  exact hw (by rw [he]; by_cases h : i = j <;> simp [h])

/-! ### Quasi-reflections and neighbours -/

/-- **Quasi-reflections.** Let `u` be a vector of finite adeles vanishing at the places outside
a set `S`, and let `c` satisfy `c + conj c = conj c * c * (u* u)`. Then the map
`z ↦ z - c (u* z) u` is given by an element of `G_f` supported on `S`, the unitary transvection
`Matrix.unitaryGroupOf.unitaryTransvection` along `u` with parameter `-c`. -/
theorem exists_mem_supportedOn_mulVec_eq {S : Set (HeightOneSpectrum (𝓞 E))} {u : ι → 𝔸ᶠ[E]}
    (hu : ∀ v ∉ S, ∀ i, u i v = 0) {c : 𝔸ᶠ[E]} (hc : c + star c = star c * c * (star u ⬝ᵥ u)) :
    ∃ ρ ∈ supportedOn E ι S, ∀ z : ι → 𝔸ᶠ[E],
      ((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
  -- The unitary transvection `x ↦ x + a (u* x) u` with `a = -c`, which is admissible.
  have ha : -c + star (-c) + -c * star (-c) * (star u ⬝ᵥ (1 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ u) = 0 := by
    rw [one_mulVec, star_neg]
    linear_combination -hc
  set τ := unitaryGroupOf.unitaryTransvection isHermitian_one u (-c) ha
  have hτz (z : ι → 𝔸ᶠ[E]) :
      ((τ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
    rw [unitaryGroupOf.unitaryTransvection_mulVec, one_mulVec, neg_mul, neg_smul,
      sub_eq_add_neg]
  have hτ : (τ : GL ι 𝔸ᶠ[E]) ∈ finiteAdelicUnitaryGroup E ι :=
    (unitaryGroupOf_one (n := ι) (R := 𝔸ᶠ[E])).le τ.prop
  refine ⟨⟨τ, hτ⟩, mem_supportedOn_iff.2 fun v hv ↦ Units.ext (Matrix.ext fun i j ↦ ?_), hτz⟩
  have hij : ((τ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j =
      ((Pi.single j 1 : ι → 𝔸ᶠ[E]) - (c * (star u ⬝ᵥ Pi.single j 1)) • u) i := by
    rw [← hτz, mulVec_single_one, col_apply]
  rw [proj_apply, hij, Pi.sub_apply, FiniteAdeleRing.sub_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [hu v hv i]
  · simp [hu v hv i, hij]

/-- An element `ρ` of `G_f` **maps the neighbour of `x` into the standard lattice** `L = Ôⁿ`: it
maps into `L` every `z ∈ L` with `x* z ∈ Ô`, and it maps `x` into `L`. For a neighbour vector `x`
these vectors span the neighbour `L(x) = {z ∈ L | x* z ∈ Ô} + Ô x` of `L`, so the condition says
`ρ L(x) ⊆ L`. -/
@[mk_iff]
structure MapsNeighbor (ρ : finiteAdelicUnitaryGroup E ι) (x : ι → 𝔸ᶠ[E]) : Prop where
  /-- `ρ` maps `{z ∈ L | x* z ∈ Ô}` into `L`. -/
  mulVec_mem_of_star_dotProduct_mem (z : ι → 𝔸ᶠ[E])
    (hz : ∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hxz : star x ⬝ᵥ z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (i : ι) :
    (((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E
  /-- `ρ` maps `x` into `L`. -/
  mulVec_mem (i : ι) :
    (((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ x) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- If `ρ` maps the neighbour of `x` into `L`, then it maps the neighbour of `x'` into `L` when
`x' - x ∈ L` and `x* (x' - x) ∈ Ô`. -/
theorem MapsNeighbor.of_sub_mem {ρ : finiteAdelicUnitaryGroup E ι} {x x' : ι → 𝔸ᶠ[E]}
    (hρ : MapsNeighbor ρ x) (h : ∀ i, (x' - x) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (h' : star x ⬝ᵥ (x' - x) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    MapsNeighbor ρ x' where
  mulVec_mem_of_star_dotProduct_mem z hz hxz := by
    refine hρ.mulVec_mem_of_star_dotProduct_mem z hz ?_
    rw [← sub_sub_cancel x' x, star_sub, sub_dotProduct]
    exact sub_mem hxz (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 h) hz)
  mulVec_mem i := by
    rw [← add_sub_cancel x x', mulVec_add, Pi.add_apply]
    exact add_mem (hρ.mulVec_mem i) (hρ.mulVec_mem_of_star_dotProduct_mem _ h h' i)

/-- If `ρ` maps the neighbour of `c x` into `L`, for a neighbour vector `x` at `w` and a finite
adele `c` supported at `w` whose component is a unit of `O_w`, then it maps the neighbour of `x`
into `L`. -/
theorem MapsNeighbor.of_single_smul {ρ : finiteAdelicUnitaryGroup E ι}
    {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x)
    {c : w.adicCompletion E} (hc : Valued.v c = 1)
    (hρ : MapsNeighbor ρ (FiniteAdeleRing.single E w c • x)) : MapsNeighbor ρ x where
  mulVec_mem_of_star_dotProduct_mem z hz hxz := by
    refine hρ.mulVec_mem_of_star_dotProduct_mem z hz ?_
    rw [star_smul, smul_dotProduct, smul_eq_mul]
    refine mul_mem (star_mem_integralAdeles_iff.2 ?_) hxz
    exact FiniteAdeleRing.mem_integralAdeles.2 <|
      (FiniteAdeleRing.single_mem_integralAdeles_iff w).2 <|
        (mem_adicCompletionIntegers _ _ _).2 hc.le
  mulVec_mem i := by
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hx' : x = FiniteAdeleRing.single E w c⁻¹ • FiniteAdeleRing.single E w c • x := by
      ext j v
      rcases eq_or_ne v w with rfl | hv
      · simp [hc0]
      · simp [hx.supported v hv j]
    rw [hx', mulVec_smul, Pi.smul_apply, smul_eq_mul]
    refine mul_mem ?_ (hρ.mulVec_mem i)
    exact FiniteAdeleRing.mem_integralAdeles.2 <|
      (FiniteAdeleRing.single_mem_integralAdeles_iff w).2 <|
        (mem_adicCompletionIntegers _ _ _).2 (by simp [hc])

/-- The vector `y = conj e • eₖ`, for the indicator `e` of `w` (the finite adele supported at `w`
with component `1`), lies in `Ôⁿ`, vanishes away from `conj w`, and satisfies `y* z = e z k`. -/
private theorem pi_single_star_single_one (w : HeightOneSpectrum (𝓞 E)) (k : ι) :
    (∀ i, (Pi.single k (star (FiniteAdeleRing.single E w 1)) : ι → 𝔸ᶠ[E]) i ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
    (∀ v ≠ w.conjPlace, ∀ i,
      (Pi.single k (star (FiniteAdeleRing.single E w 1)) : ι → 𝔸ᶠ[E]) i v = 0) ∧
    ∀ z : ι → 𝔸ᶠ[E],
      star (Pi.single k (star (FiniteAdeleRing.single E w 1)) : ι → 𝔸ᶠ[E]) ⬝ᵥ z =
        FiniteAdeleRing.single E w 1 * z k := by
  refine ⟨fun i ↦ ?_, fun v hv i ↦ ?_, fun z ↦ ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · simp
    · simp [hi]
  · have h0 : Valued.v ((star (FiniteAdeleRing.single E w 1)) v) = 0 := by
      rw [FiniteAdeleRing.valued_star_apply, FiniteAdeleRing.single_apply_of_ne, map_zero]
      exact fun h ↦ hv (by rw [← h, conjPlace_conjPlace])
    rcases eq_or_ne i k with rfl | hi
    · simpa using (Valuation.zero_iff _).1 h0
    · simp [hi]
  · rw [Pi.star_single, star_star, single_dotProduct]

/-- Let `x, y ∈ 𝔸_fⁿ` with `x* x ∈ Ô`, `y ∈ Ôⁿ` and `y* x = x k`, and let `c, t ∈ Ô` with
`c (x k + t) = 1` and `c x ∈ Ôⁿ`. Then every `ρ ∈ G_f` acting as the quasi-reflection
`z ↦ z - c ((x + y)* z) (x + y)` maps the neighbour of `x` into `L = Ôⁿ`. -/
private theorem MapsNeighbor.of_mulVec_eq {ρ : finiteAdelicUnitaryGroup E ι} {x y : ι → 𝔸ᶠ[E]}
    {k : ι} {c t : 𝔸ᶠ[E]} (hx : star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hy : ∀ i, y i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hyx : star y ⬝ᵥ x = x k)
    (ht : t ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hc : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc_mul : c * (x k + t) = 1)
    (hcx : ∀ i, (c • x) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hρ : ∀ z : ι → 𝔸ᶠ[E],
      ((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = z - (c * (star (x + y) ⬝ᵥ z)) • (x + y)) :
    MapsNeighbor ρ x where
  mulVec_mem_of_star_dotProduct_mem z hz hxz i := by
    -- `ρ z = z - s (c x) - (s c) y` with `s = (x + y)* z ∈ Ô`.
    have hs : star (x + y) ⬝ᵥ z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
      rw [star_add, add_dotProduct]
      exact add_mem hxz (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hy) hz)
    have hρz : (((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) i =
        z i - (star (x + y) ⬝ᵥ z * (c • x) i + star (x + y) ⬝ᵥ z * (c * y i)) := by
      simp only [hρ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hρz]
    exact sub_mem (hz i) (add_mem (mul_mem hs (hcx i)) (mul_mem hs (mul_mem hc (hy i))))
  mulVec_mem i := by
    -- `ρ x = (t - x* x) (c x) - (c x* x + (c x) k) y`, using `c (x k + t) = 1`.
    have hρx : x - (c * (star (x + y) ⬝ᵥ x)) • (x + y) =
        (t - star x ⬝ᵥ x) • c • x - (c * (star x ⬝ᵥ x) + (c • x) k) • y := by
      have hux : star (x + y) ⬝ᵥ x = star x ⬝ᵥ x + x k := by
        rw [star_add, add_dotProduct, hyx]
      ext1 j
      simp only [hux, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination -x j * hc_mul
    rw [hρ, hρx]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_mem (mul_mem (sub_mem ht hx) (hcx i))
      (mul_mem (add_mem (mul_mem hc hx) (hcx k)) (hy i))

/-- **One quasi-reflection for one neighbour.** Let `c₀ ∈ Ô` satisfy `c₀ + conj c₀ = 1` and let
`ν` be a unit of `Ô` with `conj ν = -ν`. For every neighbour vector `x` at a finite place `w`, some
element of `G_f` supported on `{w, conj w}` maps the neighbour of `x` into `L = Ôⁿ`. -/
theorem exists_mapsNeighbor {c₀ : 𝔸ᶠ[E]} (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hc₀_add : c₀ + star c₀ = 1) {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ}
    (hν : star ν = -ν) {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) :
    ∃ ρ ∈ supportedOn E ι {w, w.conjPlace}, MapsNeighbor ρ x := by
  -- Let `x k` have a pole at `w`, let `e` be the indicator of `w` and `y = conj e • eₖ`. The
  -- quasi-reflection in `x + y` with `c = (x k + t)⁻¹` works, where `t ∈ Ô` has trace
  -- `N = x* x + y* y` and agrees with `ν` away from `w`.
  obtain ⟨k, hk⟩ := hx.exists_valued_eq
  obtain ⟨hy_mem, hy_supp, hy_dot⟩ := pi_single_star_single_one (E := E) w k
  set e : 𝔸ᶠ[E] := FiniteAdeleRing.single E w 1 with he
  set y : ι → 𝔸ᶠ[E] := Pi.single k (star e) with hy
  have hex : e • x = x := by
    ext i v
    rcases eq_or_ne v w with rfl | hv
    · simp [he]
    · simp [he, FiniteAdeleRing.single_apply_of_ne hv, hx.supported v hv i]
  have hyx : star y ⬝ᵥ x = x k := by rw [hy_dot, ← smul_eq_mul, ← Pi.smul_apply, hex]
  have hN_mem : star x ⬝ᵥ x + star y ⬝ᵥ y ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    add_mem hx.integral_norm
      (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hy_mem) hy_mem)
  have hN_apply (v : HeightOneSpectrum (𝓞 E)) (hv : v ≠ w) :
      (star x ⬝ᵥ x + star y ⬝ᵥ y) v = 0 := by
    have hN : star x ⬝ᵥ x + star y ⬝ᵥ y = e * (star x ⬝ᵥ x + y k) := by
      rw [hy_dot, mul_add, ← smul_eq_mul e (star x ⬝ᵥ x), ← dotProduct_smul, hex]
    rw [hN, FiniteAdeleRing.mul_apply, he, FiniteAdeleRing.single_apply_of_ne hv, zero_mul]
  have hν_star : star ((ν : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = -ν := by
    rw [← coe_star_integralAdeles, ← Units.coe_star, hν, Units.val_neg, NegMemClass.coe_neg]
  obtain ⟨t, ht_mem, ht_add, htν⟩ : ∃ t ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E,
      t + star t = star x ⬝ᵥ x + star y ⬝ᵥ y ∧
        ∀ v ≠ w, t v = ((ν : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v := by
    refine ⟨c₀ * (star x ⬝ᵥ x + star y ⬝ᵥ y) + ν, add_mem (mul_mem hc₀ hN_mem)
      (SetLike.coe_mem _), ?_, fun v hv ↦ by simp [hN_apply v hv]⟩
    have hN_star : star (star x ⬝ᵥ x + star y ⬝ᵥ y) = star x ⬝ᵥ x + star y ⬝ᵥ y := by
      rw [star_add, ← star_dotProduct, ← star_dotProduct]
    rw [star_add, star_mul', hN_star, hν_star]
    linear_combination (star x ⬝ᵥ x + star y ⬝ᵥ y) * hc₀_add
  obtain ⟨c, hc_mem, hc_mul, hcx⟩ := hx.exists_mul_add_eq_one hk ht_mem htν
  have hc_add : c + star c = star c * c * (star (x + y) ⬝ᵥ (x + y)) := by
    have hu_norm : star (x + y) ⬝ᵥ (x + y) = x k + t + star (x k + t) := by
      have hxy : star x ⬝ᵥ y = star (x k) := by rw [star_dotProduct x y, hyx]
      simp only [star_add, add_dotProduct, dotProduct_add, hxy, hyx]
      linear_combination -ht_add
    have hc_star : star c * star (x k + t) = 1 := by rw [← star_mul', hc_mul, star_one]
    rw [hu_norm]
    linear_combination -star c * hc_mul - c * hc_star
  have hu_supp (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ ({w, w.conjPlace} : Set _)) (i : ι) :
      (x + y) i v = 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    rw [Pi.add_apply, FiniteAdeleRing.add_apply, hx.supported v hv.1, hy_supp v hv.2, zero_add]
  obtain ⟨ρ, hρ_supp, hρ⟩ := exists_mem_supportedOn_mulVec_eq hu_supp hc_add
  exact ⟨ρ, hρ_supp, MapsNeighbor.of_mulVec_eq hx.integral_norm hy_mem hyx ht_mem hc_mem hc_mul
    hcx hρ⟩

/-- Let `b` be a neighbour vector at `w`, and let `x₁, x₂ ∈ b + Ôⁿ` be neighbour vectors at `w`
whose pairings with `b` give the same residue `ϖ (b* (xⱼ - b))_w` modulo `w`. Then the neighbour of
`x₂` lies in that of `x₁`, so every `ρ` mapping the neighbour of `x₁` into `L` maps the neighbour
of `x₂` into `L`. -/
private theorem MapsNeighbor.of_residue_eq {ρ : finiteAdelicUnitaryGroup E ι}
    {w : HeightOneSpectrum (𝓞 E)} {b x₁ x₂ : ι → 𝔸ᶠ[E]} (hb : w.IsNeighborVector b)
    (hx₁ : w.IsNeighborVector x₁) (hx₂ : w.IsNeighborVector x₂)
    (h₁ : ∀ i, (x₁ - b) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (h₂ : ∀ i, (x₂ - b) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ))
    (hres : IsLocalRing.residue (w.adicCompletionIntegers E)
        ⟨_, hb.mul_star_dotProduct_sub_apply_mem h₂ hπ⟩ =
      IsLocalRing.residue (w.adicCompletionIntegers E)
        ⟨_, hb.mul_star_dotProduct_sub_apply_mem h₁ hπ⟩)
    (hρ : MapsNeighbor ρ x₁) : MapsNeighbor ρ x₂ := by
  have hsub (i : ι) : (x₂ - x₁) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    simpa using sub_mem (h₂ i) (h₁ i)
  -- `b* (x₂ - x₁)` is supported at `w`, and integral there by `hres`.
  have hb_sub : star b ⬝ᵥ (x₂ - x₁) = star b ⬝ᵥ (x₂ - b) - star b ⬝ᵥ (x₁ - b) := by
    rw [← dotProduct_sub, sub_sub_sub_cancel_right]
  have hb_mem : star b ⬝ᵥ (x₂ - x₁) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    have hsupp : ∀ v ≠ w, (star b ⬝ᵥ (x₂ - x₁)) v = 0 := fun v hv ↦ by
      rw [hb_sub, FiniteAdeleRing.sub_apply, hb.star_dotProduct_sub_apply_eq_zero hx₂ hv,
        hb.star_dotProduct_sub_apply_eq_zero hx₁ hv, sub_zero]
    rw [(FiniteAdeleRing.eq_single_iff w _).2 hsupp]
    refine FiniteAdeleRing.mem_integralAdeles.2 <|
      (FiniteAdeleRing.single_mem_integralAdeles_iff w).2 ?_
    rw [hb_sub, FiniteAdeleRing.sub_apply]
    exact (residue_mul_eq_residue_mul_iff hπ _ _).1 hres
  refine hρ.of_sub_mem hsub ?_
  have hx₁_sub : star x₁ ⬝ᵥ (x₂ - x₁) = star b ⬝ᵥ (x₂ - x₁) + star (x₁ - b) ⬝ᵥ (x₂ - x₁) := by
    rw [← add_dotProduct, ← star_add, add_sub_cancel]
  rw [hx₁_sub]
  exact add_mem hb_mem (TauCeti.dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 h₁) hsub)

/-- **A family of quasi-reflections indexed by the steps.** Let `c₀ ∈ Ô` satisfy
`c₀ + conj c₀ = 1`, let `ν` be a unit of `Ô` with `conj ν = -ν`, and let `ϖ ∈ E_w` have valuation
`exp (-1)` at a finite place `w`. There is a family of elements of `G_f` supported on
`{w, conj w}`, indexed by the steps `(ℓ, r)` at `w`
(`IsDedekindDomain.HeightOneSpectrum.neighborSteps`: a line `ℓ` of `k_wⁿ` and a neighbour residue
`r ∈ R_w`), such that for every neighbour vector `x` at `w` some member of the family maps the
neighbour of `x` into `L = Ôⁿ`. -/
theorem exists_family_mapsNeighbor {c₀ : 𝔸ᶠ[E]}
    (hc₀ : c₀ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (hc₀_add : c₀ + star c₀ = 1)
    {ν : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hν : star ν = -ν)
    (w : HeightOneSpectrum (𝓞 E)) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    ∃ ρ : w.neighborSteps ι π → finiteAdelicUnitaryGroup E ι,
      (∀ p, ρ p ∈ supportedOn E ι {w, w.conjPlace}) ∧
        ∀ x : ι → 𝔸ᶠ[E], w.IsNeighborVector x → ∃ p, MapsNeighbor (ρ p) x := by
  classical
  -- Choose a base neighbour vector `b ℓ` on every line `ℓ` that carries one; then, for each step
  -- `(ℓ, r)`, the quasi-reflection of one neighbour vector `x₁ ∈ b ℓ + Ôⁿ` with residue `r`.
  have h_base (ℓ : ℙ (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
      (ι → IsLocalRing.ResidueField (w.adicCompletionIntegers E))) :
      ∃ b : ι → 𝔸ᶠ[E], ∀ x (hx : w.IsNeighborVector x), hx.residueLine = ℓ →
        ∃ hb : w.IsNeighborVector b, hb.residueLine = ℓ := by
    by_cases h : ∃ (b : ι → 𝔸ᶠ[E]) (hb : w.IsNeighborVector b), hb.residueLine = ℓ
    · exact h.imp fun b hb _ _ _ ↦ hb
    · exact ⟨0, fun x hx hℓ ↦ (h ⟨x, hx, hℓ⟩).elim⟩
  choose b hb using h_base
  have h_refl (p : w.neighborSteps ι π) : ∃ ρ ∈ supportedOn E ι {w, w.conjPlace},
      ∀ (hbp : w.IsNeighborVector (b p.val.1)) x, w.IsNeighborVector x →
        ∀ h : ∀ i, (x - b p.val.1) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E,
          IsLocalRing.residue (w.adicCompletionIntegers E)
            ⟨_, hbp.mul_star_dotProduct_sub_apply_mem h hπ⟩ = p.val.2 → MapsNeighbor ρ x := by
    by_cases hex : ∃ (hbp : w.IsNeighborVector (b p.val.1)) (x : ι → 𝔸ᶠ[E]),
        w.IsNeighborVector x ∧
          ∃ h : ∀ i, (x - b p.val.1) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E,
          IsLocalRing.residue (w.adicCompletionIntegers E)
            ⟨_, hbp.mul_star_dotProduct_sub_apply_mem h hπ⟩ = p.val.2
    · obtain ⟨hbp, x₁, hx₁, h₁, hr₁⟩ := hex
      obtain ⟨ρ, hρS, hρ⟩ := exists_mapsNeighbor hc₀ hc₀_add hν hx₁
      exact ⟨ρ, hρS, fun _ x₂ hx₂ h₂ hr₂ ↦
        MapsNeighbor.of_residue_eq hbp hx₁ hx₂ h₁ h₂ hπ (hr₂.trans hr₁.symm) hρ⟩
    · exact ⟨1, one_mem _, fun hbp x hx h hr ↦ (hex ⟨hbp, x, hx, h, hr⟩).elim⟩
  choose ρ hρS hρ using h_refl
  refine ⟨ρ, hρS, fun x hx ↦ ?_⟩
  obtain ⟨hbx, hℓ⟩ := hb hx.residueLine x hx rfl
  obtain ⟨c, hc, hsub⟩ := hbx.exists_single_smul_sub_mem hx hℓ
  have hx' := hx.single_smul hc
  exact ⟨⟨(hx.residueLine, _), mem_neighborSteps.2 (hbx.residue_mem_neighborResidues hx' hsub hπ)⟩,
    (hρ _ hbx _ hx' hsub rfl).of_single_smul hx hc⟩

end TauCeti.finiteAdelicUnitaryGroup
