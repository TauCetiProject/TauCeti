/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PerfectoidSpace.ResidueField
public import TauCeti.RingTheory.Perfectoid.BDeRham.Ramified.DiscreteValuationRing

import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.Algebra.CharP.Quotient
import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Limit
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Pi
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Semicontinuity of the length of a completed divisor

Let `O` be a local ring with finite residue field and maximal ideal `(π)`, for a nonzerodivisor `π`,
for example the ring of integers of a nonarchimedean local field `E`. Let `(A, A⁺)` be a Huber pair
over `O` with `A` a perfectoid Tate ring in which `π` is a pseudouniformiser. It is an untilt over
`E` of its tilt, and the two have the same adic spectrum. Let `B⁺ = B_dR⁺(A⁺)` be the completion of
`W_O(A⁺ᵇ)[1/π]` along this untilt.

At a point `x` of `Spa (A, A⁺)`, with `V` the valuation ring of the completed residue field, there
is a map of `B⁺` to the discrete valuation ring `B_x⁺ = B_dR⁺(V)`. The length of `b ∈ B⁺` at `x` is
the length of the `B_x⁺`-module `B_x⁺ ⧸ (b)`. It is infinite if and only if `b` vanishes in `B_x⁺`.

The main theorem says that `{x | length of b at x ≤ m}` is open for every `m`. This is the case of a
single untilt over `E` of Fargues–Scholze, Lemma VI.3.3. Their proof divides `b` by a local equation
of the untilt on the closed subset where `b` vanishes along it. We show instead that the locus where
`b` vanishes to order `≥ n` is stable under limits: if points `y i` converge to `x` along a proper
filter, then `V` embeds into the ring of separated germs of the valuation rings at the `y i`. That
ring is integral perfectoid, and the order of vanishing is detected by injective maps.

## Main definitions

* `TauCeti.PerfectoidSpace.bDeRhamPlusFiberMap`: the map `B⁺ → B_x⁺`.
* `TauCeti.PerfectoidSpace.divisorLength`: the length of `B_x⁺ ⧸ (b)`, as a function of `x`.

## Main results

* `TauCeti.PerfectoidSpace.natCast_le_divisorLength_iff`,
  `TauCeti.PerfectoidSpace.divisorLength_eq_top_iff`,
  `TauCeti.PerfectoidSpace.divisorLength_eq_zero_iff`: the length is the order of vanishing.
* `TauCeti.PerfectoidSpace.divisorLength_mul`, `TauCeti.PerfectoidSpace.divisorLength_add`,
  `TauCeti.PerfectoidSpace.divisorLength_pow_of_bDeRhamPlusIdeal_eq_span`: it is additive in
  products, at least the minimum on sums, and equal to `a` for the `a`-th power of a local equation
  of the untilt.
* `TauCeti.PerfectoidSpace.ord_bDeRhamPlusMap_eq_divisorLength`: it can be computed over every
  `π`-adically complete integral perfectoid valuation ring `S` over `O` with `π ≠ 0`, of
  characteristic `p` modulo `π`, with an `O`-algebra map `V → S`, for example at a geometric point.
* `TauCeti.PerfectoidSpace.isOpen_setOf_divisorLength_le`,
  `TauCeti.PerfectoidSpace.upperSemicontinuous_divisorLength`: semicontinuity.

## References

* L. Fargues, P. Scholze, [*Geometrization of the local Langlands
  correspondence*](https://arxiv.org/abs/2102.13459), Lemmas VI.3.2 and VI.3.3.
-/

public section

namespace TauCeti.PerfectoidSpace

open _root_.IsLocalRing Filter Huber Perfectoid Polynomial RamifiedWittVector Topology
  ValuationSpectrum
open scoped ResidueFieldIntegers

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] (π : O)
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {p : ℕ} (f : ℕ) [Fact p.Prime] [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  (Q : O[X]) [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = X ^ Nat.card (ResidueField O))]

section Fiber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {P : Pair A} [Algebra O P.plus] [CharP (P.plus ⧸ Ideal.span {algebraMap O P.plus π}) p]
  [IsAdicComplete (Ideal.span {algebraMap O P.plus π}) P.plus]
  [Fact (IsPseudoUniformizer (algebraMap O P.plus π : A))] {x : spa P.plus}

variable (x) in
/-- The map from `B_dR⁺(A⁺)` to `B_dR⁺(V)`, where `V` is the valuation ring of the completed residue
field at `x`. If `V` is integral perfectoid, for example if `A` is perfectoid, its target is a
complete discrete valuation ring. -/
noncomputable def bDeRhamPlusFiberMap :
    BDeRhamPlus π P.plus p f Q →ₐ[O] BDeRhamPlus π (ResidueFieldIntegers P x) p f Q :=
  bDeRhamPlusMap π p f Q Q (IsScalarTower.toAlgHom O P.plus (ResidueFieldIntegers P x))

/-- The defining formula of `bDeRhamPlusFiberMap`. -/
theorem bDeRhamPlusFiberMap_def : bDeRhamPlusFiberMap π f Q x =
    bDeRhamPlusMap π p f Q Q (IsScalarTower.toAlgHom O P.plus (ResidueFieldIntegers P x)) :=
  (rfl)

omit [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [IsAdicComplete (Ideal.span {algebraMap O P.plus π}) P.plus] in
/-- A nonempty product of valuation rings of completed residue fields has the properties needed for
its period ring `B_dR⁺`. -/
private theorem isAdicComplete_pi_residueFieldIntegers {ι : Type*} [Nonempty ι]
    (y : ι → spa P.plus) :
    IsAdicComplete (Ideal.span {algebraMap O (∀ i, ResidueFieldIntegers P (y i)) π})
      (∀ i, ResidueFieldIntegers P (y i)) ∧
    CharP ((∀ i, ResidueFieldIntegers P (y i)) ⧸
      Ideal.span {algebraMap O (∀ i, ResidueFieldIntegers P (y i)) π}) p := by
  have hc : IsAdicComplete (Ideal.span {algebraMap O (∀ i, ResidueFieldIntegers P (y i)) π})
      (∀ i, ResidueFieldIntegers P (y i)) := by
    rw [Pi.algebraMap_def]
    exact .pi_span_singleton fun i ↦ algebraMap O (ResidueFieldIntegers P (y i)) π
  have : Nontrivial (∀ i, ResidueFieldIntegers P (y i)) := Pi.nontrivial_at (Classical.arbitrary ι)
  have h := hc.toIsHausdorff.not_isUnit_of_span_singleton
  refine ⟨hc, ?_⟩
  rw [IsScalarTower.algebraMap_apply O P.plus] at h ⊢
  exact RingHom.charP_quotient_span_singleton _ p h

/-- **The length of the completed divisor of `b`** at the points of `Spa (A, A⁺)`: the length of
`B_x⁺ ⧸ (b)`, where `B_x⁺ = B_dR⁺(V)` for the valuation ring `V` of the completed residue field at
`x`. If `V` is integral perfectoid, for example if `A` is perfectoid, it is the order of vanishing
of `b` along the untilt, and it is `⊤` exactly when `b` vanishes in `B_x⁺`. -/
noncomputable def divisorLength (b : BDeRhamPlus π P.plus p f Q) (x : spa P.plus) : ℕ∞ :=
  Ring.ord _ (bDeRhamPlusFiberMap π f Q x b)

variable {π f Q} {b : BDeRhamPlus π P.plus p f Q}

/-- The defining formula of `divisorLength`. -/
theorem divisorLength_def :
    divisorLength π f Q b x = Ring.ord _ (bDeRhamPlusFiberMap π f Q x b) := (rfl)

/-- `divisorLength` as a module length. -/
theorem divisorLength_eq_length : divisorLength π f Q b x =
    Module.length (BDeRhamPlus π (ResidueFieldIntegers P x) p f Q)
      (BDeRhamPlus π (ResidueFieldIntegers P x) p f Q ⧸
        Ideal.span {bDeRhamPlusFiberMap π f Q x b}) := (rfl)

/-- The length of `b` at `x` is zero if and only if `b` is a unit in the fibre at `x`. -/
theorem divisorLength_eq_zero_iff :
    divisorLength π f Q b x = 0 ↔ IsUnit (bDeRhamPlusFiberMap π f Q x b) := by
  rw [divisorLength_def, TauCeti.Ring.ord_eq_zero_iff]

/-- A unit has length zero at every point. -/
@[simp]
theorem divisorLength_of_isUnit (hb : IsUnit b) : divisorLength π f Q b x = 0 :=
  divisorLength_eq_zero_iff.2 (hb.map _)

/-- The length is invariant under negation. -/
@[simp]
theorem divisorLength_neg (b : BDeRhamPlus π P.plus p f Q) :
    divisorLength π f Q (-b) x = divisorLength π f Q b x := by
  rw [divisorLength_def, map_neg, Ring.ord_neg, divisorLength_def]

section Perfectoid

variable [IsIntegralPerfectoid p (ResidueFieldIntegers P x)]

/-- The length of `b` at `x` is at least `n` if and only if `b` vanishes to order `n` along the
untilt at `x`. -/
theorem natCast_le_divisorLength_iff {n : ℕ} : (n : ℕ∞) ≤ divisorLength π f Q b x ↔
    bDeRhamPlusFiberMap π f Q x b ∈ bDeRhamPlusIdeal π (ResidueFieldIntegers P x) p f Q ^ n := by
  rw [divisorLength_def, natCast_le_ord_bDeRhamPlus_iff_of_preValuationRing]

/-- The length of `b` at `x` is at most `m` if and only if `b` does not vanish to order `m + 1`
along the untilt at `x`. -/
theorem divisorLength_le_natCast_iff {m : ℕ} : divisorLength π f Q b x ≤ m ↔
    bDeRhamPlusFiberMap π f Q x b ∉
      bDeRhamPlusIdeal π (ResidueFieldIntegers P x) p f Q ^ (m + 1) := by
  rw [← natCast_le_divisorLength_iff, Nat.cast_add_one, not_le,
    ENat.lt_add_one_iff (ENat.natCast_ne_top m)]

/-- The length of `b` at `x` is infinite if and only if `b` vanishes in the fibre at `x`. -/
theorem divisorLength_eq_top_iff :
    divisorLength π f Q b x = ⊤ ↔ bDeRhamPlusFiberMap π f Q x b = 0 := by
  rw [divisorLength_def, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_eq_top_iff]

/-- The element `0` has infinite length at every point. -/
@[simp]
theorem divisorLength_zero : divisorLength π f Q (0 : BDeRhamPlus π P.plus p f Q) x = ⊤ :=
  divisorLength_eq_top_iff.2 (map_zero _)

/-- The length of a sum is at least the minimum of the lengths. -/
theorem divisorLength_add (b c : BDeRhamPlus π P.plus p f Q) :
    min (divisorLength π f Q b x) (divisorLength π f Q c x) ≤ divisorLength π f Q (b + c) x := by
  simpa only [divisorLength_def, map_add] using Ring.ord_add _ _

/-- The length is additive in products. -/
@[simp]
theorem divisorLength_mul (b c : BDeRhamPlus π P.plus p f Q) :
    divisorLength π f Q (b * c) x = divisorLength π f Q b x + divisorLength π f Q c x := by
  simp only [divisorLength_def, map_mul, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_mul]

/-- The length of a power. -/
@[simp]
theorem divisorLength_pow (b : BDeRhamPlus π P.plus p f Q) (n : ℕ) :
    divisorLength π f Q (b ^ n) x = n • divisorLength π f Q b x := by
  simp only [divisorLength_def, map_pow, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_pow]

/-- A local equation of the untilt has length one at every point. -/
theorem divisorLength_of_bDeRhamPlusIdeal_eq_span [IsIntegralPerfectoid p P.plus]
    (hb : bDeRhamPlusIdeal π P.plus p f Q = Ideal.span {b}) : divisorLength π f Q b x = 1 := by
  rw [divisorLength_def, bDeRhamPlusFiberMap_def]
  exact ord_bDeRhamPlus_of_bDeRhamPlusIdeal_eq_span_of_preValuationRing
    (bDeRhamPlusIdeal_eq_span_bDeRhamPlusMap (map_bDeRhamPlusIdeal π p f Q Q _) hb)

/-- The `a`-th power of a local equation of the untilt has length `a` at every point. -/
theorem divisorLength_pow_of_bDeRhamPlusIdeal_eq_span [IsIntegralPerfectoid p P.plus]
    (hb : bDeRhamPlusIdeal π P.plus p f Q = Ideal.span {b}) (a : ℕ) :
    divisorLength π f Q (b ^ a) x = a := by
  rw [divisorLength_pow, divisorLength_of_bDeRhamPlusIdeal_eq_span hb, nsmul_one]

/-- **The length can be computed over extensions of the completed residue field.** Let `S` be an
integral perfectoid valuation ring and an `O`-algebra in which `π` is not zero, which is
`π`-adically complete and of characteristic `p` modulo `π`, for example the one of a completed
algebraic closure.
Let `g` be an `O`-algebra map to `S` from the valuation ring of the completed residue field at `x`.
Then the length of `b` at `x` is the length of `B_dR⁺(S) ⧸ (b)`. -/
theorem ord_bDeRhamPlusMap_eq_divisorLength {S : Type*} [CommRing S] [Algebra O S]
    [CharP (S ⧸ Ideal.span {algebraMap O S π}) p] [IsAdicComplete (Ideal.span {algebraMap O S π}) S]
    [IsIntegralPerfectoid p S] [PreValuationRing S] [NeZero (algebraMap O S π)]
    (g : ResidueFieldIntegers P x →ₐ[O] S) : Ring.ord (BDeRhamPlus π S p f Q)
      (bDeRhamPlusMap π p f Q Q
        (g.comp (IsScalarTower.toAlgHom O P.plus (ResidueFieldIntegers P x))) b) =
      divisorLength π f Q b x := by
  rw [bDeRhamPlusMap_comp π p f Q Q Q, AlgHom.comp_apply,
    ord_bDeRhamPlusMap_of_preValuationRing π p f Q Q g, divisorLength_def, bDeRhamPlusFiberMap_def]

end Perfectoid

end Fiber

section Semicontinuity

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] {P : Pair A}
  [Algebra O P.plus] [CharP (P.plus ⧸ Ideal.span {algebraMap O P.plus π}) p]
  [IsAdicComplete (Ideal.span {algebraMap O P.plus π}) P.plus]
  [Fact (IsPseudoUniformizer (algebraMap O P.plus π : A))] {x : spa P.plus}

section Germ

variable {ι : Type*} {l : Filter ι} [l.NeBot] {y : ι → spa P.plus} {ϖ : P.plus}

local notation "𝒯" => AdicGerm l fun i ↦ algebraMap P.plus (ResidueFieldIntegers P (y i)) ϖ

omit [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [IsAdicComplete (Ideal.span {algebraMap O P.plus π}) P.plus] in
/-- The ring of separated germs of the valuation rings of completed residue fields has the
properties needed for its period ring `B_dR⁺`. -/
private theorem isIntegralPerfectoid_adicGerm (hϖ : IsPseudoUniformizer (ϖ : A))
    (hp : ϖ ^ p ∣ (p : P.plus)) :
    IsIntegralPerfectoid p 𝒯 ∧ IsAdicComplete (Ideal.span {algebraMap O 𝒯 π}) 𝒯 ∧
      CharP (𝒯 ⧸ Ideal.span {algebraMap O 𝒯 π}) p := by
  have hc (i) := ResidueFieldIntegers.isAdicComplete (O := P.plus) (x := y i)
    hϖ.isTopologicallyNilpotent
  have hnt := ResidueFieldIntegers.nontrivial_adicGerm (l := l) (y := y)
    hϖ.isTopologicallyNilpotent
  have hπ : IsPseudoUniformizer (algebraMap O P.plus π : A) := Fact.out
  obtain ⟨m, hm⟩ := P.plus.exists_dvd_pow_of_isTopologicallyNilpotent
    P.isRingOfIntegralElements.isOpen hϖ.isUnit hπ.isTopologicallyNilpotent
  rw [IsScalarTower.algebraMap_apply O P.plus 𝒯]
  have hcomp : IsAdicComplete (Ideal.span {algebraMap P.plus 𝒯 (algebraMap O P.plus π)}) 𝒯 := by
    have : IsAdicComplete (Ideal.span {algebraMap P.plus 𝒯 ϖ}) 𝒯 := by
      rw [AdicGerm.algebraMap_apply]
      infer_instance
    refine .span_singleton_of_pow_mem (I := Ideal.span {algebraMap P.plus 𝒯 ϖ}) (k := m) ?_
    rw [← map_pow]
    exact Ideal.mem_span_singleton.2 (map_dvd _ hm)
  refine ⟨.adicGerm (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ ?_), hcomp,
    RingHom.charP_quotient_span_singleton _ p hcomp.toIsHausdorff.not_isUnit_of_span_singleton⟩
  · exact mem_nonZeroDivisors_of_ne_zero (ResidueFieldIntegers.algebraMap_ne_zero hϖ.isUnit)
  · simpa using map_dvd (algebraMap P.plus (ResidueFieldIntegers P (y i))) hp

/-- The case of `bDeRhamPlusFiberMap_mem_bDeRhamPlusIdeal_pow_of_tendsto` where `b` vanishes to
order `n` at every `y i`. -/
private theorem bDeRhamPlusFiberMap_mem_bDeRhamPlusIdeal_pow_of_forall (hy : Tendsto y l (𝓝 x))
    {n : ℕ} {b : BDeRhamPlus π P.plus p f Q}
    (h : ∀ i, bDeRhamPlusFiberMap π f Q (y i) b ∈ bDeRhamPlusIdeal π _ p f Q ^ n) :
    bDeRhamPlusFiberMap π f Q x b ∈ bDeRhamPlusIdeal π _ p f Q ^ n := by
  obtain ⟨ϖ, hϖ, c, hc, -⟩ :=
    P.isRingOfIntegralElements.exists_pseudoUniformizer_natCast_eq_pow_mul (p := p)
  obtain ⟨ψ, hψ⟩ := ResidueFieldIntegers.exists_algHom_adicGerm_injective hy
    hϖ.isTopologicallyNilpotent (hϖ.isUnit.map _).ne_zero
  obtain ⟨_, _, _⟩ := isIntegralPerfectoid_adicGerm (l := l) (y := y) π hϖ ⟨c, hc⟩
  have : Nonempty ι := l.nonempty_of_neBot
  obtain ⟨_, _⟩ := isAdicComplete_pi_residueFieldIntegers π y
  rw [bDeRhamPlusFiberMap_def]
  refine bDeRhamPlusMap_mem_bDeRhamPlusIdeal_pow_of_forall π p f Q
    (T := AdicGerm l fun i ↦ algebraMap P.plus (ResidueFieldIntegers P (y i)) ϖ)
    (g := Pi.evalAlgHom O fun i ↦ ResidueFieldIntegers P (y i)) (q := Ideal.Quotient.mkₐ O _)
    (ψ := ψ.restrictScalars O) (β := IsScalarTower.toAlgHom O P.plus _)
    (fun r hr ↦ funext fun i ↦ by simpa using hr i) hψ ?_ fun i ↦ ?_
  · ext r
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply,
      Ideal.Quotient.mkₐ_eq_mk, ψ.commutes, Ideal.Quotient.mk_algebraMap]
  · have hi : (Pi.evalAlgHom O (fun i ↦ ResidueFieldIntegers P (y i)) i).comp
        (IsScalarTower.toAlgHom O P.plus (∀ i, ResidueFieldIntegers P (y i))) =
          IsScalarTower.toAlgHom O P.plus (ResidueFieldIntegers P (y i)) := by
      ext r
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Pi.evalAlgHom_apply,
        Pi.algebraMap_apply]
    rw [hi, ← bDeRhamPlusFiberMap_def]
    exact h i

end Germ

/-- **The order of vanishing along the untilt does not drop in the limit.** If the points `y i`
converge to `x` along a filter `l`, and `b` vanishes to order `n` at `y i` frequently along `l`,
then it does so at `x`. -/
theorem bDeRhamPlusFiberMap_mem_bDeRhamPlusIdeal_pow_of_tendsto {ι : Type*} {l : Filter ι}
    {y : ι → spa P.plus} (hy : Tendsto y l (𝓝 x)) {n : ℕ} {b : BDeRhamPlus π P.plus p f Q}
    (h : ∃ᶠ i in l, bDeRhamPlusFiberMap π f Q (y i) b ∈ bDeRhamPlusIdeal π _ p f Q ^ n) :
    bDeRhamPlusFiberMap π f Q x b ∈ bDeRhamPlusIdeal π _ p f Q ^ n := by
  -- restrict the family to the indices where `b` vanishes to order `n`
  let s := {i | bDeRhamPlusFiberMap π f Q (y i) b ∈ bDeRhamPlusIdeal π _ p f Q ^ n}
  have : (comap ((↑) : s → ι) l).NeBot :=
    comap_neBot_iff_frequently.2 (by rwa [Subtype.range_coe])
  exact bDeRhamPlusFiberMap_mem_bDeRhamPlusIdeal_pow_of_forall π f Q (y := fun i : s ↦ y i)
    (hy.comp tendsto_comap) fun i ↦ i.property

variable {π f Q} (b : BDeRhamPlus π P.plus p f Q)

/-- The locus where the length of `b` is at least `n` is closed. -/
theorem isClosed_setOf_natCast_le_divisorLength (n : ℕ) :
    IsClosed {x | (n : ℕ∞) ≤ divisorLength π f Q b x} := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  exact natCast_le_divisorLength_iff.2 <|
    bDeRhamPlusFiberMap_mem_bDeRhamPlusIdeal_pow_of_tendsto π f Q (y := id) tendsto_id <|
      (mem_closure_iff_frequently.1 hx).mono fun _ hy ↦ natCast_le_divisorLength_iff.1 hy

/-- **Semicontinuity of the length of a completed divisor**, for a single untilt over `E`
(Fargues–Scholze, Lemma VI.3.3): the locus where the length of `b` is at most `m` is open. -/
theorem isOpen_setOf_divisorLength_le (m : ℕ) : IsOpen {x | divisorLength π f Q b x ≤ m} := by
  simpa only [Set.compl_ofPred, Nat.cast_add_one, not_le, ENat.lt_natCast_add_one_iff] using
    (isClosed_setOf_natCast_le_divisorLength b (m + 1)).isOpen_compl

/-- **The length of a completed divisor is upper semicontinuous**, as a function with values in
`ℕ∞`. -/
theorem upperSemicontinuous_divisorLength : UpperSemicontinuous (divisorLength π f Q b) := by
  refine fun x y hxy ↦ ?_
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hxy.ne_top
  filter_upwards [(isOpen_setOf_divisorLength_le b m).mem_nhds hm.ge] with z hz
  exact hz.trans_lt (hm ▸ hxy)

end Semicontinuity

end TauCeti.PerfectoidSpace
