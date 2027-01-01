/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Haar measure of congruence classes in finite powers of the p-adic integers

Reduction modulo p^n sends normalized Haar measure to the uniform measure.
-/

@[expose] public section

namespace PadicInt.Congruence
open MeasureTheory Set TopologicalSpace Function
open scoped ENNReal
noncomputable section
variable (p : ℕ) [Fact p.Prime] (d : ℕ)

/-- The input space for a polynomial in d variables. -/
abbrev Input := Fin d → ℤ_[p]
/-- The quotient of the input space at the specified precision. -/
abbrev Level (n : ℕ) := Fin d → ZMod (p^n)

/-- The Borel σ-algebra on the p-adic input space. -/
scoped instance inputMeasurableSpace : MeasurableSpace (Input p d) := borel _
scoped instance inputBorelSpace : BorelSpace (Input p d) := ⟨rfl⟩

/-- The compact open domain used to normalize Haar measure. -/
def domain : PositiveCompacts (Input p d) where
  carrier := univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized additive Haar measure on the full input space. -/
def haar : Measure (Input p d) := Measure.addHaarMeasure (domain p d)

instance prob : IsProbabilityMeasure (haar p d) := ⟨Measure.addHaarMeasure_self⟩

/-- Reduce each coordinate modulo the given power of p. -/
def reduce (n : ℕ) (z : Input p d) : Level p d n := fun i => PadicInt.toZModPow n (z i)

/-- Every residue vector has a p-adic lift. -/
theorem onto (n : ℕ) : Surjective (reduce p d n) := by
  intro x
  refine ⟨fun i => ((x i).val : ℤ_[p]),?_⟩
  funext i
  simp only [reduce,map_natCast,ZMod.natCast_zmod_val]

/-- Every fiber is a compact affine translate of a scaled copy of the domain. -/
theorem fiber_closed (n : ℕ) (x : Level p d n) : IsClosed (reduce p d n ⁻¹' {x}) := by
  obtain ⟨a,rfl⟩ := onto p d n x
  let f (z : Input p d) : Input p d := fun i => a i + (p : ℤ_[p])^n * z i
  have E : reduce p d n ⁻¹' {reduce p d n a} = Set.range f := by
    ext z
    change reduce p d n z=reduce p d n a ↔ _
    have eq (i : Fin d) : reduce p d n z i=reduce p d n a i ↔
        ∃ b : ℤ_[p], z i=a i+(p : ℤ_[p])^n*b := by
      change PadicInt.toZModPow n (z i)=PadicInt.toZModPow n (a i) ↔ _
      rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
      exact exists_congr (fun b => by rw [sub_eq_iff_eq_add'])
    constructor
    · intro h
      choose b hb using fun i => (eq i).mp (congrFun h i)
      exact ⟨b,(funext hb).symm⟩
    · rintro ⟨b,hb⟩
      exact funext fun i => (eq i).mpr ⟨b i,(congrFun hb i).symm⟩
  rw [E]
  exact (isCompact_range (show Continuous f from continuous_pi fun i =>
    continuous_const.add (continuous_const.mul (continuous_apply i)))).isClosed

/-- The Haar probability of any one residue class. -/
theorem fiber_real (n : ℕ) (x : Level p d n) :
    (haar p d).real (reduce p d n ⁻¹' {x}) = ((p:ℝ)^(d*n))⁻¹ := by
  let μ := haar p d
  let f := reduce p d n
  let B (y : Level p d n) := f ⁻¹' {y}
  let _ : Measure.IsAddLeftInvariant μ := by unfold μ haar;infer_instance
  have hB (y : Level p d n) : MeasurableSet (B y) := (fiber_closed p d n y).measurableSet
  have he (y : Level p d n) : μ.real (B y)=μ.real (B x) := by
    obtain ⟨z,hz⟩ := onto p d n (x-y)
    have hpre : (fun w : Input p d => z+w) ⁻¹' B x = B y := by
      ext w
      change f (z+w)=x ↔ f w=y
      have hadd : f (z+w)=f z+f w := by funext i;exact map_add (PadicInt.toZModPow n) _ _
      rw [hadd,show f z=x-y from hz]
      constructor
      · intro h
        exact add_left_cancel (h.trans (sub_add_cancel x y).symm)
      · intro h
        rw [h,sub_add_cancel]
    rw [←hpre,Measure.real,measure_preimage_add]
    rfl
  have hd : Pairwise (Disjoint on B) := fun _ _ h => (disjoint_singleton.mpr h).preimage f
  have hu : (⋃ y, B y) = univ := by ext; simp [B]
  have hsum := measureReal_iUnion_fintype (μ:=μ) hd hB
  rw [hu,probReal_univ] at hsum
  have hc : Fintype.card (Level p d n)=p^(d*n) := by
    change Fintype.card (Fin d → ZMod (p^n))=_
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,←pow_mul,Nat.mul_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_pow] at hsum
  exact eq_inv_of_mul_eq_one_right hsum.symm

/-- The probability of a family of congruence classes is its normalized count. -/
theorem digits (n : ℕ) (s : Set (Level p d n)) :
    (haar p d).real (reduce p d n ⁻¹' s) = (Nat.card s:ℝ) / (p:ℝ)^(d*n) := by
  classical
  let B (x : s) := reduce p d n ⁻¹' {x.val}
  have e : reduce p d n ⁻¹' s = ⋃ x, B x := by
    ext z
    simp [B]
  have hd : Pairwise (Disjoint on B) := fun _ _ h =>
    (disjoint_singleton.mpr (mt Subtype.ext h)).preimage _
  have hm (x : s) : MeasurableSet (B x) := (fiber_closed _ _ _ _).measurableSet
  rw [e,measureReal_iUnion_fintype hd hm]
  simp only [B,fiber_real,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    div_eq_mul_inv]

end
end PadicInt.Congruence
