/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Completeness
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Variation
import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic

/-!
# Square integrable functions that transform under a unitary character

Let a group `H` act on a measurable space `X`, let `ω` be a unitary character of `H` and let `ρ` be
a measure on the orbit space `H \ X`. For a function `f` on `X` with `f (h • x) = ω h • f x`, the
norm `‖f x‖` depends only on the orbit of `x`, although `f x` does not. This file constructs the
inner product space `L²(H \ X, ω; ρ)` of the strongly measurable functions of this kind for which
`∫_{H \ X} ‖f‖² dρ` is finite, where two functions are identified if they agree on almost every
orbit. It is a Hilbert space if the functions have values in a Hilbert space. For scalar functions
its elements are the square integrable sections of the Hermitian line bundle on `H \ X` associated
with `ω`; no measurable section of `X → H \ X` is chosen.

The main case is a closed subgroup `H` of a locally compact group `X = G`. For `G` the adelic points
of a reductive group, `H` the product of the rational points and of the adelic points of the
centre, and `ω` a character of the centre, this is the space of square integrable automorphic
functions with central character `ω`.

A function on `H \ X` attached to an invariant function `F` on `X` is written `q ↦ F q.out`, as in
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`.

## Main definitions

* `TauCeti.IsEquivariantL2 ω ρ f`: the function `f` is strongly measurable, transforms under `ω`,
  and is square integrable modulo `H`.
* `TauCeti.EquivariantL2 ω ρ E`: the inner product space `L²(H \ X, ω; ρ)` of functions with values
  in `E`.
* `TauCeti.IsEquivariantL2.toEquivariantL2`: the class of a function.
* `TauCeti.EquivariantL2.liftIsometry`: a norm preserving linear map defined on functions induces a
  linear isometry on the space.

## Main results

* `TauCeti.EquivariantL2.inner_toEquivariantL2`: the inner product is `∫_{H \ X} ⟪f, g⟫ dρ`,
  conjugate linear in the first variable.
* `TauCeti.IsEquivariantL2.toEquivariantL2_eq_iff`: two functions have the same class exactly when
  they agree on almost every orbit.
* `TauCeti.EquivariantL2.instCompleteSpace`: the space is complete if `E` is.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §6.1.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §10.
-/

public noncomputable section

open MeasureTheory MulAction Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {𝕜 H X E : Type*} [RCLike 𝕜] [Group H] [MulAction H X] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ### Square integrable equivariant functions -/

/-- The function `f : X → E` is **square integrable modulo `H` with character `ω`**, for a measure
`ρ` on `H \ X`: it is strongly measurable, `f (h • x) = ω h • f x`, and `∫_{H \ X} ‖f‖² dρ` is
finite. The norm `‖f x‖` depends only on the orbit of `x`, because `|ω h| = 1`. -/
structure IsEquivariantL2 (ω : H →* unitary 𝕜) (ρ : Measure (orbitRel.Quotient H X)) (f : X → E) :
    Prop where
  /-- The function is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable f
  /-- The function transforms under the character `ω`. -/
  map_smul (h : H) (x : X) : f (h • x) = (ω h : 𝕜) • f x
  /-- The norm of the function is square integrable on the orbit space. -/
  memLp_norm : MemLp (fun q : orbitRel.Quotient H X ↦ ‖f q.out‖) 2 ρ

namespace IsEquivariantL2

variable {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H X)} {f g : X → E}

/-- The norm of a function that transforms under a unitary character is invariant. -/
theorem norm_map_smul (hf : IsEquivariantL2 ω ρ f) (h : H) (x : X) : ‖f (h • x)‖ = ‖f x‖ := by
  rw [hf.map_smul, norm_smul, CStarRing.norm_coe_unitary, one_mul]

/-- The norm of the value at the chosen representative of the orbit of `x` is that of the value at
`x`. -/
theorem norm_apply_out_mk (hf : IsEquivariantL2 ω ρ f) (x : X) :
    ‖f (Quotient.mk (orbitRel H X) x).out‖ = ‖f x‖ :=
  MulAction.apply_out_mk_of_smul_invariant (F := fun x ↦ ‖f x‖) hf.norm_map_smul x

/-- The inner product of two functions that transform under the same unitary character is
invariant. -/
theorem inner_map_smul (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) (h : H) (x : X) :
    ⟪f (h • x), g (h • x)⟫_𝕜 = ⟪f x, g x⟫_𝕜 := by
  rw [hf.map_smul, hg.map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  exact (congrArg (· * _) (Unitary.coe_star_mul_self (ω h))).trans (one_mul _)

/-- The inner product of two functions in the space is integrable over the orbit space. -/
theorem integrable_inner (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    Integrable (fun q : orbitRel.Quotient H X ↦ ⟪f q.out, g q.out⟫_𝕜) ρ :=
  (hf.memLp_norm.integrable_mul hg.memLp_norm).mono'
    ((hf.stronglyMeasurable.inner hg.stronglyMeasurable).comp_out_of_smul_invariant
      (hf.inner_map_smul hg)).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_inner_le_norm _ _)

/-- A strongly measurable function that transforms under `ω` and is dominated in norm, on almost
every orbit, by a square integrable function on the orbit space lies in the space. -/
theorem of_norm_le (hm : StronglyMeasurable f)
    (hω : ∀ (h : H) (x : X), f (h • x) = (ω h : 𝕜) • f x) {F : orbitRel.Quotient H X → ℝ}
    (hF : MemLp F 2 ρ) (hle : ∀ᵐ q ∂ρ, ‖f q.out‖ ≤ F q) : IsEquivariantL2 ω ρ f where
  stronglyMeasurable := hm
  map_smul := hω
  memLp_norm := hF.mono' (hm.norm.comp_out_of_smul_invariant fun h x ↦ by
    rw [hω, norm_smul, CStarRing.norm_coe_unitary, one_mul]).aestronglyMeasurable
    (hle.mono fun q hq ↦ by rwa [norm_norm])

variable (ω ρ) in
/-- The zero function lies in the space. -/
protected theorem zero : IsEquivariantL2 ω ρ (0 : X → E) where
  stronglyMeasurable := stronglyMeasurable_zero
  map_smul _ _ := by simp
  memLp_norm := by simp

protected theorem add (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    IsEquivariantL2 ω ρ (f + g) :=
  .of_norm_le (hf.stronglyMeasurable.add hg.stronglyMeasurable)
    (fun h x ↦ by simp only [Pi.add_apply, hf.map_smul, hg.map_smul, smul_add])
    (hf.memLp_norm.add hg.memLp_norm) (.of_forall fun _ ↦ norm_add_le _ _)

protected theorem const_smul (hf : IsEquivariantL2 ω ρ f) (c : 𝕜) :
    IsEquivariantL2 ω ρ (c • f) :=
  .of_norm_le (hf.stronglyMeasurable.const_smul c)
    (fun h x ↦ by simp only [Pi.smul_apply, hf.map_smul, smul_comm c])
    (hf.memLp_norm.const_mul ‖c‖) (.of_forall fun _ ↦ (norm_smul_le _ _))

protected theorem sub (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    IsEquivariantL2 ω ρ (f - g) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hf.add (hg.const_smul (-1 : 𝕜))

end IsEquivariantL2

/-- The functions that are square integrable modulo `H` with character `ω`, as a submodule of all
functions on `X`. -/
def equivariantL2Submodule (ω : H →* unitary 𝕜) (ρ : Measure (orbitRel.Quotient H X))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : Submodule 𝕜 (X → E) where
  carrier := {f | IsEquivariantL2 ω ρ f}
  zero_mem' := .zero ω ρ
  add_mem' := .add
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_equivariantL2Submodule {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H X)}
    {f : X → E} : f ∈ equivariantL2Submodule ω ρ E ↔ IsEquivariantL2 ω ρ f :=
  Iff.rfl

/-- The type of functions that are square integrable modulo `H` with character `ω`, before
functions that agree on almost every orbit are identified. It carries the seminorm
`(∫_{H \ X} ‖f‖² dρ)^(1/2)`, and not the topology of pointwise convergence of the submodule
`TauCeti.equivariantL2Submodule`; this is why it is a separate type. -/
private def PreEquivariantL2 (ω : H →* unitary 𝕜) (ρ : Measure (orbitRel.Quotient H X))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : Type _ :=
  equivariantL2Submodule ω ρ E

namespace PreEquivariantL2

variable {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H X)}

private instance : AddCommGroup (PreEquivariantL2 ω ρ E) :=
  inferInstanceAs (AddCommGroup (equivariantL2Submodule ω ρ E))

private instance : Module 𝕜 (PreEquivariantL2 ω ρ E) :=
  inferInstanceAs (Module 𝕜 (equivariantL2Submodule ω ρ E))

/-- The inner product `∫_{H \ X} ⟪f, g⟫ dρ` on functions. -/
@[instance_reducible]
private def core : PreInnerProductSpace.Core 𝕜 (PreEquivariantL2 ω ρ E) where
  inner f g := ∫ q, ⟪f.val q.out, g.val q.out⟫_𝕜 ∂ρ
  conj_inner_symm f g := by simp only [← integral_conj, inner_conj_symm]
  re_inner_nonneg f := by
    rw [← integral_re (f.property.integrable_inner f.property)]
    exact integral_nonneg fun _ ↦ inner_self_nonneg
  add_left f g k := by
    rw [← integral_add (f.property.integrable_inner k.property)
      (g.property.integrable_inner k.property)]
    exact integral_congr_ae (.of_forall fun _ ↦ inner_add_left _ _ _)
  smul_left f g c := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ inner_smul_left _ _ _)

private instance : SeminormedAddCommGroup (PreEquivariantL2 ω ρ E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)

private instance : InnerProductSpace 𝕜 (PreEquivariantL2 ω ρ E) :=
  .ofCore core

end PreEquivariantL2

/-- **The inner product space `L²(H \ X, ω; ρ)`** of strongly measurable functions `f : X → E` with
`f (h • x) = ω h • f x` and `∫_{H \ X} ‖f‖² dρ < ∞`, modulo equality on almost every orbit. It is a
Hilbert space if `E` is complete (`TauCeti.EquivariantL2.instCompleteSpace`). -/
def EquivariantL2 (ω : H →* unitary 𝕜) (ρ : Measure (orbitRel.Quotient H X))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : Type _ :=
  SeparationQuotient (PreEquivariantL2 ω ρ E)

@[no_expose]
instance EquivariantL2.instNormedAddCommGroup {ω : H →* unitary 𝕜}
    {ρ : Measure (orbitRel.Quotient H X)} : NormedAddCommGroup (EquivariantL2 ω ρ E) :=
  inferInstanceAs (NormedAddCommGroup (SeparationQuotient (PreEquivariantL2 ω ρ E)))

@[no_expose]
instance EquivariantL2.instInnerProductSpace {ω : H →* unitary 𝕜}
    {ρ : Measure (orbitRel.Quotient H X)} : InnerProductSpace 𝕜 (EquivariantL2 ω ρ E) :=
  inferInstanceAs (InnerProductSpace 𝕜 (SeparationQuotient (PreEquivariantL2 ω ρ E)))

variable {ω : H →* unitary 𝕜} {ρ : Measure (orbitRel.Quotient H X)} {f g : X → E}

/-- The class in `L²(H \ X, ω; ρ)` of a function. -/
def IsEquivariantL2.toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) : EquivariantL2 ω ρ E :=
  SeparationQuotient.mk (⟨f, hf⟩ : equivariantL2Submodule ω ρ E)

namespace EquivariantL2

/-- Every element of the space is the class of a function. -/
theorem exists_toEquivariantL2_eq (u : EquivariantL2 ω ρ E) :
    ∃ (f : X → E) (hf : IsEquivariantL2 ω ρ f), hf.toEquivariantL2 = u := by
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk u
  exact ⟨f.val, f.property, rfl⟩

@[elab_as_elim]
theorem induction_on {p : EquivariantL2 ω ρ E → Prop} (u : EquivariantL2 ω ρ E)
    (h : ∀ (f : X → E) (hf : IsEquivariantL2 ω ρ f), p hf.toEquivariantL2) : p u := by
  obtain ⟨f, hf, rfl⟩ := u.exists_toEquivariantL2_eq
  exact h f hf

@[simp]
theorem toEquivariantL2_zero (h : IsEquivariantL2 ω ρ (0 : X → E)) : h.toEquivariantL2 = 0 :=
  (rfl)

theorem toEquivariantL2_add (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    (hf.add hg).toEquivariantL2 = hf.toEquivariantL2 + hg.toEquivariantL2 :=
  (rfl)

theorem toEquivariantL2_sub (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    (hf.sub hg).toEquivariantL2 = hf.toEquivariantL2 - hg.toEquivariantL2 :=
  (rfl)

theorem toEquivariantL2_const_smul (hf : IsEquivariantL2 ω ρ f) (c : 𝕜) :
    (hf.const_smul c).toEquivariantL2 = c • hf.toEquivariantL2 :=
  (rfl)

/-- **The inner product** of `L²(H \ X, ω; ρ)` is `∫_{H \ X} ⟪f, g⟫ dρ`. -/
theorem inner_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    ⟪hf.toEquivariantL2, hg.toEquivariantL2⟫_𝕜 = ∫ q, ⟪f q.out, g q.out⟫_𝕜 ∂ρ :=
  (rfl)

/-- The squared norm of the class of `f` is `∫_{H \ X} ‖f‖² dρ`. -/
theorem norm_sq_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    ‖hf.toEquivariantL2‖ ^ 2 = ∫ q, ‖f q.out‖ ^ 2 ∂ρ := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_toEquivariantL2,
    ← integral_re (hf.integrable_inner hf)]
  simp only [inner_self_eq_norm_sq]

/-- The norm of the class of `f` is the `L²` norm of `‖f‖` on the orbit space. -/
theorem norm_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    ‖hf.toEquivariantL2‖ = ‖hf.memLp_norm.toLp‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toEquivariantL2,
    ← inner_self_eq_norm_sq (𝕜 := ℝ), L2.inner_def, RCLike.re_to_real]
  refine integral_congr_ae (hf.memLp_norm.coeFn_toLp.mono fun q hq ↦ ?_)
  simp only [hq, real_inner_self_eq_norm_sq, norm_norm]

/-- The extended norm of the class of `f` is the `L²` seminorm of `‖f‖` on the orbit space. -/
theorem eNorm_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    ‖hf.toEquivariantL2‖ₑ = eLpNorm (fun q ↦ ‖f q.out‖) 2 ρ := by
  rw [← ofReal_norm, norm_toEquivariantL2, ofReal_norm, Lp.eNorm_toLp]

end EquivariantL2

namespace IsEquivariantL2

/-- **Equality in `L²(H \ X, ω; ρ)`**: two functions have the same class exactly when they agree on
almost every orbit. -/
theorem toEquivariantL2_eq_iff (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g) :
    hf.toEquivariantL2 = hg.toEquivariantL2 ↔ ∀ᵐ q ∂ρ, f q.out = g q.out := by
  rw [← sub_eq_zero, ← EquivariantL2.toEquivariantL2_sub, ← eNorm_eq_zero,
    EquivariantL2.eNorm_toEquivariantL2, eLpNorm_eq_zero_iff two_ne_zero]
  refine eventually_congr (.of_forall fun q ↦ ?_)
  rw [Pi.zero_apply, norm_eq_zero, Pi.sub_apply, sub_eq_zero]

/-- The class of `f` vanishes exactly when `f` vanishes on almost every orbit. -/
theorem toEquivariantL2_eq_zero_iff (hf : IsEquivariantL2 ω ρ f) :
    hf.toEquivariantL2 = 0 ↔ ∀ᵐ q ∂ρ, f q.out = 0 := by
  rw [← EquivariantL2.toEquivariantL2_zero (.zero ω ρ), hf.toEquivariantL2_eq_iff]
  rfl

/-- Finite sums of functions in the space lie in the space. -/
protected theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i, IsEquivariantL2 ω ρ (f i)) : IsEquivariantL2 ω ρ (∑ i ∈ s, f i) :=
  mem_equivariantL2Submodule.1 <| Submodule.sum_mem _ fun i _ ↦ mem_equivariantL2Submodule.2 (hf i)

theorem toEquivariantL2_sum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i, IsEquivariantL2 ω ρ (f i)) :
    (IsEquivariantL2.sum s hf).toEquivariantL2 = ∑ i ∈ s, (hf i).toEquivariantL2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    exact EquivariantL2.toEquivariantL2_add _ _

end IsEquivariantL2

namespace EquivariantL2

/-! ### Completeness -/

/-- Let `f n` be strongly measurable functions with values in a Hilbert space that transform under
`ω`. Then some strongly measurable function that transforms under `ω` is equal to the sum of the
series `∑ f n` wherever this converges absolutely. -/
private theorem exists_equivariant_eq_tsum [CompleteSpace E] {f : ℕ → X → E}
    (hf : ∀ n, StronglyMeasurable (f n))
    (hω : ∀ n (h : H) (x : X), f n (h • x) = (ω h : 𝕜) • f n x) :
    ∃ g : X → E, StronglyMeasurable g ∧ (∀ (h : H) (x : X), g (h • x) = (ω h : 𝕜) • g x) ∧
      ∀ x, (Summable fun n ↦ ‖f n x‖) → g x = ∑' n, f n x := by
  -- The series converges absolutely on an invariant measurable set `S`; extend its sum by zero.
  let S : Set X := {x | ∑' n, ‖f n x‖ₑ ≠ ∞}
  have hS : MeasurableSet S :=
    (Measurable.tsum fun n ↦ (hf n).eNorm) (measurableSet_singleton (∞ : ℝ≥0∞)).compl
  have hSsum {x : X} (hx : x ∈ S) : Summable fun n ↦ f n x :=
    .of_norm (by simpa using ENNReal.summable_toReal hx)
  have hSinv (h : H) (x : X) : h • x ∈ S ↔ x ∈ S := by
    simp only [S, Set.mem_ofPred_eq, hω, ← ofReal_norm, norm_smul, CStarRing.norm_coe_unitary,
      one_mul]
  let g : X → E := S.indicator fun x ↦ ∑' n, f n x
  have hlim (x : X) : Tendsto
      (fun n ↦ S.indicator (∑ i ∈ Finset.range n, f i) x) atTop (𝓝 (g x)) := by
    by_cases hx : x ∈ S
    · simpa only [g, Set.indicator_of_mem hx, Finset.sum_apply] using
        (hSsum hx).hasSum.tendsto_sum_nat
    · simp only [g, Set.indicator_of_notMem hx, tendsto_const_nhds]
  refine ⟨g, stronglyMeasurable_of_tendsto atTop (fun n ↦
    (Finset.stronglyMeasurable_sum _ fun i _ ↦ hf i).indicator hS) (tendsto_pi_nhds.2 hlim),
    fun h x ↦ ?_, fun x hx ↦ Set.indicator_of_mem ?_ _⟩
  · by_cases hx : x ∈ S
    · simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem ((hSinv h x).2 hx), hω,
        tsum_const_smul'']
    · simp only [g, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hSinv h x).1 hx),
        smul_zero]
  · simpa only [S, Set.mem_ofPred_eq, ← ofReal_norm] using hx.tsum_ofReal_ne_top

/-- **The space `L²(H \ X, ω; ρ)` is complete**, for functions with values in a Hilbert space. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (EquivariantL2 ω ρ E) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  choose f hf hfu using fun n ↦ (u n).exists_toEquivariantL2_eq
  have hmeas (n : ℕ) : StronglyMeasurable fun q : orbitRel.Quotient H X ↦ ‖f n q.out‖ :=
    (hf n).stronglyMeasurable.norm.comp_out_of_smul_invariant (hf n).norm_map_smul
  -- The partial sums `F n` of the norms converge to some `W`, almost everywhere and in `L²`.
  let F (n : ℕ) (q : orbitRel.Quotient H X) : ℝ := ∑ i ∈ Finset.range n, ‖f i q.out‖
  have hV : eLpNorm (fun q ↦ ∑' n, ‖F (n + 1) q - F n q‖ₑ) 2 ρ ≠ ∞ := by
    have h : ∑' n, ‖u n‖ₑ ≠ ∞ := by
      simpa only [← ofReal_norm] using hu.tsum_ofReal_ne_top
    refine ne_top_of_le_ne_top h ?_
    simp only [F, Finset.sum_range_succ, add_sub_cancel_left, ← hfu, eNorm_toEquivariantL2]
    simpa only [eLpNorm_eNorm _ (hmeas _).aestronglyMeasurable] using
      eLpNorm_tsum_le (μ := ρ) (fun n ↦ (hmeas n).measurable.eNorm.aemeasurable) one_le_two
  obtain ⟨W, hW, hWmem, hWlim⟩ := exists_ae_tendsto_and_tendsto_eLpNorm_of_eLpNorm_tsum_ne_top
    two_ne_zero ENNReal.ofNat_ne_top
    (fun n ↦ (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hmeas i).aestronglyMeasurable) hV
  -- Let `g` be the sum of the series of the `f n` where it converges absolutely.
  obtain ⟨g, hg_meas, hg_smul, hg_sum⟩ := exists_equivariant_eq_tsum
    (fun n ↦ (hf n).stronglyMeasurable) fun n ↦ (hf n).map_smul
  -- The tails of the series are dominated by the tails of the series of norms.
  have hle : ∀ᵐ q ∂ρ, ∀ n, ‖(∑ i ∈ Finset.range n, f i) q.out - g q.out‖ ≤ ‖(F n - W) q‖ := by
    filter_upwards [hW] with q hq n
    have hsum : HasSum (fun i ↦ ‖f i q.out‖) (W q) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ norm_nonneg _) _).2 hq
    have hW_sub : W q - F n q = ∑' i, ‖f (i + n) q.out‖ := by
      rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
    calc ‖(∑ i ∈ Finset.range n, f i) q.out - g q.out‖ = ‖∑' i, f (i + n) q.out‖ := by
          rw [hg_sum _ hsum.summable, Finset.sum_apply,
            ← hsum.summable.of_norm.sum_add_tsum_nat_add n, sub_add_cancel_left, norm_neg]
      _ ≤ W q - F n q := hW_sub ▸ norm_tsum_le_tsum_norm ((summable_nat_add_iff n).2 hsum.summable)
      _ ≤ ‖(F n - W) q‖ := by
          rw [Pi.sub_apply, norm_sub_rev]
          exact Real.le_norm_self _
  have hg : IsEquivariantL2 ω ρ g := .of_norm_le hg_meas hg_smul (hWmem 0).norm <| by
    filter_upwards [hle] with q hq using by simpa [F] using hq 0
  refine ⟨hg.toEquivariantL2, tendsto_iff_eNorm_sub_tendsto_zero.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWlim (fun _ ↦ zero_le)
      fun n ↦ ?_⟩
  have hsum := IsEquivariantL2.sum (Finset.range n) hf
  have h : ∑ i ∈ Finset.range n, u i - hg.toEquivariantL2 = (hsum.sub hg).toEquivariantL2 := by
    rw [toEquivariantL2_sub hsum hg, IsEquivariantL2.toEquivariantL2_sum _ hf]
    simp only [hfu]
  rw [h, eNorm_toEquivariantL2]
  exact eLpNorm_mono_ae (hsum.sub hg).memLp_norm.aestronglyMeasurable
    (hle.mono fun q hq ↦ by simpa only [norm_norm, Pi.sub_apply] using hq n)

/-! ### Isometries defined on functions -/

section Lift

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Isometries out of `L²(H \ X, ω; ρ)`**: a linear map `T` to a normed space, defined on the
functions that represent the elements of the space, which preserves the norm induces a linear
isometry on the space. -/
def liftIsometry (T : ∀ f : X → E, IsEquivariantL2 ω ρ f → W)
    (map_add : ∀ f g (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g),
      T (f + g) (hf.add hg) = T f hf + T g hg)
    (map_smul : ∀ (c : 𝕜) f (hf : IsEquivariantL2 ω ρ f),
      T (c • f) (hf.const_smul c) = c • T f hf)
    (norm_map : ∀ f (hf : IsEquivariantL2 ω ρ f), ‖T f hf‖ = ‖hf.toEquivariantL2‖) :
    EquivariantL2 ω ρ E →ₗᵢ[𝕜] W :=
  let T₀ : PreEquivariantL2 ω ρ E →ₗᵢ[𝕜] W :=
    { toFun f := T f.val f.property
      map_add' f g := map_add f.val g.val f.property g.property
      map_smul' c f := map_smul c f.val f.property
      norm_map' f := norm_map f.val f.property }
  { SeparationQuotient.liftCLM T₀.toContinuousLinearMap fun _ _ h ↦
      (h.map T₀.continuous).eq with
    norm_map' := fun u ↦ by
      obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk u
      exact norm_map f.val f.property }

@[simp]
theorem liftIsometry_toEquivariantL2 (T : ∀ f : X → E, IsEquivariantL2 ω ρ f → W) (map_add)
    (map_smul) (norm_map) (hf : IsEquivariantL2 ω ρ f) :
    liftIsometry (𝕜 := 𝕜) T map_add map_smul norm_map hf.toEquivariantL2 = T f hf :=
  (rfl)

end Lift

end EquivariantL2

end TauCeti
