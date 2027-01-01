/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic

/-!
# Mass of functionals on vector-valued test functions

For a map `f : 𝓓^{n}(Ω, F) → V` from `F`-valued test functions on an open set `Ω` of a real
normed space `E` to a real normed space `V`, the *mass* is the extended supremum

`mass f = ⨆ { ‖f φ‖ₑ | φ ∈ 𝓓^{n}(Ω, F), ‖φ x‖ ≤ 1 for all x }`,

and the *local mass* `localMass f U` takes the same supremum over the tests supported in `U`.
With `F = E [⋀^Fin k]→L[ℝ] ℝ` and `V = ℝ`, a continuous linear `f` is a `k`-current on `Ω`, the
pointwise norm of a test form is the `ContinuousAlternatingMap` operator norm, and `mass f` is the
extended mass of the current with respect to this norm; it is often infinite. When `E` is an
inner-product space the operator norm on forms is the comass, so `mass f` is then Federer's mass;
this comparison is not proved in this file. A current has *locally finite mass* when it satisfies
an order-zero bound on the tests supported in each compact subset of `Ω`.

## Main declarations

* `Distribution.localMassWithComass`: local mass with a pointwise seminorm field, with
  monotonicity, subadditivity, homogeneity and weak lower semicontinuity.
* `Distribution.mass`, `Distribution.localMass`: the extended mass and local mass for the
  reference norm, recovered from `localMassWithComass` by `localMassWithComass_normSeminorm`.
* `Distribution.localMass_iUnion_of_directed`: the local mass on the union of a directed family of
  open sets is the supremum of the local masses.
* `Distribution.enorm_apply_le_localMass_mul`: for linear `T`,
  `‖T φ‖ₑ ≤ localMass T U * ‖φ‖_∞` when `φ` is supported in `U`.
* `Distribution.localMass_comp_le_of_enorm_apply_le`,
  `Distribution.HasLocallyFiniteMass.comp_of_norm_apply_le`: precomposition with a pointwise
  bounded map of test functions (such a map does not enlarge supports).
* `Distribution.mass_eq_zero_iff`: a linear map has mass zero exactly when it vanishes.
* `Distribution.mass_eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every
  linear map has mass zero.
* `Distribution.localMass_add_localMass_le`: for a real-valued linear map, the local masses on
  disjoint sets add up to at most the local mass on their union (for countably or uncountably
  many sets, `Distribution.tsum_localMass_le_localMass_iUnion`), and
  `Distribution.localMass_eq_iSup_ofReal_apply` drops the absolute value from its local mass.
* `Distribution.mass_add_le`, `Distribution.mass_smul`: the triangle inequality and homogeneity.
* `Distribution.lowerSemicontinuous_mass`: mass is lower semicontinuous for pointwise
  (weak) convergence; `Distribution.mass_le_liminf` is the corresponding `liminf` bound.
* `Distribution.tendsto_apply_of_tendsto_mass_sub`: convergence in mass implies weak convergence;
  `Distribution.tendsto_apply_of_tendsto_localMass_sub` is the local version, and
  `Distribution.hasSum_succ_sub_apply_of_tendsto_localMass_sub` sums the successive differences.
* `Distribution.mass_comp_monoCLM`: the mass of the restriction to an open `Ω' ⊆ Ω` is the local
  mass on `Ω'`; `Distribution.localMass_comp_monoCLM` gives the local version.
* `Distribution.HasLocallyFiniteMass.comp_monoCLM`: open restriction preserves local finiteness.
* `Distribution.HasLocallyFiniteMass` and
  `Distribution.hasLocallyFiniteMass_iff_localMass_ne_top`: local finiteness of mass by order-zero
  bounds and its variational characterization.
* `Distribution.exists_eq_of_tendsto_of_mass_le`: a pointwise limit, along any nontrivial filter, of
  continuous linear maps with a common finite mass bound is a continuous linear map with the same
  bound.
* `Distribution.exists_tendsto_of_mass_le`: a sequence of continuous linear maps with a common
  finite mass bound which is Cauchy on each test has a continuous linear limit with the same bound,
  and `Distribution.exists_hasSum_of_tsum_mass_ne_top` sums a series of summable mass.
* `Distribution.HasLocallyFiniteMass.exists_nonneg_bound`: on a compact subset, an order-zero bound
  with a nonnegative constant, tested against any pointwise bound on the test function.
* `Distribution.mass_apply_apply`: the point evaluation `φ ↦ ℓ (φ x)` has mass `‖ℓ‖`; in particular
  the degree-zero point current has mass one (`Distribution.mass_apply_finZero`).
* `Distribution.mass_integral_apply`: integration against a locally integrable field `G` has mass
  `∫_Ω ‖G‖`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the mass of a current).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2 (currents and their mass).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set TestFunction
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  {Ω : Opens E} {n : ℕ∞}

section VaryingComass

local notation "Test" => 𝓓^{n}(Ω, F)

/-- The supremum of `‖T φ‖ₑ` over `C^n` test functions supported in `U` with
`p x (φ x) ≤ 1` for every `x ∈ U`. -/
def localMassWithComass (p : E → Seminorm ℝ F) (T : Test → V)
    (U : Set E) : ℝ≥0∞ :=
  ⨆ (φ : Test) (_ : tsupport φ ⊆ U) (_ : ∀ x ∈ U, p x (φ x) ≤ 1), ‖T φ‖ₑ

variable {p q : E → Seminorm ℝ F} {T S : 𝓓^{n}(Ω, F) → V} {U U' : Set E} {M : ℝ≥0∞}

private theorem forall_comass_le_one_of_tsupport_subset {φ : Test}
    (hφ : tsupport φ ⊆ U) (hφp : ∀ x ∈ U, p x (φ x) ≤ 1) : ∀ x, p x (φ x) ≤ 1 := by
  intro x
  by_cases hx : x ∈ U
  · exact hφp x hx
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h)), map_zero]
    exact zero_le_one

/-- Every admissible test is bounded by the local mass with the given comass. -/
theorem enorm_le_localMassWithComass {φ : Test} (hφ : tsupport φ ⊆ U)
    (hφp : ∀ x ∈ U, p x (φ x) ≤ 1) : ‖T φ‖ₑ ≤ localMassWithComass p T U :=
  le_iSup₂_of_le φ hφ (le_iSup_of_le hφp le_rfl)

/-- To bound the comass local mass it suffices to bound the action on all admissible tests. -/
theorem localMassWithComass_le_iff :
    localMassWithComass p T U ≤ M ↔
      ∀ φ : Test, tsupport φ ⊆ U → (∀ x ∈ U, p x (φ x) ≤ 1) → ‖T φ‖ₑ ≤ M := by
  simp only [localMassWithComass, iSup_le_iff]

/-- Enlarging the set of allowed supports increases local mass. -/
@[gcongr] theorem localMassWithComass_mono (h : U ⊆ U') :
    localMassWithComass p T U ≤ localMassWithComass p T U' := by
  exact localMassWithComass_le_iff.2 fun φ hφ hφp ↦
    enorm_le_localMassWithComass (hφ.trans h)
      (fun x _ ↦ forall_comass_le_one_of_tsupport_subset hφ hφp x)

/-- Increasing the comass decreases its dual local mass. -/
theorem localMassWithComass_antitone_comass (h : ∀ x ∈ U, q x ≤ p x) :
    localMassWithComass p T U ≤ localMassWithComass q T U :=
  localMassWithComass_le_iff.2 fun φ hφ hφp ↦
    enorm_le_localMassWithComass hφ (fun x hx ↦ (h x hx (φ x)).trans (hφp x hx))

/-- The zero function has zero local mass for any comass field. -/
@[simp] theorem localMassWithComass_zero :
    localMassWithComass p (0 : Test → V) U = 0 := by
  simp [localMassWithComass]

/-- Local mass with a fixed comass field is subadditive. -/
theorem localMassWithComass_add_le :
    localMassWithComass p (T + S) U ≤ localMassWithComass p T U + localMassWithComass p S U :=
  localMassWithComass_le_iff.2 fun _ h h' ↦ (eNorm_add_le _ _).trans
    (add_le_add (enorm_le_localMassWithComass h h') (enorm_le_localMassWithComass h h'))

/-- Scalar multiplication of the functional scales its local mass by the scalar's norm. -/
@[simp] theorem localMassWithComass_smul [NormedSpace ℝ V] (a : ℝ) :
    localMassWithComass p (a • T) U = ‖a‖ₑ * localMassWithComass p T U := by
  simp only [localMassWithComass, ENNReal.mul_iSup, Pi.smul_apply, eNorm_smul]

/-- Negating the functional preserves its local mass. -/
@[simp] theorem localMassWithComass_neg :
    localMassWithComass p (-T) U = localMassWithComass p T U := by
  simp only [localMassWithComass, Pi.neg_apply, eNorm_neg]

/-- The local mass of a difference is bounded by the sum of the local masses. -/
theorem localMassWithComass_sub_le :
    localMassWithComass p (T - S) U ≤ localMassWithComass p T U + localMassWithComass p S U := by
  simpa [sub_eq_add_neg] using localMassWithComass_add_le (p := p) (T := T) (S := -S) (U := U)

/-- Local mass with a fixed comass field is lower semicontinuous in the topology of pointwise
convergence on tests. -/
theorem lowerSemicontinuous_localMassWithComass (p : E → Seminorm ℝ F) (U : Set E) :
    LowerSemicontinuous fun T : Test → V ↦ localMassWithComass p T U :=
  lowerSemicontinuous_biSup fun φ _ ↦ lowerSemicontinuous_iSup fun _ ↦
    (continuous_eNorm.comp (continuous_apply φ)).lowerSemicontinuous

/-- Weak convergence against test functions gives the local mass lower bound for a fixed
comass field. -/
theorem localMassWithComass_le_liminf_of_tendsto_apply
    {ι : Type*} {l : Filter ι} {Tᵢ : ι → Test → V}
    (hT : ∀ φ, Tendsto (fun i ↦ Tᵢ i φ) l (𝓝 (T φ))) :
    localMassWithComass p T U ≤ liminf (fun i ↦ localMassWithComass p (Tᵢ i) U) l := by
  calc
    localMassWithComass p T U ≤ liminf (fun S ↦ localMassWithComass p S U) (𝓝 T) :=
      LowerSemicontinuousAt.le_liminf (lowerSemicontinuous_localMassWithComass p U T)
    _ ≤ liminf (fun S ↦ localMassWithComass p S U) (map Tᵢ l) :=
      liminf_le_liminf_of_le (tendsto_pi_nhds.2 hT)
    _ = _ := (liminf_comp _ _ _).symm

end VaryingComass

section Defs

/-- The local mass of `f` on a set `U`: the supremum of `‖f φ‖ₑ` over the tests `φ` supported in
`U` with `‖φ x‖ ≤ 1` everywhere. -/
def localMass (f : 𝓓^{n}(Ω, F) → V) (U : Set E) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓^{n}(Ω, F)) (_ : tsupport φ ⊆ U) (_ : ∀ x, ‖φ x‖ ≤ 1), ‖f φ‖ₑ

/-- The (extended) mass of `f`: the supremum of `‖f φ‖ₑ` over the tests `φ` with `‖φ x‖ ≤ 1`
everywhere. With `F` a space of alternating forms, this is the mass of the current with respect to
the operator norm on forms (which is the comass when `E` is an inner-product space); it may be
infinite. -/
def mass (f : 𝓓^{n}(Ω, F) → V) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓^{n}(Ω, F)) (_ : ∀ x, ‖φ x‖ ≤ 1), ‖f φ‖ₑ

end Defs

variable {f g : 𝓓^{n}(Ω, F) → V} {U U' : Set E} {φ : 𝓓^{n}(Ω, F)} {c : ℝ≥0∞}

section Basic

theorem enorm_le_localMass (hφU : tsupport φ ⊆ U) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖f φ‖ₑ ≤ localMass f U :=
  le_iSup₂_of_le φ hφU <| le_iSup_of_le hφ le_rfl

theorem enorm_le_mass (hφ : ∀ x, ‖φ x‖ ≤ 1) : ‖f φ‖ₑ ≤ mass f :=
  le_iSup₂_of_le φ hφ le_rfl

theorem localMass_le_iff :
    localMass f U ≤ c ↔ ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ U → (∀ x, ‖φ x‖ ≤ 1) → ‖f φ‖ₑ ≤ c := by
  simp only [localMass, iSup_le_iff]

theorem mass_le_iff : mass f ≤ c ↔ ∀ φ : 𝓓^{n}(Ω, F), (∀ x, ‖φ x‖ ≤ 1) → ‖f φ‖ₑ ≤ c := by
  simp only [mass, iSup_le_iff]

/-- The locally constant norm field recovers the usual local mass. -/
@[simp] theorem localMassWithComass_normSeminorm :
    localMassWithComass (fun _ ↦ normSeminorm ℝ F) f U = localMass f U := by
  apply le_antisymm
  · exact localMassWithComass_le_iff.2 fun _ hφ hφp ↦
      enorm_le_localMass hφ (by
        simpa only [coe_normSeminorm] using forall_comass_le_one_of_tsupport_subset hφ hφp)
  · exact localMass_le_iff.2 fun φ hφ hφp ↦
      enorm_le_localMassWithComass hφ (fun x _ ↦ by
        simpa only [coe_normSeminorm] using hφp x)

/-- The local mass on any set containing `Ω` is the mass. -/
theorem localMass_eq_mass_of_subset (h : (Ω : Set E) ⊆ U) : localMass f U = mass f :=
  le_antisymm (localMass_le_iff.2 fun _ _ hφ => enorm_le_mass hφ)
    (mass_le_iff.2 fun φ hφ => enorm_le_localMass (φ.tsupport_subset.trans h) hφ)

@[simp]
theorem localMass_univ : localMass f univ = mass f :=
  localMass_eq_mass_of_subset (subset_univ _)

@[gcongr]
theorem localMass_mono (h : U ⊆ U') : localMass f U ≤ localMass f U' := by
  simpa only [localMassWithComass_normSeminorm] using
    localMassWithComass_mono (p := fun _ ↦ normSeminorm ℝ F) (T := f) h

theorem localMass_le_mass : localMass f U ≤ mass f :=
  localMass_univ (f := f) ▸ localMass_mono (subset_univ U)

/-- **Continuity of the local mass along open sets.** The local mass on the union of a directed
family of open sets is the supremum of the local masses, since a test supported in the union has
compact support, so it is supported in one of the sets. -/
theorem localMass_iUnion_of_directed {ι : Type*} [Nonempty ι] {W : ι → Set E}
    (hW : ∀ i, IsOpen (W i)) (hd : Directed (· ⊆ ·) W) :
    localMass f (⋃ i, W i) = ⨆ i, localMass f (W i) := by
  refine le_antisymm (localMass_le_iff.2 fun φ hφW hφ => ?_)
    (iSup_le fun i => localMass_mono (subset_iUnion W i))
  obtain ⟨i, hi⟩ := φ.hasCompactSupport.isCompact.elim_directed_cover W hW hφW hd
  exact le_iSup_of_le i (enorm_le_localMass hi hφ)

@[simp]
theorem localMass_zero : localMass (0 : 𝓓^{n}(Ω, F) → V) U = 0 := by
  simpa only [localMassWithComass_normSeminorm] using
    (localMassWithComass_zero (p := fun _ ↦ normSeminorm ℝ F) (Ω := Ω) (n := n) (V := V)
      (U := U))

@[simp]
theorem mass_zero : mass (0 : 𝓓^{n}(Ω, F) → V) = 0 := by
  simp [mass]

theorem localMass_add_le : localMass (f + g) U ≤ localMass f U + localMass g U := by
  simpa only [localMassWithComass_normSeminorm] using
    localMassWithComass_add_le (p := fun _ ↦ normSeminorm ℝ F) (T := f) (S := g) (U := U)

theorem mass_add_le : mass (f + g) ≤ mass f + mass g := by
  simpa using localMass_add_le (f := f) (g := g) (U := univ)

@[simp]
theorem localMass_smul [NormedSpace ℝ V] (a : ℝ) : localMass (a • f) U = ‖a‖ₑ * localMass f U := by
  simpa only [localMassWithComass_normSeminorm] using
    localMassWithComass_smul (p := fun _ ↦ normSeminorm ℝ F) (T := f) (U := U) a

@[simp]
theorem mass_smul [NormedSpace ℝ V] (a : ℝ) : mass (a • f) = ‖a‖ₑ * mass f := by
  simpa using localMass_smul (f := f) (U := univ) a

@[simp]
theorem localMass_neg : localMass (-f) U = localMass f U := by
  simpa only [localMassWithComass_normSeminorm] using
    localMassWithComass_neg (p := fun _ ↦ normSeminorm ℝ F) (T := f) (U := U)

@[simp]
theorem mass_neg : mass (-f) = mass f := by
  simpa using localMass_neg (f := f) (U := univ)

theorem localMass_sub_le : localMass (f - g) U ≤ localMass f U + localMass g U := by
  simpa only [localMassWithComass_normSeminorm] using
    localMassWithComass_sub_le (p := fun _ ↦ normSeminorm ℝ F) (T := f) (S := g) (U := U)

theorem mass_sub_le : mass (f - g) ≤ mass f + mass g := by
  simpa [sub_eq_add_neg] using mass_add_le (f := f) (g := -g)

/-- The mass of a finite sum is at most the sum of the masses. -/
theorem mass_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝓓^{n}(Ω, F) → V) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) :=
  Finset.le_sum_of_subadditive _ mass_zero.le (fun _ _ ↦ mass_add_le) s f

/-- Changing the values of test functions by a linear isometric equivalence preserves mass. -/
@[simp]
theorem mass_comp_postcompCLM_linearIsometryEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : 𝓓^{n}(Ω, F) → V) (e : G ≃ₗᵢ[ℝ] F) :
    mass (f ∘ TestFunction.postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap) =
      mass f := by
  refine le_antisymm (mass_le_iff.2 fun ψ hψ => ?_) (mass_le_iff.2 fun φ hφ => ?_)
  · exact enorm_le_mass (f := f) (by simpa using hψ)
  · let ψ := TestFunction.postcompCLM e.symm.toContinuousLinearEquiv.toContinuousLinearMap φ
    have hψ : ∀ x, ‖ψ x‖ ≤ 1 := by simpa [ψ] using hφ
    have hφ' : TestFunction.postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap ψ = φ :=
      TestFunction.ext fun x => by simp [ψ]
    simpa [Function.comp_apply, hφ'] using
      (enorm_le_mass (f := f ∘
        TestFunction.postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap) hψ)

end Basic

section Linear

variable [NormedSpace ℝ V] {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) V] [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) V]

/-- The mass bound: a linear map evaluated on a test supported in `U` is bounded by the local mass
on `U` times the supremum norm of the test. -/
theorem enorm_apply_le_localMass_mul (T : 𝓕) (hφU : tsupport φ ⊆ U) :
    ‖T φ‖ₑ ≤ localMass T U * ‖φ.toBoundedContinuousFunction‖ₑ := by
  set b := ‖φ.toBoundedContinuousFunction‖
  rcases (norm_nonneg φ.toBoundedContinuousFunction).eq_or_lt with hb | hb
  · have hφ0 : φ = 0 := TestFunction.ext fun x => by
      simpa [TestFunction.coe_toBoundedContinuousFunction] using
        (BoundedContinuousFunction.norm_le le_rfl).1 hb.ge x
    simp [hφ0]
  -- The rescaled test `b⁻¹ • φ` has norm at most one and the same support.
  have hψU : tsupport (b⁻¹ • φ) ⊆ U := (tsupport_smul_subset_right _ _).trans hφU
  have hψ (x : E) : ‖(b⁻¹ • φ) x‖ ≤ 1 := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb.le),
      inv_mul_le_one₀ hb]
    exact BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
  have hφ : φ = b • (b⁻¹ • φ) := by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  calc ‖T φ‖ₑ = ‖b‖ₑ * ‖T (b⁻¹ • φ)‖ₑ := by
        conv_lhs => rw [hφ]
        rw [map_smul, eNorm_smul]
    _ ≤ ‖b‖ₑ * localMass T U := by gcongr; exact enorm_le_localMass hψU hψ
    _ = localMass T U * ‖φ.toBoundedContinuousFunction‖ₑ := by
        rw [mul_comm, Real.eNorm_of_nonneg hb.le, ← ofReal_norm]

/-- The mass bound for a test bounded pointwise by `c` and supported in `U`. -/
theorem enorm_apply_le_localMass_mul_of_forall_enorm_le (T : 𝓕) (hφU : tsupport φ ⊆ U)
    (hφc : ∀ x, ‖φ x‖ₑ ≤ c) : ‖T φ‖ₑ ≤ localMass T U * c := by
  refine (enorm_apply_le_localMass_mul T hφU).trans (mul_le_mul_right ?_ _)
  rw [BoundedContinuousFunction.eNorm_eq_iSup_eNorm]
  exact iSup_le hφc

/-- **Order-zero operators and local mass.** If a map `L` of test functions satisfies
`‖L ψ x‖ₑ ≤ b x ‖ψ x‖ₑ` with `b ≤ c` on `U ∩ Ω`, then precomposition with `L` multiplies the local
mass on `U` by at most `c`. -/
theorem localMass_comp_le_of_enorm_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : 𝓕) {L : 𝓓^{n}(Ω, G) → 𝓓^{n}(Ω, F)} {b : E → ℝ≥0∞}
    (hL : ∀ ψ x, ‖L ψ x‖ₑ ≤ b x * ‖ψ x‖ₑ) (hbc : ∀ x ∈ U ∩ Ω, b x ≤ c) :
    localMass (T ∘ L) U ≤ c * localMass T U := by
  refine localMass_le_iff.2 fun ψ hψU hψ => ?_
  -- `L ψ` vanishes wherever `ψ` does.
  have hLs : tsupport (L ψ) ⊆ tsupport ψ := closure_mono fun x hx hψx => hx <| by
    simpa [hψx] using hL ψ x
  rw [mul_comm]
  refine enorm_apply_le_localMass_mul_of_forall_enorm_le T (hLs.trans hψU) fun x => ?_
  refine (hL ψ x).trans ?_
  by_cases hx : x ∈ tsupport ψ
  · have hψx : ‖ψ x‖ₑ ≤ 1 := by simpa [← ofReal_norm] using hψ x
    simpa using mul_le_mul' (hbc x ⟨hψU hx, ψ.tsupport_subset hx⟩) hψx
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem enorm_apply_le_mass_mul (T : 𝓕) (φ : 𝓓^{n}(Ω, F)) :
    ‖T φ‖ₑ ≤ mass T * ‖φ.toBoundedContinuousFunction‖ₑ := by
  simpa using enorm_apply_le_localMass_mul T (subset_univ (tsupport φ))

/-- **Convergence in local mass.** If the functionals `S i` converge to `S'` in mass on a set `U`,
then `S i φ` converges to `S' φ` for every test `φ` supported in `U`. -/
theorem tendsto_apply_of_tendsto_localMass_sub {ι : Type*} {l : Filter ι}
    {S : ι → 𝓓^{n}(Ω, F) →L[ℝ] V} {S' : 𝓓^{n}(Ω, F) →L[ℝ] V}
    (h : Tendsto (fun i ↦ localMass (S' - S i) U) l (𝓝 0)) (hφU : tsupport φ ⊆ U) :
    Tendsto (fun i ↦ S i φ) l (𝓝 (S' φ)) := by
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  have hlim := ENNReal.Tendsto.mul_const h
    (Or.inr (eNorm_ne_top (x := φ.toBoundedContinuousFunction)))
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [eNorm_sub_rev, ← _root_.sub_apply]
  exact enorm_apply_le_localMass_mul (S' - S i) hφU

/-- Convergence in mass implies weak convergence. -/
theorem tendsto_apply_of_tendsto_mass_sub {ι : Type*} {l : Filter ι}
    {S : ι → 𝓓^{n}(Ω, F) →L[ℝ] V} {S' : 𝓓^{n}(Ω, F) →L[ℝ] V}
    (h : Tendsto (fun i ↦ mass (S' - S i)) l (𝓝 0)) (φ : 𝓓^{n}(Ω, F)) :
    Tendsto (fun i ↦ S i φ) l (𝓝 (S' φ)) :=
  tendsto_apply_of_tendsto_localMass_sub (by simpa only [localMass_univ] using h)
    (subset_univ (tsupport φ))

/-- **Telescoping series in local mass.** If the functionals `S i` converge to `T` in mass on a set
`U`, and the masses on `U` of the successive differences are summable, then `T - S 0` is the sum of
these differences on the tests supported in `U`. -/
theorem hasSum_succ_sub_apply_of_tendsto_localMass_sub [CompleteSpace V]
    {T : 𝓓^{n}(Ω, F) →L[ℝ] V} {S : ℕ → 𝓓^{n}(Ω, F) →L[ℝ] V}
    (hS : Tendsto (fun i ↦ localMass (T - S i) U) atTop (𝓝 0))
    (hfin : ∑' i, localMass (S (i + 1) - S i) U ≠ ⊤) (hφU : tsupport φ ⊆ U) :
    HasSum (fun i ↦ (S (i + 1) - S i) φ) ((T - S 0) φ) := by
  have hs : Summable fun i ↦ (S (i + 1) - S i) φ := by
    have hc : ∑' i, localMass (S (i + 1) - S i) U * ‖φ.toBoundedContinuousFunction‖ₑ ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hfin eNorm_ne_top
    exact .of_norm_bounded (ENNReal.summable_toReal hc) fun i ↦ by
      simpa using ENNReal.toReal_mono (ne_top_of_tsum_ne_top hc i)
        (enorm_apply_le_localMass_mul (S (i + 1) - S i) hφU)
  -- The partial sums telescope.
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  have htel (m : ℕ) : ∑ i ∈ Finset.range m, (S (i + 1) - S i) φ = S m φ - S 0 φ := by
    simpa using Finset.sum_range_sub (fun i ↦ S i φ) m
  simp_rw [htel, _root_.sub_apply]
  exact (tendsto_apply_of_tendsto_localMass_sub hS hφU).sub_const (S 0 φ)

/-- **Mass of a precomposition with a sup-bounded map.** If `P` sends every test of sup norm at most
one to a test of sup norm at most `c`, then `M(T ∘ P) ≤ c M(T)`. The map `P` need not be linear
and may enlarge supports. -/
theorem mass_comp_le_of_norm_apply_le {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω' : Opens E'} {m : ℕ∞} (T : 𝓕)
    {P : 𝓓^{m}(Ω', G) → 𝓓^{n}(Ω, F)} {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ ψ : 𝓓^{m}(Ω', G), (∀ y, ‖ψ y‖ ≤ 1) → ∀ x, ‖P ψ x‖ ≤ c) :
    mass (T ∘ P) ≤ ENNReal.ofReal c * mass T := by
  refine mass_le_iff.2 fun ψ hψ => ?_
  have hb : ‖(P ψ).toBoundedContinuousFunction‖ ≤ c :=
    (BoundedContinuousFunction.norm_le hc).2 (hP ψ hψ)
  calc ‖T (P ψ)‖ₑ ≤ mass T * ‖(P ψ).toBoundedContinuousFunction‖ₑ := enorm_apply_le_mass_mul T _
    _ ≤ mass T * ENNReal.ofReal c := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal c * mass T := mul_comm _ _

/-- A finite mass bound controls each evaluation by the supremum norm of the test. -/
theorem norm_apply_le_of_mass_le (T : 𝓕) {C : ℝ≥0} (hT : mass T ≤ C)
    (φ : 𝓓^{n}(Ω, F)) : ‖T φ‖ ≤ C * ‖φ.toBoundedContinuousFunction‖ := by
  have h := (enorm_apply_le_mass_mul T φ).trans (mul_le_mul' hT le_rfl)
  simpa using ENNReal.toReal_mono (by finiteness) h

/-- A mass bound by a multiple `c M` of a finite `M` controls each evaluation by
`c M.toReal` times the supremum norm of the test. -/
theorem norm_apply_le_mul_toReal_mul_of_mass_le (T : 𝓕) {c : ℝ≥0} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hT : mass T ≤ c * M) (φ : 𝓓^{n}(Ω, F)) :
    ‖T φ‖ ≤ c * M.toReal * ‖φ.toBoundedContinuousFunction‖ := by
  simpa [ENNReal.coe_toNNReal_eq_toReal] using norm_apply_le_of_mass_le T (C := c * M.toNNReal)
    (hT.trans_eq (by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hM])) φ

/-- **Mass zero iff current zero.** -/
theorem mass_eq_zero_iff (T : 𝓕) : mass T = 0 ↔ ⇑T = 0 := by
  refine ⟨fun h => funext fun φ => ?_, fun h => h ▸ mass_zero⟩
  simpa [h] using enorm_apply_le_mass_mul T φ

/-- On an infinite-dimensional space every mass is zero, since every test function is zero. -/
theorem mass_eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E) (T : 𝓕) : mass T = 0 :=
  (mass_eq_zero_iff T).2 <| funext fun φ => by
    simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]

end Linear

section Real

variable {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) ℝ] [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) ℝ]

/-- On disjoint sets, the local masses of a real-valued linear map add up to at most the local
mass on the union. -/
theorem localMass_add_localMass_le (T : 𝓕) (h : Disjoint U U') :
    localMass T U + localMass T U' ≤ localMass T (U ∪ U') := by
  -- Tests on `U` and on `U'`, multiplied by the signs of their values, add up to a test on
  -- `U ∪ U'` which is still bounded by one, since their supports are disjoint.
  have key (φ : 𝓓^{n}(Ω, F)) (hφ : tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1) (ψ : 𝓓^{n}(Ω, F))
      (hψ : tsupport ψ ⊆ U' ∧ ∀ x, ‖ψ x‖ ≤ 1) : ‖T φ‖ₑ + ‖T ψ‖ₑ ≤ localMass T (U ∪ U') := by
    have hsign (r : ℝ) : ‖(SignType.sign r : ℝ)‖ ≤ 1 := by
      rcases lt_trichotomy r 0 with hr | rfl | hr <;> simp [*]
    set χ := (SignType.sign (T φ) : ℝ) • φ + (SignType.sign (T ψ) : ℝ) • ψ
    have hχU : tsupport χ ⊆ U ∪ U' := (tsupport_add _ _).trans <| union_subset_union
      ((tsupport_smul_subset_right _ _).trans hφ.1) ((tsupport_smul_subset_right _ _).trans hψ.1)
    have hχ (x : E) : ‖χ x‖ ≤ 1 := by
      by_cases hx : x ∈ tsupport φ
      · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' =>
          h.ne_of_mem (hφ.1 hx) (hψ.1 hx') rfl
        simpa [χ, hψx, norm_smul] using
          (mul_le_of_le_one_left (norm_nonneg _) (hsign _)).trans (hφ.2 x)
      · simpa [χ, image_eq_zero_of_notMem_tsupport hx, norm_smul] using
          (mul_le_of_le_one_left (norm_nonneg _) (hsign _)).trans (hψ.2 x)
    have hTχ : T χ = |T φ| + |T ψ| := by simp [χ]
    calc ‖T φ‖ₑ + ‖T ψ‖ₑ = ‖T χ‖ₑ := by
          rw [hTχ, Real.eNorm_of_nonneg (add_nonneg (abs_nonneg (T φ)) (abs_nonneg (T ψ))),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs]
      _ ≤ localMass T (U ∪ U') := enorm_le_localMass hχU hχ
  calc localMass T U + localMass T U'
      ≤ (⨆ (φ : 𝓓^{n}(Ω, F)) (_ : tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1), ‖T φ‖ₑ) +
          ⨆ (ψ : 𝓓^{n}(Ω, F)) (_ : tsupport ψ ⊆ U' ∧ ∀ x, ‖ψ x‖ ≤ 1), ‖T ψ‖ₑ :=
        add_le_add (localMass_le_iff.2 fun φ h₁ h₂ => le_iSup₂_of_le φ ⟨h₁, h₂⟩ le_rfl)
          (localMass_le_iff.2 fun φ h₁ h₂ => le_iSup₂_of_le φ ⟨h₁, h₂⟩ le_rfl)
    _ ≤ localMass T (U ∪ U') := ENNReal.biSup_add_biSup_le' ⟨0, by simp, by simp⟩
        ⟨0, by simp, by simp⟩ key

open Function in
/-- On a family of pairwise disjoint sets, the local masses of a real-valued linear map sum to at
most the local mass on the union. -/
theorem tsum_localMass_le_localMass_iUnion (T : 𝓕) {ι : Type*} {A : ι → Set E}
    (h : Pairwise (Disjoint on A)) : ∑' i, localMass T (A i) ≤ localMass T (⋃ i, A i) := by
  classical
  -- The bound for finite subfamilies, by induction on their index set.
  have hfin (s : Finset ι) : ∑ i ∈ s, localMass T (A i) ≤ localMass T (⋃ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      calc localMass T (A a) + ∑ i ∈ s, localMass T (A i)
          ≤ localMass T (A a) + localMass T (⋃ i ∈ s, A i) := by gcongr
        _ ≤ localMass T (A a ∪ ⋃ i ∈ s, A i) := localMass_add_localMass_le T
            (disjoint_iUnion₂_right.2 fun i hi => h fun hai => ha (hai ▸ hi))
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (hfin s).trans (localMass_mono (iUnion₂_subset fun i _ =>
    subset_iUnion A i))

/-- For a real-valued linear map the absolute value in the local mass can be dropped: `-φ` is a
test with the same support and bound as `φ`, so the local mass on `U` is the supremum of `T φ`
over the tests `φ` supported in `U` with `‖φ x‖ ≤ 1`. -/
theorem localMass_eq_iSup_ofReal_apply (T : 𝓕) (U : Set E) :
    localMass T U = ⨆ (φ : 𝓓^{n}(Ω, F)) (_ : tsupport φ ⊆ U) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal (T φ) := by
  refine le_antisymm (localMass_le_iff.2 fun φ hφU hφ => ?_)
    (iSup₂_le fun φ hφU => iSup_le fun hφ => ?_)
  · rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (T φ) with h | h
    · rw [abs_of_nonneg h]
      exact le_iSup₂_of_le φ hφU (le_iSup_of_le hφ le_rfl)
    · rw [abs_of_nonpos h, ← map_neg]
      refine le_iSup₂_of_le (-φ) ?_ (le_iSup_of_le (fun x => ?_) le_rfl)
      · simpa [tsupport_neg] using hφU
      · simpa using hφ x
  · exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      ((Real.eNorm_eq_ofReal_abs _).symm.trans_le (enorm_le_localMass hφU hφ))

end Real

section Semicontinuity

/-- **Weak lower semicontinuity of local mass.** On the space of maps `𝓓^{n}(Ω, F) → V` with the
topology of pointwise convergence, the local mass on any set is lower semicontinuous. -/
theorem lowerSemicontinuous_localMass (U : Set E) :
    LowerSemicontinuous fun f : 𝓓^{n}(Ω, F) → V => localMass f U := by
  simpa only [localMassWithComass_normSeminorm] using
    lowerSemicontinuous_localMassWithComass (Ω := Ω) (n := n) (V := V)
      (fun _ ↦ normSeminorm ℝ F) U

/-- **Weak lower semicontinuity of mass.** -/
theorem lowerSemicontinuous_mass :
    LowerSemicontinuous fun f : 𝓓^{n}(Ω, F) → V => mass f := by
  simpa using lowerSemicontinuous_localMass (Ω := Ω) (n := n) (F := F) (V := V) univ

/-- If `fᵢ φ → f φ` along `l` for every test `φ`, then `mass f ≤ liminf mass fᵢ`. -/
theorem mass_le_liminf {ι : Type*} {l : Filter ι} {fs : ι → 𝓓^{n}(Ω, F) → V}
    (h : ∀ φ, Tendsto (fun i => fs i φ) l (𝓝 (f φ))) :
    mass f ≤ liminf (fun i => mass (fs i)) l :=
  calc mass f ≤ liminf mass (𝓝 f) := LowerSemicontinuousAt.le_liminf (lowerSemicontinuous_mass f)
    _ ≤ liminf mass (map fs l) := liminf_le_liminf_of_le (tendsto_pi_nhds.2 h)
    _ = liminf (fun i => mass (fs i)) l := liminf_comp mass fs l |>.symm

end Semicontinuity

section Restriction

/-- **Restriction.** The mass of the restriction of `f` to tests on an open `Ω' ⊆ Ω` is the local
mass of `f` on `Ω'`. -/
theorem mass_comp_monoCLM {Ω' : Opens E} (h : Ω' ≤ Ω) :
    mass (f ∘ (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F))) = localMass f Ω' := by
  set ι : 𝓓^{n}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F) := TestFunction.monoCLM ℝ
  have hι (ψ : 𝓓^{n}(Ω', F)) : ⇑(ι ψ) = ψ := by simp [ι, h]
  refine le_antisymm (mass_le_iff.2 fun ψ hψ => ?_) (localMass_le_iff.2 fun φ hφU hφ => ?_)
  · exact enorm_le_localMass (f := f) (φ := ι ψ) (by rw [hι]; exact ψ.tsupport_subset)
      (by simpa [hι] using hψ)
  · -- A test on `Ω` supported in `Ω'` is the image of a test on `Ω'`.
    obtain ⟨ψ, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ h hφU
    simpa using enorm_le_mass (f := f ∘ ι) (φ := ψ) (by simpa [h] using hφ)

/-- Precomposing with `TestFunction.monoCLM` does not increase mass. This covers restriction to an
open subset `Ω' ≤ Ω` and restriction of the smoothness order (`n ≤ m`); otherwise `monoCLM` is
zero and the composite is the constant map `f 0`. -/
theorem mass_comp_monoCLM_le {Ω' : Opens E} {m : ℕ∞} :
    mass (f ∘ (TestFunction.monoCLM ℝ : 𝓓^{m}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F))) ≤ mass f := by
  rw [mass_le_iff]
  intro ψ hψ
  refine enorm_le_mass (f := f) (φ := TestFunction.monoCLM ℝ ψ) fun x => ?_
  by_cases h : n ≤ m ∧ Ω' ≤ Ω <;> simp [TestFunction.monoCLM_apply, h, hψ]

/-- The local mass of an open restriction is the local mass on the intersection with its domain.
The testing set `U` need not be open or measurable. -/
theorem localMass_comp_monoCLM {Ω' : Opens E} (f : 𝓓^{n}(Ω, F) → V) (h : Ω' ≤ Ω) (U : Set E) :
    localMass (f ∘ (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F))) U =
      localMass f (U ∩ (Ω' : Set E)) := by
  have hcoe (ψ : 𝓓^{n}(Ω', F)) : ⇑(TestFunction.monoCLM ℝ ψ : 𝓓^{n}(Ω, F)) = ψ :=
    TestFunction.coe_monoCLM_of_le le_rfl h ψ
  refine le_antisymm (localMass_le_iff.2 fun ψ hψU hψ => ?_)
    (localMass_le_iff.2 fun φ hφU hφ => ?_)
  · exact enorm_le_localMass (f := f)
      (by rw [hcoe]; exact subset_inter hψU ψ.tsupport_subset)
      (by simpa [hcoe] using hψ)
  · obtain ⟨ψ, rfl⟩ :=
      TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ h (hφU.trans inter_subset_right)
    simpa [Function.comp_apply] using
      (enorm_le_localMass (f := f ∘ (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', F) →L[ℝ] _))
        (φ := ψ) (by simpa [hcoe] using hφU.trans inter_subset_left) (by simpa [hcoe] using hφ))

end Restriction

section LocallyFinite

/-- A map on test functions has *locally finite mass* if it satisfies an order-zero bound on the
tests supported in each compact subset of `Ω`. -/
def HasLocallyFiniteMass (f : 𝓓^{n}(Ω, F) → V) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ K → ‖f φ‖ ≤ C * ‖φ.toBoundedContinuousFunction‖

/-- Unfolding `HasLocallyFiniteMass` into its order-zero bounds on compact subsets of `Ω`. -/
theorem hasLocallyFiniteMass_def :
    HasLocallyFiniteMass f ↔ ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ K → ‖f φ‖ ≤ C * ‖φ.toBoundedContinuousFunction‖ :=
  Iff.rfl

/-- On a compact `K ⊆ Ω`, an order-zero bound can be taken with a nonnegative constant and tested
against any pointwise bound on the test function. -/
theorem HasLocallyFiniteMass.exists_nonneg_bound (hf : HasLocallyFiniteMass f) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ φ : 𝓓^{n}(Ω, F), tsupport φ ⊆ K → ∀ c, (∀ x, ‖φ x‖ ≤ c) →
      ‖f φ‖ ≤ C * c := by
  obtain ⟨C, hC0, hC⟩ := hasLocallyFiniteMass_def.1 hf K hK hKΩ
  refine ⟨C, hC0, fun φ hφ c hc => ?_⟩
  have hφc : ‖φ.toBoundedContinuousFunction‖ ≤ c :=
    (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hc 0))).2 fun x => by
      simpa [TestFunction.coe_toBoundedContinuousFunction] using hc x
  exact (hC φ hφ).trans (mul_le_mul_of_nonneg_left hφc hC0)

/-- Precomposing with `TestFunction.monoCLM` preserves locally finite mass: restricting to an open
subset `Ω' ≤ Ω` (and possibly the smoothness order), or giving the constant map `f 0 = 0` when
`monoCLM` is zero. -/
theorem HasLocallyFiniteMass.comp_monoCLM {Ω' : Opens E} {m : ℕ∞} {f : 𝓓^{n}(Ω, F) → V}
    (hf : HasLocallyFiniteMass f) :
    HasLocallyFiniteMass
      (f ∘ (TestFunction.monoCLM ℝ : 𝓓^{m}(Ω', F) →L[ℝ] 𝓓^{n}(Ω, F))) := by
  by_cases h : n ≤ m ∧ Ω' ≤ Ω
  swap
  · -- `monoCLM` is the zero map, so the composite is the constant `f 0`, which vanishes
    rw [hasLocallyFiniteMass_def] at hf ⊢
    obtain ⟨_, _, hfC⟩ := hf ∅ isCompact_empty (empty_subset _)
    intro _ _ _
    have hf0 : f 0 = 0 := by
      have h0 := hfC 0 (by simp)
      have hz : (0 : 𝓓^{n}(Ω, F)).toBoundedContinuousFunction = 0 := by
        ext; simp [TestFunction.coe_toBoundedContinuousFunction]
      rw [hz, norm_zero, mul_zero] at h0
      exact norm_le_zero_iff.mp h0
    refine ⟨0, le_rfl, fun φ _ => ?_⟩
    simp [TestFunction.monoCLM_eq_zero h, hf0]
  rw [hasLocallyFiniteMass_def] at hf ⊢
  intro K hK hKΩ'
  obtain ⟨C, hC, hfC⟩ := hf K hK (hKΩ'.trans h.2)
  refine ⟨C, hC, fun φ hφ => ?_⟩
  have hcoe : ⇑(TestFunction.monoCLM ℝ φ : 𝓓^{n}(Ω, F)) = φ :=
    TestFunction.coe_monoCLM_of_le h.1 h.2 φ
  have hb : (TestFunction.monoCLM ℝ φ : 𝓓^{n}(Ω, F)).toBoundedContinuousFunction =
      φ.toBoundedContinuousFunction :=
    BoundedContinuousFunction.ext fun x => congrFun hcoe x
  simpa [hb] using hfC (TestFunction.monoCLM ℝ φ) (by rwa [hcoe])

theorem hasLocallyFiniteMass_zero : HasLocallyFiniteMass (0 : 𝓓^{n}(Ω, F) → V) :=
  fun _ _ _ => ⟨0, le_rfl, fun φ _ => by simp⟩

theorem HasLocallyFiniteMass.add (hf : HasLocallyFiniteMass f) (hg : HasLocallyFiniteMass g) :
    HasLocallyFiniteMass (f + g) := fun K hK hKΩ => by
  obtain ⟨C, hC, hfC⟩ := hf K hK hKΩ
  obtain ⟨D, hD, hgD⟩ := hg K hK hKΩ
  exact ⟨C + D, add_nonneg hC hD, fun φ hφ => (norm_add_le _ _).trans <| by
    rw [add_mul]; exact add_le_add (hfC φ hφ) (hgD φ hφ)⟩

theorem HasLocallyFiniteMass.neg (hf : HasLocallyFiniteMass f) : HasLocallyFiniteMass (-f) :=
  fun K hK hKΩ => by simpa using hf K hK hKΩ

theorem HasLocallyFiniteMass.sub (hf : HasLocallyFiniteMass f) (hg : HasLocallyFiniteMass g) :
    HasLocallyFiniteMass (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasLocallyFiniteMass.smul [NormedSpace ℝ V] (hf : HasLocallyFiniteMass f) (a : ℝ) :
    HasLocallyFiniteMass (a • f) := fun K hK hKΩ => by
  obtain ⟨C, hC, hfC⟩ := hf K hK hKΩ
  refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg a) hC, fun φ hφ => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfC φ hφ) (norm_nonneg a)

/-- **Order-zero operators preserve local finiteness.** Precomposition with a map `L` of test
functions that satisfies a pointwise bound `‖L ψ x‖ ≤ b x ‖ψ x‖` by a continuous weight `b`
preserves locally finite mass. Such a map does not enlarge supports. -/
theorem HasLocallyFiniteMass.comp_of_norm_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : 𝓓^{n}(Ω, F) → V} (hT : HasLocallyFiniteMass T)
    {L : 𝓓^{n}(Ω, G) → 𝓓^{n}(Ω, F)} {b : E → ℝ} (hb : Continuous b)
    (hL : ∀ ψ x, ‖L ψ x‖ ≤ b x * ‖ψ x‖) : HasLocallyFiniteMass (T ∘ L) := by
  rw [hasLocallyFiniteMass_def] at hT ⊢
  -- The pointwise bound already forces `L ψ` to vanish off `tsupport ψ`.
  have hLs (ψ : 𝓓^{n}(Ω, G)) : tsupport (L ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra hxψ
    have h0 := hL ψ x
    rw [image_eq_zero_of_notMem_tsupport hxψ, norm_zero, mul_zero] at h0
    exact hx (norm_le_zero_iff.1 h0)
  intro K hK hKΩ
  obtain ⟨C, hC, hTC⟩ := hT K hK hKΩ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨C * max M 0, by positivity, fun ψ hψ => ?_⟩
  -- On the support of `ψ` the weight is at most `max M 0`; off it both sides vanish.
  have hLψ : ‖(L ψ).toBoundedContinuousFunction‖ ≤ max M 0 * ‖ψ.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    refine (hL ψ x).trans ?_
    by_cases hx : x ∈ tsupport ψ
    · have hbx : b x ≤ max M 0 := (le_abs_self _).trans <| (hM x (hψ hx)).trans (le_max_left _ _)
      exact mul_le_mul hbx
        (BoundedContinuousFunction.norm_coe_le_norm ψ.toBoundedContinuousFunction x)
        (norm_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
      positivity
  calc ‖(T ∘ L) ψ‖ ≤ C * ‖(L ψ).toBoundedContinuousFunction‖ := hTC _ ((hLs ψ).trans hψ)
    _ ≤ C * (max M 0 * ‖ψ.toBoundedContinuousFunction‖) := by gcongr
    _ = C * max M 0 * ‖ψ.toBoundedContinuousFunction‖ := (mul_assoc _ _ _).symm

variable [NormedSpace ℝ V] {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) V]
  [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) V]

/-- **Variational characterization of local finiteness of mass.** A linear map on test functions
has locally finite mass if and only if its local mass on every compact subset of `Ω` is finite. -/
theorem hasLocallyFiniteMass_iff_localMass_ne_top (T : 𝓕) :
    HasLocallyFiniteMass T ↔ ∀ K : Set E, IsCompact K → K ⊆ Ω → localMass T K ≠ ⊤ := by
  refine ⟨fun hT K hK hKΩ => ?_, fun hT K hK hKΩ => ?_⟩
  · obtain ⟨C, hC, hTC⟩ := hT K hK hKΩ
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) <|
      localMass_le_iff.2 fun φ hφU hφ => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal <| (hTC φ hφU).trans ?_
    exact mul_le_of_le_one_right hC <| (BoundedContinuousFunction.norm_le zero_le_one).2 hφ
  · refine ⟨(localMass T K).toReal, ENNReal.toReal_nonneg, fun φ hφU => ?_⟩
    have h := enorm_apply_le_localMass_mul T hφU
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal (hT K hK hKΩ),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- A linear map of finite mass has locally finite mass. -/
theorem hasLocallyFiniteMass_of_mass_ne_top (T : 𝓕) (hT : mass T ≠ ⊤) :
    HasLocallyFiniteMass T :=
  (hasLocallyFiniteMass_iff_localMass_ne_top T).2 fun _ _ _ =>
    ne_top_of_le_ne_top hT localMass_le_mass

/-- **Locally finite mass implies continuity.** A linear map on test functions with locally finite
mass is continuous for the test-function topology, so it is a distribution of order zero. -/
theorem HasLocallyFiniteMass.continuous {L : 𝓓^{n}(Ω, F) →ₗ[ℝ] V}
    (hL : HasLocallyFiniteMass L) : Continuous L := by
  refine (TestFunction.continuous_iff_continuous_comp L).2 fun K hK => ?_
  obtain ⟨C, hC0, hC⟩ := hasLocallyFiniteMass_def.1 hL K K.isCompact hK
  -- On the tests supported in `K`, `L` is bounded by `C` times the seminorm `N[ℝ]_{K, n, 0}`.
  let LK : 𝓓^{n}_{K}(E, F) →ₗ[ℝ] V := L ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  have hLK (ψ : 𝓓^{n}_{K}(E, F)) :
      ‖LK ψ‖ ≤ C * (({0} : Finset ℕ).sup fun i => N[ℝ]_{K, n, i}) ψ := by
    have hψ : (TestFunction.ofSupportedIn hK ψ : 𝓓^{n}(Ω, F)).toBoundedContinuousFunction =
        ψ.toBoundedContinuousFunction :=
      BoundedContinuousFunction.ext fun x => by
        simp [TestFunction.coe_toBoundedContinuousFunction]
    rw [Finset.sup_singleton, ← ContDiffMapSupportedIn.norm_toBoundedContinuousFunction ℝ, ← hψ]
    simpa [LK] using hC (TestFunction.ofSupportedIn hK ψ) (by simpa using ψ.tsupport_subset)
  exact (ContDiffMapSupportedIn.withSeminorms ℝ E F n K).continuous_normedSpace_rng V LK
    ⟨{0}, ⟨C, hC0⟩, hLK⟩

/-- A pointwise limit `f`, along a nontrivial filter, of continuous linear maps on test functions
whose masses are at most a finite constant `C` is again a continuous linear map of mass at most
`C`. -/
theorem exists_eq_of_tendsto_of_mass_le {α : Type*} {l : Filter α} [l.NeBot]
    (S : α → 𝓓^{n}(Ω, F) →L[ℝ] V) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hS : ∀ a, mass (S a) ≤ C)
    {f : 𝓓^{n}(Ω, F) → V} (h : ∀ φ, Tendsto (fun a => S a φ) l (𝓝 (f φ))) :
    ∃ S' : 𝓓^{n}(Ω, F) →L[ℝ] V, mass S' ≤ C ∧ ∀ φ, S' φ = f φ := by
  let L : 𝓓^{n}(Ω, F) →ₗ[ℝ] V :=
    linearMapOfTendsto f (fun a => (S a).toLinearMap) (tendsto_pi_nhds.2 h)
  have hL : mass L ≤ C :=
    (mass_le_liminf (f := L) h).trans (liminf_le_of_frequently_le' (Frequently.of_forall hS))
  exact ⟨⟨L, (hasLocallyFiniteMass_of_mass_ne_top L (ne_top_of_le_ne_top hC hL)).continuous⟩,
    hL, fun _ => rfl⟩

/-- **Limits under a mass bound.** If continuous linear maps `Sⱼ` on test functions have masses
bounded by a finite constant `C` and `Sⱼ φ` is a Cauchy sequence for every test `φ`, then the
pointwise limit is again a continuous linear map, and its mass is at most `C`. -/
theorem exists_tendsto_of_mass_le [CompleteSpace V] (S : ℕ → 𝓓^{n}(Ω, F) →L[ℝ] V)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hS : ∀ j, mass (S j) ≤ C) (h : ∀ φ, CauchySeq fun j => S j φ) :
    ∃ S' : 𝓓^{n}(Ω, F) →L[ℝ] V, mass S' ≤ C ∧ ∀ φ, Tendsto (fun j => S j φ) atTop (𝓝 (S' φ)) := by
  have hs (φ : 𝓓^{n}(Ω, F)) := (h φ).tendsto_limUnder
  obtain ⟨S', hS', hf⟩ := exists_eq_of_tendsto_of_mass_le S hC hS hs
  exact ⟨S', hS', fun φ => hf φ ▸ hs φ⟩

/-- **Series of summable mass.** If continuous linear maps `Sᵢ` on test functions have summable
masses, then `∑ᵢ Sᵢ φ` converges for every test `φ`, and the sum is a continuous linear map of mass
at most `∑ᵢ M(Sᵢ)`. -/
theorem exists_hasSum_of_tsum_mass_ne_top [CompleteSpace V] {ι : Type*}
    (S : ι → 𝓓^{n}(Ω, F) →L[ℝ] V) (h : ∑' i, mass (S i) ≠ ⊤) :
    ∃ S' : 𝓓^{n}(Ω, F) →L[ℝ] V, mass S' ≤ ∑' i, mass (S i) ∧
      ∀ φ, HasSum (fun i => S i φ) (S' φ) := by
  -- Each series `∑ᵢ Sᵢ φ` converges absolutely, by the mass bound.
  have hs (φ : 𝓓^{n}(Ω, F)) : HasSum (fun i => S i φ) (∑' i, S i φ) :=
    (Summable.of_norm_bounded ((ENNReal.summable_toReal h).mul_right _) fun i => by
      simpa using norm_apply_le_mul_toReal_mul_of_mass_le (S i) (c := 1)
        (ne_top_of_tsum_ne_top h i) (by simp) φ).hasSum
  -- The finite partial sums converge pointwise and have masses at most `∑ᵢ M(Sᵢ)`.
  have hlim (φ : 𝓓^{n}(Ω, F)) :
      Tendsto (fun s : Finset ι => (∑ i ∈ s, S i) φ) atTop (𝓝 (∑' i, S i φ)) := by
    simp only [sum_apply]
    exact hs φ
  obtain ⟨S', hS', hf⟩ := exists_eq_of_tendsto_of_mass_le (fun s : Finset ι => ∑ i ∈ s, S i) h
    (fun s => by
      rw [FunLike.coe_sum]
      exact (mass_sum_le _ _).trans (sum_le_tsum _)) hlim
  exact ⟨S', hS', fun φ => hf φ ▸ hs φ⟩

end LocallyFinite

section Evaluation

variable [FiniteDimensional ℝ E] [NormedSpace ℝ V]

/-- **Point currents.** For `x ∈ Ω`, the evaluation `φ ↦ ℓ (φ x)` of a continuous linear map at
the value of the test at `x` has mass `‖ℓ‖`. -/
theorem mass_apply_apply {x : E} (hx : x ∈ Ω) (ℓ : F →L[ℝ] V) :
    mass (fun φ : 𝓓^{n}(Ω, F) => ℓ (φ x)) = ‖ℓ‖ₑ := by
  refine le_antisymm (mass_le_iff.2 fun φ hφ => ?_) ?_
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal <|
      (ℓ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ℓ) (hφ x))
  -- Test `ℓ` on `u • v` for a bump `u` at `x` with values in `[0, 1]` and a unit vector `v`.
  obtain ⟨u, huΩ, hu, hud, hu01, hux⟩ :=
    exists_contDiff_tsupport_subset (n := n) (Ω.isOpen.mem_nhds hx)
  rcases eq_top_or_lt_top (mass fun φ : 𝓓^{n}(Ω, F) => ℓ (φ x)) with hM | hM
  · simp [hM]
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hM.ne]
  refine ENNReal.ofReal_le_ofReal <| ℓ.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun v hv => ?_
  let φ : 𝓓^{n}(Ω, F) := ⟨fun y => u y • v, hud.smul contDiff_const, hu.smul_right,
    (tsupport_smul_subset_left _ _).trans huΩ⟩
  have hφ (y : E) : ‖φ y‖ ≤ 1 := by
    have := hu01 (mem_range_self y)
    simpa [φ, norm_smul, hv, abs_of_nonneg this.1] using this.2
  have h := enorm_le_mass (f := fun φ : 𝓓^{n}(Ω, F) => ℓ (φ x)) hφ
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hM.ne] at h
  simpa [φ, hux] using (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h

/-- The degree-zero point current `ω ↦ ω x ![]` at a point of `Ω` has mass one. -/
theorem mass_apply_finZero {x : E} (hx : x ∈ Ω) :
    mass (fun ω : 𝓓^{n}(Ω, E [⋀^Fin 0]→L[ℝ] ℝ) => ω x ![]) = 1 := by
  -- Evaluation at `![]` has norm one on degree-zero forms.
  let ℓ := ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)
  have hℓ : ‖ℓ‖ = 1 := by
    refine le_antisymm (ℓ.opNorm_le_bound zero_le_one fun c => ?_) ?_
    · simpa [ℓ] using c.le_opNorm ![]
    · let c := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
      simpa [ℓ, c] using ℓ.le_opNorm c
  simpa [ℓ, ← ofReal_norm, hℓ] using mass_apply_apply (n := n) hx ℓ

end Evaluation

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G : E → H →L[ℝ] ℝ}

/-- **Mass of an absolutely continuous current.** For any measure `μ`, integration against a
field `G` of continuous linear functionals on a real Hilbert space, locally integrable on `Ω`, has
mass `∫_Ω ‖G‖`; both sides may be infinite. -/
theorem mass_integral_apply (hG : LocallyIntegrableOn G Ω μ) :
    mass (fun φ : 𝓓(Ω, H) => ∫ x, G x (φ x) ∂μ) = ∫⁻ x in Ω, ‖G x‖ₑ ∂μ := by
  refine le_antisymm (mass_le_iff.2 fun φ hφ => φ.enorm_integral_apply_le_setLIntegral_enorm hφ G)
    ?_
  rw [← hG.iSup_ofReal_integral_apply_eq_setLIntegral_enorm]
  exact iSup₂_mono fun φ _ => ENNReal.ofReal_le_of_le_toReal <| by
    simpa using le_abs_self _

end Integral

end Distribution
