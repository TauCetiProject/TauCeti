/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.MeasureTheory.Measure.ProjectiveLimit.StandardBorel
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.Limit

/-!
# Linear random fields, indexed by test functions

A random field on `ℝ^d` in the sense of constructive field theory is a family `T_f` of real random
variables indexed by the compactly supported continuous functions `f` on `ℝ^d`, with
`T_{a f + b g} = a T_f + b T_g` almost surely for every `f`, `g`, `a` and `b`. The exceptional null
set may depend on `f`, `g`, `a` and `b`, so the sample paths need not be linear. This file
defines the notion for families indexed by an arbitrary real vector space `F` of test functions,
under the name *linear random field*, to distinguish it from families of random variables indexed by
the points of a space, on which no linearity is imposed. The case of `ℝ^d` is
`F = C_c(EuclideanSpace ℝ (Fin d), ℝ)`.

The *law* of a linear random field `T` over `(Ω, P)` is the image of `P` under `ω ↦ (f ↦ T_f(ω))`, a
measure on `F → ℝ` with the product `σ`-algebra. Equality of the laws of `T` and `T'`, possibly over
different probability spaces, is
`ProbabilityTheory.IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P'`, which is reflexive,
symmetric and transitive. For linear random fields over probability spaces it is equality of all
finite-dimensional laws, by `ProbabilityTheory.identDistrib_iff_forall_finset_map_restrict_eq`,
which holds for processes with almost everywhere measurable path maps, the first over a finite
measure.

## Main declarations

* `TauCeti.IsLinearRandomField T P`: the functions `T_f`, `f : F`, are measurable, and each relation
  `T_{a f + b g} = a T_f + b T_g` holds almost surely, with a null set that may depend on `f`, `g`,
  `a` and `b`. Being a linear random field is a property of the law
  (`isLinearRandomField_map_iff`, `IsLinearRandomField.of_identDistrib`).
* `TauCeti.isLinearRandomField_eval_iff_forall_finset`: the coordinates `ω ↦ ω f` on `F → ℝ` are a
  linear random field under a measure `μ` exactly when every finite-dimensional marginal of `μ` is
  carried by the vectors satisfying the linear relations between its indices.
* `TauCeti.exists_isLinearRandomField_eval`: **realisation**. A projective family of probability
  measures on the spaces `I → ℝ`, `I ⊆ F` finite, that satisfies these linear relations is the
  family of finite-dimensional laws of a linear random field, the coordinate field on `F → ℝ`.
* Closure: `IsLinearRandomField.comp_linearMap` (transport along a linear map of test functions),
  `IsLinearRandomField.comp_cocompactMap` (transport along a cocompact map of the underlying spaces,
  in particular along translations, dilations and linear isometries of `ℝ^d`),
  `IsLinearRandomField.neg`, `IsLinearRandomField.const_smul`, `IsLinearRandomField.add` and
  `IsLinearRandomField.fst_add_snd` (the sum of independent fields).
* `IsLinearRandomField.indep_blockSigma`: if every `T_f`, `f` in a subspace `K`, is independent of a
  `σ`-algebra `m`, then so is the whole family `(T_f)_(f ∈ K)`.
* `LinearMap.isLinearRandomField_const`: the deterministic field of a linear functional.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.4).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped CompactlySupported

namespace TauCeti

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {T S : F → Ω → ℝ} {T' : F → Ω' → ℝ}

/-- A family `T` of real functions on `(Ω, P)`, indexed by a real vector space `F` of test
functions, is a *linear random field* if every `T f` is measurable and
`T (a • f + b • g) = a T f + b T g` almost surely, for all test functions `f`, `g` and real numbers
`a`, `b`. The random fields on `ℝ^d` of constructive field theory are the case
`F = C_c(EuclideanSpace ℝ (Fin d), ℝ)`. -/
structure IsLinearRandomField (T : F → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Every `T f` is a random variable. -/
  measurable (f : F) : Measurable (T f)
  /-- Each linear relation between test functions holds between the random variables almost surely;
  the null set may depend on `f`, `g`, `a` and `b`. -/
  apply_smul_add_smul (f g : F) (a b : ℝ) : T (a • f + b • g) =ᵐ[P] fun ω ↦ a * T f ω + b * T g ω

namespace IsLinearRandomField

/-! ### Linearity -/

/-- The sample paths of a linear random field form a random variable with values in `F → ℝ`. -/
theorem measurable_pi (hT : IsLinearRandomField T P) : Measurable fun ω f ↦ T f ω :=
  measurable_pi_iff.mpr hT.measurable

/-- The value of a linear random field at the zero test function vanishes almost surely. -/
theorem apply_zero (hT : IsLinearRandomField T P) : T 0 =ᵐ[P] 0 := by
  filter_upwards [hT.apply_smul_add_smul 0 0 0 0] with ω h
  simpa using h

/-- A linear random field is almost surely additive in the test function. -/
theorem apply_add (hT : IsLinearRandomField T P) (f g : F) : T (f + g) =ᵐ[P] T f + T g := by
  filter_upwards [hT.apply_smul_add_smul f g 1 1] with ω h
  simpa using h

/-- A linear random field is almost surely homogeneous in the test function. -/
theorem apply_smul (hT : IsLinearRandomField T P) (a : ℝ) (f : F) : T (a • f) =ᵐ[P] a • T f := by
  filter_upwards [hT.apply_smul_add_smul f 0 a 0] with ω h
  simpa using h

/-- A linear random field is almost surely odd in the test function. -/
theorem apply_neg (hT : IsLinearRandomField T P) (f : F) : T (-f) =ᵐ[P] -T f := by
  simpa using hT.apply_smul (-1) f

/-- A linear random field takes differences of test functions to differences, almost surely. -/
theorem apply_sub (hT : IsLinearRandomField T P) (f g : F) : T (f - g) =ᵐ[P] T f - T g := by
  filter_upwards [hT.apply_smul_add_smul f g 1 (-1)] with ω h
  simpa [sub_eq_add_neg] using h

/-- A linear random field takes finite linear combinations of test functions to linear combinations,
almost surely. -/
theorem apply_sum_smul (hT : IsLinearRandomField T P) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → F) : T (∑ i ∈ s, a i • f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, a i * T (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! hT.apply_zero
  | insert i s hi ih =>
    filter_upwards [hT.apply_smul_add_smul (f i) (∑ j ∈ s, a j • f j) (a i) 1, ih] with ω h h'
    simpa [Finset.sum_insert hi, h'] using h

/-- A family of random variables that is almost surely additive and homogeneous is a random
field. -/
theorem of_add_smul (hm : ∀ f, Measurable (T f)) (hadd : ∀ f g, T (f + g) =ᵐ[P] T f + T g)
    (hsmul : ∀ (a : ℝ) f, T (a • f) =ᵐ[P] a • T f) : IsLinearRandomField T P where
  measurable := hm
  apply_smul_add_smul f g a b := by
    filter_upwards [hadd (a • f) (b • g), hsmul a f, hsmul b g] with ω h hf hg
    simpa [hf, hg] using h

/-- A modification of a linear random field is a linear random field. -/
theorem congr (hT : IsLinearRandomField T P) (hS : ∀ f, Measurable (S f)) (h : ∀ f, T f =ᵐ[P] S f) :
    IsLinearRandomField S P where
  measurable := hS
  apply_smul_add_smul f g a b := by
    filter_upwards [hT.apply_smul_add_smul f g a b, h (a • f + b • g), h f, h g] with ω h1 h2 h3 h4
    rw [← h2, h1, h3, h4]

end IsLinearRandomField

/-! ### The law -/

/-- The configurations in `F → ℝ` satisfying one linear relation between coordinates form a
measurable set. -/
private theorem measurableSet_linearRelation {ι : Type*} (i j k : ι) (a b : ℝ) :
    MeasurableSet {ω : ι → ℝ | ω i = a * ω j + b * ω k} :=
  measurableSet_eq_fun (by fun_prop) (by fun_prop)

/-- A measurable family `T` is a linear random field exactly when the coordinate family on `F → ℝ`
is one under the law of `T`. -/
theorem isLinearRandomField_map_iff (hT : ∀ f, Measurable (T f)) :
    IsLinearRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) (P.map fun ω f ↦ T f ω) ↔
      IsLinearRandomField T P := by
  have h (f g : F) (a b : ℝ) := ae_map_iff (μ := P) (measurable_pi_iff.mpr hT).aemeasurable
    (measurableSet_linearRelation (a • f + b • g) f g a b)
  exact ⟨fun H ↦ ⟨hT, fun f g a b ↦ (h f g a b).mp (H.apply_smul_add_smul f g a b)⟩,
    fun H ↦ ⟨measurable_pi_apply, fun f g a b ↦ (h f g a b).mpr (H.apply_smul_add_smul f g a b)⟩⟩

namespace IsLinearRandomField

/-- A measurable family with the same law as a linear random field is a linear random field. -/
theorem of_identDistrib (hT : IsLinearRandomField T P)
    (h : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P') (hT' : ∀ f, Measurable (T' f)) :
    IsLinearRandomField T' P' := by
  rw [← isLinearRandomField_map_iff hT', ← h.map_eq]
  exact (isLinearRandomField_map_iff hT.measurable).mpr hT

end IsLinearRandomField

/-! ### Realisation -/

/-- The coordinates on `F → ℝ` are a linear random field under `μ` exactly when, for every finite
set `I` of test functions, the marginal of `μ` on `I → ℝ` is carried by the vectors `v` with
`v h = a * v f + b * v g` whenever `f`, `g` and `h = a • f + b • g` lie in `I`. -/
theorem isLinearRandomField_eval_iff_forall_finset {μ : Measure (F → ℝ)} :
    IsLinearRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) μ ↔
      ∀ (I : Finset F) (f g h : I) (a b : ℝ), (h : F) = a • (f : F) + b • (g : F) →
        ∀ᵐ v ∂μ.map I.restrict, v h = a * v f + b * v g := by
  classical
  have key (I : Finset F) (f g h : I) (a b : ℝ) :
      (∀ᵐ v ∂μ.map I.restrict, v h = a * v f + b * v g) ↔ ∀ᵐ ω ∂μ, ω h = a * ω f + b * ω g := by
    simpa only [Finset.restrict_def] using ae_map_iff (μ := μ)
      (p := fun v : I → ℝ ↦ v h = a * v f + b * v g) (Finset.measurable_restrict I).aemeasurable
      (measurableSet_linearRelation h f g a b)
  refine ⟨fun H I f g h a b hh ↦ (key I f g h a b).mpr ?_,
    fun H ↦ ⟨measurable_pi_apply, fun f g a b ↦ ?_⟩⟩
  · rw [hh]
    exact H.apply_smul_add_smul f g a b
  · let I : Finset F := {f, g, a • f + b • g}
    exact (key I ⟨f, by simp [I]⟩ ⟨g, by simp [I]⟩ ⟨a • f + b • g, by simp [I]⟩ a b).mp
      (H I _ _ _ a b rfl)

/-- **Realisation of linear random fields.** Let `ν I`, for `I` a finite set of test functions, be a
projective family of probability measures on `I → ℝ`, each carried by the vectors `v` with
`v h = a * v f + b * v g` whenever `f`, `g` and `h = a • f + b • g` lie in `I`. Then there is a
probability measure on `F → ℝ` under which the coordinate family is a linear random field with
finite-dimensional laws `ν`. By `ProbabilityTheory.identDistrib_iff_forall_finset_map_restrict_eq`
every linear random field with these finite-dimensional laws has the same law. -/
theorem exists_isLinearRandomField_eval (ν : ∀ I : Finset F, Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (ν I)] (hν : IsProjectiveMeasureFamily (α := fun _ : F ↦ ℝ) ν)
    (hlin : ∀ (I : Finset F) (f g h : I) (a b : ℝ), (h : F) = a • (f : F) + b • (g : F) →
      ∀ᵐ v ∂ν I, v h = a * v f + b * v g) :
    ∃ μ : Measure (F → ℝ), IsProbabilityMeasure μ ∧
      IsLinearRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) μ ∧ ∀ I, μ.map I.restrict = ν I := by
  obtain ⟨μ, hμ, hlim⟩ := Measure.exists_isProjectiveLimit (X := fun _ : F ↦ ℝ) ν hν
  refine ⟨μ, hμ, isLinearRandomField_eval_iff_forall_finset.mpr fun I f g h a b hh ↦ ?_, hlim⟩
  rw [hlim I]
  exact hlin I f g h a b hh

/-! ### Constructions -/

/-- **Deterministic fields.** A linear functional, regarded as a family of constant random
variables, is a linear random field. -/
theorem _root_.LinearMap.isLinearRandomField_const (ℓ : F →ₗ[ℝ] ℝ) (P : Measure Ω) :
    IsLinearRandomField (fun f (_ : Ω) ↦ ℓ f) P where
  measurable _ := measurable_const
  apply_smul_add_smul f g a b := ae_of_all _ fun _ ↦ by simp

/-- The zero field is a linear random field. -/
theorem isLinearRandomField_zero (P : Measure Ω) : IsLinearRandomField (0 : F → Ω → ℝ) P :=
  LinearMap.isLinearRandomField_const 0 P

namespace IsLinearRandomField

/-- **Transport.** If `T` is a linear random field and `ℓ` a linear map of test functions, then
`f ↦ T (ℓ f)` is a linear random field. -/
theorem comp_linearMap {F' : Type*} [AddCommGroup F'] [Module ℝ F'] (hT : IsLinearRandomField T P)
    (ℓ : F' →ₗ[ℝ] F) : IsLinearRandomField (fun f ↦ T (ℓ f)) P where
  measurable f := hT.measurable (ℓ f)
  apply_smul_add_smul f g a b := by simpa using hT.apply_smul_add_smul (ℓ f) (ℓ g) a b

/-- **Transport along maps of the underlying space.** If `T` is a linear random field indexed by the
compactly supported continuous functions on `X` and `φ : X → Y` is continuous and tends to the
cocompact filter of `Y` along the cocompact filter of `X`, then `f ↦ T (f ∘ φ)` is a linear random
field indexed by the compactly supported continuous functions on `Y`. Between locally compact
Hausdorff spaces, such as `ℝ^d`, these are the proper maps. For `X = Y = ℝ^d` this applies to
translations, dilations and linear isometries, through `Homeomorph.toCocompactMap`. -/
theorem comp_cocompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : C_c(X, ℝ) → Ω → ℝ} (hT : IsLinearRandomField T P) (φ : CocompactMap X Y) :
    IsLinearRandomField (fun f : C_c(Y, ℝ) ↦ T (f.comp φ)) P :=
  hT.comp_linearMap (CompactlySupportedContinuousMap.compLinearMap φ)

/-- The negative of a linear random field is a linear random field. -/
theorem neg (hT : IsLinearRandomField T P) : IsLinearRandomField (-T) P where
  measurable f := (hT.measurable f).neg
  apply_smul_add_smul f g a b := by
    filter_upwards [hT.apply_smul_add_smul f g a b] with ω h
    simp only [Pi.neg_apply, h]
    ring

/-- A scalar multiple of a linear random field is a linear random field. -/
theorem const_smul (hT : IsLinearRandomField T P) (c : ℝ) : IsLinearRandomField (c • T) P where
  measurable f := (hT.measurable f).const_smul c
  apply_smul_add_smul f g a b := by
    filter_upwards [hT.apply_smul_add_smul f g a b] with ω h
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring

/-- The sum of two linear random fields over the same probability space is a linear random field,
whether or not they are independent. -/
theorem add (hT : IsLinearRandomField T P) (hS : IsLinearRandomField S P) :
    IsLinearRandomField (T + S) P where
  measurable f := (hT.measurable f).add (hS.measurable f)
  apply_smul_add_smul f g a b := by
    filter_upwards [hT.apply_smul_add_smul f g a b, hS.apply_smul_add_smul f g a b] with ω h h'
    simp only [Pi.add_apply, h, h']
    ring

/-- The difference of two linear random fields over the same probability space is a linear random
field. -/
theorem sub (hT : IsLinearRandomField T P) (hS : IsLinearRandomField S P) :
    IsLinearRandomField (T - S) P := by
  simpa [sub_eq_add_neg] using hT.add hS.neg

/-- A linear random field, read on another probability space through a map under which the image
measure is absolutely continuous with respect to the original one, is a linear random field. -/
theorem comp_quasiMeasurePreserving (hT : IsLinearRandomField T P) {q : Ω' → Ω}
    (hqm : Measurable q) (hq : QuasiMeasurePreserving q P' P) :
    IsLinearRandomField (fun f ω ↦ T f (q ω)) P' where
  measurable f := (hT.measurable f).comp hqm
  apply_smul_add_smul f g a b := hq.ae (hT.apply_smul_add_smul f g a b)

/-- **Sums of independent linear random fields.** For linear random fields `T` over `P` and `T'`
over `P'`, the sum of independent copies, `(ω, ω') ↦ T f ω + T' f ω'` over `P.prod P'`, is a linear
random field. -/
theorem fst_add_snd (hT : IsLinearRandomField T P) (hT' : IsLinearRandomField T' P') :
    IsLinearRandomField (fun f (ω : Ω × Ω') ↦ T f ω.1 + T' f ω.2) (P.prod P') :=
  (hT.comp_quasiMeasurePreserving measurable_fst Measure.quasiMeasurePreserving_fst).add
    (hT'.comp_quasiMeasurePreserving measurable_snd Measure.quasiMeasurePreserving_snd)

/-- If each `T f`, `f` in a subspace `K` of test functions, is independent of a `σ`-algebra `m`,
then `m` is independent of the whole family `(T f)_(f ∈ K)`: up to null sets, a linear functional
of finitely many of its members is again a member. -/
theorem indep_blockSigma {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : F → Ω → ℝ} [IsFiniteMeasure P]
    (hT : IsLinearRandomField T P) (hm : m ≤ mΩ) (K : Submodule ℝ F)
    (h : ∀ f ∈ K, Indep m (.comap (T f) inferInstance) P) :
    Indep m (Probability.blockSigma T K) P := by
  classical
  have := (h 0 K.zero_mem).isZeroOrProbabilityMeasure
  have hsup : Probability.blockSigma T K =
      ⨆ I : {I : Finset F // (I : Set F) ⊆ K}, Probability.blockSigma T (I : Set F) := by
    refine le_antisymm (Probability.blockSigma_le_iff.2 fun f hf ↦ ?_)
      (iSup_le fun I ↦ Probability.blockSigma_mono I.property)
    have hf' : ((({f} : Finset F) : Set F)) ⊆ K := by simpa using hf
    exact (Probability.measurable_blockSigma_of_mem (Finset.mem_coe.2 (Finset.mem_singleton_self f))
      ).mono (le_iSup (fun I : {I : Finset F // (I : Set F) ⊆ K} ↦
        Probability.blockSigma T (I : Set F)) ⟨{f}, hf'⟩) le_rfl
  rw [hsup]
  refine (indep_iSup_of_directed_le (fun I ↦ Indep.symm ?_)
    (fun I ↦ Probability.blockSigma_le _ fun f _ ↦ hT.measurable f) hm fun I J ↦
      ⟨⟨I.val ∪ J.val, by simp [I.property, J.property]⟩, Probability.blockSigma_mono (by simp),
        Probability.blockSigma_mono (by simp)⟩).symm
  obtain ⟨I, hI⟩ := I
  rw [Probability.blockSigma_coe_eq_comap_finset_restrict]
  refine indep_comap_of_forall_strongDual hm
    (measurable_pi_iff.2 fun f ↦ hT.measurable _).aemeasurable fun L ↦ ?_
  -- A linear functional of finitely many values of `T` on `K` is again a value of `T` on `K`.
  let c (f : I) : ℝ := L fun g ↦ if f = g then 1 else 0
  have hL := hT.apply_sum_smul Finset.univ c fun f ↦ (f : F)
  refine indep_comap_of_ae_tendsto hm (fun _ : ℕ ↦ (hT.measurable _).aemeasurable)
    (L.measurable.comp (measurable_pi_iff.2 fun f ↦ hT.measurable _)).aemeasurable
    (fun _ ↦ h _ (K.sum_mem (t := Finset.univ) fun f _ ↦ K.smul_mem (c f) (hI f.property))) ?_
  filter_upwards [hL] with ω hω
  rw [hω]
  convert tendsto_const_nhds
  simpa [mul_comm] using
    LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) (I.restrict fun f ↦ T f ω)

end IsLinearRandomField

end TauCeti
