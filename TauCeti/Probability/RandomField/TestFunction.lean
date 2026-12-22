/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.StandardBorel

/-!
# Random fields indexed by test functions

A random field on `ℝ^d` in the sense of constructive field theory is a family `T_f` of real random
variables indexed by the compactly supported continuous functions `f` on `ℝ^d`, with
`T_{a f + b g} = a T_f + b T_g` almost surely for every `f`, `g`, `a` and `b`. The exceptional null
set may depend on `f`, `g`, `a` and `b`, so a random field need not have linear sample paths. This
file defines the notion for families indexed by an arbitrary real vector space `F` of test
functions; the case of `ℝ^d` is `F = C_c(EuclideanSpace ℝ (Fin d), ℝ)`.

The *law* of a random field `T` over `(Ω, P)` is the image of `P` under `ω ↦ (f ↦ T_f(ω))`, a
measure on `F → ℝ` with the product `σ`-algebra. Equality of the laws of `T` and `T'`, possibly over
different probability spaces, is
`ProbabilityTheory.IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P'`, which is reflexive,
symmetric and transitive; it is equality of all finite-dimensional laws
(`TauCeti.IsRandomField.identDistrib_iff_forall_finset`).

## Main declarations

* `TauCeti.IsRandomField T P`: the random variables `T_f`, `f : F`, are almost surely linear in `f`.
  Being a random field is a property of the law
  (`isRandomField_map_iff`, `IsRandomField.of_identDistrib`).
* `TauCeti.isRandomField_eval_iff_forall_finset`: the coordinates `ω ↦ ω f` on `F → ℝ` are a random
  field under a finite measure `μ` exactly when every finite-dimensional marginal of `μ` is
  carried by the vectors satisfying the linear relations between its indices.
* `TauCeti.exists_isRandomField_eval`: **realisation**. A projective family of probability measures
  on the spaces `I → ℝ`, `I ⊆ F` finite, that satisfies these linear relations is the family of
  finite-dimensional laws of a random field, the coordinate field on `F → ℝ`.
* Closure: `IsRandomField.comp_linearMap` (transport along a linear map of test functions),
  `IsRandomField.comp_cocompactMap` (transport along a proper map of the underlying spaces, in
  particular along translations, dilations and linear isometries of `ℝ^d`), `IsRandomField.neg`,
  `IsRandomField.const_smul`, `IsRandomField.add` and `IsRandomField.fst_add_snd` (the sum of
  independent fields).
* `LinearMap.isRandomField_const`: the deterministic field of a linear functional.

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
functions, is a *random field* if every `T f` is measurable and `T (a • f + b • g) = a T f + b T g`
almost surely, for all test functions `f`, `g` and real numbers `a`, `b`. Random fields on `ℝ^d` are
the case `F = C_c(EuclideanSpace ℝ (Fin d), ℝ)`. -/
structure IsRandomField (T : F → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Every `T f` is a random variable. -/
  measurable (f : F) : Measurable (T f)
  /-- The random variables depend linearly on the test function, almost surely. -/
  ae_eq_add (f g : F) (a b : ℝ) : T (a • f + b • g) =ᵐ[P] fun ω ↦ a * T f ω + b * T g ω

namespace IsRandomField

/-! ### Linearity -/

/-- The sample paths of a random field form a random variable with values in `F → ℝ`. -/
theorem measurable_pi (hT : IsRandomField T P) : Measurable fun ω f ↦ T f ω :=
  measurable_pi_iff.mpr hT.measurable

/-- The value of a random field at the zero test function vanishes almost surely. -/
theorem ae_eq_zero (hT : IsRandomField T P) : T 0 =ᵐ[P] 0 := by
  filter_upwards [hT.ae_eq_add 0 0 0 0] with ω h
  simpa using h

/-- A random field is almost surely additive in the test function. -/
theorem apply_add (hT : IsRandomField T P) (f g : F) : T (f + g) =ᵐ[P] T f + T g := by
  filter_upwards [hT.ae_eq_add f g 1 1] with ω h
  simpa using h

/-- A random field is almost surely homogeneous in the test function. -/
theorem apply_smul (hT : IsRandomField T P) (a : ℝ) (f : F) : T (a • f) =ᵐ[P] a • T f := by
  filter_upwards [hT.ae_eq_add f 0 a 0] with ω h
  simpa using h

/-- A random field is almost surely odd in the test function. -/
theorem apply_neg (hT : IsRandomField T P) (f : F) : T (-f) =ᵐ[P] -T f := by
  simpa using hT.apply_smul (-1) f

/-- A random field takes differences of test functions to differences, almost surely. -/
theorem apply_sub (hT : IsRandomField T P) (f g : F) : T (f - g) =ᵐ[P] T f - T g := by
  filter_upwards [hT.ae_eq_add f g 1 (-1)] with ω h
  simpa [sub_eq_add_neg] using h

/-- A random field takes finite linear combinations of test functions to linear combinations,
almost surely. -/
theorem apply_sum_smul (hT : IsRandomField T P) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → F) : T (∑ i ∈ s, a i • f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, a i * T (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! hT.ae_eq_zero
  | insert i s hi ih =>
    filter_upwards [hT.ae_eq_add (f i) (∑ j ∈ s, a j • f j) (a i) 1, ih] with ω h h'
    simpa [Finset.sum_insert hi, h'] using h

/-- A family of random variables that is almost surely additive and homogeneous is a random
field. -/
theorem of_add_smul (hm : ∀ f, Measurable (T f)) (hadd : ∀ f g, T (f + g) =ᵐ[P] T f + T g)
    (hsmul : ∀ (a : ℝ) f, T (a • f) =ᵐ[P] a • T f) : IsRandomField T P where
  measurable := hm
  ae_eq_add f g a b := by
    filter_upwards [hadd (a • f) (b • g), hsmul a f, hsmul b g] with ω h hf hg
    simpa [hf, hg] using h

/-- A modification of a random field is a random field. -/
theorem congr (hT : IsRandomField T P) (hS : ∀ f, Measurable (S f)) (h : ∀ f, T f =ᵐ[P] S f) :
    IsRandomField S P where
  measurable := hS
  ae_eq_add f g a b := by
    filter_upwards [hT.ae_eq_add f g a b, h (a • f + b • g), h f, h g] with ω h1 h2 h3 h4
    rw [← h2, h1, h3, h4]

end IsRandomField

/-! ### The law -/

/-- The configurations in `F → ℝ` satisfying one linear relation between coordinates form a
measurable set. -/
private theorem measurableSet_linearRelation {ι : Type*} (i j k : ι) (a b : ℝ) :
    MeasurableSet {ω : ι → ℝ | ω i = a * ω j + b * ω k} :=
  measurableSet_eq_fun (by fun_prop) (by fun_prop)

/-- A measurable family `T` is a random field exactly when the coordinate family on `F → ℝ` is one
under the law of `T`. -/
theorem isRandomField_map_iff (hT : ∀ f, Measurable (T f)) :
    IsRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) (P.map fun ω f ↦ T f ω) ↔ IsRandomField T P := by
  have h (f g : F) (a b : ℝ) := ae_map_iff (μ := P) (measurable_pi_iff.mpr hT).aemeasurable
    (measurableSet_linearRelation (a • f + b • g) f g a b)
  exact ⟨fun H ↦ ⟨hT, fun f g a b ↦ (h f g a b).mp (H.ae_eq_add f g a b)⟩,
    fun H ↦ ⟨measurable_pi_apply, fun f g a b ↦ (h f g a b).mpr (H.ae_eq_add f g a b)⟩⟩

namespace IsRandomField

/-- A measurable family with the same law as a random field is a random field. -/
theorem of_identDistrib (hT : IsRandomField T P)
    (h : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P') (hT' : ∀ f, Measurable (T' f)) :
    IsRandomField T' P' := by
  rw [← isRandomField_map_iff hT', ← h.map_eq]
  exact (isRandomField_map_iff hT.measurable).mpr hT

/-- **Equality up to finite-dimensional distributions.** Two random fields, possibly over different
probability spaces, have the same law exactly when all their finite-dimensional laws agree. -/
theorem identDistrib_iff_forall_finset [IsFiniteMeasure P] (hT : IsRandomField T P)
    (hT' : IsRandomField T' P') :
    IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P' ↔
      ∀ I : Finset F, P.map (fun ω ↦ I.restrict (T · ω)) = P'.map fun ω ↦ I.restrict (T' · ω) := by
  refine ⟨fun h I ↦ (h.comp (Finset.measurable_restrict I)).map_eq,
    fun h ↦ ⟨hT.measurable_pi.aemeasurable, hT'.measurable_pi.aemeasurable, ?_⟩⟩
  have : ∀ I : Finset F, IsFiniteMeasure (P.map fun ω ↦ I.restrict (T · ω)) := fun _ ↦ inferInstance
  refine IsProjectiveLimit.unique (isProjectiveLimit_map hT.measurable_pi.aemeasurable) ?_
  rw [funext h]
  exact isProjectiveLimit_map hT'.measurable_pi.aemeasurable

end IsRandomField

/-! ### Realisation -/

/-- The coordinates on `F → ℝ` are a random field under `μ` exactly when, for every finite set `I`
of test functions, the marginal of `μ` on `I → ℝ` is carried by the vectors `v` with
`v h = a * v f + b * v g` whenever `f`, `g` and `h = a • f + b • g` lie in `I`. -/
theorem isRandomField_eval_iff_forall_finset {μ : Measure (F → ℝ)} :
    IsRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) μ ↔
      ∀ (I : Finset F) (f g h : I) (a b : ℝ), (h : F) = a • (f : F) + b • (g : F) →
        ∀ᵐ v ∂μ.map I.restrict, v h = a * v f + b * v g := by
  classical
  have key (I : Finset F) (f g h : I) (a b : ℝ) :
      (∀ᵐ v ∂μ.map I.restrict, v h = a * v f + b * v g) ↔ ∀ᵐ ω ∂μ, ω h = a * ω f + b * ω g :=
    ae_map_iff (Finset.measurable_restrict I).aemeasurable (measurableSet_linearRelation h f g a b)
  refine ⟨fun H I f g h a b hh ↦ (key I f g h a b).mpr ?_,
    fun H ↦ ⟨measurable_pi_apply, fun f g a b ↦ ?_⟩⟩
  · rw [hh]
    exact H.ae_eq_add f g a b
  · let I : Finset F := {f, g, a • f + b • g}
    exact (key I ⟨f, by simp [I]⟩ ⟨g, by simp [I]⟩ ⟨a • f + b • g, by simp [I]⟩ a b).mp
      (H I _ _ _ a b rfl)

/-- **Realisation of random fields.** Let `ν I`, for `I` a finite set of test functions, be a
projective family of probability measures on `I → ℝ`, each carried by the vectors `v` with
`v h = a * v f + b * v g` whenever `f`, `g` and `h = a • f + b • g` lie in `I`. Then there is a
probability measure on `F → ℝ` under which the coordinate family is a random field with
finite-dimensional laws `ν`. By `IsRandomField.identDistrib_iff_forall_finset` every random field
with these finite-dimensional laws has the same law. -/
theorem exists_isRandomField_eval (ν : ∀ I : Finset F, Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (ν I)] (hν : IsProjectiveMeasureFamily (α := fun _ : F ↦ ℝ) ν)
    (hlin : ∀ (I : Finset F) (f g h : I) (a b : ℝ), (h : F) = a • (f : F) + b • (g : F) →
      ∀ᵐ v ∂ν I, v h = a * v f + b * v g) :
    ∃ μ : Measure (F → ℝ), IsProbabilityMeasure μ ∧
      IsRandomField (fun (f : F) (ω : F → ℝ) ↦ ω f) μ ∧ ∀ I, μ.map I.restrict = ν I := by
  obtain ⟨μ, hμ, hlim⟩ := Measure.exists_isProjectiveLimit (X := fun _ : F ↦ ℝ) ν hν
  refine ⟨μ, hμ, isRandomField_eval_iff_forall_finset.mpr fun I f g h a b hh ↦ ?_, hlim⟩
  rw [hlim I]
  exact hlin I f g h a b hh

/-! ### Constructions -/

/-- **Deterministic fields.** A linear functional, regarded as a family of constant random
variables, is a random field. -/
theorem _root_.LinearMap.isRandomField_const (ℓ : F →ₗ[ℝ] ℝ) (P : Measure Ω) :
    IsRandomField (fun f (_ : Ω) ↦ ℓ f) P where
  measurable _ := measurable_const
  ae_eq_add f g a b := ae_of_all _ fun _ ↦ by simp

/-- The zero field is a random field. -/
theorem isRandomField_zero (P : Measure Ω) : IsRandomField (0 : F → Ω → ℝ) P :=
  LinearMap.isRandomField_const 0 P

namespace IsRandomField

/-- **Transport.** If `T` is a random field and `ℓ` a linear map of test functions, then
`f ↦ T (ℓ f)` is a random field. -/
theorem comp_linearMap {F' : Type*} [AddCommGroup F'] [Module ℝ F'] (hT : IsRandomField T P)
    (ℓ : F' →ₗ[ℝ] F) : IsRandomField (fun f ↦ T (ℓ f)) P where
  measurable f := hT.measurable (ℓ f)
  ae_eq_add f g a b := by simpa using hT.ae_eq_add (ℓ f) (ℓ g) a b

/-- **Transport along maps of the underlying space.** If `T` is a random field indexed by the
compactly supported continuous functions on `X` and `φ : X → Y` is continuous and proper, then
`f ↦ T (f ∘ φ)` is a random field indexed by the compactly supported continuous functions on `Y`.
For `X = Y = ℝ^d` this applies to translations, dilations and linear isometries, through
`Homeomorph.toCocompactMap`. -/
theorem comp_cocompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : C_c(X, ℝ) → Ω → ℝ} (hT : IsRandomField T P) (φ : CocompactMap X Y) :
    IsRandomField (fun f : C_c(Y, ℝ) ↦ T (f.comp φ)) P :=
  hT.comp_linearMap (CompactlySupportedContinuousMap.compLinearMap φ)

/-- The negative of a random field is a random field. -/
theorem neg (hT : IsRandomField T P) : IsRandomField (-T) P where
  measurable f := (hT.measurable f).neg
  ae_eq_add f g a b := by
    filter_upwards [hT.ae_eq_add f g a b] with ω h
    simp only [Pi.neg_apply, h]
    ring

/-- A scalar multiple of a random field is a random field. -/
theorem const_smul (hT : IsRandomField T P) (c : ℝ) : IsRandomField (c • T) P where
  measurable f := (hT.measurable f).const_smul c
  ae_eq_add f g a b := by
    filter_upwards [hT.ae_eq_add f g a b] with ω h
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring

/-- The sum of two random fields over the same probability space is a random field, whether or not
they are independent. -/
theorem add (hT : IsRandomField T P) (hS : IsRandomField S P) : IsRandomField (T + S) P where
  measurable f := (hT.measurable f).add (hS.measurable f)
  ae_eq_add f g a b := by
    filter_upwards [hT.ae_eq_add f g a b, hS.ae_eq_add f g a b] with ω h h'
    simp only [Pi.add_apply, h, h']
    ring

/-- The difference of two random fields over the same probability space is a random field. -/
theorem sub (hT : IsRandomField T P) (hS : IsRandomField S P) : IsRandomField (T - S) P := by
  simpa [sub_eq_add_neg] using hT.add hS.neg

/-- A random field, read on another probability space through a map under which the image measure is
absolutely continuous with respect to the original one, is a random field. -/
theorem comp_quasiMeasurePreserving (hT : IsRandomField T P) {q : Ω' → Ω}
    (hqm : Measurable q) (hq : QuasiMeasurePreserving q P' P) :
    IsRandomField (fun f ω ↦ T f (q ω)) P' where
  measurable f := (hT.measurable f).comp hqm
  ae_eq_add f g a b := hq.ae (hT.ae_eq_add f g a b)

/-- **Sums of independent random fields.** For random fields `T` over `P` and `T'` over `P'`, the
sum of independent copies, `(ω, ω') ↦ T f ω + T' f ω'` over `P.prod P'`, is a random field. -/
theorem fst_add_snd (hT : IsRandomField T P) (hT' : IsRandomField T' P') :
    IsRandomField (fun f (ω : Ω × Ω') ↦ T f ω.1 + T' f ω.2) (P.prod P') :=
  (hT.comp_quasiMeasurePreserving measurable_fst Measure.quasiMeasurePreserving_fst).add
    (hT'.comp_quasiMeasurePreserving measurable_snd Measure.quasiMeasurePreserving_snd)

end IsRandomField

end TauCeti
