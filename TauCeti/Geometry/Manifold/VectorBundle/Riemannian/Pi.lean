/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.LinearAlgebra.Pi.Decomposition
public import TauCeti.Topology.VectorBundle.Riemannian.Pi
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Smooth orthogonal direct sums of finitely many Hermitian vector bundles

Let `E i`, for `i` in a finite type `ι`, be smooth complex vector bundles over a manifold `B` whose
fibres are complex inner product spaces, and `TauCeti.HermitianPi ℂ E` the copy of their direct sum
whose fibres carry the orthogonal sum of the metrics
(`TauCeti.Topology.VectorBundle.Riemannian.Pi`). This file gives the copy the smooth vector-bundle
structure of the direct sum (`ContMDiffVectorBundle.pi`), so that a section is smooth exactly when
each of its components is (`TauCeti.HermitianPi.contMDiffAt_section_iff`), and proves that its real
fibre metric `Re ⟪·, ·⟫` is smooth when those of the `E i` are
(`TauCeti.HermitianPi.isContMDiffRiemannianBundle`).

The projections `Γ(⊕ E i) → Γ(E i)` and the inclusions `Γ(E i) → Γ(⊕ E i)` of smooth sections are
complex-linear maps (`TauCeti.HermitianPi.projLinearMap`, `TauCeti.HermitianPi.singleLinearMap`),
those of the plain direct sum (`TauCeti.Geometry.Manifold.VectorBundle.Section.Pi`) for the copy.
A section is determined by its components (`TauCeti.HermitianPi.section_ext`), and the maps
exhibit `Γ(⊕ E i)` as the direct sum of the `Γ(E i)`
(`TauCeti.HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap`), and they are formal
adjoints of each other for every measure on `B`
(`TauCeti.HermitianPi.integral_inner_singleLinearMap`). This is the form in which the bundles
`Ω^even` and `Ω^odd` enter the folded operator of an elliptic complex.

This is the analogue for finite families of
`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

namespace HermitianPi

variable {B : Type*} {ι : Type*} [Fintype ι] {E : ι → B → Type*}
  [∀ i x, NormedAddCommGroup (E i x)] [∀ i x, InnerProductSpace ℂ (E i x)] [TopologicalSpace B]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
  [∀ i, TopologicalSpace (TotalSpace (V i) (E i))] [∀ i, FiberBundle (V i) (E i)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {k : ℕ∞ω}

/-! ### The smooth bundle -/

section Bundle

/-- A section of `HermitianPi ℂ E` is smooth at a point exactly when each of its components is, as
for the direct sum of the `E i`. -/
theorem contMDiffAt_section_iff {s : Π x, HermitianPi ℂ E x} {x : B} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, ∀ i, V i)) k
        (fun y ↦ TotalSpace.mk' (∀ i, V i) (E := HermitianPi ℂ E) y (s y)) x ↔
      ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, V i)) k
        (fun y ↦ TotalSpace.mk' (V i) y (toPi y (s y) i)) x :=
  Bundle.contMDiffAt_section_pi_iff

variable [∀ i, VectorBundle ℝ (V i) (E i)]

instance [∀ i, ContMDiffVectorBundle k (V i) (E i) IB] :
    ContMDiffVectorBundle k (∀ i, V i) (HermitianPi ℂ E) IB :=
  inferInstanceAs (ContMDiffVectorBundle k (∀ i, V i) (fun x ↦ ∀ i, E i x) IB)

/-- **The orthogonal sum of finitely many smooth Hermitian metrics is smooth.** If the real fibre
metrics `Re ⟪·, ·⟫` of the `E i` are smooth, so is that of `HermitianPi ℂ E`. -/
theorem isContMDiffRiemannianBundle [T2Space B] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
    [∀ i, FiniteDimensional ℂ (V i)] [∀ i, ContMDiffVectorBundle ∞ (V i) (E i) IB]
    (h : ∀ i, letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E i x)
      IsContMDiffRiemannianBundle IB ∞ (V i) (E i)) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (HermitianPi ℂ E x)
    IsContMDiffRiemannianBundle IB ∞ (∀ i, V i) (HermitianPi ℂ E) := by
  let _ := fun i x ↦ InnerProductSpace.rclikeToReal ℂ (E i x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (HermitianPi ℂ E x)
  have : FiniteDimensional ℝ (∀ i, V i) := FiniteDimensional.complexToReal (∀ i, V i)
  -- The metric is smooth once it sends every pair of smooth sections to a smooth function.
  refine ⟨⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩⟩
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    (Manifold.contMDiff_hom_iff fun x ↦ innerSL ℝ (s x)).2 fun t ht ↦ ?_
  refine Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have := h
  have hs' := fun x ↦ contMDiffAt_section_iff.1 (hs x)
  have ht' := fun x ↦ contMDiffAt_section_iff.1 (ht x)
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ ↦
    ContMDiff.inner_bundle (fun x ↦ hs' x i) fun x ↦ ht' x i).congr fun x ↦ ?_
  simp [real_inner_eq_re_inner, inner_apply]

end Bundle

/-! ### Sections -/

section Section

variable [∀ i, VectorBundle ℝ (V i) (E i)] [∀ i, VectorBundle ℂ (V i) (E i)]

-- The sections of `HermitianPi ℂ E` are by definition those of the direct sum of the `E i`, so the
-- projections and inclusions are those of the direct sum. The names fix the bundle
-- `HermitianPi ℂ E`, which `simp` and `rw` do not identify with `fun x ↦ ∀ i, E i x`.
variable (E V IB k) in
/-- The component `x ↦ s(x) i` of a section `s` of `HermitianPi ℂ E`, as a linear map:
`ContMDiffSection.projLinearMap` for the copy. -/
@[expose] def projLinearMap (i : ι) :
    Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯ →ₗ[ℂ] Cₛ^k⟮IB; V i, E i⟯ :=
  ContMDiffSection.projLinearMap ℂ IB V k E i

@[simp]
theorem projLinearMap_apply (i : ι) (s : Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯) (x : B) :
    projLinearMap E V IB k i s x = toPi x (s x) i :=
  ContMDiffSection.projLinearMap_apply i s x

/-- Multiplication by complex-valued functions commutes with the projections of sections. -/
@[simp]
theorem projLinearMap_smul_function (i : ι) (f : C^k⟮IB, B; 𝓘(ℝ, ℂ), ℂ⟯)
    (s : Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯) :
    projLinearMap E V IB k i (f • s) = f • projLinearMap E V IB k i s :=
  ContMDiffSection.projLinearMap_smul_function f i s

/-- Two sections of `HermitianPi ℂ E` are equal when their components are. -/
theorem section_ext {s t : Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯}
    (h : ∀ i, projLinearMap E V IB k i s = projLinearMap E V IB k i t) : s = t :=
  ContMDiffSection.pi_ext h

variable [DecidableEq ι]

variable (E V IB k) in
/-- The section of `HermitianPi ℂ E` with component `s` at `i` and zero elsewhere, for a section `s`
of `E i`, as a linear map: `ContMDiffSection.singleLinearMap` for the copy. -/
@[expose] def singleLinearMap (i : ι) :
    Cₛ^k⟮IB; V i, E i⟯ →ₗ[ℂ] Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯ :=
  ContMDiffSection.singleLinearMap ℂ IB V k E i

@[simp]
theorem singleLinearMap_apply (i : ι) (s : Cₛ^k⟮IB; V i, E i⟯) (x : B) :
    singleLinearMap E V IB k i s x = (toPi x).symm (Pi.single i (s x)) :=
  ContMDiffSection.singleLinearMap_apply i s x

/-- Multiplication by complex-valued functions commutes with the inclusions of sections. -/
@[simp]
theorem singleLinearMap_smul_function (i : ι) (f : C^k⟮IB, B; 𝓘(ℝ, ℂ), ℂ⟯)
    (s : Cₛ^k⟮IB; V i, E i⟯) :
    singleLinearMap E V IB k i (f • s) = f • singleLinearMap E V IB k i s :=
  ContMDiffSection.singleLinearMap_smul_function f i s

/-- The component at `i` of the inclusion of a section of `E i` is that section. -/
@[simp]
theorem projLinearMap_singleLinearMap_self (i : ι) (s : Cₛ^k⟮IB; V i, E i⟯) :
    projLinearMap E V IB k i (singleLinearMap E V IB k i s) = s :=
  ContMDiffSection.projLinearMap_singleLinearMap_self i s

/-- The component at `i` of the inclusion of a section of another summand is zero. -/
@[simp]
theorem projLinearMap_singleLinearMap_of_ne {i j : ι} (hij : i ≠ j) (s : Cₛ^k⟮IB; V j, E j⟯) :
    projLinearMap E V IB k i (singleLinearMap E V IB k j s) = 0 :=
  ContMDiffSection.projLinearMap_singleLinearMap_of_ne hij s

variable (E V IB k) in
/-- **The sections of a finite direct sum are the direct sum of the sections of the summands**: the
inclusions and projections of sections of `HermitianPi ℂ E` satisfy the identities of a
biproduct. -/
theorem isPiDecomposition_singleLinearMap_projLinearMap :
    LinearMap.IsPiDecomposition (singleLinearMap E V IB k) (projLinearMap E V IB k) :=
  ContMDiffSection.isPiDecomposition_singleLinearMap_projLinearMap ℂ IB V k E

/-- **The inclusion and the projection of a summand are formal adjoints** for the orthogonal sum of
the metrics and every measure on the base. -/
theorem integral_inner_singleLinearMap [MeasurableSpace B] {μ : MeasureTheory.Measure B} (i : ι)
    (s : Cₛ^k⟮IB; V i, E i⟯) (t : Cₛ^k⟮IB; ∀ i, V i, HermitianPi ℂ E⟯) :
    ∫ x, ⟪singleLinearMap E V IB k i s x, t x⟫_ℂ ∂μ =
      ∫ x, ⟪s x, projLinearMap E V IB k i t x⟫_ℂ ∂μ := by
  congr 1 with x
  rw [inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

end Section

end HermitianPi

end TauCeti
