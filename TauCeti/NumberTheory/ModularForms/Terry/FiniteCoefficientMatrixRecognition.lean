/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm

/-!
# Finite coefficient recognition of vector-valued modular functions

This file implements the finite matrix-recognition extension of
`TauCetiRoadmap/VectorValuedModularFunctions/README.md`, accepted in Roadmap PR #4974.  The
accepted-files packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.

The algebraic layer below records a finite family of coefficient vectors as a linear map out of
a finitely supported coordinate space.  It constructs the canonical map on their span directly
from the inclusion between the two relation kernels, proves the ambient extension and uniqueness
criteria, and recovers an invertible map from equality of relation kernels.  The subsequent
analytic layer connects these constructions to the native Laurent expansion and Sturm bound.
-/

open Function

namespace TauCeti.FiniteCoefficientMatrixRecognition

public noncomputable section
section FiniteRelations
variable {ι V W : Type*}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- The canonical map from the source coefficient span to the target, obtained by quotienting
the finitely supported coefficient space by all source relations. -/
def canonicalMap (aF : ι → V) (aG : ι → W)
    (hker : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG)) :
    LinearMap.range (Finsupp.linearCombination ℂ aF) →ₗ[ℂ] W :=
  ((LinearMap.ker (Finsupp.linearCombination ℂ aF)).liftQ
      (Finsupp.linearCombination ℂ aG) hker).comp
    (Finsupp.linearCombination ℂ aF).quotKerEquivRange.symm.toLinearMap
theorem canonicalMap_apply_image (aF : ι → V) (aG : ι → W)
    (hker : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG))
    (c : ι →₀ ℂ) :
    canonicalMap aF aG hker
        ⟨Finsupp.linearCombination ℂ aF c, ⟨c, rfl⟩⟩ =
      Finsupp.linearCombination ℂ aG c := by
  have hc : Finsupp.linearCombination ℂ aF c ∈
      LinearMap.range (Finsupp.linearCombination ℂ aF) := ⟨c, rfl⟩
  change (LinearMap.ker (Finsupp.linearCombination ℂ aF)).liftQ
      (Finsupp.linearCombination ℂ aG) hker
      ((Finsupp.linearCombination ℂ aF).quotKerEquivRange.symm
        ⟨Finsupp.linearCombination ℂ aF c, hc⟩) = Finsupp.linearCombination ℂ aG c
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl
theorem canonicalMap_apply_coefficient (aF : ι → V) (aG : ι → W)
    (hker : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG)) (i : ι) :
    canonicalMap aF aG hker ⟨aF i, ⟨Finsupp.single i 1, by simp⟩⟩ = aG i := by
  simpa using canonicalMap_apply_image aF aG hker (Finsupp.single i 1)
/-- A linear map realizes a pair of finite coefficient families when it sends every source
coefficient vector to the corresponding target coefficient vector. -/
def Realizes (aF : ι → V) (aG : ι → W) (P : V →ₗ[ℂ] W) : Prop :=
  ∀ i, P (aF i) = aG i
/-- Constructor for the realization predicate, exposed for importing clients. -/
theorem realizes_of_apply_eq (aF : ι → V) (aG : ι → W) (P : V →ₗ[ℂ] W)
    (h : ∀ i, P (aF i) = aG i) : Realizes aF aG P := h
theorem realizes_iff_comp_linearCombination (aF : ι → V) (aG : ι → W) (P : V →ₗ[ℂ] W) :
    Realizes aF aG P ↔
      P.comp (Finsupp.linearCombination ℂ aF) = Finsupp.linearCombination ℂ aG := by
  constructor
  · intro h
    ext i
    simpa using h i
  · intro h i
    have hi := LinearMap.congr_fun h (Finsupp.single i 1)
    simpa using hi
theorem realizes_ker_le (aF : ι → V) (aG : ι → W) (P : V →ₗ[ℂ] W)
    (hP : Realizes aF aG P) :
    LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG) := by
  rw [realizes_iff_comp_linearCombination] at hP
  intro c hc
  rw [LinearMap.mem_ker, ← hP, LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero]
theorem canonicalMap_unique (aF : ι → V) (aG : ι → W)
    (hker : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG))
    (L : LinearMap.range (Finsupp.linearCombination ℂ aF) →ₗ[ℂ] W)
    (hL : ∀ i, L ⟨aF i, ⟨Finsupp.single i 1, by simp⟩⟩ = aG i) :
    L = canonicalMap aF aG hker := by
  have hcomp : L.comp (Finsupp.linearCombination ℂ aF).rangeRestrict =
      Finsupp.linearCombination ℂ aG := by
    ext i
    let s : ι →₀ ℂ := Finsupp.single i 1
    have hsrc : Finsupp.linearCombination ℂ aF s = aF i := by simp [s]
    have hdst : Finsupp.linearCombination ℂ aG s = aG i := by simp [s]
    have hs : Finsupp.linearCombination ℂ aF s ∈
        LinearMap.range (Finsupp.linearCombination ℂ aF) := ⟨s, rfl⟩
    have hsub : (Finsupp.linearCombination ℂ aF).rangeRestrict s =
        ⟨aF i, hsrc ▸ hs⟩ := Subtype.ext hsrc
    change L ((Finsupp.linearCombination ℂ aF).rangeRestrict s) = Finsupp.linearCombination ℂ aG s
    rw [hsub, hdst]
    convert hL i
  ext x
  obtain ⟨c, hc⟩ := x.property
  have hx : x = (Finsupp.linearCombination ℂ aF).rangeRestrict c :=
    Subtype.ext hc.symm
  subst x
  calc
    L ((Finsupp.linearCombination ℂ aF).rangeRestrict c) =
        (L.comp (Finsupp.linearCombination ℂ aF).rangeRestrict) c := rfl
    _ = Finsupp.linearCombination ℂ aG c := LinearMap.congr_fun hcomp c
    _ = canonicalMap aF aG hker
        ⟨Finsupp.linearCombination ℂ aF c, ⟨c, rfl⟩⟩ :=
      (canonicalMap_apply_image aF aG hker c).symm
theorem exists_realizes_iff_ker_le (aF : ι → V) (aG : ι → W) :
    (∃ P : V →ₗ[ℂ] W, Realizes aF aG P) ↔
      LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ aG) := by
  constructor
  · rintro ⟨P, hP⟩
    exact realizes_ker_le aF aG P hP
  · intro hker
    obtain ⟨P, hP⟩ := (canonicalMap aF aG hker).exists_extend
    refine ⟨P, fun i ↦ ?_⟩
    have hi := LinearMap.congr_fun hP
      ⟨aF i, ⟨Finsupp.single i 1, by simp⟩⟩
    simpa [canonicalMap_apply_coefficient] using hi
theorem realizes_sub_mem_ker (aF : ι → V) (aG : ι → W) (P Q : V →ₗ[ℂ] W)
    (hP : Realizes aF aG P) (hQ : Realizes aF aG Q) :
    LinearMap.range (Finsupp.linearCombination ℂ aF) ≤ LinearMap.ker (P - Q) := by
  rw [Finsupp.range_linearCombination, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  simp [LinearMap.mem_ker, hP i, hQ i]
theorem realizes_of_sub_mem_ker (aF : ι → V) (aG : ι → W) (P Q : V →ₗ[ℂ] W)
    (hP : Realizes aF aG P)
    (hPQ : LinearMap.range (Finsupp.linearCombination ℂ aF) ≤ LinearMap.ker (Q - P)) :
    Realizes aF aG Q := by
  intro i
  have hai : aF i ∈ LinearMap.range (Finsupp.linearCombination ℂ aF) := by
    refine ⟨Finsupp.single i 1, ?_⟩
    simp
  have hi := hPQ hai
  exact sub_eq_zero.mp (by simpa [LinearMap.mem_ker, hP i] using hi)
/-- Linear maps vanishing on a subspace.  This is the translation space for ambient extensions
of a fixed map on that subspace. -/
def vanishingMaps (U : Submodule ℂ V) : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := {D | U ≤ LinearMap.ker D}
  zero_mem' := by simp
  add_mem' := by
    intro D E hD hE x hx
    simp [LinearMap.mem_ker, LinearMap.mem_ker.mp (hD hx), LinearMap.mem_ker.mp (hE hx)]
  smul_mem' := by
    intro c D hD x hx
    simp [LinearMap.mem_ker, LinearMap.mem_ker.mp (hD hx)]
/-- Maps out of the observable quotient are exactly ambient maps vanishing on the observed
subspace.  This identifies the affine direction of extensions with `Hom(V/U, W)`. -/
def quotientDirectionEquiv (U : Submodule ℂ V) :
    ((V ⧸ U) →ₗ[ℂ] W) ≃ₗ[ℂ] vanishingMaps (W := W) U where
  toFun L := ⟨L.comp U.mkQ, by
    intro x hx
    rw [LinearMap.mem_ker]
    change L (U.mkQ x) = 0
    rw [show U.mkQ x = 0 from (QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]⟩
  invFun D := U.liftQ D.val D.property
  left_inv L := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    rfl
  right_inv D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  map_add' L M := by
    apply Subtype.ext
    rfl
  map_smul' c L := by
    apply Subtype.ext
    rfl
/-- Once one realization is fixed, every other realization is exactly its translate by a map
vanishing on the finite coefficient span. -/
theorem realizes_iff_sub_mem_vanishingMaps (aF : ι → V) (aG : ι → W)
    (P Q : V →ₗ[ℂ] W) (hP : Realizes aF aG P) :
    Realizes aF aG Q ↔
      Q - P ∈ vanishingMaps (LinearMap.range (Finsupp.linearCombination ℂ aF)) := by
  constructor
  · intro hQ
    exact realizes_sub_mem_ker aF aG Q P hQ hP
  · intro hQP
    exact realizes_of_sub_mem_ker aF aG P Q hP hQP
theorem realizes_unique_of_coefficientSpace_eq_top (aF : ι → V) (aG : ι → W)
    (hspan : LinearMap.range (Finsupp.linearCombination ℂ aF) = ⊤) (P Q : V →ₗ[ℂ] W)
    (hP : Realizes aF aG P) (hQ : Realizes aF aG Q) : P = Q := by
  apply sub_eq_zero.mp
  rw [← LinearMap.ker_eq_top]
  simpa [hspan] using realizes_sub_mem_ker aF aG P Q hP hQ
/-- Over a nonzero target, an existing ambient realization is unique exactly when the source
coefficient vectors span the whole ambient source. -/
theorem realizes_unique_iff_coefficientSpace_eq_top [Nontrivial W]
    (aF : ι → V) (aG : ι → W)
    (hker : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ aG)) :
    (∀ P Q : V →ₗ[ℂ] W, Realizes aF aG P → Realizes aF aG Q → P = Q) ↔
      LinearMap.range (Finsupp.linearCombination ℂ aF) = ⊤ := by
  constructor
  · intro hunique
    by_contra htop
    have hproper : LinearMap.range (Finsupp.linearCombination ℂ aF) < ⊤ :=
      lt_top_iff_ne_top.mpr htop
    obtain ⟨v, hv⟩ := exists_mem_notMem_of_lt hproper
    obtain ⟨w : W, hw⟩ := exists_ne (0 : W)
    let C := canonicalMap aF aG hker
    obtain ⟨P, hPsub, hPv⟩ := C.exists_extend_of_notMem hv.2 0
    obtain ⟨Q, hQsub, hQv⟩ := C.exists_extend_of_notMem hv.2 w
    have hPreal : Realizes aF aG P := by
      intro i
      have hi := LinearMap.congr_fun hPsub
        ⟨aF i, ⟨Finsupp.single i 1, by simp⟩⟩
      simpa [C, canonicalMap_apply_coefficient] using hi
    have hQreal : Realizes aF aG Q := by
      intro i
      have hi := LinearMap.congr_fun hQsub
        ⟨aF i, ⟨Finsupp.single i 1, by simp⟩⟩
      simpa [C, canonicalMap_apply_coefficient] using hi
    have := congrArg (fun L : V →ₗ[ℂ] W ↦ L v) (hunique P Q hPreal hQreal)
    exact hw (hPv.symm.trans (this.trans hQv) |>.symm)
  · intro hspan P Q hP hQ
    exact realizes_unique_of_coefficientSpace_eq_top aF aG hspan P Q hP hQ
/-- When both coefficient families span their ambient spaces, equality of their finite relation
kernels is exactly the existence of an invertible realizing map. -/
theorem exists_linearEquiv_realizes_iff
    (aF : ι → V) (aG : ι → W)
    (hFspan : LinearMap.range (Finsupp.linearCombination ℂ aF) = ⊤)
    (hGspan : LinearMap.range (Finsupp.linearCombination ℂ aG) = ⊤) :
    (∃ P : V ≃ₗ[ℂ] W, Realizes aF aG P) ↔
      LinearMap.ker (Finsupp.linearCombination ℂ aF) =
        LinearMap.ker (Finsupp.linearCombination ℂ aG) := by
  constructor
  · rintro ⟨P, hP⟩
    apply le_antisymm
    · exact realizes_ker_le aF aG P.toLinearMap hP
    · intro c hc
      rw [LinearMap.mem_ker]
      apply P.injective
      have hcomp := (realizes_iff_comp_linearCombination aF aG P.toLinearMap).mp hP
      calc
        P (Finsupp.linearCombination ℂ aF c) =
            (P.toLinearMap.comp (Finsupp.linearCombination ℂ aF)) c := rfl
        _ = Finsupp.linearCombination ℂ aG c := LinearMap.congr_fun hcomp c
        _ = 0 := LinearMap.mem_ker.mp hc
        _ = P 0 := (map_zero P).symm
  · intro hker
    have hle : LinearMap.ker (Finsupp.linearCombination ℂ aF) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ aG) := hker.le
    obtain ⟨P, hP⟩ := (exists_realizes_iff_ker_le aF aG).mpr hle
    have hsF : Surjective (Finsupp.linearCombination ℂ aF) := LinearMap.range_eq_top.mp hFspan
    have hsG : Surjective (Finsupp.linearCombination ℂ aG) := LinearMap.range_eq_top.mp hGspan
    have hcomp : P.comp (Finsupp.linearCombination ℂ aF) = Finsupp.linearCombination ℂ aG :=
      (realizes_iff_comp_linearCombination aF aG P).mp hP
    have hPinj : Function.Injective P := by
      intro x y hxy
      obtain ⟨cx, rfl⟩ := hsF x
      obtain ⟨cy, rfl⟩ := hsF y
      have hcG : cx - cy ∈ LinearMap.ker (Finsupp.linearCombination ℂ aG) := by
        apply LinearMap.mem_ker.mpr
        calc
          Finsupp.linearCombination ℂ aG (cx - cy) =
              P (Finsupp.linearCombination ℂ aF (cx - cy)) :=
            (LinearMap.congr_fun hcomp (cx - cy)).symm
          _ = P (Finsupp.linearCombination ℂ aF cx) -
              P (Finsupp.linearCombination ℂ aF cy) := by rw [map_sub, map_sub]
          _ = 0 := sub_eq_zero.mpr hxy
      have hcF : cx - cy ∈ LinearMap.ker (Finsupp.linearCombination ℂ aF) := by
        rwa [hker]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact LinearMap.mem_ker.mp hcF
    have hPsurj : Function.Surjective P := by
      intro y
      obtain ⟨c, rfl⟩ := hsG y
      exact ⟨Finsupp.linearCombination ℂ aF c, LinearMap.congr_fun hcomp c⟩
    exact ⟨LinearEquiv.ofBijective P ⟨hPinj, hPsurj⟩, hP⟩
end FiniteRelations
section ValueSpan
variable {ι X V : Type*}
variable [AddCommGroup V] [Module ℂ V]
/-- The actual value span of a vector-valued function. -/
def valueSpace (F : X → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range F)
theorem value_mem_valueSpace (F : X → V) (x : X) : F x ∈ valueSpace F :=
  Submodule.subset_span ⟨x, rfl⟩
/-- Scalar linear-functional separation identifies the finite coefficient span with the actual
value span.  The two hypotheses are exactly the two analytic directions: coefficients of the zero
scalar function vanish, and vanishing finite coefficients force the scalar function to vanish. -/
theorem coefficientSpace_eq_valueSpace_of_dual_separation
    (a : ι → V) (F : X → V)
    (hcoeff : ∀ φ : Module.Dual ℂ V,
      (∀ x, φ (F x) = 0) → ∀ i, φ (a i) = 0)
    (hvalues : ∀ φ : Module.Dual ℂ V,
      (∀ i, φ (a i) = 0) → ∀ x, φ (F x) = 0) :
    LinearMap.range (Finsupp.linearCombination ℂ a) = valueSpace F := by
  apply le_antisymm
  · intro v hv
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hφF : ∀ x, φ (F x) = 0 := fun x ↦
      (Submodule.mem_dualAnnihilator φ).mp hφ (F x) (value_mem_valueSpace F x)
    have hφa := hcoeff φ hφF
    rw [Finsupp.range_linearCombination] at hv
    rw [← LinearMap.mem_ker]
    exact (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hφa i))) hv
  · intro v hv
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hφa : ∀ i, φ (a i) = 0 := fun i ↦
      (Submodule.mem_dualAnnihilator φ).mp hφ (a i) ⟨Finsupp.single i 1, by simp⟩
    have hφF := hvalues φ hφa
    rw [valueSpace] at hv
    rw [← LinearMap.mem_ker]
    exact (Submodule.span_le.mpr (by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hφF x))) hv
end ValueSpan
section NativeComponents
open _root_.UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups _root_.ModularForm
variable {V W : Type*}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- Componentwise vector-valued weight-`k` transformation law on the actual representation
domain `Γ`.  Scalar invariance is obtained only after restricting to a subgroup on which the
representation action is trivial. -/
def SlashAutomorphicOn (Γ : Subgroup SL(2, ℤ)) (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (k : ℤ)
    (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ (γ : SL(2, ℤ)), γ ∈ Γ → ∀ φ : Module.Dual ℂ V,
    SlashAction.map k γ (fun τ ↦ φ (F τ)) = fun τ ↦ φ (ρ γ (F τ))
/-- The original full-`SL₂(ℤ)` specialization of `SlashAutomorphicOn`. -/
def SlashAutomorphic (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (k : ℤ)
    (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ (γ : SL(2, ℤ)) (φ : Module.Dual ℂ V),
    SlashAction.map k γ (fun τ ↦ φ (F τ)) = fun τ ↦ φ (ρ γ (F τ))
/-- Restrict a full `SL₂(ℤ)` automorphy law to any representation domain. -/
theorem SlashAutomorphic.on {ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V} {k : ℤ}
    {F : _root_.UpperHalfPlane → V} (Γ : Subgroup SL(2, ℤ))
    (hF : SlashAutomorphic ρ k F) : SlashAutomorphicOn Γ ρ k F :=
  fun γ _ φ ↦ hF γ φ
/-- Holomorphy of every scalar component of a vector-valued function. -/
def ComponentwiseMDiff (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ φ : Module.Dual ℂ V, MDiff (fun τ ↦ φ (F τ))
/-- The all-cusp exponential-growth condition, stated for every scalar component. -/
def ComponentwiseExpGrowth (k : ℤ) (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ (φ : Module.Dual ℂ V) (g : SL(2, ℤ)), ∃ C : ℝ,
    SlashAction.map k g (fun τ ↦ φ (F τ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im)
theorem SlashAutomorphic.map (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V)
    (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W) (k : ℤ)
    (F : _root_.UpperHalfPlane → V) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphic ρ k F)
    (hP : ∀ γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P) :
    SlashAutomorphic σ k (fun τ ↦ P (F τ)) := by
  intro γ φ
  calc
    SlashAction.map k γ (fun τ ↦ φ (P (F τ))) =
        fun τ ↦ (φ.comp P) (ρ γ (F τ)) := hF γ (φ.comp P)
    _ = fun τ ↦ φ (σ γ (P (F τ))) := by
      funext τ
      exact congrArg φ (LinearMap.congr_fun (hP γ) (F τ))
theorem ComponentwiseMDiff.map (F : _root_.UpperHalfPlane → V) (P : V →ₗ[ℂ] W)
    (hF : ComponentwiseMDiff F) : ComponentwiseMDiff (fun τ ↦ P (F τ)) :=
  fun φ ↦ hF (φ.comp P)
theorem ComponentwiseExpGrowth.map (k : ℤ) (F : _root_.UpperHalfPlane → V)
    (P : V →ₗ[ℂ] W) (hF : ComponentwiseExpGrowth k F) :
    ComponentwiseExpGrowth k (fun τ ↦ P (F τ)) :=
  fun φ g ↦ hF (φ.comp P) g
/-- An independently supplied congruence kernel turns each actual scalar component into a native
weak form.  In particular, `IsWeakForm` is a conclusion here, not an extra assumption. -/
theorem component_isWeakForm_of_congruenceKernel {N : ℕ} {Γρ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (F : _root_.UpperHalfPlane → V)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hhol : ComponentwiseMDiff F)
    (hgrowth : ComponentwiseExpGrowth k F)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (φ : Module.Dual ℂ V) :
    IsWeakForm (CongruenceSubgroup.Gamma N) k (fun τ ↦ φ (F τ)) where
  mdifferentiable := hhol φ
  slash_eq γ hγ := by
    rw [hF γ (hΓρ hγ) φ, hker γ hγ]
    rfl
  exists_isBigO_exp g := hgrowth φ g
/-- On a subgroup contained in both representation kernels, every scalar component of `P F - G`
is a native weak form for an arbitrary rectangular `P`.  No ambient intertwining identity is used:
the two original automorphy laws become scalar laws separately on the common kernel. -/
theorem difference_component_isWeakForm_of_commonKernel {N : ℕ}
    {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (φ : Module.Dual ℂ W) :
    IsWeakForm (CongruenceSubgroup.Gamma N) k
      (fun τ ↦ φ (P (F τ) - G τ)) where
  mdifferentiable := by
    have heq : (fun τ ↦ φ (P (F τ) - G τ)) =
        (fun τ ↦ (φ.comp P) (F τ)) - fun τ ↦ φ (G τ) := by
      funext τ
      exact map_sub φ _ _
    rw [heq]
    exact (hFhol (φ.comp P)).sub (hGhol φ)
  slash_eq γ hγ := by
    have heq : (fun τ ↦ φ (P (F τ) - G τ)) =
        (fun τ ↦ (φ.comp P) (F τ)) - fun τ ↦ φ (G τ) := by
      funext τ
      exact map_sub φ _ _
    rw [heq, SlashAction.sub_slash, hF γ (hΓρ hγ) (φ.comp P), hG γ (hΓσ hγ) φ,
      hρker γ hγ, hσker γ hγ]
    rfl
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := hFgrowth (φ.comp P) g
    obtain ⟨D, hD⟩ := hGgrowth φ g
    refine ⟨max C D, ?_⟩
    have heq : (fun τ ↦ φ (P (F τ) - G τ)) =
        (fun τ ↦ (φ.comp P) (F τ)) - fun τ ↦ φ (G τ) := by
      funext τ
      exact map_sub φ _ _
    rw [heq, SlashAction.sub_slash]
    exact (_root_.TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le
      (le_max_left C D) hC).sub
      (_root_.TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C D) hD)
/-- Fixed-power all-cusp boundedness constructs the actual modular form obtained by clearing a
weak form with `Δᵐ`.  In particular, the cleared modular form is an output, not a certificate
assumed by finite recognition. -/
theorem exists_cleared_modularForm_of_bounded {N m : ℕ} [NeZero N] {k : ℤ}
    (f : _root_.UpperHalfPlane → ℂ)
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f)
    (hbdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty
      ((f * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
      ⇑H = f * _root_.ModularForm.discriminant ^ m := by
  let : Finite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) :=
    Finite.of_equiv (SL(2, ZMod N)) (CongruenceSubgroup.quotientGammaEquiv N).toEquiv.symm
  let : (CongruenceSubgroup.Gamma N).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hΔ : IsWeakForm (CongruenceSubgroup.Gamma N) 12
      _root_.ModularForm.discriminant :=
    isWeakForm_discriminant.mono le_top
  apply exists_modularForm_coe_eq_iff.mpr
  refine ⟨?_, hbdd⟩
  convert hf.mul (hΔ.pow m) using 1
  ring
/-- Separate componentwise `Δᵐ`-clearing certificates for `P F` and `G` construct the required
all-cusp clearing certificate for their difference. -/
theorem difference_clearing_of_component_clearing {N m : ℕ} {k : ℤ}
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hPFclear : ∀ φ : Module.Dual ℂ W,
      ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
        ⇑H = (fun τ ↦ φ (P (F τ))) * _root_.ModularForm.discriminant ^ m)
    (hGclear : ∀ φ : Module.Dual ℂ W,
      ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
        ⇑H = (fun τ ↦ φ (G τ)) * _root_.ModularForm.discriminant ^ m) :
    ∀ φ : Module.Dual ℂ W,
      ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
        ⇑H = (fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m := by
  intro φ
  obtain ⟨HF, hHF⟩ := hPFclear φ
  obtain ⟨HG, hHG⟩ := hGclear φ
  refine ⟨HF - HG, ?_⟩
  rw [FunLike.coe_sub, hHF, hHG]
  funext τ
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [map_sub]
  ring
/-- Separate lower Laurent support bounds for `P F` and `G` imply the same bound for their
difference. Meromorphicity is derived from the two original kernel laws, not assumed for `P F-G`.
-/
theorem difference_pole_bound_of_component_bounds {N m : ℕ} [NeZero N]
    {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hPFpole : ∀ (φ : Module.Dual ℂ W) (r : ℤ), r < -((m * N : ℕ) : ℤ) →
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ φ (P (F τ))).coeff r = 0)
    (hGpole : ∀ (φ : Module.Dual ℂ W) (r : ℤ), r < -((m * N : ℕ) : ℤ) →
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ φ (G τ)).coeff r = 0) :
    ∀ (φ : Module.Dual ℂ W) (r : ℤ), r < -((m * N : ℕ) : ℤ) →
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ φ (P (F τ) - G τ)).coeff r = 0 := by
  intro φ r hr
  have hPFweak := component_isWeakForm_of_congruenceKernel ρ F
    hF hFhol hFgrowth hΓρ hρker (φ.comp P)
  have hGweak := component_isWeakForm_of_congruenceKernel σ G
    hG hGhol hGgrowth hΓσ hσker φ
  have hfun : (fun τ ↦ φ (P (F τ) - G τ)) =
      (fun τ ↦ (φ.comp P) (F τ)) - fun τ ↦ φ (G τ) := by
    funext τ
    exact map_sub φ _ _
  rw [hfun, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_sub
    hPFweak.meromorphicAt_cuspFunction_level hGweak.meromorphicAt_cuspFunction_level]
  change (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      (fun τ ↦ φ (P (F τ)))).coeff r -
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N (fun τ ↦ φ (G τ))).coeff r = 0
  rw [hPFpole φ r hr, hGpole φ r hr, sub_self]
/-- A supplied ambient intertwiner gives the same weak-form conclusion through the target
representation.  The common-kernel theorem above is the one used for arbitrary candidates. -/
theorem difference_component_isWeakForm {N : ℕ} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphic ρ k F) (hG : SlashAutomorphic σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hP : ∀ γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P)
    (hker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (φ : Module.Dual ℂ W) :
    IsWeakForm (CongruenceSubgroup.Gamma N) k
      (fun τ ↦ φ (P (F τ) - G τ)) := by
  have hPF := component_isWeakForm_of_congruenceKernel σ (fun τ ↦ P (F τ))
    (SlashAutomorphic.on ⊤ (SlashAutomorphic.map ρ σ k F P hF hP))
    (hFhol.map F P) (hFgrowth.map k F P) le_top hker φ
  have hGc := component_isWeakForm_of_congruenceKernel σ G
    (SlashAutomorphic.on ⊤ hG) hGhol hGgrowth le_top hker φ
  have heq : (fun τ ↦ φ (P (F τ) - G τ)) =
      (fun τ ↦ φ (P (F τ))) - fun τ ↦ φ (G τ) := by
    funext τ
    exact map_sub φ _ _
  rw [heq]
  exact hPF.sub hGc

end NativeComponents

section ScalarSturm
open _root_.UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups _root_.ModularForm

open Matrix.SpecialLinearGroup
open scoped MatrixGroups
/-- A finite vanishing window survives multiplication by a series with a prescribed lower
support bound.  This is the exact convolution step used when multiplication by `Δᵐ` shifts a
Laurent window beginning at `-mN` to an ordinary Sturm window beginning at zero. -/
theorem coeff_mul_eq_zero_of_window {x y : LaurentSeries ℂ} {s B n : ℤ}
    (hxlower : ∀ i ∈ x.support, -s ≤ i)
    (hxzero : ∀ i, -s ≤ i → i ≤ B - s → x.coeff i = 0)
    (hylower : ∀ j ∈ y.support, s ≤ j)
    (hnB : n ≤ B) :
    (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj, hijsum⟩ := Finset.mem_antidiagonal.mp hij
  have hilower := hxlower i hi
  have hjlower := hylower j hj
  have hiupper : i ≤ B - s := by omega
  rw [hxzero i hilower hiupper, zero_mul]
/-- At period `N`, the Laurent expansion of `Δᵐ` is supported in exponents at least `mN`.
This uses the native integral-period expansion of `Δ`, whose first term is `qᴺ`. -/
theorem discriminant_pow_laurent_support_lower {N m : ℕ} [NeZero N] :
    ∀ j ∈ (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      (_root_.ModularForm.discriminant ^ m)).support, (m * N : ℕ) ≤ j := by
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hperiod : Periodic (_root_.ModularForm.discriminant ∘
      _root_.UpperHalfPlane.ofComplex) (1 : ℝ) := by
    simpa only [CuspForm.coe_discriminant] using SlashInvariantFormClass.periodic_comp_ofComplex
      CuspForm.discriminant one_mem_strictPeriods_SL
  have hanalytic : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      _root_.ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using ModularFormClass.analyticAt_cuspFunction_zero
      CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hbaseOne : ∀ j ∈ (_root_.TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant).support, (1 : ℤ) ≤ j := by
    intro j hj
    rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanalytic] at hj
    have hj0 : 0 ≤ j := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.support_embDomain] at hj
      obtain ⟨i, _, rfl⟩ := hj
      simp
    by_contra hjOne; have hjzero : j = 0 := by omega
    subst j; apply hj
    calc
      ((HahnSeries.ofPowerSeries ℤ ℂ)
          (_root_.UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant)).coeff 0 =
          (_root_.UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff 0 :=
        HahnSeries.ofPowerSeries_apply_coeff _ 0
      _ = 0 := by
        simpa only [CuspForm.coe_discriminant] using
          CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
            one_mem_strictPeriods_SL
  have hbase : ∀ j ∈ (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      _root_.ModularForm.discriminant).support, (N : ℤ) ≤ j := by
    have hchange := _root_.TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul
      (f := _root_.ModularForm.discriminant) hperiod hanalytic.meromorphicAt d
    have hchangeN : _root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        _root_.ModularForm.discriminant = LaurentSeries.expand ℂ d
          (_root_.TauCeti.UpperHalfPlane.laurentQExpansion 1
            _root_.ModularForm.discriminant) := by
      simpa [d] using hchange
    intro j hj; rw [hchangeN, LaurentSeries.support_expand] at hj
    obtain ⟨i, hi, rfl⟩ := hj; have hiOne := hbaseOne i hi
    dsimp [d]
    calc
      (N : ℤ) = (N : ℤ) * 1 := by ring
      _ ≤ (N : ℤ) * i := mul_le_mul_of_nonneg_left hiOne (by positivity)
  have hmerN : MeromorphicAt
      (_root_.UpperHalfPlane.cuspFunction N _root_.ModularForm.discriminant) 0 := by
    simpa [d] using _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
      one_pos hperiod hanalytic.meromorphicAt d
  rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_pow hmerN]
  simpa [nsmul_eq_mul, mul_comm] using HahnSeries.nsmul_le_of_mem_support_pow hbase m
/-- At strict period `N`, the Laurent expansion of `Δᵐ` has exact order `mN`, not merely
support bounded below by `mN`. -/
theorem discriminant_pow_laurent_orderTop {N m : ℕ} [NeZero N] :
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      (_root_.ModularForm.discriminant ^ m)).orderTop =
        (((m : ℤ) * (N : ℤ) : ℤ) : WithTop ℤ) := by
  let Np : ℕ+ := ⟨N, NeZero.pos N⟩
  have hΔweak : IsWeakForm (CongruenceSubgroup.Gamma 1) 12
      _root_.ModularForm.discriminant :=
    isWeakForm_discriminant.mono le_top
  have hperiod : Periodic
      (_root_.ModularForm.discriminant ∘ _root_.UpperHalfPlane.ofComplex) (1 : ℝ) := by
    simpa using hΔweak.periodic_level
  have hmer : MeromorphicAt
      (_root_.UpperHalfPlane.cuspFunction (1 : ℝ) _root_.ModularForm.discriminant) 0 := by
    convert hΔweak.meromorphicAt_cuspFunction_level using 1
    norm_num
  have han : AnalyticAt ℂ
      (_root_.UpperHalfPlane.cuspFunction (1 : ℝ) _root_.ModularForm.discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hbase : (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      _root_.ModularForm.discriminant).orderTop = ((N : ℤ) : WithTop ℤ) := by
    rw [show (N : ℝ) = (Np : ℕ) * (1 : ℝ) by simp [Np],
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hperiod hmer Np,
      LaurentSeries.orderTop_expand,
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
      PowerSeries.orderTop_coe, _root_.ModularForm.discriminant_qExpansion_order]
    simp [Np]
  have hmerN : MeromorphicAt
      (_root_.UpperHalfPlane.cuspFunction N _root_.ModularForm.discriminant) 0 := by
    simpa [Np] using _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
      one_pos hperiod hmer Np
  rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_pow hmerN,
    HahnSeries.orderTop_pow, hbase]
  norm_cast
/-- A native modular form on `Γ(N)` vanishes when all coefficients through its exact finite-index
Sturm bound vanish. -/
theorem modularForm_eq_zero_of_coeff_zero_to_sturm {N : ℕ} [NeZero N] {K : ℤ}
    (H : ModularForm (CongruenceSubgroup.Gamma N) K)
    (hcoeff : ∀ i ≤ (K * (CongruenceSubgroup.Gamma N).index).toNat / 12,
      (_root_.UpperHalfPlane.qExpansion
        ((CongruenceSubgroup.Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty
        H).coeff i = 0) :
    H = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z H
  let B := (K * (CongruenceSubgroup.Gamma N).index).toNat / 12
  have hle : (↑(B + 1) : ℕ∞) ≤
      (_root_.UpperHalfPlane.qExpansion
        ((CongruenceSubgroup.Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty
        H).order :=
    PowerSeries.nat_le_order _ _ fun i hi ↦ hcoeff i (by
      simpa [B] using Nat.lt_succ_iff.mp hi)
  have hlt : (↑B : ℕ∞) < ↑(B + 1) := by
    exact_mod_cast (Nat.lt_succ_self B)
  exact hlt.trans_le hle
/-- If multiplying an actual scalar function by `Δᵐ` gives a native modular form and its Sturm
window vanishes, then the original function vanishes. Cancellation uses that `Δ` has no zeros. -/
theorem scalar_eq_zero_of_cleared_sturm {N m : ℕ} [NeZero N] {k : ℤ}
    (f : _root_.UpperHalfPlane → ℂ)
    (H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m))
    (hH : ⇑H = f * _root_.ModularForm.discriminant ^ m)
    (hcoeff : ∀ i ≤ ((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12,
      (_root_.UpperHalfPlane.qExpansion
        ((CongruenceSubgroup.Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty
        H).coeff i = 0) :
    f = 0 := by
  have hzero := modularForm_eq_zero_of_coeff_zero_to_sturm H hcoeff
  funext τ
  have hprod : f τ * _root_.ModularForm.discriminant τ ^ m = 0 := by
    calc
      f τ * _root_.ModularForm.discriminant τ ^ m = H τ := (congrFun hH τ).symm
      _ = 0 := by rw [hzero]; rfl
  exact (mul_eq_zero.mp hprod).resolve_right
    (pow_ne_zero m (_root_.ModularForm.discriminant_ne_zero τ))
/-- The raw Laurent window `-mN ≤ r ≤ B - mN` forces a weak form on `Γ(N)` to vanish once its
product with `Δᵐ` is modular. The exact order `mN` derives the entire lower Laurent tail. -/
theorem scalar_eq_zero_of_laurent_window {N m : ℕ} [NeZero N] {k : ℤ}
    (f : _root_.UpperHalfPlane → ℂ)
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f)
    (H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m))
    (hH : ⇑H = f * _root_.ModularForm.discriminant ^ m)
    (hwindow : ∀ r,
      -((m * N : ℕ) : ℤ) ≤ r →
      r ≤ ((((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12 : ℕ) : ℤ) -
        ((m * N : ℕ) : ℤ) →
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N f).coeff r = 0) :
    f = 0 := by
  let B := ((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12
  have hfmer := hf.meromorphicAt_cuspFunction_level
  have hΔweak : IsWeakForm (CongruenceSubgroup.Gamma N) 12 _root_.ModularForm.discriminant :=
    isWeakForm_discriminant.mono (le_top : CongruenceSubgroup.Gamma N ≤ ⊤)
  have hΔmer := hΔweak.meromorphicAt_cuspFunction_level
  have hHan : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction N H) 0 := by
    simpa only [CongruenceSubgroup.strictLevel_Gamma, SlashAction.slash_one] using
      ModularFormClass.analyticAt_cuspFunction_slash H 1
  have hLaurentH : _root_.TauCeti.UpperHalfPlane.laurentQExpansion N H =
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion N f *
        _root_.TauCeti.UpperHalfPlane.laurentQExpansion N
          (_root_.ModularForm.discriminant ^ m) := by
    calc
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion N H =
          _root_.TauCeti.UpperHalfPlane.laurentQExpansion N
            (f * _root_.ModularForm.discriminant ^ m) :=
        congrArg (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N) hH
      _ = _ := _root_.TauCeti.UpperHalfPlane.laurentQExpansion_mul hfmer
        (_root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m)
  have hnonneg : 0 ≤ (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N H).orderTop :=
    (_root_.TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      (ModularFormClass.isWeakForm H).meromorphicAt_cuspFunction_level).mp hHan
  have hforder : (((-((m : ℤ) * (N : ℤ))) : ℤ) : WithTop ℤ) ≤
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N f).orderTop := by
    rw [hLaurentH, HahnSeries.orderTop_mul,
      discriminant_pow_laurent_orderTop (N := N) (m := m)] at hnonneg
    cases hfOrder : (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N f).orderTop
        using WithTop.recTopCoe with
    | top => exact le_top
    | coe a => rw [hfOrder] at hnonneg; norm_cast at hnonneg ⊢; omega
  have hxlower : ∀ r ∈ (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N f).support,
      -((m * N : ℕ) : ℤ) ≤ r := by
    intro r hr; by_contra hrbelow
    exact hr (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by push_cast at *; omega)).trans_le hforder))
  apply scalar_eq_zero_of_cleared_sturm f H hH
  intro i hi
  have hcoeffLaurent :
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N H).coeff (i : ℤ) = 0 := by
    rw [hLaurentH]
    apply coeff_mul_eq_zero_of_window (s := ((m * N : ℕ) : ℤ)) (B := (B : ℤ)) hxlower
    · intro r hrlo hrhi; exact hwindow r hrlo (by simpa [B] using hrhi)
    · simpa only [Nat.cast_mul] using
        (discriminant_pow_laurent_support_lower (N := N) (m := m))
    · exact_mod_cast hi
  have hcoeffN : (_root_.UpperHalfPlane.qExpansion N H).coeff i = 0 := by
    simpa [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hHan] using hcoeffLaurent
  simpa only [CongruenceSubgroup.strictWidthInfty_Gamma] using hcoeffN
/-- The native finite Laurent-coefficient condition for a rectangular candidate matrix. Its
strict-period-`N` window is shifted by exactly `mN` after multiplication by `Δᵐ`. -/
def FiniteLaurentAgreement {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (N m : ℕ) (k : ℤ) (F : _root_.UpperHalfPlane → V)
    (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W) : Prop :=
  ∀ (φ : Module.Dual ℂ W) (r : ℤ),
    -((m * N : ℕ) : ℤ) ≤ r →
    r ≤ ((((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12 : ℕ) : ℤ) -
      ((m * N : ℕ) : ℤ) →
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      fun τ ↦ φ (P (F τ) - G τ)).coeff r = 0
/-- The exact finite interval of Laurent exponents used by recognition at level `N`, clearing
power `m`, and weight `k`. -/
def RecognitionWindow (N m : ℕ) (k : ℤ) :=
  {r : ℤ // -((m * N : ℕ) : ℤ) ≤ r ∧
    r ≤ ((((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12 : ℕ) : ℤ) -
      ((m * N : ℕ) : ℤ)}
/-- The integer exponent represented by an element of the finite recognition window. -/
def recognitionExponent {N m : ℕ} {k : ℤ} (r : RecognitionWindow N m k) : ℤ := r.val
/-- Transport shifted diagonal-cusp coefficients to the common kernel-width exponent `ℓ`. Only
`ℓ ≡ uⱼ (mod t)` is supported in coordinate `j`, with integer lift `n = (ℓ-uⱼ)/t`. -/
def shiftedCoefficientVector {d : ℕ} (t : ℕ) (u : Fin d → ℤ)
    (b : Fin d → ℤ → ℂ) (ell : ℤ) : Fin d → ℂ :=
  fun j ↦ if (t : ℤ) ∣ ell - u j then b j ((ell - u j) / (t : ℤ)) else 0
/-- Multiplying a periodic gauge by the residue monomial and enlarging its period gives the exact
shifted Laurent series, making coefficient transport a conclusion rather than a hypothesis. -/
theorem laurentQExpansion_qParam_zpow_mul_periodicGauge
    (w t : ℕ+) (u : ℤ) (g : _root_.UpperHalfPlane → ℂ)
    (hper : Periodic (g ∘ _root_.UpperHalfPlane.ofComplex) (w : ℝ))
    (hmer : MeromorphicAt (_root_.UpperHalfPlane.cuspFunction (w : ℝ) g) 0) :
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion
        (((t : ℕ) : ℝ) * ((w : ℕ) : ℝ))
        (fun τ ↦ Function.Periodic.qParam
          (((t : ℕ) : ℝ) * ((w : ℕ) : ℝ)) τ ^ u * g τ) =
      HahnSeries.single u 1 * LaurentSeries.expand ℂ t
        (_root_.TauCeti.UpperHalfPlane.laurentQExpansion (w : ℝ) g) := by
  have htw : 0 < (t : ℕ) * ((w : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast t.pos) (by exact_mod_cast w.pos)
  have hq := _root_.TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam
    ((t : ℕ) * ((w : ℕ) : ℝ))
  have hg' := _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
    (by exact_mod_cast w.pos) hper hmer t
  change _root_.TauCeti.UpperHalfPlane.laurentQExpansion
      ((t : ℕ) * ((w : ℕ) : ℝ))
      (((fun τ : _root_.UpperHalfPlane ↦ Function.Periodic.qParam
        ((t : ℕ) * ((w : ℕ) : ℝ)) τ) ^ u) * g) = _
  rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (_root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq.meromorphicAt u) hg',
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    _root_.TauCeti.UpperHalfPlane.qExpansion_qParam htw,
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer,
    HahnSeries.ofPowerSeries_X]
  exact congrArg (fun x : LaurentSeries ℂ ↦
    x * LaurentSeries.expand ℂ t
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion (w : ℝ) g))
      (RatFunc.single_zpow (F := ℂ) u).symm

@[simp] theorem shiftedCoefficientVector_apply_of_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : (t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = b j ((ell - u j) / (t : ℤ)) := by
  simp [shiftedCoefficientVector, hdiv]

@[simp] theorem shiftedCoefficientVector_apply_of_not_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : ¬(t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = 0 := by
  simp [shiftedCoefficientVector, hdiv]
/-- The supported common-width exponent `ℓ=t n+uⱼ` recovers the original shifted coefficient
with no truncation of negative `n`. -/
theorem shiftedCoefficientVector_apply_integerLift {d : ℕ} {t : ℕ}
    (ht : t ≠ 0) (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (n : ℤ) (j : Fin d) :
    shiftedCoefficientVector t u b ((t : ℤ) * n + u j) j = b j n := by
  simp [shiftedCoefficientVector, ht]
/-- Diagonal cusp data expressed at a common principal-congruence width.  The proof field
records the required factorization `N = t w`; `residue` is the integral common-width residue
`uⱼ = t rⱼ`, rather than an incorrectly integralized fractional exponent `rⱼ`. -/
structure DiagonalCuspLift (N d : ℕ) where
  /-- The cusp width before transport to the common principal-congruence width. -/
  width : ℕ
  width_pos : 0 < width
  /-- The factor by which cusp exponents are transported to the common width. -/
  factor : ℕ
  factor_pos : 0 < factor
  commonWidth : N = factor * width
  /-- The integral residue of each component after transport to the common width `N`. -/
  residue : Fin d → ℤ
/-- Remove the actual fractional translation character from one diagonal coordinate. -/
def diagonalCharacterGauge {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N : ℕ} (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (S : DiagonalCuspLift N d)
    (shift : Fin d → ℝ) (F : _root_.UpperHalfPlane → V)
    (j : Fin d) (τ : _root_.UpperHalfPlane) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (shift j / (S.width : ℝ)) * (τ : ℂ)) *
    C (F τ) j

/-- Actual diagonal translation data.  It records the original fractional character and its
integral common-width residue, rather than assuming a transported Laurent coefficient family. -/
structure DiagonalPeriodicGauge {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N : ℕ} (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (S : DiagonalCuspLift N d)
    (F : _root_.UpperHalfPlane → V) where
  /-- The fractional translation exponent in each diagonal coordinate. -/
  shift : Fin d → ℝ
  residue_spec : ∀ j, (S.factor : ℝ) * shift j = S.residue j
  translate : ∀ j τ, C (F ((S.width : ℝ) +ᵥ τ)) j =
    Complex.exp (2 * Real.pi * Complex.I * shift j) * C (F τ) j
  gauge_meromorphic : ∀ j, MeromorphicAt
    (_root_.UpperHalfPlane.cuspFunction S.width
      (diagonalCharacterGauge C S shift F j)) 0

/-- The character gauge is genuinely periodic at the original cusp width. -/
theorem DiagonalPeriodicGauge.gauge_periodic
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N : ℕ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) (j : Fin d) :
    Periodic (diagonalCharacterGauge C S D.shift F j ∘
      _root_.UpperHalfPlane.ofComplex) (S.width : ℝ) := by
  have hw : (S.width : ℂ) ≠ 0 := by exact_mod_cast S.width_pos.ne'
  apply _root_.UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [diagonalCharacterGauge, diagonalCharacterGauge, _root_.UpperHalfPlane.coe_vadd,
    D.translate, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast [div_eq_mul_inv]
  field_simp [hw]
  ring_nf

/-- Period enlargement turns the actual diagonal gauge into the exact residue-class Laurent
series at common width `N`. -/
theorem DiagonalPeriodicGauge.laurentQExpansion_coordinate
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N : ℕ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) (j : Fin d) :
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion N (fun τ ↦ C (F τ) j) =
      HahnSeries.single (S.residue j) 1 *
        LaurentSeries.expand ℂ ⟨S.factor, S.factor_pos⟩
          (_root_.TauCeti.UpperHalfPlane.laurentQExpansion S.width
            (diagonalCharacterGauge C S D.shift F j)) := by
  let w : ℕ+ := ⟨S.width, S.width_pos⟩
  let t : ℕ+ := ⟨S.factor, S.factor_pos⟩
  have hfun : (fun τ ↦ C (F τ) j) = fun τ : _root_.UpperHalfPlane ↦
      Function.Periodic.qParam N τ ^ S.residue j *
        diagonalCharacterGauge C S D.shift F j τ := by
    funext τ
    rw [Function.Periodic.qParam, diagonalCharacterGauge, ← Complex.exp_intCast_mul,
      ← mul_assoc, ← Complex.exp_add]
    have hN : ((N : ℝ) : ℂ) = ((S.factor : ℝ) : ℂ) * ((S.width : ℝ) : ℂ) := by
      exact_mod_cast S.commonWidth
    have hu : (S.residue j : ℂ) = (S.factor : ℂ) * (D.shift j : ℂ) := by
      exact_mod_cast (D.residue_spec j).symm
    rw [hN, hu]
    field_simp [S.factor_pos.ne', S.width_pos.ne']
    push_cast
    ring_nf
    simp
  rw [hfun]
  have hNreal : (N : ℝ) = (S.factor : ℝ) * (S.width : ℝ) := by
    exact_mod_cast S.commonWidth
  rw [hNreal]
  exact laurentQExpansion_qParam_zpow_mul_periodicGauge w t (S.residue j)
    (diagonalCharacterGauge C S D.shift F j) (D.gauge_periodic j)
      (D.gauge_meromorphic j)

/-- Transport diagonal-cusp coefficients with original exponent `n+rⱼ` to the common exponent
`ℓ=t n+uⱼ`, where `uⱼ=t rⱼ` and `N=t w` is certified by the cusp-lift data. -/
def diagonalCuspCoefficientVector {N d : ℕ} (S : DiagonalCuspLift N d)
    (b : Fin d → ℤ → ℂ) (ell : ℤ) : Fin d → ℂ :=
  shiftedCoefficientVector S.factor S.residue b ell

/-- At the supported exponent `ℓ=t n+uⱼ`, common-width transport recovers the complete
original coefficient, including negative `n`. -/
@[simp] theorem diagonalCuspCoefficientVector_apply_integerLift {N d : ℕ}
    (S : DiagonalCuspLift N d)
    (b : Fin d → ℤ → ℂ) (n : ℤ) (j : Fin d) :
    diagonalCuspCoefficientVector S b ((S.factor : ℤ) * n + S.residue j) j = b j n := by
  simpa [diagonalCuspCoefficientVector] using
    shiftedCoefficientVector_apply_integerLift S.factor_pos.ne' S.residue b n j

/-- Read certified common-width diagonal cusp data in an independently chosen basis. -/
def diagonalCuspCoefficientFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N m : ℕ} {k : ℤ} (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (S : DiagonalCuspLift N d)
    (b : Fin d → ℤ → ℂ) : RecognitionWindow N m k → V :=
  fun r ↦ C.symm (diagonalCuspCoefficientVector S b (recognitionExponent r))

/-- Read shifted coordinate data back in an independently chosen cusp basis. -/
def shiftedCoefficientFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N m : ℕ} {k : ℤ} (C : V ≃ₗ[ℂ] (Fin d → ℂ))
    (t : ℕ) (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) :
    RecognitionWindow N m k → V :=
  fun r ↦ C.symm (shiftedCoefficientVector t u b (recognitionExponent r))

/-- Realizing vector coefficient families is exactly the complete shifted-data transport test.
Different source and target dimensions, cusp bases, residues, and shifts are allowed; the linear
map may mix all supported source coordinates at a fixed common exponent. -/
theorem realizes_shiftedCoefficientFamily_iff
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d e N m : ℕ} {k : ℤ}
    (CF : V ≃ₗ[ℂ] (Fin d → ℂ)) (CG : W ≃ₗ[ℂ] (Fin e → ℂ))
    (tF tG : ℕ) (uF : Fin d → ℤ) (uG : Fin e → ℤ)
    (bF : Fin d → ℤ → ℂ) (bG : Fin e → ℤ → ℂ) (P : V →ₗ[ℂ] W) :
    Realizes (shiftedCoefficientFamily (N := N) (m := m) (k := k) CF tF uF bF)
      (shiftedCoefficientFamily (N := N) (m := m) (k := k) CG tG uG bG) P ↔
      ∀ r : RecognitionWindow N m k,
        CG (P (CF.symm (shiftedCoefficientVector tF uF bF (recognitionExponent r)))) =
          shiftedCoefficientVector tG uG bG (recognitionExponent r) := by
  constructor
  · intro h r
    simpa [shiftedCoefficientFamily] using congrArg CG (h r)
  · intro h r
    apply CG.injective
    simpa [shiftedCoefficientFamily] using h r

/-- A vector family is the native Laurent coefficient family of `F` on the recognition window
when every dual functional reads the corresponding scalar Laurent coefficient. -/
def IsLaurentCoefficientFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N m : ℕ) (k : ℤ) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V) : Prop :=
  ∀ (φ : Module.Dual ℂ V) (r : RecognitionWindow N m k),
    φ (a r) = (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      fun τ ↦ φ (F τ)).coeff (recognitionExponent r)

/-- Coordinate Laurent coefficients in a finite basis determine the native vector coefficient
family read by every dual functional. -/
theorem isLaurentCoefficientFamily_of_coordinates {V : Type*}
    [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V)
    (hmer : ∀ j, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      fun τ ↦ C (F τ) j) 0)
    (hcoord : ∀ j r, C (a r) j =
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ C (F τ) j).coeff (recognitionExponent r)) :
    IsLaurentCoefficientFamily N m k F a := by
  classical
  intro φ r
  let e : Fin d → V := fun j ↦ C.symm (Pi.single j 1)
  have decomp (x : V) : x = ∑ j, (C x j) • e j := by
    apply C.injective
    ext i
    simp [e, Pi.single_apply]
  let c : Fin d → ℂ := fun j ↦ φ (e j)
  let f : Fin d → _root_.UpperHalfPlane → ℂ := fun j τ ↦ c j * C (F τ) j
  have hfun : (fun τ ↦ φ (F τ)) = ∑ j, f j := by
    funext τ
    rw [decomp (F τ), map_sum]
    simp [f, c, smul_eq_mul, mul_comm]
  have hfmer (j : Fin d) :
      MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (f j)) 0 := by
    change MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      ((fun _ ↦ c j) * fun τ ↦ C (F τ) j)) 0
    exact
      _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (_root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (c j)) (hmer j)
  have hsumMer (s : Finset (Fin d)) :
      MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (∑ j ∈ s, f j)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
        change MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (fun _ ↦ 0)) 0
        exact _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0
    | @insert j s hj ih =>
        simpa [Finset.sum_insert hj] using
          _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add (hfmer j) ih
  have hsum (s : Finset (Fin d)) :
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion N (∑ j ∈ s, f j) =
        ∑ j ∈ s, c j • (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
          fun τ ↦ C (F τ) j) := by
    induction s using Finset.induction_on with
    | empty => simp [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_add
          (hfmer j) (hsumMer s)]
        rw [show f j = c j • (fun τ ↦ C (F τ) j) by
          funext τ; simp [f, smul_eq_mul],
          _root_.TauCeti.UpperHalfPlane.laurentQExpansion_smul (hmer j), ih]
  rw [decomp (a r), map_sum, hfun, hsum Finset.univ, HahnSeries.coeff_sum]
  simp only [map_smul, HahnSeries.coeff_smul, hcoord, c, smul_eq_mul, mul_comm]

/-- The coefficient family extracted from the actual periodic gauges. -/
def DiagonalPeriodicGauge.coefficientFamily
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) :
    RecognitionWindow N m k → V :=
  diagonalCuspCoefficientFamily C S fun j n ↦
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion S.width
      (diagonalCharacterGauge C S D.shift F j)).coeff n

/-- Actual periodic gauges and native width change derive the complete Laurent coefficient
family; no coefficient-transport equality is assumed. -/
theorem DiagonalPeriodicGauge.isLaurentCoefficientFamily
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F)
    (hmer : ∀ j, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      fun τ ↦ C (F τ) j) 0) :
    IsLaurentCoefficientFamily N m k F (D.coefficientFamily (m := m) (k := k)) := by
  apply isLaurentCoefficientFamily_of_coordinates C F _ hmer
  intro j r
  let t : ℕ+ := ⟨S.factor, S.factor_pos⟩
  have h := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff (recognitionExponent r))
    (D.laurentQExpansion_coordinate j)
  rw [HahnSeries.coeff_single_mul] at h
  simp only [one_mul] at h
  simp only [DiagonalPeriodicGauge.coefficientFamily, diagonalCuspCoefficientFamily,
    LinearEquiv.apply_symm_apply, diagonalCuspCoefficientVector, shiftedCoefficientVector]
  rw [h]
  change (if (t : ℤ) ∣ recognitionExponent r - S.residue j then
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion S.width
        (diagonalCharacterGauge C S D.shift F j)).coeff
          ((recognitionExponent r - S.residue j) / (t : ℤ)) else 0) = _
  by_cases hd : (t : ℤ) ∣ recognitionExponent r - S.residue j
  · rw [ite_eq_left hd]
    have hdiv : (t : ℤ) * ((recognitionExponent r - S.residue j) / (t : ℤ)) =
        recognitionExponent r - S.residue j := by
      simpa [mul_comm] using Int.ediv_mul_cancel hd
    conv_rhs => rw [← hdiv]
    exact (LaurentSeries.coeff_expand_mul (R := ℂ) t _ _).symm
  · rw [ite_eq_right hd]
    exact (LaurentSeries.coeff_expand_of_not_dvd (R := ℂ) t _ hd).symm

/-- Under the same pole and clearing bounds used for recognition, the finite native coefficient
vectors span exactly the values of the vector-valued modular function. -/
theorem coefficientSpace_eq_valueSpace_of_laurent_window {V : Type*}
    [AddCommGroup V] [Module ℂ V] {N m : ℕ} [NeZero N] {k : ℤ}
    {Γρ : Subgroup SL(2, ℤ)}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hFhol : ComponentwiseMDiff F)
    (hFgrowth : ComponentwiseExpGrowth k F)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hcoeff : IsLaurentCoefficientFamily N m k F a)
    (hbdd : ∀ (φ : Module.Dual ℂ V) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (F τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    LinearMap.range (Finsupp.linearCombination ℂ a) = valueSpace F := by
  apply coefficientSpace_eq_valueSpace_of_dual_separation
  · intro φ hφzero r
    rw [hcoeff φ r]
    have hzero : (fun τ ↦ φ (F τ)) = 0 := by
      funext τ
      exact hφzero τ
    rw [hzero, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    simp
  · intro φ hφcoeff
    have hweak := component_isWeakForm_of_congruenceKernel ρ F
      hF hFhol hFgrowth hΓρ hρker φ
    obtain ⟨H, hH⟩ := exists_cleared_modularForm_of_bounded
      (fun τ ↦ φ (F τ)) hweak (hbdd φ)
    have hzero := scalar_eq_zero_of_laurent_window (fun τ ↦ φ (F τ)) hweak H hH
      (fun r hrlo hrhi ↦ by
        let i : RecognitionWindow N m k := ⟨r, hrlo, hrhi⟩
        change (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
          fun τ ↦ φ (F τ)).coeff (recognitionExponent i) = 0
        rw [← hcoeff φ i]
        exact hφcoeff i)
    exact fun τ ↦ congrFun hzero τ

/-- **Finite coefficient matrix recognition.**  For an arbitrary rectangular linear map `P`,
the actual equality `P F = G` is equivalent to equality of the finite native Laurent window.
The weak-form law for every scalar difference is derived from the two original automorphy laws
on their common congruence kernel; no intertwining identity for `P` is assumed. -/
theorem matrix_eq_iff_finite_laurent_agreement {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔ FiniteLaurentAgreement N m k F G P := by
  constructor
  · intro heq φ r _ _
    have hzero : (fun τ ↦ φ (P (F τ) - G τ)) = 0 := by
      funext τ
      rw [congrFun heq τ]
      simp
    rw [hzero, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    simp
  · intro hagree
    funext τ
    apply sub_eq_zero.mp
    suffices hbot : P (F τ) - G τ ∈ (⊥ : Submodule ℂ W) by
      simpa only [Submodule.mem_bot] using hbot
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ _
    have hweak := difference_component_isWeakForm_of_commonKernel ρ σ F G P
      hF hG hFhol hGhol hFgrowth hGgrowth hΓρ hΓσ hρker hσker φ
    obtain ⟨H, hH⟩ := exists_cleared_modularForm_of_bounded
      (fun z ↦ φ (P (F z) - G z)) hweak (hbdd φ)
    have hzero := scalar_eq_zero_of_laurent_window
      (fun z ↦ φ (P (F z) - G z)) hweak H hH (hagree φ)
    simpa using congrFun hzero τ

/-- In terms of actual vector Laurent coefficient families, finite matrix recognition says
exactly that `P` realizes the paired finite families.  This is the bridge from the analytic
Sturm theorem to `Finsupp.linearCombination ℂ`, its relation kernel, and the canonical span map. -/
theorem matrix_eq_iff_realizes_laurent_coefficients {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (aF : RecognitionWindow N m k → V) (aG : RecognitionWindow N m k → W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hcoeffF : IsLaurentCoefficientFamily N m k F aF)
    (hcoeffG : IsLaurentCoefficientFamily N m k G aG)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔ Realizes aF aG P := by
  constructor
  · intro heq i
    apply sub_eq_zero.mp
    suffices hbot : P (aF i) - aG i ∈ (⊥ : Submodule ℂ W) by
      simpa only [Submodule.mem_bot] using hbot
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ _
    have hscalar : (fun τ ↦ (φ.comp P) (F τ)) = fun τ ↦ φ (G τ) := by
      funext τ
      exact congrArg φ (congrFun heq τ)
    have hseries := congrArg
      (fun s : LaurentSeries ℂ ↦ s.coeff (recognitionExponent i))
      (congrArg (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N) hscalar)
    calc
      φ (P (aF i) - aG i) = (φ.comp P) (aF i) - φ (aG i) := by simp
      _ = (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
            fun τ ↦ (φ.comp P) (F τ)).coeff (recognitionExponent i) -
          (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
            fun τ ↦ φ (G τ)).coeff (recognitionExponent i) := by rw [hcoeffF, hcoeffG]
      _ = 0 := sub_eq_zero.mpr hseries
  · intro hreal
    apply (matrix_eq_iff_finite_laurent_agreement ρ σ F G P hF hG hFhol hGhol
      hFgrowth hGgrowth hΓρ hΓσ hρker hσker hbdd).mpr
    intro φ r hrlo hrhi
    let i : RecognitionWindow N m k := ⟨r, hrlo, hrhi⟩
    have hFweak := component_isWeakForm_of_congruenceKernel ρ F
      hF hFhol hFgrowth hΓρ hρker (φ.comp P)
    have hGweak := component_isWeakForm_of_congruenceKernel σ G
      hG hGhol hGgrowth hΓσ hσker φ
    have hfun : (fun τ ↦ φ (P (F τ) - G τ)) =
        (fun τ ↦ (φ.comp P) (F τ)) - fun τ ↦ φ (G τ) := by
      funext τ
      exact map_sub φ _ _
    rw [hfun, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_sub
      hFweak.meromorphicAt_cuspFunction_level hGweak.meromorphicAt_cuspFunction_level]
    change (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        (fun τ ↦ (φ.comp P) (F τ))).coeff (recognitionExponent i) -
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        (fun τ ↦ φ (G τ))).coeff (recognitionExponent i) = 0
    rw [← hcoeffF (φ.comp P) i, ← hcoeffG φ i]
    change φ (P (aF i)) - φ (aG i) = 0
    exact sub_eq_zero.mpr (congrArg φ (hreal i))

/-- The complete shifted-data form of finite matrix recognition.  Source and target may use
different diagonal cusp bases, dimensions, lift factors, residues, and Laurent shifts.  The
right side permits arbitrary mixing by `P` at each common-kernel exponent; equivariance of `P`
is not an assumption. -/
theorem matrix_eq_iff_shifted_laurent_data {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d e N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (CF : V ≃ₗ[ℂ] (Fin d → ℂ)) (CG : W ≃ₗ[ℂ] (Fin e → ℂ))
    (SF : DiagonalCuspLift N d) (SG : DiagonalCuspLift N e)
    (DF : DiagonalPeriodicGauge CF SF F) (DG : DiagonalPeriodicGauge CG SG G)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔
      ∀ r : RecognitionWindow N m k,
        CG (P (DF.coefficientFamily r)) = CG (DG.coefficientFamily r) := by
  let coordF (j : Fin d) : Module.Dual ℂ V :=
    { toFun := fun v ↦ CF v j, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let coordG (j : Fin e) : Module.Dual ℂ W :=
    { toFun := fun v ↦ CG v j, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hcoeffF := DF.isLaurentCoefficientFamily (m := m) (k := k) fun j ↦
    (component_isWeakForm_of_congruenceKernel ρ F hF hFhol hFgrowth hΓρ hρker
      (coordF j)).meromorphicAt_cuspFunction_level
  have hcoeffG := DG.isLaurentCoefficientFamily (m := m) (k := k) fun j ↦
    (component_isWeakForm_of_congruenceKernel σ G hG hGhol hGgrowth hΓσ hσker
      (coordG j)).meromorphicAt_cuspFunction_level
  rw [matrix_eq_iff_realizes_laurent_coefficients ρ σ F G P _ _ hF hG hFhol hGhol
    hFgrowth hGgrowth hΓρ hΓσ hρker hσker hcoeffF hcoeffG hbdd]
  constructor
  · intro h r; exact congrArg CG (h r)
  · intro h r; exact CG.injective (h r)

/-- Certified common-width form of the original diagonal-cusp matrix test.  Each side supplies
its own cusp basis, dimension, strict width, factor `t` with `N=t w`, and shifts; the equality
tests the full vectors at every exponent in the native finite window. -/
theorem matrix_eq_iff_diagonal_cusp_data {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d e N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (CF : V ≃ₗ[ℂ] (Fin d → ℂ)) (CG : W ≃ₗ[ℂ] (Fin e → ℂ))
    (SF : DiagonalCuspLift N d) (SG : DiagonalCuspLift N e)
    (DF : DiagonalPeriodicGauge CF SF F) (DG : DiagonalPeriodicGauge CG SG G)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔ ∀ r : RecognitionWindow N m k,
      CG (P (DF.coefficientFamily r)) = CG (DG.coefficientFamily r) :=
  matrix_eq_iff_shifted_laurent_data ρ σ F G P CF CG SF SG DF DG hF hG hFhol hGhol
    hFgrowth hGgrowth hΓρ hΓσ hρker hσker hbdd

/-- An actual function identity forces representation intertwining on the value span generated
by `F`.  This is the precise conclusion in the deficient-span case. -/
theorem intertwines_on_valueSpace_of_matrix_eq {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) :
    ∀ (γ : SL(2, ℤ)), γ ∈ Γ → ∀ v : V,
      v ∈ valueSpace F → P (ρ γ v) = σ γ (P v) := by
  intro γ hγ v hv
  rw [valueSpace] at hv
  refine Submodule.span_induction (p := fun x _ ↦ P (ρ γ x) = σ γ (P x))
    ?_ ?_ ?_ ?_ hv
  · rintro x ⟨τ, rfl⟩
    apply sub_eq_zero.mp
    suffices hbot : P (ρ γ (F τ)) - σ γ (P (F τ)) ∈ (⊥ : Submodule ℂ W) by
      simpa only [Submodule.mem_bot] using hbot
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ _
    have hscalar : (fun z ↦ φ (P (F z))) = fun z ↦ φ (G z) := by
      funext z
      exact congrArg φ (congrFun heq z)
    have hslash := congrArg (SlashAction.map k γ) hscalar
    have hcomponent : (fun z ↦ (φ.comp P) (ρ γ (F z))) =
        fun z ↦ φ (σ γ (G z)) :=
      (hF γ hγ (φ.comp P)).symm.trans (hslash.trans (hG γ hγ φ))
    have hvalue := congrFun hcomponent τ
    rw [← congrFun heq τ] at hvalue
    rw [map_sub]
    change (φ.comp P) (ρ γ (F τ)) - φ (σ γ (P (F τ))) = 0
    exact sub_eq_zero.mpr hvalue
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro c x _ hx
    simp [map_smul, hx]

/-- Eigenvalue alignment is a consequence of the proved function map.  In particular, it is
not an input sparsity restriction on a candidate matrix: any nonzero image of an eigenvector in
the actual value span has the same source and target eigenvalue. -/
theorem eigenvalue_eq_of_matrix_eq {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (v : V)
    (hv : v ∈ valueSpace F) (lam mu : ℂ)
    (hρv : ρ γ v = lam • v) (hσPv : σ γ (P v) = mu • P v) (hPv : P v ≠ 0) :
    lam = mu := by
  have hinter := intertwines_on_valueSpace_of_matrix_eq ρ σ F G P hF hG heq γ hγ v hv
  have hsmul : lam • P v = mu • P v := by
    calc
      lam • P v = P (lam • v) := (map_smul P lam v).symm
      _ = P (ρ γ v) := congrArg P hρv.symm
      _ = σ γ (P v) := hinter
      _ = mu • P v := hσPv
  have hzero : (lam - mu) • P v = 0 := by
    rw [sub_smul, sub_eq_zero.mpr hsmul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hPv)

/-- Intertwining is a consequence of an actual matrix identity once the values of `F` span the
source.  In particular, it is not an input to finite coefficient recognition. -/
theorem intertwines_of_matrix_eq_of_valueSpace_eq_top {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (σ : SL(2, ℤ) →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) (hspan : valueSpace F = ⊤) :
    ∀ γ ∈ Γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P := by
  intro γ hγ
  apply LinearMap.ext_on_range (v := F)
  · simpa [valueSpace] using hspan
  · intro τ
    change P (ρ γ (F τ)) = σ γ (P (F τ))
    apply sub_eq_zero.mp
    suffices hbot : P (ρ γ (F τ)) - σ γ (P (F τ)) ∈ (⊥ : Submodule ℂ W) by
      simpa only [Submodule.mem_bot] using hbot
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ _
    have hscalar : (fun z ↦ φ (P (F z))) = fun z ↦ φ (G z) := by
      funext z
      exact congrArg φ (congrFun heq z)
    have hslash := congrArg (SlashAction.map k γ) hscalar
    have hcomponent : (fun z ↦ (φ.comp P) (ρ γ (F z))) =
        fun z ↦ φ (σ γ (G z)) :=
      (hF γ hγ (φ.comp P)).symm.trans (hslash.trans (hG γ hγ φ))
    have hvalue := congrFun hcomponent τ
    rw [← congrFun heq τ] at hvalue
    rw [map_sub]
    change (φ.comp P) (ρ γ (F τ)) - φ (σ γ (P (F τ))) = 0
    exact sub_eq_zero.mpr hvalue

/-- A nonzero intertwiner between one-dimensional complex representations forces exact equality
of the representations.  This uses only one-dimensional linearity, not a classification or
enumeration of characters. -/
theorem oneDimensional_representation_eq_of_intertwines {A : Type*} [Monoid A]
    (ρ σ : A →* ℂ ≃ₗ[ℂ] ℂ) (P : ℂ →ₗ[ℂ] ℂ) (hP : P ≠ 0)
    (hinter : ∀ γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P) :
    ρ = σ := by
  have hPone : P 1 ≠ 0 := by
    intro hP1
    apply hP
    apply LinearMap.ext
    intro z
    calc
      P z = P (z • (1 : ℂ)) := by simp
      _ = z • P 1 := map_smul P z 1
      _ = 0 := by rw [hP1, smul_zero]
      _ = (0 : ℂ →ₗ[ℂ] ℂ) z := rfl
  apply MonoidHom.ext
  intro γ
  have hone : ρ γ 1 = σ γ 1 := by
    have h := LinearMap.congr_fun (hinter γ) 1
    have hmul : P 1 * ρ γ 1 = P 1 * σ γ 1 := by
      calc
        P 1 * ρ γ 1 = ρ γ 1 * P 1 := mul_comm _ _
        _ = P (ρ γ 1) := by
          rw [show ρ γ 1 = ρ γ 1 • (1 : ℂ) by simp, map_smul]
          simp [smul_eq_mul]
        _ = σ γ (P 1) := h
        _ = P 1 * σ γ 1 := by
          rw [show P 1 = P 1 • (1 : ℂ) by simp, map_smul]
          simp [smul_eq_mul]
    exact (mul_left_cancel₀ hPone hmul)
  apply LinearEquiv.ext
  intro z
  calc
    ρ γ z = ρ γ (z • (1 : ℂ)) := by simp
    _ = z • ρ γ 1 := map_smul (ρ γ) z 1
    _ = z • σ γ 1 := congrArg (z • ·) hone
    _ = σ γ (z • (1 : ℂ)) := (map_smul (σ γ) z 1).symm
    _ = σ γ z := by simp

/-- A nonzero scalar-valued function has full value span. -/
theorem scalar_valueSpace_eq_top (F : _root_.UpperHalfPlane → ℂ)
    {τ : _root_.UpperHalfPlane} (hτ : F τ ≠ 0) : valueSpace F = ⊤ := by
  rw [valueSpace]
  apply top_unique
  intro z _
  have hFτ : F τ ∈ Submodule.span ℂ (Set.range F) :=
    Submodule.subset_span ⟨τ, rfl⟩
  have hz := Submodule.smul_mem (Submodule.span ℂ (Set.range F)) (z / F τ) hFτ
  simpa [smul_eq_mul, div_mul_cancel₀ z hτ] using hz

/-- In dimension one, finite Laurent coefficient proportionality for a nonzero form recognizes
the exact character, rather than merely a conjugacy class. -/
theorem oneDimensional_representation_eq_of_finite_coefficients
    {N m : ℕ} [NeZero N] {k : ℤ}
    (ρ σ : SL(2, ℤ) →* ℂ ≃ₗ[ℂ] ℂ)
    (F G : _root_.UpperHalfPlane → ℂ) (P : ℂ →ₗ[ℂ] ℂ)
    (aF aG : RecognitionWindow N m k → ℂ)
    (hF : SlashAutomorphic ρ k F) (hG : SlashAutomorphic σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hρker : ∀ γ ∈ CongruenceSubgroup.Gamma N, ρ γ = 1)
    (hσker : ∀ γ ∈ CongruenceSubgroup.Gamma N, σ γ = 1)
    (hcoeffF : IsLaurentCoefficientFamily N m k F aF)
    (hcoeffG : IsLaurentCoefficientFamily N m k G aG)
    (hbdd : ∀ (φ : Module.Dual ℂ ℂ) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hreal : Realizes aF aG P) (hP : P ≠ 0)
    {τ : _root_.UpperHalfPlane} (hFτ : F τ ≠ 0) :
    ρ = σ := by
  have heq := (matrix_eq_iff_realizes_laurent_coefficients ρ σ F G P aF aG
    (SlashAutomorphic.on ⊤ hF) (SlashAutomorphic.on ⊤ hG)
    hFhol hGhol hFgrowth hGgrowth le_top le_top hρker hσker hcoeffF hcoeffG
    hbdd).mpr hreal
  have hinter := intertwines_of_matrix_eq_of_valueSpace_eq_top ρ σ F G P
    (SlashAutomorphic.on ⊤ hF) (SlashAutomorphic.on ⊤ hG) heq
    (scalar_valueSpace_eq_top F hFτ)
  exact oneDimensional_representation_eq_of_intertwines ρ σ P hP
    (fun γ ↦ hinter γ (Subgroup.mem_top γ))

/-- Componentwise cleared Sturm certificates imply the actual rectangular matrix relation.
The conclusion is equality of the original vector-valued functions, obtained by dual separation;
no spanning assumption on their values is used. -/
theorem matrix_eq_of_component_cleared_sturm {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {k : ℤ}
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hclear : ∀ φ : Module.Dual ℂ W,
      ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
        ⇑H = (fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m ∧
        ∀ i ≤ ((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12,
          (_root_.UpperHalfPlane.qExpansion
            ((CongruenceSubgroup.Gamma N).map
              (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty H).coeff i = 0) :
    (fun τ ↦ P (F τ)) = G := by
  funext τ
  apply sub_eq_zero.mp
  suffices hbot : P (F τ) - G τ ∈ (⊥ : Submodule ℂ W) by
    simpa only [Submodule.mem_bot] using hbot
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ _
  obtain ⟨H, hH, hcoeff⟩ := hclear φ
  have hzero := scalar_eq_zero_of_cleared_sturm
    (fun z ↦ φ (P (F z) - G z)) H hH hcoeff
  simpa using congrFun hzero τ

end ScalarSturm
end

end TauCeti.FiniteCoefficientMatrixRecognition
