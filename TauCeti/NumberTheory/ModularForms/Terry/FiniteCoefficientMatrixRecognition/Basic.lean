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
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Foundations for finite coefficient recognition of vector-valued modular functions

This file implements the finite matrix-recognition extension of
`TauCetiRoadmap/VectorValuedModularFunctions/README.md`, accepted in Roadmap PR #4974.  The
accepted-files packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.

This companion contains the algebraic, value-span, and native component foundations used by the
public `FiniteCoefficientMatrixRecognition` facade.  It records a finite family of coefficient
vectors as a linear map out of a finitely supported coordinate space, constructs the canonical map
on their span directly from the inclusion between the two relation kernels, proves the ambient
extension and uniqueness criteria, and supplies the common-kernel weak-form and clearing APIs.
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
@[expose]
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
@[expose]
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
@[expose]
def SlashAutomorphicOn (Γ : Subgroup SL(2, ℤ)) (ρ : Γ →* V ≃ₗ[ℂ] V) (k : ℤ)
    (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (φ : Module.Dual ℂ V),
    SlashAction.map k γ (fun τ ↦ φ (F τ)) = fun τ ↦ φ (ρ ⟨γ, hγ⟩ (F τ))
/-- The original full-`SL₂(ℤ)` specialization of `SlashAutomorphicOn`. -/
def SlashAutomorphic (ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V) (k : ℤ)
    (F : _root_.UpperHalfPlane → V) : Prop :=
  ∀ (γ : SL(2, ℤ)) (φ : Module.Dual ℂ V),
    SlashAction.map k γ (fun τ ↦ φ (F τ)) = fun τ ↦ φ (ρ γ (F τ))
/-- Restrict a full `SL₂(ℤ)` automorphy law to any representation domain. -/
theorem SlashAutomorphic.on {ρ : SL(2, ℤ) →* V ≃ₗ[ℂ] V} {k : ℤ}
    {F : _root_.UpperHalfPlane → V} (Γ : Subgroup SL(2, ℤ))
    (hF : SlashAutomorphic ρ k F) : SlashAutomorphicOn Γ (ρ.comp Γ.subtype) k F :=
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
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (F : _root_.UpperHalfPlane → V)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hhol : ComponentwiseMDiff F)
    (hgrowth : ComponentwiseExpGrowth k F)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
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
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (σ : Γσ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓσ hγ⟩ = 1)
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
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (σ : Γσ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓσ hγ⟩ = 1)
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
  have hPF := component_isWeakForm_of_congruenceKernel (σ.comp (⊤ : Subgroup SL(2, ℤ)).subtype)
    (fun τ ↦ P (F τ))
    (SlashAutomorphic.on ⊤ (SlashAutomorphic.map ρ σ k F P hF hP))
    (hFhol.map F P) (hFgrowth.map k F P) le_top hker φ
  have hGc := component_isWeakForm_of_congruenceKernel (σ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) G
    (SlashAutomorphic.on ⊤ hG) hGhol hGgrowth le_top hker φ
  have heq : (fun τ ↦ φ (P (F τ) - G τ)) =
      (fun τ ↦ φ (P (F τ))) - fun τ ↦ φ (G τ) := by
    funext τ
    exact map_sub φ _ _
  rw [heq]
  exact hPF.sub hGc

end NativeComponents

end

end TauCeti.FiniteCoefficientMatrixRecognition

