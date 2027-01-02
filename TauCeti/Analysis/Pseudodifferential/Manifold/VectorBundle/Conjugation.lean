/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Conjugation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Complexification
import TauCeti.Analysis.Pseudodifferential.Manifold.Conjugation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Complexification.Basic

/-!
# Real pseudodifferential operators between real vector bundles

Let `V` and `W` be smooth real vector bundles over a manifold `M` modelled on `ℝⁿ`. The symbol
calculus lives on the complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W`, and real operators
`Γ(V) → Γ(W)` are recovered from it through conjugation: they are the operators
`P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` equal to their conjugate `Pᶜ s = conj (P (conj s))`
(`ContMDiffSection.intrinsicConj`, `ContMDiffSection.intrinsicConj_eq_self_iff`). This file shows
that conjugation preserves the classical pseudodifferential operators of order `m` and determines
its effect on principal symbols,

`σ_m(Pᶜ)(x, ξ) = conj ∘ σ_m(P)(x, -ξ) ∘ conj`

(`TauCeti.sectionClassicalPrincipalSymbol_intrinsicConj`). The covector changes sign because
conjugation reverses the phase `exp(i x·ξ)`. Both statements follow entry by entry from the scalar
ones (`TauCeti.intrinsicConj_mem_classicalPseudodifferentialOperators`,
`TauCeti.classicalPrincipalSymbol_intrinsicConj`): in complexified frames, which are all the frames
of the atlas, the entry of `Pᶜ` along a vector `v` and a functional `ℓ` is the conjugate of the
entry of `P` along `conj v` and `w ↦ conj (ℓ (conj w))` (`TauCeti.sectionEntry_intrinsicConj`).

**Real operators and real symbols.** The principal symbol of a real operator satisfies the reality
condition `σ(x, -ξ) (conj v) = conj (σ(x, ξ) v)`
(`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_neg_covector`). Conversely, on a
σ-compact manifold every smooth homogeneous symbol with this property is the principal symbol of a
real operator (`TauCeti.exists_sectionClassicalPrincipalSymbol_complexifyLinearMap_eq`): if `P` has
principal symbol `σ`, then so has its real part `(P + Pᶜ) / 2`.

**Real parametrices.** If a real operator `D : Γ(V) → Γ(W)` is elliptic, its complexification has a
parametrix `Q`, and the real part `B = (Q + Qᶜ) / 2` of `Q` is a parametrix as well, since `D_ℂ`
commutes with conjugation and conjugation preserves the operators of order `-∞`. So `B` is a real
operator of order `-m` for which `D B - 1` and `B D - 1` have order `-∞`
(`TauCeti.IsSectionClassicalElliptic.exists_complexifyLinearMap_comp_sub_id_mem`). This applies to
every real elliptic differential operator
(`TauCeti.IsSectionElliptic.exists_complexifyLinearMap_comp_sub_id_mem`).

## Main results

* `TauCeti.intrinsicConj_mem_sectionClassicalPseudodifferentialOperators_iff`: `Pᶜ` is a classical
  pseudodifferential operator of order `m` exactly when `P` is.
* `TauCeti.sectionClassicalPrincipalSymbol_intrinsicConj`: the principal symbol of `Pᶜ`.
* `TauCeti.bijective_sectionClassicalPrincipalSymbol_intrinsicConj_iff`: the principal symbol of
  `Pᶜ` is bijective at `ξ` exactly when that of `P` is bijective at `-ξ`.
* `TauCeti.isSectionClassicalElliptic_intrinsicConj_iff`: `Pᶜ` is elliptic exactly when `P` is.
* `complexifyLinearMap_realPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators` and
  `complexifyLinearMap_imaginaryPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators`
  (in the namespace `TauCeti`): the real and imaginary parts of a classical pseudodifferential
  operator of order `m` have order `m`. The operator is `A + i B` for these parts `A` and `B`
  (`ContMDiffSection.complexifyLinearMap_add_I_smul_complexifyLinearMap_eq`).
* `TauCeti.exists_sectionClassicalPrincipalSymbol_complexifyLinearMap_eq`: real symbols are the
  principal symbols of real operators.
* `TauCeti.IsSectionClassicalElliptic.exists_complexifyLinearMap_comp_sub_id_mem`,
  `TauCeti.IsSectionElliptic.exists_complexifyLinearMap_comp_sub_id_mem`: real elliptic operators
  have real parametrices.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989), Chapter III,
  §16 (the symbols of real operators and the involution `ξ ↦ -ξ`).
-/

public section

noncomputable section

open Bundle ContMDiffSection Filter Set
open scoped ComplexConjugate ContDiff Manifold TensorProduct Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {m : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local notation "Γℂ⟮" A ", " U "⟯" =>
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification A, fun x ↦ ℂ ⊗[ℝ] U x⟯

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}

/-! ### Conjugation of classical pseudodifferential operators -/

/-- **Conjugation preserves proper support.** -/
theorem IsSectionProperlySupported.intrinsicConj (hP : IsSectionProperlySupported P) :
    IsSectionProperlySupported (ContMDiffSection.intrinsicConj P) := by
  rw [isSectionProperlySupported_iff] at hP ⊢
  intro K hK
  obtain ⟨K', hK', hsupp, hloc⟩ := hP K hK
  refine ⟨K', hK', fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · rw [intrinsicConj_apply, tsupport_conjEquiv]
    exact hsupp _ ((tsupport_conjEquiv s).trans_subset hs)
  · rw [intrinsicConj_apply, conjEquiv_apply, hloc _ (hs.mono fun y hy ↦ by simp [hy]) x hx,
      map_zero]

section Order

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]

/-- **The matrix entries of the conjugate operator.** In complexified frames, the entry of
`Pᶜ` along the vector `v` and the functional `ℓ` is the conjugate of the entry of `P` along
`conj v` and the conjugate functional `w ↦ conj (ℓ (conj w))`. -/
theorem sectionEntry_intrinsicConj (P : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯)
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ψ : C^∞⟮I₀, M; ℝ⟯)
    (hψ : tsupport ψ ⊆ t.complexification.baseSet) (v : Complexification F)
    (t' : Trivialization G (π G W)) [MemTrivializationAtlas t'] (χ : C^∞⟮I₀, M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.complexification.baseSet) (ℓ : Complexification G →L[ℂ] ℂ) :
    sectionEntry t.complexification ψ hψ v t'.complexification χ hχ ℓ
        (ContMDiffSection.intrinsicConj P) =
      ContMDiffMap.intrinsicConj (sectionEntry t.complexification ψ hψ (Complexification.conj F v)
        t'.complexification χ hχ (Complexification.conjFunctional G ℓ) P) := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : conjEquiv I₀ F ∞ V (f • t.complexification.cutoffFrameSection ψ hψ v) =
      ContMDiffMap.conj f •
        t.complexification.cutoffFrameSection ψ hψ (Complexification.conj F v) := by
    rw [← t.conjEquiv_cutoffFrameSection_complexification]
    exact ContMDiffSection.ext fun x ↦ by simp
  rw [ContMDiffMap.intrinsicConj_apply, sectionEntry_apply_eq_cutoffFrameCoeff,
    sectionEntry_apply_eq_cutoffFrameCoeff, intrinsicConj_apply, hf,
    t'.cutoffFrameCoeff_complexification_conjEquiv]

variable [T2Space M]

/-- The conjugate of a classical pseudodifferential operator of order `m` between complexified
bundles is one. -/
theorem intrinsicConj_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ContMDiffSection.intrinsicConj P ∈ sectionClassicalPseudodifferentialOperators m := by
  rw [mem_sectionClassicalPseudodifferentialOperators_iff] at hP ⊢
  refine ⟨hP.1.intrinsicConj, fun t ht ψ hψ v t' ht' χ hχ ℓ ↦ ?_⟩
  -- Every trivialization in the atlas of a complexified bundle is a complexified one.
  obtain ⟨t, _, rfl⟩ := mem_trivializationAtlas_complexification_iff.1 ht
  obtain ⟨t', _, rfl⟩ := mem_trivializationAtlas_complexification_iff.1 ht'
  rw [sectionEntry_intrinsicConj]
  exact intrinsicConj_mem_classicalPseudodifferentialOperators (hP.2 _ _ _ _ _ _ _ _)

/-- **Conjugation and the class.** The conjugate `Pᶜ` is a classical pseudodifferential operator of
order `m` exactly when `P` is. -/
@[simp]
theorem intrinsicConj_mem_sectionClassicalPseudodifferentialOperators_iff :
    ContMDiffSection.intrinsicConj P ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m :=
  ⟨fun h ↦ intrinsicConj_intrinsicConj P ▸
    intrinsicConj_mem_sectionClassicalPseudodifferentialOperators h,
    intrinsicConj_mem_sectionClassicalPseudodifferentialOperators⟩

/-- The conjugate `Pᶜ` has order `-∞` exactly when `P` has. -/
@[simp]
theorem intrinsicConj_mem_sectionSmoothingPseudodifferentialOperators_iff :
    ContMDiffSection.intrinsicConj P ∈ sectionSmoothingPseudodifferentialOperators ↔
      P ∈ sectionSmoothingPseudodifferentialOperators := by
  simp [mem_sectionSmoothingPseudodifferentialOperators_iff]

/-- The real part `u ↦ Re (P (1 ⊗ u))` of a classical pseudodifferential operator `P` of order `m`
between complexified bundles has order `m`: its complexification is `(P + Pᶜ) / 2`. -/
theorem
    complexifyLinearMap_realPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    complexifyLinearMap
        (realPartLinearMap I₀ G ∞ W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I₀ F ∞ V) ∈
      sectionClassicalPseudodifferentialOperators m := by
  rw [complexifyLinearMap_realPartLinearMap_comp]
  exact Submodule.smul_mem _ _
    (add_mem hP (intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hP))

/-- The imaginary part `u ↦ Im (P (1 ⊗ u))` of a classical pseudodifferential operator `P` of order
`m` between complexified bundles has order `m`: its complexification is `(P - Pᶜ) / (2 i)`. -/
theorem
    complexifyLinearMap_imaginaryPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    complexifyLinearMap
        (imaginaryPartLinearMap I₀ G ∞ W ∘ₗ P.restrictScalars ℝ ∘ₗ oneTmulLinearMap I₀ F ∞ V) ∈
      sectionClassicalPseudodifferentialOperators m := by
  rw [complexifyLinearMap_imaginaryPartLinearMap_comp]
  exact Submodule.smul_mem _ _
    (sub_mem hP (intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hP))

end Order

/-! ### Principal symbols -/

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- **The principal symbol of the conjugate.** `σ_m(Pᶜ)(x, ξ) v = conj (σ_m(P)(x, -ξ) (conj v))`:
conjugation reverses the sign of the covector. -/
theorem sectionClassicalPrincipalSymbol_intrinsicConj (P : Γℂ⟮F, V⟯ →ₗ[ℂ] Γℂ⟮G, W⟯) (x : M)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (v : ℂ ⊗[ℝ] V x) :
    sectionClassicalPrincipalSymbol m (ContMDiffSection.intrinsicConj P) x ξ v =
      tmulConj (W x) (sectionClassicalPrincipalSymbol m P x (-ξ) (tmulConj (V x) v)) := by
  by_cases hP : P ∈ sectionClassicalPseudodifferentialOperators m
  swap
  · simp [sectionClassicalPrincipalSymbol_of_notMem hP, sectionClassicalPrincipalSymbol_of_notMem
      (intrinsicConj_mem_sectionClassicalPseudodifferentialOperators_iff.not.2 hP)]
  -- Read both symbols in the preferred complexified frames at `x`, with a cutoff equal to `1` at
  -- `x`.
  set t := trivializationAt F V x
  set t' := trivializationAt G W x
  have hxt : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  obtain ⟨χ, hχ, hχx⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := I₀) (n := ∞) F V G W x
  have hψ : tsupport χ ⊆ t.complexification.baseSet := by simpa using hχ.trans inter_subset_left
  have hψ' : tsupport χ ⊆ t'.complexification.baseSet := by simpa using hχ.trans inter_subset_right
  have hχ0 : χ x ≠ 0 := by simp [hχx.self_of_nhds]
  refine LinearMap.congr_fun ((sectionClassicalPrincipalSymbol_eq_iff
    (intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hP) t.complexification χ hψ
    t'.complexification χ hψ' hχ0 hχ0 ξ ((tmulConj (W x)).comp
      ((sectionClassicalPrincipalSymbol m P x (-ξ)).comp (tmulConj (V x))))).2 fun w ℓ ↦ ?_) v
  rw [sectionEntry_intrinsicConj, classicalPrincipalSymbol_intrinsicConj,
    classicalPrincipalSymbol_sectionEntry hP, t.complexification_symm_conj hxt]
  simp

/-- The principal symbol of the conjugate `Pᶜ` is bijective at `ξ` exactly when that of `P` is
bijective at `-ξ`. -/
@[simp]
theorem bijective_sectionClassicalPrincipalSymbol_intrinsicConj_iff {x : M}
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} :
    Function.Bijective
        (sectionClassicalPrincipalSymbol m (ContMDiffSection.intrinsicConj P) x ξ) ↔
      Function.Bijective (sectionClassicalPrincipalSymbol m P x (-ξ)) := by
  rw [show ⇑(sectionClassicalPrincipalSymbol m (ContMDiffSection.intrinsicConj P) x ξ) =
      tmulConj (W x) ∘ sectionClassicalPrincipalSymbol m P x (-ξ) ∘ tmulConj (V x) from
    funext (sectionClassicalPrincipalSymbol_intrinsicConj P x ξ),
    Function.Bijective.of_comp_iff' (tmulConj_involutive (W x)).bijective,
    Function.Bijective.of_comp_iff _ (tmulConj_involutive (V x)).bijective]

/-- **Conjugation preserves ellipticity.** The conjugate `Pᶜ` is elliptic at `x` exactly when `P`
is. -/
@[simp]
theorem isSectionClassicalEllipticAt_intrinsicConj_iff {x : M} :
    IsSectionClassicalEllipticAt m (ContMDiffSection.intrinsicConj P) x ↔
      IsSectionClassicalEllipticAt m P x := by
  simp only [isSectionClassicalEllipticAt_iff,
    bijective_sectionClassicalPrincipalSymbol_intrinsicConj_iff]
  exact ⟨fun hP ξ hξ ↦ by simpa using hP (-ξ) (neg_ne_zero.2 hξ),
    fun hP ξ hξ ↦ hP (-ξ) (neg_ne_zero.2 hξ)⟩

/-- **Conjugation preserves ellipticity.** The conjugate `Pᶜ` is elliptic exactly when `P` is. -/
@[simp]
theorem isSectionClassicalElliptic_intrinsicConj_iff :
    IsSectionClassicalElliptic m (ContMDiffSection.intrinsicConj P) ↔
      IsSectionClassicalElliptic m P := by
  simp [isSectionClassicalElliptic_iff]

/-! ### Real operators and real symbols -/

variable {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ]
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

/-- **The principal symbol of a real operator is real.** For the complexification of a real-linear
operator `D`, `σ_m(D_ℂ)(x, -ξ) (conj v) = conj (σ_m(D_ℂ)(x, ξ) v)`. -/
theorem sectionClassicalPrincipalSymbol_complexifyLinearMap_neg_covector
    (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯) (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ)
    (v : ℂ ⊗[ℝ] V x) :
    sectionClassicalPrincipalSymbol m (complexifyLinearMap D) x (-ξ) (tmulConj (V x) v) =
      tmulConj (W x) (sectionClassicalPrincipalSymbol m (complexifyLinearMap D) x ξ v) := by
  have h := sectionClassicalPrincipalSymbol_intrinsicConj (m := m) (complexifyLinearMap D) x ξ v
  rw [intrinsicConj_complexifyLinearMap] at h
  rw [h, tmulConj_tmulConj]

/-- **The real part of an operator with a real symbol.** If the principal symbol of a classical
pseudodifferential operator `P` of order `m` satisfies `σ(x, -ξ) (conj v) = conj (σ(x, ξ) v)`, then
the real part `(P + Pᶜ) / 2` of `P` has the same principal symbol. -/
theorem sectionClassicalPrincipalSymbol_inv_two_smul_add_intrinsicConj
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ}
    (h : ∀ v, sectionClassicalPrincipalSymbol m P x (-ξ) (tmulConj (V x) v) =
      tmulConj (W x) (sectionClassicalPrincipalSymbol m P x ξ v)) :
    sectionClassicalPrincipalSymbol m ((2⁻¹ : ℂ) • (P + ContMDiffSection.intrinsicConj P)) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ := by
  have hP' := intrinsicConj_mem_sectionClassicalPseudodifferentialOperators hP
  have hconj : sectionClassicalPrincipalSymbol m (ContMDiffSection.intrinsicConj P) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ :=
    LinearMap.ext fun v ↦ by
      rw [sectionClassicalPrincipalSymbol_intrinsicConj, h, tmulConj_tmulConj]
  rw [sectionClassicalPrincipalSymbol_smul, sectionClassicalPrincipalSymbol_add hP hP', hconj]
  module

/-- **Real symbols are the principal symbols of real operators.** On a σ-compact manifold, let `σ`
be a smooth positively homogeneous `Hom(ℂ ⊗ V, ℂ ⊗ W)`-valued symbol of degree `m` with
`σ(x, -ξ) (conj v) = conj (σ(x, ξ) v)`. Then there is a real-linear operator `D : Γ(V) → Γ(W)`
whose complexification is a classical pseudodifferential operator of order `m` with principal symbol
`σ`. The reality condition is necessary, by
`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_neg_covector`. -/
theorem exists_sectionClassicalPrincipalSymbol_complexifyLinearMap_eq [SigmaCompactSpace M]
    {σ : (x : M) → (TangentSpace I₀ x →L[ℝ] ℝ) → (ℂ ⊗[ℝ] V x) →ₗ[ℂ] (ℂ ⊗[ℝ] W x)}
    (hσ : σ ∈ sectionHomogeneousCotangentSymbols n (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x)
      (Complexification G) (fun x ↦ ℂ ⊗[ℝ] W x) m)
    (hreal : ∀ x ξ v, σ x (-ξ) (tmulConj (V x) v) = tmulConj (W x) (σ x ξ v)) :
    ∃ D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯,
      complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m ∧
      sectionClassicalPrincipalSymbol m (complexifyLinearMap D) = σ := by
  obtain ⟨⟨P, hP⟩, hPσ⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective
    (n := n) (V := Complexification F) (E := fun x ↦ ℂ ⊗[ℝ] V x) (W := Complexification G)
    (F := fun x ↦ ℂ ⊗[ℝ] W x) (m := m) ⟨σ, hσ⟩
  obtain rfl : sectionClassicalPrincipalSymbol m P = σ := by
    simpa using congrArg Subtype.val hPσ
  refine ⟨_,
    complexifyLinearMap_realPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators
      hP, ?_⟩
  rw [complexifyLinearMap_realPartLinearMap_comp]
  exact funext fun x ↦ funext fun ξ ↦
    sectionClassicalPrincipalSymbol_inv_two_smul_add_intrinsicConj hP (hreal x ξ)

/-! ### Real parametrices -/

/-- **Real parametrices of real elliptic operators.** On a σ-compact manifold, let
`D : Γ(V) → Γ(W)` be a real-linear operator whose complexification is an elliptic classical
pseudodifferential operator of order `m`. Then there is a real-linear operator `B : Γ(W) → Γ(V)`,
of order `-m`, that inverts `D` on both sides modulo operators of order `-∞`: the complexifications
of `D ∘ B - 1` and `B ∘ D - 1` have order `-∞`. -/
theorem IsSectionClassicalElliptic.exists_complexifyLinearMap_comp_sub_id_mem
    [SigmaCompactSpace M]
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    ∃ B : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯,
      complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators (-m) ∧
      complexifyLinearMap (D ∘ₗ B - LinearMap.id) ∈ sectionSmoothingPseudodifferentialOperators ∧
      complexifyLinearMap (B ∘ₗ D - LinearMap.id) ∈
        sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨Q, hQ, hDQ, hQD⟩ :=
    hDe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hD
  -- The conjugate of a parametrix of the real operator `D_ℂ` is a parametrix.
  have hDQ' := intrinsicConj_mem_sectionSmoothingPseudodifferentialOperators_iff.2 hDQ
  have hQD' := intrinsicConj_mem_sectionSmoothingPseudodifferentialOperators_iff.2 hQD
  rw [map_sub, intrinsicConj_comp, intrinsicConj_complexifyLinearMap, intrinsicConj_id]
    at hDQ' hQD'
  refine ⟨_,
    complexifyLinearMap_realPartLinearMap_comp_mem_sectionClassicalPseudodifferentialOperators
      hQ, ?_, ?_⟩
  · rw [map_sub, complexifyLinearMap_comp, complexifyLinearMap_id,
      complexifyLinearMap_realPartLinearMap_comp]
    convert Submodule.smul_mem _ (2⁻¹ : ℂ) (add_mem hDQ hDQ') using 1
    rw [LinearMap.comp_smul, LinearMap.comp_add]
    module
  · rw [map_sub, complexifyLinearMap_comp, complexifyLinearMap_id,
      complexifyLinearMap_realPartLinearMap_comp]
    convert Submodule.smul_mem _ (2⁻¹ : ℂ) (add_mem hQD hQD') using 1
    rw [LinearMap.smul_comp, LinearMap.add_comp]
    module

/-- **Real parametrices of real elliptic differential operators.** On a σ-compact manifold, a real
elliptic differential operator `D : Γ(V) → Γ(W)` of order at most `k` has a real-linear parametrix
`B : Γ(W) → Γ(V)` of order `-k`: the complexifications of `D ∘ B - 1` and `B ∘ D - 1` have order
`-∞`. -/
theorem IsSectionElliptic.exists_complexifyLinearMap_comp_sub_id_mem [SigmaCompactSpace M]
    {k : ℕ}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) :
    ∃ B : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯,
      complexifyLinearMap B ∈ sectionClassicalPseudodifferentialOperators (-k) ∧
      complexifyLinearMap (D ∘ₗ B - LinearMap.id) ∈ sectionSmoothingPseudodifferentialOperators ∧
      complexifyLinearMap (B ∘ₗ D - LinearMap.id) ∈ sectionSmoothingPseudodifferentialOperators :=
  ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).exists_complexifyLinearMap_comp_sub_id_mem
      (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD)

end TauCeti
