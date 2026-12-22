/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Pullback.Atlas

/-!
# The pullback of a real Cauchy–Riemann operator along a pseudoholomorphic map

Let `φ : M → N` be a smooth pseudoholomorphic map, not necessarily a local diffeomorphism, between
manifolds with almost complex structures `j` and `j'`, and let `D` be a real Cauchy–Riemann operator
on a complex vector bundle `V → N` of finite rank. This file constructs the pullback `φ*D`, a real
Cauchy–Riemann operator on `φ*V`, characterized by

`(φ*D)(s ∘ φ) = (D s) ∘ dφ`

for sections `s` of `V`. For a branched cover `φ` of Riemann surfaces, which is the case of the
normal operators of multiply covered pseudoholomorphic curves, most sections of `φ*V` are not
pulled back from `V`, and `φ*D` is given on them by

`(φ*D) (∑ i, fᵢ • (eᵢ ∘ φ)) = ∑ i, (∂bar fᵢ) ⊗ (eᵢ ∘ φ) + fᵢ • (D eᵢ) ∘ dφ`

for real functions `fᵢ` and sections `eᵢ` of `V`. The coefficients have to be real, since `D` is
only real linear.

The operator is defined at `x` by this formula in the real local frame of the preferred
trivialization of `V` at `φ x` (`TauCeti.pullbackCauchyRiemannOperator`). The formula then holds
for every finite family of sections, not only for this frame
(`TauCeti.IsRealCauchyRiemannOperator.pullbackCauchyRiemannOperator_eq_sum`), so the operator does
not depend on the choice.

For a diffeomorphism `φ`, `TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback`
transports operators by conjugation with the identification of sections, which is not available
here.

## Main definitions

* `TauCeti.pullbackSection`: the section `s ∘ φ` of `φ*V`.
* `TauCeti.pullbackCauchyRiemannOperator`: the pullback operator `φ*D`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.pullback`: `φ*D` is a real Cauchy–Riemann operator.
* `TauCeti.IsRealCauchyRiemannOperator.pullbackCauchyRiemannOperator_comp`:
  `(φ*D)(s ∘ φ) = (D s) ∘ dφ`.
* `TauCeti.IsRealCauchyRiemannOperator.pullbackCauchyRiemannOperator_eq_sum`: the formula for
  `φ*D` on `∑ k, gₖ • (sₖ ∘ φ)`, for arbitrary finite families.
* `TauCeti.IsRealCauchyRiemannOperator.eq_pullbackCauchyRiemannOperator`: uniqueness.
* `TauCeti.IsRealCauchyRiemannOperator.contMDiffCovariantDerivativeOn_pullback`: `φ*D` is as
  regular as `D`, so it is smooth when `D` is.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3.2 and Example 3.9 (numbering of arXiv:1609.09867v7).
-/

public section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, ContinuousSMul ℂ (V y)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}
  {φ : C^∞⟮I, M; J, N⟯}
  {D : (Π y : N, V y) → Π y : N, TangentSpace J y →L[ℝ] V y}

local notation "PB" => ((φ : M → N) *ᵖ V)

open SmoothAlmostComplexStructure

/-! ### Pulled-back sections -/

/-- The pullback `s ∘ f` of a section `s` of `V` along a map `f`, a section of the pullback
bundle `f*V`. -/
def pullbackSection {A B : Type*} {W : B → Type*} (f : A → B) (s : Π b, W b) :
    Π a, (f *ᵖ W) a :=
  fun a ↦ s (f a)

@[simp]
theorem pullbackSection_apply {A B : Type*} {W : B → Type*} (f : A → B) (s : Π b, W b) (a : A) :
    pullbackSection f s a = s (f a) :=
  (rfl)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, ContinuousSMul ℂ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J] in
/-- The pullback `s ∘ φ` of a section `s` differentiable at `φ x` is differentiable at `x`. -/
theorem mdifferentiableAt_pullbackSection {s : Π y, V y} {x : M}
    (hs : MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (φ x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z ↦ TotalSpace.mk' F (E := PB) z (pullbackSection φ s z)) x := by
  have hφ : MDifferentiableAt I J φ x := φ.contMDiff.mdifferentiableAt (by simp)
  have h := MDifferentiableAt.comp x ((mdifferentiableAt_section_iff J s).1 hs) hφ
  exact (mdifferentiableAt_section_iff I (E := PB) (pullbackSection φ s)).2 h

/-! ### The pullback operator -/

variable (F j φ D) in
/-- **The pullback `φ*D` of a real Cauchy–Riemann operator** `D` on `V → N` along a smooth map
`φ : M → N`, acting on sections of the pullback bundle `φ*V`. In the real local frame `eᵢ` of `V`
given by the preferred trivialization at `φ x`, and for a section `σ = ∑ i, σⁱ • (eᵢ ∘ φ)` of
`φ*V` near `x`, it is
`(φ*D) σ = ∑ i, (∂bar σⁱ) ⊗ (eᵢ ∘ φ) + σⁱ • (D eᵢ) ∘ dφ` at `x`. -/
def pullbackCauchyRiemannOperator (σ : Π x : M, PB x) (x : M) : TangentSpace I x →L[ℝ] PB x :=
  Manifold.frameCauchyRiemannOperator (V := PB) j (finBasis ℝ F)
      ((trivializationAt F V (φ x)).pullback φ) σ x +
    ∑ i, ((trivializationAt F V (φ x)).pullback φ).localFrameCoeff (V := PB) I
        (finBasis ℝ F) i x (σ x) •
      formPullback I J φ (D ((trivializationAt F V (φ x)).localFrame (finBasis ℝ F) i)) x

/-- The flat operators of a frame and of its pullback are compatible with pullback of sections. -/
private theorem frameCauchyRiemannOperator_comp {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → N)) [MemTrivializationAtlas e]
    {s : Π y, V y} {x : M} (hφ : IsPseudoholomorphicAt j j' φ x) (hx : φ x ∈ e.baseSet)
    (hs : MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (φ x)) :
    Manifold.frameCauchyRiemannOperator (V := PB) j b (e.pullback φ) (pullbackSection φ s) x =
      formPullback I J φ (Manifold.frameCauchyRiemannOperator j' b e s) x := by
  have hc (i : ι) : (LinearMap.piApply ((e.pullback φ).localFrameCoeff (V := PB) I b i))
      (pullbackSection φ s) = (LinearMap.piApply (e.localFrameCoeff J b i) s) ∘ φ :=
    funext fun z ↦ e.localFrameCoeff_pullback b φ i z (s (φ z))
  have hf (i : ι) : (e.pullback φ).localFrame (V := PB) b i =
      pullbackSection φ (e.localFrame b i) :=
    funext fun z ↦ e.localFrame_pullback b φ i z
  have hsum : formPullback I J φ (Manifold.frameCauchyRiemannOperator j' b e s) x =
      ∑ i, formPullback I J φ (j'.dbarSMulRight (LinearMap.piApply (e.localFrameCoeff J b i) s)
        (e.localFrame b i)) x := by
    ext v
    rw [formPullback_apply, Manifold.frameCauchyRiemannOperator_eq_sum, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (formPullback_apply _ x v).symm
  rw [Manifold.frameCauchyRiemannOperator_eq_sum, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hc, hf]
  exact (formPullback_dbarSMulRight hφ _ _ (mdifferentiableAt_localFrameCoeff b hx hs i)).symm

/-- **The pullback of a real Cauchy–Riemann operator along a pseudoholomorphic map is a real
Cauchy–Riemann operator.** -/
theorem IsRealCauchyRiemannOperator.pullback (hD : IsRealCauchyRiemannOperator F j' D)
    (hφ : IsPseudoholomorphic j j' φ) :
    IsRealCauchyRiemannOperator (V := PB) F j (pullbackCauchyRiemannOperator F j φ D) where
  isZeroOneForm σ x := by
    rw [← zeroOnePart_eq_self_iff, pullbackCauchyRiemannOperator, zeroOnePart_add, zeroOnePart_sum,
      zeroOnePart_eq_self_iff.2 (Manifold.isZeroOneForm_frameCauchyRiemannOperator _)]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [zeroOnePart_smul, zeroOnePart_eq_self_iff.2
      (isZeroOneForm_formPullback (hφ.isPseudoholomorphicAt x) (hD.isZeroOneForm _ _))]
  add {σ σ' x} hσ hσ' := by
    have hx : x ∈ ((trivializationAt F V (φ x)).pullback φ).baseSet :=
      mem_baseSet_trivializationAt F V (φ x)
    simp only [pullbackCauchyRiemannOperator]
    refine (congrArg₂ (· + ·) (Manifold.frameCauchyRiemannOperator_add _ hx hσ hσ')
      ((Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib)).trans
        (add_add_add_comm _ _ _ _)
    rw [Pi.add_apply, map_add]
    exact add_smul (R := ℝ) (M := TangentSpace I x →L[ℝ] PB x) _ _ _
  leibniz {σ g x} hσ hg := by
    have hx : x ∈ ((trivializationAt F V (φ x)).pullback φ).baseSet :=
      mem_baseSet_trivializationAt F V (φ x)
    simp only [pullbackCauchyRiemannOperator]
    rw [Manifold.frameCauchyRiemannOperator_leibniz _ hx hσ hg]
    simp only [Pi.smul_apply', map_smul, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]
    abel

/-- **The pullback operator on pulled-back sections**: `(φ*D)(s ∘ φ) = (D s) ∘ dφ`. -/
theorem IsRealCauchyRiemannOperator.pullbackCauchyRiemannOperator_comp
    (hD : IsRealCauchyRiemannOperator F j' D) {s : Π y, V y} {x : M}
    (hφ : IsPseudoholomorphicAt j j' φ x)
    (hs : MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (φ x)) :
    pullbackCauchyRiemannOperator F j φ D (pullbackSection φ s) x = formPullback I J φ (D s) x := by
  have hx := mem_baseSet_trivializationAt F V (φ x)
  rw [pullbackCauchyRiemannOperator, frameCauchyRiemannOperator_comp _ _ hφ hx hs]
  ext v
  -- Both sides are evaluated in the fibre `V (φ x)`, which is `(φ*V)_x` by definition.
  have h := congrArg (fun L : TangentSpace J (φ x) →L[ℝ] V (φ x) ↦ L (mfderiv I J φ x v))
    (hD.eq_frameCauchyRiemannOperator_add_sum (finBasis ℝ F) hx hs)
  rw [add_apply, sum_apply] at h ⊢
  refine Eq.trans ?_ (h.symm.trans (formPullback_apply (D s) x v).symm)
  exact congrArg₂ (fun a b : V (φ x) ↦ a + b) (formPullback_apply _ x v)
    (Finset.sum_congr rfl fun i _ ↦ congrArg₂ (fun (c : ℝ) (w : V (φ x)) ↦ c • w)
      (Trivialization.localFrameCoeff_pullback _ (finBasis ℝ F) φ i x (s (φ x)))
      (formPullback_apply _ x v))

/-- **The defining formula of the pullback operator, for an arbitrary finite family.** Let
`σ = ∑ k, gₖ • (sₖ ∘ φ)` near `x`, for real functions `gₖ` differentiable at `x` and sections `sₖ`
of `V` differentiable at `φ x`, which need not be a frame. Then
`(φ*D) σ = ∑ k, gₖ • (D sₖ) ∘ dφ + (∂bar gₖ) ⊗ (sₖ ∘ φ)` at `x`. In particular the right hand side
does not depend on the chosen expression of `σ`. -/
theorem IsRealCauchyRiemannOperator.pullbackCauchyRiemannOperator_eq_sum
    (hD : IsRealCauchyRiemannOperator F j' D) (hφ : IsPseudoholomorphic j j' φ)
    {κ : Type*} (t : Finset κ) {g : κ → M → ℝ} {s : κ → Π y, V y} {σ : Π x, PB x} {x : M}
    (hg : ∀ k ∈ t, MDifferentiableAt I 𝓘(ℝ, ℝ) (g k) x)
    (hs : ∀ k ∈ t, MDifferentiableAt J (J.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (s k y)) (φ x))
    (hσ : ∀ᶠ z in 𝓝 x, σ z = ∑ k ∈ t, g k z • pullbackSection φ (s k) z) :
    pullbackCauchyRiemannOperator F j φ D σ x =
      ∑ k ∈ t, (g k x • formPullback I J φ (D (s k)) x +
        j.dbarSMulRight (V := PB) (g k) (pullbackSection φ (s k)) x) := by
  classical
  have hP := hD.pullback hφ
  have hd (k) (hk : k ∈ t) := mdifferentiableAt_pullbackSection (φ := φ) (hs k hk)
  have hterm (k) (hk : k ∈ t) := (hg k hk).smul_section (hd k hk)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F (E := PB) z
      ((∑ k ∈ t, g k • pullbackSection φ (s k)) z)) x := by
    simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section hterm
  rw [hP.apply_eq_of_eventuallyEq hsum (hσ.mono fun z hz ↦ by
    exact hz.trans (Finset.sum_apply z t fun k ↦ g k • pullbackSection φ (s k)).symm)]
  clear hσ hsum
  induction t using Finset.induction_on with
  | empty => simpa using hP.smul_const 0 (σ := 0) (x := x) (mdifferentiable_zeroSection ℝ PB x)
  | insert k t hk ih =>
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F (E := PB) z
        ((∑ k ∈ t, g k • pullbackSection φ (s k)) z)) x := by
      simpa only [Finset.sum_apply] using
        MDifferentiableAt.sum_section fun i hi ↦ hterm i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hP.add (hterm k (Finset.mem_insert_self ..)) hsum,
      hP.leibniz (hd k (Finset.mem_insert_self ..)) (hg k (Finset.mem_insert_self ..)),
      hD.pullbackCauchyRiemannOperator_comp (hφ.isPseudoholomorphicAt x)
        (hs k (Finset.mem_insert_self ..)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hterm i (Finset.mem_insert_of_mem hi)]

omit [IsManifold J ∞ N] in
/-- **Uniqueness of the pullback.** A real Cauchy–Riemann operator `D'` on `φ*V` with
`D' (s ∘ φ) = (D s) ∘ dφ` agrees with `φ*D` on all sections differentiable at the point. -/
theorem IsRealCauchyRiemannOperator.eq_pullbackCauchyRiemannOperator
    {D' : (Π x : M, PB x) → Π x : M, TangentSpace I x →L[ℝ] PB x}
    (hD' : IsRealCauchyRiemannOperator (V := PB) F j D') {x : M}
    (h : ∀ s : Π y, V y,
      MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (φ x) →
        D' (pullbackSection φ s) x = formPullback I J φ (D s) x)
    {σ : Π x, PB x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F (E := PB) z (σ z)) x) :
    D' σ x = pullbackCauchyRiemannOperator F j φ D σ x := by
  have hx : x ∈ ((trivializationAt F V (φ x)).pullback φ).baseSet :=
    mem_baseSet_trivializationAt F V (φ x)
  rw [hD'.eq_frameCauchyRiemannOperator_add_sum (finBasis ℝ F) hx hσ,
    pullbackCauchyRiemannOperator]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
  rw [show ((trivializationAt F V (φ x)).pullback φ).localFrame (V := PB) (finBasis ℝ F) i =
      pullbackSection φ ((trivializationAt F V (φ x)).localFrame (finBasis ℝ F) i) from
    funext fun z ↦ Trivialization.localFrame_pullback _ _ φ i z]
  exact h _ ((contMDiffAt_localFrame_of_mem (n := 1) _ _ i
    (mem_baseSet_trivializationAt F V (φ x))).mdifferentiableAt one_ne_zero)

/-! ### Regularity -/

section Regularity

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ∞ω}

/-- **The pullback operator is as regular as the operator.** If `D` sends `C^(n + 1)` sections to
`C^n` one-forms, then so does `φ*D`; in particular the pullback of a smooth real Cauchy–Riemann
operator is smooth. -/
theorem IsRealCauchyRiemannOperator.contMDiffCovariantDerivativeOn_pullback
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] [T2Space N]
    [ENat.LEInfty n] (hn : n + 1 ≤ ∞) (hD : IsRealCauchyRiemannOperator F j' D)
    (hφ : IsPseudoholomorphic j j' φ) (hDs : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn (V := PB) F n (pullbackCauchyRiemannOperator F j φ D)
      univ where
  contMDiff {σ} hσ x₀ _ := by
    have : ContMDiffVectorBundle n F PB I :=
      .of_le (n := ∞) (le_self_add.trans hn)
    let b := finBasis ℝ F
    let e := trivializationAt F V (φ x₀)
    have hx₀ : x₀ ∈ (e.pullback φ).baseSet := mem_baseSet_trivializationAt F V (φ x₀)
    have hU := (e.pullback φ).open_baseSet.mem_nhds hx₀
    have hσ' : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) (fun z ↦ TotalSpace.mk' F (E := PB) z (σ z)) :=
      contMDiffOn_univ.1 hσ
    -- The flat operator of the pulled-back frame is regular.
    have hflat := (contMDiff_totalSpace_zeroOnePart (j := j) (F := F) (V := PB)
      (le_self_add.trans hn)).contMDiffAt.comp x₀
        (((Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative (I := I) (V := PB)
          (e := e.pullback φ) b hn hn).contMDiff hσ'.contMDiffOn).contMDiffAt hU)
    -- So are the zeroth-order terms, as `D` is regular on the frame sections.
    have hterm (i : Fin (finrank ℝ F)) := contMDiffAt_formPullback (f := φ) (x := x₀) hn
      (((hD.contMDiffCovariantDerivativeOn_mono_of_isOpen hDs e.open_baseSet
        (subset_univ _)).contMDiff ((e.contMDiffOn_localFrame_baseSet ∞ b i).of_le hn)).contMDiffAt
          (e.open_baseSet.mem_nhds hx₀))
    have hcoeff (i : Fin (finrank ℝ F)) : ContMDiffAt I 𝓘(ℝ, ℝ) n
        (fun z ↦ (e.pullback φ).localFrameCoeff (V := PB) I b i z (σ z)) x₀ :=
      contMDiffAt_localFrameCoeff b hx₀ ((hσ' x₀).of_le le_self_add) i
    have hsum := ContMDiffAt.sum_section (V := fun x ↦ TangentSpace I x →L[ℝ] PB x)
      (s := Finset.univ) (t := fun i ↦
        (fun z ↦ (e.pullback φ).localFrameCoeff (V := PB) I b i z (σ z)) •
          formPullback I J φ (D (e.localFrame b i)))
      fun i _ ↦ (hcoeff i).smul_section (hterm i)
    refine ContMDiffAt.contMDiffWithinAt ((hflat.add_section hsum).congr_of_eventuallyEq ?_)
    filter_upwards [hU] with z hz
    refine congrArg (TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x ↦ TangentSpace I x →L[ℝ] PB x) z) ?_
    rw [(hD.pullback hφ).eq_frameCauchyRiemannOperator_add_sum b hz
      ((hσ' z).mdifferentiableAt (by simp))]
    refine congrArg₂ (· + ·) (Manifold.frameCauchyRiemannOperator_apply _)
      (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
    rw [show (e.pullback φ).localFrame (V := PB) b i = pullbackSection φ (e.localFrame b i) from
      funext fun z ↦ Trivialization.localFrame_pullback _ _ φ i z]
    exact hD.pullbackCauchyRiemannOperator_comp (hφ.isPseudoholomorphicAt z)
      ((contMDiffAt_localFrame_of_mem (x := φ z) 1 e b i hz).mdifferentiableAt one_ne_zero)

end Regularity

end TauCeti
