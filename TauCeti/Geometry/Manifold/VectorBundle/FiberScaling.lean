/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Fibre scaling on a vector bundle

Fibre scaling `H : V × [0, 1] → V`, `(v, t) ↦ t • v` (`TauCeti.vectorBundleFiberScaling`), is a
homotopy from the retraction `v ↦ 0_(π v)` of a real vector bundle onto its zero section to the
identity. It fixes the zero section at all times and is smooth on the cylinder `V × [0, 1]`
(`TauCeti.contMDiff_vectorBundleFiberScaling`). Since it is constant in time along the zero
section, its derivative kills the time direction there
(`TauCeti.mfderiv_vectorBundleFiberScaling_zeroSection_time`).
Read in a preferred chart of the total space, which is linear in the fibre, fibre scaling by `t`
multiplies the fibre coordinate by `t` (`TauCeti.vectorBundleFiberScaling_extChartAt_symm`).

The time is the last factor, as in the cylinder `M × [0, 1]` of the homotopy operator on
differential forms.

Fibre scaling by a fixed real number `s`, of any sign, is the `C^n` self-map
`TauCeti.vectorBundleFiberSMul s` of the total space. These maps compose by multiplying the
scalars (`TauCeti.vectorBundleFiberSMul_mul`), the scalar one gives the identity
(`TauCeti.vectorBundleFiberSMul_one`), and the scalar zero retracts onto the zero section
(`TauCeti.vectorBundleFiberSMul_zero_apply`). Composed with the graph of a section, fibre scaling
by `s` gives the graph of the multiple by `s`
(`TauCeti.vectorBundleFiberSMul_comp_toContMDiffMap`). For the weak Whitney topologies, rescaling
maps into the total space is jointly continuous in the map and the scalar
(`TauCeti.continuous_vectorBundleFiberSMul_comp`), so the maps near a map fixed by a compact set
of scalars have all their rescalings near it
(`TauCeti.eventually_forall_vectorBundleFiberSMul_comp_mem`).
-/

public section

noncomputable section

open Set Bundle
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {B FV : Type*} {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)]

variable (FV V) in
/-- **Fibre scaling** `(v, t) ↦ t • v` on the total space of a vector bundle, a homotopy from the
retraction `v ↦ 0_(π v)` onto the zero section to the identity. This is the whole-bundle radial
contraction `TauCeti.IsTubularNeighborhood.radialContraction`, with the time last as in the
cylinder `V × [0, 1]` of `TauCeti.homotopyOperator`. -/
def vectorBundleFiberScaling (p : TotalSpace FV V × Icc (0 : ℝ) 1) : TotalSpace FV V :=
  ⟨p.1.proj, (p.2 : ℝ) • p.1.snd⟩

/-- Fibre scaling multiplies the vector by the time and keeps its base point. -/
@[simp]
theorem vectorBundleFiberScaling_apply (v : TotalSpace FV V) (t : Icc (0 : ℝ) 1) :
    vectorBundleFiberScaling FV V (v, t) = ⟨v.proj, (t : ℝ) • v.snd⟩ :=
  (rfl)

/-- At time one, fibre scaling is the identity. -/
theorem vectorBundleFiberScaling_one (v : TotalSpace FV V) :
    vectorBundleFiberScaling FV V (v, 1) = v := by
  simp

/-- At time zero, fibre scaling is the retraction onto the zero section. -/
theorem vectorBundleFiberScaling_zero (v : TotalSpace FV V) :
    vectorBundleFiberScaling FV V (v, 0) = zeroSection FV V v.proj := by
  simp [zeroSection]

/-- Fibre scaling fixes the zero section at all times. -/
theorem vectorBundleFiberScaling_zeroSection (b : B) (t : Icc (0 : ℝ) 1) :
    vectorBundleFiberScaling FV V (zeroSection FV V b, t) = zeroSection FV V b := by
  simp [zeroSection]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup FV] [NormedSpace ℝ FV]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace FV V)] [FiberBundle FV V]
  [VectorBundle ℝ FV V]

/-- Fibre scaling is smooth on the cylinder `V × [0, 1]`. Only the vector bundle structure is
used: the total space need not be a smooth manifold. -/
theorem contMDiff_vectorBundleFiberScaling {n : ℕ∞ω} :
    ContMDiff ((IB.prod 𝓘(ℝ, FV)).prod (𝓡∂ 1)) (IB.prod 𝓘(ℝ, FV)) n
      (vectorBundleFiberScaling FV V) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul_totalSpace contMDiff_fst

/-- Along the zero section, fibre scaling has zero derivative in the time direction: it maps
`∂ₜ = (0, 1)` to `0`. -/
theorem mfderiv_vectorBundleFiberScaling_zeroSection_time (b : B) (t : Icc (0 : ℝ) 1)
    (τ : EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((IB.prod 𝓘(ℝ, FV)).prod (𝓡∂ 1)) (IB.prod 𝓘(ℝ, FV))
      (vectorBundleFiberScaling FV V) (zeroSection FV V b, t) ((0 : EB × FV), τ) = 0 := by
  rw [mfderiv_prod_eq_add_apply (v := ((0 : EB × FV), τ))
    ((contMDiff_vectorBundleFiberScaling (n := 1) _).mdifferentiableAt one_ne_zero)]
  have hconst : (fun z : Icc (0 : ℝ) 1 ↦ vectorBundleFiberScaling FV V (zeroSection FV V b, z)) =
      fun _ ↦ zeroSection FV V b :=
    funext fun z ↦ vectorBundleFiberScaling_zeroSection b z
  rw [hconst, mfderiv_const]
  exact (add_zero _).trans (ContinuousLinearMap.map_zero _)

/-- **Fibre scaling in a preferred chart of the total space.** Read through the inverse of a
preferred chart of the total space, fibre scaling by `t` multiplies the fibre coordinate by `t`
and keeps the base coordinate. -/
theorem vectorBundleFiberScaling_extChartAt_symm (p : TotalSpace FV V) {y : EB × FV}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(ℝ, FV)) p).target) (t : Icc (0 : ℝ) 1) :
    vectorBundleFiberScaling FV V ((extChartAt (IB.prod 𝓘(ℝ, FV)) p).symm y, t) =
      (extChartAt (IB.prod 𝓘(ℝ, FV)) p).symm (y.1, (t : ℝ) • y.2) := by
  obtain ⟨q, w⟩ := y
  rw [FiberBundle.extChartAt_target] at hy
  have hb : (extChartAt IB p.proj).symm q ∈ (trivializationAt FV V p.proj).baseSet := hy.1.2
  rw [extChartAt_symm_apply_of_mem_baseSet p hb, extChartAt_symm_apply_of_mem_baseSet p hb,
    vectorBundleFiberScaling_apply]
  -- The inverse of a linear trivialization is linear on each fibre over its base set.
  simp only [← Trivialization.symmₗ_apply (R := ℝ) _ hb, map_smul]

/-! ### Fibre scaling by a fixed scalar -/

section FixedScalar

variable {n : ℕ∞ω}

/-- **Fibre scaling by a fixed scalar** `v ↦ s • v` on the total space of a vector bundle, as a
`C^n` self-map. For `s ∈ [0, 1]` it is the time-`s` map of `TauCeti.vectorBundleFiberScaling`;
here `s` is any real number. -/
def vectorBundleFiberSMul (s : ℝ) :
    C^n⟮IB.prod 𝓘(ℝ, FV), TotalSpace FV V; IB.prod 𝓘(ℝ, FV), TotalSpace FV V⟯ :=
  ⟨fun v ↦ ⟨v.proj, s • v.snd⟩, contMDiff_const.smul_totalSpace contMDiff_id⟩

/-- Fibre scaling by `s` multiplies the vector by `s` and keeps its base point. -/
@[simp]
theorem vectorBundleFiberSMul_apply (s : ℝ) (v : TotalSpace FV V) :
    vectorBundleFiberSMul (IB := IB) (n := n) s v = ⟨v.proj, s • v.snd⟩ :=
  (rfl)

/-- Fibre scaling by one is the identity. -/
@[simp]
theorem vectorBundleFiberSMul_one :
    vectorBundleFiberSMul (IB := IB) (FV := FV) (V := V) (n := n) 1 = ContMDiffMap.id :=
  ContMDiffMap.ext fun v ↦ by
    rw [vectorBundleFiberSMul_apply, one_smul]
    rfl

/-- Fibre scaling by zero is the retraction onto the zero section. -/
theorem vectorBundleFiberSMul_zero_apply (v : TotalSpace FV V) :
    vectorBundleFiberSMul (IB := IB) (n := n) 0 v = zeroSection FV V v.proj := by
  simp [zeroSection]

/-- Fibre scaling by a product is the composite of the fibre scalings. -/
theorem vectorBundleFiberSMul_mul (r s : ℝ) :
    vectorBundleFiberSMul (IB := IB) (FV := FV) (V := V) (n := n) (r * s) =
      (vectorBundleFiberSMul r).comp (vectorBundleFiberSMul s) :=
  ContMDiffMap.ext fun v ↦ by simp [mul_smul]

/-- **Fibre scaling of maps is continuous.** Rescaling `C^n` maps from a manifold `M` into the
total space by a real scalar is jointly continuous in the map and the scalar, for the weak Whitney
topology on the maps. -/
theorem continuous_vectorBundleFiberSMul_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    [IsManifold (IB.prod 𝓘(ℝ, FV)) n (TotalSpace FV V)] [LocallyCompactSpace (EB × FV)] :
    Continuous fun p : C^n⟮I, M; IB.prod 𝓘(ℝ, FV), TotalSpace FV V⟯ × ℝ ↦
      (vectorBundleFiberSMul p.2).comp p.1 :=
  ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    (((ContMDiff.continuous_manifoldWeakWhitney (f := vectorBundleFiberSMul)
      (ContMDiff.smul_totalSpace (a := Prod.fst) (g := Prod.snd) contMDiff_fst
        contMDiff_snd)).comp continuous_snd).prodMk continuous_fst)

/-- **Rescalings of maps near a fixed map.** Let `Z` be a `C^n` map into the total space fixed by
fibre scaling by every scalar of a compact set `K`, for instance the graph of the zero section.
Every map close enough to `Z` in the weak Whitney topology has all its rescalings by scalars of
`K` in a prescribed neighbourhood of `Z`. -/
theorem eventually_forall_vectorBundleFiberSMul_comp_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    [IsManifold (IB.prod 𝓘(ℝ, FV)) n (TotalSpace FV V)] [LocallyCompactSpace (EB × FV)]
    {Z : C^n⟮I, M; IB.prod 𝓘(ℝ, FV), TotalSpace FV V⟯} {K : Set ℝ} (hK : IsCompact K)
    (hZ : ∀ s ∈ K, (vectorBundleFiberSMul s).comp Z = Z)
    {N : Set C^n⟮I, M; IB.prod 𝓘(ℝ, FV), TotalSpace FV V⟯} (hN : N ∈ 𝓝 Z) :
    ∀ᶠ S in 𝓝 Z, ∀ s ∈ K, (vectorBundleFiberSMul s).comp S ∈ N :=
  hK.eventually_forall_of_forall_eventually fun s hs ↦
    (continuous_vectorBundleFiberSMul_comp.tendsto (Z, s)).eventually ((hZ s hs).symm ▸ hN)

variable {W : B → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
  [∀ b, TopologicalSpace (W b)] [TopologicalSpace (TotalSpace FV W)] [FiberBundle FV W]
  [VectorBundle ℝ FV W]

/-- Fibre scaling by `s` carries the graph of a section to the graph of its multiple by `s`. -/
@[simp]
theorem vectorBundleFiberSMul_comp_toContMDiffMap (s : ℝ) (σ : Cₛ^n⟮IB; FV, W⟯) :
    (vectorBundleFiberSMul s).comp σ.toContMDiffMap = (s • σ).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.comp_apply, ContMDiffSection.toContMDiffMap_apply,
      ContMDiffSection.toContMDiffMap_apply, vectorBundleFiberSMul_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply]

/-- Fibre scaling by zero carries a map lying over the identity of the base to the graph of the
zero section. -/
theorem vectorBundleFiberSMul_zero_comp
    {S : C^n⟮IB, B; IB.prod 𝓘(ℝ, FV), TotalSpace FV W⟯} (hS : ∀ b, (S b).proj = b) :
    (vectorBundleFiberSMul 0).comp S = (0 : Cₛ^n⟮IB; FV, W⟯).toContMDiffMap :=
  ContMDiffMap.ext fun b ↦ by
    rw [ContMDiffMap.comp_apply, vectorBundleFiberSMul_zero_apply, hS,
      ContMDiffSection.toContMDiffMap_zero_apply]

end FixedScalar

end TauCeti
