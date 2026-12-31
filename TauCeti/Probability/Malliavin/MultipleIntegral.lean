/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Basic
public import TauCeti.Probability.Malliavin.Kernel
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Multiple Wiener–Itô integrals

For a measure space `(T, μ)` and an isonormal Gaussian process `W` indexed by `H = L²(T, μ)`, the
multiple Wiener–Itô integral of order `q` is a continuous linear map `I_q : L²(μ^q) → L²(P)` on the
kernels of order `q`. Here it is characterised by its values on the tensor powers
`h^{⊗q}(t) = ∏ᵢ h(tᵢ)`, which go to the Wick powers `:W(h)^q:`, and by vanishing on the kernels
orthogonal to the symmetric kernels, the closed span of the tensor powers. This characterisation
needs neither atomlessness nor σ-finiteness of `μ`.

Since `⟪h^{⊗q}, g^{⊗q}⟫ = ⟪h, g⟫^q` and `E[:W(h)^q: :W(g)^q:] = q! ⟪h, g⟫^q`, the assignment
`h^{⊗q} ↦ :W(h)^q:` scales norms by `√q!` on linear combinations of tensor powers. So it extends to
a bounded operator that vanishes on the orthogonal complement of the symmetric kernels
(`ContinuousLinearMap.factorThru`), and the integrals exist. They are unique because the symmetric
kernels are the closed span of the tensor powers. On symmetric kernels
`E[I_q(f) I_q(g)] = q! ⟪f, g⟫`, integrals of different orders are orthogonal, and `I_q` maps the
symmetric kernels onto the Wiener chaos of order `q`.

## Main definitions

* `TauCeti.kernelTensorPow μ h q`: the tensor power `h^{⊗q}` in `L²(μ^q)`.
* `TauCeti.symmetricKernels μ q`: the symmetric kernels of order `q`, the closed span of the
  tensor powers.
* `TauCeti.IsMultipleWienerIntegral μ W P I`: the family `I` of continuous linear maps sends
  `h^{⊗q}` to `:W(h)^q:` and vanishes on the orthogonal complement of the symmetric kernels.

## Main results

* `TauCeti.kernelTensorPow_zero`, `TauCeti.kernelTensorPow_one`, `TauCeti.kernelTensorPow_smul`:
  `h^{⊗0} = 1`, `h^{⊗1}(t) = h(t₀)` and `(c h)^{⊗q} = c^q h^{⊗q}`.
* `TauCeti.compMeasurePreserving_append_swap_of_mem_symmetricKernels`: a symmetric kernel does not
  change when the first `m` and the last `k` of its variables are exchanged.
* `MeasureTheory.Lp.coeFn_compMeasurePreserving_append_kernelTensorPow`:
  the tensor power `h^{⊗(m+k)}`, read on `T^m × T^k`, is the product of `h^{⊗m}` and `h^{⊗k}`.
* `TauCeti.inner_kernelTensorPow`: `⟪h^{⊗q}, g^{⊗q}⟫ = ⟪h, g⟫^q`.
* `TauCeti.IsIsonormal.existsUnique_isMultipleWienerIntegral`: the multiple Wiener–Itô integrals
  exist and are unique.
* `TauCeti.IsMultipleWienerIntegral.inner_apply_apply`: the isometry
  `E[I_q(f) I_q(g)] = q! ⟪f, g⟫` for symmetric `f` and arbitrary `g`.
* `TauCeti.IsMultipleWienerIntegral.inner_apply_apply_of_ne`: integrals of different orders are
  orthogonal.
* `TauCeti.IsMultipleWienerIntegral.inner_eq`: isometry on symmetric kernels and orthogonality
  across orders.
* `TauCeti.IsMultipleWienerIntegral.injOn_symmetricKernels`: `I_q` is injective on the symmetric
  kernels.
* `TauCeti.IsMultipleWienerIntegral.map_symmetricKernels`: `I_q` maps the symmetric kernels onto
  the Wiener chaos of order `q`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, p. 8 (the
  kernels), property (iii), p. 9 (the isometry), and Proposition 1.1.4 and (1.15), p. 13 (the
  integral on tensor powers, its range).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Definition 2.7.1, p. 36, Proposition 2.7.5, p. 37, and Theorem 2.7.7, p. 39.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace Nat

namespace TauCeti

variable {T : Type*} [MeasurableSpace T] (μ : Measure T)

/-- The tensor power `h^{⊗q}(t) = ∏ᵢ h(tᵢ)` of `h ∈ L²(μ)`, as a kernel of order `q` in
`L²(μ^q)`. It is represented by that product (`TauCeti.coeFn_kernelTensorPow`). -/
noncomputable def kernelTensorPow (h : Lp ℝ 2 μ) (q : ℕ) : Lp ℝ 2 (kernelMeasure μ q) :=
  toL2 _ fun t ↦ ∏ i, h (t i)

theorem kernelTensorPow_def (h : Lp ℝ 2 μ) (q : ℕ) :
    kernelTensorPow μ h q = toL2 _ fun t ↦ ∏ i, h (t i) :=
  (rfl)

/-- The tensor power of order `0` is the constant kernel `1`. -/
@[simp]
theorem kernelTensorPow_zero (h : Lp ℝ 2 μ) : kernelTensorPow μ h 0 = toL2 _ fun _ ↦ 1 := by
  simp [kernelTensorPow_def]

/-- The tensor power of order `1` is `h`, read on `Fin 1 → T`. -/
theorem kernelTensorPow_one (h : Lp ℝ 2 μ) : kernelTensorPow μ h 1 = toL2 _ fun t ↦ h (t 0) := by
  simp [kernelTensorPow_def]

/-- Tensor powers are homogeneous: `(c h)^{⊗q} = c^q h^{⊗q}`. -/
@[simp]
theorem kernelTensorPow_smul (c : ℝ) (h : Lp ℝ 2 μ) (q : ℕ) :
    kernelTensorPow μ (c • h) q = c ^ q • kernelTensorPow μ h q := by
  rw [kernelTensorPow_def, kernelTensorPow_def, ← toL2_smul]
  refine toL2_congr_ae ?_
  rw [kernelMeasure_def]
  filter_upwards [Measure.ae_pi_of_ae fun _ : Fin q ↦ Lp.coeFn_smul c h] with t ht
  simp [ht, Finset.prod_mul_distrib]

/-- The symmetric kernels of order `q`: the closed linear span of the tensor powers `h^{⊗q}`. -/
noncomputable def symmetricKernels (q : ℕ) : Submodule ℝ (Lp ℝ 2 (kernelMeasure μ q)) :=
  (Submodule.span ℝ (Set.range fun h : Lp ℝ 2 μ ↦ kernelTensorPow μ h q)).topologicalClosure

theorem symmetricKernels_def (q : ℕ) :
    symmetricKernels μ q =
      (Submodule.span ℝ (Set.range fun h : Lp ℝ 2 μ ↦ kernelTensorPow μ h q)).topologicalClosure :=
  (rfl)

/-- The symmetric kernels form a closed subspace. -/
theorem isClosed_symmetricKernels (q : ℕ) :
    IsClosed (symmetricKernels μ q : Set (Lp ℝ 2 (kernelMeasure μ q))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every tensor power is a symmetric kernel. -/
theorem kernelTensorPow_mem_symmetricKernels (h : Lp ℝ 2 μ) (q : ℕ) :
    kernelTensorPow μ h q ∈ symmetricKernels μ q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, rfl⟩)

variable {μ} in
/-- A closed subspace contains the symmetric kernels of order `q` as soon as it contains the
tensor powers of order `q`. -/
theorem symmetricKernels_le {q : ℕ} {K : Submodule ℝ (Lp ℝ 2 (kernelMeasure μ q))}
    (hK : IsClosed (K : Set (Lp ℝ 2 (kernelMeasure μ q))))
    (h : ∀ h : Lp ℝ 2 μ, kernelTensorPow μ h q ∈ K) : symmetricKernels μ q ≤ K :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) hK

/-- The symmetric kernels have an orthogonal projection, being a closed subspace of a Hilbert
space. -/
instance hasOrthogonalProjection_symmetricKernels (q : ℕ) :
    (symmetricKernels μ q).HasOrthogonalProjection := by
  have := (isClosed_symmetricKernels μ q).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The tensor power `h^{⊗q}` is the product `L2piMul` of `q` copies of `h`
(`kernelMeasure μ q` is `Measure.pi fun _ ↦ μ` by definition). -/
theorem kernelTensorPow_eq_L2piMul (h : Lp ℝ 2 μ) (q : ℕ) :
    kernelTensorPow μ h q = L2piMul (fun _ : Fin q ↦ h) := by
  rw [kernelTensorPow_def]
  have hm := memLp_pi_prod fun _ : Fin q ↦ Lp.memLp h
  exact Lp.ext (hm.coeFn_toL2.trans (coeFn_L2piMul _).symm)

/-- The tensor power `h^{⊗q}` is represented by `t ↦ ∏ᵢ h(tᵢ)`. -/
theorem coeFn_kernelTensorPow (h : Lp ℝ 2 μ) (q : ℕ) :
    kernelTensorPow μ h q =ᵐ[kernelMeasure μ q] fun t ↦ ∏ i, h (t i) := by
  rw [kernelTensorPow_eq_L2piMul]
  exact coeFn_L2piMul _

/-- **Inner product of tensor powers.** `⟪h^{⊗q}, g^{⊗q}⟫ = ⟪h, g⟫^q`. -/
@[simp]
theorem inner_kernelTensorPow (h g : Lp ℝ 2 μ) (q : ℕ) :
    ⟪kernelTensorPow μ h q, kernelTensorPow μ g q⟫ = ⟪h, g⟫ ^ q := by
  rw [kernelTensorPow_eq_L2piMul, kernelTensorPow_eq_L2piMul]
  exact (inner_L2piMul _ _).trans (by simp)

/-- The norm of a tensor power: `‖h^{⊗q}‖ = ‖h‖^q`. -/
@[simp]
theorem norm_kernelTensorPow (h : Lp ℝ 2 μ) (q : ℕ) : ‖kernelTensorPow μ h q‖ = ‖h‖ ^ q := by
  rw [kernelTensorPow_eq_L2piMul]
  exact (norm_L2piMul _).trans (by simp)

section SigmaFinite

variable [SigmaFinite μ]

variable {μ} in
/-- For σ-finite `μ`, a tensor power `h^{⊗N}`, read on `T^m × T^k` for `N = m + k`, is the product
of `h^{⊗m}` and `h^{⊗k}`. -/
theorem _root_.MeasureTheory.Lp.coeFn_compMeasurePreserving_append_kernelTensorPow
    (h : Lp ℝ 2 μ) {m k N : ℕ}
    (hN : N = m + k) :
    Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ hN)
        (kernelTensorPow μ h N) =ᵐ[(kernelMeasure μ m).prod (kernelMeasure μ k)]
      fun z ↦ (∏ i, h (z.1 i)) * ∏ j, h (z.2 j) := by
  have e := measurePreserving_append_kernelMeasure μ hN
  filter_upwards [Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) e,
    e.quasiMeasurePreserving.ae_eq_comp (coeFn_kernelTensorPow μ h N)] with z h₁ h₂
  rw [h₁, h₂]
  subst hN
  simp [Fin.prod_univ_add]

variable {μ} in
/-- **Exchange of blocks.** For σ-finite `μ` and a symmetric kernel `f` of order `N = m + k`,
`f(s, u) = f(u, s)` for almost all `u ∈ T^k` and `s ∈ T^m`. -/
theorem compMeasurePreserving_append_swap_of_mem_symmetricKernels {m k N : ℕ} (hN : N = m + k)
    {f : Lp ℝ 2 (kernelMeasure μ N)} (hf : f ∈ symmetricKernels μ N) :
    Lp.compMeasurePreserving _
        ((measurePreserving_append_kernelMeasure μ hN).comp Measure.measurePreserving_swap) f =
      Lp.compMeasurePreserving _
        (measurePreserving_append_kernelMeasure μ (hN.trans (add_comm m k))) f := by
  have e := measurePreserving_append_kernelMeasure μ hN
  have hs := Measure.measurePreserving_swap (μ := kernelMeasure μ k) (ν := kernelMeasure μ m)
  have hN' : N = k + m := hN.trans (add_comm m k)
  have e' := measurePreserving_append_kernelMeasure μ hN'
  have htensor (h : Lp ℝ 2 μ) : Lp.compMeasurePreserving _ (e.comp hs) (kernelTensorPow μ h N) =
      Lp.compMeasurePreserving _ e' (kernelTensorPow μ h N) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) (e.comp hs),
      hs.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving (kernelTensorPow μ h N) e),
      hs.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving_append_kernelTensorPow h hN),
      Lp.coeFn_compMeasurePreserving_append_kernelTensorPow h hN'] with z h₁ h₂ h₃ h₄
    rw [h₁, h₄, mul_comm]
    exact h₂.symm.trans h₃
  -- The kernels with the asserted property form a closed subspace.
  have hmem := symmetricKernels_le (ContinuousLinearMap.isClosed_eqLocus
    (Lp.compMeasurePreservingₗᵢ ℝ _ (e.comp hs)).toContinuousLinearMap
    (Lp.compMeasurePreservingₗᵢ ℝ _ e').toContinuousLinearMap)
    (fun h ↦ by simpa [Lp.compMeasurePreservingₗᵢ_apply] using htensor h) hf
  simpa [Lp.compMeasurePreservingₗᵢ_apply] using hmem

end SigmaFinite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A family `I` of continuous linear maps on the kernels is the family of **multiple Wiener–Itô
integrals** of `W` if `I q` sends each tensor power `h^{⊗q}` to the class of the Wick power
`:W(h)^q:` and vanishes on the kernels orthogonal to every symmetric kernel. -/
structure IsMultipleWienerIntegral (W : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω)
    (I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P) : Prop where
  /-- Tensor powers go to Wick powers. -/
  apply_kernelTensorPow : ∀ q h, I q (kernelTensorPow μ h q) = toL2 P (wickPower W q h)
  /-- The integral only sees the symmetric part of a kernel. -/
  apply_eq_zero : ∀ q f, f ∈ (symmetricKernels μ q)ᗮ → I q f = 0

namespace IsMultipleWienerIntegral

variable {μ} {P : Measure Ω} {W : Lp ℝ 2 μ → Ω → ℝ}
  {I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P}

/-- A multiple integral only depends on the orthogonal projection of the kernel onto the
symmetric kernels. -/
theorem apply_starProjection (hI : IsMultipleWienerIntegral μ W P I) (q : ℕ)
    (f : Lp ℝ 2 (kernelMeasure μ q)) : I q ((symmetricKernels μ q).starProjection f) = I q f :=
  (symmetricKernels μ q).apply_starProjection_eq_of_forall_mem_orthogonal (hI.apply_eq_zero q) f

/-- Every multiple integral of order `q` lies in the Wiener chaos of order `q`. -/
theorem apply_mem_wienerChaos (hI : IsMultipleWienerIntegral μ W P I) (q : ℕ)
    (f : Lp ℝ 2 (kernelMeasure μ q)) : I q f ∈ wienerChaos W P q := by
  rw [← hI.apply_starProjection]
  refine symmetricKernels_le (K := (wienerChaos W P q).comap (I q).toLinearMap)
    ((isClosed_wienerChaos W P q).preimage (I q).continuous) (fun h ↦ ?_)
    (Submodule.starProjection_apply_mem _ f)
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hI.apply_kernelTensorPow]
  exact toL2_wickPower_mem_wienerChaos W P q h

/-- **Uniqueness of the multiple integrals.** Two families of multiple Wiener–Itô integrals of
the same process coincide. -/
theorem unique {J : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P}
    (hI : IsMultipleWienerIntegral μ W P I) (hJ : IsMultipleWienerIntegral μ W P J) : I = J := by
  funext q
  ext1 f
  rw [← hI.apply_starProjection, ← hJ.apply_starProjection, ← sub_eq_zero]
  have hmem :=
    symmetricKernels_le (I q - J q).isClosed_ker (fun h ↦ by
      simp [hI.apply_kernelTensorPow, hJ.apply_kernelTensorPow])
      (Submodule.starProjection_apply_mem _ f)
  simpa using hmem

/-- **Orthogonality across orders.** Multiple integrals of different orders are orthogonal. -/
theorem inner_apply_apply_of_ne (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    {p q : ℕ} (hpq : p ≠ q) (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    ⟪I p f, I q g⟫ = 0 :=
  (hW.isOrtho_wienerChaos hpq).inner_eq (hI.apply_mem_wienerChaos p f)
    (hI.apply_mem_wienerChaos q g)

/-- **The isometry property.** For symmetric `f` and arbitrary `g`,
`E[I_q(f) I_q(g)] = q! ⟪f, g⟫`. -/
theorem inner_apply_apply (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    {q : ℕ} {f : Lp ℝ 2 (kernelMeasure μ q)} (hf : f ∈ symmetricKernels μ q)
    (g : Lp ℝ 2 (kernelMeasure μ q)) : ⟪I q f, I q g⟫ = q ! * ⟪f, g⟫ := by
  -- For a fixed `g`, the identity holds on the symmetric kernels once it holds on tensor powers.
  have key (g : Lp ℝ 2 (kernelMeasure μ q))
      (hg : ∀ h, ⟪I q (kernelTensorPow μ h q), I q g⟫ = q ! * ⟪kernelTensorPow μ h q, g⟫)
      {f : Lp ℝ 2 (kernelMeasure μ q)} (hf : f ∈ symmetricKernels μ q) :
      ⟪I q f, I q g⟫ = q ! * ⟪f, g⟫ := by
    let L := (innerSL ℝ (I q g)).comp (I q) - (q ! : ℝ) • innerSL ℝ g
    have hL (f : Lp ℝ 2 (kernelMeasure μ q)) : L f = ⟪I q f, I q g⟫ - q ! * ⟪f, g⟫ := by
      simp [L, real_inner_comm]
    have hmem := symmetricKernels_le L.isClosed_ker
      (fun h ↦ by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, hg h, sub_self]) hf
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, sub_eq_zero] at hmem
  have hgen (h k : Lp ℝ 2 μ) : ⟪I q (kernelTensorPow μ h q), I q (kernelTensorPow μ k q)⟫ =
      q ! * ⟪kernelTensorPow μ h q, kernelTensorPow μ k q⟫ := by
    rw [hI.apply_kernelTensorPow, hI.apply_kernelTensorPow, hW.inner_toL2_wickPower,
      ite_eq_left rfl, inner_kernelTensorPow]
  have hg := (symmetricKernels μ q).starProjection_apply_mem g
  have projected := key ((symmetricKernels μ q).starProjection g) (fun h ↦ by
    rw [real_inner_comm (I q ((symmetricKernels μ q).starProjection g)),
      real_inner_comm ((symmetricKernels μ q).starProjection g)]
    exact key _ (hgen · h) hg) hf
  rwa [hI.apply_starProjection, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hf] at projected

/-- **The isometry and orthogonality relations.** For symmetric `f` and arbitrary `g`,
`E[I_q(f) I_q(g)] = q! ⟪f, g⟫`, and multiple integrals of different orders are orthogonal. -/
theorem inner_eq (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I) :
    (∀ q (f g : Lp ℝ 2 (kernelMeasure μ q)), f ∈ symmetricKernels μ q →
      ⟪I q f, I q g⟫ = q ! * ⟪f, g⟫) ∧
    ∀ p q (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)), p ≠ q →
      ⟪I p f, I q g⟫ = 0 :=
  ⟨fun _ _ g hf ↦ hI.inner_apply_apply hW hf g,
    fun _ _ f g hpq ↦ hI.inner_apply_apply_of_ne hW hpq f g⟩

/-- On symmetric kernels, `‖I_q(f)‖² = q! ‖f‖²`. -/
theorem norm_apply_sq (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I) {q : ℕ}
    {f : Lp ℝ 2 (kernelMeasure μ q)} (hf : f ∈ symmetricKernels μ q) :
    ‖I q f‖ ^ 2 = q ! * ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hI.inner_apply_apply hW hf f]

/-- On symmetric kernels the integral does not decrease norms: `‖f‖ ≤ ‖I_q(f)‖`, since
`‖I_q(f)‖² = q! ‖f‖²` and `q! ≥ 1`. -/
theorem norm_le_norm_apply (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    {q : ℕ} {f : Lp ℝ 2 (kernelMeasure μ q)} (hf : f ∈ symmetricKernels μ q) :
    ‖f‖ ≤ ‖I q f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [hI.norm_apply_sq hW hf]
  exact le_mul_of_one_le_left (sq_nonneg _) (mod_cast q.factorial_pos)

/-- The multiple integral `I_q` is injective on the symmetric kernels. -/
theorem injOn_symmetricKernels (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    (q : ℕ) : Set.InjOn (I q) (symmetricKernels μ q) := fun f hf g hg hfg ↦ by
  have h := hI.norm_le_norm_apply hW (sub_mem hf hg)
  rwa [map_sub, hfg, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h

/-- **The range of the multiple integral.** `I_q` maps the symmetric kernels of order `q` onto the
Wiener chaos of order `q`. -/
theorem map_symmetricKernels (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    (q : ℕ) : (symmetricKernels μ q).map (I q).toLinearMap = wienerChaos W P q := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f _ ↦ hI.apply_mem_wienerChaos q f) ?_
  set K := symmetricKernels μ q
  have : CompleteSpace K := (isClosed_symmetricKernels μ q).completeSpace_coe
  -- On `K`, the integral scales norms by `√q! ≥ 1`, so its image is closed.
  let J : K →L[ℝ] Lp ℝ 2 P := I q ∘L K.subtypeL
  have hJ : AntilipschitzWith 1 J := J.antilipschitz_of_bound fun f ↦ by
    simpa [J] using hI.norm_le_norm_apply hW f.property
  have hrange : (K.map (I q).toLinearMap : Set (Lp ℝ 2 P)) = Set.range J := by
    ext x
    simp [J]
  refine wienerChaos_le ?_ fun h ↦
    ⟨kernelTensorPow μ h q, kernelTensorPow_mem_symmetricKernels μ h q,
      hI.apply_kernelTensorPow q h⟩
  rw [hrange]
  exact hJ.isClosed_range J.uniformContinuous

end IsMultipleWienerIntegral

/-- **Existence and uniqueness of the multiple Wiener–Itô integrals** of an isonormal process
indexed by `L²(μ)`. -/
theorem IsIsonormal.existsUnique_isMultipleWienerIntegral {P : Measure Ω}
    {W : Lp ℝ 2 μ → Ω → ℝ} (hW : IsIsonormal W P) : ∃! I, IsMultipleWienerIntegral μ W P I := by
  refine existsUnique_of_exists_of_unique ?_ fun I J hI hJ ↦ hI.unique hJ
  -- `√q! h^{⊗q} ↦ :W(h)^q:` preserves inner products, hence norms of linear combinations.
  have hgram (q : ℕ) (h k : Lp ℝ 2 μ) :
      ⟪toL2 P (wickPower W q h), toL2 P (wickPower W q k)⟫ =
        ⟪√(q ! : ℝ) • kernelTensorPow μ h q, √(q ! : ℝ) • kernelTensorPow μ k q⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, hW.inner_toL2_wickPower, ite_eq_left rfl,
      inner_kernelTensorPow, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  let f (q : ℕ) := Finsupp.linearCombination ℝ fun h : Lp ℝ 2 μ ↦ toL2 P (wickPower W q h)
  let g (q : ℕ) := Finsupp.linearCombination ℝ fun h : Lp ℝ 2 μ ↦ kernelTensorPow μ h q
  have hbound (q : ℕ) : ∃ C, ∀ c, ‖f q c‖ ≤ C * ‖g q c‖ := ⟨√(q ! : ℝ), fun c ↦ by
    refine (c.norm_linearCombination_eq_of_inner_eq (hgram q)).trans_le (le_of_eq ?_)
    rw [← Real.norm_of_nonneg (Real.sqrt_nonneg (q ! : ℝ)), ← norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [g, Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm _ (√(q ! : ℝ))]⟩
  -- So `I q` is the factor of `f q` through `g q`.
  refine ⟨fun q ↦ ((f q).compLeftInverse (g q)).factorThru (LinearMap.range (g q)).subtypeL,
    ⟨fun q h ↦ ?_, fun q x hx ↦ ContinuousLinearMap.factorThru_apply_of_mem_orthogonal ?_⟩⟩
  · simpa [f, g] using
      ContinuousLinearMap.factorThru_compLeftInverse_apply (hbound q) (Finsupp.single h 1)
  · rw [symmetricKernels_def, Submodule.orthogonal_closure] at hx
    simpa [g, Finsupp.range_linearCombination] using hx

end TauCeti
