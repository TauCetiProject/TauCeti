/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Polarization.Basic
public import TauCeti.Geometry.Symplectic.Polarization.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Vertical
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# The vertical polarization of a cotangent bundle

Let `π : T*M → M` be the cotangent bundle of a manifold `M` modelled on a finite-dimensional space,
with its canonical symplectic form `ω = -dλ`, where `λ` is the Liouville form. The **vertical
distribution** `z ↦ ker dπ_z` of tangent vectors to the fibres is a real polarization of `ω`
(`TauCeti.CotangentBundle.isRealPolarization_ker_mfderiv_proj`): its fibres are Lagrangian, it is
the smooth kernel distribution of the submersion `π`, and it is involutive as the kernel
distribution of a smooth map. This is the Schrödinger, or vertical, polarization of geometric
quantization of a cotangent bundle.

Since `ω = -dλ` is exact, the trivial complex line on `T*M` with the connection `∇ = d + iλ/ℏ`
(`TauCeti.exactPrequantumConnection`) is a prequantum line. The Liouville form vanishes on vertical
vectors (`TauCeti.CotangentBundle.liouvilleForm_apply_eq_zero_of_mem_ker`), so along the vertical
polarization `∇` is the ordinary derivative. As the fibres are vector spaces, hence connected, the
polarized sections are exactly the functions constant on the fibres:

* a differentiable function on `T*M` whose derivative vanishes on vertical vectors takes at every
  covector its value at the zero covector of the same fibre
  (`TauCeti.Manifold.apply_eq_apply_zeroSection_of_mvfderiv_eq_zero`, stated for any vector
  bundle);
* a differentiable section of the prequantum line is polarized exactly when it is the pullback
  `φ ∘ π` of a function `φ` on the base
  (`TauCeti.CotangentBundle.isPolarizedSection_iff_exists_comp_proj`), and then `φ` is its
  restriction to the zero section
  (`TauCeti.CotangentBundle.apply_eq_apply_zeroSection_of_isPolarizedSection`);
* for `1 ≤ n`, a `Cⁿ` section is polarized exactly when it is the pullback of a `Cⁿ` function on
  the base
  (`TauCeti.CotangentBundle.isPolarizedSection_iff_exists_contMDiff_comp_proj`).

So the quantum states of the vertical polarization of `T*M`, before any half-density correction,
are the functions on the configuration space `M`. Nothing depends on the value of `ℏ`.

The same holds with coefficients in the pullback `π *ᵖ W` of any finite-rank real vector bundle `W`
on `M` with the pullback of a connection, also when `M` is modelled on an infinite-dimensional
Banach space: for `n ≠ 0`, the polarized `Cⁿ` sections of `π *ᵖ W` are exactly the pullbacks of `Cⁿ`
sections of `W`, whatever the connection on `W`
(`CovariantDerivative.isPolarizedSection_pullback_iff_exists_contMDiff`). The half-density
bundle of `M` is the case used in `TauCeti.Geometry.Symplectic.Polarization.HalfDensity`.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Definition 9.8 and
  Definition 10.1.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Sections 5.4
  and 9.2.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Connection

variable [IsManifold I 2 M]

/-- On vertical vectors, the connection `d + iλ/ℏ` of the exact prequantum line of `T*M` is the
ordinary derivative. -/
theorem exactPrequantumConnection_liouvilleForm_apply_of_mem_ker (ℏ : ℝ)
    (s : CotangentBundle I M → ℂ) {z : CotangentBundle I M}
    {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hv : v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker) :
    exactPrequantumConnection (liouvilleForm I M) ℏ s z v =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s z v := by
  rw [exactPrequantumConnection_apply, liouvilleForm_apply_eq_zero_of_mem_ker hv, zero_div,
    zero_smul, add_zero]

/-- The pullback `φ ∘ π` of a differentiable function `φ` on the base is a polarized section of the
exact prequantum line of `T*M` along the vertical polarization. -/
theorem isPolarizedSection_comp_proj (ℏ : ℝ) {φ : M → ℂ} (hφ : MDifferentiable I 𝓘(ℝ, ℂ) φ) :
    (exactPrequantumConnection (liouvilleForm I M) ℏ).IsPolarizedSection
      (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z).ker)
      (φ ∘ (TotalSpace.proj : CotangentBundle I M → M)) := by
  refine CovariantDerivative.isPolarizedSection_of_forall_mem fun z v hv ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [exactPrequantumConnection_liouvilleForm_apply_of_mem_ker ℏ _ hv,
    mvfderiv_comp_apply z (hφ _) ((Bundle.contMDiff_proj (n := 1) _).mdifferentiableAt one_ne_zero),
    hv, map_zero]

end Connection

section Polarization

variable [IsManifold I ∞ M]

/-- **The vertical polarization.** The tangent spaces to the fibres of a cotangent bundle, the
kernels of the differential of the projection `T*M → M`, form a real polarization of the canonical
symplectic form: they are Lagrangian, they form a smooth distribution, as the kernel distribution
of a submersion, and they are involutive. -/
theorem isRealPolarization_ker_mfderiv_proj [FiniteDimensional ℝ E] :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsRealPolarization fun z ↦
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z).ker where
  isLagrangian := isLagrangian_ker_mfderiv_proj
  exists_isContMDiffDistribution :=
    ⟨_, (Bundle.isSubmersion_proj (n := ∞)).isContMDiffDistribution_ker_mfderiv (m := ∞)
      (by simp)⟩
  isInvolutive :=
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (minSmoothness ℝ 2) (CotangentBundle I M) :=
      IsManifold.of_le (n := ∞) (by simp)
    (Bundle.contMDiff_proj (n := ∞) _).isInvolutiveDistribution_ker_mfderiv (by simp)

/-- A differentiable section of the exact prequantum line of `T*M` that is polarized along the
vertical polarization takes at every covector its value at the zero covector of the same fibre. -/
theorem apply_eq_apply_zeroSection_of_isPolarizedSection [FiniteDimensional ℝ E] {ℏ : ℝ}
    {s : CotangentBundle I M → ℂ}
    (hs : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℂ) s)
    (hP : (exactPrequantumConnection (liouvilleForm I M) ℏ).IsPolarizedSection
      (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z).ker) s)
    (z : CotangentBundle I M) :
    s z = s (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z.proj) := by
  refine Manifold.apply_eq_apply_zeroSection_of_mvfderiv_eq_zero hs (fun z v hv ↦ ?_) z
  rw [← exactPrequantumConnection_liouvilleForm_apply_of_mem_ker ℏ s hv]
  exact hP.apply_eq_zero_of_mem
    isRealPolarization_ker_mfderiv_proj.isContMDiffDistribution hv

variable [FiniteDimensional ℝ E]

/-- **Polarized sections of the vertical polarization are functions on the base.** A
differentiable section `s` of the exact prequantum line `d + iλ/ℏ` of `T*M` is polarized along the
vertical polarization exactly when it is the pullback `φ ∘ π` of a function `φ` on `M`. -/
theorem isPolarizedSection_iff_exists_comp_proj (ℏ : ℝ)
    {s : CotangentBundle I M → ℂ} (hs : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℂ) s) :
    (exactPrequantumConnection (liouvilleForm I M) ℏ).IsPolarizedSection
        (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z).ker) s ↔
      ∃ φ : M → ℂ, s = φ ∘ (TotalSpace.proj : CotangentBundle I M → M) := by
  refine ⟨fun hP ↦ ⟨fun x ↦ s (zeroSection (E →L[ℝ] ℝ) _ x),
    funext (apply_eq_apply_zeroSection_of_isPolarizedSection hs hP)⟩, ?_⟩
  rintro ⟨φ, rfl⟩
  -- `φ` is the restriction of `φ ∘ π` to the zero section, hence differentiable.
  refine isPolarizedSection_comp_proj ℏ fun x ↦ ?_
  exact (hs _).comp x
    ((Bundle.contMDiff_zeroSection (n := 1) _ _).mdifferentiableAt one_ne_zero)

/-- **Polarized `Cⁿ` sections are `Cⁿ` functions on the base.** For `1 ≤ n`, a `Cⁿ` section `s`
of the exact prequantum line `d + iλ/ℏ` of `T*M` is polarized along the vertical polarization
exactly when it is the pullback `φ ∘ π` of a `Cⁿ` function `φ` on `M`. -/
theorem isPolarizedSection_iff_exists_contMDiff_comp_proj (ℏ : ℝ)
    {n : ℕ∞} (hn : 1 ≤ n) {s : CotangentBundle I M → ℂ}
    (hs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℂ) n s) :
    (exactPrequantumConnection (liouvilleForm I M) ℏ).IsPolarizedSection
        (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z).ker) s ↔
      ∃ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) n φ ∧
        s = φ ∘ (TotalSpace.proj : CotangentBundle I M → M) := by
  have hs' : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℂ) s :=
    hs.mdifferentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  refine ⟨fun hP ↦ ⟨fun x ↦ s (zeroSection (E →L[ℝ] ℝ) _ x), ?_,
    funext (apply_eq_apply_zeroSection_of_isPolarizedSection hs' hP)⟩, ?_⟩
  · exact hs.comp ((Bundle.contMDiff_zeroSection (n := ∞) _ _).of_le (by exact_mod_cast le_top))
  · rintro ⟨φ, -, rfl⟩
    exact (isPolarizedSection_iff_exists_comp_proj ℏ hs').2 ⟨φ, rfl⟩

end Polarization

end TauCeti.CotangentBundle

namespace CovariantDerivative

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle 1 F W I]

/-- **Polarized sections of a bundle pulled back from the base.** Let `M` be modelled on a real
Banach space, let `W` be a finite-rank real vector bundle on `M` with a connection `∇`, and let
`n ≠ 0`. A `Cⁿ` section `σ` of the pullback `π *ᵖ W` to `T*M` is polarized for the pullback
connection `π^*∇` along the vertical polarization exactly when it is the pullback of a `Cⁿ` section
of `W`. In particular the condition does not depend on `∇`. -/
theorem isPolarizedSection_pullback_iff_exists_contMDiff (cov : CovariantDerivative I F W)
    {n : ℕ∞ω} (hn : n ≠ 0) {σ : ∀ z : CotangentBundle I M, W z.proj}
    (hσ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, F)) n
      (fun z : CotangentBundle I M ↦ TotalSpace.mk' F z.proj (σ z))) :
    (cov.pullback (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle I M, M))).IsPolarizedSection
        (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z).ker) σ ↔
      ∃ s : ∀ x, W x, ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        σ = fun z : CotangentBundle I M ↦ s z.proj := by
  -- The vertical distribution has local frames, so the condition is pointwise, and `π^*∇`
  -- differentiates along `π`.
  refine Iff.trans ⟨fun hP z v hv ↦ ?_, isPolarizedSection_of_forall_mem⟩
    (Iff.trans (forall_congr' fun z ↦ forall₂_congr fun v _ ↦ ?_)
      (cov.forall_alongMap_proj_eq_zero_iff_exists_contMDiff hn hσ))
  · let h := ((Bundle.isSubmersion_proj (n := ∞) (IB := I)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).isSubmersionAt z
        ).isSubmersionAtOfComplement_complement
    exact hP.apply_eq_zero_of_isDistributionFrameOn
      (h.isDistributionFrameOn_ker_mfderiv (m := ∞) (Module.Basis.ofVectorSpace ℝ _) (by simp))
      h.domChart.open_source h.mem_domChart_source hv
  -- The fibre `(π *ᵖ W) z` is `W z.proj` by definition of the pullback.
  exact Iff.of_eq (congrArg (fun L : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →L[ℝ] W z.proj ↦
    L v = 0) (cov.pullback_apply (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ : C(CotangentBundle I M, M)) σ z))

end CovariantDerivative
