/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Polarization.Basic
public import TauCeti.Geometry.Symplectic.Polarization.Section
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Distribution.Submersion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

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
vectors (`TauCeti.CotangentBundle.liouvilleForm_apply_of_mem_ker`), so along the vertical
polarization `∇` is the ordinary derivative. As the fibres are vector spaces, hence connected, the
polarized sections are exactly the functions constant on the fibres:

* a differentiable function on `T*M` whose derivative vanishes on vertical vectors takes at every
  covector its value at the zero covector of the same fibre
  (`TauCeti.CotangentBundle.apply_eq_apply_zeroSection_of_mvfderiv_eq_zero`);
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

section Fibre

variable [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Functions with vanishing vertical derivative are constant on the fibres.** If a
differentiable function `s` on the cotangent bundle has derivative zero on every vertical tangent
vector, then its value at a covector `z` is its value at the zero covector over the base point of
`z`: the fibre over that point is a vector space, on which `s` has derivative zero. -/
theorem apply_eq_apply_zeroSection_of_mvfderiv_eq_zero {s : CotangentBundle I M → F}
    (hs : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, F) s)
    (h : ∀ z, ∀ v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker,
        mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s z v = 0)
    (z : CotangentBundle I M) :
    s z = s (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z.proj) := by
  obtain ⟨q, p⟩ := z
  -- The restriction of `s` to the fibre over `q`, a function on the vector space of covectors.
  set g : (E →L[ℝ] ℝ) → F := fun p ↦
    s (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q p)
  -- The inclusion of the fibre has derivative `w ↦ (0, w)`, whose values are vertical vectors.
  have hg (p : E →L[ℝ] ℝ) : HasFDerivAt g
      ((mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s
        (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q p)).comp
        (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ))) p :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hs _).hasMFDerivAt.comp p
      (hasMFDerivAt_mk (I := I) q (hasMFDerivAt_id (I := 𝓘(ℝ, E →L[ℝ] ℝ)) p)))
  have hg' (p : E →L[ℝ] ℝ) : fderiv ℝ g p = 0 := by
    rw [(hg p).fderiv]
    ext w
    exact h _ (0, w) (LinearMap.mem_ker.2 (Bundle.mfderiv_proj_apply _ (0, w)))
  exact is_const_of_fderiv_eq_zero (fun p ↦ (hg p).differentiableAt) hg' p 0

end Fibre

section Polarization

variable [IsManifold I ∞ M]

/-- **The Liouville form vanishes on vertical vectors.** At a covector `z`, `λ_z(v) = z(dπ v)`
is zero when `v` is tangent to the fibre. -/
theorem liouvilleForm_apply_of_mem_ker {z : CotangentBundle I M}
    {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hv : v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker) :
    (liouvilleForm I M).val z ![v] = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [liouvilleForm_apply, Matrix.cons_val_zero, hv, map_zero]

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

/-- On vertical vectors, the connection `d + iλ/ℏ` of the exact prequantum line of `T*M` is the
ordinary derivative. -/
theorem exactPrequantumConnection_liouvilleForm_apply_of_mem_ker (ℏ : ℝ)
    (s : CotangentBundle I M → ℂ) {z : CotangentBundle I M}
    {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hv : v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker) :
    exactPrequantumConnection (liouvilleForm I M) ℏ s z v =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s z v := by
  rw [exactPrequantumConnection_apply, liouvilleForm_apply_of_mem_ker hv, zero_div, zero_smul,
    add_zero]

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
  refine apply_eq_apply_zeroSection_of_mvfderiv_eq_zero hs (fun z v hv ↦ ?_) z
  rw [← exactPrequantumConnection_liouvilleForm_apply_of_mem_ker ℏ s hv]
  exact hP.apply_eq_zero_of_mem
    isRealPolarization_ker_mfderiv_proj.isContMDiffDistribution hv

/-- The pullback `φ ∘ π` of a differentiable function `φ` on the base is a polarized section of the
exact prequantum line of `T*M` along the vertical polarization. -/
theorem isPolarizedSection_comp_proj (ℏ : ℝ) {φ : M → ℂ} (hφ : MDifferentiable I 𝓘(ℝ, ℂ) φ) :
    (exactPrequantumConnection (liouvilleForm I M) ℏ).IsPolarizedSection
      (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z).ker)
      (φ ∘ (TotalSpace.proj : CotangentBundle I M → M)) := by
  refine CovariantDerivative.isPolarizedSection_of_forall_mem fun z v hv ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [exactPrequantumConnection_liouvilleForm_apply_of_mem_ker ℏ _ hv, mvfderiv,
    ContinuousLinearMap.comp_apply,
    mfderiv_comp z (hφ _) ((Bundle.contMDiff_proj (n := 1) _).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, hv, map_zero, map_zero]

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
