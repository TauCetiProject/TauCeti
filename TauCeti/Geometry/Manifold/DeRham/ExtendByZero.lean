/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Topology.Sets.Opens
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Topology.PartitionOfUnity.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension by zero of compactly supported forms

For open subsets `U ≤ W` of a Hausdorff manifold, a compactly supported smooth form on `U` extends
by zero to a compactly supported smooth form on `W`: the image of its support is compact, hence
closed in `W`, so the extension vanishes near every point of `W` outside `U`. The exterior
derivative commutes with extension by zero, so extension by zero is a cochain map
`Ω_c^•(U) ⟶ Ω_c^•(W)` and induces a map `H^•_c(U) → H^•_c(W)`. These maps are functorial in the
inclusion. This covariant functoriality of compactly supported de Rham cohomology along open
inclusions is opposite to the contravariant functoriality of de Rham cohomology, and provides the
arrows of the compactly supported Mayer–Vietoris sequence.

The Hausdorff hypothesis cannot be dropped. On the line with two origins, a bump function supported
near one origin, in the chart omitting the other, is compactly supported on that chart, but its
extension by zero is discontinuous at the other origin.

## Main definitions and results

* `TauCeti.compactlySupportedForms.extendByZero`: extension by zero of compactly supported smooth
  forms along an inclusion of open subsets.
* `TauCeti.compactlySupportedForms.extendByZero_injective` and
  `TauCeti.compactlySupportedForms.mem_range_extendByZero_iff`: it is injective, and its image
  consists of the compactly supported forms supported in the smaller open subset. On closed forms
  it agrees with extension by zero of forms
  (`TauCeti.compactlySupportedClosedForms.inclusion_extendByZero`), and so it is injective there too
  (`TauCeti.compactlySupportedClosedForms.extendByZero_injective`).
* `TauCeti.compactlySupportedForms.exists_sum_extendByZero`: every compactly supported form is
  a finite sum of extensions by zero from an arbitrary open cover.
* `TauCeti.RoughForm.mpullback_subtypeVal_mpullback_ofTop_symm_extendByZero` and
  `TauCeti.RoughForm.tsupport_mpullback_ofTop_symm_extendByZero_subset`: the extension by zero of a
  form on an open subset `U` to the whole manifold restricts back to it, and is supported in `U`
  when the form is compactly supported. So every compactly supported smooth form on `U` is the
  restriction of a compactly supported smooth form on the whole manifold
  (`TauCeti.compactlySupportedForms.exists_mpullback_subtypeVal_eq`). The same holds for the
  pullback to `U` of a compactly supported form supported in the image of a smooth open embedding
  of `U` (`TauCeti.compactlySupportedForms.exists_mpullback_subtypeVal_eq_mpullback`).
* `TauCeti.compactlySupportedForms.mextDerivₗ_extendByZero`: it commutes with the exterior
  derivative.
* `TauCeti.compactlySupportedDeRhamComplex.extendByZero`: the induced cochain map of compactly
  supported de Rham complexes.
* `TauCeti.compactlySupportedDeRhamCohomology.extendByZero`: the induced map on compactly supported
  de Rham cohomology, computed on classes by `extendByZero_mk`.
* `TauCeti.compactlySupportedDeRhamCohomology.exists_isCompact_forall_extendByZero_eq_zero`: a
  class whose extension by zero to `W` vanishes already vanishes on every intermediate open set
  containing a suitable compact set.
* `TauCeti.compactlySupportedDeRhamCohomology.exists_sum_extendByZero`: in degree at least the
  model dimension, every class is a finite sum of extensions by zero from an open cover.
* `TauCeti.compactlySupportedDeRhamCohomology.extendByZeroTop`: extension by zero from an open
  subset into the whole manifold on compactly supported cohomology. A class of a form supported in
  `U` comes from `U` (`mk_mem_range_extendByZeroTop`), and in the top degree the classes from the
  members of an open cover span (`eq_top_of_forall_range_extendByZeroTop_le`).
* `TauCeti.mextDerivₗ_mem_exactCompactlySupportedForms_of_mpullback_mem_exactForms` and
  `TauCeti.mextDerivₗ_mem_exactCompactlySupportedForms_of_mpullback_mem_closedForms`: let `η` be a
  smooth form on `W`, exact on an open subset `U ≤ W`, and let a smooth function on `W` vanish near
  `W \ U` and equal one off a compact set. Then `dη` is the exterior derivative of a compactly
  supported form. In degree zero it suffices that `W \ U` is compact, `U` is preconnected and `η`
  is locally constant on `U`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17,
  "Cohomology with Compact Support".
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

namespace RoughForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

omit [T2Space M] in
/-- The extension by zero of a form `η` on an open subset `U` of `M` to the open subset `⊤`, read
on `M` through `Diffeomorph.ofTop`, restricts back to `η` on `U`. -/
theorem mpullback_subtypeVal_mpullback_ofTop_symm_extendByZero (U : Opens M)
    (η : RoughForm I U F k) :
    mpullback I I (Subtype.val : U → M)
      (mpullback I I (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl).symm
        (extendByZero ⊤ η)) = η := by
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  -- Restricting to `U` along `Φ.symm ∘ Subtype.val`, the inclusion of `U` in `⊤`, recovers `η`.
  have hcomp : Φ.symm ∘ Subtype.val = Opens.inclusion (le_top : U ≤ ⊤) :=
    funext fun x ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply (I := I) (n := ∞) (x : M))
  rw [← mpullback_comp ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)
    (Φ.symm.mdifferentiable (by simp)), hcomp, mpullback_inclusion_extendByZero]

/-- The extension by zero of a compactly supported form on an open subset `U` of `M` to the open
subset `⊤`, read on `M` through `Diffeomorph.ofTop`, is supported in `U`. -/
theorem tsupport_mpullback_ofTop_symm_extendByZero_subset {U : Opens M} {η : RoughForm I U F k}
    (hη : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) η)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F)
      (mpullback I I (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl).symm
        (extendByZero ⊤ η)) ⊆ U := by
  -- The support of the extension by zero is the image of that of `η`.
  refine (tsupport_mpullback_subset_preimage
    (Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl).symm.continuous _).trans
      fun x hx ↦ ?_
  obtain ⟨y, -, hy⟩ := tsupport_extendByZero_subset le_top hη hx
  rw [← Diffeomorph.coe_ofTop_symm_apply (I := I) (n := ∞) (hU := rfl) x, ← hy]
  exact y.property

end RoughForm

namespace compactlySupportedForms

section Forms

variable [IsManifold I 1 M]

/-- Extension by zero of compactly supported smooth forms along an inclusion `U ≤ W` of open
subsets of a Hausdorff manifold. -/
def extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    compactlySupportedForms I U k →ₗ[ℝ] compactlySupportedForms I W k where
  toFun φ :=
    ⟨⟨RoughForm.extendByZero W φ.val.val,
        (φ.val.isSmoothForm.extendByZero h fun _ hx ↦
          RoughForm.eventually_extendByZero_eq_zero h ((mem_compactlySupportedForms I).mp
              φ.property)
            hx).mem_smoothBundleForms⟩,
      (mem_compactlySupportedForms I).mpr <|
        RoughForm.isCompact_tsupport_extendByZero h ((mem_compactlySupportedForms I).mp φ.property)⟩
  map_add' φ ψ := Subtype.ext <| Subtype.ext <| RoughForm.extendByZero_add W φ.val.val ψ.val.val
  map_smul' c φ := Subtype.ext <| Subtype.ext <| RoughForm.extendByZero_smul W c φ.val.val

/-- The extension by zero of a compactly supported form is its extension by zero as a rough
form. -/
@[simp]
theorem coe_extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ) (φ : compactlySupportedForms I U k) :
    ((extendByZero h k φ : SmoothForm I W ℝ k) : RoughForm I W ℝ k) =
      RoughForm.extendByZero W (φ : SmoothForm I U ℝ k).val :=
  (rfl)

/-- Extension by zero from an open subset to itself is the identity. -/
@[simp]
theorem extendByZero_self (U : Opens M) (k : ℕ) :
    extendByZero (I := I) (le_refl U) k = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <| RoughForm.extendByZero_self φ.val.val

/-- Extending by zero in two steps along `U ≤ V ≤ W` is extending by zero from `U` to `W`. -/
@[simp]
theorem extendByZero_extendByZero {U V W : Opens M} (h₁ : U ≤ V) (h₂ : V ≤ W) (k : ℕ)
    (φ : compactlySupportedForms I U k) :
    extendByZero h₂ k (extendByZero h₁ k φ) = extendByZero (h₁.trans h₂) k φ :=
  Subtype.ext <| Subtype.ext <| RoughForm.extendByZero_extendByZero h₁ W φ.val.val

/-- Extension by zero of compactly supported forms is injective: restricting the extension back to
the smaller open subset recovers the form. -/
theorem extendByZero_injective {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    Function.Injective (extendByZero (I := I) h k) := fun φ ψ hφψ ↦ by
  have := congrArg (fun χ : compactlySupportedForms I W k ↦
    TauCeti.mpullback I I (Opens.inclusion h) (χ : SmoothForm I W ℝ k).val) hφψ
  simp only [coe_extendByZero, RoughForm.mpullback_inclusion_extendByZero] at this
  exact Subtype.ext (Subtype.ext this)

/-- A compactly supported form on `W` is the extension by zero of a compactly supported form on an
open subset `U ≤ W` exactly when its support lies in `U`. -/
theorem mem_range_extendByZero_iff {U W : Opens M} (h : U ≤ W) {k : ℕ}
    {φ : compactlySupportedForms I W k} :
    φ ∈ LinearMap.range (extendByZero h k) ↔
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (φ : SmoothForm I W ℝ k).val ⊆
        {x | (x : M) ∈ U} := by
  refine ⟨?_, fun hφ ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    refine (RoughForm.tsupport_extendByZero_subset h
      ((mem_compactlySupportedForms I).mp ψ.property)).trans ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  -- The restriction of `φ` to `U` is compactly supported, since the support of `φ` is a compact
  -- subset of the image of the embedding of `U` in `W`.
  let ψ : SmoothForm I U ℝ k :=
    SmoothForm.mpullback (I := I) (I' := I) (Opens.inclusion h) (contMDiff_inclusion _) φ
  have hψ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val) := by
    rw [SmoothForm.coe_mpullback]
    exact (Topology.IsInducing.isCompact_preimage' (f := Opens.inclusion h)
        (Topology.IsEmbedding.inclusion h).isInducing ((mem_compactlySupportedForms I).mp
            φ.property)
        fun x hx ↦ ⟨⟨x, hφ hx⟩, rfl⟩).of_isClosed_subset (_root_.isClosed_tsupport _)
        (RoughForm.tsupport_mpullback_subset_preimage (f := Opens.inclusion h)
          (continuous_inclusion h) _)
  refine ⟨⟨ψ, (mem_compactlySupportedForms I).mpr hψ⟩, Subtype.ext <| Subtype.ext ?_⟩
  funext x
  by_cases hx : (x : M) ∈ U
  · rw [coe_extendByZero, RoughForm.extendByZero_apply_of_mem _ hx, SmoothForm.coe_mpullback,
      mpullback_inclusion_apply]
    -- The inclusion of `U` in `W` sends `⟨x, hx⟩` to `⟨x, h hx⟩`, which is `x` by eta for
    -- subtypes; both hold by definition.
    rfl
  · rw [coe_extendByZero, RoughForm.extendByZero_apply_of_notMem _ hx]
    exact (_root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      fun hx' ↦ hx (hφ hx')).symm

/-- A compactly supported smooth form on an open subset `U` of `M` is the restriction to `U` of a
compactly supported smooth form on `M` supported in `U`: its extension by zero to the open subset
`⊤`, read on `M` through `Diffeomorph.ofTop`. -/
theorem exists_mpullback_subtypeVal_eq (U : Opens M) {k : ℕ} {γ : SmoothForm I U ℝ k}
    (hγ : γ ∈ compactlySupportedForms I U k) :
    ∃ β ∈ compactlySupportedForms I M k,
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ U ∧
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal β = γ := by
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  have hp : IsProperMap Φ.symm := Φ.symm.toHomeomorph.isProperMap
  refine ⟨_, (mpullback Φ.symm Φ.symm.contMDiff hp k
    (extendByZero (le_top : U ≤ ⊤) k ⟨γ, hγ⟩)).property, ?_, Subtype.ext ?_⟩
  · rw [coe_mpullback, SmoothForm.coe_mpullback, coe_extendByZero]
    exact RoughForm.tsupport_mpullback_ofTop_symm_extendByZero_subset
      ((mem_compactlySupportedForms I).1 hγ)
  · rw [SmoothForm.coe_mpullback, coe_mpullback, SmoothForm.coe_mpullback, coe_extendByZero]
    exact RoughForm.mpullback_subtypeVal_mpullback_ofTop_symm_extendByZero U γ.val

/-- Let `φ : U → N` be a smooth open embedding from an open subset `U` of `M`. The pullback to `U`
of a compactly supported smooth form `α` on `N` supported in the image of `φ` is the restriction to
`U` of a compactly supported smooth form on `M` supported in `U`. -/
theorem exists_mpullback_subtypeVal_eq_mpullback {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' 1 N] {U : Opens M} {φ : U → N}
    (hφ : ContMDiff I I' ∞ φ) (hφ' : Topology.IsOpenEmbedding φ) {k : ℕ}
    {α : SmoothForm I' N ℝ k} (hα : α ∈ compactlySupportedForms I' N k)
    (hαφ : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ Set.range φ) :
    ∃ β ∈ compactlySupportedForms I M k,
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ U ∧
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β = SmoothForm.mpullback φ hφ α := by
  refine exists_mpullback_subtypeVal_eq U ?_
  rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
  exact (hφ'.isInducing.isCompact_preimage_iff hαφ |>.2 ((mem_compactlySupportedForms I').1 hα))
    |>.of_isClosed_subset (isClosed_tsupport _)
      (RoughForm.tsupport_mpullback_subset_preimage hφ'.continuous _)

end Forms

/-- A compactly supported smooth form on an open subset is a finite sum of extensions by zero
from any open cover. The summands need not be closed, even if the original form is closed. -/
theorem exists_sum_extendByZero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {W : Opens M} [SigmaCompactSpace W] {ι : Type*} (U : ι → Opens M)
    (hU : ∀ i, U i ≤ W) (hcover : W ≤ iSup U) (k : ℕ)
    (φ : compactlySupportedForms I W k) :
    ∃ s : Finset ι, ∃ ψ : ∀ i, compactlySupportedForms I (U i) k,
      φ = ∑ i ∈ s, extendByZero (hU i) k (ψ i) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact H W
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace H W
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i ↦ {x : W | (x : M) ∈ U i})
    (fun i ↦ (U i).isOpen.preimage continuous_subtypeVal) (fun x _ ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover x.property)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  -- Use the model-fibre view for function-support lemmas, whose codomain is nondependent.
  let θ (i : ι) : compactlySupportedForms I W k :=
    ⟨⟨fun x ↦ ρ i x • φ.val.val x,
        (φ.val.isSmoothForm.fun_smul (ρ i).contMDiff).mem_smoothBundleForms⟩,
      (mem_compactlySupportedForms I).mpr <|
        ((mem_compactlySupportedForms I).mp φ.property).of_isClosed_subset (isClosed_tsupport _)
          (_root_.tsupport_smul_subset_right (ρ i)
            (show W → E [⋀^Fin k]→L[ℝ] ℝ from φ.val.val))⟩
  have hθ (i : ι) : θ i ∈ LinearMap.range (extendByZero (hU i) k) :=
    (mem_range_extendByZero_iff (hU i)).mpr <|
      (_root_.tsupport_smul_subset_left (ρ i)
        (show W → E [⋀^Fin k]→L[ℝ] ℝ from φ.val.val)).trans (hρ i)
  choose ψ hψ using hθ
  obtain ⟨s, hs, -⟩ := ρ.toPartitionOfUnity.exists_finset_eq_sum_smul
    (show W → E [⋀^Fin k]→L[ℝ] ℝ from φ.val.val)
    ((mem_compactlySupportedForms I).mp φ.property) (Set.subset_univ _)
  refine ⟨s, ψ, ?_⟩
  simp_rw [hψ]
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  exact (congrFun hs x).trans (by simp [θ]; rfl)

/-- Extension by zero of compactly supported forms commutes with the exterior derivative. -/
theorem mextDerivₗ_extendByZero [IsManifold I 2 M] {U W : Opens M} (h : U ≤ W) (k : ℕ)
    (φ : compactlySupportedForms I U k) :
    mextDerivₗ I W k (extendByZero h k φ) = extendByZero h (k + 1) (mextDerivₗ I U k φ) :=
  Subtype.ext <| Subtype.ext <| by
    simp only [coe_mextDerivₗ, mextDerivₗ_apply, coe_extendByZero]
    exact RoughForm.mextDeriv_extendByZero h fun _ hx ↦
      RoughForm.eventually_extendByZero_eq_zero h ((mem_compactlySupportedForms I).mp φ.property) hx

end compactlySupportedForms

section ClosedForms

variable [IsManifold I 2 M]

namespace compactlySupportedClosedForms

/-- Extension by zero of compactly supported closed forms along an inclusion `U ≤ W` of open
subsets of a Hausdorff manifold. -/
def extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    compactlySupportedClosedForms I U k →ₗ[ℝ] compactlySupportedClosedForms I W k :=
  LinearMap.codRestrict _
    ((compactlySupportedForms I W k).subtype ∘ₗ compactlySupportedForms.extendByZero h k ∘ₗ
      Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I k))
    fun φ ↦ by
      have hcs := compactlySupportedClosedForms_le_compactlySupportedForms I k φ.property
      have hφ : compactlySupportedForms.mextDerivₗ I U k ⟨φ.val, hcs⟩ = 0 := Subtype.ext <| by
        rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
        exact (mem_closedForms_iff_mextDerivₗ_eq_zero I φ.val).mp
          (compactlySupportedClosedForms_le_closedForms I k φ.property)
      have h0 := congrArg Subtype.val
        (compactlySupportedForms.mextDerivₗ_extendByZero h k ⟨φ.val, hcs⟩)
      rw [hφ, map_zero, compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero] at h0
      exact (mem_compactlySupportedClosedForms I).mpr
        ⟨(compactlySupportedForms.extendByZero h k ⟨φ.val, hcs⟩).property,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr h0⟩

/-- The extension by zero of a compactly supported closed form is its extension by zero as a
rough form. -/
@[simp]
theorem coe_extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ)
    (φ : compactlySupportedClosedForms I U k) :
    ((extendByZero h k φ : SmoothForm I W ℝ k) : RoughForm I W ℝ k) =
      RoughForm.extendByZero W (φ : SmoothForm I U ℝ k).val :=
  (rfl)

/-- Viewed as a compactly supported form, the extension by zero of a compactly supported closed
form is its extension by zero as a compactly supported form. -/
theorem inclusion_extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ)
    (φ : compactlySupportedClosedForms I U k) :
    Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I k)
        (extendByZero h k φ) =
      compactlySupportedForms.extendByZero h k
        (Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I k) φ) :=
  (rfl)

/-- Extension by zero of compactly supported closed forms is injective. -/
theorem extendByZero_injective {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    Function.Injective (extendByZero (I := I) h k) := fun φ ψ hφψ ↦
  Submodule.inclusion_injective _ <| compactlySupportedForms.extendByZero_injective h k <| by
    rw [← inclusion_extendByZero, ← inclusion_extendByZero, hφψ]

end compactlySupportedClosedForms

/-- Viewing a compactly supported form as closed in top degree commutes with extension by zero. -/
@[simp]
theorem compactlySupportedForms.toClosedOfFinrankLe_extendByZero [FiniteDimensional ℝ E]
    {U W : Opens M} (h : U ≤ W) {k : ℕ} (hk : Module.finrank ℝ E ≤ k)
    (φ : compactlySupportedForms I U k) :
    toClosedOfFinrankLe I hk (extendByZero h k φ) =
      compactlySupportedClosedForms.extendByZero h k (toClosedOfFinrankLe I hk φ) := by
  apply Subtype.ext ∘ Subtype.ext
  simp only [coe_toClosedOfFinrankLe, coe_extendByZero,
    compactlySupportedClosedForms.coe_extendByZero]

namespace compactlySupportedDeRhamComplex

/-- The cochain map between compactly supported de Rham complexes given by extension by zero along
an inclusion `U ≤ W` of open subsets of a Hausdorff manifold. -/
def extendByZero {U W : Opens M} (h : U ≤ W) :
    compactlySupportedDeRhamComplex I U ⟶ compactlySupportedDeRhamComplex I W :=
  CochainComplex.ofHom
    (fun k ↦ (compactlySupportedDeRhamComplexXIso I k).hom ≫
      ModuleCat.ofHom (compactlySupportedForms.extendByZero h k) ≫
        (compactlySupportedDeRhamComplexXIso I k).inv)
    fun k ↦ by
      rw [← cancel_mono (compactlySupportedDeRhamComplexXIso I (M := W) (k + 1)).hom]
      simp only [Category.assoc, compactlySupportedDeRhamComplex_d, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id, compactlySupportedDeRhamComplex_d_assoc]
      ext φ : 2
      simpa using (compactlySupportedForms.mextDerivₗ_extendByZero h k
        ((compactlySupportedDeRhamComplexXIso I k).hom φ)).symm

/-- Under the canonical identifications of the objects, the cochain map is extension by zero of
compactly supported forms. -/
@[reassoc]
theorem extendByZero_f {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    (extendByZero (I := I) h).f k ≫ (compactlySupportedDeRhamComplexXIso I (M := W) k).hom =
      (compactlySupportedDeRhamComplexXIso I (M := U) k).hom ≫
        ModuleCat.ofHom (compactlySupportedForms.extendByZero h k) := by
  simp [extendByZero]

/-- The cochain map of extension by zero, on a form read through the canonical identification of
the degree-`k` object, is extension by zero of that form. -/
theorem extendByZero_f_inv_apply {U W : Opens M} (h : U ≤ W) (k : ℕ)
    (φ : compactlySupportedForms I U k) :
    (extendByZero (I := I) h).f k ((compactlySupportedDeRhamComplexXIso I k).inv φ) =
      (compactlySupportedDeRhamComplexXIso I k).inv
        (compactlySupportedForms.extendByZero h k φ) := by
  rw [(Iso.eq_comp_inv _).mpr (extendByZero_f h k)]
  simp

/-- Extension by zero from an open subset to itself is the identity cochain map. -/
@[simp]
theorem extendByZero_self (U : Opens M) : extendByZero (I := I) (le_refl U) = 𝟙 _ := by
  ext k : 1
  rw [← cancel_mono (compactlySupportedDeRhamComplexXIso I (M := U) k).hom, extendByZero_f,
    compactlySupportedForms.extendByZero_self]
  simp

/-- The cochain maps of extension by zero compose along `U ≤ V ≤ W`. -/
@[simp]
theorem extendByZero_comp_extendByZero {U V W : Opens M} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    extendByZero (I := I) h₁ ≫ extendByZero h₂ = extendByZero (h₁.trans h₂) := by
  ext k : 1
  rw [← cancel_mono (compactlySupportedDeRhamComplexXIso I (M := W) k).hom,
    HomologicalComplex.comp_f, Category.assoc, extendByZero_f, extendByZero_f_assoc,
    extendByZero_f]
  ext φ : 2
  simp

end compactlySupportedDeRhamComplex

namespace compactlySupportedDeRhamCohomology

/-- The map on compactly supported de Rham cohomology induced by extension by zero along an
inclusion `U ≤ W` of open subsets of a Hausdorff manifold. -/
def extendByZero {U W : Opens M} (h : U ≤ W) (k : ℕ) :
    compactlySupportedDeRhamCohomology I U k →ₗ[ℝ] compactlySupportedDeRhamCohomology I W k :=
  (HomologicalComplex.homologyMap (compactlySupportedDeRhamComplex.extendByZero h) k).hom

/-- Extension by zero sends the class of a compactly supported closed form to the class of its
extension by zero. -/
@[simp]
theorem extendByZero_mk {U W : Opens M} (h : U ≤ W) (k : ℕ)
    (φ : compactlySupportedClosedForms I U k) :
    extendByZero h k (mk I k φ) = mk I k (compactlySupportedClosedForms.extendByZero h k φ) := by
  rw [extendByZero, mk_eq_moduleCatHomologyClass, mk_eq_moduleCatHomologyClass]
  refine HomologicalComplex.homologyMap_moduleCatHomologyClass
    (Z' := compactlySupportedClosedForms I W k) _ _ _
    (compactlySupportedDeRhamComplex.extendByZero (I := I) h) _ _
    (compactlySupportedClosedForms.extendByZero h k) (fun φ ↦ ?_) φ
  have h' := ConcreteCategory.congr_hom
    ((Iso.eq_comp_inv _).mpr (compactlySupportedDeRhamComplex.extendByZero_f (I := I) h k))
    ((compactlySupportedDeRhamComplexXIso I k).inv (Submodule.inclusion
      (compactlySupportedClosedForms_le_compactlySupportedForms I k) φ))
  simp only [Category.assoc, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Iso.inv_hom_id_apply] at h'
  -- Both sides are the extension by zero of `φ`; the identification of objects is `Iso.refl`.
  exact h'.trans (congrArg (compactlySupportedDeRhamComplexXIso I k).inv.hom (Subtype.ext rfl))

/-- Extension by zero from an open subset to itself is the identity on compactly supported
cohomology. -/
@[simp]
theorem extendByZero_self (U : Opens M) (k : ℕ) :
    extendByZero (I := I) (le_refl U) k = LinearMap.id := by
  rw [extendByZero, compactlySupportedDeRhamComplex.extendByZero_self,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- Extending by zero in two steps along `U ≤ V ≤ W` is extending by zero from `U` to `W` on
compactly supported cohomology. -/
@[simp]
theorem extendByZero_extendByZero {U V W : Opens M} (h₁ : U ≤ V) (h₂ : V ≤ W) (k : ℕ)
    (c : compactlySupportedDeRhamCohomology I U k) :
    extendByZero h₂ k (extendByZero h₁ k c) = extendByZero (h₁.trans h₂) k c := by
  rw [extendByZero, extendByZero, extendByZero,
    ← compactlySupportedDeRhamComplex.extendByZero_comp_extendByZero h₁ h₂,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **A class that dies in a larger open set dies near a compact set.** Let `U ≤ W` be open subsets
of a Hausdorff manifold and let `c ∈ H^k_c(U)` extend by zero to the zero class on `W`. Then there
is a compact subset `K` of `W` such that `c` already extends by zero to the zero class on every open
set between `U` and `W` containing `K`: the support of a compactly supported primitive on `W`. -/
theorem exists_isCompact_forall_extendByZero_eq_zero {U W : Opens M} (h : U ≤ W) {k : ℕ}
    {c : compactlySupportedDeRhamCohomology I U k} (hc : extendByZero h k c = 0) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ W ∧
      ∀ (V : Opens M) (hUV : U ≤ V), V ≤ W → K ⊆ V → extendByZero hUV k c = 0 := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k c
  rw [extendByZero_mk, mk_eq_zero_iff] at hc
  cases k with
  | zero =>
    -- In degree zero there are no nonzero exact forms, so `φ = 0`.
    rw [exactCompactlySupportedForms_zero, Submodule.mem_bot] at hc
    have hφ : φ = 0 := compactlySupportedClosedForms.extendByZero_injective h 0 <| by
      rw [map_zero]
      exact Subtype.ext hc
    exact ⟨∅, isCompact_empty, Set.empty_subset _, fun V hUV _ _ ↦ by rw [hφ, map_zero, map_zero]⟩
  | succ k =>
    rw [exactCompactlySupportedForms_succ, Submodule.mem_map] at hc
    obtain ⟨ψ, hψ, hdψ⟩ := hc
    refine ⟨Subtype.val '' _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val,
      ((mem_compactlySupportedForms I).1 hψ).image continuous_subtypeVal,
      Subtype.coe_image_subset _ _, fun V hUV hVW hV ↦ ?_⟩
    -- The primitive `ψ` is supported in `V`, so it is the extension by zero of a form `χ` on `V`.
    obtain ⟨χ, hχ⟩ := (compactlySupportedForms.mem_range_extendByZero_iff hVW (φ := ⟨ψ, hψ⟩)).2
      fun x hx ↦ hV (Set.mem_image_of_mem _ hx)
    rw [extendByZero_mk, mk_eq_zero_iff, exactCompactlySupportedForms_succ]
    refine ⟨χ.val, χ.property, ?_⟩
    have hle := compactlySupportedClosedForms_le_compactlySupportedForms I (M := V) (k + 1)
    rw [← compactlySupportedForms.coe_mextDerivₗ, ← Submodule.coe_inclusion hle]
    -- Extension by zero to `W` is injective, and there both sides are `dψ`.
    refine congrArg Subtype.val (compactlySupportedForms.extendByZero_injective hVW (k + 1) ?_)
    rw [← compactlySupportedForms.mextDerivₗ_extendByZero, hχ,
      compactlySupportedClosedForms.inclusion_extendByZero,
      compactlySupportedForms.extendByZero_extendByZero,
      ← compactlySupportedClosedForms.inclusion_extendByZero]
    exact Subtype.ext ((compactlySupportedForms.coe_mextDerivₗ _ _ _).trans hdψ)

/-- Every compactly supported class in degree at least the model dimension is a finite sum of
classes extended by zero from the members of an arbitrary open cover. -/
theorem exists_sum_extendByZero [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {W : Opens M} [SigmaCompactSpace W] {ι : Type*} (U : ι → Opens M)
    (hU : ∀ i, U i ≤ W) (hcover : W ≤ iSup U) {n : ℕ} (hn : Module.finrank ℝ E ≤ n)
    (c : compactlySupportedDeRhamCohomology I W n) :
    ∃ s : Finset ι, ∃ d : ∀ i, compactlySupportedDeRhamCohomology I (U i) n,
      c = ∑ i ∈ s, extendByZero (hU i) n (d i) := by
  classical
  obtain ⟨φ, rfl⟩ := mk_surjective I n c
  let φc : compactlySupportedForms I W n :=
    ⟨φ.val, (compactlySupportedClosedForms_le_compactlySupportedForms I n) φ.property⟩
  obtain ⟨s, ψ, hψ⟩ := compactlySupportedForms.exists_sum_extendByZero U hU hcover n φc
  refine ⟨s, fun i ↦ mk I n (compactlySupportedForms.toClosedOfFinrankLe I hn (ψ i)), ?_⟩
  have hφ := congrArg (compactlySupportedForms.toClosedOfFinrankLe I hn) hψ
  simp only [map_sum, compactlySupportedForms.toClosedOfFinrankLe_extendByZero] at hφ
  have heq : compactlySupportedForms.toClosedOfFinrankLe I hn φc = φ :=
    Subtype.ext (compactlySupportedForms.coe_toClosedOfFinrankLe I hn φc)
  rw [heq] at hφ
  rw [hφ, map_sum]
  simp only [extendByZero_mk]

end compactlySupportedDeRhamCohomology

/-- The map induced on cohomology by the cochain map of extension by zero is extension by zero on
compactly supported cohomology. -/
theorem compactlySupportedDeRhamComplex.homologyMap_extendByZero {U W : Opens M} (h : U ≤ W)
    (k : ℕ) :
    HomologicalComplex.homologyMap (compactlySupportedDeRhamComplex.extendByZero (I := I) h) k =
      ModuleCat.ofHom (compactlySupportedDeRhamCohomology.extendByZero h k) :=
  (rfl)

/-! ### Compactly supported primitives from exactness near infinity

Let `U ≤ W` be open subsets whose difference `W \ U` stays in a compact set. A form `η` on `W`
whose restriction to `U` is exact, `η = dθ` on `U`, differs from a compactly supported form by an
exact form: for a smooth function `ρ` on `W` vanishing near `W \ U` and equal to one off a compact
set, the form `η - d(ρ θ)`, with `ρ θ` extended by zero from `U`, vanishes wherever `ρ` is
identically one. Hence `dη` is the exterior derivative of a compactly supported form. In degree
zero the same holds when `U` is preconnected and `η` is locally constant on `U`: then `η` is
constant on `U`, and subtracting that constant leaves a form supported in `W \ U`. -/

section ExactNearInfinity

omit [T2Space M]

open Topology

variable {U W : Opens M} (h : U ≤ W)

/-- **The exterior derivative of a cut-off primitive.** Let `θ` be a smooth form on an open
subset `U ≤ W` with `dθ = η` on `U`, for a smooth form `η` on `W`, and let `ρ` be a function on `W`
vanishing near every point of `W` outside `U`. At a point near which `ρ` is identically one, the
exterior derivative of the cut-off primitive `ρ θ`, extended by zero to `W`, is `η`. -/
theorem mextDeriv_extendByZero_smul_apply_of_eventuallyEq_one {ρ : W → ℝ}
    (hρU : ∀ x : W, (x : M) ∉ U → ∀ᶠ y in 𝓝 x, ρ y = 0) {k : ℕ} {η : SmoothForm I W ℝ (k + 1)}
    {θ : SmoothForm I U ℝ k}
    (hθ : mextDerivₗ I k θ = SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) η)
    {x : W} (hx : ρ =ᶠ[𝓝 x] 1) :
    mextDeriv (RoughForm.extendByZero W fun y : U ↦ ρ (Opens.inclusion h y) • θ.val y) x =
      η.val x := by
  -- Near `x` the function `ρ` is identically one, so `x` lies in `U`.
  have hxU : (x : M) ∈ U := by
    by_contra hxU
    obtain ⟨y, hy₀, hy₁⟩ := ((hρU x hxU).and hx).exists
    exact zero_ne_one (hy₀.symm.trans hy₁)
  obtain ⟨x, rfl⟩ : ∃ x' : U, Opens.inclusion h x' = x := ⟨⟨x, hxU⟩, rfl⟩
  -- On `U` near `x` the cut-off primitive is `θ`, so its exterior derivative is `dθ = η` at `x`.
  have hμ : ∀ᶠ y in 𝓝 x, (fun y : U ↦ ρ (Opens.inclusion h y) • θ.val y) y = θ.val y := by
    filter_upwards [(continuous_inclusion h).continuousAt.eventually hx] with y hy
    rw [hy, Pi.one_apply, one_smul]
  have hdθ : mextDeriv θ.val x = η.val (Opens.inclusion h x) := by
    rw [← mextDerivₗ_apply, hθ, SmoothForm.coe_mpullback, mpullback_inclusion_apply]
  rw [← mpullback_inclusion_apply h
      (mextDeriv (RoughForm.extendByZero W fun y : U ↦ ρ (Opens.inclusion h y) • θ.val y)),
    mpullback_inclusion_mextDeriv,
    RoughForm.mpullback_inclusion_extendByZero, mextDeriv_congr_of_eventuallyEq hμ, hdθ]

/-- Let `ρ` be a smooth function on `W` that vanishes near every point of `W` outside `U` and
such that `1 - ρ` has compact support. If a smooth form `η` on `W` is exact on `U`, then `dη` is
the exterior derivative of a compactly supported form on `W`. -/
theorem mextDerivₗ_mem_exactCompactlySupportedForms_of_mpullback_mem_exactForms {ρ : W → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρU : ∀ x : W, (x : M) ∉ U → ∀ᶠ y in 𝓝 x, ρ y = 0)
    (hρc : HasCompactSupport fun x ↦ 1 - ρ x) {k : ℕ} {η : SmoothForm I W ℝ (k + 1)}
    (hη : SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) η ∈
      exactForms I U (k + 1)) :
    mextDerivₗ I (k + 1) η ∈ exactCompactlySupportedForms I W (k + 2) := by
  rw [exactForms_succ] at hη
  obtain ⟨θ, hθ⟩ := hη
  -- The cut-off primitive `ρ θ`, extended by zero from `U` to `W`.
  let μ : SmoothForm I W ℝ k :=
    ⟨RoughForm.extendByZero W fun y : U ↦ ρ (Opens.inclusion h y) • θ.val y,
      (θ.isSmoothForm.extendByZero_smul h hρ hρU).mem_smoothBundleForms⟩
  rw [exactCompactlySupportedForms_succ]
  refine ⟨η - mextDerivₗ I k μ, (mem_compactlySupportedForms I).mpr ?_, ?_⟩
  · refine hρc.of_isClosed_subset (_root_.isClosed_tsupport _) <| closure_minimal (fun x hx ↦ ?_)
      (isClosed_tsupport _)
    by_contra hxρ
    -- Near `x` the function `ρ` is identically one, so there `dμ = η`.
    have hρ1 : ρ =ᶠ[𝓝 x] 1 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxρ).mono fun y hy ↦ (sub_eq_zero.mp hy).symm
    apply hx
    rw [Submodule.coe_sub, mextDerivₗ_apply, Pi.sub_apply,
      mextDeriv_extendByZero_smul_apply_of_eventuallyEq_one h hρU hθ hρ1, sub_self]
    -- The two zeros are the zero of the fibre and the value of the zero form at `x`.
    rfl
  · rw [map_sub, ← LinearMap.comp_apply (mextDerivₗ I (k + 1)), mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply, sub_zero]

/-- Let `U ≤ W` be open subsets such that the points of `W` outside `U` form a compact set, with
`U` preconnected. If a smooth function `η` on `W` is locally constant on `U`, then its differential
`dη` is the differential of a compactly supported function on `W`. -/
theorem mextDerivₗ_mem_exactCompactlySupportedForms_of_mpullback_mem_closedForms
    [PreconnectedSpace U] (hU : IsCompact {x : W | (x : M) ∉ U}) {η : SmoothForm I W ℝ 0}
    (hη : SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) η ∈
      closedForms I U 0) :
    mextDerivₗ I 0 η ∈ exactCompactlySupportedForms I W 1 := by
  obtain ⟨c, hc⟩ := ((mem_closedForms_zero_iff I _).mp hη).exists_eq_const
  -- At points of `U`, the function of `η` takes the value `c`.
  refine mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const I (c := c) hU
    (U.isOpen.preimage continuous_subtypeVal).isClosed_compl fun x hxU ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x' : U, Opens.inclusion h x' = x := ⟨⟨x, not_not.mp hxU⟩, rfl⟩
  have hcx := congrFun hc x
  simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply, Function.const_apply] at hcx
  exact hcx

end ExactNearInfinity

end ClosedForms

/-! ### Extension by zero into the whole manifold

Extension by zero is defined between open subsets of `M`. To extend from an open subset `U` into
`M` itself, extend to the open subset `⊤` and identify `⊤` with `M` through its inclusion
`Diffeomorph.ofTop`. -/

section Top

namespace compactlySupportedDeRhamCohomology

section

variable [IsManifold I 2 M]

/-- Extension by zero from an open subset `U` of a Hausdorff manifold `M` into `M` itself, on
compactly supported cohomology: extension by zero to the open subset `⊤`, identified with `M`
through its inclusion. -/
def extendByZeroTop (U : Opens M) (k : ℕ) :
    compactlySupportedDeRhamCohomology I U k →ₗ[ℝ] compactlySupportedDeRhamCohomology I M k :=
  (equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) k).symm.toLinearMap ∘ₗ extendByZero le_top k

/-- Under the identification of the open subset `⊤` with `M`, extension by zero into `M` is
extension by zero into `⊤`. -/
theorem equivOfDiffeomorph_extendByZeroTop (U : Opens M) (k : ℕ)
    (x : compactlySupportedDeRhamCohomology I U k) :
    equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) k (extendByZeroTop U k x) =
      extendByZero le_top k x := by
  rw [extendByZeroTop, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- Extending by zero from `U` to `V` and then into `M` is extending by zero from `U` into `M`. -/
@[simp]
theorem extendByZeroTop_extendByZero {U V : Opens M} (h : U ≤ V) (k : ℕ)
    (c : compactlySupportedDeRhamCohomology I U k) :
    extendByZeroTop V k (extendByZero h k c) = extendByZeroTop U k c :=
  (equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) k).injective <| by
    simp only [equivOfDiffeomorph_extendByZeroTop, extendByZero_extendByZero]

/-- **A class that dies in `M` dies near a compact set.** If `c ∈ H^k_c(U)` extends by zero to the
zero class on `M`, then there is a compact set `K` such that `c` already extends by zero to the zero
class on every open set containing `U` and `K`. -/
theorem exists_isCompact_forall_extendByZero_eq_zero_of_extendByZeroTop_eq_zero {U : Opens M}
    {k : ℕ} {c : compactlySupportedDeRhamCohomology I U k} (hc : extendByZeroTop U k c = 0) :
    ∃ K : Set M, IsCompact K ∧
      ∀ (V : Opens M) (hUV : U ≤ V), K ⊆ V → extendByZero hUV k c = 0 := by
  obtain ⟨K, hK, -, h⟩ := exists_isCompact_forall_extendByZero_eq_zero (le_top : U ≤ ⊤) (c := c)
    (by rw [← equivOfDiffeomorph_extendByZeroTop, hc, map_zero])
  exact ⟨K, hK, fun V hUV hKV ↦ h V hUV le_top hKV⟩

/-- Extension by zero into `M` sends the class of a compactly supported closed form on `U` to the
class of the pullback, along the identification of `M` with the open subset `⊤`, of its extension
by zero to `⊤`. -/
@[simp]
theorem extendByZeroTop_mk (U : Opens M) (k : ℕ) (φ : compactlySupportedClosedForms I U k) :
    extendByZeroTop U k (mk I k φ) =
      mk I k (compactlySupportedClosedForms.mpullback (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm
        (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm.contMDiff
        (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm.toHomeomorph.isProperMap k
        (compactlySupportedClosedForms.extendByZero le_top k φ)) := by
  rw [extendByZeroTop, LinearMap.comp_apply, extendByZero_mk, LinearEquiv.coe_toLinearMap,
    equivOfDiffeomorph_symm_apply]
  exact map_mk _ _ _ k _

/-- The class of a compactly supported closed form on `M` supported in an open subset `U` comes from
`H^k_c(U)` by extension by zero. -/
theorem mk_mem_range_extendByZeroTop (U : Opens M) {k : ℕ}
    (φ : compactlySupportedClosedForms I M k)
    (hφ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val.val ⊆ U) :
    mk I k φ ∈ LinearMap.range (extendByZeroTop U k) := by
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  let ψ := compactlySupportedClosedForms.mpullback Φ Φ.contMDiff Φ.toHomeomorph.isProperMap k φ
  have hψ : (ψ : SmoothForm I (⊤ : Opens M) ℝ k).val = mpullback I I Φ φ.val.val :=
    compactlySupportedClosedForms.coe_coe_mpullback _ _ _ k φ
  have hψc := compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property
  -- The pullback of `φ` to `⊤` is supported in `U`, so it is an extension by zero from `U`.
  obtain ⟨χ, hχ⟩ := (compactlySupportedForms.mem_range_extendByZero_iff (le_top : U ≤ ⊤)
    (φ := ⟨ψ.val, hψc⟩)).mpr <| by
    dsimp only
    rw [hψ]
    refine (RoughForm.tsupport_mpullback_subset_preimage Φ.continuous _).trans fun x hx ↦ ?_
    simpa [Φ, Diffeomorph.coe_ofTop] using hφ hx
  -- The form `χ` is closed, since its extension by zero is.
  have hdχ : compactlySupportedForms.mextDerivₗ I U k χ = 0 :=
    compactlySupportedForms.extendByZero_injective (le_top : U ≤ ⊤) (k + 1) <| by
      rw [map_zero, ← compactlySupportedForms.mextDerivₗ_extendByZero, hχ]
      refine Subtype.ext ?_
      rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
      exact (mem_closedForms_iff_mextDerivₗ_eq_zero I ψ.val).mp
        (compactlySupportedClosedForms_le_closedForms I k ψ.property)
  refine ⟨mk I k ⟨χ.val, (mem_compactlySupportedClosedForms I).mpr
    ⟨χ.property, (mem_closedForms_iff_mextDerivₗ_eq_zero I χ.val).mpr
      (by simpa using congrArg Subtype.val hdχ)⟩⟩, ?_⟩
  rw [← (equivOfDiffeomorph Φ k).injective.eq_iff, equivOfDiffeomorph_extendByZeroTop,
    extendByZero_mk, equivOfDiffeomorph_mk]
  refine congrArg (mk I k) (Subtype.ext (Subtype.ext ?_))
  rw [compactlySupportedClosedForms.coe_extendByZero,
    ← compactlySupportedForms.coe_extendByZero (le_top : U ≤ ⊤), hχ]

end

/-- In the top degree, a submodule of `H^n_c(M)` containing the classes from every member of a
family of open subsets covering `M` is everything: every class is a finite sum of extensions by zero
from members of the family (`exists_sum_extendByZero`). -/
theorem eq_top_of_forall_range_extendByZeroTop_le [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [SigmaCompactSpace M] {n : ℕ} (hn : Module.finrank ℝ E ≤ n)
    {K : Submodule ℝ (compactlySupportedDeRhamCohomology I M n)} (V : M → Opens M)
    (hxV : ∀ x, x ∈ V x) (hK : ∀ x, LinearMap.range (extendByZeroTop (V x) n) ≤ K) : K = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨s, d, hd⟩ := exists_sum_extendByZero V (fun _ ↦ le_top)
    (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩) hn
    (equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) n y)
  have hy : y = ∑ i ∈ s, extendByZeroTop (V i) n (d i) :=
    (equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) n).injective <| by
      rw [hd, map_sum]
      simp only [equivOfDiffeomorph_extendByZeroTop]
  exact hy ▸ K.sum_mem fun i _ ↦ hK i ⟨d i, rfl⟩

end compactlySupportedDeRhamCohomology

end Top

end TauCeti
