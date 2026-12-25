/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.Endomorphism.Herr.Basic
public import TauCeti.Algebra.Homology.Endomorphism.SubOneComplex
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.Projection.LeftInverse
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The comparison of the `(φ, γ)` and `(ψ, γ)` Herr complexes

Let `φ`, `ψ` and `γ` be linear endomorphisms of a module `M`, with `ψ ∘ φ = id` and with `γ`
commuting with `φ` and with `ψ`. The composite `φ ∘ ψ` is not assumed to be the identity. The
Herr complexes of `(φ, γ)` and of `(ψ, γ)` are related by the map of complexes

`F⁰ = id`, `F¹ (a, b) = (-ψ a, b)`, `F² c = -ψ c`.

It is surjective in each degree, and its kernel is the two-term complex `ker ψ --(γ - 1)--> ker ψ`
in degrees `1` and `2`. Hence `F` is a quasi-isomorphism exactly when `γ - 1` is bijective on
`ker ψ`.

In that case `F` is a homotopy equivalence, with an explicit inverse. Let `P = id - φ ∘ ψ` be the
projector onto `ker ψ`, and let `q` be `P` followed by the inverse of `γ - 1` on `ker ψ`. Then

`S⁰ = id`, `S¹ (a, b) = (-φ a - q b, b)`, `S² c = -φ c`

is a map of complexes with `F ∘ S = id`, and `id - S ∘ F = d H + H d` for the homotopy `H` with
`H² c = (q c, 0)` and `H¹ = 0`.

For a `(φ, Γ)`-module over the Robba ring this compares the complex computing Galois cohomology
with the one built from `ψ`, through which Iwasawa cohomology and finiteness are studied; there
the bijectivity of `γ - 1` on `ker ψ` is a theorem about the module.

## Main definitions

* `Module.End.herrComparison`: the map `F`.
* `Module.End.herrKernelι`: the inclusion of the complex `ker ψ --(γ - 1)--> ker ψ`.
* `Module.End.herrResolvent`: the operator `q`.
* `Module.End.herrSection`: the map `S`.
* `Module.End.herrHomotopy`: the homotopy `H` from `id` to `S ∘ F`.
* `Module.End.herrHomotopyEquiv`: the resulting homotopy equivalence. Mathlib's
  `HomotopyEquiv.toHomologyIso` turns it into isomorphisms on cohomology.

## Main results

* `Module.End.shortExact_herrKernel`: the kernel of `F` is `ker ψ --(γ - 1)--> ker ψ`.
* `Module.End.quasiIso_herrComparison_iff`: `F` is a quasi-isomorphism exactly when `γ - 1` is
  bijective on `ker ψ`.
* `Module.End.eq_herrResolvent_iff`: `q` is the only operator with values in `ker ψ` and
  `(γ - 1) ∘ q = P`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  (φ, Γ)-modules*, J. Amer. Math. Soc. 27 (2014), Proposition 2.3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Module.End

variable {C : Type u} [Ring C] {M : Type v} [AddCommGroup M] [Module C M]
  {φ ψ γ : Module.End C M} (hφγ : Commute φ γ) (hψγ : Commute ψ γ)
  (hψφ : ψ ∘ₗ φ = LinearMap.id)

section Comparison

/-- The comparison `F` of Herr short complexes, with components `id`, `(a, b) ↦ (-ψ a, b)` and
`c ↦ -ψ c`. -/
def herrShortComplexComparison :
    φ.herrShortComplex γ hφγ ⟶ ψ.herrShortComplex γ hψγ where
  τ₁ := 𝟙 _
  τ₂ := ModuleCat.ofHom ((-ψ).prodMap LinearMap.id)
  τ₃ := ModuleCat.ofHom (-ψ)
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : M) ↦ ?_)
    have h : ψ (φ x) = x := LinearMap.congr_fun hψφ x
    simp [h]
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : M × M) ↦ ?_)
    have h : ψ (φ x.2) = x.2 := LinearMap.congr_fun hψφ x.2
    have h' : ψ (γ x.1) = γ (ψ x.1) := LinearMap.congr_fun hψγ.eq x.1
    simp [h, h']
    abel

/-- The first component of `herrShortComplexComparison` is the identity. -/
@[simp]
theorem herrShortComplexComparison_τ₁ :
    (herrShortComplexComparison hφγ hψγ hψφ).τ₁ = 𝟙 (ModuleCat.of C M) :=
  (rfl)

/-- The middle component of `herrShortComplexComparison` is `(a, b) ↦ (-ψ a, b)`. -/
@[simp]
theorem herrShortComplexComparison_τ₂ :
    (herrShortComplexComparison hφγ hψγ hψφ).τ₂ =
      ModuleCat.ofHom ((-ψ).prodMap LinearMap.id) :=
  (rfl)

/-- The last component of `herrShortComplexComparison` is `-ψ`. -/
@[simp]
theorem herrShortComplexComparison_τ₃ :
    (herrShortComplexComparison hφγ hψγ hψφ).τ₃ = ModuleCat.ofHom (-ψ) :=
  (rfl)

/-- The comparison `F : C_{φ,γ} ⟶ C_{ψ,γ}` of Herr complexes for a left inverse `ψ` of `φ`: it is
the identity in degree `0`, `(a, b) ↦ (-ψ a, b)` in degree `1` and `c ↦ -ψ c` in degree `2`. -/
noncomputable def herrComparison : φ.herrComplex γ hφγ ⟶ ψ.herrComplex γ hψγ :=
  ShortComplex.threeTermMap (herrShortComplexComparison hφγ hψγ hψφ)

/-- The degree-`0` component of `herrComparison` is the identity. -/
@[simp]
theorem herrComparison_f₀ : (herrComparison hφγ hψγ hψφ).f 0 =
    (φ.herrShortComplex γ hφγ).threeTermXIso₀.hom ≫
      (ψ.herrShortComplex γ hψγ).threeTermXIso₀.inv := by
  simp [herrComparison]

/-- The degree-`1` component of `herrComparison` is `(a, b) ↦ (-ψ a, b)`. -/
@[simp]
theorem herrComparison_f₁ : (herrComparison hφγ hψγ hψφ).f 1 =
    (φ.herrShortComplex γ hφγ).threeTermXIso₁.hom ≫
      ModuleCat.ofHom ((-ψ).prodMap LinearMap.id) ≫
        (ψ.herrShortComplex γ hψγ).threeTermXIso₁.inv := by
  simp [herrComparison]

/-- The degree-`2` component of `herrComparison` is `-ψ`. -/
@[simp]
theorem herrComparison_f₂ : (herrComparison hφγ hψγ hψφ).f 2 =
    (φ.herrShortComplex γ hφγ).threeTermXIso₂.hom ≫ ModuleCat.ofHom (-ψ) ≫
      (ψ.herrShortComplex γ hψγ).threeTermXIso₂.inv := by
  simp [herrComparison]

/-- The comparison of Herr complexes is natural in the module with its three operators. -/
@[reassoc]
theorem herrComplexMap_comp_herrComparison {N : Type v} [AddCommGroup N] [Module C N]
    {φ' ψ' γ' : Module.End C N} (hφγ' : Commute φ' γ') (hψγ' : Commute ψ' γ')
    (hψφ' : ψ' ∘ₗ φ' = LinearMap.id) (f : M →ₗ[C] N) (hfφ : f ∘ₗ φ = φ' ∘ₗ f)
    (hfψ : f ∘ₗ ψ = ψ' ∘ₗ f) (hfγ : f ∘ₗ γ = γ' ∘ₗ f) :
    herrComplexMap hφγ hφγ' f hfφ hfγ ≫ herrComparison hφγ' hψγ' hψφ' =
      herrComparison hφγ hψγ hψφ ≫ herrComplexMap hψγ hψγ' f hfψ hfγ := by
  have h (x : M) : f (ψ x) = ψ' (f x) := LinearMap.congr_fun hfψ x
  apply ShortComplex.from_threeTerm_hom_ext
  · simp
  all_goals
    simp only [HomologicalComplex.comp_f, herrComplexMap_f₁, herrComplexMap_f₂,
      herrComparison_f₁, herrComparison_f₂, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
    congr 3
    ext x <;> simp [h]

end Comparison

section Kernel

/-- The inclusion of the complex `ker ψ --(γ - 1)--> ker ψ`, in degrees `1` and `2`, into the Herr
complex of `(φ, γ)`: it is `x ↦ (x, 0)` in degree `1` and `x ↦ x` in degree `2`. -/
noncomputable def herrKernelι :
    (restrictKer hψγ).subOneComplex (show (ComplexShape.up ℤ).Rel 1 2 by simp) ⟶
      φ.herrComplex γ hφγ :=
  (restrictKer hψγ).subOneComplexDesc _
    (ModuleCat.ofHom (LinearMap.inl C M M ∘ₗ (LinearMap.ker ψ).subtype) ≫
      (φ.herrShortComplex γ hφγ).threeTermXIso₁.inv)
    (ModuleCat.ofHom (LinearMap.ker ψ).subtype ≫ (φ.herrShortComplex γ hφγ).threeTermXIso₂.inv)
    (by
      rw [ShortComplex.threeTerm_d₁₂]
      ext x
      simp)
    fun k hk ↦ (ShortComplex.isZero_threeTerm_X _ k (by simp at hk; lia) (by simp at hk; lia)
      (by simp at hk; lia)).eq_of_tgt _ _

/-- The degree-`1` component of `herrKernelι` is `x ↦ (x, 0)`. -/
@[simp]
theorem herrKernelι_f₁ : (herrKernelι hφγ hψγ).f 1 =
    ((restrictKer hψγ).subOneComplexXIso₀ _).hom ≫
      ModuleCat.ofHom (LinearMap.inl C M M ∘ₗ (LinearMap.ker ψ).subtype) ≫
        (φ.herrShortComplex γ hφγ).threeTermXIso₁.inv :=
  subOneComplexDesc_f₀ _ _ _ _ _ _

/-- The degree-`2` component of `herrKernelι` is the inclusion of `ker ψ`. -/
@[simp]
theorem herrKernelι_f₂ : (herrKernelι hφγ hψγ).f 2 =
    ((restrictKer hψγ).subOneComplexXIso₁ _).hom ≫ ModuleCat.ofHom (LinearMap.ker ψ).subtype ≫
      (φ.herrShortComplex γ hφγ).threeTermXIso₂.inv :=
  subOneComplexDesc_f₁ _ _ _ _ _ _

include hψφ in
/-- The degree-`1` part of the kernel of the Herr comparison. -/
private theorem shortExact_herrKernel_one :
    ∃ w, (ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl C M M ∘ₗ (LinearMap.ker ψ).subtype))
      (ModuleCat.ofHom ((-ψ).prodMap (LinearMap.id : M →ₗ[C] M))) w).ShortExact := by
  refine ⟨by ext x <;> simp, ModuleCat.shortComplex_shortExact _ (fun x ↦ ⟨fun h ↦ ?_, ?_⟩)
    (fun x y h ↦ Subtype.ext (by simpa using congrArg Prod.fst h)) fun x ↦ ⟨(-φ x.1, x.2), ?_⟩⟩
  · replace h : ψ x.1 = 0 ∧ x.2 = 0 := by simpa [Prod.ext_iff] using h
    exact ⟨⟨x.1, h.1⟩, by simp [Prod.ext_iff, h.2]⟩
  · rintro ⟨y, rfl⟩
    simp [Prod.ext_iff]
  · have h : ψ (φ x.1) = x.1 := LinearMap.congr_fun hψφ x.1
    simp [h]

include hψφ in
/-- The degree-`2` part of the kernel of the Herr comparison. -/
private theorem shortExact_herrKernel_two :
    ∃ w, (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker ψ).subtype)
      (ModuleCat.ofHom (-ψ)) w).ShortExact := by
  refine ⟨by ext x; simp, ModuleCat.shortComplex_shortExact _ (fun x ↦ ⟨fun h ↦ ?_, ?_⟩)
    Subtype.val_injective fun x ↦ ⟨-φ x, ?_⟩⟩
  · replace h : ψ x = 0 := by simpa using h
    exact ⟨⟨x, h⟩, by simp⟩
  · rintro ⟨y, rfl⟩
    simp
  · have h : ψ (φ x) = x := LinearMap.congr_fun hψφ x
    simp [h]

/-- The comparison of Herr complexes vanishes on `ker ψ --(γ - 1)--> ker ψ`. -/
@[reassoc (attr := simp)]
theorem herrKernelι_comp_herrComparison :
    herrKernelι hφγ hψγ ≫ herrComparison hφγ hψγ hψφ = 0 := by
  obtain ⟨w₁, -⟩ := shortExact_herrKernel_one hψφ
  obtain ⟨w₂, -⟩ := shortExact_herrKernel_two hψφ
  ext n : 1
  by_cases h₁ : n = 1
  · subst h₁
    simp [-ModuleCat.ofHom_comp, reassoc_of% w₁]
  by_cases h₂ : n = 2
  · subst h₂
    simp [reassoc_of% w₂]
  · exact ((restrictKer hψγ).isZero_subOneComplex_X _ n h₁ h₂).eq_of_src _ _

/-- **The kernel of the Herr comparison.** The sequence of complexes
`0 ⟶ (ker ψ --(γ - 1)--> ker ψ) ⟶ C_{φ,γ} ⟶ C_{ψ,γ} ⟶ 0` is short exact. -/
theorem shortExact_herrKernel :
    (ShortComplex.mk _ _ (herrKernelι_comp_herrComparison hφγ hψγ hψφ)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  by_cases h₁ : n = 1
  · subst h₁
    obtain ⟨w, hw⟩ := shortExact_herrKernel_one hψφ
    refine ShortComplex.shortExact_of_iso ?_ hw
    exact ShortComplex.isoMk
      ((restrictKer hψγ).subOneComplexXIso₀ _).symm
      (φ.herrShortComplex γ hφγ).threeTermXIso₁.symm
      (ψ.herrShortComplex γ hψγ).threeTermXIso₁.symm (by simp [-ModuleCat.ofHom_comp])
      (by simp)
  by_cases h₂ : n = 2
  · subst h₂
    obtain ⟨w, hw⟩ := shortExact_herrKernel_two hψφ
    refine ShortComplex.shortExact_of_iso ?_ hw
    exact ShortComplex.isoMk
      ((restrictKer hψγ).subOneComplexXIso₁ _).symm
      (φ.herrShortComplex γ hφγ).threeTermXIso₂.symm
      (ψ.herrShortComplex γ hψγ).threeTermXIso₂.symm (by simp [-ModuleCat.ofHom_comp])
      (by simp)
  have hX := (restrictKer hψγ).isZero_subOneComplex_X (by simp) n h₁ h₂
  -- Outside degrees `1` and `2` the comparison is an isomorphism.
  have hF : IsIso ((herrComparison hφγ hψγ hψφ).f n) := by
    by_cases h₀ : n = 0
    · subst h₀
      rw [herrComparison_f₀]
      infer_instance
    · exact (ShortComplex.isZero_threeTerm_X _ n h₀ h₁ h₂).isIso
        (ShortComplex.isZero_threeTerm_X _ n h₀ h₁ h₂) _
  exact
    { exact := (ShortComplex.exact_iff_mono _ (hX.eq_of_src _ _)).mpr
        (inferInstanceAs (Mono ((herrComparison hφγ hψγ hψφ).f n)))
      mono_f := ⟨fun _ _ _ ↦ hX.eq_of_tgt _ _⟩
      epi_g := inferInstanceAs (Epi ((herrComparison hφγ hψγ hψφ).f n)) }

/-- The comparison of Herr complexes is a quasi-isomorphism exactly when `γ - 1` is bijective on
the kernel of `ψ`. -/
theorem quasiIso_herrComparison_iff :
    QuasiIso (herrComparison hφγ hψγ hψφ) ↔ Function.Bijective ⇑(restrictKer hψγ - 1) :=
  (shortExact_herrKernel hφγ hψγ hψφ).quasiIso_g_iff.trans
    ((restrictKer hψγ).acyclic_subOneComplex_iff _)

end Kernel

section Resolvent

variable (hγ : Function.Bijective ⇑(restrictKer hψγ - 1))

/-- The operator `q` of the Herr comparison: the projection onto `ker ψ` along `range φ`, which is
`id - φ ∘ ψ`, followed by the inverse of `γ - 1` on `ker ψ`. -/
noncomputable def herrResolvent : Module.End C M :=
  (LinearMap.ker ψ).subtype ∘ₗ (LinearEquiv.ofBijective _ hγ).symm.toLinearMap ∘ₗ
    (LinearMap.ker ψ).projectionOnto (LinearMap.range φ)
      (LinearMap.isCompl_range_ker_of_leftInverse (LinearMap.congr_fun hψφ)).symm

/-- `herrResolvent` applied to a vector, in terms of the inverse of `γ - 1` on `ker ψ`. -/
private theorem herrResolvent_apply (x : M) : herrResolvent hψγ hψφ hγ x =
    ((LinearEquiv.ofBijective _ hγ).symm ((LinearMap.ker ψ).projectionOnto (LinearMap.range φ)
      (LinearMap.isCompl_range_ker_of_leftInverse (LinearMap.congr_fun hψφ)).symm x) : M) :=
  (rfl)

/-- The operator `q` takes values in the kernel of `ψ`. -/
theorem comp_herrResolvent_eq_zero : ψ ∘ₗ herrResolvent hψγ hψφ hγ = 0 :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, herrResolvent_apply]
    exact LinearMap.mem_ker.mp (Submodule.coe_mem _)

/-- `ψ (q x) = 0`. -/
@[simp]
theorem apply_herrResolvent_eq_zero (x : M) : ψ (herrResolvent hψγ hψφ hγ x) = 0 :=
  LinearMap.congr_fun (comp_herrResolvent_eq_zero hψγ hψφ hγ) x

/-- `(γ - 1) ∘ q` is the projector `id - φ ∘ ψ`. -/
theorem sub_one_comp_herrResolvent :
    (γ - 1) ∘ₗ herrResolvent hψγ hψφ hγ = LinearMap.id - φ ∘ₗ ψ :=
  LinearMap.ext fun x ↦ by
    have h (y : LinearMap.ker ψ) : (γ - 1) (y : M) = ((restrictKer hψγ - 1) y : M) := by simp
    rw [LinearMap.comp_apply, herrResolvent_apply, h, LinearEquiv.apply_ofBijective_symm_apply,
      Submodule.coe_projectionOnto_apply, LinearMap.projection_ker_range_of_comp_eq_id hψφ]

/-- `γ (q x) - q x = x - φ (ψ x)`. -/
@[simp]
theorem apply_herrResolvent_sub_herrResolvent (x : M) :
    γ (herrResolvent hψγ hψφ hγ x) - herrResolvent hψγ hψφ hγ x = x - φ (ψ x) :=
  LinearMap.congr_fun (sub_one_comp_herrResolvent hψγ hψφ hγ) x

/-- The operator `q` is the only one with values in `ker ψ` whose composite with `γ - 1` is the
projector `id - φ ∘ ψ`. -/
theorem eq_herrResolvent_iff {q : Module.End C M} :
    q = herrResolvent hψγ hψφ hγ ↔ ψ ∘ₗ q = 0 ∧ (γ - 1) ∘ₗ q = LinearMap.id - φ ∘ₗ ψ := by
  refine ⟨?_, fun ⟨h₀, h₁⟩ ↦ LinearMap.ext fun x ↦ ?_⟩
  · rintro rfl
    exact ⟨comp_herrResolvent_eq_zero hψγ hψφ hγ, sub_one_comp_herrResolvent hψγ hψφ hγ⟩
  · refine congrArg Subtype.val (hγ.injective (a₁ := ⟨q x, LinearMap.congr_fun h₀ x⟩)
      (a₂ := ⟨herrResolvent hψγ hψφ hγ x, apply_herrResolvent_eq_zero hψγ hψφ hγ x⟩)
      (Subtype.ext ?_))
    simpa using LinearMap.congr_fun (h₁.trans (sub_one_comp_herrResolvent hψγ hψφ hγ).symm) x

/-- The operator `q` vanishes on the range of `φ`. -/
theorem herrResolvent_comp_eq_zero : herrResolvent hψγ hψφ hγ ∘ₗ φ = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp [herrResolvent_apply,
    Submodule.projectionOnto_apply_of_mem_right _ (LinearMap.mem_range_self φ x)]

/-- `q (φ x) = 0`. -/
@[simp]
theorem herrResolvent_apply_apply_eq_zero (x : M) : herrResolvent hψγ hψφ hγ (φ x) = 0 :=
  LinearMap.congr_fun (herrResolvent_comp_eq_zero hψγ hψφ hγ) x

include hφγ in
/-- `q ∘ (γ - 1)` is the projector `id - φ ∘ ψ`. -/
theorem herrResolvent_comp_sub_one :
    herrResolvent hψγ hψφ hγ ∘ₗ (γ - 1) = LinearMap.id - φ ∘ₗ ψ := by
  have hP := LinearMap.projection_ker_range_of_comp_eq_id hψφ
  have h : (LinearMap.ker ψ).projectionOnto (LinearMap.range φ)
        (LinearMap.isCompl_range_ker_of_leftInverse (LinearMap.congr_fun hψφ)).symm ∘ₗ (γ - 1) =
      (restrictKer hψγ - 1) ∘ₗ (LinearMap.ker ψ).projectionOnto (LinearMap.range φ)
        (LinearMap.isCompl_range_ker_of_leftInverse (LinearMap.congr_fun hψφ)).symm := by
    ext x
    have h₁ (y : M) : φ (γ y) = γ (φ y) := LinearMap.congr_fun hφγ.eq y
    have h₂ (y : M) : ψ (γ y) = γ (ψ y) := LinearMap.congr_fun hψγ.eq y
    simp [hP, h₁, h₂]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, herrResolvent_apply, ← LinearMap.comp_apply _ (γ - 1), h,
    LinearMap.comp_apply, LinearEquiv.ofBijective_symm_apply_apply,
    Submodule.coe_projectionOnto_apply, hP]

include hφγ in
/-- `q (γ x) - q x = x - φ (ψ x)`. -/
@[simp]
theorem herrResolvent_apply_sub_herrResolvent (x : M) :
    herrResolvent hψγ hψφ hγ (γ x) - herrResolvent hψγ hψφ hγ x = x - φ (ψ x) :=
  (map_sub _ _ _).symm.trans
    (LinearMap.congr_fun (herrResolvent_comp_sub_one hφγ hψγ hψφ hγ) x)

end Resolvent

section Section

variable (hγ : Function.Bijective ⇑(restrictKer hψγ - 1))

/-- The section `S` of Herr short complexes, with components `id`, `(a, b) ↦ (-φ a - q b, b)` and
`c ↦ -φ c`. -/
noncomputable def herrShortComplexSection :
    ψ.herrShortComplex γ hψγ ⟶ φ.herrShortComplex γ hφγ where
  τ₁ := 𝟙 _
  τ₂ := ModuleCat.ofHom ((-(φ ∘ₗ LinearMap.fst C M M) -
    herrResolvent hψγ hψφ hγ ∘ₗ LinearMap.snd C M M).prod (LinearMap.snd C M M))
  τ₃ := ModuleCat.ofHom (-φ)
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : M) ↦ ?_)
    simp [herrResolvent_apply_sub_herrResolvent hφγ]
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : M × M) ↦ ?_)
    have h : γ (herrResolvent hψγ hψφ hγ x.2) = x.2 - φ (ψ x.2) + herrResolvent hψγ hψφ hγ x.2 :=
      sub_eq_iff_eq_add.mp (apply_herrResolvent_sub_herrResolvent hψγ hψφ hγ x.2)
    have h' : φ (γ x.1) = γ (φ x.1) := LinearMap.congr_fun hφγ.eq x.1
    simp [h, h']
    abel

/-- The first component of `herrShortComplexSection` is the identity. -/
@[simp]
theorem herrShortComplexSection_τ₁ :
    (herrShortComplexSection hφγ hψγ hψφ hγ).τ₁ = 𝟙 (ModuleCat.of C M) :=
  (rfl)

/-- The middle component of `herrShortComplexSection` is `(a, b) ↦ (-φ a - q b, b)`. -/
@[simp]
theorem herrShortComplexSection_τ₂ :
    (herrShortComplexSection hφγ hψγ hψφ hγ).τ₂ =
      ModuleCat.ofHom ((-(φ ∘ₗ LinearMap.fst C M M) -
        herrResolvent hψγ hψφ hγ ∘ₗ LinearMap.snd C M M).prod (LinearMap.snd C M M)) :=
  (rfl)

/-- The last component of `herrShortComplexSection` is `-φ`. -/
@[simp]
theorem herrShortComplexSection_τ₃ :
    (herrShortComplexSection hφγ hψγ hψφ hγ).τ₃ = ModuleCat.ofHom (-φ) :=
  (rfl)

/-- The section `S : C_{ψ,γ} ⟶ C_{φ,γ}` of the comparison of Herr complexes, for `γ - 1` bijective
on `ker ψ`: it is the identity in degree `0`, `(a, b) ↦ (-φ a - q b, b)` in degree `1`, for
`q = herrResolvent hψγ hψφ hγ`, and `c ↦ -φ c` in degree `2`. -/
noncomputable def herrSection : ψ.herrComplex γ hψγ ⟶ φ.herrComplex γ hφγ :=
  ShortComplex.threeTermMap (herrShortComplexSection hφγ hψγ hψφ hγ)

/-- The degree-`0` component of `herrSection` is the identity. -/
@[simp]
theorem herrSection_f₀ : (herrSection hφγ hψγ hψφ hγ).f 0 =
    (ψ.herrShortComplex γ hψγ).threeTermXIso₀.hom ≫
      (φ.herrShortComplex γ hφγ).threeTermXIso₀.inv := by
  simp [herrSection]

/-- The degree-`1` component of `herrSection` is `(a, b) ↦ (-φ a - q b, b)`. -/
@[simp]
theorem herrSection_f₁ : (herrSection hφγ hψγ hψφ hγ).f 1 =
    (ψ.herrShortComplex γ hψγ).threeTermXIso₁.hom ≫
      ModuleCat.ofHom ((-(φ ∘ₗ LinearMap.fst C M M) -
        herrResolvent hψγ hψφ hγ ∘ₗ LinearMap.snd C M M).prod (LinearMap.snd C M M)) ≫
        (φ.herrShortComplex γ hφγ).threeTermXIso₁.inv := by
  simp [herrSection]

/-- The degree-`2` component of `herrSection` is `-φ`. -/
@[simp]
theorem herrSection_f₂ : (herrSection hφγ hψγ hψφ hγ).f 2 =
    (ψ.herrShortComplex γ hψγ).threeTermXIso₂.hom ≫ ModuleCat.ofHom (-φ) ≫
      (φ.herrShortComplex γ hφγ).threeTermXIso₂.inv := by
  simp [herrSection]

/-- The map `S` is a section of the comparison `F` of Herr complexes. -/
@[reassoc (attr := simp)]
theorem herrSection_comp_herrComparison :
    herrSection hφγ hψγ hψφ hγ ≫ herrComparison hφγ hψγ hψφ = 𝟙 _ := by
  rw [herrSection, herrComparison, ← ShortComplex.threeTermMap_comp,
    ← ShortComplex.threeTermMap_id]
  congr 1
  have h (x : M) : ψ (φ x) = x := LinearMap.congr_fun hψφ x
  ext x <;> simp [h]

/-- The homotopy `H` from the identity to `S ∘ F` on the Herr complex of `(φ, γ)`: its component
in degree `2` is `c ↦ (q c, 0)`, for `q = herrResolvent hψγ hψφ hγ`, and all others vanish. -/
noncomputable def herrHomotopy :
    Homotopy (𝟙 (φ.herrComplex γ hφγ))
      (herrComparison hφγ hψγ hψφ ≫ herrSection hφγ hψγ hψφ hγ) :=
  ((Homotopy.ofEq (ShortComplex.threeTermMap_id _).symm).trans
    (ShortComplex.threeTermHomotopy
      (χ := herrShortComplexComparison hφγ hψγ hψφ ≫ herrShortComplexSection hφγ hψγ hψφ hγ) 0
      (ModuleCat.ofHom (LinearMap.inl C M M ∘ₗ herrResolvent hψγ hψφ hγ))
      (by simp)
      (by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : M × M) ↦ ?_)
        simp [herrResolvent_apply_sub_herrResolvent hφγ])
      (by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : M) ↦ ?_)
        simp))).trans
    (Homotopy.ofEq (by rw [herrComparison, herrSection, ShortComplex.threeTermMap_comp]))

/-- The component of `herrHomotopy` from degree `1` to degree `0` is zero. -/
@[simp]
theorem herrHomotopy_hom₁₀ : (herrHomotopy hφγ hψγ hψφ hγ).hom 1 0 = 0 := by
  simp only [herrHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
    zero_add, add_zero]
  exact (ShortComplex.threeTermHomotopy_hom₁₀ _ _ _ _ _).trans (by simp)

/-- The component of `herrHomotopy` from degree `2` to degree `1` is `c ↦ (q c, 0)`. -/
@[simp]
theorem herrHomotopy_hom₂₁ : (herrHomotopy hφγ hψγ hψφ hγ).hom 2 1 =
    (φ.herrShortComplex γ hφγ).threeTermXIso₂.hom ≫
      ModuleCat.ofHom (LinearMap.inl C M M ∘ₗ herrResolvent hψγ hψφ hγ) ≫
        (φ.herrShortComplex γ hφγ).threeTermXIso₁.inv := by
  simp only [herrHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
    zero_add, add_zero]
  exact ShortComplex.threeTermHomotopy_hom₂₁ _ _ _ _ _

/-- **The signed Herr homotopy equivalence.** If `γ - 1` is bijective on `ker ψ`, the comparison
`C_{φ,γ} ⟶ C_{ψ,γ}` is a homotopy equivalence, with inverse `herrSection`. -/
noncomputable def herrHomotopyEquiv :
    HomotopyEquiv (φ.herrComplex γ hφγ) (ψ.herrComplex γ hψγ) where
  hom := herrComparison hφγ hψγ hψφ
  inv := herrSection hφγ hψγ hψφ hγ
  homotopyHomInvId := (herrHomotopy hφγ hψγ hψφ hγ).symm
  homotopyInvHomId := Homotopy.ofEq (herrSection_comp_herrComparison hφγ hψγ hψφ hγ)

@[simp]
theorem herrHomotopyEquiv_hom :
    (herrHomotopyEquiv hφγ hψγ hψφ hγ).hom = herrComparison hφγ hψγ hψφ := (rfl)

@[simp]
theorem herrHomotopyEquiv_inv :
    (herrHomotopyEquiv hφγ hψγ hψφ hγ).inv = herrSection hφγ hψγ hψφ hγ := (rfl)

end Section

end Module.End
