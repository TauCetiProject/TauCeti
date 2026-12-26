/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Ring.GeomSum
public import TauCeti.Algebra.Homology.CochainComplex.Double
public import TauCeti.LinearAlgebra.LinearMap.FixedPoints

/-!
# The complex of `T - 1` for an endomorphism `T`

Let `T` be a linear endomorphism of a module `M` over a ring `C`. This file studies the two-term
cochain complex

`M --(T - 1)--> M`

in two consecutive degrees `i₀` and `i₁ = i₀ + 1`, with zero terms elsewhere. It is functorial in
linear maps `f` with `f ∘ₗ T = T' ∘ₗ f`, acting by `f` in both degrees. Its cohomology is
concentrated in degrees `i₀` and `i₁`: `H^{i₀}` is the module `ker (T - 1)` of `T`-fixed vectors
(Mathlib's `LinearMap.fixedSubmodule`, by `LinearMap.fixedSubmodule_eq_ker`) and `H^{i₁}` is the
cokernel `M ⧸ (T - 1) M`, through the actual inclusion into and projection from `M`. These
identifications are natural. In particular the complex is acyclic exactly when `T - 1` is
bijective.

Two instances appear in `(φ, Γ)`-module theory. The Frobenius cohomology complex of a linearized
Frobenius module (`TauCeti.FrobeniusModuleCat.cochainComplex`) is this complex in degrees `0` and
`1`, for the Frobenius as an endomorphism linear over the fixed ring. The *ψ complex*
`Module.End.psiComplex` is this complex in degrees `1` and `2`, for the left inverse `ψ` of the
Frobenius on a `(φ, Γ)`-module, linear over a coefficient ring `C` on which it acts linearly. It
computes the local Iwasawa cohomology of the corresponding Galois representation, and its degree
convention puts `ker (ψ - 1)` in degree `1`, matching `H¹_Iw(K, T) ≅ D(T)^{ψ = 1}`.

## Main definitions

* `Module.End.subOneComplex`: the complex `M --(T - 1)--> M` in degrees `i₀` and `i₁`, with its
  terms `Module.End.subOneComplexXIso₀` and `Module.End.subOneComplexXIso₁` and its differential
  `Module.End.subOneComplex_d`.
* `Module.End.subOneComplexMap`: the map of complexes induced by a linear map intertwining the two
  endomorphisms.
* `Module.End.subOneComplexHomologyIso₀` and `Module.End.subOneComplexHomologyIso₁`: the
  identifications `H^{i₀} ≅ ker (T - 1)` and `H^{i₁} ≅ M ⧸ range (T - 1)`.
* `Module.End.psiComplex`: the ψ complex, in degrees `1` and `2`.
* `Module.End.subOneComplexPow`: the map from the complex of `T - 1` to that of `T ^ n - 1` with the
  identity in degree `i₀` and `1 + T + ⋯ + T ^ (n - 1)` in degree `i₁`.
* `Module.End.subOneComplexMapPowHomotopy`: the homotopy from the action of `T ^ n` on the complex
  of `T - 1` to the identity.

## Main results

* `Module.End.homologyπ_subOneComplexHomologyIso₀_hom_subtype`: under
  `subOneComplexHomologyIso₀`, the inclusion of `ker (T - 1)` into `M` is the inclusion of the
  degree-`i₀` cycles.
* `Module.End.mkQ_subOneComplexHomologyIso₁_inv_homologyι`: under `subOneComplexHomologyIso₁`,
  the projection of `M` onto `M ⧸ range (T - 1)` is the projection onto the degree-`i₁` opcycles.
* `Module.End.subOneComplexHomologyIso₀_hom_naturality` and
  `Module.End.subOneComplexHomologyIso₁_inv_naturality`: these identifications are natural.
* `Module.End.isZero_subOneComplex_homology`: the cohomology vanishes outside degrees `i₀` and
  `i₁`.
* `Module.End.isZero_subOneComplex_homology₀_iff` and
  `Module.End.isZero_subOneComplex_homology₁_iff`: `H^{i₀}` vanishes exactly when `T - 1` is
  injective, and `H^{i₁}` exactly when `T - 1` is surjective.
* `Module.End.isIso_subOneComplexPow`: `subOneComplexPow` is an isomorphism if
  `1 + T + ⋯ + T ^ (n - 1)` is invertible.
* `Module.End.homologyMap_subOneComplexMap_pow`: `T ^ n` acts trivially on the cohomology.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  (φ, Γ)-modules*, J. Amer. Math. Soc. 27 (2014), §2.3 and Definition 4.2.2.
-/

public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape (ne_of_up_rel)

universe u v

namespace Module.End

variable {C : Type u} [Ring C] {M : Type v} [AddCommGroup M] [Module C M] (T : Module.End C M)
  {i₀ i₁ : ℤ} (hi₀₁ : (ComplexShape.up ℤ).Rel i₀ i₁)

section Complex

/-- The complex `M --(T - 1)--> M` of a linear endomorphism `T`, a cochain complex of `C`-modules
concentrated in the consecutive degrees `i₀` and `i₁`. -/
noncomputable def subOneComplex : CochainComplex (ModuleCat.{v} C) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (T - 1)) hi₀₁

/-- The term of `T.subOneComplex hi₀₁` in degree `i₀` is `M`. -/
noncomputable def subOneComplexXIso₀ : (T.subOneComplex hi₀₁).X i₀ ≅ ModuleCat.of C M :=
  HomologicalComplex.doubleXIso₀ _ _

/-- The term of `T.subOneComplex hi₀₁` in degree `i₁` is `M`. -/
noncomputable def subOneComplexXIso₁ : (T.subOneComplex hi₀₁).X i₁ ≅ ModuleCat.of C M :=
  HomologicalComplex.doubleXIso₁ _ _ (ne_of_up_rel hi₀₁)

/-- The differential of `T.subOneComplex hi₀₁` from degree `i₀` to degree `i₁` is `T - 1`. -/
theorem subOneComplex_d :
    (T.subOneComplex hi₀₁).d i₀ i₁ =
      (T.subOneComplexXIso₀ hi₀₁).hom ≫ ModuleCat.ofHom (T - 1) ≫
        (T.subOneComplexXIso₁ hi₀₁).inv :=
  HomologicalComplex.double_d _ _ (ne_of_up_rel hi₀₁)

/-- The terms of `T.subOneComplex hi₀₁` outside degrees `i₀` and `i₁` are zero. -/
theorem isZero_subOneComplex_X (n : ℤ) (h₀ : n ≠ i₀) (h₁ : n ≠ i₁) :
    IsZero ((T.subOneComplex hi₀₁).X n) :=
  HomologicalComplex.isZero_double_X _ _ n h₀ h₁

variable {T} {N P : Type v} [AddCommGroup N] [Module C N] [AddCommGroup P] [Module C P]
  {T' : Module.End C N} {T'' : Module.End C P}

/-- The commutative square of `T - 1` and `T' - 1` along `f`, in `ModuleCat C`. -/
private theorem ofHom_comp_ofHom_sub_one {f : M →ₗ[C] N} (hf : f ∘ₗ T = T' ∘ₗ f) :
    ModuleCat.ofHom f ≫ ModuleCat.ofHom (T' - 1) = ModuleCat.ofHom (T - 1) ≫ ModuleCat.ofHom f := by
  ext x
  exact sub_one_apply_of_comp_eq_comp hf x

/-- The map of complexes `T.subOneComplex hi₀₁ ⟶ T'.subOneComplex hi₀₁` induced by a linear map
`f` with `f ∘ₗ T = T' ∘ₗ f`: `f` in degrees `i₀` and `i₁`. -/
noncomputable def subOneComplexMap (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    T.subOneComplex hi₀₁ ⟶ T'.subOneComplex hi₀₁ :=
  HomologicalComplex.doubleMap _ (ne_of_up_rel hi₀₁) (ModuleCat.ofHom f) (ModuleCat.ofHom f)
    (ofHom_comp_ofHom_sub_one hf)

/-- The degree-`i₀` component of `subOneComplexMap hi₀₁ f hf` is `f`. -/
@[simp]
theorem subOneComplexMap_f₀ (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    (subOneComplexMap hi₀₁ f hf).f i₀ =
      (T.subOneComplexXIso₀ hi₀₁).hom ≫ ModuleCat.ofHom f ≫ (T'.subOneComplexXIso₀ hi₀₁).inv :=
  HomologicalComplex.doubleMap_f₀ _ _ _ _ _

/-- The degree-`i₁` component of `subOneComplexMap hi₀₁ f hf` is `f`. -/
@[simp]
theorem subOneComplexMap_f₁ (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    (subOneComplexMap hi₀₁ f hf).f i₁ =
      (T.subOneComplexXIso₁ hi₀₁).hom ≫ ModuleCat.ofHom f ≫ (T'.subOneComplexXIso₁ hi₀₁).inv :=
  HomologicalComplex.doubleMap_f₁ _ _ _ _ _

variable (T) in
/-- The identity induces the identity of complexes. -/
@[simp]
theorem subOneComplexMap_id :
    subOneComplexMap hi₀₁ (LinearMap.id : M →ₗ[C] M)
        (by rw [LinearMap.id_comp, LinearMap.comp_id]) =
      𝟙 (T.subOneComplex hi₀₁) :=
  HomologicalComplex.doubleMap_id _ _ _

/-- The map of complexes induced by a composite is the composite. -/
theorem subOneComplexMap_comp (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) (g : N →ₗ[C] P)
    (hg : g ∘ₗ T' = T'' ∘ₗ g) :
    subOneComplexMap hi₀₁ (g ∘ₗ f)
        (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      subOneComplexMap hi₀₁ f hf ≫ subOneComplexMap hi₀₁ g hg :=
  HomologicalComplex.doubleMap_comp _ _ (ModuleCat.ofHom f) (ModuleCat.ofHom f) _
    (ModuleCat.ofHom g) (ModuleCat.ofHom g) _

end Complex

section Homology

/-- The cohomology of `T.subOneComplex hi₀₁` in degree `i₀` is the module `ker (T - 1)` of
`T`-fixed vectors. -/
noncomputable def subOneComplexHomologyIso₀ :
    (T.subOneComplex hi₀₁).homology i₀ ≅ ModuleCat.of C (LinearMap.ker (T - 1)) :=
  HomologicalComplex.doubleHomologyIso₀ (ne_of_up_rel hi₀₁) (ModuleCat.kernelIsLimit _)

/-- Under `subOneComplexHomologyIso₀`, the inclusion of `ker (T - 1)` into `M` is the inclusion of
the cycles in degree `i₀`. -/
@[reassoc (attr := simp)]
theorem homologyπ_subOneComplexHomologyIso₀_hom_subtype :
    (T.subOneComplex hi₀₁).homologyπ i₀ ≫ (T.subOneComplexHomologyIso₀ hi₀₁).hom ≫
        ModuleCat.ofHom (LinearMap.ker (T - 1)).subtype =
      (T.subOneComplex hi₀₁).iCycles i₀ ≫ (T.subOneComplexXIso₀ hi₀₁).hom :=
  HomologicalComplex.homologyπ_doubleHomologyIso₀_hom_ι (ne_of_up_rel hi₀₁)
    (ModuleCat.kernelIsLimit _)

/-- The cohomology of `T.subOneComplex hi₀₁` in degree `i₁` is the cokernel `M ⧸ (T - 1) M`. -/
noncomputable def subOneComplexHomologyIso₁ :
    (T.subOneComplex hi₀₁).homology i₁ ≅ ModuleCat.of C (M ⧸ LinearMap.range (T - 1)) :=
  HomologicalComplex.doubleHomologyIso₁ (ne_of_up_rel hi₀₁) (ModuleCat.cokernelIsColimit _)

/-- Under `subOneComplexHomologyIso₁`, the projection of `M` onto `M ⧸ (T - 1) M` is the
projection onto the opcycles in degree `i₁`. -/
@[reassoc (attr := simp)]
theorem mkQ_subOneComplexHomologyIso₁_inv_homologyι :
    ModuleCat.ofHom (LinearMap.range (T - 1)).mkQ ≫ (T.subOneComplexHomologyIso₁ hi₀₁).inv ≫
        (T.subOneComplex hi₀₁).homologyι i₁ =
      (T.subOneComplexXIso₁ hi₀₁).inv ≫ (T.subOneComplex hi₀₁).pOpcycles i₁ := by
  -- Elaborated directly against the goal, this term exhausts the heartbeat limit; elaborated on
  -- its own, it closes the goal at once.
  have h := HomologicalComplex.π_doubleHomologyIso₁_inv_homologyι (g := ModuleCat.ofHom (T - 1))
    (hi₀₁ := hi₀₁) (ne_of_up_rel hi₀₁) (ModuleCat.cokernelIsColimit (ModuleCat.ofHom (T - 1)))
  exact h

/-- The cohomology of `T.subOneComplex hi₀₁` vanishes outside degrees `i₀` and `i₁`. -/
theorem isZero_subOneComplex_homology (n : ℤ) (h₀ : n ≠ i₀) (h₁ : n ≠ i₁) :
    IsZero ((T.subOneComplex hi₀₁).homology n) :=
  HomologicalComplex.isZero_double_homology _ _ n h₀ h₁

/-- The cohomology of `T.subOneComplex hi₀₁` in degree `i₀` vanishes exactly when `T - 1` is
injective. -/
theorem isZero_subOneComplex_homology₀_iff :
    IsZero ((T.subOneComplex hi₀₁).homology i₀) ↔ Function.Injective ⇑(T - 1) := by
  rw [(T.subOneComplexHomologyIso₀ hi₀₁).isZero_iff, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot, LinearMap.ker_eq_bot]

/-- The cohomology of `T.subOneComplex hi₀₁` in degree `i₁` vanishes exactly when `T - 1` is
surjective. -/
theorem isZero_subOneComplex_homology₁_iff :
    IsZero ((T.subOneComplex hi₀₁).homology i₁) ↔ Function.Surjective ⇑(T - 1) := by
  rw [(T.subOneComplexHomologyIso₁ hi₀₁).isZero_iff, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

/-- If `T - 1` is bijective, the cohomology of its two-term complex vanishes in every degree. -/
theorem isZero_subOneComplex_homology_of_sub_one_bijective (n : ℤ)
    (h : Function.Bijective ⇑(T - 1)) : IsZero ((T.subOneComplex hi₀₁).homology n) := by
  rcases eq_or_ne n i₀ with rfl | h₀
  · exact (T.isZero_subOneComplex_homology₀_iff hi₀₁).mpr h.injective
  rcases eq_or_ne n i₁ with rfl | h₁
  · exact (T.isZero_subOneComplex_homology₁_iff hi₀₁).mpr h.surjective
  exact T.isZero_subOneComplex_homology hi₀₁ n h₀ h₁

variable {T} {N : Type v} [AddCommGroup N] [Module C N] {T' : Module.End C N}

/-- The identification of `H^{i₀}` with `ker (T - 1)` is natural: the map induced by `f` on
`H^{i₀}` is the restriction of `f` to the `T`-fixed vectors. -/
theorem subOneComplexHomologyIso₀_hom_naturality (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    HomologicalComplex.homologyMap (subOneComplexMap hi₀₁ f hf) i₀ ≫
        (T'.subOneComplexHomologyIso₀ hi₀₁).hom =
      (T.subOneComplexHomologyIso₀ hi₀₁).hom ≫
        ModuleCat.ofHom (f.restrict (ker_sub_one_le_comap_of_comp_eq_comp hf)) := by
  have : Mono (ModuleCat.ofHom (LinearMap.ker (T' - 1)).subtype) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  rw [← cancel_mono (ModuleCat.ofHom (LinearMap.ker (T' - 1)).subtype),
    ← cancel_epi ((T.subOneComplex hi₀₁).homologyπ i₀)]
  have h : ModuleCat.ofHom (f.restrict (ker_sub_one_le_comap_of_comp_eq_comp hf)) ≫
        ModuleCat.ofHom (LinearMap.ker (T' - 1)).subtype =
      ModuleCat.ofHom (LinearMap.ker (T - 1)).subtype ≫ ModuleCat.ofHom f :=
    ModuleCat.hom_ext (LinearMap.subtype_comp_restrict (ker_sub_one_le_comap_of_comp_eq_comp hf))
  simp [h]

/-- The identification of `H^{i₁}` with `M ⧸ (T - 1) M` is natural: the map induced by `f` on
`H^{i₁}` is the map of quotients induced by `f`. -/
theorem subOneComplexHomologyIso₁_inv_naturality (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    (T.subOneComplexHomologyIso₁ hi₀₁).inv ≫
        HomologicalComplex.homologyMap (subOneComplexMap hi₀₁ f hf) i₁ =
      ModuleCat.ofHom ((LinearMap.range (T - 1)).mapQ _ f
        (range_sub_one_le_comap_of_comp_eq_comp hf)) ≫ (T'.subOneComplexHomologyIso₁ hi₀₁).inv := by
  have : Epi (ModuleCat.ofHom (LinearMap.range (T - 1)).mkQ) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  rw [← cancel_mono ((T'.subOneComplex hi₀₁).homologyι i₁),
    ← cancel_epi (ModuleCat.ofHom (LinearMap.range (T - 1)).mkQ)]
  have h : ModuleCat.ofHom (LinearMap.range (T - 1)).mkQ ≫
        ModuleCat.ofHom ((LinearMap.range (T - 1)).mapQ _ f
          (range_sub_one_le_comap_of_comp_eq_comp hf)) =
      ModuleCat.ofHom f ≫ ModuleCat.ofHom (LinearMap.range (T' - 1)).mkQ :=
    ModuleCat.hom_ext (Submodule.mapQ_mkQ _ _ _ (h := range_sub_one_le_comap_of_comp_eq_comp hf))
  simp [reassoc_of% h]

end Homology

section Psi

/-- The *ψ complex* `M --(ψ - 1)--> M` of a linear endomorphism `ψ`, the complex
`ψ.subOneComplex` in degrees `1` and `2`. In `(φ, Γ)`-module theory `ψ` is the left inverse of the
Frobenius, and this degree convention puts `H¹ = ker (ψ - 1)`. -/
noncomputable abbrev psiComplex (ψ : Module.End C M) : CochainComplex (ModuleCat.{v} C) ℤ :=
  ψ.subOneComplex (show (ComplexShape.up ℤ).Rel 1 2 by simp)

end Psi

section Power

variable (n : ℕ)

/-- The map from the complex of `T - 1` to the complex of `T ^ n - 1` that is the identity in degree
`i₀` and `1 + T + ⋯ + T ^ (n - 1)` in degree `i₁`. -/
noncomputable def subOneComplexPow : T.subOneComplex hi₀₁ ⟶ (T ^ n).subOneComplex hi₀₁ :=
  HomologicalComplex.doubleMap _ (ne_of_up_rel hi₀₁) (𝟙 _)
    (ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i))
    (by rw [Category.id_comp, ← ModuleCat.ofHom_comp, ← mul_eq_comp, geom_sum_mul])

/-- The degree-`i₀` component of `subOneComplexPow` is the identity. -/
@[simp]
theorem subOneComplexPow_f₀ : (T.subOneComplexPow hi₀₁ n).f i₀ =
    (T.subOneComplexXIso₀ hi₀₁).hom ≫ ((T ^ n).subOneComplexXIso₀ hi₀₁).inv :=
  (HomologicalComplex.doubleMap_f₀ _ _ _ _ _).trans (by rw [Category.id_comp]; rfl)

/-- The degree-`i₁` component of `subOneComplexPow` is `1 + T + ⋯ + T ^ (n - 1)`. -/
@[simp]
theorem subOneComplexPow_f₁ : (T.subOneComplexPow hi₀₁ n).f i₁ =
    (T.subOneComplexXIso₁ hi₀₁).hom ≫ ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i) ≫
      ((T ^ n).subOneComplexXIso₁ hi₀₁).inv :=
  HomologicalComplex.doubleMap_f₁ _ _ _ _ _

variable {T} in
/-- The map `subOneComplexPow` is natural in the module with its endomorphism. -/
theorem subOneComplexMap_comp_subOneComplexPow {N : Type v} [AddCommGroup N] [Module C N]
    {T' : Module.End C N} (f : M →ₗ[C] N) (hf : f ∘ₗ T = T' ∘ₗ f) :
    subOneComplexMap hi₀₁ f hf ≫ T'.subOneComplexPow hi₀₁ n =
      T.subOneComplexPow hi₀₁ n ≫ subOneComplexMap hi₀₁ f
        (commute_pow_left_of_commute hf.symm n).symm := by
  have hsum : (∑ i ∈ Finset.range n, T' ^ i) ∘ₗ f = f ∘ₗ ∑ i ∈ Finset.range n, T ^ i := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      LinearMap.congr_fun (commute_pow_left_of_commute hf.symm i) x
  have hcomm : ModuleCat.ofHom f ≫ ModuleCat.ofHom (∑ i ∈ Finset.range n, T' ^ i) =
      ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i) ≫ ModuleCat.ofHom f :=
    congrArg ModuleCat.ofHom hsum
  refine HomologicalComplex.from_double_hom_ext ?_ ?_
  · simp only [HomologicalComplex.comp_f, subOneComplexMap_f₀, subOneComplexPow_f₀, Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl
  · simp only [HomologicalComplex.comp_f, subOneComplexMap_f₁, subOneComplexPow_f₁, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hcomm).trans (Category.assoc _ _ _)

/-- **Change of the generator.** If `1 + T + ⋯ + T ^ (n - 1)` is invertible, the complexes of
`T - 1` and `T ^ n - 1` are isomorphic by `subOneComplexPow`. -/
theorem isIso_subOneComplexPow (h : IsUnit (∑ i ∈ Finset.range n, T ^ i)) :
    IsIso (T.subOneComplexPow hi₀₁ n) := by
  have hQ : IsIso (ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ((isUnit_iff _).1 h)
  have (k : ℤ) : IsIso ((T.subOneComplexPow hi₀₁ n).f k) := by
    by_cases h₀ : k = i₀
    · subst h₀
      rw [subOneComplexPow_f₀]
      infer_instance
    by_cases h₁ : k = i₁
    · subst h₁
      rw [subOneComplexPow_f₁]
      infer_instance
    exact ⟨0, (T.isZero_subOneComplex_X hi₀₁ k h₀ h₁).eq_of_src _ _,
      ((T ^ n).isZero_subOneComplex_X hi₀₁ k h₀ h₁).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem ofHom_pow_eq₀ : ModuleCat.ofHom (T ^ n) =
    ModuleCat.ofHom (T - 1) ≫ ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i) + 𝟙 _ := by
  rw [← ModuleCat.ofHom_comp, ← mul_eq_comp, geom_sum_mul, ← ModuleCat.ofHom_id,
    ← ModuleCat.ofHom_add]
  exact congrArg ModuleCat.ofHom (sub_add_cancel _ _).symm

private theorem ofHom_pow_eq₁ : ModuleCat.ofHom (T ^ n) =
    ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i) ≫ ModuleCat.ofHom (T - 1) + 𝟙 _ := by
  rw [← ModuleCat.ofHom_comp, ← mul_eq_comp, mul_geom_sum, ← ModuleCat.ofHom_id,
    ← ModuleCat.ofHom_add]
  exact congrArg ModuleCat.ofHom (sub_add_cancel _ _).symm

/-- The action of `T ^ n` on the complex of `T - 1` is homotopic to the identity, by the morphism
`1 + T + ⋯ + T ^ (n - 1)` from degree `i₁` to degree `i₀`. -/
noncomputable def subOneComplexMapPowHomotopy :
    Homotopy (subOneComplexMap hi₀₁ (T ^ n) (Commute.pow_self T n).eq)
      (𝟙 (T.subOneComplex hi₀₁)) :=
  HomologicalComplex.doubleHomotopy hi₀₁ (ne_of_up_rel hi₀₁)
    (ModuleCat.ofHom (∑ i ∈ Finset.range n, T ^ i))
    (by
      refine (subOneComplexMap_f₀ hi₀₁ _ _).trans ?_
      rw [ofHom_pow_eq₀, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        Iso.hom_inv_id, Category.assoc]
      rfl)
    (by
      refine (subOneComplexMap_f₁ hi₀₁ _ _).trans ?_
      rw [ofHom_pow_eq₁, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        Iso.hom_inv_id, Category.assoc]
      rfl)

/-- `T ^ n` acts trivially on the cohomology of the complex of `T - 1`. -/
theorem homologyMap_subOneComplexMap_pow (k : ℤ) :
    HomologicalComplex.homologyMap
        (subOneComplexMap hi₀₁ (T ^ n) (Commute.pow_self T n).eq) k =
      𝟙 ((T.subOneComplex hi₀₁).homology k) :=
  ((T.subOneComplexMapPowHomotopy hi₀₁ n).homologyMap_eq k).trans
    (HomologicalComplex.homologyMap_id _ k)

end Power

end Module.End
