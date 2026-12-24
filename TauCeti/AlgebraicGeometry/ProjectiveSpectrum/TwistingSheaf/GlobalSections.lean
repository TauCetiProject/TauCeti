/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Global sections of the twisting sheaves on projective space

Let `M` be a free `R`-module with a basis indexed by a nonempty type `κ`, and let
`A = Sym M ≅ R[Xᵢ | i ∈ κ]`, graded by degree, so that `Proj A` is projective space over `R` with
the basis vectors as homogeneous coordinates. This file computes the global sections of the
twisting sheaves `𝒪(n)` on `Proj A`, over any commutative ring `R`:

* for `n ≥ 0`, the map `A_n → Γ(Proj A, 𝒪(n))`, `r ↦ r / 1`, is an `R`-linear bijection, so the
  global sections of `𝒪(n)` are the forms of degree `n`;
* for `n < 0`, `𝒪(n)` has no nonzero global sections if `κ` has at least two elements;
* for `m, n ≥ 0`, the global sections of `𝒪(m) ⊗ 𝒪(n)` are sums of products `s ⊗ t` of global
  sections of `𝒪(m)` and `𝒪(n)`, since every form of degree `m + n` is a sum of products of forms
  of degrees `m` and `n`.

This is Hartshorne, Proposition II.5.13, the degreewise form of Theorem III.5.1(a). For `n < 0` the
hypothesis that `κ` has two elements cannot be dropped: for a single coordinate, `Proj A` is
`Spec R` and every `𝒪(n)` is trivial, with global sections `R` also for `n < 0`. For empty `κ`,
`Proj A` is empty and `A = R`, so the map `A_n → Γ(Proj A, 𝒪(n))` is bijective for `n > 0`, and for
`n = 0` only if `R = 0`.

On the standard open `D₊(Xᵢ)`, a global section `s` is a fraction `rᵢ / Xᵢ ^ kᵢ`
(`AlgebraicGeometry.Proj.twistingSheaf.exists_eq_const_basicOpen`). Since the coordinates are
nonzerodivisors in `A`, these fractions agreeing on the overlaps `D₊(Xᵢ Xⱼ)` amounts to
`Xⱼ ^ kⱼ * rᵢ = Xᵢ ^ kᵢ * rⱼ` in `A`. For two distinct coordinates `X₀ = Xᵢ` and `X₁ = Xⱼ` this
gives `X₀ ^ k₀ ∣ X₁ ^ k₁ * r₀`, hence `X₀ ^ k₀ ∣ r₀`
(`SymmetricAlgebra.ι_basis_pow_dvd_ι_basis_pow_mul_iff`). For a single coordinate and `n ≥ 0`,
`X₀ ^ k₀` divides `r₀` because `r₀` is a form of degree `k₀ + n`
(`SymmetricAlgebra.ι_pow_dvd_of_mem_homogeneousSubmodule`). Writing `r₀ = X₀ ^ k₀ * q`, every
`rᵢ` is `Xᵢ ^ kᵢ * q`, so `s` is the function `q / 1` on the cover by the `D₊(Xᵢ)`. Comparing
homogeneous components, `q` is a form of degree `n` when `n ≥ 0`, and `q = 0` when `n < 0`.

## Main results

* `TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top`: for `j : ℕ`, the map
  `A_j → Γ(Proj A, 𝒪(j))` is bijective.
* `TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_iff_of_subsingleton`: for `M = 0`, the map in
  degree `j` is bijective exactly when `j ≠ 0` or `R` is trivial.
* `Module.Basis.bijective_toTwistingSheaf_top_iff`: the two cases together, for a basis
  indexed by any type `κ`.
* `TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop`: the resulting
  `R`-linear isomorphism `A_j ≃ₗ[R] Γ(Proj A, 𝒪(j))`; the base ring acts on global sections
  through the constants `c / 1` (`TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply`).
* `TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg`: for `n < 0`, every global section
  of `𝒪(n)` vanishes, if `κ` has at least two elements.
* `TauCeti.SymmetricAlgebra.surjective_sectionsFunctor_μ_twistingSheaf`: for `m, n : ℕ`, the
  tensor map `Γ(Proj A, 𝒪(m)) ⊗ Γ(Proj A, 𝒪(n)) → Γ(Proj A, 𝒪(m) ⊗ 𝒪(n))` is surjective.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition II.5.13 and
  Theorem III.5.1(a).
* [Stacks, Lemma 30.8.1 (01XS)](https://stacks.math.columbia.edu/tag/01XS)
* `TauCeti.SymmetricAlgebra.surjective_sectionsFunctor_μ_twistingSheaf` is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/TwistingSheaf/Multiplication.lean`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open _root_.SymmetricAlgebra (ι isRegular_ι_basis ι_basis_pow_dvd_ι_basis_pow_mul_iff
  ι_pow_dvd_of_mem_homogeneousSubmodule)

namespace TauCeti.SymmetricAlgebra

universe u

variable {R : Type u} {M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*}

local notation "𝒜" => homogeneousSubmodule R M

/-- On the overlap `D₊(Xᵢ Xⱼ)`, two fractions `rᵢ / Xᵢ ^ kᵢ` and `rⱼ / Xⱼ ^ kⱼ` of a section agree
exactly when `Xⱼ ^ kⱼ * rᵢ = Xᵢ ^ kᵢ * rⱼ`: the coordinates are nonzerodivisors, so the
localization `A_{XᵢXⱼ}` does not identify more. -/
private theorem mul_eq_mul_of_restrict_eq (b : Module.Basis κ R M) {n : ℤ} {i j : κ}
    {kᵢ kⱼ jᵢ jⱼ : ℕ}
    (hᵢ : (jᵢ : ℤ) = (kᵢ * 1 : ℕ) + n) (hⱼ : (jⱼ : ℤ) = (kⱼ * 1 : ℕ) + n)
    {rᵢ rⱼ : _root_.SymmetricAlgebra R M} (hrᵢ : rᵢ ∈ 𝒜 jᵢ) (hrⱼ : rⱼ ∈ 𝒜 jⱼ)
    (hsᵢ : ι R M (b i) ^ kᵢ ∈ 𝒜 (kᵢ * 1)) (hsⱼ : ι R M (b j) ^ kⱼ ∈ 𝒜 (kⱼ * 1))
    (hUᵢ : Proj.basicOpen 𝒜 (ι R M (b i)) ≤ Proj.basicOpen 𝒜 (ι R M (b i) ^ kᵢ))
    (hUⱼ : Proj.basicOpen 𝒜 (ι R M (b j)) ≤ Proj.basicOpen 𝒜 (ι R M (b j) ^ kⱼ))
    (s : Γ(Proj.twistingSheaf 𝒜 n, ⊤))
    (eᵢ : (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s =
      Proj.twistingSheaf.const hᵢ rᵢ _ hrᵢ hsᵢ _ hUᵢ)
    (eⱼ : (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s =
      Proj.twistingSheaf.const hⱼ rⱼ _ hrⱼ hsⱼ _ hUⱼ) :
    ι R M (b j) ^ kⱼ * rᵢ = ι R M (b i) ^ kᵢ * rⱼ := by
  have hle := (Proj.basicOpen_mul 𝒜 (ι R M (b i)) (ι R M (b j))).le
  -- both sides are the restriction of `s` to the overlap: restricting a section keeps its values,
  -- which is `Proj.twistingSheaf.res_apply`, true by `rfl`
  have e : (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (hle.trans inf_le_left)).op
      ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s) =
      (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (hle.trans inf_le_right)).op
        ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s) :=
    Proj.twistingSheaf.ext fun _ ↦ rfl
  rw [eᵢ, eⱼ, Proj.twistingSheaf.res_const, Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.const_eq_const_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 two_pos
      (SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule R M (b i))
        (ι_mem_homogeneousSubmodule R M (b j))))] at e
  obtain ⟨N, hN⟩ := e
  exact sub_eq_zero.mp ((((isRegular_ι_basis b i).mul (isRegular_ι_basis b j)).pow N
    ).left.mul_left_eq_zero_iff.mp hN)

/-- **Every global section of `𝒪(n)` is a function `q / 1`**, if `n ≥ 0` or there are two
coordinates. For a coordinate `Xᵢ` there are a `k` and an element `q` of `A` such that `Xᵢ ^ k * q`
is a form of degree `k + n` and the section takes the value `q / 1` at every point. -/
private theorem exists_forall_apply_eq (b : Module.Basis κ R M) {n : ℤ}
    (hn : Subsingleton κ → 0 ≤ n) (i : κ) (s : Γ(Proj.twistingSheaf 𝒜 n, ⊤)) :
    ∃ (k j : ℕ) (_ : (j : ℤ) = k + n) (q : _root_.SymmetricAlgebra R M),
      ι R M (b i) ^ k * q ∈ 𝒜 j ∧ ∀ y : (⊤ : (Proj 𝒜).Opens), s.val y = Localization.mk q 1 := by
  -- on each chart `D₊(Xₗ)`, the section is a fraction `r l / Xₗ ^ k l`
  choose k j h r hr H using fun l : κ ↦ Proj.twistingSheaf.exists_eq_const_basicOpen
    (ι_mem_homogeneousSubmodule R M (b l)) one_pos
    ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s)
  have hrel (l l' : κ) : ι R M (b l') ^ k l' * r l = ι R M (b l) ^ k l * r l' :=
    mul_eq_mul_of_restrict_eq b (h l) (h l') (hr l) (hr l') _ _ _ _ s (H l) (H l')
  obtain ⟨q, hq⟩ : ι R M (b i) ^ k i ∣ r i := by
    rcases subsingleton_or_nontrivial κ with hκ | _
    · -- with a single coordinate, `r i` is a form of degree `j i ≥ k i`
      have hkj : k i ≤ j i := by have := h i; have := hn hκ; omega
      have := uniqueOfSubsingleton i
      have hspan : Submodule.span R {b i} = ⊤ := by
        rw [← b.span_eq, Set.range_unique, Subsingleton.elim i default]
      exact ι_pow_dvd_of_mem_homogeneousSubmodule (b i) hspan hkj (hr i)
    · -- a second coordinate shows that `Xᵢ ^ k i` divides `r i`
      obtain ⟨i', hi'⟩ := exists_ne i
      exact (ι_basis_pow_dvd_ι_basis_pow_mul_iff b hi'.symm).mp ⟨r i', hrel i i'⟩
  -- then every numerator is `r l = Xₗ ^ k l * q`
  have hrq (l : κ) : r l = ι R M (b l) ^ k l * q :=
    ((isRegular_ι_basis b i).pow (k i)).left <| by
      beta_reduce
      rw [← hrel, hq]; ring
  refine ⟨k i, j i, by simpa using h i, q, hq ▸ hr i, fun y ↦ ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, y.val ∈ Proj.basicOpen 𝒜 (ι R M (b l)) := by
    have hy : y.val ∈ ⨆ l, Proj.basicOpen 𝒜 (ι R M (b l)) := by
      rw [iSup_basicOpen_ι_eq_top R M b b.span_eq]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  have e := Proj.twistingSheaf.res_apply (homOfLE (le_top (a := Proj.basicOpen 𝒜 (ι R M (b l))))) s
    ⟨y.val, hl⟩
  rw [H l] at e
  refine e.symm.trans ((Proj.twistingSheaf.const_apply ..).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)))
  simp [hrq l, mul_comm]

/-- **Twisting sheaves of negative degree have no global sections** on projective space: for
`n < 0`, every global section of `𝒪(n)` on `Proj (Sym M)`, with `M` free of rank at least two,
vanishes. -/
theorem twistingSheaf_top_eq_zero_of_neg {n : ℤ} (hn : n < 0) (b : Module.Basis κ R M)
    [Nontrivial κ] (s : Γ(Proj.twistingSheaf 𝒜 n, ⊤)) : s = 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  obtain ⟨k, j, hj, q, hq, hs⟩ :=
    exists_forall_apply_eq b (fun h ↦ (not_subsingleton κ h).elim) i s
  -- `Xᵢ ^ k * q` is a form of degree `j < k`, so it vanishes
  have hpow : ι R M (b i) ^ k ∈ 𝒜 k := by
    simpa using SetLike.pow_mem_graded k (ι_mem_homogeneousSubmodule R M (b i))
  have hq0 : ι R M (b i) ^ k * q = 0 := by
    rw [← DirectSum.decompose_of_mem_same 𝒜 hq,
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hpow (by omega)]
  ext y
  simp [hs, ((isRegular_ι_basis b i).pow k).left.mul_left_eq_zero_iff.mp hq0, Localization.mk_zero]

/-- **The global sections of `𝒪(j)` on projective space are the forms of degree `j`**: for
`M` free with a nonempty basis, the map `r ↦ r / 1` from the homogeneous elements of degree `j` of
`Sym M` to `Γ(Proj (Sym M), 𝒪(j))` is bijective. -/
theorem bijective_toTwistingSheaf_top (j : ℕ) (b : Module.Basis κ R M) [Nonempty κ] :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hpow (k : ℕ) : ι R M (b i) ^ k ∈ 𝒜 k := by
    simpa using SetLike.pow_mem_graded k (ι_mem_homogeneousSubmodule R M (b i))
  refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_, fun s ↦ ?_⟩
  · -- on `D₊(Xᵢ)`, the fraction `r / 1` vanishes only if a power of `Xᵢ` kills `r`
    have e := congrArg ((Proj.twistingSheaf 𝒜 j).presheaf.map
      (homOfLE (le_top (a := Proj.basicOpen 𝒜 (ι R M (b i))))).op) hr
    rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
      Proj.twistingSheaf.const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos
        (ι_mem_homogeneousSubmodule R M (b i)))] at e
    obtain ⟨N, hN⟩ := e
    exact Subtype.ext (((isRegular_ι_basis b i).pow N).left.mul_left_eq_zero_iff.mp hN)
  · obtain ⟨k, j', hj', q, hq, hs⟩ := exists_forall_apply_eq b (fun _ ↦ Int.natCast_nonneg j) i s
    -- comparing components of degree `k + j`, the element `q` is a form of degree `j`
    have hqj : q = DirectSum.decompose 𝒜 q j := by
      refine ((isRegular_ι_basis b i).pow k).left ?_
      beta_reduce
      rw [← DirectSum.decompose_of_mem_same 𝒜 hq,
        DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (hpow k) (by omega),
        show j' - k = j by omega]
    refine ⟨⟨q, hqj ▸ (DirectSum.decompose 𝒜 q j).property⟩, Proj.twistingSheaf.ext fun y ↦ ?_⟩
    exact (Proj.toTwistingSheaf_apply_apply ..).trans (hs y).symm

/-- For `M = 0`, the map `r ↦ r / 1` from the homogeneous elements of degree `j` of `Sym M = R` to
the sections of `𝒪(j)` over an open of the empty scheme `Proj (Sym M)` is bijective exactly when
`j ≠ 0` or `R` is trivial. -/
theorem bijective_toTwistingSheaf_iff_of_subsingleton [Subsingleton M] {n : ℤ} {j : ℕ}
    (h : (j : ℤ) = n) (U : (Proj 𝒜).Opens) :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 h U) ↔ (j = 0 → Subsingleton R) := by
  have : IsEmpty U := ⟨fun x ↦ isEmptyElim x.val⟩
  have : Subsingleton Γ(Proj.twistingSheaf 𝒜 n, U) := ⟨Scheme.Modules.section_ext_of_isEmpty⟩
  have hbij : Function.Bijective (Proj.toTwistingSheaf 𝒜 h U) ↔ Subsingleton (𝒜 j) :=
    ⟨fun H ↦ H.1.subsingleton, fun _ ↦ Function.bijective_of_subsingleton' _⟩
  rw [hbij]
  obtain rfl | hj := eq_or_ne j 0
  · simpa using (homogeneousSubmoduleZeroEquiv R M).toEquiv.subsingleton_congr
  · have h𝒜 : 𝒜 j = ⊥ := by
      rw [homogeneousSubmodule, Subsingleton.elim (ι R M) 0, LinearMap.range_zero,
        Submodule.bot_pow hj]
    exact iff_of_true (Submodule.subsingleton_iff_eq_bot.mpr h𝒜) (absurd · hj)

/-- For `M` free with a basis indexed by `κ`, the map `r ↦ r / 1` from the homogeneous elements of
degree `j` of `Sym M` to `Γ(Proj (Sym M), 𝒪(j))` is bijective, except when `j = 0`, `κ` is empty and
`R` is nontrivial. -/
theorem _root_.Module.Basis.bijective_toTwistingSheaf_top_iff (b : Module.Basis κ R M)
    {n : ℤ} {j : ℕ} (h : (j : ℤ) = n) :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 h ⊤) ↔ (j = 0 → Nonempty κ ∨ Subsingleton R) := by
  obtain hκ | hκ := isEmpty_or_nonempty κ
  · have := b.repr.toEquiv.subsingleton
    simpa only [not_nonempty_iff.mpr hκ, false_or] using
      bijective_toTwistingSheaf_iff_of_subsingleton h ⊤
  · subst h
    exact iff_of_true (bijective_toTwistingSheaf_top j b) fun _ ↦ .inl hκ

/-- The base ring acts on the global functions on `Proj (Sym M)` as constants: the image of `c`
takes the value `c / 1` in the localization at every point. -/
theorem val_baseRingToGlobalSections_apply (c : R) (x : (⊤ : (Proj 𝒜).Opens)) :
    ((Scheme.Modules.baseRingToGlobalSections R (Proj 𝒜) c).val x).val =
      Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) c) 1 := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply, over_eq_projToSpec, projToSpec_def,
    ← Proj.toSpecCoeff_def]
  exact Proj.val_toSpecCoeff_appTop_apply _ c x

/-- The global sections `r / 1` of `𝒪(n)` on `Proj (Sym M)` are linear over the base ring. -/
theorem toTwistingSheaf_top_smul {n : ℤ} {j : ℕ} (h : (j : ℤ) = n) (c : R) (r : 𝒜 j) :
    Proj.toTwistingSheaf 𝒜 h ⊤ (c • r) = c • Proj.toTwistingSheaf 𝒜 h ⊤ r := by
  rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply,
    over_eq_projToSpec, projToSpec_def, ← Proj.toSpecCoeff_def,
    Proj.toSpecCoeff_appTop_smul_toTwistingSheaf]

/-- **The global sections of `𝒪(j)` on projective space are the forms of degree `j`**, as an
`R`-linear isomorphism `A_j ≃ₗ[R] Γ(Proj A, 𝒪(j))` sending `r` to `r / 1`, for `A = Sym M` and `M`
free with a nonempty basis. -/
def homogeneousSubmoduleLinearEquivTwistingSheafTop (j : ℕ) (b : Module.Basis κ R M)
    [Nonempty κ] : 𝒜 j ≃ₗ[R] Γ(Proj.twistingSheaf 𝒜 j, ⊤) :=
  LinearEquiv.ofBijective
    { toFun := Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤
      map_add' := map_add _
      map_smul' := toTwistingSheaf_top_smul rfl }
    (bijective_toTwistingSheaf_top j b)

@[simp]
theorem homogeneousSubmoduleLinearEquivTwistingSheafTop_apply (j : ℕ) (b : Module.Basis κ R M)
    [Nonempty κ] (r : 𝒜 j) :
    homogeneousSubmoduleLinearEquivTwistingSheafTop j b r =
      Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r :=
  (rfl)

open Functor.LaxMonoidal in
/-- **Products of global sections of twisting sheaves.** For `M` free and `m, n : ℕ`, every
global section of `𝒪(m) ⊗ 𝒪(n)` on `Proj (Sym M)` is a sum of tensor products `s ⊗ t` of global
sections of `𝒪(m)` and `𝒪(n)`: the tensor map of the sections functor is surjective. If the basis
is nonempty, this map is multiplication of forms under `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, and every form of
degree `m + n` is a sum of products of forms of degrees `m` and `n`. If the basis is empty, then
`Proj (Sym M)` is empty, so the target vanishes and surjectivity is trivial. -/
theorem surjective_sectionsFunctor_μ_twistingSheaf (m n : ℕ) (b : Module.Basis κ R M) :
    Function.Surjective
      (μ (Scheme.Modules.sectionsFunctor ⊤) (Proj.twistingSheaf 𝒜 m) (Proj.twistingSheaf 𝒜 n)) := by
  obtain _ | _ := isEmpty_or_nonempty κ
  · -- without coordinates, `Proj (Sym M)` is empty and the target is zero
    have := b.repr.toEquiv.subsingleton
    have : IsEmpty (⊤ : (Proj 𝒜).Opens) := ⟨fun x ↦ isEmptyElim x.val⟩
    exact fun _ ↦ ⟨0, Scheme.Modules.section_ext_of_isEmpty (U := ⊤)
      (M := MonoidalCategory.tensorObj (Proj.twistingSheaf 𝒜 m) (Proj.twistingSheaf 𝒜 n)) _ _⟩
  let e := Proj.twistingSheaf.tensorObjIso (ι R M) (ι_mem_homogeneousSubmodule R M)
    (iSup_basicOpen_ι_eq_top R M id (by simp)) (m : ℤ) n
  let t := μ (Scheme.Modules.sectionsFunctor ⊤) (Proj.twistingSheaf 𝒜 m) (Proj.twistingSheaf 𝒜 n)
  let eTop := (Scheme.Modules.sectionsFunctor ⊤).map e.hom
  -- Transport along `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` and write the target section as `p / 1` for a form
  -- `p` of degree `m + n`.
  have he := ConcreteCategory.bijective_of_isIso eTop
  let d : 𝒜 (m + n) →+
      (Scheme.Modules.sectionsFunctor ⊤).obj (Proj.twistingSheaf 𝒜 ((m : ℤ) + n)) :=
    Proj.toTwistingSheaf 𝒜 (Nat.cast_add m n) ⊤
  intro s
  obtain ⟨p, hp⟩ := (bijective_toTwistingSheaf_top (m + n) b).surjective (eTop s)
  let P := LinearMap.range (t ≫ eTop).hom
  suffices hP : d p ∈ P by
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hP
    rw [ConcreteCategory.comp_apply] at hz
    exact ⟨z, he.injective (hz.trans hp)⟩
  have hmn : 𝒜 m * 𝒜 n = 𝒜 (m + n) := by rw [← pow_add]
  have hm : (p : _root_.SymmetricAlgebra R M) ∈ 𝒜 m * 𝒜 n := hmn.ge p.property
  -- A product `x * y` of forms of degrees `m` and `n` is the image of `(x / 1) ⊗ (y / 1)`.
  refine Submodule.mul_induction_on' (C := fun q hq ↦
    d ⟨q, hmn.le hq⟩ ∈ P) (fun x hx y hy ↦ ?_)
    (fun x hx y hy h₁ h₂ ↦ ?_) hm
  · let x' := Proj.toTwistingSheaf 𝒜 (rfl : (m : ℤ) = m) ⊤ ⟨x, hx⟩
    let y' := Proj.toTwistingSheaf 𝒜 (rfl : (n : ℤ) = n) ⊤ ⟨y, hy⟩
    refine LinearMap.mem_range.mpr ⟨x' ⊗ₜ y', ?_⟩
    rw [ConcreteCategory.comp_apply]
    have hmul := Proj.twistingSheaf.tensorObjIso_hom_app_tmulRight (ι R M)
      (ι_mem_homogeneousSubmodule R M) (iSup_basicOpen_ι_eq_top R M id (by simp)) (m : ℤ) n ⊤
      x' y'
    rw [Scheme.Modules.tmulRight_apply] at hmul
    exact (Scheme.Modules.sectionsFunctor_map_hom_apply ⊤ e.hom _).trans
      (hmul.trans (Proj.mul_toTwistingSheaf rfl rfl ⊤ ⟨x, hx⟩ ⟨y, hy⟩))
  · have hadd := P.add_mem h₁ h₂
    rw [← map_add d] at hadd
    simpa only [AddMemClass.mk_add_mk] using hadd

end TauCeti.SymmetricAlgebra
