/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Double

/-!
# The principal décalage of a two-term complex

This file computes the principal décalage `E_f` on Mathlib's two-term complexes
`HomologicalComplex.double φ h`, concentrated in two consecutive degrees `i₀` and `i₁ = i₀ + 1`
(any pair of integers, negative ones included).

An element `x` of the degree-`i₀` term lies in `E_f` exactly when `φ x` is divisible by `f`
(`CochainComplex.mem_decalageSubmodule_double_iff`), so when some `φ x` is not divisible by `f`
the décalage is genuinely smaller than the complex. When `φ = f • ψ`, the décalage of
`[X₀ --f • ψ--> X₁]` is `[X₀ --ψ--> X₁]` in the same two degrees
(`CochainComplex.principalDecalageDoubleSMulIso`): décalage divides the differential by `f`.
For instance, for `f` regular, `[R --f²--> R]` has décalage `[R --f--> R]`. The examples at the
end check, over `ℤ`, that `1` is not in degree `0` of `E_2([ℤ --1--> ℤ])`, and, for a general
regular `f`, that the divided differential of `[R --f²--> R]` sends `1` to `f` and, when `f` is
not a unit, that its décalage keeps the class of `1` in degree one. Read over `ℤ` with `f = 2`,
the last says that décalage of `[ℤ --4--> ℤ]` removes the `2`-torsion `2ℤ/4ℤ ⊆ ℤ/4ℤ` of the
cohomology, not all of its torsion.

## Main definitions

* `CochainComplex.principalDecalageDoubleSMulIso`: `E_f([X₀ --f • ψ--> X₁]) ≅ [X₀ --ψ--> X₁]`.

## Main results

* `CochainComplex.mem_decalageSubmodule_double_iff`: the degree-`i₀` term of `E_f` of
  `[X₀ --φ--> X₁]` consists of the `x` with `φ x ∈ f • X₁`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  arXiv:1602.03148, Definition 6.2, Remark 6.3 and Lemma 6.4.
-/

public section

open CategoryTheory Limits

universe v u

namespace CochainComplex

open HomologicalComplex

variable {R : Type u} [CommRing R] {X₀ X₁ : ModuleCat.{v} R} {i₀ i₁ : ℤ}
  (h : (ComplexShape.up ℤ).Rel i₀ i₁) (f : R)

/-- An element of the degree-`i₀` term of `[X₀ --φ--> X₁]` lies in its décalage `E_f` exactly when
its image under `φ` is divisible by `f`. -/
lemma mem_decalageSubmodule_double_iff (φ : X₀ ⟶ X₁) {x : (double φ h).X i₀} :
    x ∈ decalageSubmodule (double φ h) f i₀ ↔ ∃ y : X₁, f • y = φ ((doubleXIso₀ φ h).hom x) := by
  have h' : i₀ + 1 = i₁ := h
  subst h'
  have hne : i₀ ≠ i₀ + 1 := by omega
  rw [mem_decalageSubmodule_iff, double_d φ h hne]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(doubleXIso₁ φ h hne).hom y, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨(doubleXIso₁ φ h hne).inv y, ?_⟩⟩
  · rw [← map_smul, hy]
    simp
  · simp [← hy]

/-- Away from degree `i₀`, every element of `[X₀ --φ--> X₁]` lies in its décalage `E_f`: the
differential out of any other degree is zero. -/
lemma decalageSubmodule_double_eq_top (φ : X₀ ⟶ X₁) {k : ℤ} (hk : k ≠ i₀) :
    decalageSubmodule (double φ h) f k = ⊤ :=
  decalageSubmodule_eq_top_of_d_eq_smul 0 (by rw [smul_zero, double_d_eq_zero₀ φ h _ _ hk])

/-- The differential of `[X₀ --f • ψ--> X₁]` is `f` times that of `[X₀ --ψ--> X₁]` under the
identity isomorphisms of their terms, in the form `principalDecalageIsoOfCompEqSMul` asks for. -/
private lemma double_smul_d_comp_refl (ψ : X₀ ⟶ X₁) (i j : ℤ) :
    (double (f • ψ) h).d i j ≫ (Iso.refl ((double ψ h).X j)).hom =
      f • ((Iso.refl ((double ψ h).X i)).hom ≫ (double ψ h).d i j) := by
  -- `double (f • ψ) h` and `double ψ h` have the same terms by definition of `double`, so after
  -- `double_smul_d` the identity isomorphisms cancel by unfolding.
  rw [double_smul_d]
  rfl

/-- Décalage divides the differential of a two-term complex by `f`: the principal décalage of
`[X₀ --f • ψ--> X₁]` is `[X₀ --ψ--> X₁]`, in the same two degrees. On underlying elements it is the
identity. -/
noncomputable def principalDecalageDoubleSMulIso (ψ : X₀ ⟶ X₁)
    (hC : ∀ n, IsSMulRegular ((double (f • ψ) h).X n) f) :
    principalDecalage (double (f • ψ) h) f hC ≅ double ψ h :=
  principalDecalageIsoOfCompEqSMul (D := double ψ h) hC (fun _ ↦ Iso.refl _)
    (double_smul_d_comp_refl h f ψ)

/-- On underlying elements, `principalDecalageDoubleSMulIso` sends an element of `E_f` to itself. -/
@[simp]
lemma principalDecalageDoubleSMulIso_hom_f_apply (ψ : X₀ ⟶ X₁)
    (hC : ∀ n, IsSMulRegular ((double (f • ψ) h).X n) f) (n : ℤ)
    (x : decalageSubmodule (double (f • ψ) h) f n) :
    (principalDecalageDoubleSMulIso h f ψ hC).hom.f n x = (x : (double (f • ψ) h).X n) :=
  principalDecalageIsoOfCompEqSMul_hom_f_apply (D := double ψ h) hC (fun _ ↦ Iso.refl _)
    (double_smul_d_comp_refl h f ψ) n x

/-- On underlying elements, the inverse of `principalDecalageDoubleSMulIso` is the identity. -/
@[simp]
lemma principalDecalageDoubleSMulIso_inv_f_apply (ψ : X₀ ⟶ X₁)
    (hC : ∀ n, IsSMulRegular ((double (f • ψ) h).X n) f) (n : ℤ) (y : (double ψ h).X n) :
    Subtype.val ((principalDecalageDoubleSMulIso h f ψ hC).inv.f n y) = y :=
  principalDecalageIsoOfCompEqSMul_inv_f_apply (D := double ψ h) hC (fun _ ↦ Iso.refl _)
    (double_smul_d_comp_refl h f ψ) n y

/-- The divided differential of the décalage `E_f([X₀ --f • ψ--> X₁])` is `ψ`. -/
lemma principalDecalageD_double_smul (ψ : X₀ ⟶ X₁) {n : ℤ}
    (h : (ComplexShape.up ℤ).Rel n (n + 1))
    (hC : ∀ k, IsSMulRegular ((double (f • ψ) h).X k) f)
    (x : decalageSubmodule (double (f • ψ) h) f n) :
    (doubleXIso₁ (f • ψ) h (by omega)).hom (principalDecalageD hC n x) =
      ψ ((doubleXIso₀ (f • ψ) h).hom x) := by
  have key := hom_principalDecalageD_of_comp_eq_smul (D := double ψ h) hC (fun _ ↦ Iso.refl _)
    (double_smul_d_comp_refl h f ψ) n x
  -- The terms of `double (f • ψ) h` and `double ψ h` agree by definition, and so do their
  -- comparison isomorphisms `doubleXIso₀` and `doubleXIso₁`.
  refine (congrArg (doubleXIso₁ ψ h (by omega)).hom key).trans ?_
  rw [double_d ψ h (by omega), ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]
  rfl

/-! ### Examples -/

/-- In `[ℤ --1--> ℤ]` in degrees `0, 1`, the element `1` of degree `0` is not in `E_2`: its
differential `1` is not divisible by `2`. -/
example (h : (ComplexShape.up ℤ).Rel 0 1) :
    (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) h).inv 1 ∉
      decalageSubmodule (double (𝟙 (ModuleCat.of ℤ ℤ)) h) 2 0 := by
  rw [mem_decalageSubmodule_double_iff]
  rintro ⟨y, hy⟩
  simp at hy
  omega

/-- For regular `f`, the décalage of `[R --f²--> R]` is `[R --f--> R]`, here in degrees `-3, -2`. -/
noncomputable example (h : (ComplexShape.up ℤ).Rel (-3) (-2))
    (hC : ∀ n, IsSMulRegular ((double (f • f • 𝟙 (ModuleCat.of R R)) h).X n) f) :
    principalDecalage (double (f • f • 𝟙 (ModuleCat.of R R)) h) f hC ≅
      double (f • 𝟙 (ModuleCat.of R R)) h :=
  principalDecalageDoubleSMulIso h f _ hC

/-- In `[R --f²--> R]` in degrees `0, 1`, for `f` regular, the divided differential sends `1` to
`f`. For instance, read over `ℤ` with `f = 2`, the divided differential of `[ℤ --4--> ℤ]` sends `1`
to `2`, not to `0` or `1`. -/
example (h : (ComplexShape.up ℤ).Rel 0 1)
    (hC : ∀ n, IsSMulRegular ((double (f • f • 𝟙 (ModuleCat.of R R)) h).X n) f)
    (x : decalageSubmodule (double (f • f • 𝟙 (ModuleCat.of R R)) h) f 0)
    (hx : (doubleXIso₀ (f • f • 𝟙 (ModuleCat.of R R)) h).hom x = 1) :
    (doubleXIso₁ (f • f • 𝟙 (ModuleCat.of R R)) h (by decide)).hom
      ((principalDecalageD hC 0 x : (double (f • f • 𝟙 (ModuleCat.of R R)) h).X (0 + 1))) = f := by
  rw [principalDecalageD_double_smul f (f • 𝟙 (ModuleCat.of R R)) h hC x, hx]
  simp

/-- In `[R --f²--> R]` in degrees `0, 1`, for `f` regular and not a unit, the class of `1` in
degree one survives in the cohomology of the décalage `E_f`: décalage removes the `f`-torsion
`fR/f²R` of `H¹ = R/f²R`, not all of its torsion. Over `ℤ` with `f = 2`, `H¹ = ℤ/4` becomes `ℤ/2`
rather than zero. -/
example (hf : IsSMulRegular R f) (hu : ¬IsUnit f) (h : (ComplexShape.up ℤ).Rel 0 1) :
    homologyToPrincipalDecalage f (isSMulRegular_double_X (f • f • 𝟙 (ModuleCat.of R R)) h hf hf) 1
      ((double (f • f • 𝟙 (ModuleCat.of R R)) h).homologyπ 1
        ((double (f • f • 𝟙 (ModuleCat.of R R)) h).moduleCatCyclesMk
          ((doubleXIso₁ (f • f • 𝟙 (ModuleCat.of R R)) h (by decide)).inv 1) (1 + 1)
          (CochainComplex.next ℤ 1) (by rw [double_d_eq_zero₀ _ h 1 (1 + 1) (by decide)]; simp)))
      ≠ 0 := by
  set K := double (f • f • 𝟙 (ModuleCat.of R R)) h
  intro H
  have h2 := (homologyToPrincipalDecalage_apply_eq_zero_iff (f := f)
    (isSMulRegular_double_X (f • f • 𝟙 (ModuleCat.of R R)) h hf hf) _).1 H
  rw [← map_smul, K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    ((CochainComplex.prev ℤ 1).trans (by norm_num : (1 : ℤ) - 1 = 0))] at h2
  obtain ⟨y, hy⟩ := h2
  rw [map_smul, iCycles_moduleCatCyclesMk, double_d _ h (by decide)] at hy
  have := congrArg (doubleXIso₁ (f • f • 𝟙 (ModuleCat.of R R)) h (by decide)).hom hy
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, smul_eq_mul] at this
  exact hu (IsUnit.of_mul_eq_one _ (hf (by simpa [smul_eq_mul] using this)))

end CochainComplex
