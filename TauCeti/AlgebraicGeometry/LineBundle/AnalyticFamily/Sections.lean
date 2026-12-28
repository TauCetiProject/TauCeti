/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Trivialization
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Coefficient

/-!
# Holomorphic trivializations of a line bundle and families of sections

Let `φ : V → X(ℂ)` be a holomorphic family of complex points of a scheme `X`, let `M` be a line
bundle on `X` and let `T` be a holomorphic trivialization of `M` along `φ`. This file proves that
the value `T.value s z` of a section `s` is nonzero where `s` does not vanish at `φ z`, and that `T`
can be compared with functions given only on a family of sections: if `q i` are sections of `M`,
over opens `U i`, that have no common zero along `φ`, and `w i` are holomorphic functions such that
at each `z` the values of the sections `q i` are one multiple `c` of the numbers `w i z`, then
`c` is an entire function of `z` without zeros.

This is how a trivialization is computed in practice, for instance from theta functions. The file
provides the hypothesis for two families: the products `s ⊗ t` of sections of two line bundles, and
the pull-backs of sections along a morphism of schemes.

## Main results

* `TauCeti.SchemePointTopology.AnalyticTrivialization.value_ne_zero_of_mem_nonvanishingLocus`: the
  value of a section is nonzero where the section does not vanish.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul_of_family`:
  the comparison of a trivialization with a family of functions.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_value_tmulRight_eq_mul`,
  `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_value_pullbackSections_eq_mul`: the
  values of products and of pull-backs of sections.
-/

public section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing MonoidalCategory Topology

namespace TauCeti.SchemePointTopology.AnalyticTrivialization

section

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → Points (R := ℂ) f}
  {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

omit [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] in
/-- If a section `s` is the multiple `r • σ` of a section `σ` over an open containing `φ z`, then
its value at `z` is the value of `r` times the value of `σ`. -/
theorem value_eq_sectionValue_mul (T : AnalyticTrivialization M φ) {U O W : X.Opens} {s : Γ(M, U)}
    {σ : Γ(M, O)} {r : Γ(X, W)} (i : W ⟶ U) (j : W ⟶ O)
    (hr : r • M.presheaf.map j.op σ = M.presheaf.map i.op s) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∈ W) :
    T.value s z = (φ z).val.sectionValue r * T.value σ z := by
  rw [← T.value_res i s hz, ← hr, T.value_smul, T.value_res j σ hz]

/-- The value of a section of a line bundle is nonzero at every parameter `z` such that the section
does not vanish at the point `φ z`. -/
theorem value_ne_zero_of_mem_nonvanishingLocus (T : AnalyticTrivialization M φ) {U : X.Opens}
    (s : Γ(M, U)) {z : V} (hz : (φ z).val (closedPoint ℂ) ∈ M.nonvanishingLocus s) :
    T.value s z ≠ 0 := by
  obtain ⟨W, hW, t, ht⟩ := T.exists_value_ne_zero z
  intro h0
  let i : W ⊓ M.nonvanishingLocus s ⟶ W := homOfLE inf_le_left
  let j : W ⊓ M.nonvanishingLocus s ⟶ U :=
    homOfLE (inf_le_right.trans (Scheme.Modules.nonvanishingLocus_le s))
  have hzW : (φ z).val (closedPoint ℂ) ∈ W ⊓ M.nonvanishingLocus s := ⟨hW, hz⟩
  -- Near `φ z`, the section `t` is a multiple of `s`.
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := s) inf_le_right j (M.presheaf.map i.op t)
  refine ht ?_
  rw [T.value_eq_sectionValue_mul i j hr hzW, h0, mul_zero]

/-- **Comparison of a holomorphic trivialization with a family of functions.** Let `q i` be sections
of a line bundle over opens `U i`, not all vanishing at any point `φ z`, and let `w i` be functions
on `V`, holomorphic at the parameters `z` with `φ z ∈ U i`. If at every `z` the values of the
sections `q i` with `φ z ∈ U i` are one multiple of the numbers `w i z`, then they differ by an
entire function without zeros. -/
theorem exists_differentiable_value_eq_mul_of_family (T : AnalyticTrivialization M φ)
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) {ι : Type*} {U : ι → X.Opens} (q : ∀ i, Γ(M, U i))
    {w : ι → V → ℂ}
    (hw : ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → AnalyticAt ℂ (w i) z)
    (hq : ∀ z, ∃ i, (φ z).val (closedPoint ℂ) ∈ M.nonvanishingLocus (q i))
    (hc : ∀ z, ∃ c : ℂ, ∀ i, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = c * w i z) :
    ∃ u : V → ℂˣ, (Differentiable ℂ fun z ↦ (u z : ℂ)) ∧
      ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = u z * w i z := by
  choose c hc using hc
  have hc₀ (z : V) : c z ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi⟩ := hq z
    refine T.value_ne_zero_of_mem_nonvanishingLocus (q i) hi ?_
    rw [hc z i (Scheme.Modules.nonvanishingLocus_le _ hi), h0, zero_mul]
  refine ⟨fun z ↦ Units.mk0 (c z) (hc₀ z), fun z ↦ ?_, fun i z hz ↦ by
    simpa only [Units.val_mk0] using hc z i hz⟩
  -- Near `z`, the function `c` is the quotient of the value of some `q i` by `w i`.
  obtain ⟨i, hi⟩ := hq z
  have hU := Scheme.Modules.nonvanishingLocus_le _ hi
  have hwz : w i z ≠ 0 := fun h0 ↦ T.value_ne_zero_of_mem_nonvanishingLocus (q i) hi <| by
    rw [hc z i hU, h0, mul_zero]
  refine AnalyticAt.differentiableAt (𝕜 := ℂ)
    (((T.analyticAt_value (q i) hU).div (hw i z hU) hwz).congr ?_)
  filter_upwards [(hφ z).eventually_mem hU, (hw i z hU).continuousAt.eventually_ne hwz]
    with y hy hy'
  rw [Pi.div_apply, hc y i hy, mul_div_cancel_right₀ _ hy', Units.val_mk0]

end

section Tensor

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → Points (R := ℂ) f}
  {M N : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]

/-- **Values of products of sections.** For holomorphic trivializations `T₁` of `M`, `T₂` of `N` and
`T` of `M ⊗ N` along `φ` and every parameter `z`, the values at `z` of the products `s ⊗ t` of
sections defined at `φ z` are one multiple of the products of the values of `s` and `t`. -/
theorem exists_value_tmulRight_eq_mul (T : AnalyticTrivialization (M ⊗ N) φ)
    (T₁ : AnalyticTrivialization M φ) (T₂ : AnalyticTrivialization N φ) (z : V) :
    ∃ c : ℂ, ∀ {U : X.Opens} (s : Γ(M, U)) (t : Γ(N, U)), (φ z).val (closedPoint ℂ) ∈ U →
      T.value (Scheme.Modules.tmulRight M t s) z = c * (T₁.value s z * T₂.value t z) := by
  obtain ⟨O, σ, τ, hσ, hτ⟩ :=
    Scheme.Modules.exists_mem_nonvanishingLocus_and_mem M N ((φ z).val (closedPoint ℂ))
  have hσ₀ : T₁.value σ z ≠ 0 := T₁.value_ne_zero_of_mem_nonvanishingLocus σ hσ
  have hτ₀ : T₂.value τ z ≠ 0 := T₂.value_ne_zero_of_mem_nonvanishingLocus τ hτ
  refine ⟨T.value (Scheme.Modules.tmulRight M τ σ) z / (T₁.value σ z * T₂.value τ z),
    fun {U} s t hU ↦ ?_⟩
  let W : X.Opens := U ⊓ (M.nonvanishingLocus σ ⊓ N.nonvanishingLocus τ)
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ O := homOfLE
    (inf_le_right.trans (inf_le_left.trans (Scheme.Modules.nonvanishingLocus_le σ)))
  have hW : (φ z).val (closedPoint ℂ) ∈ W := ⟨hU, hσ, hτ⟩
  -- Near `φ z`, the sections `s` and `t` are multiples of `σ` and `τ`.
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := σ) (inf_le_right.trans inf_le_left) j (M.presheaf.map i.op s)
  obtain ⟨r', hr'⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := τ) (inf_le_right.trans inf_le_right) j (N.presheaf.map i.op t)
  have hrr' : (r' * r) • (M ⊗ N).presheaf.map j.op (Scheme.Modules.tmulRight M τ σ) =
      (M ⊗ N).presheaf.map i.op (Scheme.Modules.tmulRight M t s) := by
    rw [Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight, ← hr, ← hr',
      Scheme.Modules.tmulRight_smul, LinearMap.map_smul, mul_smul]
  rw [T₁.value_eq_sectionValue_mul i j hr hW, T₂.value_eq_sectionValue_mul i j hr' hW,
    T.value_eq_sectionValue_mul i j hrr' hW, Scheme.Hom.sectionValue_mul, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hσ₀ hτ₀)]
  ring

end Tensor

section Pullback

variable {k : Type} [CommRing k] [Algebra k ℂ] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {f' : Y ⟶ Spec (.of k)} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] {φ : V → Points (R := ℂ) f}
  {ψ : V' → Points (R := ℂ) f'} {N : Y.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]

/-- **Values of pull-backs of sections.** Let `g : X ⟶ Y` carry the point `φ z` to the point `ψ w`.
For holomorphic trivializations `T` of `g^* N` along `φ` and `T'` of `N` along `ψ`, the values at
`z` of the pull-backs of sections defined at `ψ w` are one multiple of the values of the sections
at `w`. -/
theorem exists_value_pullbackSections_eq_mul {g : X ⟶ Y}
    (T : AnalyticTrivialization ((Scheme.Modules.pullback g).obj N) φ)
    (T' : AnalyticTrivialization N ψ) {z : V} {w : V'} (h : (ψ w).val = (φ z).val ≫ g) :
    ∃ c : ℂ, ∀ {U : Y.Opens} (s : Γ(N, U)), (ψ w).val (closedPoint ℂ) ∈ U →
      T.value (g.pullbackSections N U s) z = c * T'.value s w := by
  obtain ⟨O, σ, hσ⟩ :=
    Scheme.Modules.exists_mem_nonvanishingLocus N ((ψ w).val (closedPoint ℂ))
  have hσ₀ : T'.value σ w ≠ 0 := T'.value_ne_zero_of_mem_nonvanishingLocus σ hσ
  refine ⟨T.value (g.pullbackSections N O σ) z / T'.value σ w, fun {U} s hU ↦ ?_⟩
  let W : Y.Opens := U ⊓ N.nonvanishingLocus σ
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ O := homOfLE (inf_le_right.trans (Scheme.Modules.nonvanishingLocus_le σ))
  have hW : (ψ w).val (closedPoint ℂ) ∈ W := ⟨hU, hσ⟩
  have hW' : (φ z).val (closedPoint ℂ) ∈ g ⁻¹ᵁ W := by
    rw [h] at hW
    -- Membership in a preimage is membership of the image, by definition.
    exact hW
  -- Near `ψ w`, the section `s` is a multiple of `σ`, and so are their pull-backs.
  obtain ⟨r, hr⟩ := Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus
    (s := σ) inf_le_right j (N.presheaf.map i.op s)
  have hgr := g.pullbackSections_smul_eq_map N U i hr
  rw [← g.pullbackSections_restrict N O j σ] at hgr
  rw [T'.value_eq_sectionValue_mul i j hr hW, T.value_eq_sectionValue_mul _ _ hgr hW',
    ← Scheme.Hom.sectionValue_comp, h, div_mul_eq_mul_div, eq_div_iff hσ₀]
  ring

end Pullback

end TauCeti.SchemePointTopology.AnalyticTrivialization
