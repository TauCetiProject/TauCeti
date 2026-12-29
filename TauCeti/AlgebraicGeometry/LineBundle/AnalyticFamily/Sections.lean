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
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Coefficient

/-!
# Values of sections in a holomorphic trivialization of a line bundle

Let `φ : V → X(ℂ)` be a holomorphic family of complex points of a scheme `X`, let `M` be a line
bundle on `X` and let `T` be a holomorphic trivialization of `M` along `φ`. This file proves that
the value `T.value s z` of a section `s` is nonzero where `s` does not vanish at `φ z`. It also
computes, up to one factor for each `z`, the values of two families of sections: the products
`s ⊗ t` of sections of two line bundles, and the pull-backs of sections along a morphism of schemes.
This is the hypothesis under which
`TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul_of_family`
compares a trivialization with functions given on a family of sections.

## Main results

* `TauCeti.SchemePointTopology.AnalyticTrivialization.value_ne_zero_of_mem_nonvanishingLocus`: the
  value of a section is nonzero where the section does not vanish.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_value_tmulRight_eq_mul`,
  `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_value_pullbackSections_eq_mul`: the
  values of products and of pull-backs of sections.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory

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
  -- Restrict all sections to one open `W`, and there compare first in `s` and then in `t`.
  let W : X.Opens := U ⊓ O
  let a : W ⟶ U := homOfLE inf_le_left
  let b : W ⟶ O := homOfLE inf_le_right
  have hO : (φ z).val (closedPoint ℂ) ∈ O := Scheme.Modules.nonvanishingLocus_le σ hσ
  have hW : (φ z).val (closedPoint ℂ) ∈ W := ⟨hU, hO⟩
  have h₁ := Scheme.Modules.eq_div_mul_of_forall_smul_map_eq (x := (φ z).val)
    (fun s' : Γ(M, W) ↦ s') (j := M.presheaf.map b.op σ)
    (P := fun s' ↦ T.value (Scheme.Modules.tmulRight M (N.presheaf.map a.op t) s') z)
    (Q := fun s' ↦ T₁.value s' z)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hW, hσ⟩)
    (fun i j _ hr ↦ T.value_eq_sectionValue_mul i j (by
      rw [Subsingleton.elim i j] at hr ⊢
      rw [Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight, ← hr, LinearMap.map_smul]))
    (fun i j _ hr ↦ T₁.value_eq_sectionValue_mul i j hr)
    (by rwa [T₁.value_res b σ hW]) (i := M.presheaf.map a.op s) hW
  have h₂ := Scheme.Modules.eq_div_mul_of_forall_smul_map_eq (x := (φ z).val)
    (fun t' : Γ(N, W) ↦ t') (j := N.presheaf.map b.op τ)
    (P := fun t' ↦ T.value (Scheme.Modules.tmulRight M t' (M.presheaf.map b.op σ)) z)
    (Q := fun t' ↦ T₂.value t' z)
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hW, hτ⟩)
    (fun i j _ hr ↦ T.value_eq_sectionValue_mul i j (by
      rw [Subsingleton.elim i j] at hr ⊢
      rw [Scheme.Modules.map_tmulRight, Scheme.Modules.map_tmulRight, ← hr,
        Scheme.Modules.tmulRight_smul]))
    (fun i j _ hr ↦ T₂.value_eq_sectionValue_mul i j hr)
    (by rwa [T₂.value_res b τ hW]) (i := N.presheaf.map a.op t) hW
  simp only [h₂, ← Scheme.Modules.map_tmulRight, T.value_res _ _ hW, T₁.value_res _ _ hW,
    T₂.value_res _ _ hW] at h₁
  rw [h₁]
  field_simp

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
  refine Scheme.Modules.eq_div_mul_of_forall_smul_map_eq (x := (ψ w).val)
    (fun p : Σ U : Y.Opens, Γ(N, U) ↦ p.2) (j := ⟨O, σ⟩) (i := ⟨U, s⟩)
    (P := fun p ↦ T.value (g.pullbackSections N p.1 p.2) z) (Q := fun p ↦ T'.value p.2 w)
    hσ (fun {p W} i j r hr hW ↦ ?_) (fun i j _ hr ↦ T'.value_eq_sectionValue_mul i j hr) hσ₀ hU
  -- If a section is a multiple of `σ` near `ψ w`, then so are their pull-backs near `φ z`.
  have hW' : (φ z).val (closedPoint ℂ) ∈ g ⁻¹ᵁ W := by
    rw [h] at hW
    exact (g.mem_preimage).2 (Scheme.Hom.comp_apply (φ z).val g _ ▸ hW)
  have hgr := g.pullbackSections_smul_eq_map N p.1 i hr
  rw [← g.pullbackSections_restrict N O j σ] at hgr
  rw [T.value_eq_sectionValue_mul _ _ hgr hW', ← Scheme.Hom.sectionValue_comp, h]

end Pullback

end TauCeti.SchemePointTopology.AnalyticTrivialization
