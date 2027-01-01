/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Complements of the first term of a short exact sequence

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in a balanced preadditive category, for
instance an abelian category, with maps `f` and `g`, and let `c : G ⟶ X₂` be a morphism. We compare
the composite `c ≫ g : G ⟶ X₃` with the sum map `X₁ ⊞ G ⟶ X₂`: one is a monomorphism, an
epimorphism or an isomorphism if and only if the other is. If `c` is a monomorphism, this says that
`G` meets `X₁` in zero, that `G` and `X₁` generate `X₂`, or that `G` is a complement of `X₁`, if and
only if `c ≫ g` has the corresponding property.

For a proper smooth morphism `π : X ⟶ S` in characteristic `p` satisfying Katz's hypotheses (the
Hodge-to-de Rham spectral sequence degenerates at `E₁` and the Hodge cohomology sheaves commute with
base change), taking `X₁ = F¹_Hdg`, `X₂ = ℋ^m_dR(X/S)`, `c` the inclusion of `F^m_conj`, and `g` the
projection modulo `F¹_Hdg` followed by the identification with `R^m π_* 𝒪_X`, the composite `c ≫ g`
is the Hasse–Witt map up to an isomorphism of its source.

## Main results

* `CategoryTheory.ShortComplex.Exact.mono_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.epi_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.isIso_biprodDesc_iff`: the sum map is a monomorphism, an
  epimorphism or an isomorphism if and only if `c ≫ g` is.
* `CategoryTheory.ShortComplex.Exact.isIso_map_biprod_inr_comp`: in an exact sequence
  `A ⟶ Φ (B₁ ⊞ B₂) ⟶ E ⟶ 0`, for an additive functor `Φ`, in which `A` maps isomorphically onto
  `Φ B₁`, the other summand `Φ B₂` maps isomorphically onto `E`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §2.3.4.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S : ShortComplex C} {G : C}

private noncomputable def biprodComparison (S : ShortComplex C) [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) :
    ShortComplex.mk (biprod.inl : S.X₁ ⟶ S.X₁ ⊞ G) biprod.snd (by simp) ⟶ S :=
  ShortComplex.homMk (𝟙 S.X₁) (biprod.desc S.f c) (c ≫ S.g) (by simp) (by ext <;> simp)

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be exact and `c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is a
monomorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.mono_biprodDesc_iff (hS : S.Exact) [Mono S.f] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Mono (biprod.desc S.f c) ↔ Mono (c ≫ S.g) := by
  refine ⟨fun _ ↦ Preadditive.mono_of_cancel_zero _ fun z hz ↦ ?_, fun _ ↦ ?_⟩
  · have h : biprod.lift (hS.lift (z ≫ c) (by simpa using hz)) (-z) = 0 := by
      rw [← cancel_mono (biprod.desc S.f c)]
      simp
    simpa using h =≫ biprod.snd
  · let φ := biprodComparison S c
    have := hS.hasZeroObject
    have : Mono φ.τ₁ := inferInstanceAs (Mono (𝟙 S.X₁))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (c ≫ S.g))
    exact mono_τ₂_of_exact_of_mono φ (Splitting.ofHasBinaryBiproduct S.X₁ G).exact

/-- Let `X₁ ⟶ X₂ ⟶ X₃` be exact with `X₂ ⟶ X₃` an epimorphism, and `c : G ⟶ X₂`. The sum map
`X₁ ⊞ G ⟶ X₂` is an epimorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.epi_biprodDesc_iff (hS : S.Exact) [Epi S.g] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Epi (biprod.desc S.f c) ↔ Epi (c ≫ S.g) := by
  let φ := biprodComparison S c
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Epi φ.τ₂ := inferInstanceAs (Epi (biprod.desc S.f c))
    exact epi_of_epi_fac φ.comm₂₃.symm
  · have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 S.X₁))
    have : Epi φ.τ₃ := inferInstanceAs (Epi (c ≫ S.g))
    exact epi_τ₂_of_exact_of_epi φ hS

/-- **Complements in a short exact sequence.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact and
`c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is an isomorphism if and only if the composite
`G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.isIso_biprodDesc_iff (hS : S.Exact) [Mono S.f] [Epi S.g]
    [HasBinaryBiproduct S.X₁ G] (c : G ⟶ S.X₂) :
    IsIso (biprod.desc S.f c) ↔ IsIso (c ≫ S.g) := by
  rw [isIso_iff_mono_and_epi, isIso_iff_mono_and_epi, hS.mono_biprodDesc_iff,
    hS.epi_biprodDesc_iff]

/-- **The complementary summand in an exact sequence.** Let `Φ` be an additive functor and
`A ⟶ Φ (B₁ ⊞ B₂) ⟶ E ⟶ 0` an exact sequence in which the composite `A ⟶ Φ (B₁ ⊞ B₂) ⟶ Φ B₁` is an
isomorphism. Then `Φ B₂ ⟶ Φ (B₁ ⊞ B₂) ⟶ E` is an isomorphism. -/
theorem Exact.isIso_map_biprod_inr_comp {D : Type*} [Category* D] [Preadditive D]
    (Φ : D ⥤ C) [Φ.Additive] {B₁ B₂ : D} [HasBinaryBiproduct B₁ B₂] {A E : C}
    {f : A ⟶ Φ.obj (B₁ ⊞ B₂)} {δ : Φ.obj (B₁ ⊞ B₂) ⟶ E} {w : f ≫ δ = 0}
    (h : (ShortComplex.mk f δ w).Exact) (hδ : Epi δ) (hf : IsIso (f ≫ Φ.map biprod.fst)) :
    IsIso (Φ.map biprod.inr ≫ δ) := by
  -- `Φ B₂ ⟶ Φ (B₁ ⊞ B₂) ⟶ Φ B₁` is split, and `f` is a complement of `Φ B₂` in it
  let sp : (ShortComplex.mk (Φ.map (biprod.inr : B₂ ⟶ B₁ ⊞ B₂)) (Φ.map biprod.fst)
      (by rw [← Φ.map_comp, biprod.inr_fst, Φ.map_zero])).Splitting :=
    Splitting.map (S := ShortComplex.mk (biprod.inr : B₂ ⟶ B₁ ⊞ B₂) biprod.fst (by simp))
      { r := biprod.snd, s := biprod.inl, id := by rw [add_comm]; exact biprod.total } Φ
  -- `Φ` preserves the biproduct `B₁ ⊞ B₂`, and `A ≅ Φ B₁`; so `A` and `Φ B₂` have a biproduct, in
  -- either order
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  have : HasBinaryBiproduct A (Φ.obj B₂) :=
    hasBinaryBiproduct_of_iso (asIso (f ≫ Φ.map biprod.fst)).symm (Iso.refl _)
  have : HasBinaryBiproduct (Φ.obj B₂) A := hasBinaryBiproduct_of_total
    ⟨A ⊞ Φ.obj B₂, biprod.snd, biprod.fst, biprod.inr, biprod.inl, by simp, by simp, by simp,
      by simp⟩ ((add_comm _ _).trans biprod.total)
  have := h.hasZeroObject
  have := sp.mono_f
  have := sp.epi_g
  have h₁ : IsIso (biprod.desc (Φ.map biprod.inr) f) := (sp.exact.isIso_biprodDesc_iff f).2 hf
  -- swapping the summands gives the sum map of the original sequence
  have : IsIso (biprod.lift biprod.snd biprod.fst : A ⊞ Φ.obj B₂ ⟶ Φ.obj B₂ ⊞ A) :=
    ⟨biprod.lift biprod.snd biprod.fst, by ext <;> simp, by ext <;> simp⟩
  have h₂ : biprod.lift biprod.snd biprod.fst ≫ biprod.desc (Φ.map biprod.inr) f =
      biprod.desc f (Φ.map biprod.inr) := by
    ext <;> simp
  have : Mono f := mono_of_mono_fac (h := f ≫ Φ.map biprod.fst) rfl
  have : Epi (ShortComplex.mk f δ w).g := hδ
  exact (h.isIso_biprodDesc_iff (Φ.map biprod.inr)).1 (h₂ ▸ inferInstance)

end CategoryTheory.ShortComplex
