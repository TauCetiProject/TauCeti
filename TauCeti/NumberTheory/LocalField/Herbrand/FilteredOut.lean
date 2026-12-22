/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperFiltration

/-!
# Outer filtered isomorphisms of local Galois groups induced by field isomorphisms

Let `e : K ≃+* K'` be an isomorphism of nonarchimedean local fields preserving the valuative
relations, as every continuous isomorphism does (`RingHom.map_vle_map_iff_of_continuous`). Every
ring isomorphism `e' : AlgebraicClosure K ≃+* AlgebraicClosure K'` extending `e` conjugates `G_K`
onto `G_{K'}`, `σ ↦ e' ∘ σ ∘ e'⁻¹` (`RingEquiv.algAutCongrContinuousMulEquiv`), and by the
naturality of the absolute upper ramification groups this isomorphism carries every step of the
upper filtration `F_K` onto the step of `F_{K'}` at the same index
(`TauCeti.isFiltered_localAbsoluteUpperFiltration_algAutCongrContinuousMulEquiv`). It is packaged
as the filtered isomorphism `RingEquiv.absoluteGaloisGroupFilteredEquiv e he e' he' S`, for every
index set `S`.

Two extensions `e₁'`, `e₂'` of `e` differ by the automorphism `e₂' ∘ e₁'⁻¹` of
`AlgebraicClosure K'` over `K'`, so the two conjugations differ by an inner automorphism of
`G_{K'}`. Hence the class of the
conjugation in `Out_Filt(G_K, G_{K'}; S)` depends only on `e`
(`RingEquiv.filteredOutMk_absoluteGaloisGroupFilteredEquiv`). This class is
`RingEquiv.absoluteGaloisGroupFilteredOut e he S`, and `e ↦ [e]` is compatible with identities,
composition and inverses. Composed with `TauCeti.FilteredOut.solvableQuotientMap` and
`TauCeti.FilteredOut.maximalProPQuotientMap`, it gives the classes on the solvable quotients
`G_K^n` and on the maximal pro-`p` quotients, represented by the isomorphisms of quotients induced
by the conjugation along any extension.

## Main definitions

* `RingEquiv.absoluteGaloisGroupFilteredEquiv e he e' he' S`: conjugation along an extension `e'`
  of `e` to algebraic closures, as a filtered isomorphism `G_K ≃ₜ* G_{K'}`.
* `RingEquiv.absoluteGaloisGroupFilteredOut e he S`: its class in `Out_Filt(G_K, G_{K'}; S)`.

## Main results

* `TauCeti.isFiltered_localAbsoluteUpperFiltration_algAutCongrContinuousMulEquiv`: conjugation
  along an extension of a valuation-preserving `e` is filtered on every index set.
* `RingEquiv.filteredOutMk_absoluteGaloisGroupFilteredEquiv`: the outer class does not depend on
  the extension.
* `RingEquiv.absoluteGaloisGroupFilteredOut_refl`, `RingEquiv.absoluteGaloisGroupFilteredOut_trans`,
  `RingEquiv.absoluteGaloisGroupFilteredOut_symm`: functoriality in `e`.
* `RingEquiv.solvableQuotientMap_absoluteGaloisGroupFilteredOut`,
  `RingEquiv.maximalProPQuotientMap_absoluteGaloisGroupFilteredOut`: the induced classes on
  `G_K^n` and on the maximal pro-`p` quotient.

## References

* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Internat. J. Math. **8** (1997), 499–506, Theorem 4.2.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable {K K' : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel K']
  [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] in
/-- `RingEquiv.algAutCongrContinuousMulEquiv_apply` for `σ : G_K`. Since
`Field.absoluteGaloisGroup K` is definitionally `Gal(AlgebraicClosure K/K)`, the source of
`RingEquiv.algAutCongr`, this is that lemma with the coercion to functions taken on `G_K`, the
form in which it appears in filtered isomorphisms of the upper filtrations. -/
private theorem algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply (e : K ≃+* K')
    (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (σ : Field.absoluteGaloisGroup K) :
    DFunLike.coe (F := Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K')
        (RingEquiv.algAutCongrContinuousMulEquiv e e' he') σ =
      RingEquiv.algAutCongr e e' he' σ :=
  RingEquiv.algAutCongrContinuousMulEquiv_apply e e' he' σ

/-- **Conjugation along an extension of a valuation-preserving field isomorphism is filtered.** For
`e : K ≃+* K'` preserving the valuative relations and a ring isomorphism
`e' : AlgebraicClosure K ≃+* AlgebraicClosure K'` extending it, the conjugation
`σ ↦ e' ∘ σ ∘ e'⁻¹ : G_K ≃ₜ* G_{K'}` carries `F_K(u)` onto `F_{K'}(u)` for every `u`. -/
theorem isFiltered_localAbsoluteUpperFiltration_algAutCongrContinuousMulEquiv {e : K ≃+* K'}
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) {e' : AlgebraicClosure K ≃+* AlgebraicClosure K'}
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) :
    IsFiltered (G := Field.absoluteGaloisGroup K) (H := Field.absoluteGaloisGroup K')
      (localAbsoluteUpperFiltration K) (localAbsoluteUpperFiltration K') S
      (RingEquiv.algAutCongrContinuousMulEquiv e e' he') := by
  refine isFiltered_iff.2 fun u _ σ ↦ ?_
  rcases le_or_gt (-1) u with hu | hu
  · rw [localAbsoluteUpperFiltration_of_neg_one_le hu,
      localAbsoluteUpperFiltration_of_neg_one_le hu]
    rw [algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
    exact (mem_localAbsoluteUpperRamificationGroup_iff_of_vle_iff e he e' he'
      (RingEquiv.semiconj_algAutCongr e e' he' σ)).symm
  · rw [localAbsoluteUpperFiltration_eq_top_of_le_neg_one hu.le,
      localAbsoluteUpperFiltration_eq_top_of_le_neg_one hu.le]
    exact iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)

end TauCeti

namespace RingEquiv

open TauCeti

variable {K K' K'' : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field K''] [ValuativeRel K''] [TopologicalSpace K''] [IsNonarchimedeanLocalField K'']

/-! ### The filtered isomorphism along an extension to algebraic closures -/

/-- **The filtered isomorphism of absolute Galois groups along an extension of a field
isomorphism.** For `e : K ≃+* K'` preserving the valuative relations and a ring isomorphism
`e' : AlgebraicClosure K ≃+* AlgebraicClosure K'` extending it, the conjugation
`σ ↦ e' ∘ σ ∘ e'⁻¹ : G_K ≃ₜ* G_{K'}`, filtered for the upper filtrations on every index set. -/
def absoluteGaloisGroupFilteredEquiv (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) :
    FilteredEquiv (localAbsoluteUpperFiltration K) (localAbsoluteUpperFiltration K') S :=
  ⟨algAutCongrContinuousMulEquiv e e' he',
    isFiltered_localAbsoluteUpperFiltration_algAutCongrContinuousMulEquiv he he' S⟩

/-- The underlying isomorphism of topological groups of
`absoluteGaloisGroupFilteredEquiv e he e' he' S` is `RingEquiv.algAutCongrContinuousMulEquiv`. -/
@[simp]
theorem coe_absoluteGaloisGroupFilteredEquiv (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) :
    (e.absoluteGaloisGroupFilteredEquiv he e' he' S :
        Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K') =
      algAutCongrContinuousMulEquiv e e' he' :=
  (rfl)

/-- The image of `σ` under `absoluteGaloisGroupFilteredEquiv e he e' he' S` acts on
`AlgebraicClosure K'` as `e' ∘ σ ∘ e'⁻¹`. -/
theorem absoluteGaloisGroupFilteredEquiv_apply_apply (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) (σ : Field.absoluteGaloisGroup K)
    (y : AlgebraicClosure K') :
    DFunLike.coe (F := Gal(AlgebraicClosure K'/K'))
        ((e.absoluteGaloisGroupFilteredEquiv he e' he' S).val σ) y =
      e' (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (e'.symm y)) := by
  rw [coe_absoluteGaloisGroupFilteredEquiv, algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
  exact algAutCongr_apply e e' he' σ y

/-- The identity of `K`, extended by the identity of `AlgebraicClosure K`, gives the identity. -/
@[simp]
theorem absoluteGaloisGroupFilteredEquiv_refl
    (h : ∀ a b : K, RingEquiv.refl K a ≤ᵥ RingEquiv.refl K b ↔ a ≤ᵥ b)
    (h' : ∀ c : K, RingEquiv.refl (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure K) (RingEquiv.refl K c)) (S : Set ℝ) :
    (RingEquiv.refl K).absoluteGaloisGroupFilteredEquiv h
        (RingEquiv.refl (AlgebraicClosure K)) h' S =
      FilteredEquiv.refl (localAbsoluteUpperFiltration K) S := by
  refine Subtype.ext <| ContinuousMulEquiv.ext fun σ ↦ ?_
  rw [coe_absoluteGaloisGroupFilteredEquiv, FilteredEquiv.coe_refl,
    algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply, algAutCongr_refl,
    ContinuousMulEquiv.refl_apply]
  exact MulEquiv.refl_apply σ

/-- Conjugating along a composite of extensions is the composite of the conjugations. -/
theorem absoluteGaloisGroupFilteredEquiv_trans (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c))
    (f : K' ≃+* K'') (hf : ∀ a b : K', f a ≤ᵥ f b ↔ a ≤ᵥ b)
    (f' : AlgebraicClosure K' ≃+* AlgebraicClosure K'')
    (hf' : ∀ c : K', f' (algebraMap K' (AlgebraicClosure K') c) =
      algebraMap K'' (AlgebraicClosure K'') (f c)) (S : Set ℝ) :
    (e.trans f).absoluteGaloisGroupFilteredEquiv (fun a b ↦ (hf (e a) (e b)).trans (he a b))
        (e'.trans f') (fun c ↦ by simp [he', hf']) S =
      (e.absoluteGaloisGroupFilteredEquiv he e' he' S).trans
        (f.absoluteGaloisGroupFilteredEquiv hf f' hf' S) := by
  refine Subtype.ext <| ContinuousMulEquiv.ext fun σ ↦ ?_
  rw [FilteredEquiv.coe_trans, ContinuousMulEquiv.trans_apply,
    coe_absoluteGaloisGroupFilteredEquiv e, coe_absoluteGaloisGroupFilteredEquiv f,
    algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply,
    algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
  -- `rw` cannot rewrite the left side: its valuation hypothesis is typed with `f (e a)`, only
  -- definitionally `e.trans f a`, so the rewritten term would not type-check.
  refine (algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply _ _ _ σ).trans ?_
  exact (DFunLike.congr_fun (algAutCongr_trans e e' he' f f' hf') σ).symm

/-- Conjugating along the inverse of an extension is the inverse of the conjugation. -/
theorem absoluteGaloisGroupFilteredEquiv_symm (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) :
    e.symm.absoluteGaloisGroupFilteredEquiv
        (fun a b ↦ by rw [← he, e.apply_symm_apply, e.apply_symm_apply]) e'.symm
        (symm_apply_algebraMap_of_compat he') S =
      (e.absoluteGaloisGroupFilteredEquiv he e' he' S).symm := by
  refine Subtype.ext ?_
  rw [FilteredEquiv.coe_symm, coe_absoluteGaloisGroupFilteredEquiv,
    coe_absoluteGaloisGroupFilteredEquiv]
  exact (algAutCongrContinuousMulEquiv_symm e e' he').symm

/-! ### The outer class -/

/-- **The outer filtered isomorphism induced by an isomorphism of local fields.** For
`e : K ≃+* K'` preserving the valuative relations, for instance a continuous one
(`RingHom.map_vle_map_iff_of_continuous`), this is the class in `Out_Filt(G_K, G_{K'}; S)` of the
conjugation along an extension of `e` to algebraic closures. It does not depend on the extension
(`RingEquiv.filteredOutMk_absoluteGaloisGroupFilteredEquiv`); the definition uses
`IsAlgClosure.equivOfEquiv`. -/
def absoluteGaloisGroupFilteredOut (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (S : Set ℝ) :
    FilteredOut (localAbsoluteUpperFiltration K) (localAbsoluteUpperFiltration K') S :=
  FilteredOut.mk <| e.absoluteGaloisGroupFilteredEquiv he
    (IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K') e)
    (IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure K') e) S

/-- **The outer class does not depend on the extension.** The conjugation along every extension
`e'` of `e` to algebraic closures has the outer class `e.absoluteGaloisGroupFilteredOut he S`: two
extensions differ by an automorphism of `AlgebraicClosure K'` over `K'`, so the two conjugations
differ by an inner automorphism of `G_{K'}`. -/
@[simp]
theorem filteredOutMk_absoluteGaloisGroupFilteredEquiv (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) :
    FilteredOut.mk (e.absoluteGaloisGroupFilteredEquiv he e' he' S) =
      e.absoluteGaloisGroupFilteredOut he S := by
  let eL := IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K') e
  have heL := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure K') e
  -- Both `e'` and `eL` extend `e`, so `τ = eL ∘ e'⁻¹` is an automorphism of `AlgebraicClosure K'`
  -- over `K'`, and conjugating along `eL` is conjugating along `e'` followed by conjugation by `τ`.
  let τ : Gal(AlgebraicClosure K'/K') := AlgEquiv.ofCommutes (e'.symm.trans eL) fun c' ↦ by
    rw [RingEquiv.trans_apply, symm_apply_algebraMap_of_compat he', heL, e.apply_symm_apply]
  have hτ (σ : Gal(AlgebraicClosure K/K)) :
      algAutCongr e eL heL σ = τ * algAutCongr e e' he' σ * τ⁻¹ := by
    refine AlgEquiv.ext fun y ↦ ?_
    simp [τ, AlgEquiv.ofCommutes_apply]
  -- `Field.absoluteGaloisGroup K'` is definitionally `Gal(AlgebraicClosure K'/K')`.
  let τ' : Field.absoluteGaloisGroup K' := τ
  refine FilteredOut.mk_eq_mk_iff.2 ⟨τ', Subtype.ext <| ContinuousMulEquiv.ext fun σ ↦ ?_⟩
  rw [FilteredEquiv.coe_trans, ContinuousMulEquiv.trans_apply, FilteredEquiv.coe_conj,
    ContinuousAut.conj_apply, coe_absoluteGaloisGroupFilteredEquiv,
    coe_absoluteGaloisGroupFilteredEquiv, algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply,
    algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
  exact (hτ σ).symm

/-- The identity of `K` induces the identity outer class. -/
@[simp]
theorem absoluteGaloisGroupFilteredOut_refl
    (h : ∀ a b : K, RingEquiv.refl K a ≤ᵥ RingEquiv.refl K b ↔ a ≤ᵥ b) (S : Set ℝ) :
    (RingEquiv.refl K).absoluteGaloisGroupFilteredOut h S = 1 := by
  have h' (c : K) : RingEquiv.refl (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure K) (RingEquiv.refl K c) := rfl
  rw [← filteredOutMk_absoluteGaloisGroupFilteredEquiv _ h _ h',
    absoluteGaloisGroupFilteredEquiv_refl, FilteredOut.mk_refl]

/-- **The outer class of a composite is the composite of the outer classes.** -/
theorem absoluteGaloisGroupFilteredOut_trans (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (f : K' ≃+* K'') (hf : ∀ a b : K', f a ≤ᵥ f b ↔ a ≤ᵥ b) (S : Set ℝ) :
    (e.trans f).absoluteGaloisGroupFilteredOut (fun a b ↦ (hf (e a) (e b)).trans (he a b)) S =
      (e.absoluteGaloisGroupFilteredOut he S).trans (f.absoluteGaloisGroupFilteredOut hf S) := by
  rw [← filteredOutMk_absoluteGaloisGroupFilteredEquiv e he _
      (IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure K') e),
    ← filteredOutMk_absoluteGaloisGroupFilteredEquiv f hf _
      (IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K') (AlgebraicClosure K'') f),
    FilteredOut.mk_trans_mk, ← absoluteGaloisGroupFilteredEquiv_trans]
  exact (filteredOutMk_absoluteGaloisGroupFilteredEquiv _ _ _ _ S).symm

/-- **The outer class of an inverse is the inverse of the outer class.** -/
theorem absoluteGaloisGroupFilteredOut_symm (e : K ≃+* K') (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b)
    (S : Set ℝ) :
    e.symm.absoluteGaloisGroupFilteredOut
        (fun a b ↦ by rw [← he, e.apply_symm_apply, e.apply_symm_apply]) S =
      (e.absoluteGaloisGroupFilteredOut he S).symm := by
  rw [← filteredOutMk_absoluteGaloisGroupFilteredEquiv e he _
      (IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure K) (AlgebraicClosure K') e),
    FilteredOut.symm_mk, ← absoluteGaloisGroupFilteredEquiv_symm]
  exact (filteredOutMk_absoluteGaloisGroupFilteredEquiv _ _ _ _ S).symm

/-- **The induced outer class on `n`-step solvable quotients** is represented, for every extension
`e'` of `e` to algebraic closures, by the isomorphism `G_K^n ≃ₜ* G_{K'}^n` induced by the
conjugation along `e'`. -/
theorem solvableQuotientMap_absoluteGaloisGroupFilteredOut (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) (n : ℕ) :
    FilteredOut.solvableQuotientMap n (e.absoluteGaloisGroupFilteredOut he S) =
      FilteredOut.mk
        ((e.absoluteGaloisGroupFilteredEquiv he e' he' S).solvableQuotientCongr n) := by
  rw [← filteredOutMk_absoluteGaloisGroupFilteredEquiv e he e' he',
    FilteredOut.solvableQuotientMap_mk]

/-- **The induced outer class on maximal pro-`p` quotients** is represented, for every extension
`e'` of `e` to algebraic closures, by the isomorphism of maximal pro-`p` quotients induced by the
conjugation along `e'`. -/
theorem maximalProPQuotientMap_absoluteGaloisGroupFilteredOut (e : K ≃+* K')
    (he : ∀ a b : K, e a ≤ᵥ e b ↔ a ≤ᵥ b) (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c)) (S : Set ℝ) (p : ℕ) :
    FilteredOut.maximalProPQuotientMap p (e.absoluteGaloisGroupFilteredOut he S) =
      FilteredOut.mk
        ((e.absoluteGaloisGroupFilteredEquiv he e' he' S).maximalProPQuotientCongr p) := by
  rw [← filteredOutMk_absoluteGaloisGroupFilteredEquiv e he e' he',
    FilteredOut.maximalProPQuotientMap_mk]

end RingEquiv
