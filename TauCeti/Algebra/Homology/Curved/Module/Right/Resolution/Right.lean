/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Coinduced
public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Injective.Basic

/-!
# Graded-injective resolutions of curved right modules

This file defines right resolutions in the closed abelian category of curved differential graded
right modules. A `RightResolution` of a curved module `M` is a sequence of short exact sequences
`0 ⟶ K_n ⟶ I_n ⟶ K_{n+1} ⟶ 0` in the closed abelian category starting from `M ≅ K_0`.
Iterating `exists_mono_to_coinducedObj_injective` and cokernels produces a canonical
graded-injective right resolution `RightResolution.ofGradedInjective M`.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.RightResolution`: a right resolution of a curved right module by
  short exact sequences in the closed abelian category.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.ofGradedInjective`: a canonical right resolution
  whose terms are graded-injective curved right modules.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.diff`: the horizontal differential
  `δ_n = π_n ≫ ι_{n+1} : I_n ⟶ I_{n+1}` of a right resolution.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.aug`: the augmentation
  `cosyzygyZeroIso.hom ≫ ι_0` from `M` to `I_0`.

## Main results

* `TauCeti.CurvedDGRightModuleCat.RightResolution.injective_ofGradedInjective_term`: every term
  of `RightResolution.ofGradedInjective M` is graded-injective.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.isZero_homotopy_ofGradedInjective_term`: every
  term of `RightResolution.ofGradedInjective M` is contractible in the curved homotopy category.
* `TauCeti.CurvedDGRightModuleCat.RightResolution.exact_aug_diff` and
  `TauCeti.CurvedDGRightModuleCat.RightResolution.exact_diff`: exactness of the augmented
  resolution `0 ⟶ M ⟶ I_0 ⟶ I_1 ⟶ ⋯`.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.6.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.9, Theorem 7.9(a).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

local instance : SetLike.GradedMonoid (InternalGrading.ofDecomposition 𝒜).piece := by
  rw [InternalGrading.ofDecomposition_piece]
  infer_instance

/-! ### Right resolutions in the closed abelian category -/

/-- A **right resolution** of a curved right module `M`: a chain of short exact sequences
`0 ⟶ K_n ⟶ I_n ⟶ K_{n+1} ⟶ 0` in the closed abelian category starting from `M ≅ K_0`. -/
structure RightResolution (M : CurvedDGRightModuleCat.{u, u, u} h) where
  /-- The `n`-th cosyzygy curved module `K_n`. -/
  cosyzygy : ℕ → CurvedDGRightModuleCat.{u, u, u} h
  /-- The `n`-th resolution term `I_n`. -/
  term : ℕ → CurvedDGRightModuleCat.{u, u, u} h
  /-- Identification of `M` with the `0`-th cosyzygy `K_0`. -/
  cosyzygyZeroIso :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cosyzygy 0)
  /-- The cosyzygy inclusion `K_n ⟶ I_n`. -/
  ι : ∀ n, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cosyzygy n) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (term n)
  /-- The quotient morphism `I_n ⟶ K_{n+1}`. -/
  π : ∀ n, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (term n) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cosyzygy (n + 1))
  /-- Exactness composition `ι_n ≫ π_n = 0`. -/
  ι_comp_π : ∀ n, ι n ≫ π n = 0
  /-- Each triple `0 ⟶ K_n ⟶ I_n ⟶ K_{n+1} ⟶ 0` is short exact. -/
  shortExact : ∀ n, (ShortComplex.mk (ι n) (π n) (ι_comp_π n)).ShortExact

namespace RightResolution

section Canonical

/-- For a monomorphism `f` in the closed category of curved right modules, the short complex
`M ⟶ N ⟶ cokernelObj f` is short exact. -/
private theorem shortExact_cokernelπ {M N : CurvedDGRightModuleCat.{u, u, u} h}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) [Mono f] :
    (ShortComplex.mk f (cokernelπ f) (comp_cokernelπ f)).ShortExact := by
  let e : CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f) ≅ cokernelCocone f :=
    Cofork.ext (eqToIso (cokernelCocone_pt f).symm)
      (by simp only [Cofork.ofπ_pt, Cofork.π_ofπ, eqToIso.hom]
          rw [← cokernelCocone_π f, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  have hcolim : IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
    (IsColimit.equivIsoColimit e).symm (cokernelIsColimit f)
  have : Epi (cokernelπ f) := epi_of_isColimit_cofork hcolim
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ hcolim }

/-- One chosen contractible graded-injective monomorphism out of a curved module, used to build a
canonical graded-injective right resolution recursively. -/
private noncomputable def gradedInjectiveHull (K : CurvedDGRightModuleCat.{u, u, u} h) :
    Σ' (I : CurvedDGRightModuleCat.{u, u, u} h)
      (i : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) K ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) I),
      Mono i ∧ Injective (toGradedModuleCat I) ∧ IsZero (DGHomotopyCategory.of R I) :=
  let hcov := exists_mono_to_coinducedObj_injective (R := R) K
  let J := Classical.choose hcov
  let hcov' := Classical.choose_spec hcov
  have : Injective J := Classical.choose hcov'
  let hcov'' := Classical.choose_spec hcov'
  let i := Classical.choose hcov''
  have hi : Mono i := Classical.choose_spec hcov''
  ⟨coinducedObj h J, i, hi, inferInstance, isZero_homotopy_coinducedObj h J⟩

private noncomputable def canonicalCosyzygy (M : CurvedDGRightModuleCat.{u, u, u} h) :
    ℕ → CurvedDGRightModuleCat.{u, u, u} h
  | 0 => M
  | n + 1 => cokernelObj (gradedInjectiveHull (canonicalCosyzygy M n)).snd.fst

/-- Every curved right module admits a right resolution whose terms are graded-injective curved
right modules. -/
noncomputable def ofGradedInjective (M : CurvedDGRightModuleCat.{u, u, u} h) :
    RightResolution M where
  cosyzygy := canonicalCosyzygy M
  term n := (gradedInjectiveHull (canonicalCosyzygy M n)).fst
  cosyzygyZeroIso := Iso.refl _
  ι n := (gradedInjectiveHull (canonicalCosyzygy M n)).snd.fst
  π n := cokernelπ (gradedInjectiveHull (canonicalCosyzygy M n)).snd.fst
  ι_comp_π _ := comp_cokernelπ _
  shortExact n :=
    have : Mono (gradedInjectiveHull (canonicalCosyzygy M n)).snd.fst :=
      (gradedInjectiveHull (canonicalCosyzygy M n)).snd.snd.1
    shortExact_cokernelπ _

/-- Every term of the canonical resolution `RightResolution.ofGradedInjective M` is
graded-injective. -/
instance injective_ofGradedInjective_term (M : CurvedDGRightModuleCat.{u, u, u} h) (n : ℕ) :
    Injective (toGradedModuleCat ((ofGradedInjective M).term n)) :=
  (gradedInjectiveHull (canonicalCosyzygy M n)).snd.snd.2.1

/-- Every term of the canonical resolution `RightResolution.ofGradedInjective M` is contractible
in the curved homotopy category. -/
theorem isZero_homotopy_ofGradedInjective_term (M : CurvedDGRightModuleCat.{u, u, u} h)
    (n : ℕ) :
    IsZero (DGHomotopyCategory.of R ((ofGradedInjective M).term n)) :=
  (gradedInjectiveHull (canonicalCosyzygy M n)).snd.snd.2.2

end Canonical

variable {M : CurvedDGRightModuleCat.{u, u, u} h} (r : RightResolution M)

/-- On elements, `r.ι n` followed by `r.π n` vanishes. -/
@[simp]
theorem closedHom_π_ι_apply (n : ℕ) (x : r.cosyzygy n) :
    closedHom (r.π n) (closedHom (r.ι n) x) = 0 :=
  closedHom_apply_eq_zero_of_comp_eq_zero (r.ι_comp_π n) x

/-- The internal horizontal differential `δ_n = π_n ≫ ι_{n+1} : I_n ⟶ I_{n+1}` of a right
resolution. -/
noncomputable def diff (n : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.term n) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.term (n + 1)) :=
  r.π n ≫ r.ι (n + 1)

/-- The `n`-th horizontal differential factors as `r.π n ≫ r.ι (n + 1)`. -/
theorem diff_eq (n : ℕ) : r.diff n = r.π n ≫ r.ι (n + 1) :=
  (rfl)

/-- On elements, `closedHom (r.diff n)` applies `π_n` followed by `ι_{n+1}`. -/
@[simp]
theorem closedHom_diff_apply (n : ℕ) (x : r.term n) :
    closedHom (r.diff n) x = closedHom (r.ι (n + 1)) (closedHom (r.π n) x) := by
  rw [diff_eq, closedHom_comp, LinearMap.comp_apply]

/-- Adjacent horizontal differentials compose to zero. -/
@[reassoc (attr := simp)]
theorem diff_comp_diff (n : ℕ) : r.diff n ≫ r.diff (n + 1) = 0 := by
  simp only [diff_eq, Category.assoc]
  rw [← Category.assoc (r.ι (n + 1)), r.ι_comp_π, Limits.zero_comp, Limits.comp_zero]

/-- On elements, consecutive horizontal differentials compose to zero. -/
theorem closedHom_diff_diff_apply (n : ℕ) (x : r.term n) :
    closedHom (r.diff (n + 1)) (closedHom (r.diff n) x) = 0 :=
  closedHom_apply_eq_zero_of_comp_eq_zero (r.diff_comp_diff n) x

/-- The inclusion `ι_n` followed by `r.diff n` vanishes. -/
@[reassoc (attr := simp)]
theorem ι_comp_diff (n : ℕ) : r.ι n ≫ r.diff n = 0 := by
  rw [diff_eq, ← Category.assoc, r.ι_comp_π, Limits.zero_comp]

/-- On elements, `r.ι n` followed by `r.diff n` vanishes. -/
theorem closedHom_diff_ι_apply (n : ℕ) (x : r.cosyzygy n) :
    closedHom (r.diff n) (closedHom (r.ι n) x) = 0 :=
  closedHom_apply_eq_zero_of_comp_eq_zero (r.ι_comp_diff n) x

/-- The augmentation morphism `M ⟶ I_0` of a right resolution, given by
`cosyzygyZeroIso.hom ≫ ι_0`. -/
noncomputable def aug :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (r.term 0) :=
  r.cosyzygyZeroIso.hom ≫ r.ι 0

/-- The augmentation factors as `r.cosyzygyZeroIso.hom ≫ r.ι 0`. -/
theorem aug_eq : r.aug = r.cosyzygyZeroIso.hom ≫ r.ι 0 :=
  (rfl)

/-- On elements, `closedHom r.aug` applies `cosyzygyZeroIso.hom` followed by `ι_0`. -/
@[simp]
theorem closedHom_aug_apply (x : M) :
    closedHom r.aug x = closedHom (r.ι 0) (closedHom r.cosyzygyZeroIso.hom x) := by
  rw [aug_eq, closedHom_comp, LinearMap.comp_apply]

/-- The augmentation followed by the `0`-th horizontal differential vanishes. -/
@[reassoc (attr := simp)]
theorem aug_comp_diff : r.aug ≫ r.diff 0 = 0 := by
  rw [aug_eq, Category.assoc, r.ι_comp_diff 0, Limits.comp_zero]

/-- In a right resolution, each `r.ι n` is a monomorphism. -/
instance mono_ι (n : ℕ) : Mono (r.ι n) :=
  (r.shortExact n).mono_f

/-- In a right resolution, each `r.π n` is an epimorphism. -/
instance epi_π (n : ℕ) : Epi (r.π n) :=
  (r.shortExact n).epi_g

/-- The augmentation `M ⟶ I_0` of a right resolution is a monomorphism. -/
instance mono_aug : Mono r.aug := by
  rw [aug_eq]
  exact mono_comp r.cosyzygyZeroIso.hom (r.ι 0)

/-- In a right resolution, `closedHom (r.ι n)` is injective. -/
theorem closedHom_ι_injective (n : ℕ) : Function.Injective (closedHom (r.ι n)) :=
  (shortExact_iff.1 (r.shortExact n)).1

/-- In a right resolution, `closedHom (r.π n)` is surjective. -/
theorem closedHom_π_surjective (n : ℕ) : Function.Surjective (closedHom (r.π n)) :=
  (shortExact_iff.1 (r.shortExact n)).2.1

/-- The augmentation `M ⟶ I_0` is injective on elements. -/
theorem closedHom_aug_injective : Function.Injective (closedHom r.aug) :=
  (GradedModuleCat.mono_iff_injective _).1
    (inferInstance : Mono ((forgetDifferential (h := h)).map r.aug))

/-- In a right resolution, `closedHom (r.ι n)` and `closedHom (r.π n)` are exact. -/
theorem exact_ι_π (n : ℕ) : Function.Exact (closedHom (r.ι n)) (closedHom (r.π n)) :=
  (shortExact_iff.1 (r.shortExact n)).2.2

/-- The augmented sequence `M ⟶ I_0 ⟶ I_1` is exact at `I_0` in the closed abelian category. -/
theorem exact_aug_diff : (ShortComplex.mk r.aug (r.diff 0) r.aug_comp_diff).Exact :=
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := r.cosyzygyZeroIso.inv
       τ₂ := 𝟙 _
       τ₃ := r.ι 1
       comm₁₂ := by simp [aug_eq]
       comm₂₃ := by simp [diff_eq] } :
      ShortComplex.mk (r.ι 0) (r.π 0) (r.ι_comp_π 0) ⟶
        ShortComplex.mk r.aug (r.diff 0) r.aug_comp_diff)).mp (r.shortExact 0).exact

/-- Consecutive horizontal differentials `I_n ⟶ I_{n+1} ⟶ I_{n+2}` are exact in the closed
abelian category. -/
theorem exact_diff (n : ℕ) :
    (ShortComplex.mk (r.diff n) (r.diff (n + 1)) (r.diff_comp_diff n)).Exact := by
  have hzero : r.diff n ≫ r.π (n + 1) = 0 := by
    rw [diff_eq, Category.assoc, r.ι_comp_π, Limits.comp_zero]
  have h1 : (ShortComplex.mk (r.diff n) (r.π (n + 1)) hzero).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      ({ τ₁ := r.π n
         τ₂ := 𝟙 _
         τ₃ := 𝟙 _
         comm₁₂ := by simp [diff_eq]
         comm₂₃ := by simp } :
        ShortComplex.mk (r.diff n) (r.π (n + 1)) hzero ⟶
          ShortComplex.mk (r.ι (n + 1)) (r.π (n + 1)) (r.ι_comp_π (n + 1)))).mpr
      (r.shortExact (n + 1)).exact
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := 𝟙 _
       τ₂ := 𝟙 _
       τ₃ := r.ι (n + 2)
       comm₁₂ := by simp
       comm₂₃ := by simp [diff_eq] } :
      ShortComplex.mk (r.diff n) (r.π (n + 1)) hzero ⟶
        ShortComplex.mk (r.diff n) (r.diff (n + 1)) (r.diff_comp_diff n))).mp h1

end RightResolution

end TauCeti.CurvedDGRightModuleCat
