/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.End.DiagonalAction
public import TauCeti.LinearAlgebra.LinearMap.LocallyFinite

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Decomposition into generalized eigenspaces

An injective endomorphism has no generalized eigenvectors with eigenvalue `0`. The generalized
eigenspaces of an endomorphism are independent (`Module.End.independent_maxGenEigenspace`), so
whenever they span the space, for instance in finite dimension over an algebraically closed field
(`Module.End.iSup_maxGenEigenspace_eq_top`) or for a locally finite endomorphism over such a field
(`LinearMap.IsLocallyFinite.iSup_maxGenEigenspace_eq_top`), they form an internal direct sum and an
endomorphism may be defined by prescribing a scalar on each of them. Spanning is all that is used,
so the eigenspace projections are available whenever it holds, e.g. in finite dimension when the
characteristic (equivalently minimal) polynomial of the endomorphism splits over the base field.

## Main results

* `Module.End.maxGenEigenspace_ne_bot_iff`: the scalars with a nonzero maximal generalized
  eigenspace are the eigenvalues.
* `Module.End.maxGenEigenspace_zero_eq_bot_of_injective`: an injective endomorphism has no
  generalized eigenvectors with eigenvalue `0`.
* `Module.End.HasEigenvalue.of_restrict_biSup_maxGenEigenspace`: an eigenvalue of the
  restriction of an endomorphism to the sum of its generalized eigenspaces for the scalars in a
  set `s` is an eigenvalue of the endomorphism lying in `s`.
* `Module.End.isInternal_maxGenEigenspace_comp`: if the generalized eigenspaces span, then those for
  the scalars `χ i` form an internal direct sum, for an injective family `χ` of scalars that
  contains all eigenvalues.
* `LinearMap.IsLocallyFinite.iSup_maxGenEigenspace_eq_top`: over an algebraically closed field, the
  generalized eigenspaces of a locally finite endomorphism span.
* `Module.End.isInternal_maxGenEigenspace`: over an algebraically closed field, the generalized
  eigenspaces form an internal direct sum.
* `Module.End.finrank_iSup_maxGenEigenspace`: in finite dimension, the sum of the generalized
  eigenspaces at the eigenvalues satisfying a predicate has as dimension the number of roots of the
  characteristic polynomial satisfying it, counted with multiplicity.
* `Module.End.scalarOn`: when the generalized eigenspaces of `F` span, the endomorphism acting on
  the generalized `μ`-eigenspace of `F` by a scalar `s μ`, with
  `Module.End.scalarOn_of_iSup_eq_top`, `Module.End.scalarOn_apply`, `Module.End.scalarOn_one`,
  `Module.End.scalarOn_mul` and `Module.End.commute_scalarOn`.
* `Module.End.scalarOn_mem_adjoin_singleton`: for an integral endomorphism `F`, the action by
  prescribed scalars on the generalized eigenspaces is a polynomial in `F` when they span.
* `Module.End.IsSemisimple.sum_smul_scalarOn_single`: a semisimple `F` whose eigenspaces span is
  the eigenvalue-weighted sum of its eigenspace projections.
-/

public section

namespace Module.End

open Function

/-- The maximal generalized eigenspace for `μ` is nonzero exactly when `μ` is an eigenvalue. -/
theorem maxGenEigenspace_ne_bot_iff {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {f : End K M} {μ : K} :
    f.maxGenEigenspace μ ≠ ⊥ ↔ f.HasEigenvalue μ :=
  hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos

/-- An injective endomorphism has no generalized eigenvectors with eigenvalue `0`. -/
theorem maxGenEigenspace_zero_eq_bot_of_injective {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {F : End R M} (hF : Injective F) : F.maxGenEigenspace 0 = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace F 0 v).mp hv
  rw [zero_smul, sub_zero] at hk
  have hinj : Injective ⇑(F ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hF.iterate k
  exact (Submodule.mem_bot R).mpr ((injective_iff_map_eq_zero _).mp hinj v hk)

/-- An eigenvalue `ν` of the restriction of `f` to the sum of its generalized eigenspaces for the
scalars in a set `s` is an eigenvalue of `f` lying in `s`. -/
theorem HasEigenvalue.of_restrict_biSup_maxGenEigenspace {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsDomain R] [IsTorsionFree R M] {f : End R M} {s : Set R}
    {ν : R} {hf : ∀ x ∈ ⨆ μ ∈ s, f.maxGenEigenspace μ, f x ∈ ⨆ μ ∈ s, f.maxGenEigenspace μ}
    (h : HasEigenvalue (f.restrict hf) ν) : f.HasEigenvalue ν ∧ ν ∈ s := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hxf : (x : M) ∈ f.eigenspace ν := f.eigenspace_restrict_le_eigenspace hf ν ⟨x, hx.1, rfl⟩
  have hx0 : (x : M) ≠ 0 := by simpa using hx.2
  refine ⟨hasEigenvalue_of_hasEigenvector ⟨hxf, hx0⟩, by_contra fun hν ↦ ?_⟩
  exact hasEigenvalue_iff.1 h <| eigenspace_restrict_eq_bot hf <|
    (f.independent_maxGenEigenspace.disjoint_biSup hν).mono_left eigenspace_le_maxGenEigenspace

/-- Let the generalized eigenspaces of `f` span `M`, and let `χ` be an injective family of scalars
whose range contains all eigenvalues of `f`. Then `M` is the internal direct sum of the generalized
eigenspaces of `f` for the scalars `χ i`. -/
theorem isInternal_maxGenEigenspace_comp {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [IsTorsionFree R M] [DecidableEq ι] {f : End R M} {χ : ι → R}
    (hχ : Injective χ) (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤)
    (h : ∀ μ, f.HasEigenvalue μ → μ ∈ Set.range χ) :
    DirectSum.IsInternal fun i ↦ f.maxGenEigenspace (χ i) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (f.independent_maxGenEigenspace.comp hχ) (eq_top_iff.2 (hf ▸ iSup_le fun μ ↦ ?_))
  by_cases hμ : f.maxGenEigenspace μ = ⊥
  · exact hμ.trans_le bot_le
  · obtain ⟨i, rfl⟩ := h μ (maxGenEigenspace_ne_bot_iff.1 hμ)
    exact le_iSup (fun i ↦ f.maxGenEigenspace (χ i)) i

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an algebraically closed field, the generalized eigenspaces of a locally finite endomorphism
span the space. -/
theorem _root_.LinearMap.IsLocallyFinite.iSup_maxGenEigenspace_eq_top [IsAlgClosed K]
    {f : End K V} (hf : LinearMap.IsLocallyFinite f) : ⨆ μ, f.maxGenEigenspace μ = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨W, hW, hWf, hv⟩ := LinearMap.isLocallyFinite_iff.1 hf v
  have : Module.Finite K W := Module.Finite.iff_fg.2 hW
  simpa using range_le_biSup_maxGenEigenspace_of_comp_eq (A := f.restrict hWf) (B := f)
    (X := W.subtype) (S := Set.univ) (LinearMap.ext fun _ ↦ rfl) (fun _ _ ↦ Set.mem_univ _)
    ⟨⟨v, hv⟩, rfl⟩

/-- The generalized eigenspaces of an endomorphism of a finite-dimensional vector space over an
algebraically closed field form an internal direct sum. -/
theorem isInternal_maxGenEigenspace [IsAlgClosed K] [FiniteDimensional K V] [DecidableEq K]
    (F : End K V) : DirectSum.IsInternal fun μ ↦ F.maxGenEigenspace μ :=
  isInternal_maxGenEigenspace_comp (h := fun μ _ ↦ ⟨μ, rfl⟩) injective_id
    (iSup_maxGenEigenspace_eq_top F)

/-- In finite dimension, the sum of the generalized eigenspaces of `F` at the eigenvalues
satisfying `p` has as dimension the number of roots of the characteristic polynomial of `F`
satisfying `p`, counted with multiplicity: the sum of the algebraic multiplicities of those
eigenvalues. No splitting of the characteristic polynomial is needed. -/
theorem finrank_iSup_maxGenEigenspace [FiniteDimensional K V] (F : End K V) (p : K → Prop)
    [DecidablePred p] :
    Module.finrank K ↥(⨆ (μ : K) (_ : p μ), F.maxGenEigenspace μ) =
      Multiset.card (F.charpoly.roots.filter p) := by
  classical
  have hind : iSupIndep fun μ : K ↦ ⨆ (_ : p μ), F.maxGenEigenspace μ :=
    F.independent_maxGenEigenspace.mono fun _ ↦ iSup_le fun _ ↦ le_rfl
  have hcount (μ : K) : Module.finrank K ↥(⨆ (_ : p μ), F.maxGenEigenspace μ) =
      (F.charpoly.roots.filter p).count μ := by
    rw [Multiset.count_filter, Polynomial.count_roots]
    split_ifs with h
    · rw [iSup_pos h, LinearMap.finrank_maxGenEigenspace_eq]
    · rw [iSup_neg h, finrank_bot]
  rw [TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind,
    finsum_congr hcount,
    finsum_eq_sum_of_support_subset _ (s := (F.charpoly.roots.filter p).toFinset)
      fun _ hμ ↦ Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 hμ),
    Multiset.toFinset_sum_count_eq]

open scoped Classical in
/-- The endomorphism acting on the generalized `μ`-eigenspace of `F` by the scalar `s μ`, when the
generalized eigenspaces of `F` span `V`, for instance in finite dimension over an algebraically
closed field (`Module.End.iSup_maxGenEigenspace_eq_top`); it is `0` when they do not span. -/
noncomputable def scalarOn (F : End K V) (s : K → K) : End K V :=
  if hF : ⨆ μ, F.maxGenEigenspace μ = ⊤ then
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top F.independent_maxGenEigenspace
      hF).diagonalAlgHom s
  else 0

open scoped Classical in
/-- If the generalized eigenspaces of `F` span, then `scalarOn F` is the diagonal action on the
internal direct sum of the generalized eigenspaces. -/
theorem scalarOn_of_iSup_eq_top {F : End K V} (hF : ⨆ μ, F.maxGenEigenspace μ = ⊤) (s : K → K) :
    scalarOn F s = (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      F.independent_maxGenEigenspace hF).diagonalAlgHom s := by
  simp only [scalarOn, hF, ↓reduceDIte]

/-- If the generalized eigenspaces of `F` span, then `scalarOn F s` acts on the generalized
`μ`-eigenspace of `F` by `s μ`. -/
theorem scalarOn_apply {F : End K V} (hF : ⨆ μ, F.maxGenEigenspace μ = ⊤) (s : K → K) {μ : K}
    {v : V} (hv : v ∈ F.maxGenEigenspace μ) : scalarOn F s v = s μ • v := by
  classical
  rw [scalarOn_of_iSup_eq_top hF]
  exact DirectSum.IsInternal.diagonalAlgHom_apply_of_mem _ s hv

/-- If the generalized eigenspaces of `F` do not span, then `scalarOn F s` is `0`. -/
theorem scalarOn_eq_zero {F : End K V} (hF : ⨆ μ, F.maxGenEigenspace μ ≠ ⊤) (s : K → K) :
    scalarOn F s = 0 := by
  simp [scalarOn, hF]

/-- If the generalized eigenspaces of `F` span, then acting by `1` on every one of them gives the
identity. -/
theorem scalarOn_one {F : End K V} (hF : ⨆ μ, F.maxGenEigenspace μ = ⊤) : scalarOn F 1 = 1 := by
  classical
  rw [scalarOn_of_iSup_eq_top hF, map_one]

/-- `scalarOn F` is multiplicative in the scalars. -/
theorem scalarOn_mul (F : End K V) (s t : K → K) :
    scalarOn F (s * t) = scalarOn F s * scalarOn F t := by
  classical
  by_cases hF : ⨆ μ, F.maxGenEigenspace μ = ⊤
  · simp only [scalarOn_of_iSup_eq_top hF, map_mul]
  · simp [scalarOn_eq_zero hF]

/-- `scalarOn F s` commutes with every endomorphism commuting with `F`. -/
theorem commute_scalarOn {F T : End K V} (hT : Commute F T) (s : K → K) :
    Commute (scalarOn F s) T := by
  classical
  by_cases hF : ⨆ μ, F.maxGenEigenspace μ = ⊤
  · rw [scalarOn_of_iSup_eq_top hF]
    exact (DirectSum.IsInternal.forall_commute_diagonalAlgHom_iff _ T).mpr
      (Submodule.mem_familyInvariant.mpr fun μ v hv ↦ mapsTo_maxGenEigenspace_of_comm hT μ hv) s
  · rw [scalarOn_eq_zero hF]
    exact Commute.zero_left T

open Polynomial in
/-- If `F` satisfies a nonzero polynomial, then `scalarOn F s` is a polynomial in `F`.
This applies to every endomorphism in finite dimension. When the generalized eigenspaces
span, each projection onto one of them along the others is therefore a polynomial in `F`. -/
theorem scalarOn_mem_adjoin_singleton (F : End K V) (hF : IsIntegral K F) (s : K → K) :
    scalarOn F s ∈ Algebra.adjoin K {F} := by
  classical
  rcases ne_or_eq (⨆ μ, F.maxGenEigenspace μ) ⊤ with hspan | hspan
  · rw [scalarOn_eq_zero hspan]
    exact zero_mem _
  -- Interpolate the constant residues modulo the primary factors of the minimal polynomial.
  let I (μ : (minpoly K F).roots.toFinset) : Ideal K[X] :=
    Ideal.span {(X - C μ.val) ^ (minpoly K F).rootMultiplicity μ.val}
  have hI : Pairwise (IsCoprime on I) := fun _ _ h ↦
    (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (pairwise_coprime_X_sub_C Subtype.val_injective h).pow
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal hI (fun μ ↦ C (s μ.val))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨p, Submodule.hom_ext_of_iSup_eq_top hspan fun μ v hv ↦ ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scalarOn_apply hspan s hv]
  have hdiv : (X - C μ) ^ (minpoly K F).rootMultiplicity μ ∣ p - C (s μ) := by
    by_cases hμ : (minpoly K F).IsRoot μ
    · exact Ideal.mem_span_singleton.mp
        (hp ⟨μ, Multiset.mem_toFinset.mpr ((mem_roots (minpoly.ne_zero hF)).mpr hμ)⟩)
    · rw [rootMultiplicity_eq_zero hμ, pow_zero]
      exact one_dvd _
  -- The complementary factor is coprime to every power of X - μ.
  obtain ⟨q, hq, hn⟩ := (minpoly K F).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly.ne_zero hF) μ
  have ha := minpoly.aeval K F
  rw [hq] at ha
  obtain ⟨k, _, hk⟩ := mem_genEigenspace.mp hv
  rw [← genEigenspace_nat, genEigenspace_nat_eq_ker_aeval] at hk
  have hz := ker_aeval_le_ker_aeval_of_isCoprime ha
    ((irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hn).pow_left hk
  have heq := aeval_apply_eq_zero_of_dvd hdiv (LinearMap.mem_ker.mp hz)
  simpa only [map_sub, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
    using heq

/-- A nonzero vector in a generalized eigenspace of a semisimple endomorphism is an eigenvector,
and its eigenvalue is a root of the minimal polynomial. -/
private theorem IsSemisimple.hasEigenvector_and_mem_roots [FiniteDimensional K V] [DecidableEq K]
    {F : End K V} (hF : F.IsSemisimple) {μ : K} {v : V} (hv : v ∈ F.maxGenEigenspace μ)
    (hv₀ : v ≠ 0) :
    F.HasEigenvector μ v ∧ μ ∈ (minpoly K F).roots.toFinset := by
  have hev : F.HasEigenvector μ v := hasEigenvector_iff.mpr
    ⟨(isFinitelySemisimple_iff_isSemisimple.mpr hF).maxGenEigenspace_eq_eigenspace μ ▸ hv, hv₀⟩
  refine ⟨hev, ?_⟩
  rw [Multiset.mem_toFinset,
    Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral F))]
  exact hasEigenvalue_iff_isRoot.mp (hasEigenvalue_of_hasEigenvector hev)

/-- A semisimple endomorphism of a finite-dimensional space whose eigenspaces span is the sum,
over its eigenvalues `α`, of `α` times the projection `scalarOn F (Pi.single α 1)` onto its
`α`-eigenspace along the others. -/
theorem IsSemisimple.sum_smul_scalarOn_single [FiniteDimensional K V] [DecidableEq K]
    {F : End K V} (hF : F.IsSemisimple) (hspan : ⨆ μ, F.maxGenEigenspace μ = ⊤) :
    ∑ α ∈ (minpoly K F).roots.toFinset, α • scalarOn F (Pi.single α 1) = F := by
  refine Submodule.hom_ext_of_iSup_eq_top hspan fun μ v hv ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  obtain ⟨hev, hμ⟩ := hF.hasEigenvector_and_mem_roots hv hv₀
  rw [LinearMap.sum_apply, hev.apply_eq_smul]
  simp only [LinearMap.smul_apply, scalarOn_apply hspan _ hv, Pi.single_apply, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp [hμ]

end Module.End
