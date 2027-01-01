/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.PruferDomain
public import TauCeti.LinearAlgebra.BilinearForm.Localization
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Descent of Lagrangians over Prüfer domains

For a finite module over a Prüfer domain, a Lagrangian over an injective localization
contracts to a Lagrangian, and extending scalars recovers the original submodule.
For the fraction field of a Dedekind domain, the symmetric case follows the descent
argument in the proof of Knebusch and Scharlau (1971), Lemma 1.4, as cited by Calmès et al.,
*Hermitian K-theory for stable ∞-categories III*, proof of Corollary 2.3.16 (p. 48).

Contraction means preimage along `x ↦ 1 ⊗ₜ x`, so it works even for modules with torsion.
Testing orthogonality on generators avoids any symmetry or perfection assumption.

Descent from the fraction field also shows that Lagrangians of symmetric forms can be cancelled from
orthogonal sums (`LinearMap.BilinForm.exists_isLagrangian_of_exists_isLagrangian_prod`): if `C` and
`B ⊕ C` have Lagrangians, then so does `B`. Over a field, if `N'` is a Lagrangian of `C` and `N` is
one of `B ⊕ C`, then the vectors `x` such that `(x, a)` lies in `N` for some `a` in `N'` form a
Lagrangian of `B`. This is sublagrangian reduction along `0 ⊕ N'`; compare Milnor and Husemoller,
*Symmetric Bilinear Forms*, Chapter I.
-/

public section

open TensorProduct

namespace LinearMap.BilinForm

/-- Injective localization carries a bilinear Lagrangian to a Lagrangian. -/
theorem IsLagrangian.baseChange_of_isLocalization {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M}
    (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] {L : Submodule R M}
    (h : B.IsLagrangian L) : (B.baseChange K).IsLagrangian (L.baseChange K) := by
  obtain ⟨P, hP⟩ := h.isComplemented
  refine ⟨⟨P.baseChange K, ?_⟩, ?_⟩
  · rw [Submodule.baseChange_eq_localized' K p, Submodule.baseChange_eq_localized' K p]
    exact hP.map (Submodule.localized'FrameHom K p (TensorProduct.mk R K M 1))
  · rw [orthogonal_baseChange_of_isLocalization K p, h.orthogonal_eq]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

variable [IsDomain R] [TauCeti.IsPruferDomain R]

variable {K : Type*} [CommSemiring K] [Algebra R K] [FaithfulSMul R K]
  (p : Submonoid R) [IsLocalization p K]

include p in
/-- Over a Prüfer domain, a bilinear Lagrangian over an injective localization descends
by contraction when the quotient by the contraction is finitely generated. -/
theorem IsLagrangian.comap_mk {V : Submodule K (K ⊗[R] M)}
    [Module.Finite R (M ⧸ (V.restrictScalars R).comap (TensorProduct.mk R K M 1))]
    (h : (B.baseChange K).IsLagrangian V) :
    B.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  apply isLagrangian_iff_orthogonal_eq.mpr
  rw [orthogonal_comap_mk K p, h.orthogonal_eq]

variable [Module.Finite R M]

/-- A form on a finite module over a Prüfer domain admits a Lagrangian exactly
when its extension to an injective localization does, including in characteristic two. -/
theorem exists_isLagrangian_baseChange_iff (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (p : Submonoid R) [IsLocalization p K] (B : LinearMap.BilinForm R M) :
    (∃ V, (B.baseChange K).IsLagrangian V) ↔ ∃ L, B.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk p⟩
  · rintro ⟨L, hL⟩
    exact ⟨_, hL.baseChange_of_isLocalization K p⟩

/-! ### Cancellation of Lagrangians -/

/-- Over a field, a Lagrangian `N` of `B ⊕ C` and a Lagrangian `N'` of `C` give the Lagrangian of
`B` which consists of all `x` such that `(x, a)` lies in `N` for some `a` in `N'`. -/
private theorem IsLagrangian.map_fst_inf_prod {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {B : LinearMap.BilinForm F V} {C : LinearMap.BilinForm F W} (hB : B.IsSymm) (hC : C.IsSymm)
    {N : Submodule F (V × W)} {N' : Submodule F W}
    (h : (B.prod C).IsLagrangian N) (h' : C.IsLagrangian N') :
    B.IsLagrangian ((N ⊓ Submodule.prod ⊤ N').map (LinearMap.fst F V W)) := by
  have hD : (B.prod C).IsRefl := (isSymm_prod_iff.2 ⟨hB, hC⟩).isRefl
  -- `N ⊔ 0 ⊕ N'` contains the radical, so it is its own double orthogonal complement.
  have hW : (B.prod C).orthogonal ((B.prod C).orthogonal (N ⊔ Submodule.prod ⊥ N')) =
      N ⊔ Submodule.prod ⊥ N' := by
    have hN : (B.prod C).orthogonal ⊤ ≤ N := (orthogonal_le le_top).trans h.orthogonal_eq.le
    have h₁ := finrank_add_finrank_orthogonal hD (N ⊔ Submodule.prod ⊥ N')
    have h₂ := finrank_add_finrank_orthogonal hD
      ((B.prod C).orthogonal (N ⊔ Submodule.prod ⊥ N'))
    rw [inf_eq_right.2 (hN.trans le_sup_left)] at h₁
    rw [inf_eq_right.2 (orthogonal_le le_top)] at h₂
    exact (Submodule.eq_of_le_of_finrank_eq (le_orthogonal_orthogonal hD) (by omega)).symm
  refine ⟨exists_isCompl _, le_antisymm (fun x hx ↦ ?_) ?_⟩
  · -- If `x` is orthogonal to the submodule, then `(x, 0)` lies in `(N ⊔ 0 ⊕ N')ᗮᗮ`.
    have hx' : (x, (0 : W)) ∈ N ⊔ Submodule.prod ⊥ N' := by
      rw [← hW]
      refine mem_orthogonal_iff.2 fun y hy ↦ ?_
      rw [mem_orthogonal_iff] at hy
      have hyN : y ∈ N := h.mem_iff.2 fun z hz ↦ hy z (Submodule.mem_sup_left hz)
      have hyN' : y.2 ∈ N' := h'.mem_iff.2 fun z hz ↦ by
        simpa using hy (0, z) (Submodule.mem_sup_right ⟨Submodule.zero_mem _, hz⟩)
      simpa using mem_orthogonal_iff.1 hx y.1 ⟨y, ⟨hyN, Submodule.mem_top, hyN'⟩, rfl⟩
    obtain ⟨y, hy, z, ⟨hz, hz'⟩, hyz⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨hyz₁, hyz₂⟩ := Prod.ext_iff.1 hyz
    refine ⟨y, ⟨hy, Submodule.mem_top, ?_⟩, ?_⟩
    · rw [eq_neg_of_add_eq_zero_left hyz₂]
      exact N'.neg_mem hz'
    · simpa [(Submodule.mem_bot F).1 hz] using hyz₁
  · rintro _ ⟨y, ⟨hy, -, hy'⟩, rfl⟩
    refine mem_orthogonal_iff.2 ?_
    rintro _ ⟨z, ⟨hz, -, hz'⟩, rfl⟩
    simpa [h'.apply_eq_zero hz' hy'] using h.apply_eq_zero hz hy

/-- **Cancellation of Lagrangians** over a Prüfer domain, for instance a field or a Dedekind domain:
if `C` and the orthogonal sum `B ⊕ C` have Lagrangians, and the forms are symmetric, then `B` has a
Lagrangian. -/
theorem exists_isLagrangian_of_exists_isLagrangian_prod {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] {C : LinearMap.BilinForm R N} (hB : B.IsSymm) (hC : C.IsSymm)
    (h : ∃ L, (B.prod C).IsLagrangian L) (h' : ∃ L, C.IsLagrangian L) : ∃ L, B.IsLagrangian L := by
  let K := FractionRing R
  rw [← exists_isLagrangian_baseChange_iff K (nonZeroDivisors R)] at h h' ⊢
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  let e := TauCeti.bilinFormBaseChangeProdIsometry K B C
  have he : ((B.baseChange K).prod (C.baseChange K)).IsLagrangian
      (L.map e.toLinearEquiv.toLinearMap) :=
    ⟨exists_isCompl _, by rw [← e.map_orthogonal, hL.orthogonal_eq]⟩
  exact ⟨_, he.map_fst_inf_prod (isSymm_baseChange K hB) (isSymm_baseChange K hC) hL'⟩

end LinearMap.BilinForm
