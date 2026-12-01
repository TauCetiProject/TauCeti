/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Complete
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials
public import TauCeti.CategoryTheory.Preadditive.NSMul
public import TauCeti.RingTheory.Ideal.Operations

/-!
# Check: the spectral sequence component does not determine a morphism

Every decreasingly filtered object `F` of an abelian category is the abutment, in degree `0`, of
the cohomological spectral sequence from page `1` with zero differentials and with
`E_1^{p,−p} = gr^p F`, all other positions zero (`grConverging F`). For integers `a` and `b`,
multiplication by `a` on every page together with multiplication by `b` on the abutment
(`CategoryTheory.FilteredObject.zsmulHom b F`) is a morphism `grConverging F ⟶ grConverging F`
if and only if `b − a` kills every graded piece of `F` (`exists_hom_zsmul_iff`).

For the `ℓ`-adic filtration `F^p = ℓ^p ℤ` of `ℤ` (with `F^p = ℤ` for `p ≤ 0`), the graded pieces
are `ℓ^p ℤ / ℓ^{p+1} ℤ` for `p ≥ 0`, and an integer `m` kills all of them if and only if `ℓ ∣ m`
(`zsmul_id_gr_adicFiltration_eq_zero_iff`). With `f` multiplication by `2` on every page, `(f, 2)`
and `(f, 2 + ℓ)` are morphisms (`exists_hom_two`, `exists_hom_two_add`), while for `|ℓ| ≠ 1`,
`(f, 3)` is not (`not_exists_hom_three`). For `ℓ ≠ 0`, the forgetful functor from weakly
converging spectral sequences to spectral sequences is therefore not faithful
(`not_faithful_forgetSpectralSequence`).
-/

@[expose] public section

open CategoryTheory Limits ZeroObject FilteredObject SpectralSequence

namespace TauCeti.Examples.AdicNotFaithful

section General

variable {C : Type*} [Category* C] [Abelian C]

/-- The bidegree assignment `(p, q) ↦ (p, p + q)` of a cohomological spectral sequence starting at
page `1`. -/
abbrev assignment : BidegreeAssignment (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  BidegreeAssignment.cohomological 1

/-- `gr^p F` at the positions `(p, −p)` and `0` elsewhere. -/
noncomputable def grObj (F : FilteredObject C ℤᵒᵖ) (pq : ℤ × ℤ) : C :=
  if pq.1 + pq.2 = 0 then (gr pq.1).obj F else 0

lemma grObj_of_add_eq_zero (F : FilteredObject C ℤᵒᵖ) {pq : ℤ × ℤ} (h : pq.1 + pq.2 = 0) :
    grObj F pq = (gr pq.1).obj F :=
  ite_eq_left h

/-- The limit page at `(p, −p)` of the spectral sequence with zero differentials on `grObj F` is
`gr^p F`. -/
noncomputable def grComparison (F : FilteredObject C ℤᵒᵖ) (pq : ℤ × ℤ) (h : pq.1 + pq.2 = 0) :
    (ofZeroDifferentials (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1
      (grObj F)).limitPage pq ≅ (gr (assignment.fil pq)).obj F :=
  limitPageIsoOfZeroDifferentials (grObj F) pq ≪≫
    eqToIso ((grObj_of_add_eq_zero F h).trans (by rw [BidegreeAssignment.cohomological_fil]))

/-- The cohomological spectral sequence from page `1` with zero differentials and with
`E_1^{p,−p} = gr^p F`, every other position zero, converging weakly in degree `0` to `F`. -/
noncomputable abbrev grConverging (F : FilteredObject C ℤᵒᵖ) :
    WeaklyConvergingSpectralSequence C assignment {0} where
  E := ofZeroDifferentials _ 1 (grObj F)
  H _ := F
  V :=
    { hasLimitPageAt pq _ := inferInstance
      comparison pq h := grComparison F pq (by simpa using h)
      isZero_gr m _ s h := (h ⟨(s, m - s), rfl, by simp⟩).elim }

instance hasLimitPageAt_grConverging (F : FilteredObject C ℤᵒᵖ) (pq : ℤ × ℤ) :
    (grConverging F).E.HasLimitPageAt pq :=
  hasLimitPageAt_ofZeroDifferentials _ _

/-- Multiplication by `a` on every page of `grConverging F`. -/
noncomputable def pageZsmul (a : ℤ) (F : FilteredObject C ℤᵒᵖ) :
    (grConverging F).E ⟶ (grConverging F).E :=
  ofZeroDifferentialsMap _ 1 fun pq ↦ a • 𝟙 (grObj F pq)

/-- Multiplication by `a` on every page and by `b` on the abutment is a morphism of weakly
converging spectral sequences `grConverging F ⟶ grConverging F` if and only if `b − a` kills every
graded piece of `F`. -/
theorem exists_hom_zsmul_iff (F : FilteredObject C ℤᵒᵖ) (a b : ℤ) :
    (∃ φ : grConverging F ⟶ grConverging F, φ.f = pageZsmul a F ∧ φ.h 0 = zsmulHom b F) ↔
      ∀ p, (b - a) • 𝟙 ((gr p).obj F) = 0 := by
  -- through the comparison isomorphism `β`, multiplication by `a` on the pages is `a • β`
  have key : ∀ pq (hpq : pq.1 + pq.2 = 0),
      (pageZsmul a F).limitPageMap pq ≫ (grComparison F pq hpq).hom =
        a • (grComparison F pq hpq).hom := by
    intro pq hpq
    unfold pageZsmul
    rw [limitPageMap_ofZeroDifferentialsMap]
    simp only [grComparison, Iso.trans_hom, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  constructor
  · rintro ⟨φ, hf, hh⟩ p
    have hmem : assignment.deg (p, -p) ∈ ({0} : Set ℤ) := by simp
    have hh' : φ.h (assignment.deg (p, -p)) = zsmulHom b F := by
      have hdeg : assignment.deg (p, -p) = 0 := by simp
      rw [hdeg]
      exact hh
    have h := φ.comm (p, -p) hmem
    dsimp only at h
    rw [hf, key, hh', gr_map_zsmulHom] at h
    exact (Iso.zsmul_hom_eq_hom_comp_zsmul_iff _ a b).1 h
  · intro h
    refine ⟨{ f := pageZsmul a F, h := fun _ ↦ zsmulHom b F, comm := fun pq hpq ↦ ?_ }, rfl, rfl⟩
    dsimp only
    rw [key, gr_map_zsmulHom]
    exact (Iso.zsmul_hom_eq_hom_comp_zsmul_iff _ a b).2 (h _)

end General

section Adic

variable {ℓ : ℤ}

/-- The `ℓ`-adic filtration `F^p = ℓ^p ℤ` of `ℤ`, with `F^p = ℤ` for `p ≤ 0`. -/
noncomputable abbrev adic (ℓ : ℤ) : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  adicFiltration (Ideal.span {ℓ}) ℤ

/-- An integer `m` kills the class of `x` in `ℓ^p ℤ / ℓ^{p+1} ℤ` if and only if
`ℓ^{p+1} ∣ m x`. -/
lemma zsmul_mk_eq_zero_iff (m p : ℤ) (x : ↥(Ideal.span {ℓ} ^ p.toNat • (⊤ : Submodule ℤ ℤ))) :
    m • Submodule.Quotient.mk (p := (Ideal.span {ℓ} ^ (p + 1).toNat • (⊤ : Submodule ℤ ℤ)).comap
      (Submodule.subtype _)) x = 0 ↔ ℓ ^ (p + 1).toNat ∣ m • (x : ℤ) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, SetLike.val_smul, Ideal.mem_span_singleton_pow_smul_top_iff]

/-- An integer `m` kills every graded piece `ℓ^p ℤ / ℓ^{p+1} ℤ` of the `ℓ`-adic filtration of `ℤ`
if and only if `ℓ ∣ m`. -/
theorem zsmul_id_gr_adicFiltration_eq_zero_iff (m : ℤ) :
    (∀ p, m • 𝟙 ((gr p).obj (adic ℓ)) = 0) ↔ ℓ ∣ m := by
  have e (p : ℤ) := grIsoOfAntitone _ (antitone_adicFiltration_step (Ideal.span {ℓ}) ℤ) p
  rw [forall_congr' fun p ↦ (e p).zsmul_id_eq_zero_iff m]
  simp only [ModuleCat.zsmul_id_eq_zero_iff]
  constructor
  · intro h
    have h0 := h 0 (Submodule.Quotient.mk
      ⟨1, (Ideal.mem_span_singleton_pow_smul_top_iff ℓ 1 0).2 (by simp)⟩)
    simpa using (zsmul_mk_eq_zero_iff m 0 _).1 h0
  · rintro ⟨k, rfl⟩ p y
    induction y using Submodule.Quotient.induction_on with | _ x
    rw [zsmul_mk_eq_zero_iff]
    obtain ⟨c, hc⟩ := (Ideal.mem_span_singleton_pow_smul_top_iff ℓ x p.toNat).1 x.property
    refine Dvd.dvd.trans (pow_dvd_pow ℓ (show (p + 1).toNat ≤ p.toNat + 1 by lia)) ?_
    exact ⟨k * c, by rw [smul_eq_mul, hc, pow_succ]; ring⟩

/-- `grConverging` of the `ℓ`-adic filtration of `ℤ`: `E_1^{p,−p} = ℓ^p ℤ / ℓ^{p+1} ℤ` for
`p ≥ 0`, all differentials zero, converging weakly in degree `0` to `ℤ` with `F^p = ℓ^p ℤ`. -/
noncomputable abbrev adicConverging (ℓ : ℤ) :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {0} :=
  grConverging (adic ℓ)

/-- Multiplication by `b` on the abutment and by `2` on every page is a morphism of
`adicConverging ℓ` if and only if `b ≡ 2 mod ℓ`. -/
theorem exists_hom_iff (b : ℤ) :
    (∃ φ : adicConverging ℓ ⟶ adicConverging ℓ,
      φ.f = pageZsmul 2 (adic ℓ) ∧ φ.h 0 = zsmulHom b (adic ℓ)) ↔ ℓ ∣ b - 2 := by
  rw [exists_hom_zsmul_iff, zsmul_id_gr_adicFiltration_eq_zero_iff]

/-- `(f, 2)` is a morphism, for `f` multiplication by `2` on every page. -/
theorem exists_hom_two :
    ∃ φ : adicConverging ℓ ⟶ adicConverging ℓ,
      φ.f = pageZsmul 2 (adic ℓ) ∧ φ.h 0 = zsmulHom 2 (adic ℓ) :=
  (exists_hom_iff 2).2 (by simp)

/-- `(f, 2 + ℓ)` is a morphism, for `f` multiplication by `2` on every page. -/
theorem exists_hom_two_add :
    ∃ φ : adicConverging ℓ ⟶ adicConverging ℓ,
      φ.f = pageZsmul 2 (adic ℓ) ∧ φ.h 0 = zsmulHom (2 + ℓ) (adic ℓ) :=
  (exists_hom_iff (2 + ℓ)).2 (by simp)

/-- `(f, 3)` is not a morphism when `|ℓ| ≠ 1`, for `f` multiplication by `2` on every page:
`3 − 2 = 1` is not divisible by `ℓ`. -/
theorem not_exists_hom_three (hℓ : ℓ.natAbs ≠ 1) :
    ¬ ∃ φ : adicConverging ℓ ⟶ adicConverging ℓ,
      φ.f = pageZsmul 2 (adic ℓ) ∧ φ.h 0 = zsmulHom 3 (adic ℓ) := by
  rw [exists_hom_iff]
  exact fun h ↦ hℓ (Int.isUnit_iff_natAbs_eq.1 (isUnit_of_dvd_one (by simpa using h)))

/-- **`f` does not determine `h`.** For `ℓ ≠ 0`, the forgetful functor from weakly converging
spectral sequences to spectral sequences is not faithful: `(f, 2)` and `(f, 2 + ℓ)` are distinct
morphisms with the same spectral sequence component. -/
theorem not_faithful_forgetSpectralSequence (hℓ : ℓ ≠ 0) :
    ¬ (WeaklyConvergingSpectralSequence.forgetSpectralSequence (ModuleCat.{0} ℤ) assignment
      {0}).Faithful := by
  intro hfaith
  obtain ⟨φ, hφf, hφh⟩ := exists_hom_two (ℓ := ℓ)
  obtain ⟨ψ, hψf, hψh⟩ := exists_hom_two_add (ℓ := ℓ)
  have heq : φ = ψ := (WeaklyConvergingSpectralSequence.forgetSpectralSequence _ _ _).map_injective
    (by rw [WeaklyConvergingSpectralSequence.forgetSpectralSequence_map,
      WeaklyConvergingSpectralSequence.forgetSpectralSequence_map, hφf, hψf])
  have h := congrArg (fun χ : adicConverging ℓ ⟶ adicConverging ℓ ↦
    ModuleCat.Hom.hom (χ.h 0).hom (1 : ℤ)) heq
  simp only [hφh, hψh, zsmulHom_hom] at h
  simp [hℓ] at h

end Adic

end TauCeti.Examples.AdicNotFaithful
