/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Complete
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials

/-!
# Check: the spectral sequence component does not determine a morphism

Every decreasingly filtered object `F` of an abelian category is the abutment, in degree `0`, of
the cohomological spectral sequence from page `1` with zero differentials and with
`E_1^{p,−p} = gr^p F`, all other positions zero (`grConverging F`). For integers `a` and `b`,
multiplication by `a` on every page together with multiplication by `b` on the abutment
(`zsmulHom b F`) is a morphism `grConverging F ⟶ grConverging F` if and only if `b − a` kills
every graded piece of `F` (`exists_hom_zsmul_iff`).

For the `ℓ`-adic filtration `F^p = ℓ^p ℤ` of `ℤ` (with `F^p = ℤ` for `p ≤ 0`), the graded pieces
are `ℓ^p ℤ / ℓ^{p+1} ℤ` for `p ≥ 0`, and an integer `m` kills all of them if and only if `ℓ ∣ m`
(`zsmul_id_gr_adicFiltration_eq_zero_iff`). With `f` multiplication by `2` on every page, `(f, 2)`
and `(f, 2 + ℓ)` are morphisms (`exists_hom_two`, `exists_hom_two_add`), while `(f, 3)` is not
(`not_exists_hom_three`): the forgetful functor from weakly converging spectral sequences to
spectral sequences is not faithful (`not_faithful_forgetSpectralSequence`).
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
    eqToIso (grObj_of_add_eq_zero F h : grObj F pq = (gr (assignment.fil pq)).obj F)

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

/-- Multiplication by an integer `m`, as a filtered endomorphism. -/
noncomputable def zsmulHom (m : ℤ) (F : FilteredObject C ℤᵒᵖ) : F ⟶ F :=
  homMk (m • 𝟙 F.X) (fun _ ↦ m • 𝟙 _) fun _ ↦ by simp

@[simp]
lemma zsmulHom_hom (m : ℤ) (F : FilteredObject C ℤᵒᵖ) : (zsmulHom m F).hom = m • 𝟙 F.X :=
  homMk_hom _ _ _

/-- Multiplication by `m` induces multiplication by `m` on every graded piece. -/
lemma gr_map_zsmulHom (m : ℤ) (F : FilteredObject C ℤᵒᵖ) (p : ℤ) :
    (gr p).map (zsmulHom m F) = m • 𝟙 ((gr p).obj F) := by
  have hc := ((grShortComplex p).map (zsmulHom m F)).comm₂₃
  have := (shortExact_grShortComplex F p).epi_g
  -- `(gr p).map` is the third component of `(grShortComplex p).map`
  change ((grShortComplex p).map (zsmulHom m F)).τ₃ = m • 𝟙 ((grShortComplex p).obj F).X₃
  refine (cancel_epi ((grShortComplex p).obj F).g).1 ?_
  rw [Preadditive.comp_zsmul, Category.comp_id, ← hc]
  simp only [zsmulHom, grShortComplex_map_τ₂, homMk_natTrans_app]
  have key : ∀ {X Y : C} (g : X ⟶ Y), (m • 𝟙 X) ≫ g = m • g := fun g ↦ by simp
  exact key _

/-- Multiplication by `a` on every page of `grConverging F`. -/
noncomputable def pageZsmul (a : ℤ) (F : FilteredObject C ℤᵒᵖ) :
    (grConverging F).E ⟶ (grConverging F).E :=
  ofZeroDifferentialsMap _ 1 fun pq ↦ a • 𝟙 (grObj F pq)

/-- Compatibility of multiplication by `a` and by `b` with an isomorphism `β`: `a • β = β ≫ b`
if and only if `b − a` kills the target. -/
lemma zsmul_hom_eq_hom_comp_zsmul_iff {X Y : C} (β : X ≅ Y) (a b : ℤ) :
    a • β.hom = β.hom ≫ (b • 𝟙 Y) ↔ (b - a) • 𝟙 Y = 0 := by
  rw [Preadditive.comp_zsmul, Category.comp_id]
  constructor
  · intro h
    rw [← cancel_epi β.hom, comp_zero, Preadditive.comp_zsmul, Category.comp_id, sub_zsmul, h]
    exact add_neg_cancel _
  · intro h
    have h' : (b - a) • β.hom = 0 := by
      rw [← Category.comp_id β.hom, ← Preadditive.comp_zsmul, h, comp_zero]
    rw [sub_zsmul] at h'
    exact (add_neg_eq_zero.1 h').symm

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
    exact (zsmul_hom_eq_hom_comp_zsmul_iff _ a b).1 h
  · intro h
    refine ⟨{ f := pageZsmul a F, h := fun _ ↦ zsmulHom b F, comm := fun pq hpq ↦ ?_ }, rfl, rfl⟩
    dsimp only
    rw [key, gr_map_zsmulHom]
    exact (zsmul_hom_eq_hom_comp_zsmul_iff _ a b).2 (h _)

end General

section Adic

variable {ℓ : ℤ}

/-- The `ℓ`-adic filtration `F^p = ℓ^p ℤ` of `ℤ`, with `F^p = ℤ` for `p ≤ 0`. -/
noncomputable abbrev adic (ℓ : ℤ) : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  adicFiltration (Ideal.span {ℓ}) ℤ

/-- The step `F^p = ℓ^p ℤ` of the `ℓ`-adic filtration of `ℤ`, with `F^p = ℤ` for `p ≤ 0`. -/
abbrev adicStep (ℓ p : ℤ) : Submodule ℤ ℤ :=
  (Ideal.span {ℓ}) ^ p.toNat • (⊤ : Submodule ℤ ℤ)

/-- Membership in the step `F^p = ℓ^p ℤ` of the `ℓ`-adic filtration. -/
lemma mem_adic_step_iff (p : ℤ) (x : ℤ) : x ∈ adicStep ℓ p ↔ ℓ ^ p.toNat ∣ x := by
  rw [adicStep, Ideal.span_singleton_pow, ← Ideal.mem_span_singleton]
  change x ∈ Ideal.span {ℓ ^ p.toNat} * ⊤ ↔ _
  rw [Ideal.mul_top]

/-- For `m : ℤ` and a `ℤ`-module `M`, `m • 𝟙 M = 0` if and only if `m` kills every element. -/
lemma zsmul_id_eq_zero_iff (m : ℤ) (M : ModuleCat.{0} ℤ) :
    m • 𝟙 M = 0 ↔ ∀ y : M, m • y = 0 := by
  constructor
  · intro h y
    simpa using congrArg (fun g ↦ ModuleCat.Hom.hom g y) h
  · intro h
    ext y
    simpa using h y

/-- `m • 𝟙` vanishes on isomorphic objects simultaneously. -/
lemma zsmul_id_eq_zero_iff_of_iso {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) (m : ℤ) :
    m • 𝟙 X = 0 ↔ m • 𝟙 Y = 0 := by
  have h₁ : m • 𝟙 X = e.hom ≫ (m • 𝟙 Y) ≫ e.inv := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.hom_inv_id]
  have h₂ : m • 𝟙 Y = e.inv ≫ (m • 𝟙 X) ≫ e.hom := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
  exact ⟨fun h ↦ by rw [h₂, h, zero_comp, comp_zero], fun h ↦ by rw [h₁, h, zero_comp, comp_zero]⟩

/-- An integer `m` kills every graded piece `ℓ^p ℤ / ℓ^{p+1} ℤ` of the `ℓ`-adic filtration of `ℤ`
if and only if `ℓ ∣ m`. -/
theorem zsmul_id_gr_adicFiltration_eq_zero_iff (m : ℤ) :
    (∀ p, m • 𝟙 ((gr p).obj (adic ℓ)) = 0) ↔ ℓ ∣ m := by
  have e (p : ℤ) : (gr p).obj (adic ℓ) ≅ ModuleCat.of ℤ (adicStep ℓ p ⧸
      (adicStep ℓ (p + 1)).comap (adicStep ℓ p).subtype) :=
    grIsoOfAntitone (adicStep ℓ) (fun _ _ hpq ↦
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Int.toNat_le_toNat hpq))) p
  rw [forall_congr' fun p ↦ zsmul_id_eq_zero_iff_of_iso (e p) m]
  simp only [zsmul_id_eq_zero_iff]
  constructor
  · intro h
    have h0 := h 0 (Submodule.Quotient.mk ⟨1, (mem_adic_step_iff 0 1).2 (by simp)⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, SetLike.val_smul, mem_adic_step_iff] at h0
    simpa using h0
  · rintro ⟨k, rfl⟩ p y
    induction y using Submodule.Quotient.induction_on with | _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, SetLike.val_smul, mem_adic_step_iff]
    obtain ⟨c, hc⟩ := (mem_adic_step_iff p x).1 x.property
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
  norm_num
  exact fun h ↦ hℓ (Int.isUnit_iff_natAbs_eq.1 (isUnit_of_dvd_one h))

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
