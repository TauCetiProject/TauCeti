/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Algebra.Module.ZLattice.Prod.Basic
public import TauCeti.Analysis.Complex.WedgeConj
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.Module.ZLattice.ChangeOfVariables
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.PeriodMatrix
import TauCeti.Algebra.Module.ZLattice.Prod.Covolume
import TauCeti.Algebra.Module.ZLattice.Rank

/-!
# The hermitian form of a lattice on top-degree forms

Let `V` be a complex vector space of dimension `g` and `Λ` a full lattice in `V`. The alternating
`ℂ`-multilinear forms of degree `g` on `V` form a line. This file defines on it the hermitian form

`⟨α, β⟩ = conj (α(b)) β(b) covol_b(Λ)`,

where `b` is any `ℂ`-basis of `V` and `covol_b(Λ)` is the covolume of `Λ` in the coordinates of `b`,
for Lebesgue measure on `ℂᵍ`. A change of basis with determinant `d` multiplies `α(b)` by `d` and
the covolume by `|d|⁻²`, so the form does not depend on `b`.

If `λ` is a `ℤ`-basis of `Λ`, the number `|(α ∧ conj α)(λ₁, …, λ₂g)|` is the volume of `V / Λ` for
the invariant form `α ∧ conj α`, and `⟨α, α⟩ = 2⁻ᵍ |(α ∧ conj α)(λ₁, …, λ₂g)|`. The factor `2⁻ᵍ`
comes from `|dz ∧ conj dz| = 2 dx dy`.

## Main definitions

* `ZLattice.basisCovolume`: the covolume of a lattice in the coordinates of a `ℂ`-basis.
* `ZLattice.topFormInner`: the hermitian form of a lattice on top-degree forms.

## Main results

* `ZLattice.topFormInner_apply`: the formula in any basis.
* `ZLattice.topFormInner_self_pos`: the form is positive definite.
* `ZLattice.topFormInner_self_eq_inv_two_pow_mul_norm_wedgeConj`:
  `⟨α, α⟩ = 2⁻ᵍ |(α ∧ conj α)(λ₁, …, λ₂g)|`.
* `ZLattice.topFormInner_compLinearMap`: for a linear isomorphism `F : V → V'` with `F Λ ⊆ Λ'`, the
  pullback along `F` multiplies the hermitian form by the index of `F Λ` in `Λ'`.
* `ZLattice.topFormInner_prod`: the hermitian form of a product of lattices.
* `ZLattice.basisCovolume_eq_abs_det_im`: if `Λ` has the `ℤ`-basis `(b, bτ)`, its covolume in the
  coordinates of `b` is `|det (Im τ)|`.
-/

public section

open Module MeasureTheory Matrix
open scoped ComplexConjugate

namespace ZLattice

variable {V V' ι ι' κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [Fintype ι] [Fintype ι'] [Fintype κ]

/-! ### The covolume in the coordinates of a basis -/

/-- The covolume of a lattice `Λ` in a complex vector space, for Lebesgue measure in the coordinates
of a `ℂ`-basis `b`. -/
noncomputable def basisCovolume (Λ : Submodule ℤ V) (b : Basis ι ℂ V) : ℝ :=
  covolume (ZLattice.comap ℝ Λ
    (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap)

theorem basisCovolume_def (Λ : Submodule ℤ V) (b : Basis ι ℂ V) :
    basisCovolume Λ b =
      covolume (ZLattice.comap ℝ Λ
        (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap) :=
  (rfl)

/-- In `ι → ℂ`, the covolume in the coordinates of the standard basis is the covolume. -/
@[simp]
theorem basisCovolume_basisFun (Λ : Submodule ℤ (ι → ℂ)) :
    basisCovolume Λ (Pi.basisFun ℂ ι) = covolume Λ := by
  have h : ZLattice.comap ℝ Λ
      ((Pi.basisFun ℂ ι).equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap =
        Λ := by
    ext x
    simp [ZLattice.comap]
  rw [basisCovolume_def, h]

section Lattice

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis ι ℂ V)

theorem basisCovolume_pos : 0 < basisCovolume Λ b :=
  covolume_pos _ _

/-- **Change of basis**: `|det_b b'|² covol_b'(Λ) = covol_b(Λ)`. -/
theorem normSq_det_mul_basisCovolume [DecidableEq ι] (b' : Basis ι ℂ V) :
    Complex.normSq (b.det b') * basisCovolume Λ b' = basisCovolume Λ b := by
  let A : (ι → ℂ) ≃L[ℂ] (ι → ℂ) := 
    (b'.equivFun.symm.trans b.equivFun).toContinuousLinearEquiv
  have hA : LinearMap.det (A.toLinearMap : (ι → ℂ) →ₗ[ℂ] ι → ℂ) = b.det b' := by
    have h := (Pi.basisFun ℂ ι).det_comp (A.toLinearMap : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (Pi.basisFun ℂ ι)
    rw [Basis.det_self, mul_one] at h
    rw [← h, Basis.det_apply, Basis.det_apply]
    congr 1
    ext i j
    simp [A, Basis.toMatrix_apply]
  have hc : ZLattice.comap ℝ Λ
      (b'.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap =
      ZLattice.comap ℝ (ZLattice.comap ℝ Λ
        (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap)
        (A.restrictScalars ℝ).toLinearMap := by
    ext x
    simp [ZLattice.comap, A, Basis.equivFun_symm_apply]
  have h0 : Complex.normSq (b.det b') ≠ 0 :=
    Complex.normSq_eq_zero.not.2 (b.isUnit_det b').ne_zero
  have h := covolume_comap_restrictScalars
    (ZLattice.comap ℝ Λ (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap) A
  rw [hA] at h
  rw [basisCovolume_def, hc, h, ← basisCovolume_def, mul_inv_cancel_left₀ h0]

/-- **The covolume from a period matrix**: if the vectors `l k` of a `ℤ`-basis of `Λ` have
coordinates `x k + i y k` in the basis `b`, the covolume of `Λ` in these coordinates is the absolute
value of the determinant with rows `x` and `y`. -/
theorem basisCovolume_eq_abs_det [DecidableEq ι] (l : Basis (ι ⊕ ι) ℤ Λ) :
    basisCovolume Λ b = |(fromRows (of fun i k ↦ (b.repr (l k : V) i).re)
      (of fun i k ↦ (b.repr (l k : V) i).im)).det| := by
  rw [basisCovolume_def]
  exact covolume_eq_abs_det_fromRows_re_im _ (of fun i k ↦ b.repr (l k : V) i)
    (l.ofZLatticeComap ℝ Λ
      (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearEquiv) fun i k ↦
      (congrFun (l.ofZLatticeComap_apply ℝ Λ _ k) i).trans (by simp)

/-- **The covolume from a normalised period matrix**: if a `ℤ`-basis of `Λ` consists of the vectors
of the `ℂ`-basis `b` and the vectors `∑ i, τ i j • b i`, the covolume of `Λ` in the coordinates of
`b` is `|det (Im τ)|`. -/
theorem basisCovolume_eq_abs_det_im [DecidableEq ι] (l : Basis (ι ⊕ ι) ℤ Λ) (τ : Matrix ι ι ℂ)
    (h₁ : ∀ j, (l (.inl j) : V) = b j) (h₂ : ∀ j, (l (.inr j) : V) = ∑ i, τ i j • b i) :
    basisCovolume Λ b = |(τ.map Complex.im).det| := by
  have h (i : ι) (k : ι ⊕ ι) : b.repr (l k : V) i = fromCols 1 τ i k := by
    rcases k with j | j
    · simp [h₁, Finsupp.single_apply, Matrix.one_apply]
    · rw [h₂, b.repr_sum_self, fromCols_apply_inr]
  rw [basisCovolume_eq_abs_det Λ b l, ← det_fromRows_re_im_fromCols_one]
  congr 3 <;> ext i k <;> simp [h]

/-- The covolume does not depend on the indexing of the basis. -/
@[simp]
theorem basisCovolume_reindex (e : ι ≃ κ) : basisCovolume Λ (b.reindex e) = basisCovolume Λ b := by
  let E : (ι → ℂ) ≃L[ℝ] (κ → ℂ) := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℂ) e
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) e
  rw [basisCovolume_def, ← covolume_comap _ volume volume hE, basisCovolume_def, comap_comp]
  congr 2
  refine LinearMap.ext fun x ↦ ?_
  have hx (i : ι) : E x (e i) = x i := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℂ) e x i
  simp [Basis.equivFun_symm_apply, ← e.sum_comp, hx]

/-- **The covolume of a product of lattices** in the coordinates of a product basis. -/
theorem basisCovolume_prod (Λ' : Submodule ℤ V') [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    (b' : Basis ι' ℂ V') :
    basisCovolume (Λ.prod Λ') (b.prod b') = basisCovolume Λ b * basisCovolume Λ' b' := by
  let E : (ι ⊕ ι' → ℂ) ≃L[ℝ] (ι → ℂ) × (ι' → ℂ) :=
    ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι ι' fun _ ↦ ℂ
  have hE : MeasurePreserving E volume (volume.prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi fun _ ↦ ℂ
  have hH : (volume.prod volume : Measure ((ι → ℂ) × (ι' → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [basisCovolume_def, basisCovolume_def, basisCovolume_def, ← covolume_prod,
    ← covolume_comap _ _ volume hE]
  congr 1
  ext x
  -- Mathlib has no evaluation lemma for `ContinuousLinearEquiv.sumPiEquivProdPi`; the coordinates
  -- of its values are those of `x` by definition.
  have h₁ (i : ι) : (E x).1 i = x (.inl i) := rfl
  have h₂ (i : ι') : (E x).2 i = x (.inr i) := rfl
  simp [ZLattice.comap, Basis.equivFun_symm_apply, h₁, h₂, Prod.fst_sum, Prod.snd_sum]

end Lattice

/-! ### The hermitian form -/

variable (ι) in
open Classical in
/-- **The hermitian form of a lattice on top-degree forms.** For a lattice `Λ` in a complex vector
space `V` with a basis indexed by `ι`, this is the form `⟨α, β⟩ = conj (α(b)) β(b) covol_b(Λ)` on
the line of alternating forms on `V` with arguments indexed by `ι`, which is the same for every
`ℂ`-basis `b` of `V` (`ZLattice.topFormInner_apply`). It is zero if `V` has no basis indexed by
`ι`. -/
noncomputable def topFormInner (Λ : Submodule ℤ V) :
    (V [⋀^ι]→ₗ[ℂ] ℂ) →ₗ⋆[ℂ] (V [⋀^ι]→ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  if h : Nonempty (Basis ι ℂ V) then
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun α β ↦ conj (α h.some) * β h.some * basisCovolume Λ h.some)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add, add_mul])
      (fun _ _ _ ↦ by simp only [_root_.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  else 0

/-- The hermitian form is zero if `V` has no basis indexed by `ι`. -/
theorem topFormInner_of_isEmpty (Λ : Submodule ℤ V) (h : IsEmpty (Basis ι ℂ V)) :
    topFormInner ι Λ = 0 :=
  dite_eq_right (not_nonempty_iff.2 h)

/-- **The hermitian form is hermitian.** -/
theorem isSymm_topFormInner (Λ : Submodule ℤ V) : (topFormInner ι Λ).IsSymm := by
  refine ⟨fun α β ↦ ?_⟩
  by_cases h : Nonempty (Basis ι ℂ V)
  · simp only [topFormInner, h, ↓reduceDIte, LinearMap.mk₂'ₛₗ_apply, map_mul, Complex.conj_conj,
      Complex.conj_ofReal]
    ring
  · simp [topFormInner_of_isEmpty Λ (not_nonempty_iff.1 h)]

section Lattice

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis ι ℂ V)

/-- **The hermitian form in a basis**: `⟨α, β⟩ = conj (α(b)) β(b) covol_b(Λ)` for every `ℂ`-basis
`b` of `V`. -/
theorem topFormInner_apply (α β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ α β = conj (α b) * β b * basisCovolume Λ b := by
  classical
  have h : Nonempty (Basis ι ℂ V) := ⟨b⟩
  have hdef : topFormInner ι Λ α β = conj (α h.some) * β h.some * basisCovolume Λ h.some := by
    simp [topFormInner, h]
  have hb (γ : V [⋀^ι]→ₗ[ℂ] ℂ) : γ h.some = b.det h.some * γ b := by
    conv_lhs => rw [γ.eq_smul_basis_det b]
    simp [mul_comm]
  rw [hdef, hb α, hb β, ← normSq_det_mul_basisCovolume Λ b h.some, map_mul]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- **The squared norm in a basis**: `⟨α, α⟩ = |α(b)|² covol_b(Λ)`. -/
theorem topFormInner_self (α : V [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ α α = ((Complex.normSq (α b) * basisCovolume Λ b : ℝ) : ℂ) := by
  rw [topFormInner_apply Λ b, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]

include b in
/-- **The hermitian form is positive definite** on top-degree forms. -/
theorem topFormInner_self_pos {α : V [⋀^ι]→ₗ[ℂ] ℂ} (hα : α ≠ 0) :
    0 < (topFormInner ι Λ α α).re := by
  classical
  have h : α b ≠ 0 := fun h ↦ hα <| by rw [α.eq_smul_basis_det b, h, zero_smul]
  rw [topFormInner_self Λ b, Complex.ofReal_re]
  exact mul_pos (Complex.normSq_pos.2 h) (basisCovolume_pos Λ b)

/-- **The hermitian form and `α ∧ conj α`.** For a `ℤ`-basis `l` of `Λ`, the squared norm of `α` is
`2⁻ᵍ` times `|(α ∧ conj α)(l)|`, the volume of `V / Λ` for the invariant form `α ∧ conj α`. -/
theorem topFormInner_self_eq_inv_two_pow_mul_norm_wedgeConj [DecidableEq ι] (l : Basis (ι ⊕ ι) ℤ Λ)
    (α : V [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ α α =
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ‖α.wedgeConj α fun k ↦ (l k : V)‖ : ℝ) := by
  -- The rank of `Λ` is the real dimension of `V`, so `V` has a complex basis indexed by `ι`.
  have : FiniteDimensional ℝ V := by
    obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (Module.Finite.of_basis l)
    exact ⟨s, by rw [← Submodule.span_span_of_tower ℤ ℝ, hs, IsZLattice.span_top]⟩
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hV : finrank ℂ V = Fintype.card ι := by
    have h := finrank_eq_card_basis l
    rw [TauCeti.ZLattice.finrank_eq_two_mul_finrank_complex, Fintype.card_sum] at h
    omega
  let b : Basis ι ℂ V := (finBasisOfFinrankEq ℂ V hV).reindex (Fintype.equivFin ι).symm
  rw [topFormInner_self Λ b, α.wedgeConj_apply b, basisCovolume_eq_abs_det Λ b l]
  congr 1
  rw [Complex.mul_conj, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Complex.normSq_nonneg _), Real.norm_eq_abs]
  simp [mul_assoc]

variable {Λ} in
/-- **Behaviour under a linear isomorphism.** If a `ℂ`-linear isomorphism `F : V ≃ V'` maps the
lattice `Λ` into the lattice `Λ'`, pulling back forms along `F` multiplies the hermitian form by the
index of `Λ` in `F⁻¹ Λ'`. -/
theorem topFormInner_compLinearMap {Λ' : Submodule ℤ V'} [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    (F : V ≃ₗ[ℂ] V') (hF : Λ ≤ Λ'.comap (F.toLinearMap.restrictScalars ℤ))
    (α β : V' [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ (α.compLinearMap F.toLinearMap) (β.compLinearMap F.toLinearMap) =
      Λ.toAddSubgroup.relIndex (Λ'.comap (F.toLinearMap.restrictScalars ℤ)).toAddSubgroup *
        topFormInner ι Λ' α β := by
  by_cases h : Nonempty (Basis ι ℂ V)
  · obtain ⟨b⟩ := h
    let L := ZLattice.comap ℝ Λ
      (b.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap
    let L' := ZLattice.comap ℝ Λ'
      ((b.map F).equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv.toLinearMap
    have hL' : L'.toAddSubgroup = (Λ'.comap (F.toLinearMap.restrictScalars ℤ)).toAddSubgroup.comap
        b.equivFun.symm.toLinearMap.toAddMonoidHom := by
      ext x
      simp [L', ZLattice.comap]
    have hL : L.toAddSubgroup = Λ.toAddSubgroup.comap
        b.equivFun.symm.toLinearMap.toAddMonoidHom := by
      ext x
      simp [L, ZLattice.comap]
    have hle : L ≤ L' := by
      rw [← Submodule.toAddSubgroup_le, hL, hL']
      exact AddSubgroup.comap_mono (Submodule.toAddSubgroup_mono hF)
    have hi : L.toAddSubgroup.relIndex L'.toAddSubgroup =
        Λ.toAddSubgroup.relIndex (Λ'.comap (F.toLinearMap.restrictScalars ℤ)).toAddSubgroup := by
      rw [hL, hL', AddSubgroup.relIndex_comap,
        AddSubgroup.map_comap_eq_self_of_surjective b.equivFun.symm.surjective]
    have hc : basisCovolume Λ b =
        L.toAddSubgroup.relIndex L'.toAddSubgroup * basisCovolume Λ' (b.map F) := by
      rw [basisCovolume_def, basisCovolume_def]
      exact covolume_eq_relIndex_mul_covolume hle
    have hb : (b.map F : ι → V') = F ∘ b := funext (b.map_apply F)
    rw [topFormInner_apply Λ b, topFormInner_apply Λ' (b.map F), hc, hi, hb]
    push_cast
    simp only [AlternatingMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap, Function.comp_def]
    ring
  · have h' : IsEmpty (Basis ι ℂ V') := ⟨fun b ↦ h ⟨b.map F.symm⟩⟩
    simp [topFormInner_of_isEmpty Λ (not_nonempty_iff.1 h), topFormInner_of_isEmpty Λ' h']

variable {Λ} in
/-- **Invariance under an isomorphism of lattices.** If `F : V ≃ V'` is a `ℂ`-linear isomorphism
with `Λ = F⁻¹ Λ'`, pulling back forms along `F` preserves the hermitian forms. -/
theorem topFormInner_compLinearMap_of_eq {Λ' : Submodule ℤ V'} [DiscreteTopology Λ']
    [IsZLattice ℝ Λ'] (F : V ≃ₗ[ℂ] V') (hF : Λ = Λ'.comap (F.toLinearMap.restrictScalars ℤ))
    (α β : V' [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ (α.compLinearMap F.toLinearMap) (β.compLinearMap F.toLinearMap) =
      topFormInner ι Λ' α β := by
  rw [topFormInner_compLinearMap F hF.le, ← hF, AddSubgroup.relIndex_self, Nat.cast_one, one_mul]

variable {b} in
/-- **The hermitian form of a product of lattices.** Let `γ` and `δ` be top-degree forms on
`V × V'` whose values on a basis `b` of `V` followed by a basis `b'` of `V'` are
`α(b) α'(b')` and `β(b) β'(b')`. Then `⟨γ, δ⟩ = ⟨α, β⟩ ⟨α', β'⟩`. -/
theorem topFormInner_prod {Λ' : Submodule ℤ V'} [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    {b' : Basis ι' ℂ V'} (e : ι ⊕ ι' ≃ κ) {α β : V [⋀^ι]→ₗ[ℂ] ℂ} {α' β' : V' [⋀^ι']→ₗ[ℂ] ℂ}
    {γ δ : (V × V') [⋀^κ]→ₗ[ℂ] ℂ}
    (hγ : γ (Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘ e.symm) = α b * α' b')
    (hδ : δ (Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘ e.symm) = β b * β' b') :
    topFormInner κ (Λ.prod Λ') γ δ = topFormInner ι Λ α β * topFormInner ι' Λ' α' β' := by
  have hc : ((b.prod b').reindex e : κ → V × V') =
      Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘ e.symm := by
    ext k <;> rcases hk : e.symm k with i | i <;> simp [hk]
  rw [topFormInner_apply _ ((b.prod b').reindex e), topFormInner_apply Λ b,
    topFormInner_apply Λ' b', hc, hγ, hδ, basisCovolume_reindex, basisCovolume_prod, map_mul]
  push_cast
  ring

end Lattice

end ZLattice
