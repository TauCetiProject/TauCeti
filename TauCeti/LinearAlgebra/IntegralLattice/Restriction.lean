/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.PrimitiveEmbedding
public import TauCeti.LinearAlgebra.IntegralLattice.Ideals
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Restricting an integral lattice to a submodule

A submodule `S` of an integral lattice `L` need not span the rational ambient space. Its
restricted integral form nevertheless defines a full integral lattice in `ℚ ⊗[ℤ] S`.
`IntegralLattice.restrict` constructs this lattice, and `restrictMap` embeds its ambient space
into that of `L`, preserving the forms. Its range is exactly the rational span of the embedded
submodule, and its integral carrier maps onto that submodule.
`isEven_restrict_iff` characterizes evenness by the original integral norm on the submodule.

When the embedded submodule is full, `restrictFull` instead keeps the original ambient space.
`restrictFullIsometry` identifies these two constructions through the canonical rational
extension of the inclusion. Neither construction assumes nondegeneracy: restrictions to
isotropic submodules and to the zero submodule are allowed.

These constructions let orthogonal summands be treated as lattices without imposing an
incorrect full-span hypothesis on each summand.

The rationalization uses `IntegralLattice.ofIntegralForm` and Mathlib's
`LinearMap.liftBaseChange`.

## Main declarations

* `TauCeti.IntegralLattice.integralForm_restrict_injective` embeds a nondegenerate restriction
  into its dual via the integral pairing.
* `TauCeti.IntegralLattice.restrict`: restriction in the submodule's own rational ambient space.
* `TauCeti.IntegralLattice.restrictCarrierEquiv`: the canonical integral carrier equivalence.
* `TauCeti.IntegralLattice.exists_ne_zero_smul_restrictMap_eq`: clearing denominators in the
  restricted lattice realizes a nonzero multiple of a rational vector in the submodule.
* `TauCeti.IntegralLattice.isEven_restrict_iff`: evenness characterized on the chosen submodule.
* `TauCeti.IntegralLattice.restrictMap`: the rational extension of the inclusion, characterized by
  `restrictMap_injective`, `range_restrictMap`,
  `range_restrictMap_orthogonal_span_singleton_eq_ker`,
  `form_restrictMap`, and `map_restrictMap_restrict_carrier`.
* `TauCeti.IntegralLattice.restrictIsometry`: `restrictMap` as an isometric embedding of rational
  forms; `anisotropic_restrict` passes anisotropy of the rational norm form to restrictions.
* `TauCeti.IntegralLattice.restrictFull`: restriction to a full ambient submodule contained in the
  original carrier, retaining the original rational ambient space; it inherits nondegeneracy and,
  by `isEven_restrictFull`, evenness.
* `TauCeti.IntegralLattice.inf`: the full restriction to the intersection of two carriers on the
  same rational space, with the form of the first lattice.
* `TauCeti.IntegralLattice.restrictFullIsometry`: the canonical comparison of the two restrictions
  when the embedded submodule is full.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct

namespace TauCeti
namespace IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Restrict a lattice to an arbitrary submodule of its carrier, in that submodule's own rational
ambient space. Every such submodule is finite free over `ℤ`. -/
noncomputable def restrict (L : IntegralLattice V) (S : Submodule ℤ L) :
    IntegralLattice (ℚ ⊗[ℤ] S) :=
  ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)

/-- Restriction is the lattice constructed from the restricted integral form. -/
theorem restrict_def (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.restrict S = ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S) :=
  (rfl)

/-- The form of a restricted lattice is the rational extension of the restricted integral form. -/
@[simp]
theorem restrict_form (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).form = (L.integralForm.restrict S).baseChange ℚ :=
  ofIntegralForm_form _ _

/-- The carrier of a restricted lattice is the range of the unit pure tensor map. -/
-- Leave membership normalization to the simp lemma `mem_restrict_carrier_iff`.
theorem restrict_carrier (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).carrier = LinearMap.range (TensorProduct.mk ℤ ℚ S 1) :=
  ofIntegralForm_carrier _ _

/-- The carrier of a restricted lattice consists of the unit pure tensors of the submodule. -/
@[simp]
theorem mem_restrict_carrier_iff (L : IntegralLattice V) (S : Submodule ℤ L)
    (x : ℚ ⊗[ℤ] S) : x ∈ (L.restrict S).carrier ↔ ∃ s : S, 1 ⊗ₜ[ℤ] s = x :=
  mem_ofIntegralForm_carrier_iff _ _ x

/-- The original submodule is canonically equivalent to the carrier of the restricted lattice. -/
noncomputable def restrictCarrierEquiv (L : IntegralLattice V) (S : Submodule ℤ L) :
    S ≃ₗ[ℤ] L.restrict S :=
  ofIntegralForm.carrierEquiv _ _

/-- The carrier equivalence sends a submodule vector to its unit pure tensor. -/
@[simp]
theorem coe_restrictCarrierEquiv_apply (L : IntegralLattice V) (S : Submodule ℤ L) (s : S) :
    (L.restrictCarrierEquiv S s : ℚ ⊗[ℤ] S) = 1 ⊗ₜ[ℤ] s :=
  ofIntegralForm.coe_carrierEquiv_apply _ _ s

/-- Restriction recovers the original integral form on the chosen submodule. -/
@[simp]
theorem integralForm_restrictCarrierEquiv (L : IntegralLattice V) (S : Submodule ℤ L) (s t : S) :
    (L.restrict S).integralForm (L.restrictCarrierEquiv S s) (L.restrictCarrierEquiv S t) =
      L.integralForm s t :=
  ofIntegralForm.integralForm_carrierEquiv _ _ s t

/-- Restriction recovers the original integral norm on the chosen submodule. -/
@[simp]
theorem integralNorm_restrictCarrierEquiv (L : IntegralLattice V) (S : Submodule ℤ L) (s : S) :
    (L.restrict S).integralNorm (L.restrictCarrierEquiv S s) = L.integralNorm s := by
  rw [integralNorm_apply, integralForm_restrictCarrierEquiv, integralNorm_apply]

/-- Restriction to any carrier submodule gives containment of scale ideals. -/
theorem scaleIdeal_restrict_le (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).scaleIdeal ≤ L.scaleIdeal := by
  apply (L.restrict S).scaleIdeal_le_of_integralForm_eq
    (S.subtype.comp (L.restrictCarrierEquiv S).symm.toLinearMap)
  intro x y
  simpa only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply] using
    L.integralForm_restrictCarrierEquiv S
      ((L.restrictCarrierEquiv S).symm x) ((L.restrictCarrierEquiv S).symm y)

/-- Restriction to any carrier submodule gives containment of norm ideals. -/
theorem normIdeal_restrict_le (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).normIdeal ≤ L.normIdeal := by
  apply (L.restrict S).normIdeal_le_of_integralForm_eq
    (S.subtype.comp (L.restrictCarrierEquiv S).symm.toLinearMap)
  intro x y
  simpa only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply] using
    L.integralForm_restrictCarrierEquiv S
      ((L.restrictCarrierEquiv S).symm x) ((L.restrictCarrierEquiv S).symm y)

/-- A restricted lattice is even exactly when the original integral norm is even on the
submodule. In particular restriction preserves evenness. -/
theorem isEven_restrict_iff (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).IsEven ↔ ∀ s : S, Even (L.integralNorm s) := by
  simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    integralNorm_apply] using
    (L.restrict S).isEven_iff_of_integralForm_equiv (L.integralForm.restrict S)
      (L.restrictCarrierEquiv S) (fun s ↦ L.integralForm_restrictCarrierEquiv S s s)

/-- The rational extension of the inclusion of a submodule into the ambient space of a lattice. -/
def restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) : ℚ ⊗[ℤ] S →ₗ[ℚ] V :=
  (L.carrier.subtype.comp S.subtype).liftBaseChange ℚ

/-- The rational inclusion sends a pure tensor to the scalar multiple of the embedded vector. -/
@[simp]
theorem restrictMap_tmul (L : IntegralLattice V) (S : Submodule ℤ L) (q : ℚ) (s : S) :
    L.restrictMap S (q ⊗ₜ[ℤ] s) = q • ((s : L) : V) :=
  LinearMap.liftBaseChange_tmul ℚ _ q s

/-- Rational extension of the inclusion remains injective. No nondegeneracy hypothesis on the
form is needed. -/
theorem restrictMap_injective (L : IntegralLattice V) (S : Submodule ℤ L) :
    Function.Injective (L.restrictMap S) :=
  (L.carrier.subtype.comp S.subtype).liftBaseChange_injective (K := ℚ) (nonZeroDivisors ℤ)
    (L.carrier.injective_subtype.comp S.injective_subtype)

/-- Clearing denominators in a restricted lattice: every vector in `ℚ ⊗[ℤ] S` has a nonzero
integer multiple whose image under `restrictMap` comes from `S`. -/
theorem exists_ne_zero_smul_restrictMap_eq (L : IntegralLattice V) (S : Submodule ℤ L)
    (a : ℚ ⊗[ℤ] S) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ s : S, (k : ℚ) • L.restrictMap S a = ((s : L) : V) := by
  obtain ⟨k, hk, hka⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
    (L.restrict S).carrier Submodule.IsFullLattice.span_eq_top a
  obtain ⟨s, hs⟩ := (mem_restrict_carrier_iff L S _).mp hka
  exact ⟨k, hk, s, by
    rw [← LinearMap.map_smul, Int.cast_smul_eq_zsmul, ← hs, restrictMap_tmul, one_smul]⟩

/-- The range of the rational inclusion is exactly the rational span of the embedded submodule. -/
theorem range_restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) :
    LinearMap.range (L.restrictMap S) = Submodule.span ℚ (S.map L.carrier.subtype : Set V) := by
  rw [restrictMap, LinearMap.range_liftBaseChange, LinearMap.range_comp,
    Submodule.range_subtype]

/-- The rational span of the orthogonal complement of a lattice vector `v` is the kernel of the
rational pairing functional `L.form v`. -/
theorem range_restrictMap_orthogonal_span_singleton_eq_ker (L : IntegralLattice V) (v : L) :
    LinearMap.range (L.restrictMap (L.integralForm.orthogonal (ℤ ∙ v))) =
      LinearMap.ker (L.form (v : V)) := by
  ext u
  rw [L.range_restrictMap, LinearMap.mem_ker]
  constructor
  · intro hu
    refine Submodule.span_induction (p := fun y _ ↦ L.form (v : V) y = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun q a _ ha ↦ by rw [map_smul, smul_eq_mul, ha, mul_zero]) hu
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_span_singleton_iff] at hy
    rw [Submodule.coe_subtype, ← L.integralForm_cast, hy, Int.cast_zero]
  · intro hu
    obtain ⟨s, hs, hsu⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
      Submodule.IsFullLattice.span_eq_top u
    have hmem : ⟨s • u, hsu⟩ ∈ L.integralForm.orthogonal (ℤ ∙ v) := by
      rw [LinearMap.BilinForm.mem_orthogonal_span_singleton_iff]
      apply Int.cast_injective (α := ℚ)
      rw [L.integralForm_cast]
      simp [← Int.cast_smul_eq_zsmul ℚ, hu]
    have hu_smul : (s : ℚ)⁻¹ • (s • u : V) = u := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hs),
        one_smul]
    rw [← hu_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s • u, hsu⟩, hmem, rfl⟩)

/-- The rational inclusion preserves the forms, even if the restricted form is degenerate. -/
@[simp]
theorem form_restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) (x y : ℚ ⊗[ℤ] S) :
    L.form (L.restrictMap S x) (L.restrictMap S y) = (L.restrict S).form x y := by
  rw [restrict_form]
  exact (L.integralForm.restrict S).liftBaseChange L.form
    (fun s t ↦ (L.integralForm_cast s t).symm) x y

/-- The rational inclusion of two nested submodules agrees with their inclusions in the ambient
lattice. -/
@[simp]
theorem restrictMap_baseChange_inclusion (L : IntegralLattice V) {S T : Submodule ℤ L}
    (h : S ≤ T) (x : ℚ ⊗[ℤ] S) :
    L.restrictMap T ((Submodule.inclusion h).baseChange ℚ x) = L.restrictMap S x := by
  induction x using TensorProduct.inductionOn with
  | tmul q s => simp
  | add a b ha hb => simp [ha, hb]

/-- Nested submodules with the same saturation have isometric rational restricted forms.
The isometry extends the inclusion of the smaller submodule. -/
noncomputable def restrictIsometryEquivOfLeSaturation (L : IntegralLattice V)
    {S T : Submodule ℤ L} (h : S ≤ T) (hT : T ≤ Submodule.saturation (nonZeroDivisors ℤ) S) :
    (L.restrict S).form.IsometryEquiv (L.restrict T).form where
  toLinearEquiv := LinearEquiv.ofBijective ((Submodule.inclusion h).baseChange ℚ) (by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply L.restrictMap_injective S
      rw [← L.restrictMap_baseChange_inclusion h x, ← L.restrictMap_baseChange_inclusion h y, hxy]
    · rw [LinearMap.baseChange_surjective_iff_isTorsion_coker, Submodule.range_inclusion]
      apply (Submodule.isTorsion'_quotient_iff _ (nonZeroDivisors ℤ)).2
      intro x
      obtain ⟨k, hk, hx⟩ := Submodule.mem_saturation_iff.mp (hT x.property)
      exact ⟨k, hk, hx⟩)
  map_app' x y := by
    -- Unwrap the inclusion from the linear equivalence used in the isometry.
    change (L.restrict T).form ((Submodule.inclusion h).baseChange ℚ x)
      ((Submodule.inclusion h).baseChange ℚ y) = (L.restrict S).form x y
    rw [← L.form_restrictMap T, ← L.form_restrictMap S,
      L.restrictMap_baseChange_inclusion h, L.restrictMap_baseChange_inclusion h]

/-- On pure tensors the rational isometry of nested submodules is induced by their inclusion. -/
@[simp]
theorem restrictIsometryEquivOfLeSaturation_tmul (L : IntegralLattice V) {S T : Submodule ℤ L}
    (h : S ≤ T) (hT : T ≤ Submodule.saturation (nonZeroDivisors ℤ) S) (q : ℚ) (x : S) :
    L.restrictIsometryEquivOfLeSaturation h hT (q ⊗ₜ[ℤ] x) =
      q ⊗ₜ[ℤ] Submodule.inclusion h x :=
  LinearMap.baseChange_tmul _ _ _
/-- The restriction of `L.form` to the rational image of `S` is nondegenerate exactly when
`L.restrict S` is nondegenerate. -/
theorem nondegenerate_form_restrict_range_restrictMap_iff (L : IntegralLattice V)
    (S : Submodule ℤ L) :
    (L.form.restrict (LinearMap.range (L.restrictMap S))).Nondegenerate ↔
      (L.restrict S).IsNondegenerate := by
  let e := LinearEquiv.ofInjective (L.restrictMap S) (L.restrictMap_injective S)
  have he : LinearMap.BilinForm.congr e (L.restrict S).form =
      L.form.restrict (LinearMap.range (L.restrictMap S)) := by
    ext x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      e, LinearEquiv.ofInjective_apply] using (L.form_restrictMap S x y).symm
  rw [← he, LinearMap.BilinForm.nondegenerate_congr_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.nondegenerate⟩

/-- The rational extension of the inclusion, as an isometric embedding of rational forms. -/
def restrictIsometry (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).form →bᵢ L.form :=
  ⟨L.restrictMap S, fun a b ↦ L.form_restrictMap S a b⟩

@[simp]
theorem restrictIsometry_apply (L : IntegralLattice V) (S : Submodule ℤ L) (z : ℚ ⊗[ℤ] S) :
    L.restrictIsometry S z = L.restrictMap S z :=
  (rfl)

/-- The restriction of a lattice with anisotropic rational norm form is anisotropic. -/
theorem anisotropic_restrict {L : IntegralLattice V} (h : L.norm.Anisotropic)
    (S : Submodule ℤ L) : (L.restrict S).norm.Anisotropic := fun z hz ↦
  L.restrictMap_injective S <| by
    rw [map_zero]
    exact h _ (by rw [norm_apply, form_restrictMap, ← norm_apply, hz])

/-- The restricted integral carrier maps onto the embedded submodule, not merely onto its
rational span. -/
theorem map_restrictMap_restrict_carrier (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).carrier.map ((L.restrictMap S).restrictScalars ℤ) = S.map L.carrier.subtype := by
  have hcomp : (L.restrictMap S).restrictScalars ℤ ∘ₗ TensorProduct.mk ℤ ℚ S 1 =
      L.carrier.subtype ∘ₗ S.subtype := by
    ext s
    -- `ext` leaves the composite behind linear-map coercions. Expose the applications of
    -- `restrictScalars` and `TensorProduct.mk` definitionally to use `restrictMap_tmul`.
    change L.restrictMap S (1 ⊗ₜ[ℤ] s) = ((s : L) : V)
    simp only [restrictMap_tmul, one_smul]
  rw [restrict_carrier]
  calc
    _ = LinearMap.range ((L.restrictMap S).restrictScalars ℤ ∘ₗ
        TensorProduct.mk ℤ ℚ S 1) := (LinearMap.range_comp _ _).symm
    _ = LinearMap.range (L.carrier.subtype ∘ₗ S.subtype) := congrArg LinearMap.range hcomp
    _ = S.map L.carrier.subtype := by
      rw [LinearMap.range_comp, Submodule.range_subtype]

/-- Restricting to a saturated submodule gives a primitive embedding of integral lattices. -/
theorem isPrimitiveEmbedding_restrictMap (L : IntegralLattice V) (S : Submodule ℤ L)
    (hS : (Submodule.saturation (nonZeroDivisors ℤ)).IsClosed S) :
    IsPrimitiveEmbedding (L.restrict S) L (L.restrictMap S) where
  injective := L.restrictMap_injective S
  map_form := L.form_restrictMap S
  map_carrier := by
    rw [map_restrictMap_restrict_carrier]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  saturated y hy k hk hky := by
    rw [map_restrictMap_restrict_carrier] at hky ⊢
    obtain ⟨x, hx, he⟩ := hky
    refine ⟨⟨y, hy⟩, Submodule.isClosed_saturation_iff.mp hS k
      (mem_nonZeroDivisors_iff_ne_zero.mpr hk) _ ?_, rfl⟩
    -- Saturation uses equality in the lattice carrier, while he is an ambient equality.
    have hcarrier : x = k • (⟨y, hy⟩ : L) := Subtype.ext he
    rwa [← hcarrier]

/-- Restriction to a full ambient submodule contained in the carrier, retaining the original
rational ambient space. Fullness is supplied as an `IsFullLattice ℚ` instance. The constructor
`restrict` needs no span condition because it builds its own rational ambient space. -/
def restrictFull (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : IntegralLattice V :=
  ofSubmodule N L.form L.isSymm (L.le_dualSubmodule_of_le_carrier hN)

/-- The carrier of the full restriction is the chosen ambient submodule. -/
@[simp]
theorem restrictFull_carrier (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : (L.restrictFull N hN).carrier = N :=
  ofSubmodule_carrier _ _ _ _

/-- Full restriction retains the original rational form. -/
@[simp]
theorem restrictFull_form (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : (L.restrictFull N hN).form = L.form :=
  ofSubmodule_form _ _ _ _

/-- The restricted pairing is injective when the restricted lattice is nondegenerate. -/
theorem integralForm_restrict_injective
    {W : Type*} [AddCommGroup W] [Module ℚ W] (E' : IntegralLattice W) (S : Submodule ℤ E')
    [(E'.restrict S).IsNondegenerate] : Function.Injective (E'.integralForm.restrict S) := by
  intro x y hxy
  apply (E'.restrictCarrierEquiv S).injective
  apply (E'.restrict S).integralForm_injective
  ext z
  obtain ⟨t, rfl⟩ := (E'.restrictCarrierEquiv S).surjective z
  rw [integralForm_restrictCarrierEquiv, integralForm_restrictCarrierEquiv]
  simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using
    LinearMap.congr_fun hxy t

/-- Full restriction of a nondegenerate lattice is nondegenerate, since the form is unchanged. -/
instance instIsNondegenerateRestrictFull (L : IntegralLattice V) [L.IsNondegenerate]
    (N : Submodule ℤ V) (hN : N ≤ L.carrier) [N.IsFullLattice ℚ] :
    (L.restrictFull N hN).IsNondegenerate :=
  ⟨by rw [restrictFull_form]; exact L.form_nondegenerate⟩

/-- Full restriction of an even lattice is even. -/
theorem isEven_restrictFull {L : IntegralLattice V} (hL : L.IsEven) (N : Submodule ℤ V)
    (hN : N ≤ L.carrier) [N.IsFullLattice ℚ] : (L.restrictFull N hN).IsEven := by
  rw [isEven_iff_forall_norm]
  rintro ⟨x, hx⟩
  rw [restrictFull_carrier] at hx
  obtain ⟨z, hz⟩ := hL.exists_norm_eq_two_mul ⟨x, hN hx⟩
  exact ⟨z, by rwa [norm_apply, restrictFull_form, ← norm_apply]⟩

/-- The intersection of the carriers of two integral lattices on the same rational space is a
full lattice. -/
instance isFullLattice_carrier_inf (L M : IntegralLattice V) :
    (L.carrier ⊓ M.carrier).IsFullLattice ℚ :=
  have := L.finiteDimensional
  inferInstance

/-- The integral lattice on the intersection of the carriers of `L` and `M`, with the form of
`L`. -/
noncomputable def inf (L M : IntegralLattice V) : IntegralLattice V :=
  L.restrictFull (L.carrier ⊓ M.carrier) inf_le_left

/-- The carrier of `L.inf M` is the intersection of the two carriers. -/
@[simp]
theorem inf_carrier (L M : IntegralLattice V) : (L.inf M).carrier = L.carrier ⊓ M.carrier :=
  restrictFull_carrier ..

/-- The lattice `L.inf M` carries the form of `L`. -/
@[simp]
theorem inf_form (L M : IntegralLattice V) : (L.inf M).form = L.form :=
  restrictFull_form ..

/-- Fullness supplies the surjectivity needed to bundle the comparison as an isometry. -/
private theorem restrictMap_bijective (L : IntegralLattice V) (S : Submodule ℤ L)
    [(S.map L.carrier.subtype).IsFullLattice ℚ] : Function.Bijective (L.restrictMap S) := by
  refine ⟨L.restrictMap_injective S, LinearMap.range_eq_top.mp ?_⟩
  rw [L.range_restrictMap S]
  exact Submodule.IsFullLattice.span_eq_top

/-- For a full submodule, restriction in its own rationalization is canonically isometric to
restriction in the original ambient space. The underlying map is the rational extension of the
inclusion, so this identifies both the carriers and the forms. -/
noncomputable def restrictFullIsometry (L : IntegralLattice V) (S : Submodule ℤ L)
    [(S.map L.carrier.subtype).IsFullLattice ℚ] : Isometry (L.restrict S)
      (L.restrictFull (S.map L.carrier.subtype) (L.carrier.map_subtype_le S)) :=
  Isometry.ofCarrierEquiv
    ((L.restrictCarrierEquiv S).symm.trans
      ((Submodule.equivMapOfInjective L.carrier.subtype L.carrier.injective_subtype S).trans
        (LinearEquiv.ofEq _ _ (L.restrictFull_carrier _
          (L.carrier.map_subtype_le S)).symm))) (by
    intro x y
    obtain ⟨s, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
    obtain ⟨t, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
    rw [integralForm_restrictCarrierEquiv]
    apply Int.cast_injective (α := ℚ)
    simp only [integralForm_cast, restrictFull_form, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.coe_ofEq_apply,
      Submodule.coe_equivMapOfInjective_apply,
      Submodule.subtype_apply])

/-- The canonical comparison applies the rational extension of the inclusion. -/
@[simp]
theorem restrictFullIsometry_apply (L : IntegralLattice V) (S : Submodule ℤ L)
    [(S.map L.carrier.subtype).IsFullLattice ℚ] (x : ℚ ⊗[ℤ] S) :
    L.restrictFullIsometry S x = L.restrictMap S x := by
  let e := (L.restrictCarrierEquiv S).symm.trans
    ((Submodule.equivMapOfInjective L.carrier.subtype L.carrier.injective_subtype S).trans
      (LinearEquiv.ofEq _ _ (L.restrictFull_carrier _ (L.carrier.map_subtype_le S)).symm))
  have he := LinearEquiv.eq_extendOfIsFullLattice e
    (LinearEquiv.ofBijective (L.restrictMap S) (L.restrictMap_bijective S)) (by
      intro y
      obtain ⟨s, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
      simp only [e, LinearEquiv.ofBijective_apply, coe_restrictCarrierEquiv_apply,
        restrictMap_tmul, one_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply,
        Submodule.subtype_apply])
  -- Unfold only the comparison constructor to use its carrier-extension characterization.
  simp only [restrictFullIsometry, Isometry.ofCarrierEquiv_apply]
  exact (LinearEquiv.congr_fun he x).symm

/-- The rationalized image of `S` has rational rank equal to the integral rank of `S`. -/
theorem finrank_range_restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.finrank ℚ (LinearMap.range (L.restrictMap S)) = Module.finrank ℤ S := by
  rw [LinearMap.finrank_range_of_inj (L.restrictMap_injective S),
    ← (L.restrict S).finrank_carrier, (L.restrictCarrierEquiv S).symm.finrank_eq]

/-- Restricting an even lattice to any submodule preserves evenness. -/
theorem IsEven.restrict {L : IntegralLattice V} (hL : L.IsEven) (S : Submodule ℤ L) :
    (L.restrict S).IsEven :=
  (L.isEven_restrict_iff S).mpr fun x ↦
    (L.even_integralNorm_iff x.val).mpr (hL.exists_norm_eq_two_mul x.val)

/-- Restricting a negative definite integral lattice to any submodule yields a negative definite
lattice. -/
theorem IsNegDef.restrict {L : IntegralLattice V} (hL : L.IsNegDef) (S : Submodule ℤ L) :
    (L.restrict S).IsNegDef := by
  rw [isNegDef_iff] at hL ⊢
  intro x hx
  rw [← L.form_restrictMap S]
  exact hL (L.restrictMap S x) (fun h ↦ hx (L.restrictMap_injective S (by simpa using h)))

end IntegralLattice
end TauCeti
