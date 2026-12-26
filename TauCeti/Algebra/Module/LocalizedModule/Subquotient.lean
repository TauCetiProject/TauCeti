/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Localization.Finiteness

/-!
# Localizing a pair of submodules

The subquotient of two submodules `P` and `Q` is `P / (P ⊓ Q)`, with no containment
hypothesis. Localizing this subquotient gives the subquotient of the localizations.
In particular its vanishing after localization detects the local inclusion of `P` in `Q`.
The same comparison works for scalar spans inside a larger module, for instance a generic
fiber containing the localized module. The comparison holds exactly when every element
of `P` mapping into the image of `Q` belongs to the saturation of `Q`. This holds when
localization kills the kernel.

If the subquotient is finite, the colon ideal commutes with localization, and a single
denominator witnesses local containment even if neither submodule is finitely generated.
-/

public section

open scoped Pointwise

namespace Submodule

variable {R : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module A N] [IsScalarTower R A N] (S : Submonoid R) [IsLocalization S A]
  (f : M →ₗ[R] N) [IsLocalizedModule S f] (P Q : Submodule R M)

/-- Send a class in the subquotient to its class in the subquotient of localizations. -/
noncomputable def toLocalizedSubquotient' :
    P.Subquotient Q →ₗ[R] (P.localized' A S f).Subquotient (Q.localized' A S f) :=
  ((Submodule.quotEquivOfEq _ _ (localized'_comap_subtype A S f P Q)).restrictScalars R).toLinearMap
    ∘ₗ (Q.comap P.subtype).toLocalizedQuotient' A S (P.toLocalized' A S f)

@[simp]
theorem toLocalizedSubquotient'_mk (x : P) :
    toLocalizedSubquotient' A S f P Q (Quotient.mk x) =
      Quotient.mk (P.toLocalized' A S f x) := by
  simp [toLocalizedSubquotient']

/-- The map from the subquotient of `P` by `P ⊓ Q` to the corresponding subquotient of
their localizations is a localization at `S`. No containment or finiteness is required. -/
instance isLocalizedModule_toLocalizedSubquotient' :
    IsLocalizedModule S (toLocalizedSubquotient' A S f P Q) := by
  unfold toLocalizedSubquotient'
  exact (IsLocalizedModule.comp_iff_of_bijective_left S _ (LinearEquiv.bijective _)).mpr
    inferInstance

/-- Local containment can be tested by localizing the original subquotient. -/
theorem localized'_le_iff_subsingleton_localizedModule_subquotient :
    P.localized' A S f ≤ Q.localized' A S f ↔
      Subsingleton (LocalizedModule S (P.Subquotient Q)) := by
  rw [(IsLocalizedModule.iso S (toLocalizedSubquotient' A S f P Q)).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, comap_subtype_eq_top]

/-- Localization commutes with the colon ideal if the subquotient is finite. Neither
submodule need be finitely generated. -/
theorem map_colon_localized'_of_finite_subquotient [Module.Finite R (P.Subquotient Q)] :
    (Q.colon (P : Set M)).map (algebraMap R A) =
      (Q.localized' A S f).colon (P.localized' A S f : Set N) := by
  have he := IsLocalizedModule.annihilator_eq_map S A (toLocalizedSubquotient' A S f P Q)
  rw [annihilator_subquotient, annihilator_subquotient] at he
  exact he.symm

/-- If `P.Subquotient Q` is finite, a scalar carries the first localized submodule into
the second exactly when a single denominator clears the inclusion on the original pair. -/
theorem smul_localized'_le_iff_exists_smul_le [Module.Finite R (P.Subquotient Q)] (r : R) :
    algebraMap R A r • P.localized' A S f ≤ Q.localized' A S f ↔
      ∃ s ∈ S, (s * r) • P ≤ Q := by
  simp only [← mem_colon_iff_le, ← map_colon_localized'_of_finite_subquotient,
    IsLocalization.algebraMap_mem_map_algebraMap_iff S]

section Span

variable {R : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module A N] [IsScalarTower R A N] (f : M →ₗ[R] N) (P Q : Submodule R M)

variable (S : Submonoid R) [IsLocalization S A]

/-- The subquotient of scalar spans is the localization exactly when every element of
`P` mapping into `f(Q)` has some denominator multiple in `Q`. -/
theorem isLocalizedModule_toSpanSubquotient_iff :
    IsLocalizedModule S (toSpanSubquotient A f P Q) ↔
      P ⊓ (Q ⊔ LinearMap.ker f) ≤ saturation S Q := by
  rw [← comap_map_eq]
  constructor
  · intro h x hx
    have he : toSpanSubquotient A f P Q (Quotient.mk ⟨x, hx.1⟩) =
        toSpanSubquotient A f P Q 0 := by
      rw [map_zero, toSpanSubquotient_mk, Subquotient.mk_eq_zero_iff]
      exact subset_span hx.2
    obtain ⟨s, hs⟩ := h.exists_of_eq he
    rw [smul_zero, Submonoid.smul_def, ← Quotient.mk_smul, Subquotient.mk_eq_zero_iff] at hs
    exact mem_saturation_iff.mpr ⟨s, s.property, hs⟩
  intro hf
  refine ⟨(isLocalizedModule_id S _ A).map_units, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ y
    obtain ⟨s, hs, x, hx, he⟩ := (f.mem_span_image_iff_exists_smul_eq S P).mp z.property
    refine ⟨(Quotient.mk ⟨x, hx⟩, ⟨s, hs⟩), ?_⟩
    rw [toSpanSubquotient_mk, Submonoid.smul_def, ← Quotient.mk_smul]
    exact congrArg Quotient.mk (Subtype.ext he)
  · intro x y h
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ y
    rw [toSpanSubquotient_mk, toSpanSubquotient_mk, Subquotient.mk_eq_mk_iff] at h
    obtain ⟨s, hs, w, hw, he⟩ := (f.mem_span_image_iff_exists_smul_eq S Q).mp h
    have hm : (s : R) • ((u : M) - v) ∈ (saturation S Q : Submodule R M) := by
      refine hf ⟨P.smul_mem _ (P.sub_mem u.property v.property), w, hw, ?_⟩
      rw [map_smul, map_sub]
      exact he.symm
    obtain ⟨t, ht, hmem⟩ := mem_saturation_iff.mp hm
    refine ⟨⟨t, ht⟩ * (⟨s, hs⟩ : S), ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← Quotient.mk_smul, ← Quotient.mk_smul,
      Subquotient.mk_eq_mk_iff, Submodule.coe_smul, Submodule.coe_smul, ← smul_sub,
      Submonoid.coe_mul, mul_smul]
    exact hmem

/-- If localization at `S` kills the kernel of `f`, the map to the subquotient of the
scalar spans is a localization at `S`. The image of `f` need not span the ambient module. -/
theorem isLocalizedModule_toSpanSubquotient
    (hf : ∀ x, f x = 0 → ∃ s : S, s • x = 0) :
    IsLocalizedModule S (toSpanSubquotient A f P Q) := by
  rw [isLocalizedModule_toSpanSubquotient_iff]
  apply inf_le_of_right_le
  refine sup_le ((saturation S).le_closure Q) ?_
  intro x hx
  obtain ⟨s, hs⟩ := hf x hx
  exact mem_saturation_iff.mpr ⟨s, s.property, hs.symm ▸ Q.zero_mem⟩

end Span

end Submodule
