/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# The factorisation of an isogeny

The pointedness criterion in `Isogeny/InfinityPlace/Basic.lean` discharges the pointedness of a
factor. If two isogenies `φ : W₁ → W₂` and
`ψ : W₁ → W₃` satisfy `ψ^*F(W₃) ⊆ φ^*F(W₂)` as subfields of `F(W₁)`, then inverting `φ^*` on its
image gives an embedding `σ : F(W₃) → F(W₂)` with `φ^* ∘ σ = ψ^*`. Restricting the place at
infinity of `W₁` along `φ^*` and `ψ^*` gives the places at infinity of `W₂` and `W₃`, so
restricting along `σ` carries the one to the other; the criterion then makes `σ` an isogeny
`λ : W₂ → W₃`, and `λ ∘ φ = ψ`. Uniqueness is `TauCeti.Isogeny.comp_right_injective`, and the
degree formula `deg ψ = deg λ · deg φ` is the tower formula `TauCeti.Isogeny.degree_comp`.

The criterion is stated on subfields, not on kernels: over `ℚ` a curve with no rational
`2`-torsion has `ker [2](ℚ) = ker (id)(ℚ) = {O}` while `id` does not factor through `[2]`, and
relative Frobenius has trivial geometric point kernel while `id` does not factor through it. Both
are correctly excluded here, the subfield containment failing in each case.

When `#ker φ = deg φ`, however, `ker φ` cuts out `φ^*F(W₂)`: the kernel test `ker φ ≤ ker ψ`
is then equivalent to the subfield criterion. In this development `Isogeny.ker` consists of
base-field points, and the cardinality condition is equivalent to the relevant fixed-field
equality (`TauCeti.Isogeny.card_ker_eq_degree_iff`). Over a separably closed field it is the
condition a separable isogeny is expected to satisfy.

For isogenies with a common elliptic source, suppose `#ker φ = deg φ` and `ker φ ≤ ker ψ`.
If `deg ψ ≤ deg φ`, the degree formula forces `deg λ = 1`, so the factor `λ` identifies
the two target curves.

## Main results

* `TauCeti.Isogeny.existsUnique_comp_eq_iff_fieldRange_le`: **the factorisation theorem**, that
  `ψ` factors through `φ` by a unique isogeny exactly when `ψ^*F(W₃) ⊆ φ^*F(W₂)`.
* `TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le`: when `#ker φ = deg φ`, the same
  criterion can equivalently be stated as `ker φ ≤ ker ψ`.
* `TauCeti.Isogeny.existsUnique_degree_eq_one_and_comp_eq_of_ker_le`: for an elliptic source,
  `#ker φ = deg φ`, `ker φ ≤ ker ψ` and `deg ψ ≤ deg φ` give a unique degree-one factor of
  `ψ` through `φ`.
* `TauCeti.Isogeny.exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one`: **a degree-one isogeny is
  an isomorphism**, the first consequence of the factorisation theorem.
* `TauCeti.Isogeny.ker_comp_of_degree_eq_one`: following an isogeny by one of degree one does not
  change its kernel.

The factorisation theorem is what the dual isogeny is built from.

## Provenance

Not ported. Silverman's III.4.11 is stated for separable isogenies and proved by Galois theory of
the function-field extension; the subfield criterion here subsumes it and needs no separability,
and the pointedness of the factor — which the classical account does not have to address, its
morphisms being maps of projective curves — is discharged by the place criterion above. The
kernel form uses the translation-action correspondence of
`Affine/FunctionField/Translation/FixedField.lean` for the same Galois theory.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.4, III.4.11.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.1.13.
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace TauCeti

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

namespace Isogeny

/-- **The factorisation theorem** (Silverman, *The Arithmetic of Elliptic Curves*, III.4.11 in its
separable form): an isogeny `ψ : W₁ → W₃` factors through an isogeny `φ : W₁ → W₂`, by a unique
isogeny `λ : W₂ → W₃`, exactly when the function field `ψ` pulls back sits inside the one `φ`
pulls back.

The criterion is on subfields of `F(W₁)`, not on kernels of point maps, and that is what makes it
correct in general: over `ℚ`, a curve with no rational `2`-torsion has `ker [2](ℚ) = {O}` without
the identity factoring through `[2]`, and relative Frobenius has trivial *geometric* point kernel
without the identity factoring through it. In both cases the subfield containment fails, as it
should. -/
theorem existsUnique_comp_eq_iff_fieldRange_le (φ : Isogeny W₁ W₂) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔
      ψ.fieldPullback.fieldRange ≤ φ.fieldPullback.fieldRange := by
  constructor
  · rintro ⟨χ, rfl, -⟩
    rintro z ⟨w, rfl⟩
    exact ⟨χ.fieldPullback w, by simp⟩
  · intro hle
    -- Invert `φ^*` on its image to get `σ : F(W₃) → F(W₂)` with `φ^* ∘ σ = ψ^*`.
    set σ : W₃.FunctionField →ₐ[F] W₂.FunctionField :=
      (AlgEquiv.ofInjectiveField φ.fieldPullback).symm.toAlgHom.comp
        (ψ.fieldPullback.codRestrict φ.fieldPullback.fieldRange.toSubalgebra
          fun z ↦ hle ⟨z, rfl⟩)
    have hcomp : ∀ z, φ.fieldPullback (σ z) = ψ.fieldPullback z := fun z ↦ by
      have := (AlgEquiv.ofInjectiveField φ.fieldPullback).apply_symm_apply
        ⟨ψ.fieldPullback z, hle ⟨z, rfl⟩⟩
      exact congrArg Subtype.val this
    -- The place at infinity restricts along `σ` to the place at infinity, by functoriality.
    have hplace : ((infinityPlace W₂).comap σ.toRingHom).IsEquiv (infinityPlace W₃) := by
      refine Valuation.IsEquiv.trans (Valuation.IsEquiv.comap σ.toRingHom
        (Isogeny.isEquiv_comap_infinityPlace φ).symm) ?_
      have : ((infinityPlace W₁).comap φ.fieldPullback.toRingHom).comap σ.toRingHom
          = (infinityPlace W₁).comap ψ.fieldPullback.toRingHom := by
        ext z
        exact congrArg (infinityPlace W₁) (hcomp z)
      exact this ▸ Isogeny.isEquiv_comap_infinityPlace ψ
    -- The criterion packages `σ` as an isogeny, and it is a factor of `ψ` by construction.
    set χ : Isogeny W₂ W₃ :=
      ⟨σ.comp (IsScalarTower.toAlgHom F W₃.CoordinateRing W₃.FunctionField),
        (CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace σ).2 hplace⟩
    have hfactor : χ.comp φ = ψ := by
      refine Isogeny.ext (AlgHom.ext fun c ↦ ?_)
      rw [comp_pullback]
      exact (hcomp _).trans (fieldPullback_algebraMap ψ c)
    exact ⟨χ, hfactor, fun _ h ↦ comp_right_injective φ (h.trans hfactor.symm)⟩

/-- **The kernel form of the factorisation theorem** (Silverman III.4.11). When the kernel of
`φ : W₁ → W₂` has `deg φ` points, an isogeny `ψ : W₁ → W₃` factors through `φ`, by a unique
isogeny, exactly when `ker φ ≤ ker ψ`.

Without the hypothesis only the forward implication holds (`TauCeti.Isogeny.ker_le_ker_comp`).
The subfield criterion `TauCeti.Isogeny.existsUnique_comp_eq_iff_fieldRange_le` needs no
hypothesis. -/
theorem existsUnique_comp_eq_iff_ker_le [DecidableEq F] [W₁.IsElliptic]
    {φ : Isogeny W₁ W₂} (hφ : Nat.card φ.ker = φ.degree) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔ φ.ker ≤ ψ.ker := by
  rw [existsUnique_comp_eq_iff_fieldRange_le]
  refine ⟨fun h ↦ by rw [ker_def, ker_def]; exact translationFixingSubgroup_antitone W₁ h,
    fun h ↦ ?_⟩
  -- `ψ^*F(W₃)` is fixed by `ker ψ`, hence by `ker φ`, and `hφ` says that `ker φ` fixes nothing
  -- beyond `φ^*F(W₂)`.
  calc ψ.fieldPullback.fieldRange ≤ translationFixedField W₁ ψ.ker :=
        by rw [ker_def]; exact le_translationFixedField_translationFixingSubgroup W₁ _
    _ ≤ translationFixedField W₁ φ.ker := translationFixedField_antitone W₁ h
    _ ≤ φ.fieldPullback.fieldRange := (card_ker_eq_degree_iff φ).1 hφ

/-- Let `φ : W₁ → W₂` and `ψ : W₁ → W₃` be isogenies with elliptic source `W₁`.
If the rational kernel of `φ` has `deg φ` points, `ker φ ≤ ker ψ` and `deg ψ ≤ deg φ`,
there is a unique isogeny `i : W₂ → W₃` of degree one such that `i ∘ φ = ψ`. -/
theorem existsUnique_degree_eq_one_and_comp_eq_of_ker_le [DecidableEq F] [W₁.IsElliptic]
    (φ : Isogeny W₁ W₂) (ψ : Isogeny W₁ W₃) (hd : ψ.degree ≤ φ.degree)
    (hc : Nat.card φ.ker = φ.degree) (hk : φ.ker ≤ ψ.ker) :
    ∃! i : Isogeny W₂ W₃, i.degree = 1 ∧ i.comp φ = ψ := by
  obtain ⟨i, hi, hu⟩ := (existsUnique_comp_eq_iff_ker_le hc ψ).mpr hk
  exact ⟨i, ⟨degree_eq_one_of_comp_eq_of_degree_le hi hd, hi⟩, fun _ h ↦ hu _ h.2⟩

/-- **An isogeny of degree one is an isomorphism** (Silverman, *The Arithmetic of Elliptic
Curves*, II.2.4.1): it has an isogeny which is both a left and a right inverse. -/
theorem exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ χ : Isogeny W₂ W₁, χ.comp φ = id W₁ ∧ φ.comp χ = id W₂ := by
  have htop : φ.fieldPullback.fieldRange = ⊤ :=
    AlgHom.fieldRange_eq_top.2 ((degree_eq_one_iff φ).1 hφ)
  obtain ⟨χ, hχ, -⟩ :=
    (existsUnique_comp_eq_iff_fieldRange_le φ (id W₁)).2 (htop ▸ le_top)
  refine ⟨χ, hχ, comp_right_injective φ ?_⟩
  simp [comp_assoc, hχ]

/-- Following an isogeny by an isogeny of degree one does not change its kernel. -/
theorem ker_comp_of_degree_eq_one [DecidableEq F] [W₁.IsElliptic] {χ : Isogeny W₂ W₃}
    (hχ : χ.degree = 1) (φ : Isogeny W₁ W₂) : (χ.comp φ).ker = φ.ker := by
  obtain ⟨χ', hχ', -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one χ hχ
  refine le_antisymm ?_ (ker_le_ker_comp χ φ)
  simpa [← comp_assoc, hχ'] using ker_le_ker_comp χ' (χ.comp φ)

end Isogeny

end TauCeti

end
