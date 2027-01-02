/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential

/-!
# The field of definition of a morphism of elliptic curves in characteristic zero

Let `W₁` and `W₂` be elliptic curves over a field `F` of characteristic zero, and let `K / F` be a
field extension whose automorphisms over `F` have fixed field `F`. This includes infinite
Galois extensions and algebraically closed extensions, such as `ℂ` over a number field. A morphism
`f : W₁ → W₂` defined over `K` pulls the invariant differential back to a constant multiple,
`f^*ω₂ = c ω₁` with `c ∈ K`. This constant decides where `f` is defined: `f` is the base change of
a morphism defined over `F` exactly when `c ∈ F` (compare Silverman, *Advanced Topics*, II.2.2).
This is the form in which the field of definition of the endomorphisms of a curve with complex
multiplication is determined.

Indeed `f` descends exactly when it is fixed by the conjugation by every `σ ∈ Gal(K/F)`
(`TauCeti.Isogeny.existsUnique_map_eq_iff_galoisFixed`); the conjugate of `f` by `σ` pulls `ω₂`
back to `σ(c) ω₁` (`TauCeti.Isogeny.pullbackDifferential_galoisConj_invariantDifferential_eq_smul`);
in characteristic zero a morphism is determined by its pullback of `ω₂`
(`TauCeti.Isogeny.Hom.eq_of_pullbackDifferential_invariantDifferential_eq`); and the elements of
`K` fixed by `Aut(K/F)` are those of `F`, by the hypothesis `Algebra.IsInvariant`.

The theorem can be applied with an intermediate field `K'` of `K / F` in place of `F`, and the
curves base-changed to `K'`. It is then a statement about morphisms between the curves
`(Wᵢ⁄K')⁄K`, which are only propositionally equal to `Wᵢ⁄K`
(`WeierstrassCurve.Affine.map_baseChange`); reading it as a criterion for a morphism between the
`Wᵢ⁄K` to be defined over `K'` needs a transport along these equalities, which is not carried out
here.

For instance the automorphism `(x, y) ↦ (-x, iy)` of `y² = x³ - x`, with constant `i`, is defined
over `ℚ(i)` and not over `ℚ`. In characteristic `p` the criterion fails: over `F = 𝔽₃` the composite
of the Frobenius endomorphism of `y² = x³ - x` with that automorphism has constant `0 ∈ F`, yet it
is not defined over `F`.

## Main results

* `TauCeti.Isogeny.Hom.exists_map_eq_ofIsogeny_iff`: descent of a nonzero morphism is descent of
  the underlying isogeny.
* `TauCeti.Isogeny.Hom.exists_map_eq_iff_mem_range_of_pullbackDifferential_eq_smul`: a morphism
  over `K` with `f^*ω₂ = c ω₁` is the base change of a morphism over `F` exactly when `c ∈ F`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5 and III.6;
  J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.2.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

open scoped WeierstrassCurve

namespace TauCeti.Isogeny.Hom

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {W₁ W₂ : WeierstrassCurve F}

/-- **A nonzero morphism descends as a morphism exactly when it descends as an isogeny**: the
morphism `ofIsogeny φ` over `K` is the base change of a morphism over `F` exactly when the
isogeny `φ` is the base change of an isogeny over `F`, since base change does not create zero
morphisms. -/
theorem exists_map_eq_ofIsogeny_iff (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    (∃ g : Hom W₁.toAffine W₂.toAffine, g.map (algebraMap F K) = ofIsogeny φ) ↔
      ∃ ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦
    ⟨ofIsogeny ψ, (ofIsogeny_map ψ _).trans (congrArg ofIsogeny hψ)⟩⟩
  obtain ⟨ψ, rfl⟩ := (eq_zero_or_exists_ofIsogeny g).resolve_left fun h0 ↦
    ofIsogeny_ne_zero φ <|
      hg.symm.trans ((congrArg (map · (algebraMap F K)) h0).trans (zero_map _))
  rw [ofIsogeny_map] at hg
  exact ⟨ψ, ofIsogeny_injective hg⟩

/-- **The field of definition of a morphism is read off its differential constant**
(compare Silverman, *Advanced Topics*, II.2.2). Let `K / F` be an extension of fields of
characteristic zero whose automorphisms over `F` have fixed field `F`, and `f : W₁ → W₂` a
morphism of elliptic curves over `K`
with `f^*ω₂ = c ω₁`. Then `f` is the base change of a morphism over `F` (necessarily unique, by
`TauCeti.Isogeny.Hom.map_inj`) exactly when `c ∈ F`. -/
theorem exists_map_eq_iff_mem_range_of_pullbackDifferential_eq_smul [CharZero F]
    [Algebra.IsInvariant F K (K ≃ₐ[F] K)]
    [W₁.IsElliptic] [W₂.IsElliptic] (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) {c : K}
    (hc : f.pullbackDifferential (invariantDifferential (W₂⁄K).toAffine) =
      c • invariantDifferential (W₁⁄K).toAffine) :
    (∃ g : Hom W₁.toAffine W₂.toAffine, g.map (algebraMap F K) = f) ↔
      c ∈ Set.range (algebraMap F K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · -- the zero morphism comes from `F`, and its constant is `0`
    rw [pullbackDifferential_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hc
    rw [hc.resolve_right (invariantDifferential_ne_zero _)]
    exact iff_of_true ⟨0, zero_map _⟩ ⟨0, map_zero _⟩
  rw [pullbackDifferential_ofIsogeny] at hc
  rw [exists_map_eq_ofIsogeny_iff]
  have hfixed : c ∈ Set.range (algebraMap F K) ↔ ∀ σ : K ≃ₐ[F] K, σ c = c :=
    ⟨by rintro ⟨x, rfl⟩ σ; exact σ.commutes x,
      fun h ↦ Algebra.IsInvariant.isInvariant (G := K ≃ₐ[F] K) c fun σ ↦
        (AlgEquiv.smul_def σ c).trans (h σ)⟩
  rw [hfixed]
  -- descent is invariance under conjugation, which acts on the constant through `σ`
  refine ⟨fun ⟨ψ, hψ⟩ σ ↦ ?_, fun h ↦
    ((existsUnique_map_eq_iff_galoisFixed W₁ W₂ φ).2 fun σ ↦ ?_).exists⟩
  · have hσ := pullbackDifferential_galoisConj_invariantDifferential_eq_smul W₁ W₂ φ σ hc
    rw [← hψ, galoisConj_map_algebraMap, hψ, hc] at hσ
    exact smul_left_injective K (invariantDifferential_ne_zero _) hσ.symm
  · refine ofIsogeny_injective (eq_of_pullbackDifferential_invariantDifferential_eq ?_)
    rw [pullbackDifferential_ofIsogeny, pullbackDifferential_ofIsogeny,
      pullbackDifferential_galoisConj_invariantDifferential_eq_smul W₁ W₂ φ σ hc, h σ, hc]

end TauCeti.Isogeny.Hom
