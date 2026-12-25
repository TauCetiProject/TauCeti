/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Pluricanonical
public import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Generation
public import TauCeti.FieldTheory.IntermediateField.Adjoin.RelationIdeal

/-!
# Automorphisms as projective transformations preserving the image of a curve

Let `F / k` be a function field with exact constants and genus `g`, and let `D` be a divisor of
degree at least `2g + 1`. The sections of `L(D)` define a map from the curve of `F` to
`Proj (Sym L(D))`, the projective space of lines in the dual `L(D)*`, birational onto its image.
The homogeneous ideal of the closure of the image is the ideal of relations
`(riemannRochSpace D).relationIdeal` in `Sym L(D)`. A linear automorphism `g` of `L(D)` acts on
`Proj (Sym L(D))` through `Sym g`; this is the dual of its action on lines of `L(D)`, and both
actions have the nonzero scalars as kernel. This file identifies the linear automorphisms of
`L(D)` that preserve the ideal of relations: they are exactly the maps
`f ↦ c σ(f)` for a `k`-automorphism `σ` of `F` and some `c ∈ F`
(`TauCeti.comap_symmetricAlgebraMap_relationIdeal_riemannRochSpace_eq_iff`).

For the `n`-canonical system `L(nW)`, `W = (ω)` the divisor of a nonzero Weil differential, the
automorphisms act on `L(nW)` through the pluricanonical representation `f ↦ c(σ)ⁿ σ(f)`. When
`deg(nW) ≥ 2g + 1`, which holds for `n ≥ 3` in genus at least two, the linear automorphisms of
`L(nW)` preserving the ideal of relations are precisely the scalar multiples of this
representation (`TauCeti.comap_symmetricAlgebraMap_relationIdeal_pluricanonical_eq_iff`), over
every exact constant field. So the projective transformations of `Proj (Sym L(nW))` that
preserve the closure of the image of the curve are exactly those induced by automorphisms of `F`.
Over algebraically closed constants the action of `Aut(F / k)` on lines of `L(nW)` is also
faithful (`TauCeti.pluricanonicalProjectiveHom_injective`). Since the dual action on
`Proj (Sym L(nW))` has the same scalar kernel, the two results together identify `Aut(F / k)` with
the group of projective transformations of `Proj (Sym L(nW))` preserving the closure of the
pluricanonical model.

## Main results

* `TauCeti.comap_symmetricAlgebraMap_relationIdeal_riemannRochSpace_eq_iff`: the linear
  automorphisms of `L(D)` preserving its relations are the twisted automorphisms of `F`.
* `TauCeti.comap_symmetricAlgebraMap_relationIdeal_pluricanonical_eq_iff`: on `n`-canonical
  sections, they are the scalar multiples of the pluricanonical representation.
* `TauCeti.comap_symmetricAlgebraMap_relationIdeal_tricanonical_eq_iff`: the tricanonical case in
  genus at least two.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first and second lemmas.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary IV.3.2.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Linear automorphisms of a large linear system preserving its relations.** For a divisor
`D` of degree at least `2g + 1` of a function field with exact constants, a linear automorphism
`g` of `L(D)` induces a map `Sym g` carrying the ideal of relations of `L(D)` onto itself exactly
when `g` is `f ↦ c σ(f)` for a `k`-automorphism `σ` of `F` and some `c ∈ F`. -/
theorem comap_symmetricAlgebraMap_relationIdeal_riemannRochSpace_eq_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree D)
    (g : riemannRochSpace D ≃ₗ[k] riemannRochSpace D) :
    (riemannRochSpace D).relationIdeal.comap
        (SymmetricAlgebra.map k (g : riemannRochSpace D →ₗ[k] riemannRochSpace D)) =
      (riemannRochSpace D).relationIdeal ↔
      ∃ σ : F ≃ₐ[k] F, ∃ c : F, ∀ f : riemannRochSpace D, (g f : F) = c * σ f := by
  obtain ⟨t, ht, ht0⟩ :=
    (Submodule.ne_bot_iff _).mp
      (Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF (D := D) (by omega))
  exact Submodule.comap_symmetricAlgebraMap_relationIdeal_eq_iff ht ht0
    (Divisor.adjoin_div_riemannRochSpace_eq_top hF hex hdeg ht0) g

variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)} (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)

/-- **Projective transformations preserving the pluricanonical model.** If `deg(nW) ≥ 2g + 1`,
a linear automorphism `g` of the `n`-canonical sections `L(nW)` preserves the ideal of relations
of `L(nW)` exactly when it is a scalar multiple of the action of an automorphism `σ` of `F` by
the pluricanonical representation. No hypothesis on `k` beyond exactness is needed. -/
theorem comap_symmetricAlgebraMap_relationIdeal_pluricanonical_eq_iff (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (g : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω) ≃ₗ[k]
      riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
    (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)).relationIdeal.comap
        (SymmetricAlgebra.map k g.toLinearMap) =
      (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)).relationIdeal ↔
      ∃ σ : F ≃ₐ[k] F, ∃ a : k,
        g.toLinearMap = a • pluricanonicalRepresentation hF hex hmem hω n σ := by
  have hdeg' : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (n • weilDifferentialDivisor hF hex hmem hω) := by
    rw [map_nsmul, nsmul_eq_mul]
    omega
  rw [comap_symmetricAlgebraMap_relationIdeal_riemannRochSpace_eq_iff hF hex hdeg']
  have hm (σ : F ≃ₐ[k] F) : weilDifferentialMultiplier hF hex hmem hω σ ^ n ≠ 0 :=
    pow_ne_zero n (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ)
  constructor
  · rintro ⟨σ, c, h⟩
    set e := c / weilDifferentialMultiplier hF hex hmem hω σ ^ n
    -- `g = e ⬝ ρ(σ)` on `L(nW)`, so `e` multiplies `L(nW)` into itself
    have hge (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
        (g f : F) = e * (pluricanonicalRepresentation hF hex hmem hω n σ f : F) := by
      rw [h, coe_pluricanonicalRepresentation_apply, ← mul_assoc, div_mul_cancel₀ _ (hm σ)]
    have hint : IsIntegral k e := by
      refine isIntegral_of_smul_mem_submodule
        (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) ?_
        ((Submodule.fg_iff_finiteDimensional _).mpr (finiteDimensional_riemannRochSpace hF _)) e
        fun f hf ↦ ?_
      · exact Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF (by omega)
      · obtain ⟨f', hf'⟩ :=
          ((pluricanonicalRepresentation hF hex hmem hω n).apply_bijective σ).surjective ⟨f, hf⟩
        have hff : (pluricanonicalRepresentation hF hex hmem hω n σ f' : F) = f :=
          congrArg Subtype.val hf'
        rw [smul_eq_mul, ← hff, ← hge]
        exact (g f').property
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
    exact ⟨σ, a, LinearMap.ext fun f ↦ Subtype.ext (by simp [hge, ha, Algebra.smul_def])⟩
  · rintro ⟨σ, a, h⟩
    refine ⟨σ, algebraMap k F a * weilDifferentialMultiplier hF hex hmem hω σ ^ n, fun f ↦ ?_⟩
    rw [← LinearEquiv.coe_toLinearMap, h]
    simp [Algebra.smul_def, mul_assoc]

/-- **Projective transformations preserving the tricanonical model.** In genus at least two, a
linear automorphism of the tricanonical sections `L(3W)` preserves the ideal of relations of
`L(3W)` exactly when it is a scalar multiple of the action of an automorphism of `F`. -/
theorem comap_symmetricAlgebraMap_relationIdeal_tricanonical_eq_iff (hg : 2 ≤ genus k F)
    (g : riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω) ≃ₗ[k]
      riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)) :
    (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)).relationIdeal.comap
        (SymmetricAlgebra.map k g.toLinearMap) =
      (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)).relationIdeal ↔
      ∃ σ : F ≃ₐ[k] F, ∃ a : k,
        g.toLinearMap = a • pluricanonicalRepresentation hF hex hmem hω 3 σ := by
  apply comap_symmetricAlgebraMap_relationIdeal_pluricanonical_eq_iff hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

end TauCeti
