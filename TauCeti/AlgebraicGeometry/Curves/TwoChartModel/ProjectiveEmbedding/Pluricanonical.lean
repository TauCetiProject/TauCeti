/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Automorphism
public import TauCeti.FieldTheory.FunctionField.Differential.Pluricanonical

/-!
# The automorphism group acts faithfully on a pluricanonical model

Let `F / k` be an algebraic function field with exact constants, `ω` a nonzero Weil differential
with divisor `W = (ω)`, and `z ∈ Fˣ` transcendental over `k` whose pole divisor lies in the
`n`-canonical class, `(z)_∞ = n W + div s`. Every `k`-automorphism `σ` of `F` then acts linearly on
`L((z)_∞)` by `f ↦ c(σ)^n σ(s) / s · σ(f)`, where `σ ω = c(σ) ω`
(`TauCeti.pluricanonicalTwist`). When the section ring of `(z)_∞` is generated in degree one, the
two-chart model built from `z` is a closed subscheme of the projective space
`Proj (Sym_k L((z)_∞))` (`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`).

This file shows that the resulting action of `Aut(F/k)` on this projective space by scheme
automorphisms is **faithful**, that it **preserves the embedded model**, and that the embedding
**intertwines** it with the action of `Aut(F/k)` on the model. No assumption on `k` is needed.

In genus `g ≥ 2`, over an infinite `k` over which `F` has at least `g` rational places (for
instance an algebraically closed `k`), the tricanonical class contains a pole divisor whose
section ring is generated in degree one
(`TauCeti.Divisor.IsRiemannRochDivisor.exists_poles_eq_three_nsmul_add_principal_and_le_pow`).
Applied to it, this realises `Aut(F/k)` as a group of projective transformations of a projective
space of dimension `5g - 6` that preserve the tricanonical model of the curve: the first step of
Rosenlicht's proof that this group is finite.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.twoChartModel`:

* `homOfAlgHom_comp_toProjSymmetricAlgebra_eq_comp_pluricanonicalTwist`: the embedding
  intertwines the automorphism of the model induced by `σ` with the projective transformation of
  `pluricanonicalTwist σ`.
* `symmetricAlgebraAut_pluricanonicalTwist_image_range_toProjSymmetricAlgebra`: every
  automorphism maps the embedded model onto itself.
* `injective_symmetricAlgebraAut_comp_pluricanonicalTwist`: the action of `Aut(F/k)` on the
  projective space is faithful.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first Lemma.
-/

public section

open CategoryTheory

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

namespace AlgebraicGeometry.twoChartModel

open Divisor

variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)}
  (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)
  {z : Fˣ} (hzt : Transcendental k (z : F)) {n : ℕ} {s : Fˣ}
  (hzs : poles hF z = n • weilDifferentialDivisor hF hex hmem hω + principal hF s)
  (hgen : ∀ m ≠ 0, riemannRochSpace (m • poles hF z) ≤ riemannRochSpace (poles hF z) ^ m)

/-- **Automorphisms act on a pluricanonical model by projective transformations.** If the pole
divisor of `z` lies in the `n`-canonical class and its section ring is generated in degree one,
the embedding of the two-chart model into `Proj (Sym_k L((z)_∞))` intertwines the automorphism of
the model induced by `σ` with the projective transformation induced by the action
`f ↦ c(σ)^n σ(s) / s · σ(f)` of `σ` on `L((z)_∞)`. -/
theorem homOfAlgHom_comp_toProjSymmetricAlgebra_eq_comp_pluricanonicalTwist (σ : F ≃ₐ[k] F) :
    homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom ≫ toProjSymmetricAlgebra hF z hgen =
      toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (pluricanonicalTwist hF hex hmem hω hzs σ)).hom := by
  rw [pluricanonicalTwist_apply]
  exact homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ _ _ hgen

/-- The scheme automorphism of `σ` is the projective pullback by the action of `σ⁻¹`. -/
private theorem symmetricAlgebraAut_pluricanonicalTwist_asIso (σ : F ≃ₐ[k] F) :
    (Proj.symmetricAlgebraAut k (pluricanonicalTwist hF hex hmem hω hzs σ)).asIso =
      Proj.symmetricAlgebraMapIso k (pluricanonicalTwist hF hex hmem hω hzs σ⁻¹) := by
  rw [Proj.symmetricAlgebraAut_apply, map_inv]
  exact congrArg _ (DFunLike.ext _ _ fun f ↦ by rw [LinearEquiv.coe_inv])

include hzt in
/-- **Automorphisms preserve a pluricanonical model.** If the pole divisor of `z` lies in the
`n`-canonical class and its section ring is generated in degree one, the scheme automorphism of
`Proj (Sym_k L((z)_∞))` induced by the action of any `σ` on `L((z)_∞)` maps the embedded
two-chart model onto itself. -/
theorem symmetricAlgebraAut_pluricanonicalTwist_image_range_toProjSymmetricAlgebra
    (σ : F ≃ₐ[k] F) :
    (Proj.symmetricAlgebraAut k (pluricanonicalTwist hF hex hmem hω hzs σ)).asIso.hom ''
        Set.range (toProjSymmetricAlgebra hF z hgen) =
      Set.range (toProjSymmetricAlgebra hF z hgen) := by
  rw [symmetricAlgebraAut_pluricanonicalTwist_asIso, pluricanonicalTwist_apply]
  exact symmetricAlgebraMapIso_image_range_toProjSymmetricAlgebra hF hzt σ⁻¹ _ _ hgen

include hzt hgen in
/-- **The automorphism group acts faithfully on the projective space of a pluricanonical model.**
If the pole divisor of `z` lies in the `n`-canonical class and its section ring is generated in
degree one, the action of `Aut(F/k)` on `Proj (Sym_k L((z)_∞))` by scheme automorphisms, through
its linear action on `L((z)_∞)`, is faithful. No assumption on `k` is needed. -/
theorem injective_symmetricAlgebraAut_comp_pluricanonicalTwist :
    Function.Injective
      ((Proj.symmetricAlgebraAut k).comp (pluricanonicalTwist hF hex hmem hω hzs)) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ inv_eq_one.mp ?_
  have h := congrArg (fun e ↦ toProjSymmetricAlgebra hF z hgen ≫ e.asIso.hom) hσ
  rw [MonoidHom.comp_apply, symmetricAlgebraAut_pluricanonicalTwist_asIso,
    pluricanonicalTwist_apply, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at h
  exact (toProjSymmetricAlgebra_comp_symmetricAlgebraMapIso_hom_eq_self_iff hF hzt σ⁻¹ _ _
    hgen).mp h

end AlgebraicGeometry.twoChartModel

end TauCeti
