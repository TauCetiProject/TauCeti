/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Relative
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology

/-!
# Relative global generation from the fibres

Let `f : X ⟶ S` be a morphism of schemes and `L` an invertible sheaf on `X`. For a point `s` of
`S` write `X_s` for the fibre of `f` at `s` and `L_s` for the pullback of `L` to it.

If `L` is relatively globally generated for `f`, then every `L_s` is globally generated: the fibre
lies over an affine open of `S`, and a pullback of a globally generated sheaf is globally generated
(`LineBundleClass.IsRelativelyGloballyGenerated.isGloballyGenerated_pullback_fiberι`).

The converse needs that the sections of `L_s` come from sections of `L` near the fibre. Let `f` be
proper and flat and `S` locally Noetherian. If `H¹(X_s, L_s) = 0` for every `s`, then the formation
of `f_* L` commutes with every base change, so over an affine open `U` of `S` the sections of `L`
over `f⁻¹ U` span the sections of `L_s` for each `s` in `U`. Hence, if moreover every `L_s` is
globally generated, the points of `f⁻¹ U` where the sections of `L` over `f⁻¹ U` do not generate
form a closed set that meets no fibre over a closed point of `U`; its image in `U` is closed
because `f` is proper, so it is empty. Thus `L` is relatively globally generated.

The hypotheses of the statement over one affine open `U` are asked only at the points closed in
`U`. Flatness of `f` enters through the flatness over `S` of the stalks of `L`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_pullback_preimage_ι_of_fiber`:
  over an affine open of the base, global generation from the fibres over its closed points.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelyGloballyGenerated_of_fiber_of_iSup_eq_top`:
  for `f` proper and flat over a locally Noetherian base, `L` is relatively globally generated if
  the base has a cover by affine opens such that, at each point `s` closed in a member, `L_s` is
  globally generated and `H¹(X_s, L_s) = 0`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelyGloballyGenerated_of_fiber` and, in the
  same namespace,
  `isRelativelyGloballyGenerated_iff_forall_isGloballyGenerated_pullback_fiberι`: for `f` proper
  and flat over a locally Noetherian base and `H¹(X_s, L_s) = 0` for all `s`, the sheaf
  `L` is relatively globally generated exactly when every `L_s` is globally generated.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isRelativelySemiample_of_fiber`: if a positive power
  of `L` satisfies these hypotheses, then `L` is relatively semiample.

## References

* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, Section 1. There the fibres have
  dimension at most one and the sheaf is coherent and flat over the base; the conclusion is that
  `f^* f_* F ⟶ F` is surjective. Here the sheaf is invertible, the fibres have any dimension, and
  the conclusion is global generation over each affine open of the base.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11 (cohomology and
  base change).
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S) [IsProper f] [Flat f]
  [IsLocallyNoetherian S]

/-- **Global generation over an affine open of the base from its closed fibres.** Let
`f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme, `L` an invertible sheaf on
`X` and `U` an affine open of `S`. If for every point `s` closed in `U` the restriction `L_s` of
`L` to the fibre `X_s` is globally generated and `H¹(X_s, L_s) = 0`, then the restriction of `L`
to `f⁻¹ U` is globally generated. -/
theorem isGloballyGenerated_pullback_preimage_ι_of_fiber {U : S.Opens} (hU : IsAffineOpen U)
    (hgen : ∀ (I : Ideal Γ(S, U)) [I.IsMaximal],
      ((pullback (f.fiberι (hU.fromSpec ⟨I, inferInstance⟩))).obj L).IsGloballyGenerated)
    (h₁ : f.SubsingletonCohomologyAtChartClosedPoints L.obj hU 1) :
    ((pullback (f ⁻¹ᵁ U).ι).obj L).IsGloballyGenerated := by
  let R := Γ(S, U)
  let := f.preimageOverAffineOpen hU
  let W := (f ⁻¹ᵁ U).toScheme
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      L.obj hU fun x _ ↦ L.obj.flat_stalk_over_target f x
  have hW : W ↘ Spec (.of R) = f ∣_ U ≫ hU.isoSpec.hom := f.preimageOverAffineOpen_over hU
  have : IsProper (W ↘ Spec (.of R)) := f.property_preimageOverAffineOpen hU @IsProper inferInstance
  refine isGloballyGenerated_of_residueFibers _ (W ↘ Spec (.of R)).isClosedMap
    (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · -- The fibre of `f⁻¹ U ⟶ Spec Γ(S, U)` over the residue field of `p` maps to the fibre of `f`
    -- at the point of `U` given by `p`, compatibly with the morphisms to `X`.
    have H := f.isPullback_pullback_fst_comp_ι_fromSpecResidueField hU p
    rw [← hW] at H
    -- By definition `f.fiber` is the canonical pullback and `f.fiberι` is its first projection.
    let j : _ ⟶ f.fiber (hU.fromSpec p) := H.isoPullback.hom
    have hj : j ≫ f.fiberι (hU.fromSpec p) = _ := H.isoPullback_hom_fst
    have hp := (LineBundleClass.isGloballyGenerated_mk_iff.mpr (hgen p.asIdeal)).pullback j
    rw [← LineBundleClass.isGloballyGenerated_mk_iff, LineBundleClass.mk_residueFiber_pullback,
      ← hj]
    simpa only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp] using hp
  · -- Vanishing of `H¹` on the closed fibres makes the sections commute with base change.
    dsimp only
    let K := p.asIdeal.ResidueField
    rw [pullback_obj_obj]
    exact (bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber (n := 0)
      _ hN hfin (fun I _ ↦
        (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
          L.obj hU 1 I).mp (h₁ I))
      (IsPullback.of_hasPullback (W ↘ Spec (.of R)) (Spec.algebraMap R K))).surjective

/-- **Relative global generation from the fibres over an affine cover.** Let `f : X ⟶ S` be a proper
flat morphism to a locally Noetherian scheme and `L` an invertible sheaf on `X`. If `S` is covered
by affine opens `U i` such that the restriction of `L` to the fibre of `f` at every point closed in
`U i` is globally generated with vanishing `H¹`, then `L` is relatively globally generated for
`f`. -/
theorem isRelativelyGloballyGenerated_of_fiber_of_iSup_eq_top
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hgen : ∀ i, ∀ (I : Ideal Γ(S, U i)) [I.IsMaximal],
      ((pullback (f.fiberι ((hU i).fromSpec ⟨I, inferInstance⟩))).obj L).IsGloballyGenerated)
    (h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints L.obj (hU i) 1) :
    (LineBundleClass.mk L).IsRelativelyGloballyGenerated f :=
  (LineBundleClass.isRelativelyGloballyGenerated_iff_of_iSup_eq_top_of_isAffineOpen
    (fun i : PLift ι ↦ U i.down) ((iSup_plift_down U).trans hcov) fun i ↦ hU i.down).mpr
      fun i ↦ by
        rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff]
        exact L.isGloballyGenerated_pullback_preimage_ι_of_fiber f (hU i.down) (hgen i.down)
          (h₁ i.down)

/-- **Relative global generation from the fibres.** Let `f : X ⟶ S` be a proper flat morphism to
a locally Noetherian scheme and `L` an invertible sheaf on `X`. If for every point `s` of `S` the
restriction `L_s` of `L` to the fibre `X_s` is globally generated and `H¹(X_s, L_s) = 0`, then
`L` is relatively globally generated for `f`. -/
theorem isRelativelyGloballyGenerated_of_fiber
    (hgen : ∀ s : S, ((pullback (f.fiberι s)).obj L).IsGloballyGenerated)
    (h₁ : ∀ s : S,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1)) :
    (LineBundleClass.mk L).IsRelativelyGloballyGenerated f :=
  L.isRelativelyGloballyGenerated_of_fiber_of_iSup_eq_top f _
    (fun U : S.affineOpens ↦ U.property) (iSup_affineOpens_eq_top S) (fun _ _ _ ↦ hgen _)
    fun _ _ _ ↦ h₁ _

/-- **Relative global generation is global generation on the fibres**, for a proper flat morphism
`f : X ⟶ S` to a locally Noetherian scheme and an invertible sheaf `L` on `X` with
`H¹(X_s, L_s) = 0` on the fibre at every point `s` of `S`. -/
theorem isRelativelyGloballyGenerated_iff_forall_isGloballyGenerated_pullback_fiberι
    (h₁ : ∀ s : S,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1)) :
    (LineBundleClass.mk L).IsRelativelyGloballyGenerated f ↔
      ∀ s : S, ((pullback (f.fiberι s)).obj L).IsGloballyGenerated := by
  refine ⟨fun h s ↦ ?_, fun h ↦ L.isRelativelyGloballyGenerated_of_fiber f h h₁⟩
  rw [← LineBundleClass.isGloballyGenerated_mk_iff, ← LineBundleClass.pullback_mk]
  exact h.isGloballyGenerated_pullback_fiberι s

/-- **Relative semiampleness from the fibres.** Let `f : X ⟶ S` be a proper flat morphism to a
locally Noetherian scheme, `L` an invertible sheaf on `X` and `n` a positive integer. If for every
point `s` of `S` the restriction of `L^n` to the fibre `X_s` is globally generated and has
vanishing `H¹`, then `L` is relatively semiample for `f`. -/
theorem isRelativelySemiample_of_fiber {n : ℕ} (hn : 0 < n)
    (hgen : ∀ s : S, ((pullback (f.fiberι s)).obj (tensorPow L n)).IsGloballyGenerated)
    (h₁ : ∀ s : S, Subsingleton
      (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj (tensorPow L n).obj) 1)) :
    (LineBundleClass.mk L).IsRelativelySemiample f := by
  refine LineBundleClass.isRelativelySemiample_iff.mpr ⟨n, hn, ?_⟩
  rw [← LineBundleClass.mk_tensorPow]
  exact (tensorPow L n).isRelativelyGloballyGenerated_of_fiber f hgen h₁

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
