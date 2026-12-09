/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-!
# The locus of fibres on which a line bundle is trivial

Let `f : X ⟶ S` be a proper flat morphism with geometrically integral fibres over a locally
Noetherian scheme `S`, and let `L` be a line bundle on `X`. The set of points `s ∈ S` such that
the restriction of `L` to the fibre `X_s` is trivial is closed
(`TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one`).

On the geometrically integral fibre `X_s`, proper over `κ(s)`, the line bundle `L_s` is trivial
exactly when both `H⁰(X_s, L_s)` and `H⁰(X_s, L_s⁻¹)` are nonzero
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_iff_finrank_cohomology_zero_pos`). Over an
affine base, the dimensions of these spaces are upper semicontinuous functions of `s`
(`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber`), so the triviality
locus is the intersection of two closed sets. Since fibrewise triviality is compatible with
restriction to an open subscheme of the base
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_pullback_eq_one_iff`), the statement
over an arbitrary locally Noetherian base follows from the affine case.

This is the first half of the seesaw theorem. It is the closedness input in the proof of the
theorem of the cube, where the locus of points `w` of a connected base `W` over which a line
bundle on `U × V × W` restricts trivially is shown to be both closed and open.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 6 (the seesaw theorem).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open Module (finrank)
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section Affine

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
  [GeometricallyIntegral (X ↘ Spec (.of R))]

/-- Over a Noetherian affine base, the locus of fibres on which a line bundle is trivial is
closed: it is cut out by the nonvanishing of `H⁰` of the line bundle and of its dual. -/
private theorem isClosed_setOf_pullback_fiberι_eq_one_of_affine (c : LineBundleClass X) :
    IsClosed {p : Spec (.of R) | pullback ((X ↘ Spec (.of R)).fiberι p) c = 1} := by
  let f := X ↘ Spec (.of R)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from f]
    infer_instance
  obtain ⟨L, rfl⟩ := mk_surjective c
  let r (p : PrimeSpectrum R) : Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  -- The dimension of `H⁰` on the fibres is upper semicontinuous, for `L` and for its dual.
  let h (M : InvertibleSheaf X) (p : PrimeSpectrum R) : ℕ := finrank p.asIdeal.ResidueField
    (Cohomology ((Scheme.Modules.pullback (pullback.fst f (r p))).obj M.obj) 0)
  have hclosed (M : InvertibleSheaf X) : IsClosed (h M ⁻¹' Set.Ici 1) :=
    UpperSemicontinuous.isClosed_preimage (upperSemicontinuous_finrank_cohomology_fiber M.obj
      (fun x ↦ M.obj.flat_stalk_over_base R x) (finite_cohomology_of_isProper R M.obj) 0) 1
  suffices hs : {p : Spec (.of R) | pullback (f.fiberι p) (mk L) = 1} =
      h L ⁻¹' Set.Ici 1 ∩ h (InvertibleSheaf.dual L) ⁻¹' Set.Ici 1 by
    rw [hs]
    exact (hclosed L).inter (hclosed _)
  refine Set.ext fun (p : PrimeSpectrum R) ↦ ?_
  -- On the fibre over `p`, triviality is detected by `H⁰` of the line bundle and of its dual.
  let F := Limits.pullback f (r p)
  let i := pullback.fst f (r p)
  have : UniversallyClosed (F ↘ Spec (.of p.asIdeal.ResidueField)) :=
    universallyClosed_snd f (r p)
  have : GeometricallyIntegral (F ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd f (r p)))
  let M (N : InvertibleSheaf X) : InvertibleSheaf F :=
    ⟨(Scheme.Modules.pullback i).obj N.obj, inferInstance⟩
  have hM (N : InvertibleSheaf X) : mk (M N) = pullback i (mk N) := by
    rw [pullback_mk]
    exact mk_eq_mk_iff.mpr ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj i N)).symm⟩
  have hdual : mk (M (InvertibleSheaf.dual L)) = mk (InvertibleSheaf.dual (M L)) := by
    rw [hM, ← inv_mk, ← inv_mk, pullback_inv, hM]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hdual
  have hp : r p (IsLocalRing.closedPoint _) = p :=
    (PrimeSpectrum.residueField_comap p).subset ⟨_, rfl⟩
  have key := (mk L).pullback_eq_one_iff_pullback_fiberι_eq_one f
    (IsPullback.of_hasPullback f (r p))
  rw [hp, ← hM] at key
  refine key.symm.trans
    (((M L).mk_eq_one_iff_finrank_cohomology_zero_pos p.asIdeal.ResidueField).trans ?_)
  rw [← finrank_cohomology_congr _ e 0]
  -- Membership in the two preimages unfolds to `1 ≤ h M p`, which is `0 < h M p` on `ℕ`.
  exact Iff.rfl

end Affine

variable {X S : Scheme.{u}} [IsLocallyNoetherian S]

/-- **The triviality locus is closed.** Let `f : X ⟶ S` be a proper flat morphism with
geometrically integral fibres over a locally Noetherian scheme. For a line-bundle class `c` on `X`,
the set of points `s ∈ S` such that `c` is trivial on the fibre `X_s` is closed. -/
theorem isClosed_setOf_pullback_fiberι_eq_one (c : LineBundleClass X) (f : X ⟶ S) [IsProper f]
    [Flat f] [GeometricallyIntegral f] :
    IsClosed {s : S | pullback (f.fiberι s) c = 1} := by
  refine (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top S)).isClosed_iff_coe_preimage
    |>.mpr fun U ↦ ?_
  -- Over the affine open `U ≅ Spec Γ(S, U)`, compare with the affine case through the restriction
  -- of `f` to `f⁻¹ U`, which is the base change of `f` along `Spec Γ(S, U) ≅ U ⊆ S`.
  let e := U.property.isoSpec
  let g : (f ⁻¹ᵁ U.val).toScheme ⟶ Spec (.of Γ(S, U.val)) := f ∣_ U.val ≫ e.hom
  have H : IsPullback (f ⁻¹ᵁ U.val).ι g f (e.inv ≫ U.val.ι) := by
    have H := (isPullback_morphismRestrict f U.val).flip.paste_vert
      (IsPullback.of_vert_isIso (fst := U.val.ι) (snd := e.hom) (f := 𝟙 S)
        (g := e.inv ≫ U.val.ι) ⟨by simp⟩)
    rwa [Category.comp_id] at H
  have : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
  let : (f ⁻¹ᵁ U.val).toScheme.Over (Spec (.of Γ(S, U.val))) := ⟨g⟩
  have : IsProper ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H inferInstance
  have : Flat ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyIntegral ((f ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H inferInstance
  have hA := isClosed_setOf_pullback_fiberι_eq_one_of_affine (R := Γ(S, U.val))
    (pullback (f ⁻¹ᵁ U.val).ι c)
  have hc : IsClosed ((fun x : U.val ↦ e.hom x) ⁻¹' _) := hA.preimage e.hom.continuous
  convert hc using 2
  refine Set.ext fun x ↦ ?_
  -- View `x` as a point of the scheme `U`, on which `e` is defined.
  let y : U.val.toScheme := x
  have key := c.pullback_fiberι_pullback_eq_one_iff f H (e.hom y)
  rw [Scheme.Hom.comp_apply, Scheme.hom_inv_apply] at key
  exact key.symm

end TauCeti.AlgebraicGeometry.LineBundleClass
