/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected
import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.BaseStalk

/-!
# Local constancy of the degree in a family of curves

Let `R` be a Noetherian ring and `X` a proper smooth scheme of relative dimension one over
`Spec R`, a family of curves. For a prime `p` of `R`, write `X_p = X ×_R κ(p)` for the fibre and
`L_p` for the pullback to it of a line bundle `L` on `X`. Then the degree
`p ↦ deg_{κ(p)} L_p = χ(X_p, L_p) - χ(X_p, 𝒪_{X_p})` is a locally constant function on `Spec R`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`).

Both `L` and `𝒪_X` are flat over `R`, since `X` is, and they have finitely generated cohomology
because `X` is proper. Their restrictions to the fibres, which are curves, have no cohomology in
degrees at least two, so the fibrewise Euler characteristics are locally constant
(`TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`), and so is their difference.
The fibres need not be connected or have rational points.

This is the Noetherian case of the local constancy of the degree on the fibres of a family of
curves over an arbitrary base, through which the relative Picard functor splits into pieces of
fixed degree.

## References

* S. Kleiman, *The Picard scheme*, arXiv:math/0504020, proof of Theorem 4.8.
* D. Mumford, *Abelian Varieties*, §5, Corollary (b).
* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]

/-- **The degree is locally constant in a family of curves.** For a proper smooth curve `X` over
a Noetherian ring `R` and a line-bundle class `a` on `X`, the degree of the restriction of `a` to
the fibre `X ×_R κ(p)` is a locally constant function of `p ∈ Spec R`. -/
theorem isLocallyConstant_eulerDegree_fiber (a : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (Limits.terminal.from X) := by
    rw [← Limits.terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  -- A line bundle on `X` is flat over `R` and has finitely generated cohomology, and its
  -- restrictions to the fibres, which are curves, have no cohomology in degrees `≥ 2`.
  have key (L : InvertibleSheaf X) : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField _
        ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj L.obj) 2 :=
    isLocallyConstant_eulerCharBelow_fiber L.obj
      (fun x ↦ Module.Flat.trans R (X.presheaf.stalk x) _)
      (Scheme.Modules.finite_cohomology_of_isProper R L.obj) 2 fun p m hm ↦ by
        let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
        have : IsProper
            (Limits.pullback (X ↘ Spec (.of R)) ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
          inferInstanceAs (IsProper (Limits.pullback.snd (X ↘ Spec (.of R)) ξ))
        have : SmoothOfRelativeDimension 1
            (Limits.pullback (X ↘ Spec (.of R)) ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
          inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd (X ↘ Spec (.of R)) ξ))
        exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth p.asIdeal.ResidueField
          _ m hm
  obtain ⟨L, rfl⟩ := mk_surjective a
  convert (key L).sub (key (InvertibleSheaf.trivial X)) using 1
  funext p
  rw [Pi.sub_apply, eulerDegree_eq_eulerCharBelow_sub, ← pullback_one (Limits.pullback.fst _ _),
    ← mk_trivial, pullback_mk, pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]

end TauCeti.AlgebraicGeometry.LineBundleClass
