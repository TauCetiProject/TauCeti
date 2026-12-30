/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.LineBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Sections
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius

/-!
# Restricting sections of ample line bundles on a perfection to closed subschemes

Let `X` be a scheme over `𝔽_p`, proper over a Noetherian ring, let `L` be an ample line bundle on
its perfection `X^perf`, and let `Z` be a reduced closed subscheme of `X^perf`. Every section of `L`
over `Z` extends to a section over `X^perf`
(`LineBundleClass.IsAmple.surjective_pullbackSections_perfection`).

On `X` itself this is true for high powers of an ample line bundle, by Serre's vanishing theorem
(`LineBundleClass.IsAmple.eventually_surjective_pullbackSections`). On the perfection no power is
needed. The line bundle `L` is pulled back from an ample line bundle `K` on some stage `X` of the
Frobenius tower, and `Z` is the perfection of a closed subscheme `Z₀` of `X`. Let `F` be the
absolute Frobenius of `X`. For all large `m`, a section of `L` over `Z` comes from a section of
`(F^m)^* K ≅ K^{⊗ p ^ m}` over `Z₀`, and for `m` large the latter extends to `X`.

Since `Z` can be any finite set of closed points, the sections of `L` can be prescribed at finitely
many closed points.

Reducedness of `Z` cannot be dropped. Let `X^perf` be the perfection of `ℙ¹` over a perfect field
`k`, with homogeneous coordinates `x` and `y`, let `L` be the pullback of `𝒪(1)`, and let `Z` be
defined by `x ^ 2 = 0` on the open subset `y ≠ 0`. The sections of `L` over `Z` have as a basis over
`k` the `x ^ a * y ^ (1 - a)` for `a ∈ ℤ[1/p]` with `0 ≤ a < 2`, and only those with `a ≤ 1` extend
to `X^perf`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 10, where this is applied to the Schubert varieties in the Witt vector affine
  Grassmannian of `SLₙ`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}

/-- **Sections of ample line bundles on a perfection extend from reduced closed subschemes**
(Bhatt–Scholze 2017, Section 10). Let `X` be a scheme over `𝔽_p`, proper over a Noetherian ring, and
let `L` be an ample line bundle on the perfection of `X`. For every closed immersion `i` from a
reduced scheme `Z` to the perfection, every global section of `i^* L` is the restriction of a global
section of `L`. -/
theorem LineBundleClass.IsAmple.surjective_pullbackSections_perfection
    {L : InvertibleSheaf (X.perfection p hX)} (hL : (LineBundleClass.mk L).IsAmple)
    {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
    {Z : Scheme.{u}} [IsReduced Z] (i : Z ⟶ X.perfection p hX) [IsClosedImmersion i] :
    Function.Surjective (i.pullbackSections L.obj ⊤) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  -- `Z` is the perfection of a closed subscheme of `X`, and `L` is pulled back from a line bundle
  -- `K` on the `n`-th stage, which is ample because some power of it is.
  obtain ⟨Z, j, _, e, rfl⟩ := i.exists_isClosedImmersion_comp_perfection_eq p
  obtain ⟨n, K, ⟨φ⟩⟩ := exists_pullback_fromPerfectionStage_iso L
  have hK : (LineBundleClass.mk K).IsAmple := by
    obtain ⟨m, hm⟩ := isAmple_pullback_fromPerfectionStage_iff.mp
      (show (LineBundleClass.pullback (X.fromPerfectionStage p hX n) (.mk K)).IsAmple by
        rwa [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr
          ⟨(SheafOfModules.isInvertible _).ι.mapIso φ⟩])
    rw [LineBundleClass.pullback_iterateFrobenius] at hm
    exact hm.of_pow (pow_pos (Fact.out : p.Prime).pos m)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (j ≫ f)
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated (j ≫ f)
  have hsurj := j.surjective_pullbackSections_perfection_of_frequently (p := p) (hX := hX)
    K.obj n <| by
      refine (((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually
        (hK.eventually_surjective_pullbackSections f j)).mono fun m hm ↦ ?_).frequently
      have h := hm ((InvertibleSheaf.pullback (X.iterateFrobenius p hX m)).obj K)
        (by rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_iterateFrobenius])
      rwa [InvertibleSheaf.pullback_obj_obj] at h
  refine Scheme.Hom.surjective_pullbackSections_of_comp_eq _ _ ⊤ e.hom rfl ?_
    (e.hom.bijective_pullbackSections_of_le_opensRange _ ⊤ e.hom.opensRange_of_isIso.ge).2
  exact (Scheme.Hom.surjective_pullbackSections_iff_of_iso _ _ _
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ K).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso φ)).mp hsurj

end TauCeti.AlgebraicGeometry
