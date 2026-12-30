/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius

/-!
# Nonvanishing loci on perfect schemes

Let `X` be a perfect scheme over `𝔽_p`. The absolute Frobenius `F` of `X` is an isomorphism and
`(F^n)^* L ≅ L^{⊗ p ^ n}` for every line bundle `L`. So the sections of `L^{⊗ p ^ n}` are `p ^ n`-th
powers of sections of `L`, and `L` has a section with the same nonvanishing locus as any given
section of `L^{⊗ p ^ n}`
(`InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect`).
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open LineBundleClass

variable {X : Scheme.{u}}

/-- **Frobenius roots of sections on a perfect scheme.** Let `X` be a perfect scheme over `𝔽_p`, let
`L` be a line bundle on `X`, and let `N` be a line bundle isomorphic to `L^{⊗ p ^ n}`. For every
section of `N` over an open `U` there is a section of `L` over `U` with the same nonvanishing locus.
For the converse see `exists_nonvanishingLocus_eq_of_mk_eq_pow`. -/
theorem exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect {p : ℕ} [Fact p.Prime] [IsPerfect X p]
    {L N : InvertibleSheaf X} {n : ℕ} (h : mk N = mk L ^ p ^ n) {U : X.Opens} (t : Γ(N.obj, U)) :
    ∃ s : Γ(L.obj, U), L.obj.nonvanishingLocus s = N.obj.nonvanishingLocus t := by
  -- `L` is the pullback of `N` along the inverse of `F^n`, which is the identity on points.
  let F := X.iterateFrobenius p IsPerfect.natCast_eq_zero n
  have hF (V : X.Opens) : inv F ⁻¹ᵁ V = V := by
    have hV : F ⁻¹ᵁ V = V := Opens.ext <| Set.ext fun x ↦
      iff_of_eq (congrArg (· ∈ V) (X.iterateFrobenius_apply (p := p) IsPerfect.natCast_eq_zero n x))
    conv_lhs => rw [← hV, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk ((InvertibleSheaf.pullback (inv F)).obj N) = mk L by
    rw [← pullback_mk, h, ← pullback_iterateFrobenius IsPerfect.natCast_eq_zero, pullback_comp,
      IsIso.inv_hom_id, pullback_id])
  rw [InvertibleSheaf.pullback_obj_obj] at e
  refine ⟨e.hom.app U ((inv F).pullbackSectionsLE N.obj U U (hF U).ge t), ?_⟩
  rw [Modules.nonvanishingLocus_hom_app, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hF]
  exact inf_eq_right.mpr (Modules.nonvanishingLocus_le t)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
