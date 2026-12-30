/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.FiniteSet
import TauCeti.AlgebraicGeometry.Morphisms.Affine.QuasiAffine

/-!
# Sections of ample line bundles on perfect schemes

Let `X` be a perfect scheme over `𝔽_p`. The absolute Frobenius `F` of `X` is an isomorphism and
`(F^n)^* L ≅ L^{⊗ p ^ n}` for every line bundle `L`. So the sections of `L^{⊗ p ^ n}` are `p ^ n`-th
powers of sections of `L`, and `L` has a section with the same nonvanishing locus as any given
section of `L^{⊗ p ^ n}`.

If `L` is ample, this makes powers of `L` superfluous. On a general scheme the nonvanishing loci of
the sections of all positive powers of `L` form a basis of the topology. On a perfect scheme the
sections of `L` itself suffice
(`LineBundleClass.IsAmple.isBasis_nonvanishingLocus_of_isPerfect`). In particular `L` is globally
generated (`LineBundleClass.IsAmple.isGloballyGenerated_of_isPerfect`).

There are therefore many sections. If `X` lies over a field `k`, then `Γ(X, L)` is
finite-dimensional over `k` only if `X` is finite over `k`
(`LineBundleClass.IsAmple.finiteDimensional_sections_iff_of_isPerfect`). In particular it is
infinite-dimensional if `X` has positive dimension
(`LineBundleClass.IsAmple.not_finiteDimensional_sections_of_isPerfect`), for example if `X` is the
perfection of a projective variety of positive dimension. The analogous statement for schemes of
finite type fails: `Γ(ℙ¹, 𝒪(1))` has dimension two. On the perfection of `ℙ¹` the sections of the
pullback of `𝒪(1)` are spanned by the monomials `x ^ a * y ^ (1 - a)`, for the `a ∈ ℤ[1/p]` with
`0 ≤ a ≤ 1`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.6 and Section 10.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **Frobenius roots of sections on a perfect scheme.** Let `X` be a perfect scheme over `𝔽_p`, let
`L` be a line bundle on `X`, and let `N` be a line bundle isomorphic to `L^{⊗ p ^ n}`. For every
section of `N` over an open `U` there is a section of `L` over `U` with the same nonvanishing locus.
For the converse see `exists_nonvanishingLocus_eq_of_mk_eq_pow`. -/
theorem exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect {p : ℕ} [Fact p.Prime] [IsPerfect X p]
    {L N : InvertibleSheaf X} {n : ℕ} (h : mk N = mk L ^ p ^ n) {U : X.Opens} (t : Γ(N.obj, U)) :
    ∃ s : Γ(L.obj, U), L.obj.nonvanishingLocus s = N.obj.nonvanishingLocus t := by
  -- `L` is the pullback of `N` along the inverse `G` of `F^n`, which is the identity on points.
  let F := X.iterateFrobenius p IsPerfect.natCast_eq_zero n
  have hG (V : X.Opens) : inv F ⁻¹ᵁ V = V := Opens.ext <| Set.ext fun x ↦ by
    have hx : inv F x = x := by
      conv_lhs => rw [← X.iterateFrobenius_apply (p := p) IsPerfect.natCast_eq_zero n x]
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id, Scheme.Hom.id_base, TopCat.id_app]
    exact iff_of_eq (congrArg (· ∈ V) hx)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk ((InvertibleSheaf.pullback (inv F)).obj N) = mk L by
    rw [← pullback_mk, h, ← pullback_iterateFrobenius IsPerfect.natCast_eq_zero, pullback_comp,
      IsIso.inv_hom_id, pullback_id])
  rw [InvertibleSheaf.pullback_obj_obj] at e
  refine ⟨e.hom.app U ((inv F).pullbackSectionsLE N.obj U U (hG U).ge t), ?_⟩
  rw [Modules.nonvanishingLocus_hom_app, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hG]
  exact inf_eq_right.mpr (Modules.nonvanishingLocus_le t)

/-- **The sections of an ample line bundle on a perfect scheme separate points from closed
subsets.** Let `L` be ample on a perfect scheme and let `x` be a point of an open `U`. Then `L`
itself, and not only some power of it, has a global section with affine nonvanishing locus which
contains `x` and is contained in `U`. -/
theorem IsAmple.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect (p : ℕ) [Fact p.Prime]
    [IsPerfect X p] {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) {x : X}
    {U : X.Opens} (hx : x ∈ U) :
    ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧ L.obj.nonvanishingLocus s ≤ U ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (Fact.out : p.Prime).one_lt).eventually
      (hL.eventually_exists_isAffineOpen_nonvanishingLocus_le hx)).exists
  obtain ⟨N, hN⟩ := mk_surjective (LineBundleClass.mk L ^ p ^ n)
  obtain ⟨t, ht⟩ := hn N hN
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect hN t
  exact ⟨s, hs ▸ ht⟩

/-- For an ample line bundle `L` on a perfect scheme, the nonvanishing loci of the global sections
of `L` form a basis of the topology. -/
theorem IsAmple.isBasis_nonvanishingLocus_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) :
    Opens.IsBasis (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.nonvanishingLocus s) :=
  Opens.isBasis_iff_nbhd.mpr fun hx ↦
    have ⟨s, hxs, hs, _⟩ := hL.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect p hx
    ⟨_, ⟨s, rfl⟩, hxs, hs⟩

/-- **Ample line bundles on perfect schemes are globally generated.** -/
theorem IsAmple.isGloballyGenerated_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    {a : LineBundleClass X} (ha : a.IsAmple) : a.IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact isGloballyGenerated_mk_iff.mpr <| InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦
    (ha.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect p (Opens.mem_top x)).imp
      fun _ hs ↦ hs.1

section Field

variable (k : Type u) [Field k]

/-- **Finite-dimensional spaces of sections on perfect schemes.** Let `L` be an ample line bundle on
a perfect scheme `X` over a field `k`. The space of global sections of `L` is finite-dimensional
over `k` exactly when `X` is finite over `k`. -/
theorem IsAmple.finiteDimensional_sections_iff_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    [X.Over (Spec (.of k))] {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) :
    FiniteDimensional k Γ(L.obj, ⊤) ↔ IsFinite (X ↘ Spec (.of k)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · -- `X` has finitely many points, so some section `s` of `L` vanishes nowhere. Hence `𝒪_X` is
    -- ample, and multiplication by `s` embeds the global functions on `X` in the sections of `L`.
    have hbasis := hL.isBasis_nonvanishingLocus_of_isPerfect p
    have := L.finite_of_isBasis_nonvanishingLocus k hbasis
    obtain ⟨s, hs⟩ := L.exists_nonvanishingLocus_eq_top_of_isBasis_nonvanishingLocus hbasis
    have : X.IsQuasiAffine := isAmple_one_iff.mp
      ((InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top L).mpr ⟨s, hs⟩ ▸ hL)
    let _ : Algebra k Γ(X, ⊤) := (Modules.baseRingToGlobalSections k X).toAlgebra
    have : IsScalarTower k Γ(X, ⊤) Γ(L.obj, ⊤) :=
      .of_algebraMap_smul fun r t ↦ (Modules.base_smul_globalSections k X L.obj r t).symm
    have hfin : Module.Finite k Γ(X, ⊤) :=
      .of_injective ((LinearMap.toSpanSingleton Γ(X, ⊤) Γ(L.obj, ⊤) s).restrictScalars k)
        (Modules.injective_smul_of_le_nonvanishingLocus hs.ge)
    have hfin' : (CommRingCat.ofHom (Modules.baseRingToGlobalSections k X)).hom.Finite := hfin
    rw [Modules.ofHom_baseRingToGlobalSections] at hfin'
    have : IsArtinianRing Γ(Spec (.of k), ⊤) :=
      (ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.isArtinianRing
    exact .of_isQuasiAffine_of_finite_appTop _ <|
      (RingHom.finite_respectsIso.cancel_left_isIso _ _).mp hfin'
  · have := Scheme.Modules.finite_cohomology_of_isProper k L.obj 0
    exact .equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X L.obj)

/-- **An ample line bundle on a perfect scheme of positive dimension has infinitely many
independent sections** (Bhatt–Scholze 2017, Section 10). Let `X` be a perfect scheme of positive
dimension over a field `k`. The space of global sections of an ample line bundle on `X` has infinite
dimension over `k`. -/
theorem IsAmple.not_finiteDimensional_sections_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    [X.Over (Spec (.of k))] (hX : 0 < topologicalKrullDim X) {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple) : ¬ FiniteDimensional k Γ(L.obj, ⊤) := fun h ↦ by
  have := (hL.finiteDimensional_sections_iff_of_isPerfect k p).mp h
  have := L.finite_of_isBasis_nonvanishingLocus k (hL.isBasis_nonvanishingLocus_of_isPerfect p)
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  exact (topologicalKrullDim_zero_of_discreteTopology X).not_gt hX

end Field

end TauCeti.AlgebraicGeometry.LineBundleClass
