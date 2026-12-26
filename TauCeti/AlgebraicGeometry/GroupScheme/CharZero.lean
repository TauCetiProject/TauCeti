/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import TauCeti.AlgebraicGeometry.Group.Cartier
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.RingTheory.Etale.Reduced

/-!
# Finite group schemes in characteristic zero

Let `S` be a scheme whose residue fields have characteristic zero. A finite, flat and finitely
presented group scheme over `S` is étale (`TauCeti.GroupScheme.etale_hom_of_charZero`), and so is
every finitely presented isogeny of group schemes over `S`
(`TauCeti.GroupScheme.IsIsogeny.etale_of_charZero`). Neither statement needs commutativity or a
bound on the rank.

Over a field, a finite group scheme is smooth by Cartier's theorem
(`TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero`), so its coordinate algebra is finite and
reduced, which over a perfect field means étale. Over `S` this applies to every fibre, and a flat
and finitely presented morphism with unramified fibres is étale. For an isogeny the group scheme is
the kernel.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 3, Cartier's theorem.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- A finite group scheme over a field of characteristic zero is étale. -/
private theorem etale_hom_of_field {k : Type u} [Field k] [CharZero k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsFinite G.hom] : Etale G.hom := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  have : Smooth G.hom := smooth_of_grpObj_of_charZero G
  have : IsReduced G.left := G.hom.isReduced_of_smooth
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ G.hom.appTop).hom.toAlgebra
  have hf : algebraMap k Γ(G.left, ⊤) = ((Scheme.ΓSpecIso (.of k)).inv ≫ G.hom.appTop).hom := rfl
  exact (G.hom.etale_iff_algebraEtale hf).2
    (algebraEtale_iff_finite_and_isReduced.2 ⟨G.hom.moduleFinite_appTop hf, inferInstance⟩)

variable {S : Scheme.{u}} (hS : ∀ s : S, CharZero (S.residueField s))

include hS

/-- A finite, flat and finitely presented group scheme over a base whose residue fields have
characteristic zero is étale. -/
theorem etale_hom_of_charZero (G : Over S) [GrpObj G] [IsFinite G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] : Etale G.hom := by
  have : FormallyUnramified G.hom := by
    refine .of_formallyUnramified_fiberToSpecResidueField _ fun s ↦ ?_
    have := hS s
    -- the fibre over `s` is the base change of `G` to the residue field, a finite group scheme
    let F := (Over.pullback (S.fromSpecResidueField s)).obj G
    have : IsFinite F.hom := inferInstanceAs (IsFinite (pullback.snd G.hom _))
    let : GrpObj F := (Over.pullback (S.fromSpecResidueField s)).grpObjObj
    have : Etale F.hom := etale_hom_of_field (k := S.residueField s) F
    exact inferInstanceAs (FormallyUnramified F.hom)
  exact Etale.of_formallyUnramified_of_flat _

/-- A finitely presented isogeny of group schemes over a base whose residue fields have
characteristic zero is étale. -/
theorem IsIsogeny.etale_of_charZero {G H : Grp (Over S)} {f : G ⟶ H} (hf : IsIsogeny f)
    [LocallyOfFinitePresentation f.hom.hom.left] : Etale f.hom.hom.left := by
  have := hf.isFinite
  have := hf.flat
  have := hf.surjective
  exact (Grp.etale_iff_etale_kernel f).2 (etale_hom_of_charZero hS (kernel f).X)

end TauCeti.GroupScheme
