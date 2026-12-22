/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Flat
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.JacobsonRadical

/-!
# Extending a trivialization from a closed subscheme and the closed fibres

Let `X` be proper and flat over a Noetherian ring `R`, and `V(K)` a closed subscheme of `X` flat
over `R`. Suppose that on every closed fibre of `X` the functions are constant, the ideal `K` has
no first cohomology, and `V(K)` is nonempty. Then a line bundle on `X` that is trivial on `V(K)`
and on every closed fibre is trivial
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_forall_fiber`).

Indeed `H¹(X, L ⊗ K)` vanishes, because it vanishes on the closed fibres, where `L` is trivial. So
the trivializing section over `V(K)` lifts to a section `s` of `L` over `X`. On a closed fibre, `s`
is a constant multiple of a trivializing section, nonzero at a point of `V(K)`, so it vanishes
nowhere. The nonvanishing locus of `s` is therefore an open set containing the closed fibres, hence
all of `X`.

No deformation argument over the infinitesimal neighbourhoods of a closed point is used. For
`V(K)` the union of two faces of a family of products, this is the local step in the theorem of the
cube.

## References

* [The Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4) (the theorem of the
  cube).
* D. Mumford, *Abelian Varieties*, §10.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- If the ideal of a closed subscheme flat over `R` has no first cohomology on the closed fibres,
where `L` is trivial, then `H¹(X, L ⊗ K) = 0`. -/
private theorem subsingleton_cohomology_one_tensor_sheaf {R : Type u} [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] (K : X.IdealSheafData) [Flat (K.subschemeι ≫ X ↘ Spec (.of R))]
    (L : InvertibleSheaf X)
    (hL : ∀ (m : Ideal R) [m.IsMaximal], LineBundleClass.pullback
      (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))) (.mk L) = 1)
    (hvan : ∀ (m : Ideal R) [m.IsMaximal], Subsingleton (Cohomology
      ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))))).obj K.sheaf) 1)) :
    Subsingleton (Cohomology (L.obj ⊗ K.sheaf) 1) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have : (L.obj ⊗ K.sheaf).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian _).isFinitePresentation
  refine subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber (R := R) _
    (K.flat_stalk_tensor_sheaf L.obj) (finite_cohomology_of_isProper R _) fun m _ ↦ ?_
  let p := Limits.pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.1
    ((LineBundleClass.pullback_mk _ _).symm.trans (hL m))
  rw [InvertibleSheaf.pullback_obj_obj] at e
  exact (Scheme.Modules.subsingleton_cohomology_congr
    ((Functor.Monoidal.μIso (Scheme.Modules.pullback p) L.obj K.sheaf).symm ≪≫
      (e ▷ᵢ _ ≪≫ λ_ _)) 1).2 (hvan m)

/-- **A line bundle trivial on a closed subscheme and on the closed fibres is trivial**, if the
ideal of the closed subscheme has no first cohomology on the closed fibres. Here `X` is proper and
flat over a Noetherian ring `R`, the closed subscheme `V(K)` is flat over `R` and meets every
closed fibre, and the global functions on every closed fibre form a field. -/
theorem mk_eq_one_of_forall_fiber {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [Flat (X ↘ Spec (.of R))] (K : X.IdealSheafData) [Flat (K.subschemeι ≫ X ↘ Spec (.of R))]
    (L : InvertibleSheaf X)
    (hK : LineBundleClass.pullback K.subschemeι (.mk L) = 1)
    (hL : ∀ (m : Ideal R) [m.IsMaximal], LineBundleClass.pullback
      (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))) (.mk L) = 1)
    (hvan : ∀ (m : Ideal R) [m.IsMaximal], Subsingleton (Cohomology
      ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))))).obj K.sheaf) 1))
    (hΓ : ∀ (m : Ideal R) [m.IsMaximal], IsField Γ(Limits.pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))), ⊤))
    (hne : ∀ (m : Ideal R) [m.IsMaximal], ∃ y, Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))) y ∈ K.support) :
    LineBundleClass.mk L = 1 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have hH : Subsingleton (Cohomology (((toFiniteLocallyFree X).obj L).obj ⊗ K.sheaf) 1) :=
    subsingleton_cohomology_one_tensor_sheaf K L hL hvan
  rw [LineBundleClass.pullback_mk,
    InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top] at hK
  obtain ⟨t, ht⟩ : ∃ t : Γ((Scheme.Modules.pullback K.subschemeι).obj L.obj, ⊤),
      ((Scheme.Modules.pullback K.subschemeι).obj L.obj).nonvanishingLocus t = ⊤ := hK
  obtain ⟨s, rfl⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) hH t
  replace ht : K.subschemeι ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊤ :=
    (K.subschemeι.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) s).symm.trans ht
  refine LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s
    (eq_top_of_forall_isMaximal_pullback_fst_mem _ (X ↘ Spec (.of R)).isClosedMap _
      fun m _ y ↦ ?_).ge
  let p := Limits.pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))
  obtain ⟨z, hz⟩ := hne m
  have hzs : p z ∈ L.obj.nonvanishingLocus s := by
    rw [← SetLike.mem_coe, ← K.range_subschemeι] at hz
    obtain ⟨w, hw⟩ := hz
    exact hw ▸ ht.ge (Set.mem_univ w)
  have hpL : LineBundleClass.mk ((InvertibleSheaf.pullback p).obj L) = 1 :=
    (LineBundleClass.pullback_mk _ _).symm.trans (hL m)
  -- On the fibre, `L` is trivial and the functions are constants, so `s` vanishes nowhere there.
  have key : ∀ (M : (Limits.pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField)))).Modules)
      [SheafOfModules.isInvertible _ M] (_ : ((InvertibleSheaf.pullback p).obj L).obj = M)
      (t : Γ(M, ⊤)), M.nonvanishingLocus t = ⊥ ∨ M.nonvanishingLocus t = ⊤ := by
    rintro M _ rfl t
    exact InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one (hΓ m) hpL t
  have := key _ (InvertibleSheaf.pullback_obj_obj p L)
    (p.pullbackSectionsLE L.obj ⊤ ⊤ p.preimage_top.ge s)
  rw [p.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) s] at this
  obtain h | h := this
  · exact absurd (h.le hzs) (by simp)
  · exact h.ge (Set.mem_univ y)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
