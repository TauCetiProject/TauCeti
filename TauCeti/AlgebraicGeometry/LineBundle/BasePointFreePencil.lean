/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.InfiniteResidueField
import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Basic
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct.Sections
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Presheaf

/-!
# The base-point-free pencil trick

Let `L` be a line bundle on a scheme `X` with two global sections `s`, `t` that have no common zero,
and let `N` be a sheaf of modules with `H¹(X, N) = 0`. Then every global section of `(N ⊗ L) ⊗ L` is
of the form `x ⊗ s + y ⊗ t` with global sections `x`, `y` of `N ⊗ L`. The proof uses the
Mayer–Vietoris sequence of the cover of `X` by the nonvanishing loci of `s` and `t`, on which
tensoring with `s`, respectively `t`, is bijective; so `N` need not be quasi-coherent.

On a scheme over a local ring with infinite residue field, for instance over an infinite field,
whose underlying topological space is Noetherian of dimension at most one, a globally generated line
bundle `L` has two sections without common zero. Hence the multiplication
`H⁰(X, N ⊗ L) ⊗ H⁰(X, L) ⟶ H⁰(X, (N ⊗ L) ⊗ L)` is surjective when `H¹(X, N) = 0`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.InvertibleSheaf`:

* `exists_tmulRight_add_tmulRight_eq`: the base-point-free pencil trick.
* `IsGloballyGenerated.surjective_sectionsFunctor_μ`: the surjectivity of the multiplication above.

## References

* E. Arbarello, M. Cornalba, P. A. Griffiths, J. Harris, *Geometry of Algebraic Curves*, Volume I,
  Springer, 1985, Chapter III, §3, p. 126: the base-point-free pencil trick on smooth curves.
* D. Mumford, *Varieties defined by quadratic equations*, in: Questions on Algebraic Varieties
  (C.I.M.E., 1969), Cremonese, 1970, §2: Castelnuovo's generalized lemma for projective varieties.
* `exists_mem_nonvanishingLocus_tensorObj_of_notMem`, a private lemma of
  `TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Cohomology`. It takes the section `c` of
  `N` with `t = c ⊗ s` on `U ∩ X_s`, writes `c = a - b` by the vanishing of `H¹(X, N)`, and glues
  the corrected sections `t - a ⊗ s` and `-(b ⊗ s)`. The pencil trick extends this argument: it
  corrects and glues the coefficients of both `s` and `t`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- **The base-point-free pencil trick.** Let `L` be a line bundle on a scheme `X` with global
sections `s`, `t` without common zero, and `N` a sheaf of modules with `H¹(X, N) = 0`. Then every
global section of `(N ⊗ L) ⊗ L` is `x ⊗ s + y ⊗ t` for global sections `x`, `y` of `N ⊗ L`. -/
theorem exists_tmulRight_add_tmulRight_eq (N : X.Modules) [Subsingleton (Cohomology N 1)]
    {s t : Γ(L.obj, ⊤)} (h : L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤)
    (c : Γ((N ⊗ L.obj) ⊗ L.obj, ⊤)) :
    ∃ x y : Γ(N ⊗ L.obj, ⊤), tmulRight (N ⊗ L.obj) s x + tmulRight (N ⊗ L.obj) t y = c := by
  have hcomm (Z : X.Opens) (n : Γ(N, Z)) :
      (tensorWithSection (N ⊗ L.obj) t).app Z ((tensorWithSection N s).app Z n) =
        (tensorWithSection (N ⊗ L.obj) s).app Z ((tensorWithSection N t).app Z n) := by
    simpa only [tensorWithSection_app_apply] using L.tmulRight_tmulRight_comm N _ _ n
  generalize hU : L.obj.nonvanishingLocus s = U at h
  generalize hV : L.obj.nonvanishingLocus t = V at h
  -- On `U` write `c = x₁ ⊗ s` and on `V` write `c = y₂ ⊗ t`.
  obtain ⟨x₁, hx₁⟩ := (bijective_tensorWithSection_app (N ⊗ L.obj) s hU.ge).surjective
    (((N ⊗ L.obj) ⊗ L.obj).presheaf.map (homOfLE le_top).op c)
  obtain ⟨y₂, hy₂⟩ := (bijective_tensorWithSection_app (N ⊗ L.obj) t hV.ge).surjective
    (((N ⊗ L.obj) ⊗ L.obj).presheaf.map (homOfLE le_top).op c)
  -- On `U ∩ V` there is a section `n` of `N` with `x₁ = n ⊗ t` and `y₂ = n ⊗ s`.
  have hUV : U ⊓ V ≤ L.obj.nonvanishingLocus t := inf_le_right.trans hV.ge
  obtain ⟨n, hn⟩ := (bijective_tensorWithSection_app N t hUV).surjective
    ((N ⊗ L.obj).presheaf.map (homOfLE inf_le_left).op x₁)
  have hn' : (tensorWithSection N s).app (U ⊓ V) n =
      (N ⊗ L.obj).presheaf.map (homOfLE inf_le_right).op y₂ := by
    refine (bijective_tensorWithSection_app (N ⊗ L.obj) t hUV).injective ?_
    simp only [hcomm, hn, Hom.naturality_apply, hx₁, hy₂]
    exact ((N ⊗ L.obj) ⊗ L.obj).presheaf.map_map_apply_eq_map_map_apply _ _ _ _ c
  -- As `H¹(X, N) = 0`, the section `n` is a difference of sections over `U` and over `V`.
  obtain ⟨n₁, n₂, hd⟩ := exists_sub_eq_of_subsingleton_cohomology_one N U V h n
  -- The sections `x₁ - n₁ ⊗ t` and `-(n₂ ⊗ t)` glue, and so do `n₁ ⊗ s` and `y₂ + n₂ ⊗ s`.
  obtain ⟨x, ⟨hxU, hxV⟩, -⟩ := (N ⊗ L.obj).isSheaf.existsUnique_gluing_of_sup_eq h
    (x₁ - (tensorWithSection N t).app U n₁) (-(tensorWithSection N t).app V n₂) (by
      simp only [map_sub, map_neg, ← Hom.naturality_apply, ← hn, ← hd]
      abel)
  obtain ⟨y, ⟨hyU, hyV⟩, -⟩ := (N ⊗ L.obj).isSheaf.existsUnique_gluing_of_sup_eq h
    ((tensorWithSection N s).app U n₁) (y₂ + (tensorWithSection N s).app V n₂) (by
      simp only [map_add, map_sub, ← Hom.naturality_apply, ← hn', ← hd]
      abel)
  refine ⟨x, y, ?_⟩
  rw [← tensorWithSection_app_top, ← tensorWithSection_app_top]
  refine TopCat.Sheaf.eq_of_locally_eq₂ ⟨_, ((N ⊗ L.obj) ⊗ L.obj).isSheaf⟩ (homOfLE le_top)
    (homOfLE le_top) h.ge _ _ ?_ ?_
  · simp only [map_add, map_sub, ← Hom.naturality_apply, hxU, hyU, hcomm, hx₁]
    abel
  · simp only [map_add, map_neg, ← Hom.naturality_apply, hxV, hyV, hcomm, hy₂]
    abel

variable {L} in
/-- **Multiplication of sections in dimension at most one.** Let `X` be a scheme over a local
ring `R` with infinite residue field, for instance over an infinite field, whose underlying
topological space is Noetherian of dimension at most one, `L` a globally generated line bundle on
`X` and `N` a sheaf of modules with `H¹(X, N) = 0`. Then the multiplication
`H⁰(X, N ⊗ L) ⊗ H⁰(X, L) ⟶ H⁰(X, (N ⊗ L) ⊗ L)` is surjective. -/
theorem IsGloballyGenerated.surjective_sectionsFunctor_μ (R : Type u) [CommRing R]
    [IsLocalRing R] [Infinite (IsLocalRing.ResidueField R)] [X.Over (Spec (.of R))]
    [NoetherianSpace X] (hL : L.IsGloballyGenerated) (hX : topologicalKrullDim X ≤ 1)
    (N : X.Modules) [Subsingleton (Cohomology N 1)] :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor ⊤) (N ⊗ L.obj) L.obj) := by
  obtain ⟨s, t, hst⟩ := hL.exists_nonvanishingLocus_sup_eq_top R hX
  intro c
  obtain ⟨x, y, rfl⟩ := L.exists_tmulRight_add_tmulRight_eq N hst c
  rw [tmulRight_apply, tmulRight_apply]
  exact ⟨_, map_add _ (x ⊗ₜ s) (y ⊗ₜ t)⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
