/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber

/-!
# Finiteness of `K(L)` for a relatively ample line bundle

Let `G` be a proper flat group scheme with geometrically integral fibres over a locally Noetherian
scheme `S`, for instance an abelian scheme, and `c` a line-bundle class on `G`. The points `a` of
`G` with `t_a^*c = c` up to classes from the test scheme are the points of a closed subgroup scheme
`K(c)` (`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernelScheme`). This file proves that
`K(c)` is finite over `S` when `c` is ample relative to `S`
(`TauCeti.GroupScheme.isFinite_pairingKernelScheme_of_isRelativelyAmple`). Over a field this is the
finiteness of `K(L)` for ample `L` in Mumford's §6, which makes the Mumford map `φ_L` of an ample
line bundle on an abelian variety an isogeny onto the dual abelian variety.

The restriction of `c` to `K(c)` is a relatively ample class in the kernel of the Mumford
correspondence of the proper group scheme `K(c)`, and `[-1]^*` inverts such a class up to a class
from the base, so `K(c)` is finite
(`TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel`).

Finiteness of `K(c)` is preserved by base change
(`TauCeti.GroupScheme.isFinite_pairingKernelScheme_pullback_fst`). A finite scheme has finitely many
points above each field-valued point `s : Spec F ⟶ S`, so if `K(c)` is finite, then so is the group
of its points above `s` (`TauCeti.GroupScheme.finite_pairingKernel_of_isFinite`). For relatively
ample `c` this also holds over an arbitrary scheme `S` and without flatness of `G`
(`TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`), as one sees after base change to
`F`, where `G` is automatically flat. For `S` the spectrum of a field `K` this includes the rational
points and the points with values in an algebraic closure of `K`.

## Main results

* `TauCeti.GroupScheme.isFinite_pairingKernelScheme_of_isRelativelyAmple`: for relatively ample `c`
  the closed subgroup scheme `K(c)` is finite over `S`.
* `TauCeti.GroupScheme.isFinite_pairingKernelScheme_pullback_fst`: if `K(c)` is finite over `S`,
  then the same holds after base change to a locally Noetherian scheme.
* `TauCeti.GroupScheme.finite_pairingKernel_of_isFinite`: if `K(c)` is finite over `S`, the group of
  its points above a field-valued point of `S` is finite.
* `TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`: for relatively ample `c`, the
  group of points of `K(c)` above a field-valued point of `S` is finite.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1, and §8, Theorem 1.
* J. S. Milne, *Abelian Varieties* (2008), I, Proposition 8.1 and Proposition 9.1.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left}

/-- **`K(L)` is finite for relatively ample `L`.** For a class `c`, ample relative to `S`, on a
proper flat group scheme `G` with geometrically integral fibres over a locally Noetherian scheme
`S`, such as an abelian scheme, the closed subgroup scheme `K(c)` of `G` is finite over `S`. -/
theorem isFinite_pairingKernelScheme_of_isRelativelyAmple (hc : c.IsRelativelyAmple G.hom) :
    IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom :=
  isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel _ hc
    (pairingKernelScheme_arrow_mem_pairingKernel c)

open scoped CategoryTheory.Obj in
/-- If `K(c)` is finite over `S`, then `K(c')` is finite over `S'`, for the pullback `c'` of `c` to
the base change of `G` along a morphism `S' ⟶ S` from a locally Noetherian scheme. -/
theorem isFinite_pairingKernelScheme_pullback_fst
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom) {S' : Scheme.{u}}
    [IsLocallyNoetherian S'] (s : S' ⟶ S) :
    IsFinite ((pairingKernelScheme (G := (Over.pullback s).obj G)
      (pullback (Limits.pullback.fst G.hom s) c)).val : Grp (Over S')).X.hom := by
  rw [pairingKernelScheme_hom_iff _ @IsFinite] at hc ⊢
  rw [pairingKernelIdeal_pullback_fst]
  have h := (c.pairingKernelIdeal.isPullback_comap_subschemeι (Limits.pullback.fst G.hom s)).flip
  exact MorphismProperty.of_isPullback (h.paste_vert (IsPullback.of_hasPullback G.hom s)) hc

/-- If `K(c)` is finite over `S`, then it has finitely many points above each point `s` of `S` with
values in a field. -/
theorem finite_pairingKernel_of_isFinite
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom) {F : Type u} [Field F]
    (s : Spec (.of F) ⟶ S) : Finite (pairingKernel c (Over.mk s)) := by
  let K : Over S := (c.pairingKernelScheme.val : Grp (Over S)).X
  have : Finite {x : Spec (.of F) ⟶ K.left // x ≫ K.hom = s} := K.hom.finite_comp_eq s
  choose f hf using fun a : pairingKernel c (Over.mk s) ↦
    exists_comp_pairingKernelScheme_arrow_iff.2 a.property
  refine .of_injective (fun a ↦ (⟨(f a).left, Over.w (f a)⟩ :
    {x : Spec (.of F) ⟶ K.left // x ≫ K.hom = s})) fun a b hab ↦ Subtype.ext ?_
  rw [← hf a, ← hf b, Over.OverMorphism.ext (congrArg Subtype.val hab)]

open scoped CategoryTheory.Obj in
omit [IsLocallyNoetherian S] [Flat G.hom] in
/-- **`K(L)` has finitely many points for relatively ample `L`.** For a class `c`, ample relative to
`S`, on a proper group scheme `G` with geometrically integral fibres over a scheme `S`, and a point
`s` of `S` with values in a field `F`, the group of points `a` of `G` above `s` with `t_a^*c = c` is
finite. For `S` the spectrum of an algebraically closed field `F` and `s` the identity, this is the
finiteness of the kernel of the Mumford map `φ_L` on rational points. -/
theorem finite_pairingKernel_of_isRelativelyAmple (hc : c.IsRelativelyAmple G.hom) {F : Type u}
    [Field F] (s : Spec (.of F) ⟶ S) : Finite (pairingKernel c (Over.mk s)) := by
  -- These points are the rational points of `K(c')`, for the pullback `c'` of `c` to the fibre `G'`
  -- of `G` over `s`.
  let G' := (Over.pullback s).obj G
  let c' : LineBundleClass G'.left := pullback (Limits.pullback.fst G.hom s) c
  have : Finite (pairingKernel c' (𝟙_ (Over (Spec (.of F))))) :=
    finite_pairingKernel_of_isFinite G' (isFinite_pairingKernelScheme_of_isRelativelyAmple G'
      (hc.of_isPullback (IsPullback.of_hasPullback G.hom s))) (𝟙 _)
  let e : (Over.map s).obj (𝟙_ (Over (Spec (.of F)))) ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (Category.id_comp _)
  let φ := (Over.mapPullbackAdj s).homEquiv (𝟙_ (Over (Spec (.of F)))) G
  have hφ (a : pairingKernel c (Over.mk s)) : φ (e.hom ≫ a) ∈ pairingKernel c' _ := by
    rw [mem_pairingKernel_pullback_fst_iff, Equiv.symm_apply_apply]
    exact comp_mem_pairingKernel a.property e.hom
  exact .of_injective (fun a ↦ (⟨_, hφ a⟩ : pairingKernel c' _)) fun a b hab ↦
    Subtype.ext ((cancel_epi e.hom).1 (φ.injective (congrArg Subtype.val hab)))

end TauCeti.GroupScheme
