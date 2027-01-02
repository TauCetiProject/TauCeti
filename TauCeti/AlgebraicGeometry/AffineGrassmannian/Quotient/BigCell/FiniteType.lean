/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
import TauCeti.Algebra.AlgebraicGroup.Representation.InvariantEquations
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.ClosedSubgroup
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.GeneralLinear
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.Product

/-!
# The big cell is open for flat groups of finite type over a Dedekind domain

Let `G` be a flat affine group of finite type over a Dedekind domain `k`, for instance over a field
or over `ℤ`. This file proves that the big cell of the loop Grassmannian `Gr_G`, the image of the
injective map `L⁻⁻G ⟶ Gr_G`, is an open subfunctor. Neither smoothness nor reductivity of `G` is
needed. It follows that the orbit map `x L⁻⁻G x⁻¹ ⟶ Gr_G`, `g ↦ g • [x]`, is an open immersion for
every loop `x` over `k`. For `x = t^λ`, where `λ` is a cocharacter of `G`, this is the chart of
`Gr_G` around the point `t^λ`.

For a closed subgroup `G` of `GL_n` the big cell of `Gr_G` need not be the preimage of the big cell
of `Gr_{GL_n}`, see
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.ClosedSubgroup`. But `G` is also a
closed subgroup of some `GL_n × GL_m` that is cut out by functions that are invariant under right
translation by `G`, by
`exists_bialgHom_coordinateHopfAlgebra_tensorProduct_surjective_forall_mem_span_rightInvariants`.
For this embedding the big cell of `Gr_G` is the preimage of the big cell of `Gr_{GL_n × GL_m}`. So
there are two representations of `G` such that a point of `Gr_G` lies in the big cell exactly when
the two lattices that it defines are complementary to `(t⁻¹R[t⁻¹])ⁿ` and `(t⁻¹R[t⁻¹])ᵐ`. These
conditions are open.

## Main results

* `CommHopfAlgCat.exists_loopGrassmannianBigCell_eq_inf_preimage`: the big cell of `Gr_G` is the
  intersection of the preimages of the big cells for `GL_n` and `GL_m` under two representations.
* `TauCeti.HopfAlgebra.isOpenSubfunctor_loopGrassmannianBigCell_of_finiteType`: the big cell is
  open.
* `TauCeti.HopfAlgebra.isOpenImmersion_loopGrassmannianBigCellMapAt_of_finiteType`: the orbit map of
  `x L⁻⁻G x⁻¹` at the point `[x]` is an open immersion.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3,
  Lemma 2.3.5.
* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §4.1.7, for the chart at `t^λ`.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.HopfAlgebra TauCeti.FunctorOfPoints
open scoped TensorProduct LaurentSeries

universe u

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace CommHopfAlgCat

variable {k : Type u} [CommRing k] [IsDedekindDomain k] (H : CommHopfAlgCat.{u} k) [Module.Flat k H]
  [Algebra.FiniteType k H]

/-- **The big cell in terms of two representations.** A flat affine group `G` of finite type over a
Dedekind domain has homomorphisms `f` to some `GL_n` and `g` to some `GL_m` such that a point of
`Gr_G` lies in the big cell exactly when its images in `Gr_{GL_n}` and `Gr_{GL_m}` do. -/
theorem exists_loopGrassmannianBigCell_eq_inf_preimage :
    ∃ (n m : ℕ) (f : GeneralLinear.coordinateHopfAlgebra k n ⟶ H)
      (g : GeneralLinear.coordinateHopfAlgebra k m ⟶ H),
      loopGrassmannianBigCell k H =
        (loopGrassmannianBigCell k (GeneralLinear.coordinateHopfAlgebra k n)).preimage
            f.loopGrassmannianMap.hom ⊓
          (loopGrassmannianBigCell k (GeneralLinear.coordinateHopfAlgebra k m)).preimage
            g.loopGrassmannianMap.hom := by
  obtain ⟨n, m, Φ, hΦ, h⟩ :=
    exists_bialgHom_coordinateHopfAlgebra_tensorProduct_surjective_forall_mem_span_rightInvariants
      (k := k) (K := H)
  refine ⟨n, m, includeLeft _ _ ≫ ofHom Φ, includeRight _ _ ≫ ofHom Φ, ?_⟩
  rw [Hom.loopGrassmannianBigCell_eq_preimage (ofHom Φ) hΦ h, loopGrassmannianBigCell_tensorProduct,
    Subfunctor.preimage_inf, ← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp,
    Hom.loopGrassmannianMap_comp, Hom.loopGrassmannianMap_comp,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]

end CommHopfAlgCat

namespace TauCeti.HopfAlgebra

variable (k : Type u) [CommRing k] [IsDedekindDomain k] (H : Type u) [CommRing H]
  [_root_.HopfAlgebra k H] [Module.Flat k H] [Algebra.FiniteType k H]

/-- **The big cell of the loop Grassmannian is open** for every flat affine group of finite type
over a Dedekind domain. -/
theorem isOpenSubfunctor_loopGrassmannianBigCell_of_finiteType :
    IsOpenSubfunctor (loopGrassmannianBigCell k H) := by
  obtain ⟨n, m, f, g, h⟩ :=
    CommHopfAlgCat.exists_loopGrassmannianBigCell_eq_inf_preimage (.of k H)
  rw [h]
  exact ((AffineGrassmannian.isOpenSubfunctor_loopGrassmannianBigCell_generalLinear k n).preimage
    _).inf ((AffineGrassmannian.isOpenSubfunctor_loopGrassmannianBigCell_generalLinear k m).preimage
      _)

variable {k H}

/-- **The chart at `[x]`** for a flat affine group `G` of finite type over a Dedekind domain `k`:
the orbit map `x L⁻⁻G x⁻¹ ⟶ Gr_G`, `g ↦ g • [x]`, is an open immersion, for every loop `x` of `G`
over `k`. For `x = t^λ` this is the chart of the loop Grassmannian around the point `t^λ`. -/
theorem isOpenImmersion_loopGrassmannianBigCellMapAt_of_finiteType (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    IsOpenImmersion (loopGrassmannianBigCellMapAt x) :=
  isOpenImmersion_loopGrassmannianBigCellMapAt x
    (isOpenSubfunctor_loopGrassmannianBigCell_of_finiteType k H)

end TauCeti.HopfAlgebra
