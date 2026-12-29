/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pullback

/-!
# Relatively ample classes in the kernel of the Mumford correspondence

Let `G` be a group scheme proper over `S`. A class `c` in the kernel of the normalized Mumford
correspondence `mumfordClass G` satisfies `[-1]^*c = c⁻¹ · π^*(e^*c)²`
(`TauCeti.GroupScheme.pullback_zpow_id_of_mem_ker_mumfordClass`), so `c · [-1]^*c` is pulled back
from `S`. If `c` is ample relative to `S`, so is `[-1]^*c`, inversion being an isomorphism, and
hence so is their product. A proper morphism along which some class of the target pulls back to a
relatively ample class is finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_isRelativelyAmple_pullback`). Therefore `G` is finite
over `S` (`TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_ker_mumfordClass`), so a
proper group scheme that is not finite over `S` carries no relatively ample class in the kernel of
the Mumford correspondence.

The same holds for subgroups of the kernel `K(c)` of the Mumford map `φ_c`. If `f : H ⟶ G` is an
affine homomorphism from a proper group scheme `H`, for instance a closed immersion, and `f` lies in
`K(c)(H)`, then `f^*c` lies in the kernel of the Mumford correspondence of `H`; if `c` is relatively
ample, so is `f^*c`, and so `H` is finite over `S`
(`TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel`). This is the step of
Mumford's proof that `K(L)` is finite for ample `L`, so that `φ_L` is an isogeny: a
positive-dimensional abelian subvariety inside `K(L)` would carry the restriction of `L`, which is
ample and algebraically trivial on it.

## Main results

* `TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_ker_mumfordClass`: a proper group
  scheme with a relatively ample class in the kernel of the Mumford correspondence is finite over
  the base.
* `TauCeti.GroupScheme.isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel`: a proper group
  scheme with an affine homomorphism into the kernel `K(c)` of a relatively ample class `c` is
  finite over the base.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1 (`K(L)` is finite for ample `L`), and §8,
  (iv) (`[-1]^*L ≅ L⁻¹` for `L ∈ Pic⁰`).
* J. S. Milne, *Abelian Varieties* (2008), I, Proposition 8.1.
* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG), for the finiteness
  criterion through an ample pullback.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- **Relatively ample classes in the kernel of the Mumford correspondence.** A group scheme `G`
proper over `S` that carries a relatively ample line-bundle class `c` with
`m^*c · π^*e^*c = p₁^*c · p₂^*c` is finite over `S`. Over a field, the trivial class of a
positive-dimensional abelian variety shows that ampleness cannot be dropped. -/
theorem isFinite_hom_of_isRelativelyAmple_of_mem_ker_mumfordClass [IsProper G.hom]
    {c : LineBundleClass G.left} (ha : c.IsRelativelyAmple G.hom) (hc : c ∈ (mumfordClass G).ker) :
    IsFinite G.hom := by
  have hinv := pullback_zpow_id_of_mem_ker_mumfordClass hc (-1)
  rw [zpow_neg_one, ← GrpObj.inv_eq_inv] at hinv
  have : IsIso ι[G].left := (Over.forget S).map_isIso ι[G]
  -- `c · [-1]^*c` is relatively ample, and it is the class `π^*(e^*c)²` pulled back from `S`.
  have hmul := ha.mul (Over.w ι[G] ▸ ha.pullback ι[G].left)
  rw [hinv, zpow_neg_one, mul_inv_cancel_left, ← LineBundleClass.pullback_zpow] at hmul
  exact G.hom.isFinite_of_isRelativelyAmple_pullback hmul

/-- **Subgroups of `K(c)` for a relatively ample class `c` are finite.** Let `f : H ⟶ G` be a
homomorphism of group schemes over `S` whose underlying morphism is affine, for instance a closed
immersion, with `H` proper over `S`. If `f`, as an `H`-point of `G`, lies in the kernel `K(c)(H)` of
the pairing of a relatively ample class `c`, then `H` is finite over `S`. -/
theorem isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel {H : Over S} [GrpObj H]
    [IsProper H.hom] (f : H ⟶ G) [IsMonHom f] [IsAffineHom f.left] {c : LineBundleClass G.left}
    (ha : c.IsRelativelyAmple G.hom) (hf : f ∈ LineBundleClass.pairingKernel c H) :
    IsFinite H.hom := by
  have hid : 𝟙 H ∈ LineBundleClass.pairingKernel (LineBundleClass.pullback f.left c) H :=
    comap_pairingKernel_le_pairingKernel_pullback f c H (by
      rwa [Subgroup.mem_comap, IsMonHom.monoidHom_apply, Category.id_comp])
  rw [mem_pairingKernel_iff_pullback_mumfordClass, id_whiskerRight, Over.id_left,
    LineBundleClass.pullback_id] at hid
  exact isFinite_hom_of_isRelativelyAmple_of_mem_ker_mumfordClass
    (Over.w f ▸ ha.pullback f.left) hid

end TauCeti.GroupScheme
