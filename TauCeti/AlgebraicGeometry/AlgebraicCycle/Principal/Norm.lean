/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Local
import TauCeti.AlgebraicGeometry.OrderOfVanishing.Norm
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Pushforward of principal cycles and the norm

Let `f : X ⟶ Y` be a proper dominant morphism of integral schemes, with `Y` locally of finite
type over a field `k`, and with `X` and `Y` of the same dimension. Then `K(X)` is a finite
extension of `K(Y)`, and for a nonzero rational function `r` on `X` the pushforward of its
principal cycle along `f`, with residue-degree weights, is the principal cycle of its norm:
`f_* div(r) = div(N_{K(X)/K(Y)}(r))`
(`AlgebraicGeometry.Scheme.Hom.map_height_div_eq_div_norm`; Fulton, *Intersection Theory*,
Proposition 1.4(b)).

Both sides are supported on the points of codimension one of `Y`, and at such a point `y` the
identity is the order of a norm on an affine neighbourhood of `y` over which `f` is finite
(`AlgebraicGeometry.Scheme.Hom.ord_norm_eq_finsum_of_isAffineOpen`); such a neighbourhood exists
since the fibre over `y` is finite (Stacks, Tag 02UP).

This is the identity that makes proper pushforward of cycles compatible with rational equivalence
along generically finite morphisms. For `f` finite and `r = f^* s` pulled back from `Y`, the norm
is `s ^ [K(X) : K(Y)]`, which recovers
`AlgebraicGeometry.Scheme.Hom.map_height_div_functionFieldMap_of_topologicalKrullDim_eq`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), Proposition 1.4(b) and Appendix A.3.
* The Stacks Project, Section 42.20, [Tag 02S0](https://stacks.math.columbia.edu/tag/02S0)
  (rational equivalence and proper pushforward), and
  [Tag 02UP](https://stacks.math.columbia.edu/tag/02UP).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Pushforward of a principal cycle is the principal cycle of the norm** (Fulton, *Intersection
Theory*, Proposition 1.4(b)). Let `f : X ⟶ Y` be a proper dominant morphism of integral schemes of
the same dimension, with `Y` locally of finite type over a field. For a nonzero rational function
`r` on `X`, the pushforward of `div r` with residue-degree weights is
`div (N_{K(X)/K(Y)} r)`. -/
theorem map_height_div_eq_div_norm (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y) (r : X.functionFieldˣ) :
    letI := f.functionFieldMap.hom.toAlgebra
    haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Y ↘ Spec (.of k))
    _root_.AlgebraicGeometry.AlgebraicCycle.map f height height (div r) =
      div (Units.map (Algebra.norm Y.functionField) r) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  let _ : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ Y ↘ Spec (.of k)))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  -- `Y` has finite dimension `n`, the height of its generic point.
  obtain ⟨n, hY⟩ : ∃ n : ℕ, topologicalKrullDim Y = n := by
    rw [← (genericPoint_spec Y).height_eq_topologicalKrullDim,
      height_eq_toNat_trdeg_residueField k]
    exact ⟨_, rfl⟩
  have hX : topologicalKrullDim X = n := hdim.trans hY
  ext y
  simp only [_root_.AlgebraicGeometry.AlgebraicCycle.map_height_apply k,
    AlgebraicCycle.div_apply, Units.coe_map]
  by_cases hy : coheight y = 1
  · -- `f` is finite over an affine open neighbourhood `V` of `y`, on which the order of the norm
    -- at `y` is the sum of the orders over the fibre, weighted by the residue degrees.
    obtain ⟨c, d, hc, hd, hcd⟩ := exists_coheight_height k hY y
    obtain rfl : c = 1 := by exact_mod_cast hc.symm.trans hy
    obtain rfl : n = d + 1 := by omega
    obtain ⟨U, hyU, hU⟩ := exists_isFinite_morphismRestrict_of_height_add_one k f
      (by exact_mod_cast hX) (by exact_mod_cast hY) hd
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hyU U.isOpen
    have : IsFinite (f ∣_ V) := f.isFinite_morphismRestrict_of_le hVU
    have hfV : IsAffineOpen (f ⁻¹ᵁ V) := by
      have : IsAffine V := hV
      exact isAffine_of_isAffineHom (f ∣_ V)
    have hfin := f.finite_app_of_isFinite_morphismRestrict hV
    rw [← appLE_eq_app] at hfin
    exact (f.ord_norm_eq_finsum_of_isAffineOpen hV hfV hfin hyV hy r).symm
  · -- Away from codimension one both sides vanish: a point `x` over `y` with `ord_x r ≠ 0` has
    -- codimension one, and if `[κ(x) : κ(y)]` is finite it has the codimension of `y`.
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x (hx : f x = y) ↦ ?_
    by_contra h
    have hx1 : coheight x = 1 := by
      by_contra hx1
      exact h (by rw [Scheme.ord_eq_zero_of_coheight_neq_one hx1, zero_mul])
    exact hy (by
      rw [← hx, coheight_apply_eq_coheight_of_residueDegree_ne_zero k f hdim
        (by exact_mod_cast right_ne_zero_of_mul h), hx1])

end AlgebraicGeometry.Scheme.Hom
