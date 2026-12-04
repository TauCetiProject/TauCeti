/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic

/-!
# Euler characteristics along an effective Cartier divisor

For an effective Cartier divisor `D = V(I)` on a proper scheme over a field and a line bundle
`L`, the twisted ideal sequence `0 → L ⊗ I → L → i_* (L|D) → 0` computes the Euler
characteristic of `L|D` as the difference between those of `L` and `L ⊗ I`. If `Hⁿ(D, L|D)`
vanishes, the identity holds with the Euler characteristics on `X` truncated below `n + 1` and
the one on `D` truncated below `n`. When `D` is projective, Grothendieck vanishing gives this for
every `n` above the dimension of `D`.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU).
* Adapted from QPainleve (Apache-2.0),
  [`IdealSheaf/EulerCharacteristic.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/EulerCharacteristic.lean),
  in particular `eulerCharBelow_eq_add_restriction`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {I : X.IdealSheafData}

/-- On a proper scheme over a field, the Cartier ideal sequence computes the Euler
characteristic of the restricted line bundle once its cohomology vanishes in degree `n`:
`χ_{<n+1}(L) - χ_{<n+1}(L ⊗ I) = χ_{<n}(L|D)`, with truncations below `n + 1` on `X` and below
`n` on `D`. -/
theorem eulerCharBelow_sub_eulerCharBelow_mul_mk_of_subsingleton_cohomology_restriction
    [IsProper (X ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    {n : ℕ} {L : InvertibleSheaf X}
    (hvan : Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj L).obj n)) :
    LineBundleClass.eulerCharBelow k (LineBundleClass.mk L) (n + 1) -
        LineBundleClass.eulerCharBelow k (LineBundleClass.mk L *
          LineBundleClass.mk hI.toInvertibleSheaf) (n + 1) =
      LineBundleClass.eulerCharBelow k
        (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L)) n := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e := InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  have h := I.eulerCharBelow_sub_tensor_sheaf k E n
    (fun i _ _ ↦ (finiteDimensional_cohomology_congr k e i).mp
      (finite_cohomology_of_isProper k (L.tensorProduct hI.toInvertibleSheaf).obj i))
    (fun i _ ↦ finite_cohomology_of_isProper k L.obj i)
    (by simpa only [E, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] using hvan)
  simp only [E, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  simp only [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_congr k e (n + 1)]
  exact h

/-- **Euler characteristics along an effective Cartier divisor.** For an effective Cartier divisor
`D = V(I)` on a proper scheme over a field, with `D` projective, and a line-bundle class `a`, the
Euler characteristics of `a` and of its twist `a(-D) = a ⊗ I` differ by the Euler characteristic
of the restriction of `a` to `D`. The truncation degree `n` on `D` exceeds the dimension of `D`, so
the connecting map out of `Hⁿ(D, a|_D) = 0` cut off by the truncation `n + 1` on `X` is zero; `D`
need not be reduced or irreducible. -/
theorem eulerCharBelow_sub_eulerCharBelow_mul_mk [IsProper (X ↘ Spec (.of k))]
    (hI : I.IsEffectiveCartier) [I.subscheme.IsProjectiveOver k] {n : ℕ}
    (hdim : topologicalKrullDim I.subscheme < n) (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a (n + 1) -
        LineBundleClass.eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) (n + 1) =
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) n := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  exact hI.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_subsingleton_cohomology_restriction k
    (Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k
      ((InvertibleSheaf.pullback I.subschemeι).obj L).obj hdim)

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
