/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-!
# Euler characteristics along an effective Cartier divisor

For an effective Cartier divisor `D = V(I)` on a proper scheme over a field and a line bundle
`L`, the twisted ideal sequence `0 → L ⊗ I → L → i_* (L|D) → 0` computes the Euler
characteristic of `L|D` as the difference between those of `L` and `L ⊗ I`. This holds without
further hypotheses for `AlgebraicGeometry.Scheme.Modules.twistedEulerChar`, which uses the
cohomology in all degrees. If `Hⁿ(D, L|D)` vanishes, the identity holds with the Euler
characteristics on `X` truncated below `n + 1` and the one on `D` truncated below `n`. When `D` is
projective, Grothendieck vanishing gives this for every `n` above the dimension of `D`; for the
structure sheaf of a divisor on a projective scheme of dimension at most `n + 1` this gives
`χ(D, 𝒪_D) = χ(𝒪_X) - χ(𝒪_X(-D))`. Alternatively, vanishing of `Hⁿ(X, L ⊗ I)` allows truncation at
`n`; for `n = 1` this computes `dim H⁰(D, L|D)`.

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

/-- **Euler characteristics along an effective Cartier divisor.** For an effective Cartier divisor
`D = V(I)` on a proper scheme over a field and a line-bundle class `c`, the Euler characteristics
of `c` and of `c(-D)`, with no truncation of the cohomology, differ by that of the restriction of
`c` to `D`. -/
theorem twistedEulerChar_sub_twistedEulerChar_mk_mul [IsProper (X ↘ Spec (.of k))]
    (hI : I.IsEffectiveCartier) (c : LineBundleClass X) :
    twistedEulerChar k (InvertibleSheaf.trivial X).obj c -
        twistedEulerChar k (InvertibleSheaf.trivial X).obj (.mk hI.toInvertibleSheaf * c) =
      twistedEulerChar k (InvertibleSheaf.trivial I.subscheme).obj
        (LineBundleClass.pullback I.subschemeι c) := by
  have : I.sheaf.IsFinitePresentation :=
    hI.toInvertibleSheaf_obj ▸ InvertibleSheaf.isFinitePresentation_obj hI.toInvertibleSheaf
  -- The monoidal unit `𝟙_ X.Modules` is by definition the middle term `SheafOfModules.unit` of the
  -- sequence of `D`.
  have : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    inferInstanceAs (𝟙_ X.Modules).IsFinitePresentation
  have h := twistedEulerChar_eq_add k I.shortExact_toPushforwardSubscheme c
  dsimp only at h
  have h₁ : twistedEulerChar k I.sheaf c =
      twistedEulerChar k (InvertibleSheaf.trivial X).obj (.mk hI.toInvertibleSheaf * c) := by
    rw [← twistedEulerChar_tensor]
    exact twistedEulerChar_congr (eqToIso hI.toInvertibleSheaf_obj.symm ≪≫ (whiskerRightIso
      (InvertibleSheaf.trivialObjIsoUnit X) hI.toInvertibleSheaf.obj ≪≫ λ_ _).symm) c
  have h₂ : twistedEulerChar k (SheafOfModules.unit X.ringCatSheaf) c =
      twistedEulerChar k (InvertibleSheaf.trivial X).obj c :=
    twistedEulerChar_congr (InvertibleSheaf.trivialObjIsoUnit X).symm c
  have h₃ : twistedEulerChar k I.pushforwardSubscheme c =
      twistedEulerChar k (InvertibleSheaf.trivial I.subscheme).obj
        (LineBundleClass.pullback I.subschemeι c) := by
    rw [← I.subschemeι.twistedEulerChar_pushforward k]
    exact twistedEulerChar_congr ((pushforward I.subschemeι).mapIso
      (InvertibleSheaf.trivialObjIsoUnit I.subscheme)).symm c
  rw [← h₁, ← h₂, ← h₃, h, add_sub_cancel_left]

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

/-- **The Euler characteristic of the structure sheaf of a divisor.** For an effective Cartier
divisor `D = V(I)` on a projective scheme over a field of dimension at most `n + 1`, the Euler
characteristic of `𝒪_D` is `χ(𝒪_X) - χ(𝒪_X(-D))`, the ideal class being that of `𝒪_X(-D)`. -/
theorem eulerCharBelow_one_subscheme [X.IsProjectiveOver k] (hI : I.IsEffectiveCartier) {n : ℕ}
    (hdim : topologicalKrullDim X ≤ (n + 1 : ℕ)) :
    LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) (n + 1) =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) (n + 2) -
        LineBundleClass.eulerCharBelow k (LineBundleClass.mk hI.toInvertibleSheaf) (n + 2) := by
  have hC : topologicalKrullDim I.subscheme < (n + 1 : ℕ) :=
    (hI.topologicalKrullDim_subscheme_le (d := n) hdim).trans_lt
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr n.lt_succ_self))
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have h := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hC 1
  rwa [one_mul, LineBundleClass.pullback_one, eq_comm] at h

/-- **Euler characteristics along an effective Cartier divisor, ambient vanishing.** For an
effective Cartier divisor `D = V(I)` on a proper scheme over a field and line bundles `L` and
`M` with `M` in the class of the twist `L(-D) = L ⊗ I`, the Euler characteristics of `L` and `M`
truncated at `n` differ by that of the restriction of `L` to `D`, provided `Hⁿ(X, M)` vanishes.
For `n = 1` this computes `dim H⁰(D, L|_D)` when `H¹(X, L(-D)) = 0`. -/
theorem eulerCharBelow_sub_eulerCharBelow_of_subsingleton [IsProper (X ↘ Spec (.of k))]
    (hI : I.IsEffectiveCartier) {n : ℕ} {L M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * LineBundleClass.mk hI.toInvertibleSheaf)
    (hvan : Subsingleton (Cohomology M.obj n)) :
    LineBundleClass.eulerCharBelow k (LineBundleClass.mk L) n -
        LineBundleClass.eulerCharBelow k (LineBundleClass.mk M) n =
      LineBundleClass.eulerCharBelow k
        (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L)) n := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  obtain ⟨f⟩ :=
    LineBundleClass.mk_eq_mk_iff.mp (hM.trans (LineBundleClass.mk_tensorProduct _ _).symm)
  let e := f ≪≫ InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  have h := I.eulerCharBelow_sub_tensor_sheaf_of_subsingleton k E n
    (fun i _ _ ↦ (finiteDimensional_cohomology_congr k e i).mp
      (finite_cohomology_of_isProper k M.obj i))
    (fun i _ ↦ finite_cohomology_of_isProper k L.obj i)
    ((subsingleton_cohomology_congr e n).mp hvan)
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
    eulerCharBelow_congr k e n]
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  exact h

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
