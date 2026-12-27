/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Sections with proper closed support on reduced and integral schemes

A function on a reduced scheme `T` is determined by its restriction to a dense open subscheme.
Hence for a closed subset `Z` with dense complement there are no nonzero sections of `𝔾_a` or `𝔾_m`
supported in `Z`, and `H⁰_Z(T, 𝔾_a) = 0` and `H⁰_Z(T, 𝔾_m) = 0`. If `T` is integral, this applies to
every closed subset `Z ≠ T`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Ga_of_dense` and
  `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Gm_of_dense`: the vanishing
  of degree-zero cohomology with supports on a reduced scheme;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Ga` and
  `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Gm`: the case of an integral
  scheme.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (T : Over S) {Z : Closeds T.left}

/-- The case of `Scheme.Opens.ι_appTop_injective_of_dense` for the complement of a closed subset. -/
private lemma overOpensι_left_appTop_injective [IsReduced T.left]
    (hZ : Dense (Z.compl : Set T.left)) :
    Function.Injective (overOpensι T Z.compl).left.appTop := by
  simp only [overOpensι, Over.homMk_left]
  exact Opens.ι_appTop_injective_of_dense _ hZ

/-- On an integral scheme, the complement of a closed subset other than the whole scheme is
dense. -/
private lemma dense_compl_of_ne_top [IsIntegral T.left] (hZ : Z ≠ ⊤) :
    Dense (Z.compl : Set T.left) :=
  Z.compl.isOpen.dense ((Set.ne_univ_iff_exists_notMem _).1 fun h ↦ hZ (Closeds.ext h))

namespace fppfCohomologyWithSupport

/-- On a reduced scheme there are no nonzero sections of `𝔾_a` supported in a closed subset with
dense complement. -/
theorem subsingleton_zero_Ga_of_dense [IsReduced T.left] (hZ : Dense (Z.compl : Set T.left)) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) T Z 0) :=
  subsingleton_zero_of_injective _ _ _ fun _ _ h ↦ by
    rw [fppfSheafLift_Ga_map_apply, fppfSheafLift_Ga_map_apply, EmbeddingLike.apply_eq_iff_eq] at h
    exact (fppfSheafLiftGaObjEquiv S T).symm.injective <| ULift.down_injective <|
      overOpensι_left_appTop_injective T hZ <| ULift.up_injective h

/-- On a reduced scheme there are no nontrivial sections of `𝔾_m` supported in a closed subset with
dense complement. -/
theorem subsingleton_zero_Gm_of_dense [IsReduced T.left] (hZ : Dense (Z.compl : Set T.left)) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) T Z 0) :=
  subsingleton_zero_of_injective _ _ _ fun _ _ h ↦ by
    rw [fppfSheafLift_Gm_map_apply, fppfSheafLift_Gm_map_apply, EmbeddingLike.apply_eq_iff_eq] at h
    exact (fppfSheafLiftGmObjEquiv S T).symm.injective <| ULift.down_injective <|
      Additive.toMul.injective <| Units.map_injective (overOpensι_left_appTop_injective T hZ) <|
        Additive.ofMul.injective <| ULift.up_injective h

/-- On an integral scheme there are no nonzero sections of `𝔾_a` supported in a closed subset other
than the whole scheme. -/
theorem subsingleton_zero_Ga [IsIntegral T.left] (hZ : Z ≠ ⊤) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) T Z 0) :=
  subsingleton_zero_Ga_of_dense T (dense_compl_of_ne_top T hZ)

/-- On an integral scheme there are no nontrivial sections of `𝔾_m` supported in a closed subset
other than the whole scheme. -/
theorem subsingleton_zero_Gm [IsIntegral T.left] (hZ : Z ≠ ⊤) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) T Z 0) :=
  subsingleton_zero_Gm_of_dense T (dense_compl_of_ne_top T hZ)

end fppfCohomologyWithSupport

end AlgebraicGeometry.Scheme
