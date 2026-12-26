/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support

/-!
# Sections with proper closed support on integral schemes

A function on an integral scheme `T` is determined by its restriction to a nonempty open subscheme.
Hence for a closed subset `Z ≠ T` there are no nonzero sections of `𝔾_a` or `𝔾_m` supported in `Z`,
and `H⁰_Z(T, 𝔾_a) = 0` and `H⁰_Z(T, 𝔾_m) = 0`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Ga` and
  `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.subsingleton_zero_Gm`: the vanishing of
  degree-zero cohomology with supports.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (T : Over S) [IsIntegral T.left] {Z : Closeds T.left}

/-- The case of `Scheme.Opens.appTop_ι_injective` for the complement of a closed subset `Z ≠ T`. -/
private lemma appTop_overOpensι_injective (hZ : Z ≠ ⊤) :
    Function.Injective (overOpensι T Z.compl).left.appTop := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun h ↦ hZ (Closeds.ext h)
  have : Nonempty Z.compl := ⟨⟨x, hx⟩⟩
  simp only [overOpensι, Over.homMk_left]
  exact Opens.appTop_ι_injective _

namespace fppfCohomologyWithSupport

/-- On an integral scheme there are no nonzero sections of `𝔾_a` supported in a closed subset other
than the whole scheme. -/
theorem subsingleton_zero_Ga (hZ : Z ≠ ⊤) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) T Z 0) :=
  subsingleton_zero_of_injective _ _ _ fun _ _ h ↦
    -- a section of the lift of `𝔾_a` is a lifted function, and restriction acts on the function
    ULift.down_injective (appTop_overOpensι_injective T hZ (congrArg ULift.down h))

/-- On an integral scheme there are no nontrivial sections of `𝔾_m` supported in a closed subset
other than the whole scheme. -/
theorem subsingleton_zero_Gm (hZ : Z ≠ ⊤) :
    Subsingleton (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) T Z 0) :=
  subsingleton_zero_of_injective _ _ _ fun _ _ h ↦ by
    rw [fppfSheafLift_Gm_map_apply, fppfSheafLift_Gm_map_apply, EmbeddingLike.apply_eq_iff_eq] at h
    exact (fppfSheafLiftGmObjEquiv S T).symm.injective <| ULift.down_injective <|
      Additive.toMul.injective <| Units.map_injective (appTop_overOpensι_injective T hZ) <|
        Additive.ofMul.injective <| ULift.up_injective h

end fppfCohomologyWithSupport

end AlgebraicGeometry.Scheme
