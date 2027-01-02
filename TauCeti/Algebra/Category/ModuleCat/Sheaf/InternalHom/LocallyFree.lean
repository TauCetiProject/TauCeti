/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Closed

/-!
# Pullback of internal Hom from a finite locally free sheaf

For any morphism of ringed spaces, the canonical comparison
`f^* 𝓗om(M, N) ⟶ 𝓗om(f^* M, f^* N)` is an isomorphism when `M` is finite locally free.
The dual `𝓗om(M, 𝒪)` forms an exact pairing with `M`, and pullback is strong monoidal, so
`CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing` applies to the canonical map.

Apply `asIso` to the comparison or to any of its components. Taking `N = M` identifies the
pulled-back endomorphism sheaf with the endomorphism sheaf of the pulled-back module, for
example when restricting to a fibre along its inclusion. The comparison respects
the identity and composition by
`CategoryTheory.Functor.ε_comp_map_ihom_id_comp_ihomComparison` and
`CategoryTheory.Functor.μ_comp_map_ihom_comp_comp_ihomComparison`.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace SheafOfModules

universe u

noncomputable section

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (M : SheafOfModules.{u} (ringCatSheaf 𝒪X)) [M.IsLocallyFree] [M.IsFiniteType]

/-- For a finite locally free source, the canonical internal-Hom comparison of pullback along
an arbitrary morphism of ringed spaces is invertible, naturally in the target. -/
instance isIso_pullback_ihomComparison_of_isLocallyFree :
    IsIso ((pullback.{u} φ).ihomComparison M) := by
  have := isIso_dualTensorIhom_of_isLocallyFree (R := 𝒪X) M
  let : ExactPairing ((ihom M).obj (𝟙_ _)) M := TauCeti.exactPairingOfIsIsoDualTensorIhom
  exact (pullback.{u} φ).ihomComparison_isIso_of_exactPairing ((ihom M).obj (𝟙_ _)) M

end

end SheafOfModules
