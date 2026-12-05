/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Pulling factor sets back along a group homomorphism

Let `f : G' →* G` be a homomorphism and let `M` carry actions of `G` and `G'` with
`g' • m = f g' • m`. A factor set `α` of `G` with values in `M` pulls back to the factor set
`(g'₁, g'₂) ↦ α (f g'₁, f g'₂)` of `G'` (`TauCeti.FactorSet.comap`). On cohomology classes this is
Mathlib's map `groupCohomology.map f φ 2 : H²(G, M) → H²(G', M)`, for the identity of `M` read as
the morphism of representations `φ = TauCeti.FactorSet.comapRepHom f hf` from the restriction
along `f` of the `G`-module `M` to the `G'`-module `M`
(`TauCeti.FactorSet.cohomologyClass_comap`).

## Main definitions

* `TauCeti.FactorSet.comap α f hf`: the pullback of a factor set along `f`.
* `TauCeti.FactorSet.comapRepHom f hf`: the identity of `M` as a morphism of `G'`-representations.

## Main results

* `TauCeti.FactorSet.cohomologyClass_comap`: **the class of the pullback is the image of the class
  under `groupCohomology.map f (comapRepHom f hf) 2`.**
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti

namespace FactorSet

variable {G G' M : Type} [Group G] [Group G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- **The pullback of a factor set along a homomorphism** `f : G' →* G` compatible with the
actions on `M`: the factor set `(g'₁, g'₂) ↦ α (f g'₁, f g'₂)` of `G'`. -/
def comap (α : FactorSet G M) : FactorSet G' M where
  toFun p := α (f p.1, f p.2)
  isMulCocycle₂' g h j := by
    simpa only [map_mul, hf] using α.isMulCocycle₂ (f g) (f h) (f j)
  map_one_one' := by simp

@[simp]
theorem comap_apply (α : FactorSet G M) (p : G' × G') :
    α.comap f hf p = α (f p.1, f p.2) :=
  (rfl)

/-- The identity of `M`, as a morphism from the restriction along `f` of the `G`-module `M` to the
`G'`-module `M`. -/
noncomputable def comapRepHom :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G' M).ρ)
    ⟨LinearMap.id, fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (hf g x.toMul).symm⟩

@[simp]
theorem comapRepHom_hom_apply (x : Additive M) : (comapRepHom f hf).hom x = x :=
  (rfl)

/-- **Naturality of the class of a factor set**: the class of the pullback of `α` along `f` is the
image of the class of `α` under the map `H²(G, M) → H²(G', M)` induced by `f`. -/
theorem cohomologyClass_comap (α : FactorSet G M) :
    (α.comap f hf).cohomologyClass =
      groupCohomology.map f (comapRepHom f hf) 2 α.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, H2π_comp_map_apply]
  congr 1
  ext p
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, coe_toCocycles₂, coe_toCocycles₂]
  exact (comapRepHom_hom_apply f hf _).symm

end FactorSet

end TauCeti
