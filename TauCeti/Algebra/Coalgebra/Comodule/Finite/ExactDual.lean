/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
import TauCeti.LinearAlgebra.Exact

/-!
# The dual of a short exact sequence of comodules

Let `H` be a Hopf algebra over a commutative Noetherian ring `R` which is flat as a module. The
transposes of a short exact sequence of finitely generated `H`-comodules whose underlying modules
are projective form a short exact sequence of the dual comodules.

## Main result

* `TauCeti.FGComoduleCat.shortExact_dual`: the dual of a short exact sequence.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.2.7.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommRing R] [IsNoetherianRing R] [Semiring H] [HopfAlgebra R H]
  [Module.Flat R H]

/-- **The dual of a short exact sequence** `0 → X₁ → X₂ → X₃ → 0` of finitely generated comodules
which are projective over `R` is the short exact sequence `0 → X₃* → X₂* → X₁* → 0` of the
transposes. -/
theorem shortExact_dual {S : ShortComplex (FGComoduleCat.{u, v, w} R H)} (hS : S.ShortExact)
    [Module.Projective R S.X₁] [Module.Projective R S.X₂] [Module.Projective R S.X₃] :
    ∃ w : (ofHom S.g.hom.dualMap : dual R H S.X₃ ⟶ dual R H S.X₂) ≫
        (ofHom S.f.hom.dualMap : dual R H S.X₂ ⟶ dual R H S.X₁) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨hg, hgf, hf⟩ := LinearMap.shortExact_dualMap_iff
    (f := S.f.hom.toLinearMap) (g := S.g.hom.toLinearMap).mpr ((shortExact_iff S).mp hS)
  rw [← Comodule.Hom.dualMap_toLinearMap, ← Comodule.Hom.dualMap_toLinearMap] at hgf
  rw [← Comodule.Hom.dualMap_toLinearMap] at hg hf
  -- The linear map underlying `ofHom h` is that of `h`, by definition.
  exact ⟨hom_ext_toLinearMap hgf.linearMap_comp_eq_zero, (shortExact_iff _).mpr ⟨hg, hgf, hf⟩⟩

end TauCeti.FGComoduleCat
