/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Preadditive
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Flat

/-!
# Exactness of the module associated with a comodule

Let `H` be a commutative Hopf algebra over `R`, `s : S ⟶ Spec R` a scheme over `Spec R` and `P` a
torsor under the base change of `Spec H` to `S` for a topology bounded by fpqc. The additive functor
`TauCeti.GroupScheme.associatedCoefficient` sends `H`-comodules to `QuasicoherentSheaf S`.
All exactness, finite limit, small colimit and homology results below concern the composite
`associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S` with values in `S.Modules`.

For any short complex of comodules, test exactness or short exactness of the associated modules
by applying tilde to the underlying `R`-modules and pulling back along `s`. The composite preserves
small colimits. If `S` is flat over `Spec R`, for instance if `R` is a field, exactness on
underlying `R`-modules suffices. For the trivial group over `ℤ`, pullback to `Spec 𝔽₂` destroys
middle exactness in `0 → ℤ →[2] ℤ` and injectivity in `ℤ →[2] ℤ → ℤ/2`.
If `H` is flat over `R`, comodules form an abelian category in which homology is
computed on underlying modules, and the composite preserves homology if `S` is flat.

## Main results

* `TauCeti.GroupScheme.exact_map_associatedCoefficient_comp_toModules_iff` and
  `TauCeti.GroupScheme.shortExact_map_associatedCoefficient_comp_toModules_iff`
  give the two criteria on `S`.
* `TauCeti.GroupScheme.exact_map_associatedCoefficient_comp_toModules` and
  `TauCeti.GroupScheme.shortExact_map_associatedCoefficient_comp_toModules`
  transfer exactness and short exactness from underlying modules when `s` is flat.
* `TauCeti.GroupScheme.shortExact_map_associatedCoefficient_comp_toModules_of_flat_X₃`
  transfers short exactness of underlying modules with flat last term over every `S`.
* `TauCeti.GroupScheme.shortExact_map_associatedCoefficient_comp_toModules_of_splitting`
  gives short exactness over every `S` when the sequence splits over `R`.
* `TauCeti.GroupScheme.preservesColimits_associatedCoefficient_comp_toModules` and
  `TauCeti.GroupScheme.preservesFiniteLimits_associatedCoefficient_comp_toModules`
  give preservation of all small colimits in general and left exactness when both `S` and `H`
  are flat over `R`.
  Together they give an instance of `CategoryTheory.Functor.PreservesHomology`.

For a bundled fpqc torsor, `TauCeti.GroupScheme.HopfTorsor.shortExact_map_bundle` and its
variants state these results for the functor `TauCeti.GroupScheme.HopfTorsor.bundle`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, Proposition 5.11(a),
  for exactness of the associated sheaf on a quotient `G/H` with `G` and `H` flat.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pseudofunctor
open TauCeti.GroupScheme TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)}

namespace GroupScheme

variable {J : GrothendieckTopology Scheme.{u}} {P : Over S} [ModObj (hopfSpecOver H s).X P]
  (h : (J.over S).IsTorsor (hopfSpecOver H s) P) (hJ : J ≤ Scheme.fpqcTopology)

/-- Associating a quasi-coherent sheaf to a comodule is additive. -/
instance additive_associatedCoefficient : (associatedCoefficient h hJ).Additive :=
  -- `associatedCoefficient` is this composite by definition.
  inferInstanceAs (ComoduleCat.qcohRepresentationOver H s ⋙ associatedModule h hJ).Additive

/-- **Exactness of associated modules.** A sequence of comodules gives an exact sequence of
associated modules in `S.Modules` if and only if applying tilde to the underlying modules and
pulling back along `s` gives an exact sequence. -/
theorem exact_map_associatedCoefficient_comp_toModules_iff
    (K : ShortComplex (ComoduleCat.{u, u, u} R H)) :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).Exact ↔
      (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
        Scheme.Modules.pullback s)).Exact := by
  -- The coefficient functor is the composite with association by definition.
  refine (exact_map_associatedModule_comp_toModules_iff h hJ
    (K.map (ComoduleCat.qcohRepresentationOver H s))).trans ?_
  rw [← ShortComplex.map_comp]
  exact ShortComplex.exact_iff_of_iso (K.mapNatIso
    (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s))

/-- A sequence of comodules gives a short exact sequence of associated modules on `S` if and only if
applying tilde to the underlying modules and pulling back along `s` gives a short exact sequence. -/
theorem shortExact_map_associatedCoefficient_comp_toModules_iff
    (K : ShortComplex (ComoduleCat.{u, u, u} R H)) :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).ShortExact ↔
      (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
        Scheme.Modules.pullback s)).ShortExact := by
  -- The coefficient functor is the composite with association by definition.
  refine (shortExact_map_associatedModule_comp_toModules_iff h hJ
    (K.map (ComoduleCat.qcohRepresentationOver H s))).trans ?_
  rw [← ShortComplex.map_comp]
  exact ShortComplex.shortExact_iff_of_iso (K.mapNatIso
    (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s))

/-- A short exact sequence of underlying modules with flat last term gives a short exact sequence
of associated modules over every `S`. -/
theorem shortExact_map_associatedCoefficient_comp_toModules_of_flat_X₃
    {K : ShortComplex (ComoduleCat.{u, u, u} R H)}
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R))).ShortExact)
    [Module.Flat R K.X₃] :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).ShortExact := by
  apply (shortExact_map_associatedCoefficient_comp_toModules_iff h hJ K).2
  rw [ShortComplex.map_comp]
  have : Module.Flat R (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R))).X₃ := by
    rw [ShortComplex.map_X₃]
    -- Forgetting to semimodules and applying the inverse module equivalence
    -- both keep the carrier and the scalar action by definition.
    exact ‹Module.Flat R K.X₃›
  exact s.shortExact_map_tilde_comp_pullback_of_flat_X₃ hK

/-- A sequence of comodules that splits as a sequence of `R`-modules gives a short exact sequence of
associated modules, for every `S`. -/
theorem shortExact_map_associatedCoefficient_comp_toModules_of_splitting
    {K : ShortComplex (ComoduleCat.{u, u, u} R H)}
    (σ : (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R))).Splitting) :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).ShortExact := by
  apply (shortExact_map_associatedCoefficient_comp_toModules_iff h hJ K).2
  rw [ShortComplex.map_comp]
  exact (σ.map (tilde.functor (.of R) ⋙ Scheme.Modules.pullback s)).shortExact

/-- The composite of `associatedCoefficient h hJ` with `QuasicoherentSheaf.toModules S` preserves
small colimits. -/
instance preservesColimits_associatedCoefficient_comp_toModules :
    PreservesColimits (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S) where
  preservesColimitsOfShape {I} _ := by
    have := (ComoduleCat.cofreeAdjunction.{u, u, u} R H).leftAdjoint_preservesColimits
    have := (tilde.adjunction (R := .of R)).leftAdjoint_preservesColimits
    have := preservesColimitsOfShape_of_natIso (J := I)
      (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s).symm
    -- The coefficient functor is the composite with association by definition.
    exact preservesColimitsOfShape_comp_associatedModule_comp_toModules h hJ
      (ComoduleCat.qcohRepresentationOver H s) I

section Flat

variable [Flat s]

/-- If `S` is flat over `Spec R`, exactness in `ModuleCat R` gives exactness of the
associated modules. -/
theorem exact_map_associatedCoefficient_comp_toModules
    {K : ShortComplex (ComoduleCat.{u, u, u} R H)}
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R))).Exact) :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).Exact := by
  apply (exact_map_associatedCoefficient_comp_toModules_iff h hJ K).2
  rw [ShortComplex.map_comp]
  exact hK.map (tilde.functor (.of R) ⋙ Scheme.Modules.pullback s)

/-- If `S` is flat over `Spec R`, short exactness in `ModuleCat R` gives short exactness of
the associated modules. -/
theorem shortExact_map_associatedCoefficient_comp_toModules
    {K : ShortComplex (ComoduleCat.{u, u, u} R H)}
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R))).ShortExact) :
    (K.map (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S)).ShortExact := by
  apply (shortExact_map_associatedCoefficient_comp_toModules_iff h hJ K).2
  rw [ShortComplex.map_comp]
  exact hK.map_of_exact (tilde.functor (.of R) ⋙ Scheme.Modules.pullback s)

variable [Module.Flat R H]

/-- If `S` and `H` are flat over `R`, the composite of `associatedCoefficient h hJ` with
`QuasicoherentSheaf.toModules S` preserves finite limits. -/
instance preservesFiniteLimits_associatedCoefficient_comp_toModules :
    PreservesFiniteLimits (associatedCoefficient h hJ ⋙ QuasicoherentSheaf.toModules S) := by
  have := preservesFiniteLimits_of_natIso
    (ComoduleCat.qcohRepresentationOverCompForgetCompToModulesIso H s).symm
  -- The coefficient functor is the composite with association by definition.
  exact preservesFiniteLimits_comp_associatedModule_comp_toModules h hJ
    (ComoduleCat.qcohRepresentationOver H s)

end Flat

end GroupScheme

end TauCeti
