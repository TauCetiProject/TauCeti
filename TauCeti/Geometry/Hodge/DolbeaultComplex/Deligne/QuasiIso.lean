/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Complexification
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.MappingCocone

/-!
# Quasi-isomorphisms of Deligne complexes

A morphism `f : A → B` of real Dolbeault complexes which is a real filtered quasi-isomorphism in
twist `p` — a quasi-isomorphism on the twisted real parts `A_ℝ(p) → B_ℝ(p)` and on the Hodge
filtration steps `FᵖA → FᵖB` — induces quasi-isomorphisms of Deligne cones and of Deligne
complexes. On the complexes `A → B` it is then a quasi-isomorphism too, since `A ≅ A_ℝ(p) ⊞ A_ℝ(p)`
naturally (`TauCeti.Hodge.DolbeaultComplex.Hom.quasiIso_totalMap_iff`); and whether it is a
quasi-isomorphism on the twisted real parts does not depend on the twist
(`TauCeti.Hodge.DolbeaultComplex.Hom.quasiIso_twistMap_iff`).

The Deligne cone is the mapping cocone of the Deligne arrow `A_ℝ(p) ⊞ FᵖA ⟶ A`, naturally in `f`,
so the map of Deligne cones is the shifted map of mapping cones of a commutative square whose
vertical maps are quasi-isomorphisms; such a map is a quasi-isomorphism by the five lemma
(`CochainComplex.mappingCone.quasiIso_map`). The Deligne complex `D(A, p)` is homotopy equivalent
to the Deligne cone, naturally in `f`, which transfers the conclusion to the map of Deligne
complexes.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.quasiIso_deligneConeMap`: the induced map of Deligne cones is a
  quasi-isomorphism.
* `TauCeti.Hodge.DolbeaultComplex.quasiIso_deligneMap`: the induced map of Deligne complexes is a
  quasi-isomorphism.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definition 5.9 and Proposition 5.12.
-/

public section

open CategoryTheory Limits
open CochainComplex (mappingCone)

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  {X : DolbeaultComplex 𝒜}
  {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ}

/-- A morphism of real Dolbeault complexes which is a quasi-isomorphism on the twisted real parts
`A_ℝ(p)` and on the Hodge filtration steps `FᵖA` induces a quasi-isomorphism of Deligne cones. -/
instance quasiIso_deligneConeMap (f : Hom X Y) (p : ℤ) [QuasiIso (f.twistMap p)]
    [QuasiIso (f.hodgeFiltrationMap p)] : QuasiIso (deligneConeMap f p) := by
  have := (f.quasiIso_totalMap_iff p).2 inferInstance
  exact (quasiIso_iff_of_arrow_mk_iso _
    ((mappingCone.map _ _ (biprod.map (f.twistMap p) (f.hodgeFiltrationMap p)) f.totalMap
      (f.deligneArrow_comp_totalMap p))⟦(-1 : ℤ)⟧')
    (Arrow.isoMk (X.deligneConeIsoMappingCocone p) (Y.deligneConeIsoMappingCocone p)
      (deligneConeMap_comp_deligneConeIsoMappingCocone_hom f p).symm)).2 inferInstance

/-- **The Deligne complex is invariant under real filtered quasi-isomorphisms.** A morphism of real
Dolbeault complexes which is a quasi-isomorphism on the twisted real parts `A_ℝ(p)` and on the
Hodge filtration steps `FᵖA` induces a quasi-isomorphism `D(A, p) ⟶ D(B, p)` of Deligne
complexes. -/
instance quasiIso_deligneMap [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    (f : Hom X Y) (p : ℤ) [QuasiIso (f.twistMap p)] [QuasiIso (f.hodgeFiltrationMap p)] :
    QuasiIso (deligneMap f p) := by
  rw [← quasiIso_iff_comp_right _ (Y.deligneHomotopyEquivCone p).hom,
    deligneHomotopyEquivCone_hom, deligneMap_comp_deligneToCone, ← deligneHomotopyEquivCone_hom]
  infer_instance

end DolbeaultComplex

end TauCeti.Hodge
