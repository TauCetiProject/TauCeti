/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness

/-!
# Finite étale group schemes

Group objects in `FiniteEtaleScheme S` are the finite étale group schemes over `S`: the inclusion
into `Over S` preserves finite products, so it is a braided monoidal functor for the cartesian
monoidal structures and carries group objects to group schemes over `S`, fully faithfully. A group
scheme over `S` comes from `FiniteEtaleScheme S` exactly when its underlying scheme is finite
étale over `S` (`TauCeti.FiniteEtaleScheme.essImage_mapGrp_ι_iff`).

Base change along `f : T ⟶ S` is monoidal as well. So if it is fully faithful on finite étale
schemes, then finite étale group schemes over `S` are determined by their base changes to `T`.

## Main results

* `TauCeti.FiniteEtaleScheme.essImage_mapGrp_ι_iff`: the group schemes over `S` coming from group
  objects of `FiniteEtaleScheme S` are those whose underlying scheme is finite étale over `S`.
* `TauCeti.FiniteEtaleScheme.nonempty_iso_of_mapGrp_overPullback_iso`: finite étale group schemes
  over `S` with isomorphic base changes to `T` are isomorphic, when base change of finite étale
  schemes to `T` is fully faithful.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

namespace FiniteEtaleScheme

variable (S : Scheme.{u})

/-- The inclusion of finite étale schemes over `S` into `Over S` is monoidal for the cartesian
monoidal structures, as it preserves finite products. -/
noncomputable instance : (finiteEtaleSchemeProperty S).ι.Monoidal :=
  .ofChosenFiniteProducts _

/-- The inclusion of finite étale schemes over `S` into `Over S` is braided. -/
noncomputable instance : (finiteEtaleSchemeProperty S).ι.Braided :=
  .ofChosenFiniteProducts _

variable {S}

/-- **Finite étale group schemes.** A group scheme over `S` is, up to isomorphism, a group object
of finite étale schemes over `S` if and only if its underlying scheme is finite and étale over
`S`. -/
theorem essImage_mapGrp_ι_iff {G : Grp (Over S)} :
    (finiteEtaleSchemeProperty S).ι.mapGrp.essImage G ↔ IsFinite G.X.hom ∧ Etale G.X.hom := by
  rw [Functor.essImage_mapGrp, ← finiteEtaleSchemeProperty_iff]
  exact ⟨fun ⟨X, ⟨e⟩⟩ ↦ (finiteEtaleSchemeProperty S).prop_of_iso e X.property,
    fun h ↦ ⟨⟨G.X, h⟩, ⟨Iso.refl _⟩⟩⟩

/-- Base change of finite étale schemes is monoidal for the cartesian monoidal structures, as it
preserves finite products. -/
noncomputable instance {T : Scheme.{u}} (f : T ⟶ S) : (pullback f).Monoidal :=
  .ofChosenFiniteProducts _

/-- Let `f : T ⟶ S` be a morphism along which pullback of finite étale schemes is fully faithful.
Finite étale group schemes over `S` with isomorphic base changes to `T` are isomorphic. -/
theorem nonempty_iso_of_mapGrp_overPullback_iso {T : Scheme.{u}} {f : T ⟶ S}
    (hf : (pullback f).FullyFaithful) {G H : Grp (Over S)} [IsFinite G.X.hom] [Etale G.X.hom]
    [IsFinite H.X.hom] [Etale H.X.hom]
    (e : (Over.pullback f).mapGrp.obj G ≅ (Over.pullback f).mapGrp.obj H) : Nonempty (G ≅ H) := by
  obtain ⟨G', ⟨eG⟩⟩ := essImage_mapGrp_ι_iff.mpr ⟨‹IsFinite G.X.hom›, ‹Etale G.X.hom›⟩
  obtain ⟨H', ⟨eH⟩⟩ := essImage_mapGrp_ι_iff.mpr ⟨‹IsFinite H.X.hom›, ‹Etale H.X.hom›⟩
  -- Forgetting finiteness and étaleness commutes with base change, also on group objects.
  let c : (pullback f).mapGrp ⋙ (finiteEtaleSchemeProperty T).ι.mapGrp ≅
      (finiteEtaleSchemeProperty S).ι.mapGrp ⋙ (Over.pullback f).mapGrp :=
    Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (eqToIso (pullback_comp_ι f)) ≪≫
      Functor.mapGrpCompIso
  let e' : (pullback f).mapGrp.obj G' ≅ (pullback f).mapGrp.obj H' :=
    (finiteEtaleSchemeProperty T).ι.mapGrp.preimageIso
      (c.app G' ≪≫ (Over.pullback f).mapGrp.mapIso eG ≪≫ e ≪≫
        (Over.pullback f).mapGrp.mapIso eH.symm ≪≫ (c.app H').symm)
  exact ⟨eG.symm ≪≫ (finiteEtaleSchemeProperty S).ι.mapGrp.mapIso
    (hf.mapGrp.preimageIso e') ≪≫ eH⟩

end FiniteEtaleScheme

end TauCeti
