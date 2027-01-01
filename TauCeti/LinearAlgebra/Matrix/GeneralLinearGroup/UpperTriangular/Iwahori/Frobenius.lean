/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.LocalRing.DifferenceEquation

/-!
# Frobenius maps the Iwahori subgroup onto itself

Let `O` be a local ring which is complete for its maximal ideal, and let `φ` be an endomorphism of
`O` which lifts a power of the Frobenius of the perfect residue field and fixes a generator of the
maximal ideal. Then `φ` is surjective, so an endomorphism `σ` of an `O`-algebra `L` which extends
`φ` maps the Iwahori subgroup of `GL_m(L)`, the image of the Iwahori subgroup of `GL_m(O)`, onto
itself.

## Main results

* `TauCeti.map_map_algebraMap_iwahori_of_residue_eq_pow`: the general statement.
* `TauCeti.map_map_algebraMap_iwahori_wittVector`: the case of the fraction field of the Witt
  vectors of a perfect field.
* `TauCeti.map_map_algebraMap_iwahori_breve`: the case of the completion `Breve E` of the maximal
  unramified extension of a nonarchimedean local field `E`.
-/

public section

open IsLocalRing Matrix
open scoped Isocrystal

namespace TauCeti

variable (m : Type*) [Fintype m] [LinearOrder m]

/-- Let `φ` be an endomorphism of a complete local ring `O` which lifts a power of the Frobenius of
the perfect residue field and fixes a generator of the maximal ideal. An endomorphism `σ` of an
`O`-algebra `L` which extends `φ` maps the Iwahori subgroup of `GL_m(L)` onto itself. -/
theorem map_map_algebraMap_iwahori_of_residue_eq_pow {O L : Type*} [CommRing O] [IsLocalRing O]
    [CommRing L] [Algebra O L] {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    [PerfectRing (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
    {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : maximalIdeal O = Ideal.span {π})
    (hφπ : φ π = π) :
    ((iwahori m O).map (GeneralLinearGroup.map (algebraMap O L))).map (GeneralLinearGroup.map σ) =
      (iwahori m O).map (GeneralLinearGroup.map (algebraMap O L)) :=
  map_map_algebraMap_iwahori_of_surjective hσ
    (IsLocalRing.surjective_of_residue_eq_pow hφ hπ hφπ)

/-- The Frobenius of `K(p, k)` maps the Iwahori subgroup of `GL_m(K(p, k))` onto itself. -/
theorem map_map_algebraMap_iwahori_wittVector (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] :
    ((iwahori m (_root_.WittVector p k)).map (GeneralLinearGroup.map
      (algebraMap (_root_.WittVector p k) K(p, k)))).map (GeneralLinearGroup.map φ(p, k)) =
      (iwahori m (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k))) :=
  map_map_algebraMap_iwahori_of_surjective (f := _root_.WittVector.frobenius)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k)
    (_root_.WittVector.frobenius_bijective p k).surjective

open MaxUnramifiedCompletion _root_.ValuativeRel in
/-- The arithmetic Frobenius maps the Iwahori subgroup of `GL_m(Breve E)` onto itself. -/
theorem map_map_algebraMap_iwahori_breve (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] :
    ((iwahori m 𝒪[Breve E]).map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))).map
        (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)) =
      (iwahori m 𝒪[Breve E]).map (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))) :=
  map_map_algebraMap_iwahori_of_surjective
    (f := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) (integerFrobenius E).surjective

end TauCeti
