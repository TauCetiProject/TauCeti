/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Fibrewise equality of group scheme homomorphisms

For two homomorphisms over a scheme `S`, `CategoryTheory.Grp.fiberEqLocus` is the set of points
of `S` where they agree as morphisms of group schemes over the residue field. This set pulls
back along any base change, since extending the residue field is faithfully flat. In particular
one can study the topology of the locus on a splitting cover.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CategoryTheory.Grp

variable {S T : Scheme.{u}} {G H : Grp (Over S)} (φ ψ : G ⟶ H)

/-- The locus in the base where two homomorphisms agree on the entire scheme-theoretic fibre. -/
def fiberEqLocus : Set S :=
  {s | (Over.pullback (S.fromSpecResidueField s)).mapGrp.map φ =
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.map ψ}

@[simp]
theorem mem_fiberEqLocus (s : S) :
    s ∈ fiberEqLocus φ ψ ↔ (Over.pullback (S.fromSpecResidueField s)).mapGrp.map φ =
      (Over.pullback (S.fromSpecResidueField s)).mapGrp.map ψ :=
  Iff.rfl

/-- A homomorphism agrees with itself on every fibre. -/
@[simp]
theorem fiberEqLocus_self : fiberEqLocus φ φ = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- The fibrewise equality locus is symmetric. -/
theorem fiberEqLocus_comm : fiberEqLocus φ ψ = fiberEqLocus ψ φ := by
  ext
  simp only [mem_fiberEqLocus, eq_comm]

/-- The fibrewise equality locus commutes with arbitrary base change. -/
theorem preimage_fiberEqLocus (f : T ⟶ S) :
    f ⁻¹' fiberEqLocus φ ψ =
      fiberEqLocus ((Over.pullback f).mapGrp.map φ) ((Over.pullback f).mapGrp.map ψ) := by
  ext t
  have : Surjective (Spec.map (f.residueFieldMap t)) :=
    ⟨Function.surjective_to_subsingleton _⟩
  let e := Over.mapGrpPullbackCompOfEq _ (f.SpecMap_residueFieldMap_fromSpecResidueField t) ≪≫
    Over.mapGrpPullbackComp (T.fromSpecResidueField t) f
  rw [Set.mem_preimage, mem_fiberEqLocus, mem_fiberEqLocus,
    ← (Over.pullback (Spec.map (f.residueFieldMap t))).mapGrp.map_injective_iff]
  exact Functor.map_eq_map_iff_of_iso e

end CategoryTheory.Grp
