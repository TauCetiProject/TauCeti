/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The genus and the Euler characteristic of the structure sheaf

For a scheme `X` over a field `k` with finite-dimensional `H¹(X, 𝒪_X)`, the genus is
`g = dim_k H¹(X, 𝒪_X)`. For a smooth proper curve this is the usual genus.

The constant term `1` of that formula is `dim_k H⁰(X, 𝒪_X)`. This file proves that it is `1` on
an integral scheme that is universally closed (for instance proper) over `k` and has a `k`-rational
point: the global functions are then the constants (`appTop_bijective_of_section`). Consequently
the Euler characteristic of the structure sheaf is `χ(𝒪_X) = 1 - g`.

As in `TauCeti.AlgebraicGeometry.LineBundle.Degree`, the structure sheaf is written as the trivial
line bundle `(InvertibleSheaf.trivial X).obj`, and Euler characteristics are the degree-`2`
truncations `Scheme.Modules.eulerCharBelow k X M 2 = dim H⁰(X, M) - dim H¹(X, M)`. These are the
Euler characteristics of a curve once cohomology above degree one is known to vanish. This file
requires finite-dimensionality of `H¹(X, 𝒪_X)` when defining the genus; proving that finiteness for
proper schemes is a separate prerequisite.

## Main declarations

* `AlgebraicGeometry.Scheme.genus k X`, the genus `dim_k H¹(X, 𝒪_X)` of a scheme, and its
  defining formula `AlgebraicGeometry.Scheme.genus_def`;
* `TauCeti.AlgebraicGeometry.genus_eq_of_isIso`: the genus is invariant under isomorphisms over
  `k`;
* `TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_iff_bijective`:
  `dim_k H⁰(X, 𝒪_X) = 1` exactly when all global functions are constants, and its consequence
  `TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_of_surjective` for nonempty
  schemes;
* `TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`:
  `χ(𝒪_X) = 1 - g` when all global functions are constants;
* `TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus`: for an integral scheme
  universally closed over `k` with a `k`-rational point, `χ(𝒪_X) = 1 - g`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.5.3 (the arithmetic genus).
* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, §3.
-/

public section

open AlgebraicGeometry CategoryTheory
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k]

/-- The genus `dim_k H¹(X, 𝒪_X)` of a scheme `X` over a field `k`, assuming this cohomology
group is finite-dimensional. The finite-dimensionality instance `_fd` does not occur in the value
— it guards the definition, so that `finrank` is never read as a genus `0` coming from its junk
value on an infinite-dimensional space. -/
def _root_.AlgebraicGeometry.Scheme.genus (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [_fd : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    ℕ :=
  finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)

/-- The genus is the dimension of the first cohomology of the structure sheaf. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.genus_def (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    X.genus k = finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  Scheme.genus.eq_def k X

/-- **The genus is invariant under isomorphisms over the base field.** No properness is needed:
an isomorphism over `k` identifies the cohomology of the structure sheaves as `k`-vector spaces,
so finite-dimensionality of `H¹` transports from `X₁` to `X₂`. -/
theorem genus_eq_of_isIso {X₁ X₂ : Scheme.{u}} [X₁.Over (Spec (.of k))] [X₂.Over (Spec (.of k))]
    (f : X₁ ⟶ X₂) [IsIso f] [f.IsOver (Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X₁).obj 1)] :
    letI : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X₂).obj 1) :=
      (f.cohomologyTrivialBaseLinearEquivOfIsIso k 1).finiteDimensional
    X₁.genus k = X₂.genus k := by
  rw [Scheme.genus_def, Scheme.genus_def]
  exact f.finrank_cohomology_trivial_of_isIso k 1

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- `H⁰(X, 𝒪_X)` has dimension one over the field `k` exactly when every global function on `X`
is a constant: the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem finrank_cohomology_zero_trivial_eq_one_iff_bijective :
    finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 ↔
      Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X) := by
  -- Pass from the trivial line bundle to the structure sheaf `𝒪_X`, from `H⁰` to global
  -- sections, and from those sections to the ring of global functions as a `k`-algebra.
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Module k Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule k X M
  let _ : Algebra k Γ(X, ⊤) :=
    ((X.baseRingToStructurePresheaf k).app (Opposite.op ⊤)).hom.toAlgebra
  rw [InvertibleSheaf.trivial_obj, Scheme.Modules.finrank_cohomology_congr (X := X) k
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) 0,
    Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k M,
    (Scheme.Modules.structureSheafSectionsBaseLinearEquiv k X).finrank_eq,
    Algebra.finrank_eq_one_iff_bijective_algebraMap, RingHom.algebraMap_toAlgebra,
    Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom]

/-- If every global function on a nonempty scheme over a field is constant, then
`H⁰(X, 𝒪_X)` has dimension one over the field. -/
theorem finrank_cohomology_zero_trivial_eq_one_of_surjective [Nonempty X]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) :
    finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  (finrank_cohomology_zero_trivial_eq_one_iff_bijective k).mpr
    ⟨(Scheme.Modules.baseRingToGlobalSections k X).injective, hφ⟩

/-- **The Euler characteristic of the structure sheaf.** On a nonempty scheme over a field `k` all
of whose global functions are constants, `χ(𝒪_X) = 1 - g`, where `χ` is the degree-`2` truncation
`dim H⁰ - dim H¹` and `g` is the genus. -/
theorem eulerCharBelow_trivial_eq_one_sub_genus_of_surjective [Nonempty X]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - X.genus k := by
  rw [Scheme.Modules.eulerCharBelow_two, finrank_cohomology_zero_trivial_eq_one_of_surjective k hφ,
    Scheme.genus_def, Nat.cast_one]

/-- On an integral scheme universally closed over a field `k` with a `k`-rational point,
`χ(𝒪_X) = 1 - g`: the global functions are the constants
(`eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`). -/
theorem eulerCharBelow_trivial_eq_one_sub_genus [IsIntegral X]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    [UniversallyClosed (X ↘ Spec (.of k))]
    {s : Spec (.of k) ⟶ X}
    (hs : s ≫ X ↘ Spec (.of k) = 𝟙 (Spec (.of k))) :
    Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - X.genus k :=
  have : Nonempty X := ⟨s (Classical.arbitrary (Spec (.of k)))⟩
  eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k (by
    rw [funext (Scheme.Modules.baseRingToGlobalSections_apply k X)]
    exact (appTop_bijective_of_section hs).2.comp
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)

end

end AlgebraicGeometry

end TauCeti
