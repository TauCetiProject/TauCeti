/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.RingTheory.CohenMacaulay.FiniteType

/-!
# Cohen–Macaulay points of schemes locally of finite type over a field

Let `X` be a scheme locally of finite type over a field `k`. Every nonempty open subset of `X`
contains a nonempty open subscheme that is Cohen–Macaulay
(`AlgebraicGeometry.Scheme.Hom.exists_opens_le_isCohenMacaulay`). On an affine open
`Spec A` this is `Algebra.FiniteType.exists_isCohenMacaulay_localization_away`: `A` is
Cohen–Macaulay after inverting a non-nilpotent element, by Noether normalization and generic
freeness. Since `X` is a Jacobson space, the closed points of `X` at which the local ring is
Cohen–Macaulay are dense in `X`
(`AlgebraicGeometry.Scheme.Hom.dense_setOf_isClosed_singleton_isCohenMacaulay_stalk`).

Applied to the fibre `X_y` of a morphism `f : X ⟶ Y` locally of finite type, a scheme locally of
finite type over the residue field `κ(y)`, this gives a closed point of every nonempty fibre at
which the local ring of the fibre is Cohen–Macaulay
(`AlgebraicGeometry.Scheme.Hom.exists_isClosed_singleton_isCohenMacaulay_stalk_fiber`). For `f`
flat and locally of finite presentation these are points at which `f` is Cohen–Macaulay, and
Stacks, Lemma 37.23.6 (0571) slices `X` at such a point to a flat, locally finitely presented
and locally quasi-finite `Y`-scheme `Z ⟶ X` whose image meets the fibre `X_y`. This is the input
needed to refine an fppf covering by one with locally quasi-finite members (Stacks,
Lemma 37.23.7 (0572)), which completes the refinement of fppf coverings, étale locally on the
base, by finite locally free surjections of
`AlgebraicGeometry.Scheme.exists_etaleCover_isFinite_flat_surjective` (Stacks, Lemma 37.48.1
(0DET)), used to compare étale and fppf cohomology (Stacks, Lemma 59.100.5 (0F0H)).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_opens_le_isCohenMacaulay`: every nonempty open of a
  scheme locally of finite type over a field contains a nonempty Cohen–Macaulay open subscheme.
* `AlgebraicGeometry.Scheme.Hom.dense_setOf_isClosed_singleton_isCohenMacaulay_stalk`: the closed
  points with Cohen–Macaulay local ring are dense.
* `AlgebraicGeometry.Scheme.Hom.exists_isClosed_singleton_isCohenMacaulay_stalk_fiber`: every
  nonempty fibre of a morphism locally of finite type has a closed point with Cohen–Macaulay
  local ring.

## References

* [Stacks Project, Lemma 10.130.5](https://stacks.math.columbia.edu/tag/00RI)
* [Stacks Project, Lemma 37.22.8](https://stacks.math.columbia.edu/tag/045U)
* [Stacks Project, Lemma 37.23.6](https://stacks.math.columbia.edu/tag/0571)
* [Stacks Project, Lemma 37.23.7](https://stacks.math.columbia.edu/tag/0572)
-/

public section

universe u

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **Schemes locally of finite type over a field are generically Cohen–Macaulay.** Let
`f : X ⟶ Spec k` be locally of finite type over a field `k`. Every nonempty open `V` of `X`
contains a nonempty open `U` that is a Cohen–Macaulay scheme: inside an affine open
`Spec A ⊆ V`, the basic open `D(a)` on which `A` is Cohen–Macaulay
(`Algebra.FiniteType.exists_isCohenMacaulay_localization_away`). Stacks, Lemma 10.130.5 (00RI),
over a field. -/
theorem exists_opens_le_isCohenMacaulay (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {V : X.Opens} (hV : (V : Set X).Nonempty) :
    ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ (U : Scheme).IsCohenMacaulay := by
  obtain ⟨x, hx⟩ := hV
  obtain ⟨R, g, _, ⟨y, -⟩, hgV⟩ := X.exists_affine_mem_range_and_range_subset hx
  have : Nontrivial R := PrimeSpectrum.nontrivial y
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ f := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  obtain ⟨a, ha, hCM⟩ := Algebra.FiniteType.exists_isCohenMacaulay_localization_away k (A := R)
  -- `D(a) = Spec A[1/a]` is nonempty, as `a` is not nilpotent, and Cohen–Macaulay.
  have : Nontrivial (Localization.Away a) :=
    (IsLocalization.toLocalizationMap (.powers a) _).nontrivial fun h ↦
      ha ((Submonoid.mem_powers_iff _ _).mp h)
  have := IsOpenImmersion.of_isLocalization a (S := Localization.Away a)
  let i := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) ≫ g
  have : (Spec (.of (Localization.Away a))).IsCohenMacaulay := (isCohenMacaulay_Spec_iff _).mpr hCM
  obtain ⟨w⟩ : Nonempty (Spec (.of (Localization.Away a))) := inferInstance
  refine ⟨i.opensRange, ?_, ⟨i w, w, rfl⟩, .of_isOpenImmersion i.isoOpensRange.inv⟩
  rw [← SetLike.coe_subset_coe, Scheme.Hom.coe_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans hgV

/-- **Cohen–Macaulay closed points are dense.** In a scheme `X` locally of finite type over a
field, the closed points at which the local ring `𝒪_{X,x}` is Cohen–Macaulay are dense: every
nonempty open contains a nonempty Cohen–Macaulay open subscheme
(`AlgebraicGeometry.Scheme.Hom.exists_opens_le_isCohenMacaulay`), which contains a closed
point of `X` as `X` is a Jacobson space. -/
theorem dense_setOf_isClosed_singleton_isCohenMacaulay_stalk (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    Dense {x : X | IsClosed ({x} : Set X) ∧
      Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)} := by
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  obtain ⟨U, hUV, hU, _⟩ := f.exists_opens_le_isCohenMacaulay (V := ⟨V, hV⟩) hVne
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hxU, hcl⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
  refine ⟨x, hUV hxU, hcl, ?_⟩
  exact (isCohenMacaulay_stalk_iff_of_isOpenImmersion U.ι ⟨x, hxU⟩).mpr
    (IsCohenMacaulay.isCohenMacaulay_stalk _)

/-- **A Cohen–Macaulay closed point in every nonempty fibre.** Let `f : X ⟶ Y` be locally of
finite type and `x ∈ X`. The fibre `X_{f(x)}` has a closed point at which its local ring is
Cohen–Macaulay, as the fibre is locally of finite type over the residue field `κ(f x)`.
This is the point at which Stacks, Lemma 37.23.6 (0571) slices a flat morphism locally of finite
presentation to a locally quasi-finite one, via Stacks, Lemma 37.22.8 (045U). -/
theorem exists_isClosed_singleton_isCohenMacaulay_stalk_fiber {Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) :
    ∃ z : f.fiber (f x), IsClosed ({z} : Set (f.fiber (f x))) ∧
      Module.IsCohenMacaulay ((f.fiber (f x)).presheaf.stalk z)
        ((f.fiber (f x)).presheaf.stalk z) :=
  have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
  (dense_setOf_isClosed_singleton_isCohenMacaulay_stalk (k := Y.residueField (f x))
    (f.fiberToSpecResidueField (f x))).nonempty

end AlgebraicGeometry.Scheme.Hom
