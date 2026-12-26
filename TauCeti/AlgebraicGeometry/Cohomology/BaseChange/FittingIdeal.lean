/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Basic
public import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Fitting ideals of first cohomology on two affine opens

The first cohomology of a quasi-coherent sheaf on a scheme covered by two affine
opens with affine intersection commutes with arbitrary affine base change. If this
cohomology is finite over the base, its Fitting ideals therefore commute with base
change. The vanishing set of the zeroth Fitting ideal is the set of residue fibres
with nonzero first cohomology.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] [Module.Finite R (Cohomology M 1)]
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)

include hU hV hInter hUV in
/-- The Fitting ideals of finite first cohomology on a two-affine cover commute with every
affine base change; the base-changed first cohomology is finite as well. -/
theorem exists_fittingIdeal_cohomology_one_pullback_eq_map
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S)) :
    ∃ _ : Module.Finite S (Cohomology ((Scheme.Modules.pullback g).obj M) 1), ∀ n : ℕ,
      fittingIdeal S (Cohomology ((Scheme.Modules.pullback g).obj M) 1) n =
        (fittingIdeal R (Cohomology M 1) n).map (algebraMap R S) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  let _ : Module.Finite S (Cohomology ((Scheme.Modules.pullback g).obj M) 1) :=
    Module.Finite.equiv e
  refine ⟨inferInstance, fun n ↦ ?_⟩
  rw [← fittingIdeal_congr e n, fittingIdeal_baseChange]

include hU hV hInter hUV in
/-- A prime contains the `n`th Fitting ideal of first cohomology exactly when the dimension
of first cohomology on the residue fibre is greater than `n`. -/
theorem fittingIdeal_cohomology_one_le_asIdeal_iff_lt_finrank
    (p : PrimeSpectrum R) {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.algebraMap R p.asIdeal.ResidueField)) (n : ℕ) :
    fittingIdeal R (Cohomology M 1) n ≤ p.asIdeal ↔
      n < Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback g).obj M) 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  rw [fittingIdeal_le_iff_lt_finrank, e.finrank_eq]

include hU hV hInter hUV in
/-- A prime contains the zeroth Fitting ideal of first cohomology exactly when first
cohomology on its residue fibre is nonzero. -/
theorem fittingIdeal_cohomology_one_le_asIdeal_iff
    (p : PrimeSpectrum R) {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.algebraMap R p.asIdeal.ResidueField)) :
    fittingIdeal R (Cohomology M 1) 0 ≤ p.asIdeal ↔
      ¬ Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  have := Module.Finite.equiv e
  rw [fittingIdeal_cohomology_one_le_asIdeal_iff_lt_finrank M hU hV hInter hUV p H,
    Nat.pos_iff_ne_zero, ne_eq,
    Module.finrank_zero_iff]

end TauCeti.AlgebraicGeometry
